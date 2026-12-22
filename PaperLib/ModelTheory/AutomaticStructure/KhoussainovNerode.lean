module

public import PaperLib.ModelTheory.AutomaticStructure.Convolution
public import PaperLib.ModelTheory.AutomaticStructure.Defs
public import PaperLib.ModelTheory.AutomaticStructure.Diophantine

import PaperLib.ModelTheory.AutomaticStructure.FormulaTable

/-!
# The Khoussainov--Nerode Theorem and First-Order Decidability

This module formalizes the Khoussainov--Nerode theorem for automatic presentations of first-order
structures over finite alphabets:

1. **Automata for first-order terms and formulas**
   (`FirstOrder.Language.AutomaticPresentation.termDFA`,
   `FirstOrder.Language.AutomaticPresentation.boundedFormulaDFA`): structural construction of
   effective `FinDFA`s over `(Fin (k + 1) → Option α)` and `(Fin k → Option α)` recognizing the
   synchronous graph $\Gamma_\nu(t)$ of every `L`-term `t : L.Term (Empty ⊕ Fin k)` and the
   synchronous satisfaction relation $\mathrm{Sat}_\nu(\varphi)$ of every bounded `L`-formula
   `φ : L.BoundedFormula Empty k` (`accepts_termDFA`, `accepts_boundedFormulaDFA`).
2. **Effective decidability of the complete theory**
   (`FirstOrder.Language.isDecidable_completeTheory_of_automatic`,
   `FirstOrder.Language.isDecidable_completeTheory_of_injectiveAutomatic`): by encoding the finite
   symbol tables of `[ComputableLanguage L]`, `[Finite (Σ n, L.Functions n)]`, and
   `[Finite (Σ n, L.Relations n)]` and compiling Gödel codes of bounded formulas into explicit
   `FinDFA` table codes via course-of-values recursion, the complete theory `L.completeTheory M` of
   any nonempty automatic `L`-structure `M` is computable (`Theory.IsDecidable`).
3. **Diophantine undecidability criteria and non-vacuity witnesses**
   (`FirstOrder.Language.not_isAutomaticStructure_of_isUndecidable_completeTheory`,
   `FirstOrder.Language.not_isAutomaticStructure_of_not_isDecidableDiophantine`,
   `FirstOrder.Language.not_isAutomaticStructure_of_not_isDecidableEqDiophantine`,
   `FirstOrder.Language.not_isInjectiveAutomaticStructure_of_not_isDecidableDiophantine`,
   `FirstOrder.Language.not_isInjectiveAutomaticStructure_of_not_isDecidableEqDiophantine`,
   `FirstOrder.Language.isDecidable_completeTheory_of_automatic_punit`,
   `FirstOrder.Language.isDecidable_completeTheory_of_automatic_fin_two`): contrapositive
   non-automaticity criteria connecting Khoussainov--Nerode with undecidable complete theories and
   undecidable Diophantine problems, together with concrete decidability witnesses on finite
   structures.

## Main declarations

* `FirstOrder.Language.AutomaticPresentation.termDFA`,
  `FirstOrder.Language.AutomaticPresentation.accepts_termDFA`: explicit `FinDFA` accepting
  $\otimes(\Gamma_\nu(t))$ for every `L`-term `t`.
* `FirstOrder.Language.AutomaticPresentation.boundedFormulaDFA`,
  `FirstOrder.Language.AutomaticPresentation.accepts_boundedFormulaDFA`: explicit `FinDFA`
  accepting $\otimes(\mathrm{Sat}_\nu(\varphi))$ for every bounded `L`-formula `φ`.
* `FirstOrder.Language.isDecidable_completeTheory_of_automatic`,
  `FirstOrder.Language.isDecidable_completeTheory_of_injectiveAutomatic`: Khoussainov--Nerode
  decidability of `L.completeTheory M` for nonempty automatic and injective-automatic structures.
* `FirstOrder.Language.not_isAutomaticStructure_of_isUndecidable_completeTheory`,
  `FirstOrder.Language.not_isAutomaticStructure_of_not_isDecidableDiophantine`,
  `FirstOrder.Language.not_isAutomaticStructure_of_not_isDecidableEqDiophantine`,
  `FirstOrder.Language.not_isInjectiveAutomaticStructure_of_not_isDecidableDiophantine`,
  `FirstOrder.Language.not_isInjectiveAutomaticStructure_of_not_isDecidableEqDiophantine`:
  undecidability-based criteria refuting automaticity and injective automaticity.
* `FirstOrder.Language.isDecidable_completeTheory_of_automatic_punit`,
  `FirstOrder.Language.isDecidable_completeTheory_of_automatic_fin_two`: concrete positive
  non-vacuity witnesses.

## References

* Alexander Rybalov, *On the Diophantine problem related to power circuits*, arXiv:2601.00835
  (2026) (source licensed under CC BY 4.0).
-/

public section

open FirstOrder

namespace FirstOrder.Language

section TermAndFormulaDFA

namespace AutomaticPresentation

variable {L : Language} {α : Type*} {M : Type*} [L.Structure M]

private noncomputable def varGraphDFA (P : L.AutomaticPresentation α M) {k : ℕ} (i : Fin k) :
    FinDFA (Fin (k + 1) → Option α) :=
  let g : Fin 2 → Fin (k + 1) := ![i.castSucc, Fin.last k]
  FinDFA.pullbackConv P.domainDFA g P.eqDFA

private theorem accepts_varGraphDFA (P : L.AutomaticPresentation α M) {k : ℕ} (i : Fin k) :
    (P.varGraphDFA i).accepts =
      _root_.Language.convolveSet {w : Fin (k + 1) → List α |
        ∃ hw : ∀ j, w j ∈ P.domain,
          ((Term.var (Sum.inr i) : L.Term (Empty ⊕ Fin k)).realize
              (Sum.elim Empty.elim fun j : Fin k ↦ P.evalWord ⟨w j.castSucc, hw j.castSucc⟩)) =
            P.evalWord ⟨w (Fin.last k), hw (Fin.last k)⟩} := by
  dsimp only [varGraphDFA]
  rw [FinDFA.accepts_pullbackConv, accepts_domainDFA, accepts_eqDFA]
  congr 1; ext w
  simp only [Set.mem_ofPred_eq, _root_.Language.convolveTuple_mem_convolveSet_iff,
    Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun ⟨hw, _, _, heq⟩ ↦ ⟨hw, heq⟩,
    fun ⟨hw, heq⟩ ↦ ⟨hw, hw i.castSucc, hw (Fin.last k), heq⟩⟩

private noncomputable def prodInterList {γ : Type*} (D₀ : FinDFA γ) : List (FinDFA γ) → FinDFA γ
  | [] => D₀
  | A :: As => A.prodInter (prodInterList D₀ As)

private theorem accepts_prodInterList {γ : Type*} (D₀ : FinDFA γ) (As : List (FinDFA γ)) :
    (prodInterList D₀ As).accepts =
      {u : List γ | u ∈ D₀.accepts ∧ ∀ A ∈ As, u ∈ A.accepts} := by
  induction As with
  | nil =>
    ext u
    change u ∈ D₀.accepts ↔ u ∈ D₀.accepts ∧ ∀ A ∈ ([] : List (FinDFA γ)), u ∈ A.accepts
    simp
  | cons A As ih =>
    ext u
    simp only [prodInterList, FinDFA.accepts_prodInter]
    change (u ∈ A.accepts ∧ u ∈ (prodInterList D₀ As).accepts) ↔ _
    rw [ih]
    change (u ∈ A.accepts ∧ (u ∈ D₀.accepts ∧ ∀ B ∈ As, u ∈ B.accepts)) ↔
      (u ∈ D₀.accepts ∧ ∀ B ∈ A :: As, u ∈ B.accepts)
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

private noncomputable def projPrefixConv [Fintype α] {n : ℕ} (D : FinDFA α) :
    ∀ m : ℕ, FinDFA (Fin (n + m) → Option α) → FinDFA (Fin n → Option α)
  | 0, A => A
  | m + 1, A => projPrefixConv D m (FinDFA.projLastConv D A)

private theorem accepts_projPrefixConv [Fintype α] {n : ℕ} (D : FinDFA α) :
    ∀ (m : ℕ) (A : FinDFA (Fin (n + m) → Option α))
      (R : Set (Fin (n + m) → List α)),
      A.accepts = _root_.Language.convolveSet R →
      (∀ u ∈ R, ∀ i, u i ∈ D.accepts) →
      (projPrefixConv D m A).accepts =
        _root_.Language.convolveSet {w : Fin n → List α |
          (∀ i, w i ∈ D.accepts) ∧ ∃ z : Fin m → List α, Fin.append w z ∈ R}
  | 0, A, R, hA, hR => by
    dsimp only [projPrefixConv]
    rw [hA]
    congr 1; ext w
    change w ∈ R ↔ (∀ i, w i ∈ D.accepts) ∧ ∃ z : Fin 0 → List α, Fin.append w z ∈ R
    have happ : Fin.append w Fin.elim0 = w := by
      funext i
      exact Fin.addCases (fun j ↦ (Fin.append_left w Fin.elim0 j).trans (congrArg w (Fin.ext rfl)))
        (fun j ↦ j.elim0) i
    refine ⟨fun hw ↦ ⟨hR w hw, Fin.elim0, by rwa [happ]⟩, fun ⟨_, z, hz⟩ ↦ ?_⟩
    have hz0 : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
    rwa [hz0, happ] at hz
  | m + 1, A, R, hA, hR => by
    dsimp only [projPrefixConv]
    let R' : Set (Fin (n + m) → List α) :=
      {v : Fin (n + m) → List α | (∀ i, v i ∈ D.accepts) ∧ ∃ u ∈ D.accepts, Fin.snoc v u ∈ R}
    have hproj : (FinDFA.projLastConv D A).accepts = _root_.Language.convolveSet R' := by
      rw [FinDFA.accepts_projLastConv, hA]
      congr 1; ext v
      change ((∀ i, v i ∈ D.accepts) ∧
          ∃ u ∈ D.accepts, List.convolveTuple (Fin.snoc v u) ∈ _root_.Language.convolveSet R) ↔
        ((∀ i, v i ∈ D.accepts) ∧ ∃ u ∈ D.accepts, Fin.snoc v u ∈ R)
      simp only [_root_.Language.convolveTuple_mem_convolveSet_iff]
    have hR' : ∀ v ∈ R', ∀ i, v i ∈ D.accepts := fun _ hv ↦ hv.1
    rw [accepts_projPrefixConv D m (FinDFA.projLastConv D A) R' hproj hR']
    congr 1; ext w
    change ((∀ i, w i ∈ D.accepts) ∧ ∃ z : Fin m → List α, Fin.append w z ∈ R') ↔
      (∀ i, w i ∈ D.accepts) ∧ ∃ y : Fin (m + 1) → List α, Fin.append w y ∈ R
    dsimp only [R']
    constructor
    · rintro ⟨hw, z, ⟨_, u, _, hsnoc⟩⟩
      refine ⟨hw, Fin.snoc z u, ?_⟩
      simpa only [← Fin.append_snoc] using hsnoc
    · rintro ⟨hw, y, hy⟩
      refine ⟨hw, Fin.init y, ⟨fun i ↦ ?_, y (Fin.last m), ?_, ?_⟩⟩
      · have hi : Fin.append w (Fin.init y) i =
            Fin.append w y (Fin.cast (Nat.add_assoc n m 1) i.castSucc) := by
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
          · rw [Fin.append_left]
            exact (Fin.append_left w y a).symm.trans (congrArg (Fin.append w y) (Fin.ext rfl))
          · rw [Fin.append_right]
            exact (Fin.append_right w y b.castSucc).symm.trans
              (congrArg (Fin.append w y) (Fin.ext rfl))
        exact hi ▸ hR _ hy _
      · exact (Fin.append_right w y (Fin.last m)) ▸ hR _ hy (Fin.natAdd n (Fin.last m))
      · rwa [← Fin.append_snoc, Fin.snoc_init_self]

private noncomputable def funcApplyJoinDFA (P : L.AutomaticPresentation α M) {k m : ℕ}
    (f : L.Functions m) (sub : Fin m → FinDFA (Fin (k + 1) → Option α)) :
    FinDFA (Fin (k + 1 + m) → Option α) :=
  let gFunc : Fin (m + 1) → Fin (k + 1 + m) :=
    Fin.snoc (fun j : Fin m ↦ Fin.natAdd (k + 1) j) (Fin.castAdd m (Fin.last k))
  let dfFunc : FinDFA (Fin (k + 1 + m) → Option α) :=
    FinDFA.pullbackConv P.domainDFA gFunc (P.funcDFA f)
  let gArg (j : Fin m) : Fin (k + 1) → Fin (k + 1 + m) :=
    Fin.snoc (fun i : Fin k ↦ Fin.castAdd m i.castSucc) (Fin.natAdd (k + 1) j)
  let dfArgs : List (FinDFA (Fin (k + 1 + m) → Option α)) :=
    List.ofFn fun j : Fin m ↦ FinDFA.pullbackConv P.domainDFA (gArg j) (sub j)
  prodInterList (FinDFA.validDomainConv P.domainDFA (k + 1 + m)) (dfFunc :: dfArgs)

/-- Effective `FinDFA` over `Fin (k + 1) → Option α` accepting the synchronous convolution of the
graph $\Gamma_\nu(t)$ of an `L`-term `t : L.Term (Empty ⊕ Fin k)` under `P`. -/
noncomputable def termDFA [Fintype α] (P : L.AutomaticPresentation α M) {k : ℕ} :
    L.Term (Empty ⊕ Fin k) → FinDFA (Fin (k + 1) → Option α)
  | .var (.inl e) => e.elim
  | .var (.inr i) => P.varGraphDFA i
  | .func f ts =>
    projPrefixConv P.domainDFA _ (P.funcApplyJoinDFA f fun j ↦ P.termDFA (ts j))

/-- `AutomaticPresentation.termDFA` accepts $\otimes(\Gamma_\nu(t))$ for every `L`-term
`t : L.Term (Empty ⊕ Fin k)`. -/
@[simp, grind =]
theorem accepts_termDFA [Fintype α] (P : L.AutomaticPresentation α M) {k : ℕ}
    (t : L.Term (Empty ⊕ Fin k)) :
    (P.termDFA t).accepts =
      _root_.Language.convolveSet {w : Fin (k + 1) → List α |
        ∃ hw : ∀ j, w j ∈ P.domain,
          (t.realize
              (Sum.elim Empty.elim fun j : Fin k ↦ P.evalWord ⟨w j.castSucc, hw j.castSucc⟩)) =
            P.evalWord ⟨w (Fin.last k), hw (Fin.last k)⟩} := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · exact P.accepts_varGraphDFA i
  | @func m f ts ih =>
    change (projPrefixConv P.domainDFA m
        (P.funcApplyJoinDFA f fun j ↦ P.termDFA (ts j))).accepts = _
    let H : Set (Fin (k + 1 + m) → List α) :=
      {u : Fin (k + 1 + m) → List α |
        ∃ hu : ∀ i, u i ∈ P.domain,
          Structure.funMap f
              (fun j : Fin m ↦ P.evalWord ⟨u (Fin.natAdd (k + 1) j), hu (Fin.natAdd (k + 1) j)⟩) =
            P.evalWord ⟨u (Fin.castAdd m (Fin.last k)), hu (Fin.castAdd m (Fin.last k))⟩ ∧
          ∀ j : Fin m,
            (ts j).realize
                (Sum.elim Empty.elim fun i : Fin k ↦
                  P.evalWord ⟨u (Fin.castAdd m i.castSucc), hu (Fin.castAdd m i.castSucc)⟩) =
              P.evalWord ⟨u (Fin.natAdd (k + 1) j), hu (Fin.natAdd (k + 1) j)⟩}
    let D₀ := FinDFA.validDomainConv P.domainDFA (k + 1 + m)
    let gFunc : Fin (m + 1) → Fin (k + 1 + m) :=
      Fin.snoc (fun j : Fin m ↦ Fin.natAdd (k + 1) j) (Fin.castAdd m (Fin.last k))
    let dfFunc := FinDFA.pullbackConv P.domainDFA gFunc (P.funcDFA f)
    let gArg (j : Fin m) : Fin (k + 1) → Fin (k + 1 + m) :=
      Fin.snoc (fun i : Fin k ↦ Fin.castAdd m i.castSucc) (Fin.natAdd (k + 1) j)
    let dfArgs : List (FinDFA (Fin (k + 1 + m) → Option α)) :=
      List.ofFn fun j : Fin m ↦ FinDFA.pullbackConv P.domainDFA (gArg j) (P.termDFA (ts j))
    have hjoin : (P.funcApplyJoinDFA f fun j ↦ P.termDFA (ts j)).accepts =
        _root_.Language.convolveSet H := by
      change (prodInterList D₀ (dfFunc :: dfArgs)).accepts = _
      rw [accepts_prodInterList D₀ (dfFunc :: dfArgs)]
      ext u
      change (u ∈ D₀.accepts ∧ ∀ A ∈ dfFunc :: dfArgs, u ∈ A.accepts) ↔ _
      rw [FinDFA.accepts_validDomainConv, accepts_domainDFA, _root_.Language.mem_convolveSet_iff,
        _root_.Language.mem_convolveSet_iff]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hF, hAs⟩
        refine ⟨w, ⟨hw, ?_, fun j ↦ ?_⟩, rfl⟩
        · have hF' := hF
          dsimp only [dfFunc] at hF'
          rw [FinDFA.accepts_pullbackConv, accepts_funcDFA,
            _root_.Language.convolveTuple_mem_convolveSet_iff] at hF'
          change (∀ i, w i ∈ P.domainDFA.accepts) ∧
            List.convolveTuple (w ∘ gFunc) ∈ _root_.Language.convolveSet _ at hF'
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff] at hF'
          obtain ⟨_, ⟨_, hEq⟩⟩ := hF'
          simpa [gFunc, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using hEq
        · have hAj := hAs _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
          rw [FinDFA.accepts_pullbackConv, ih j,
            _root_.Language.convolveTuple_mem_convolveSet_iff] at hAj
          change (∀ i, w i ∈ P.domainDFA.accepts) ∧
            List.convolveTuple (w ∘ gArg j) ∈ _root_.Language.convolveSet _ at hAj
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff] at hAj
          obtain ⟨_, ⟨_, hEq⟩⟩ := hAj
          simpa [gArg, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using hEq
      · rintro ⟨w, ⟨hw, hEqF, hEqTs⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_, fun A hA ↦ ?_⟩
        · dsimp only [dfFunc]
          rw [FinDFA.accepts_pullbackConv, accepts_domainDFA, accepts_funcDFA,
            _root_.Language.convolveTuple_mem_convolveSet_iff]
          change (∀ i, w i ∈ P.domain) ∧
            List.convolveTuple (w ∘ gFunc) ∈ _root_.Language.convolveSet _
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff]
          exact ⟨hw, ⟨fun i ↦ hw (gFunc i),
            by simpa [gFunc, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using hEqF⟩⟩
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
          rw [FinDFA.accepts_pullbackConv, accepts_domainDFA, ih j,
            _root_.Language.convolveTuple_mem_convolveSet_iff]
          change (∀ i, w i ∈ P.domain) ∧
            List.convolveTuple (w ∘ gArg j) ∈ _root_.Language.convolveSet _
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff]
          exact ⟨hw, ⟨fun i ↦ hw (gArg j i),
            by simpa [gArg, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using hEqTs j⟩⟩
    have hHR : ∀ u ∈ H, ∀ i, u i ∈ P.domainDFA.accepts := fun _ ⟨hu, _⟩ i ↦ by
      rw [accepts_domainDFA]; exact hu i
    rw [accepts_projPrefixConv P.domainDFA m _ H hjoin hHR]
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, accepts_domainDFA, H]
    constructor
    · rintro ⟨hw, z, ⟨hz, hF, hTs⟩⟩
      refine ⟨hw, ?_⟩
      change Structure.funMap f
          (fun j : Fin m ↦ (ts j).realize
            (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩)) = _
      have harg : (fun j : Fin m ↦ (ts j).realize
            (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩)) =
          (fun j : Fin m ↦ P.evalWord
            ⟨Fin.append w z (Fin.natAdd (k + 1) j), hz (Fin.natAdd (k + 1) j)⟩) := by
        ext j
        have hTj := hTs j
        have hleft : (fun i : Fin k ↦ P.evalWord
              ⟨Fin.append w z (Fin.castAdd m i.castSucc), hz (Fin.castAdd m i.castSucc)⟩) =
            (fun i : Fin k ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩) := by
          ext i; exact congrArg P.evalWord (Subtype.ext (Fin.append_left _ _ _))
        rwa [hleft] at hTj
      rw [harg, hF]
      exact congrArg P.evalWord (Subtype.ext (Fin.append_left w z (Fin.last k)))
    · rintro ⟨hw, hEq⟩
      refine ⟨hw, ?_⟩
      have hex : ∀ j : Fin m, ∃ u : {x : List α // x ∈ P.domain},
          P.evalWord u = (ts j).realize
            (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩) :=
        fun j ↦ P.surjective_evalWord _
      choose us hus using hex
      let hzApp : ∀ i : Fin (k + 1 + m), Fin.append w (fun r ↦ (us r).val) i ∈ P.domain :=
        fun i ↦ Fin.addCases (fun a ↦ by simp only [Fin.append_left]; exact hw a)
          (fun b ↦ by simp only [Fin.append_right]; exact (us b).property) i
      refine ⟨fun j ↦ (us j).val, ⟨hzApp, ?_, fun j ↦ ?_⟩⟩
      · have harg : (fun j : Fin m ↦ P.evalWord
              ⟨Fin.append w (fun r ↦ (us r).val) (Fin.natAdd (k + 1) j),
                hzApp (Fin.natAdd (k + 1) j)⟩) =
            (fun j : Fin m ↦ (ts j).realize
              (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩)) := by
          ext j
          have hsub' : (⟨Fin.append w (fun r ↦ (us r).val) (Fin.natAdd (k + 1) j),
              hzApp (Fin.natAdd (k + 1) j)⟩ : {x : List α // x ∈ P.domain}) = us j :=
            Subtype.ext (Fin.append_right w (fun r ↦ (us r).val) j)
          rw [hsub', hus j]
        have hlast : (⟨Fin.append w (fun r ↦ (us r).val) (Fin.castAdd m (Fin.last k)),
            hzApp (Fin.castAdd m (Fin.last k))⟩ : {x : List α // x ∈ P.domain}) =
              ⟨w (Fin.last k), hw (Fin.last k)⟩ :=
          Subtype.ext (Fin.append_left w (fun r ↦ (us r).val) (Fin.last k))
        rw [harg, hlast]
        exact hEq
      · have hleft : (fun i : Fin k ↦ P.evalWord
              ⟨Fin.append w (fun r ↦ (us r).val) (Fin.castAdd m i.castSucc),
                hzApp (Fin.castAdd m i.castSucc)⟩) =
            (fun i : Fin k ↦ P.evalWord ⟨w i.castSucc, hw i.castSucc⟩) := by
          ext i
          refine congrArg P.evalWord (Subtype.ext ?_)
          exact Fin.append_left w (fun r ↦ (us r).val) i.castSucc
        have hright : (⟨Fin.append w (fun r ↦ (us r).val) (Fin.natAdd (k + 1) j),
            hzApp (Fin.natAdd (k + 1) j)⟩ : {x : List α // x ∈ P.domain}) = us j :=
          Subtype.ext (Fin.append_right w (fun r ↦ (us r).val) j)
        rw [hleft, hright, hus j]

private noncomputable def relApplyJoinDFA (P : L.AutomaticPresentation α M) {k m : ℕ}
    (R : L.Relations m) (sub : Fin m → FinDFA (Fin (k + 1) → Option α)) :
    FinDFA (Fin (k + m) → Option α) :=
  let gRel : Fin m → Fin (k + m) := fun j : Fin m ↦ Fin.natAdd k j
  let dfRel : FinDFA (Fin (k + m) → Option α) := FinDFA.pullbackConv P.domainDFA gRel (P.relDFA R)
  let gArg (j : Fin m) : Fin (k + 1) → Fin (k + m) :=
    Fin.snoc (fun i : Fin k ↦ Fin.castAdd m i) (Fin.natAdd k j)
  let dfArgs : List (FinDFA (Fin (k + m) → Option α)) :=
    List.ofFn fun j : Fin m ↦ FinDFA.pullbackConv P.domainDFA (gArg j) (sub j)
  prodInterList (FinDFA.validDomainConv P.domainDFA (k + m)) (dfRel :: dfArgs)

/-- Effective `FinDFA` over `Fin k → Option α` accepting the synchronous convolution of the
satisfaction relation $\mathrm{Sat}_\nu(\varphi)$ of a bounded `L`-formula
`φ : L.BoundedFormula Empty k` under `P`. -/
noncomputable def boundedFormulaDFA [Fintype α] (P : L.AutomaticPresentation α M) :
    ∀ {k : ℕ}, L.BoundedFormula Empty k → FinDFA (Fin k → Option α)
  | k, .falsum => FinDFA.emptyLang (Fin k → Option α)
  | _, .equal t₁ t₂ =>
    FinDFA.projLastConv P.domainDFA ((P.termDFA t₁).prodInter (P.termDFA t₂))
  | _, .rel R ts =>
    projPrefixConv P.domainDFA _ (P.relApplyJoinDFA R fun j ↦ P.termDFA (ts j))
  | k, .imp φ₁ φ₂ =>
    ((FinDFA.validDomainConv P.domainDFA k).sdiff (P.boundedFormulaDFA φ₁)).prodUnion
      (P.boundedFormulaDFA φ₂)
  | k, .all φ =>
    (FinDFA.validDomainConv P.domainDFA k).sdiff
      (FinDFA.projLastConv P.domainDFA
        ((FinDFA.validDomainConv P.domainDFA (k + 1)).sdiff (P.boundedFormulaDFA φ)))

/-- `AutomaticPresentation.boundedFormulaDFA` accepts $\otimes(\mathrm{Sat}_\nu(\varphi))$ for
every bounded `L`-formula `φ : L.BoundedFormula Empty k`. -/
@[simp, grind =]
theorem accepts_boundedFormulaDFA [Fintype α] (P : L.AutomaticPresentation α M) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      (P.boundedFormulaDFA φ).accepts =
        _root_.Language.convolveSet {w : Fin k → List α |
          ∃ hw : ∀ i, w i ∈ P.domain,
            φ.Realize Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩}
  | k, .falsum => by
    dsimp only [boundedFormulaDFA]
    rw [FinDFA.accepts_emptyLang]
    have hempty : {w : Fin k → List α |
        ∃ hw : ∀ i, w i ∈ P.domain,
          (BoundedFormula.falsum : L.BoundedFormula Empty k).Realize Empty.elim
            fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩} = ∅ := by
      ext w
      simp [BoundedFormula.Realize]
    rw [hempty, _root_.Language.convolveSet_empty]
  | k, .equal t₁ t₂ => by
    dsimp only [boundedFormulaDFA]
    rw [FinDFA.accepts_projLastConv, FinDFA.accepts_prodInter, P.accepts_termDFA t₁,
      P.accepts_termDFA t₂, ← _root_.Language.convolveSet_inter]
    congr 1; ext w
    change ((∀ i, w i ∈ P.domainDFA.accepts) ∧
        ∃ u ∈ P.domainDFA.accepts, List.convolveTuple (Fin.snoc w u) ∈
          _root_.Language.convolveSet _) ↔
      ∃ hw : ∀ i, w i ∈ P.domain, _
    simp only [accepts_domainDFA, _root_.Language.convolveTuple_mem_convolveSet_iff,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw, u, hu, ⟨⟨hw₁, ht₁⟩, ⟨hw₂, ht₂⟩⟩⟩
      refine ⟨hw, ?_⟩
      have hleft₁ : (fun i : Fin k ↦ P.evalWord
            ⟨@Fin.snoc k (fun _ ↦ List α) w u i.castSucc, hw₁ i.castSucc⟩) =
          (fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) := by
        ext i; exact congrArg P.evalWord (Subtype.ext (by simp [Fin.snoc_castSucc]))
      have hleft₂ : (fun i : Fin k ↦ P.evalWord
            ⟨@Fin.snoc k (fun _ ↦ List α) w u i.castSucc, hw₂ i.castSucc⟩) =
          (fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) := by
        ext i; exact congrArg P.evalWord (Subtype.ext (by simp [Fin.snoc_castSucc]))
      have hlast₁ : P.evalWord ⟨@Fin.snoc k (fun _ ↦ List α) w u (Fin.last k), hw₁ (Fin.last k)⟩ =
          P.evalWord ⟨u, hu⟩ :=
        congrArg P.evalWord (Subtype.ext (by simp [Fin.snoc_last]))
      have hlast₂ : P.evalWord ⟨@Fin.snoc k (fun _ ↦ List α) w u (Fin.last k), hw₂ (Fin.last k)⟩ =
          P.evalWord ⟨u, hu⟩ :=
        congrArg P.evalWord (Subtype.ext (by simp [Fin.snoc_last]))
      change t₁.realize (Sum.elim Empty.elim fun i ↦ P.evalWord ⟨w i, hw i⟩) =
        t₂.realize (Sum.elim Empty.elim fun i ↦ P.evalWord ⟨w i, hw i⟩)
      rw [hleft₁] at ht₁
      rw [hleft₂] at ht₂
      exact (ht₁.trans hlast₁).trans (ht₂.trans hlast₂).symm
    · rintro ⟨hw, hEq⟩
      obtain ⟨⟨u, hu⟩, hus⟩ := P.surjective_evalWord
        (t₁.realize (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩))
      have hsnoc : ∀ i : Fin (k + 1), @Fin.snoc k (fun _ ↦ List α) w u i ∈ P.domain :=
        Fin.lastCases (motive := fun i ↦ @Fin.snoc k (fun _ ↦ List α) w u i ∈ P.domain)
          (by simpa [Fin.snoc_last] using hu) (fun i ↦ by simpa [Fin.snoc_castSucc] using hw i)
      have hleft : (fun i : Fin k ↦ P.evalWord
            ⟨@Fin.snoc k (fun _ ↦ List α) w u i.castSucc, hsnoc i.castSucc⟩) =
          (fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) := by
        ext i; exact congrArg P.evalWord (Subtype.ext (by simp [Fin.snoc_castSucc]))
      have hlast : P.evalWord ⟨@Fin.snoc k (fun _ ↦ List α) w u (Fin.last k), hsnoc (Fin.last k)⟩ =
          P.evalWord ⟨u, hu⟩ :=
        congrArg P.evalWord (Subtype.ext (by simp [Fin.snoc_last]))
      refine ⟨hw, u, hu, ⟨hsnoc, ?_⟩, ⟨hsnoc, ?_⟩⟩
      · rw [hleft, hlast, hus]
      · rw [hleft, hlast, hus]
        exact hEq.symm
  | k, .rel (l := m) R ts => by
    change (projPrefixConv P.domainDFA m
        (P.relApplyJoinDFA R fun j ↦ P.termDFA (ts j))).accepts = _
    let H : Set (Fin (k + m) → List α) :=
      {u : Fin (k + m) → List α |
        ∃ hu : ∀ i, u i ∈ P.domain,
          Structure.RelMap R
              (fun j : Fin m ↦ P.evalWord ⟨u (Fin.natAdd k j), hu (Fin.natAdd k j)⟩) ∧
          ∀ j : Fin m,
            (ts j).realize
                (Sum.elim Empty.elim fun i : Fin k ↦
                  P.evalWord ⟨u (Fin.castAdd m i), hu (Fin.castAdd m i)⟩) =
              P.evalWord ⟨u (Fin.natAdd k j), hu (Fin.natAdd k j)⟩}
    let D₀ := FinDFA.validDomainConv P.domainDFA (k + m)
    let gRel : Fin m → Fin (k + m) := fun j : Fin m ↦ Fin.natAdd k j
    let dfRel := FinDFA.pullbackConv P.domainDFA gRel (P.relDFA R)
    let gArg (j : Fin m) : Fin (k + 1) → Fin (k + m) :=
      Fin.snoc (fun i : Fin k ↦ Fin.castAdd m i) (Fin.natAdd k j)
    let dfArgs : List (FinDFA (Fin (k + m) → Option α)) :=
      List.ofFn fun j : Fin m ↦ FinDFA.pullbackConv P.domainDFA (gArg j) (P.termDFA (ts j))
    have hjoin : (P.relApplyJoinDFA R fun j ↦ P.termDFA (ts j)).accepts =
        _root_.Language.convolveSet H := by
      change (prodInterList D₀ (dfRel :: dfArgs)).accepts = _
      rw [accepts_prodInterList D₀ (dfRel :: dfArgs)]
      ext u
      change (u ∈ D₀.accepts ∧ ∀ A ∈ dfRel :: dfArgs, u ∈ A.accepts) ↔ _
      rw [FinDFA.accepts_validDomainConv, accepts_domainDFA, _root_.Language.mem_convolveSet_iff,
        _root_.Language.mem_convolveSet_iff]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hR, hAs⟩
        refine ⟨w, ⟨hw, ?_, fun j ↦ ?_⟩, rfl⟩
        · have hR' := hR
          dsimp only [dfRel] at hR'
          rw [FinDFA.accepts_pullbackConv, accepts_relDFA,
            _root_.Language.convolveTuple_mem_convolveSet_iff] at hR'
          change (∀ i, w i ∈ P.domainDFA.accepts) ∧
            List.convolveTuple (w ∘ gRel) ∈ _root_.Language.convolveSet _ at hR'
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff] at hR'
          obtain ⟨_, ⟨_, hRel⟩⟩ := hR'
          simpa [gRel, Function.comp_def] using hRel
        · have hAj := hAs _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
          rw [FinDFA.accepts_pullbackConv, P.accepts_termDFA (ts j),
            _root_.Language.convolveTuple_mem_convolveSet_iff] at hAj
          change (∀ i, w i ∈ P.domainDFA.accepts) ∧
            List.convolveTuple (w ∘ gArg j) ∈ _root_.Language.convolveSet _ at hAj
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff] at hAj
          obtain ⟨_, ⟨_, hEq⟩⟩ := hAj
          simpa [gArg, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using hEq
      · rintro ⟨w, ⟨hw, hRel, hEqTs⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_, fun A hA ↦ ?_⟩
        · dsimp only [dfRel]
          rw [FinDFA.accepts_pullbackConv, accepts_domainDFA, accepts_relDFA,
            _root_.Language.convolveTuple_mem_convolveSet_iff]
          change (∀ i, w i ∈ P.domain) ∧
            List.convolveTuple (w ∘ gRel) ∈ _root_.Language.convolveSet _
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff]
          exact ⟨hw, ⟨fun i ↦ hw (gRel i),
            by simpa [gRel, Function.comp_def] using hRel⟩⟩
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
          rw [FinDFA.accepts_pullbackConv, accepts_domainDFA, P.accepts_termDFA (ts j),
            _root_.Language.convolveTuple_mem_convolveSet_iff]
          change (∀ i, w i ∈ P.domain) ∧
            List.convolveTuple (w ∘ gArg j) ∈ _root_.Language.convolveSet _
          rw [_root_.Language.convolveTuple_mem_convolveSet_iff]
          exact ⟨hw, ⟨fun i ↦ hw (gArg j i),
            by simpa [gArg, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] using hEqTs j⟩⟩
    have hHR : ∀ u ∈ H, ∀ i, u i ∈ P.domainDFA.accepts := fun _ ⟨hu, _⟩ i ↦ by
      rw [accepts_domainDFA]; exact hu i
    rw [accepts_projPrefixConv P.domainDFA m _ H hjoin hHR]
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, accepts_domainDFA, H]
    constructor
    · rintro ⟨hw, z, ⟨hz, hRel, hTs⟩⟩
      refine ⟨hw, ?_⟩
      have harg : (fun j : Fin m ↦ (ts j).realize
            (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩)) =
          (fun j : Fin m ↦ P.evalWord
            ⟨Fin.append w z (Fin.natAdd k j), hz (Fin.natAdd k j)⟩) := by
        ext j
        have hTj := hTs j
        have hleft : (fun i : Fin k ↦ P.evalWord
              ⟨Fin.append w z (Fin.castAdd m i), hz (Fin.castAdd m i)⟩) =
            (fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) := by
          ext i; exact congrArg P.evalWord (Subtype.ext (Fin.append_left _ _ _))
        rwa [hleft] at hTj
      change Structure.RelMap R (fun j : Fin m ↦ (ts j).realize
        (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩))
      rw [harg]
      exact hRel
    · rintro ⟨hw, hRel⟩
      refine ⟨hw, ?_⟩
      have hex : ∀ j : Fin m, ∃ u : {x : List α // x ∈ P.domain},
          P.evalWord u = (ts j).realize
            (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) :=
        fun j ↦ P.surjective_evalWord _
      choose us hus using hex
      let hzApp : ∀ i : Fin (k + m), Fin.append w (fun r ↦ (us r).val) i ∈ P.domain :=
        fun i ↦ Fin.addCases (fun a ↦ by simp only [Fin.append_left]; exact hw a)
          (fun b ↦ by simp only [Fin.append_right]; exact (us b).property) i
      refine ⟨fun j ↦ (us j).val, ⟨hzApp, ?_, fun j ↦ ?_⟩⟩
      · have harg : (fun j : Fin m ↦ P.evalWord
              ⟨Fin.append w (fun r ↦ (us r).val) (Fin.natAdd k j),
                hzApp (Fin.natAdd k j)⟩) =
            (fun j : Fin m ↦ (ts j).realize
              (Sum.elim Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩)) := by
          ext j
          have hsub' : (⟨Fin.append w (fun r ↦ (us r).val) (Fin.natAdd k j),
              hzApp (Fin.natAdd k j)⟩ : {x : List α // x ∈ P.domain}) = us j :=
            Subtype.ext (Fin.append_right w (fun r ↦ (us r).val) j)
          rw [hsub', hus j]
        rw [harg]
        exact hRel
      · have hleft : (fun i : Fin k ↦ P.evalWord
              ⟨Fin.append w (fun r ↦ (us r).val) (Fin.castAdd m i),
                hzApp (Fin.castAdd m i)⟩) =
            (fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) := by
          ext i
          refine congrArg P.evalWord (Subtype.ext ?_)
          exact Fin.append_left w (fun r ↦ (us r).val) i
        have hright : (⟨Fin.append w (fun r ↦ (us r).val) (Fin.natAdd k j),
            hzApp (Fin.natAdd k j)⟩ : {x : List α // x ∈ P.domain}) = us j :=
          Subtype.ext (Fin.append_right w (fun r ↦ (us r).val) j)
        rw [hleft, hright, hus j]
  | k, .imp φ₁ φ₂ => by
    dsimp only [boundedFormulaDFA]
    rw [FinDFA.accepts_prodUnion, FinDFA.accepts_sdiff, FinDFA.accepts_validDomainConv,
      accepts_domainDFA, P.accepts_boundedFormulaDFA φ₁, P.accepts_boundedFormulaDFA φ₂,
      ← _root_.Language.convolveSet_sdiff, ← _root_.Language.convolveSet_union]
    congr 1; ext w
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, BoundedFormula.realize_imp]
    constructor
    · rintro (⟨hw, hnot⟩ | ⟨hw, h₂⟩)
      · exact ⟨hw, fun h₁ ↦ absurd ⟨hw, h₁⟩ hnot⟩
      · exact ⟨hw, fun _ ↦ h₂⟩
    · rintro ⟨hw, himp⟩
      by_cases h₁ : φ₁.Realize Empty.elim fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩
      · exact Or.inr ⟨hw, himp h₁⟩
      · exact Or.inl ⟨hw, fun ⟨_, h⟩ ↦ h₁ h⟩
  | k, .all φ => by
    dsimp only [boundedFormulaDFA]
    rw [FinDFA.accepts_sdiff, FinDFA.accepts_validDomainConv, FinDFA.accepts_projLastConv,
      FinDFA.accepts_sdiff, FinDFA.accepts_validDomainConv, accepts_domainDFA,
      P.accepts_boundedFormulaDFA φ, ← _root_.Language.convolveSet_sdiff]
    rw [← _root_.Language.convolveSet_sdiff]
    congr 1; ext w
    change (w ∈ {w | ∀ i, w i ∈ P.domain} ∧
        ¬ ((∀ i, w i ∈ P.domain) ∧ ∃ u ∈ P.domain,
          List.convolveTuple (Fin.snoc w u) ∈ _root_.Language.convolveSet _)) ↔
      ∃ hw : ∀ i, w i ∈ P.domain, _
    simp only [_root_.Language.convolveTuple_mem_convolveSet_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq, BoundedFormula.realize_all]
    constructor
    · rintro ⟨hw, hnot⟩
      refine ⟨hw, fun m ↦ ?_⟩
      obtain ⟨⟨u, hu⟩, rfl⟩ := P.surjective_evalWord m
      by_contra hbad
      have hsnoc : ∀ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ List α) w u i ∈ P.domain :=
        Fin.lastCases (motive := fun i ↦ Fin.snoc (α := fun _ ↦ List α) w u i ∈ P.domain)
          (by simpa [Fin.snoc_last] using hu) (fun i ↦ by simpa [Fin.snoc_castSucc] using hw i)
      refine hnot ⟨hw, u, hu, hsnoc, fun ⟨hv, hφ⟩ ↦ hbad ?_⟩
      have hsub : (Fin.snoc (fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) (P.evalWord ⟨u, hu⟩)) =
          (fun i : Fin (k + 1) ↦ P.evalWord ⟨@Fin.snoc k (fun _ ↦ List α) w u i, hv i⟩) := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [Fin.snoc_last, Fin.snoc_castSucc]
      rwa [hsub]
    · rintro ⟨hw, hall⟩
      refine ⟨hw, fun ⟨_, u, hu, hsnoc, hnot⟩ ↦ hnot ⟨hsnoc, ?_⟩⟩
      have hsub : (fun i : Fin (k + 1) ↦
            P.evalWord ⟨@Fin.snoc k (fun _ ↦ List α) w u i, hsnoc i⟩) =
          Fin.snoc (fun i : Fin k ↦ P.evalWord ⟨w i, hw i⟩) (P.evalWord ⟨u, hu⟩) := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
          simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hsub]
      exact hall (P.evalWord ⟨u, hu⟩)

end AutomaticPresentation

end TermAndFormulaDFA

section EffectiveCompiler

private lemma evalTable_applyJoinProjTable {L : Language} {a k targetBase m mSym : ℕ}
    {M : Type*} [L.Structure M] (P : L.AutomaticPresentation (Fin a) M)
    (gSym : List ℕ) (hgLen : gSym.length = mSym) (fSym : Fin mSym → Fin (targetBase + m))
    (hfSym : ∀ j : Fin mSym, gSym[j.val]'(hgLen.symm ▸ j.isLt) = (fSym j).val)
    (symDFA : FinDFA (Fin mSym → Option (Fin a)))
    {symTbl : FinDFA.TableTuple}
    (hsymCode : FinDFA.IsTableCode ((a + 1) ^ mSym) symTbl)
    (hsymEval : ∀ v : List (Fin mSym → Option (Fin a)),
      FinDFA.evalTable symTbl (v.map fun d ↦ (FinDFA.tupleOptEquivFin a mSym d).val) =
        symDFA.evalBool v)
    (fArg : Fin m → Fin (k + 1) → Fin (targetBase + m))
    (hfArg : ∀ (j : Fin m) (i : Fin (k + 1)),
      (List.range k ++ [targetBase + j.val])[i.val]'(by simpa using i.isLt) = (fArg j i).val)
    (subDFA : Fin m → FinDFA (Fin (k + 1) → Option (Fin a)))
    {subTbls : List FinDFA.TableTuple}
    (hsubLen : subTbls.length = m)
    (hsubCode : ∀ T ∈ subTbls, FinDFA.IsTableCode ((a + 1) ^ (k + 1)) T)
    (hsubEval : ∀ (j : Fin m) (v : List (Fin (k + 1) → Option (Fin a))),
      FinDFA.evalTable (subTbls[j.val]'(hsubLen.symm ▸ j.isLt))
          (v.map fun d ↦ (FinDFA.tupleOptEquivFin a (k + 1) d).val) =
        (subDFA j).evalBool v)
    (u : List (Fin targetBase → Option (Fin a))) :
    FinDFA.evalTable
        (FinDFA.applyJoinProjTable (FinDFA.tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA)
          a k targetBase m gSym symTbl subTbls)
        (u.map fun c ↦ (FinDFA.tupleOptEquivFin a targetBase c).val) =
      (AutomaticPresentation.projPrefixConv P.domainDFA m
        (AutomaticPresentation.prodInterList (FinDFA.validDomainConv P.domainDFA (targetBase + m))
          (FinDFA.pullbackConv P.domainDFA fSym symDFA ::
            List.ofFn fun j ↦
              FinDFA.pullbackConv P.domainDFA (fArg j) (subDFA j)))).evalBool u := by
  let DT := FinDFA.tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA
  let n := targetBase + m
  have hDT : FinDFA.IsTableCode a DT :=
    FinDFA.isTableCode_tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA
  let dfSym := FinDFA.pullbackTable DT a n gSym symTbl
  let dfArgs := (List.range m).map fun j ↦
    FinDFA.pullbackTable DT a n (List.range k ++ [targetBase + j])
      ((subTbls[j]?).getD (FinDFA.emptyLangTable ((a + 1) ^ (k + 1))))
  let joinTbl := FinDFA.prodInterListTable ((a + 1) ^ n) (FinDFA.validDomainTable DT a n)
    (dfSym :: dfArgs)
  let dfSym₀ := FinDFA.pullbackConv P.domainDFA fSym symDFA
  let dfArgs₀ := List.ofFn fun j : Fin m ↦ FinDFA.pullbackConv P.domainDFA (fArg j) (subDFA j)
  let join₀ :=
    AutomaticPresentation.prodInterList (FinDFA.validDomainConv P.domainDFA n) (dfSym₀ :: dfArgs₀)
  let R : Set (Fin n → List (Fin a)) :=
    {w : Fin n → List (Fin a) |
      (∀ i, w i ∈ P.domainDFA.accepts) ∧
        List.convolveTuple (w ∘ fSym) ∈ symDFA.accepts ∧
        ∀ j : Fin m, List.convolveTuple (w ∘ fArg j) ∈ (subDFA j).accepts}
  have hjoinAcc : join₀.accepts = _root_.Language.convolveSet R := by
    change (AutomaticPresentation.prodInterList
      (FinDFA.validDomainConv P.domainDFA n) (dfSym₀ :: dfArgs₀)).accepts = _
    rw [AutomaticPresentation.accepts_prodInterList]
    ext z
    change (z ∈ (FinDFA.validDomainConv P.domainDFA n).accepts ∧
        ∀ A ∈ dfSym₀ :: dfArgs₀, z ∈ A.accepts) ↔ _
    rw [FinDFA.accepts_validDomainConv, _root_.Language.mem_convolveSet_iff,
      _root_.Language.mem_convolveSet_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hS, hAs⟩
      refine ⟨w, ⟨hw, ?_, fun j ↦ ?_⟩, rfl⟩
      · have hS' := hS
        dsimp only [dfSym₀] at hS'
        rw [FinDFA.accepts_pullbackConv, _root_.Language.convolveTuple_mem_convolveSet_iff] at hS'
        exact hS'.2
      · have hAj := hAs _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
        rw [FinDFA.accepts_pullbackConv, _root_.Language.convolveTuple_mem_convolveSet_iff] at hAj
        exact hAj.2
    · rintro ⟨w, ⟨hw, hS, hAs⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_, fun A hA ↦ ?_⟩
      · dsimp only [dfSym₀]
        rw [FinDFA.accepts_pullbackConv, _root_.Language.convolveTuple_mem_convolveSet_iff]
        exact ⟨hw, hS⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
        rw [FinDFA.accepts_pullbackConv, _root_.Language.convolveTuple_mem_convolveSet_iff]
        exact ⟨hw, hAs j⟩
  have hRD : ∀ w ∈ R, ∀ i, w i ∈ P.domainDFA.accepts := fun _ hw ↦ hw.1
  have hdom : FinDFA.IsTableCode ((a + 1) ^ n) (FinDFA.validDomainTable DT a n) :=
    FinDFA.isTableCode_validDomainTable a n hDT
  have hdfSymCode : FinDFA.IsTableCode ((a + 1) ^ n) dfSym :=
    FinDFA.isTableCode_pullbackTable hDT (hgLen.symm ▸ hsymCode)
  have hdfArgCode : ∀ (j : Fin m),
      FinDFA.IsTableCode ((a + 1) ^ (k + 1))
        ((subTbls[j.val]?).getD (FinDFA.emptyLangTable ((a + 1) ^ (k + 1)))) := fun j ↦ by
    rw [List.getElem?_eq_getElem (hsubLen.symm ▸ j.isLt), Option.getD_some]
    exact hsubCode _ (List.getElem_mem _)
  have hAsCode : ∀ A ∈ dfSym :: dfArgs, FinDFA.IsTableCode ((a + 1) ^ n) A := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hmem
    · exact hdfSymCode
    · rw [List.mem_map] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      have hlt : j < m := List.mem_range.mp hj
      refine FinDFA.isTableCode_pullbackTable hDT ?_
      have hlen : (List.range k ++ [targetBase + j]).length = k + 1 := by simp
      rw [hlen]
      exact hdfArgCode ⟨j, hlt⟩
  have hjoinCode : FinDFA.IsTableCode ((a + 1) ^ n) joinTbl :=
    FinDFA.isTableCode_prodInterListTable hdom hAsCode
  have hjoinEval : ∀ v : List (Fin n → Option (Fin a)),
      FinDFA.evalTable joinTbl (v.map fun d ↦ (FinDFA.tupleOptEquivFin a n d).val) =
        join₀.evalBool v := by
    intro v
    apply Bool.eq_iff_iff.mpr
    have hvlt : ∀ c ∈ (v.map fun d ↦ (FinDFA.tupleOptEquivFin a n d).val), c < (a + 1) ^ n :=
      fun c hc ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact (FinDFA.tupleOptEquivFin a n d).isLt
    rw [FinDFA.evalTable_prodInterListTable hdom hAsCode hvlt, FinDFA.validDomainTable_evalTable,
      ← FinDFA.mem_accepts_iff, ← FinDFA.mem_accepts_iff]
    dsimp only [join₀]
    rw [AutomaticPresentation.accepts_prodInterList]
    change (_ ∧ ∀ A ∈ dfSym :: dfArgs, _) ↔ v ∈ _ ∧ ∀ A₀ ∈ dfSym₀ :: dfArgs₀, v ∈ A₀.accepts
    simp only [List.mem_cons, forall_eq_or_imp, FinDFA.mem_accepts_iff]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · rw [FinDFA.pullbackTable_evalTable_of_list P.domainDFA gSym hgLen fSym hfSym hsymCode
        symDFA hsymEval v]
    · constructor
      · intro hA A₀ hA₀
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA₀
        have hjmem : FinDFA.pullbackTable DT a n (List.range k ++ [targetBase + j.val])
            ((subTbls[j.val]?).getD (FinDFA.emptyLangTable ((a + 1) ^ (k + 1)))) ∈ dfArgs :=
          List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
        have hev := hA _ hjmem
        have hlen : (List.range k ++ [targetBase + j.val]).length = k + 1 := by simp
        have hget : (subTbls[j.val]?).getD (FinDFA.emptyLangTable ((a + 1) ^ (k + 1))) =
            subTbls[j.val]'(hsubLen.symm ▸ j.isLt) := by
          rw [List.getElem?_eq_getElem (hsubLen.symm ▸ j.isLt), Option.getD_some]
        rw [hget] at hev
        rwa [FinDFA.pullbackTable_evalTable_of_list P.domainDFA
          (List.range k ++ [targetBase + j.val]) hlen (fArg j) (hfArg j)
          (hsubCode _ (List.getElem_mem _)) (subDFA j) (hsubEval j) v] at hev
      · intro hA A hmem
        rw [List.mem_map] at hmem
        obtain ⟨j, hj, rfl⟩ := hmem
        have hjm : j < m := List.mem_range.mp hj
        have hA₀ := hA _ (List.mem_ofFn.mpr ⟨⟨j, hjm⟩, rfl⟩)
        have hlen : (List.range k ++ [targetBase + j]).length = k + 1 := by simp
        have hget : (subTbls[j]?).getD (FinDFA.emptyLangTable ((a + 1) ^ (k + 1))) =
            subTbls[j]'(hsubLen.symm ▸ hjm) := by
          rw [List.getElem?_eq_getElem (hsubLen.symm ▸ hjm), Option.getD_some]
        rw [hget, FinDFA.pullbackTable_evalTable_of_list P.domainDFA
          (List.range k ++ [targetBase + j]) hlen (fArg ⟨j, hjm⟩) (hfArg ⟨j, hjm⟩)
          (hsubCode _ (List.getElem_mem _)) (subDFA ⟨j, hjm⟩) (hsubEval ⟨j, hjm⟩) v]
        exact hA₀
  apply Bool.eq_iff_iff.mpr
  rw [FinDFA.applyJoinProjTable_def]
  change FinDFA.evalTable (FinDFA.projPrefixTable DT a targetBase m joinTbl)
      (u.map fun c ↦ (FinDFA.tupleOptEquivFin a targetBase c).val) = true ↔
    (AutomaticPresentation.projPrefixConv P.domainDFA m join₀).evalBool u = true
  rw [FinDFA.projPrefixTable_evalTable P.domainDFA m hjoinCode join₀ hjoinEval R hjoinAcc hRD u,
    ← FinDFA.mem_accepts_iff,
    AutomaticPresentation.accepts_projPrefixConv P.domainDFA m join₀ R hjoinAcc hRD,
    _root_.Language.mem_convolveSet_iff]
  rfl

private noncomputable def funcTableList {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] {a : ℕ} {M : Type*} [L.Structure M]
    (P : L.AutomaticPresentation (Fin a) M) : List ((ℕ × ℕ) × FinDFA.TableTuple) := by
  classical
  let _ := Fintype.ofFinite (Σ n, L.Functions n)
  exact (Finset.univ : Finset (Σ n, L.Functions n)).toList.map fun s ↦
    ((s.1, ComputableLanguage.encodeFunc s.2),
      FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a (s.1 + 1)) (P.funcDFA s.2))

private lemma lookupTable_funcTableList {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] {a : ℕ} {M : Type*} [L.Structure M]
    (P : L.AutomaticPresentation (Fin a) M) {n : ℕ} (f : L.Functions n)
    (fb : FinDFA.TableTuple) :
    FinDFA.lookupTable (funcTableList P) (n, ComputableLanguage.encodeFunc f) fb =
      FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a (n + 1)) (P.funcDFA f) := by
  classical
  let _ := Fintype.ofFinite (Σ k, L.Functions k)
  refine FinDFA.lookupTable_eq_of_mem_of_unique (funcTableList P) _ fb _ ?_ ?_
  · refine ⟨_, List.mem_map.mpr ⟨⟨n, f⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
  · intro p hp hp1
    rw [funcTableList] at hp
    simp only [List.mem_map] at hp
    obtain ⟨⟨n', f'⟩, _, rfl⟩ := hp
    obtain ⟨rfl, hf'⟩ := Prod.mk.inj hp1
    obtain rfl : f' = f := ComputableLanguage.encodeFunc_injective hf'
    rfl

private noncomputable def relTableList {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Relations n)] {a : ℕ} {M : Type*} [L.Structure M]
    (P : L.AutomaticPresentation (Fin a) M) : List ((ℕ × ℕ) × FinDFA.TableTuple) := by
  classical
  let _ := Fintype.ofFinite (Σ n, L.Relations n)
  exact (Finset.univ : Finset (Σ n, L.Relations n)).toList.map fun s ↦
    ((s.1, ComputableLanguage.encodeRel s.2),
      FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a s.1) (P.relDFA s.2))

private lemma lookupTable_relTableList {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Relations n)] {a : ℕ} {M : Type*} [L.Structure M]
    (P : L.AutomaticPresentation (Fin a) M) {n : ℕ} (R : L.Relations n)
    (fb : FinDFA.TableTuple) :
    FinDFA.lookupTable (relTableList P) (n, ComputableLanguage.encodeRel R) fb =
      FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a n) (P.relDFA R) := by
  classical
  let _ := Fintype.ofFinite (Σ k, L.Relations k)
  refine FinDFA.lookupTable_eq_of_mem_of_unique (relTableList P) _ fb _ ?_ ?_
  · refine ⟨_, List.mem_map.mpr ⟨⟨n, R⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, rfl⟩
  · intro p hp hp1
    rw [relTableList] at hp
    simp only [List.mem_map] at hp
    obtain ⟨⟨n', R'⟩, _, rfl⟩ := hp
    obtain ⟨rfl, hR'⟩ := Prod.mk.inj hp1
    obtain rfl : R' = R := ComputableLanguage.encodeRel_injective hR'
    rfl

private lemma isTableCode_funcTableList {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] {a : ℕ} {M : Type*} [L.Structure M]
    (P : L.AutomaticPresentation (Fin a) M) :
    ∀ p ∈ funcTableList P, FinDFA.IsTableCode ((a + 1) ^ (p.1.1 + 1)) p.2 := by
  classical
  intro p hp
  rw [funcTableList, List.mem_map] at hp
  obtain ⟨⟨n, f⟩, _, rfl⟩ := hp
  exact FinDFA.isTableCode_tableOfDFA (FinDFA.tupleOptEquivFin a (n + 1)) (P.funcDFA f)

private lemma isTableCode_relTableList {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Relations n)] {a : ℕ} {M : Type*} [L.Structure M]
    (P : L.AutomaticPresentation (Fin a) M) :
    ∀ p ∈ relTableList P, FinDFA.IsTableCode ((a + 1) ^ p.1.1) p.2 := by
  classical
  intro p hp
  rw [relTableList, List.mem_map] at hp
  obtain ⟨⟨n, R⟩, _, rfl⟩ := hp
  exact FinDFA.isTableCode_tableOfDFA (FinDFA.tupleOptEquivFin a n) (P.relDFA R)

private lemma evalTable_termTable {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] {a : ℕ} {M : Type*} [L.Structure M]
    (P : L.AutomaticPresentation (Fin a) M) {k : ℕ} (t : L.Term (Empty ⊕ Fin k))
    (u : List (Fin (k + 1) → Option (Fin a))) :
    FinDFA.evalTable
        (termTable (FinDFA.tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA)
          (FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA)
          (funcTableList P) a (k, encodeTerm t))
        (u.map fun c ↦ (FinDFA.tupleOptEquivFin a (k + 1) c).val) =
      (P.termDFA t).evalBool u := by
  induction t generalizing u with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · have hdiv : (Encodable.encode (Sum.inr i : Empty ⊕ Fin k)) / 2 = i.val := by
        change (2 * i.val + 1) / 2 = i.val
        omega
      rw [encodeTerm_var, termTable_varCode, hdiv]
      let g : Fin 2 → Fin (k + 1) := ![i.castSucc, Fin.last k]
      have hg : ∀ j : Fin 2, [i.val, k][j.val]'(by fin_cases j <;> simp) = (g j).val := by
        intro j; fin_cases j <;> rfl
      exact FinDFA.pullbackTable_evalTable_of_list P.domainDFA [i.val, k] rfl g hg
        (FinDFA.isTableCode_tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA)
        P.eqDFA (fun v ↦ FinDFA.evalTable_tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA v) u
  | @func m f ts ih =>
    let DT := FinDFA.tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA
    let ET := FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA
    have hDT : FinDFA.IsTableCode a DT :=
      FinDFA.isTableCode_tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA
    have hET : FinDFA.IsTableCode ((a + 1) ^ 2) ET :=
      FinDFA.isTableCode_tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA
    rw [encodeTerm_func, termTable_funcCode, lookupTable_funcTableList P f _]
    let gSym : List ℕ := (List.range m).map (k + 1 + ·) ++ [k]
    let fSym : Fin (m + 1) → Fin (k + 1 + m) :=
      Fin.snoc (fun j : Fin m ↦ Fin.natAdd (k + 1) j) (Fin.castAdd m (Fin.last k))
    have hgSymLen : gSym.length = m + 1 := by simp [gSym]
    have hfSym : ∀ j : Fin (m + 1), gSym[j.val]'(hgSymLen.symm ▸ j.isLt) = (fSym j).val := by
      intro j
      refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · simp [gSym, fSym, Fin.snoc_last]
      · have hlt : r.val < ((List.range m).map (k + 1 + ·)).length := by simp
        simp [gSym, fSym, List.getElem_append_left hlt, Fin.snoc_castSucc]
    let fArg (j : Fin m) : Fin (k + 1) → Fin (k + 1 + m) :=
      Fin.snoc (fun i : Fin k ↦ Fin.castAdd m i.castSucc) (Fin.natAdd (k + 1) j)
    have hfArg : ∀ (j : Fin m) (i : Fin (k + 1)),
        (List.range k ++ [k + 1 + j.val])[i.val]'(by simpa using i.isLt) = (fArg j i).val := by
      intro j i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp [fArg, Fin.snoc_last]
      · simp [fArg, List.getElem_append_left (by simp : r.val < (List.range k).length),
          Fin.snoc_castSucc]
    let subTbls := (List.ofFn fun i : Fin m ↦ encodeTerm (ts i)).map fun x ↦
      termTable DT ET (funcTableList P) a (k, x)
    have hsubLen : subTbls.length = m := by simp [subTbls]
    have hsubCode : ∀ T ∈ subTbls, FinDFA.IsTableCode ((a + 1) ^ (k + 1)) T := by
      intro T hT
      rw [List.mem_map] at hT
      obtain ⟨x, _, rfl⟩ := hT
      exact isTableCode_termTable hDT hET (isTableCode_funcTableList P) x k
    have hsubEval : ∀ (j : Fin m) (v : List (Fin (k + 1) → Option (Fin a))),
        FinDFA.evalTable (subTbls[j.val]'(hsubLen.symm ▸ j.isLt))
            (v.map fun d ↦ (FinDFA.tupleOptEquivFin a (k + 1) d).val) =
          (P.termDFA (ts j)).evalBool v := fun j v ↦ by
      simp only [subTbls, List.getElem_map, List.getElem_ofFn]
      exact ih j v
    exact evalTable_applyJoinProjTable P gSym hgSymLen fSym hfSym (P.funcDFA f)
      (FinDFA.isTableCode_tableOfDFA (FinDFA.tupleOptEquivFin a (m + 1)) (P.funcDFA f))
      (fun v ↦ FinDFA.evalTable_tableOfDFA (FinDFA.tupleOptEquivFin a (m + 1)) (P.funcDFA f) v)
      fArg hfArg (fun j ↦ P.termDFA (ts j)) hsubLen hsubCode hsubEval u

private lemma evalBool_sdiff {γ : Type*} (M₁ M₂ : FinDFA γ) (w : List γ) :
    (M₁.sdiff M₂).evalBool w = (M₁.evalBool w && !(M₂.evalBool w)) :=
  FinDFA.evalBool_prod M₁ M₂ _ w

private lemma evalTable_formulaTable {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {a : ℕ} {M : Type*} [L.Structure M] (P : L.AutomaticPresentation (Fin a) M) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (u : List (Fin k → Option (Fin a))),
      FinDFA.evalTable
          (formulaTable (FinDFA.tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA)
            (FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA)
            (funcTableList P) (relTableList P) a (k, encodeBoundedFormula φ))
          (u.map fun c ↦ (FinDFA.tupleOptEquivFin a k c).val) =
        (P.boundedFormulaDFA φ).evalBool u := by
  let DT := FinDFA.tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA
  let ET := FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA
  have hDT : FinDFA.IsTableCode a DT :=
    FinDFA.isTableCode_tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA
  have hET : FinDFA.IsTableCode ((a + 1) ^ 2) ET :=
    FinDFA.isTableCode_tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA
  intro k φ
  induction φ with
  | falsum =>
    intro u
    rw [encodeBoundedFormula_falsum, formulaTable_falsumCode, FinDFA.evalTable_emptyLangTable]
    rfl
  | @equal k' t₁ t₂ =>
    intro u
    rw [encodeBoundedFormula_equal, formulaTable_equalCode]
    have hT₁ := isTableCode_termTable hDT hET (isTableCode_funcTableList P) (encodeTerm t₁) k'
    have hT₂ := isTableCode_termTable hDT hET (isTableCode_funcTableList P) (encodeTerm t₂) k'
    refine FinDFA.projLastTable_evalTable P.domainDFA
      (FinDFA.isTableCode_prodInterTbl hT₁ hT₂) ((P.termDFA t₁).prodInter (P.termDFA t₂))
      (fun v ↦ ?_) u
    have hvlt : ∀ c ∈ v.map fun d ↦ (FinDFA.tupleOptEquivFin a (k' + 1) d).val,
        c < (a + 1) ^ (k' + 1) := fun c hc ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
      exact (FinDFA.tupleOptEquivFin a (k' + 1) d).isLt
    rw [FinDFA.evalTable_prodInterTbl_of_isTableCode hT₁ hT₂ hvlt,
      evalTable_termTable P t₁ v, evalTable_termTable P t₂ v, FinDFA.evalBool_prodInter]
  | @rel k' m R ts =>
    intro u
    rw [encodeBoundedFormula_rel, formulaTable_relCode, lookupTable_relTableList P R _]
    let gSym : List ℕ := (List.range m).map (k' + ·)
    let fSym : Fin m → Fin (k' + m) := fun j : Fin m ↦ Fin.natAdd k' j
    have hgSymLen : gSym.length = m := by simp [gSym]
    have hfSym : ∀ j : Fin m, gSym[j.val]'(hgSymLen.symm ▸ j.isLt) = (fSym j).val := by
      intro j; simp [gSym, fSym]
    let fArg (j : Fin m) : Fin (k' + 1) → Fin (k' + m) :=
      Fin.snoc (fun i : Fin k' ↦ Fin.castAdd m i) (Fin.natAdd k' j)
    have hfArg : ∀ (j : Fin m) (i : Fin (k' + 1)),
        (List.range k' ++ [k' + j.val])[i.val]'(by simpa using i.isLt) = (fArg j i).val := by
      intro j i
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp [fArg, Fin.snoc_last]
      · simp [fArg, List.getElem_append_left (by simp : r.val < (List.range k').length),
          Fin.snoc_castSucc]
    let subTbls := (List.ofFn fun i : Fin m ↦ encodeTerm (ts i)).map fun x ↦
      termTable DT ET (funcTableList P) a (k', x)
    have hsubLen : subTbls.length = m := by simp [subTbls]
    have hsubCode : ∀ T ∈ subTbls, FinDFA.IsTableCode ((a + 1) ^ (k' + 1)) T := by
      intro T hT
      rw [List.mem_map] at hT
      obtain ⟨x, _, rfl⟩ := hT
      exact isTableCode_termTable hDT hET (isTableCode_funcTableList P) x k'
    have hsubEval : ∀ (j : Fin m) (v : List (Fin (k' + 1) → Option (Fin a))),
        FinDFA.evalTable (subTbls[j.val]'(hsubLen.symm ▸ j.isLt))
            (v.map fun d ↦ (FinDFA.tupleOptEquivFin a (k' + 1) d).val) =
          (P.termDFA (ts j)).evalBool v := fun j v ↦ by
      simp only [subTbls, List.getElem_map, List.getElem_ofFn]
      exact evalTable_termTable P (ts j) v
    exact evalTable_applyJoinProjTable P gSym hgSymLen fSym hfSym (P.relDFA R)
      (FinDFA.isTableCode_tableOfDFA (FinDFA.tupleOptEquivFin a m) (P.relDFA R))
      (fun v ↦ FinDFA.evalTable_tableOfDFA (FinDFA.tupleOptEquivFin a m) (P.relDFA R) v)
      fArg hfArg (fun j ↦ P.termDFA (ts j)) hsubLen hsubCode hsubEval u
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    intro u
    rw [encodeBoundedFormula_imp, formulaTable_impCode]
    have hdom := FinDFA.isTableCode_validDomainTable a k' hDT
    have hF₁ := isTableCode_formulaTable hDT hET (isTableCode_funcTableList P)
      (isTableCode_relTableList P) (k', encodeBoundedFormula φ₁)
    have hF₂ := isTableCode_formulaTable hDT hET (isTableCode_funcTableList P)
      (isTableCode_relTableList P) (k', encodeBoundedFormula φ₂)
    have hult : ∀ c ∈ u.map fun d ↦ (FinDFA.tupleOptEquivFin a k' d).val, c < (a + 1) ^ k' :=
      fun c hc ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact (FinDFA.tupleOptEquivFin a k' d).isLt
    rw [FinDFA.evalTable_prodUnionTbl_of_isTableCode
        (FinDFA.isTableCode_sdiffTbl hdom hF₁) hF₂ hult,
      FinDFA.evalTable_sdiffTbl_of_isTableCode hdom hF₁ hult, FinDFA.validDomainTable_evalTable,
      ih₁ u, ih₂ u]
    dsimp only [AutomaticPresentation.boundedFormulaDFA]
    rw [FinDFA.evalBool_prodUnion, evalBool_sdiff]
  | @all k' φ ih =>
    intro u
    rw [encodeBoundedFormula_all, formulaTable_allCode]
    have hdom := FinDFA.isTableCode_validDomainTable a k' hDT
    have hdom1 := FinDFA.isTableCode_validDomainTable a (k' + 1) hDT
    have hF := isTableCode_formulaTable hDT hET (isTableCode_funcTableList P)
      (isTableCode_relTableList P) (k' + 1, encodeBoundedFormula φ)
    have hprojCode := FinDFA.isTableCode_projLastTable (n := k')
      (FinDFA.sdiffTbl (FinDFA.validDomainTable DT a (k' + 1))
        (formulaTable DT ET (funcTableList P) (relTableList P) a (k' + 1, encodeBoundedFormula φ))
        ((a + 1) ^ (k' + 1))) hDT
    have hult : ∀ c ∈ u.map fun d ↦ (FinDFA.tupleOptEquivFin a k' d).val, c < (a + 1) ^ k' :=
      fun c hc ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact (FinDFA.tupleOptEquivFin a k' d).isLt
    rw [FinDFA.evalTable_sdiffTbl_of_isTableCode hdom hprojCode hult,
      FinDFA.validDomainTable_evalTable]
    have hproj : FinDFA.evalTable (FinDFA.projLastTable DT a k'
          (FinDFA.sdiffTbl (FinDFA.validDomainTable DT a (k' + 1))
            (formulaTable DT ET (funcTableList P) (relTableList P) a
              (k' + 1, encodeBoundedFormula φ))
            ((a + 1) ^ (k' + 1))))
          (u.map fun c ↦ (FinDFA.tupleOptEquivFin a k' c).val) =
        (FinDFA.projLastConv P.domainDFA
          ((FinDFA.validDomainConv P.domainDFA (k' + 1)).sdiff
            (P.boundedFormulaDFA φ))).evalBool u := by
      refine FinDFA.projLastTable_evalTable P.domainDFA (FinDFA.isTableCode_sdiffTbl hdom1 hF)
        ((FinDFA.validDomainConv P.domainDFA (k' + 1)).sdiff (P.boundedFormulaDFA φ))
        (fun v ↦ ?_) u
      have hvlt : ∀ c ∈ v.map fun d ↦ (FinDFA.tupleOptEquivFin a (k' + 1) d).val,
          c < (a + 1) ^ (k' + 1) := fun c hc ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
        exact (FinDFA.tupleOptEquivFin a (k' + 1) d).isLt
      rw [FinDFA.evalTable_sdiffTbl_of_isTableCode hdom1 hF hvlt, FinDFA.validDomainTable_evalTable,
        ih v, evalBool_sdiff]
    rw [hproj]
    dsimp only [AutomaticPresentation.boundedFormulaDFA]
    rw [evalBool_sdiff]

end EffectiveCompiler

section KhoussainovNerode

/-- **Khoussainov--Nerode Theorem (1995)**: the complete first-order theory `L.completeTheory M` of
any nonempty automatic `L`-structure `M` in a finite computable language `L` is decidable. -/
theorem isDecidable_completeTheory_of_automatic {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {M : Type*} [Nonempty M] [L.Structure M] (hM : L.IsAutomaticStructure M) :
    (L.completeTheory M).IsDecidable := by
  classical
  obtain ⟨a, ⟨P⟩⟩ := hM
  let DT := FinDFA.tableOfDFA (_root_.Equiv.refl (Fin a)) P.domainDFA
  let ET := FinDFA.tableOfDFA (FinDFA.tupleOptEquivFin a 2) P.eqDFA
  let FT := funcTableList P
  let RT := relTableList P
  have hevalPrim : Primrec fun c : ℕ ↦ FinDFA.evalTable (formulaTable DT ET FT RT a (0, c)) [] :=
    FinDFA.primrec_evalTable.comp
      ((primrec_formulaTable DT ET FT RT a).comp ((Primrec.const 0).pair Primrec.id))
      (Primrec.const ([] : List ℕ))
  have hpred : ComputablePred fun c : ℕ ↦
      isSentenceCode L c ∧ FinDFA.evalTable (formulaTable DT ET FT RT a (0, c)) [] = true :=
    Computable.computablePred
      ((Primrec.and.to_comp.comp (computablePred_isSentenceCode L).decide
        hevalPrim.to_comp).of_eq fun c ↦ by
        cases FinDFA.evalTable (formulaTable DT ET FT RT a (0, c)) [] <;> simp)
  rw [(Theory.completeTheory_isDeductivelyClosed M).isDecidable_iff]
  refine hpred.of_eq fun c ↦ ?_
  rw [theoryCodes_iff]
  constructor
  · rintro ⟨⟨σ, rfl⟩, heval⟩
    refine ⟨σ, Language.mem_completeTheory.mpr ?_, rfl⟩
    have hsat : (P.boundedFormulaDFA σ).evalBool [] = true := by
      simpa only [← evalTable_formulaTable P σ ([] : List (Fin 0 → Option (Fin a))),
        List.map_nil, encodeSentence_def, encodeFormula_def] using heval
    rw [← FinDFA.mem_accepts_iff, P.accepts_boundedFormulaDFA σ,
      _root_.Language.mem_convolveSet_iff] at hsat
    obtain ⟨w, ⟨hw, hreal⟩, _⟩ := hsat
    change BoundedFormula.Realize σ default default
    rwa [Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) fun i ↦ P.evalWord ⟨w i, hw i⟩]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨⟨σ, rfl⟩, ?_⟩
    rw [Language.mem_completeTheory] at hσ
    change BoundedFormula.Realize σ default default at hσ
    have hmem : [] ∈ (P.boundedFormulaDFA σ).accepts := by
      rw [P.accepts_boundedFormulaDFA σ, _root_.Language.mem_convolveSet_iff]
      refine ⟨Fin.elim0, ⟨fun i ↦ i.elim0, ?_⟩, List.convolveTuple_zero Fin.elim0⟩
      rwa [Subsingleton.elim (Empty.elim : Empty → M) default,
        Subsingleton.elim (fun i ↦ P.evalWord ⟨Fin.elim0 i, i.elim0⟩) default]
    rw [FinDFA.mem_accepts_iff,
      ← evalTable_formulaTable P σ ([] : List (Fin 0 → Option (Fin a)))] at hmem
    simpa only [List.map_nil, encodeSentence_def, encodeFormula_def] using hmem

/-- **Khoussainov--Nerode Theorem for injective presentations**: the complete first-order theory
`L.completeTheory M` of any nonempty injective-automatic `L`-structure `M` in a finite computable
language `L` is decidable. -/
theorem isDecidable_completeTheory_of_injectiveAutomatic {L : Language.{0, 0}}
    [ComputableLanguage L] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {M : Type*} [Nonempty M] [L.Structure M] (hM : L.IsInjectiveAutomaticStructure M) :
    (L.completeTheory M).IsDecidable :=
  isDecidable_completeTheory_of_automatic hM.isAutomaticStructure

/-- Non-automaticity criterion: any nonempty `L`-structure `M` in a finite computable language `L`
whose complete theory `L.completeTheory M` is undecidable is not automatic. -/
theorem not_isAutomaticStructure_of_isUndecidable_completeTheory {L : Language.{0, 0}}
    [ComputableLanguage L] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {M : Type*} [Nonempty M] [L.Structure M] (hM : (L.completeTheory M).IsUndecidable) :
    ¬ L.IsAutomaticStructure M :=
  fun hauto ↦ (Theory.isUndecidable_iff _).mp hM (isDecidable_completeTheory_of_automatic hauto)

/-- Non-automaticity criterion via the Diophantine problem: if the Diophantine problem over a
nonempty `L`-structure `M` in a finite computable language `L` is undecidable, then `M` is not
automatic. -/
theorem not_isAutomaticStructure_of_not_isDecidableDiophantine {L : Language.{0, 0}}
    [ComputableLanguage L] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {M : Type*} [Nonempty M] [L.Structure M] (hM : ¬ L.IsDecidableDiophantine M) :
    ¬ L.IsAutomaticStructure M :=
  not_isAutomaticStructure_of_isUndecidable_completeTheory
    (isUndecidable_completeTheory_of_not_isDecidableDiophantine hM)

/-- Non-automaticity criterion via the pure-equational Diophantine problem: if the pure-equational
Diophantine problem over a nonempty `L`-structure `M` in a finite computable language `L` is
undecidable, then `M` is not automatic. -/
theorem not_isAutomaticStructure_of_not_isDecidableEqDiophantine {L : Language.{0, 0}}
    [ComputableLanguage L] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {M : Type*} [Nonempty M] [L.Structure M] (hM : ¬ L.IsDecidableEqDiophantine M) :
    ¬ L.IsAutomaticStructure M :=
  not_isAutomaticStructure_of_isUndecidable_completeTheory
    (isUndecidable_completeTheory_of_not_isDecidableEqDiophantine hM)

/-- Non-injective-automaticity criterion via the Diophantine problem: if the Diophantine problem
over a nonempty `L`-structure `M` in a finite computable language `L` is undecidable, then `M` is
not injective-automatic. -/
theorem not_isInjectiveAutomaticStructure_of_not_isDecidableDiophantine {L : Language.{0, 0}}
    [ComputableLanguage L] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {M : Type*} [Nonempty M] [L.Structure M] (hM : ¬ L.IsDecidableDiophantine M) :
    ¬ L.IsInjectiveAutomaticStructure M :=
  fun hinj ↦ not_isAutomaticStructure_of_not_isDecidableDiophantine hM hinj.isAutomaticStructure

/-- Non-injective-automaticity criterion via the pure-equational Diophantine problem: if the
pure-equational Diophantine problem over a nonempty `L`-structure `M` in a finite computable
language `L` is undecidable, then `M` is not injective-automatic. -/
theorem not_isInjectiveAutomaticStructure_of_not_isDecidableEqDiophantine {L : Language.{0, 0}}
    [ComputableLanguage L] [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {M : Type*} [Nonempty M] [L.Structure M] (hM : ¬ L.IsDecidableEqDiophantine M) :
    ¬ L.IsInjectiveAutomaticStructure M :=
  fun hinj ↦ not_isAutomaticStructure_of_not_isDecidableEqDiophantine hM hinj.isAutomaticStructure

/-- Non-vacuity witness: `Language.empty.completeTheory PUnit` is decidable by applying
`isDecidable_completeTheory_of_automatic` to the finite-structure presentation on `PUnit`. -/
theorem isDecidable_completeTheory_of_automatic_punit :
    (@Language.completeTheory Language.empty PUnit.{1} Language.emptyStructure).IsDecidable := by
  let _ : Language.empty.Structure PUnit.{1} := Language.emptyStructure
  let _ : Finite (Σ n, Language.empty.Functions n) := Finite.of_equiv Empty
    ⟨fun e ↦ e.elim, fun ⟨_, e⟩ ↦ e.elim, fun e ↦ e.elim, fun ⟨_, e⟩ ↦ e.elim⟩
  let _ : Finite (Σ n, Language.empty.Relations n) := Finite.of_equiv Empty
    ⟨fun e ↦ e.elim, fun ⟨_, e⟩ ↦ e.elim, fun e ↦ e.elim, fun ⟨_, e⟩ ↦ e.elim⟩
  exact isDecidable_completeTheory_of_automatic (isAutomaticStructure_of_fintype Language.empty _)

/-- Non-vacuity witness: `Language.order.completeTheory (Fin 2)` is decidable by applying
`isDecidable_completeTheory_of_automatic` to the finite-structure presentation on `Fin 2`. -/
theorem isDecidable_completeTheory_of_automatic_fin_two :
    (@Language.completeTheory Language.order (Fin 2)
      (Language.orderStructure (Fin 2))).IsDecidable := by
  let _ : Language.order.Structure (Fin 2) := Language.orderStructure (Fin 2)
  let _ : Finite (Σ n, Language.order.Functions n) := Finite.of_equiv Empty
    ⟨fun e ↦ e.elim, fun ⟨_, e⟩ ↦ e.elim, fun e ↦ e.elim, fun ⟨_, e⟩ ↦ e.elim⟩
  let _ : Finite (Σ n, Language.order.Relations n) :=
    Finite.of_equiv Unit ⟨fun _ ↦ ⟨2, .le⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨n, r⟩ ↦ by
      cases r; rfl⟩
  exact isDecidable_completeTheory_of_automatic (isAutomaticStructure_of_fintype Language.order _)

end KhoussainovNerode

end FirstOrder.Language
