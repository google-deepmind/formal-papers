module

public import PaperLib.ModelTheory.SequentialTheory.KripkePlatekOrdinals
public import PaperLib.ModelTheory.SequentialTheory.TheoryR

import PaperLib.ModelTheory.SequentialTheory.Sequential
import TauCeti.ModelTheory.Semantics

/-!
# Interpretation of $\mathsf{Q}$ and $\mathsf{R}$ on Finite Ordinals in $\mathsf{KP}$

This module constructs `FirstOrder.SetTheory.finOrdinalInterp`, the canonical syntactic
interpretation of `Language.arithmetic` on the finite von Neumann ordinals inside models of
`FirstOrder.SetTheory.kripkePlatekTheory`:

1. **Interpretation of Robinson's $\mathsf{Q}$ and $\mathsf{R}$**:
   `kripkePlatekTheory_interpretsVia_robinsonQ`, `kripkePlatekTheory_interpretsVia_theoryR`, and
   `kripkePlatekTheory_interprets_theoryR`.
2. **Canonical finite ordinals**: `evalFinOrd M n` in any model `M ⊨ kripkePlatekTheory`,
   matching `Arithmetic.evalNumeral` on the interpreted quotient (`proj_evalFinOrd_eq_evalNumeral`),
   injectivity `evalFinOrd_inj`, and membership characterization `mem_evalFinOrd_iff`.
3. **Universe-polymorphic strong and functional representability**: `repPred1`, `repPred2`,
   `repPred3`, and `repFun1` translating computable predicates and functions via `finOrdinalInterp`
   into `Language.setTheory` formulas over `isFiniteOrdinalFormula`.

## Main declarations

- `FirstOrder.SetTheory.finOrdinalInterp`, `FirstOrder.SetTheory.mem_domSet_finOrdinalInterp_iff`:
  canonical interpretation of `Language.arithmetic` on finite ordinals.
- `FirstOrder.SetTheory.kripkePlatekTheory_interpretsVia_robinsonQ`,
  `FirstOrder.SetTheory.kripkePlatekTheory_interpretsVia_theoryR`,
  `FirstOrder.SetTheory.kripkePlatekTheory_interprets_theoryR`: interpretability of $\mathsf{Q}$
  and $\mathsf{R}$ in $\mathsf{KP}$.
- `FirstOrder.SetTheory.evalFinOrd`, `FirstOrder.SetTheory.evalFinOrd_inj`,
  `FirstOrder.SetTheory.mem_evalFinOrd_iff`: standard finite von Neumann ordinals in $\mathsf{KP}$.
- `FirstOrder.SetTheory.repPred1`, `FirstOrder.SetTheory.repPred2`,
  `FirstOrder.SetTheory.repPred3`, `FirstOrder.SetTheory.repFun1`: universe-polymorphic strong
  and functional representability of computable predicates and functions in $\mathsf{KP}$.

## References

* Philippe Balbiani, Çigdem Gencer, *Four intuitionistic modal connectives*, arXiv:2606.07348
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

section SatHelpers

private abbrev memM {M : Type*} [Language.setTheory.Structure M] (x y : M) : Prop :=
  Structure.RelMap Language.setTheory.memSymb ![x, y]

private lemma fin_snoc_default1 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : L.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 1) (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 2) (t₀ t₁ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {L : Language} {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty 3) (t₀ t₁ t₂ : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

end SatHelpers

/-! ### 1. Interpretation of $\mathsf{Q}$ and $\mathsf{R}$ on Finite Ordinals -/

section KPInterpretationR

/-- Variable-relabeling map for `closeToFree` over `k + n` bound variables. -/
def closeToFreeVar {k : ℕ} {α : Type*} (v : Fin k → α) :
    ∀ {n : ℕ}, Empty ⊕ Fin (k + n) → α ⊕ Fin n
  | _, .inl e => e.elim
  | _, .inr j =>
    if h : j.val < k then Sum.inl (v ⟨j.val, h⟩) else Sum.inr ⟨j.val - k, by omega⟩

private lemma realize_closeToFreeVar {M : Type*} [Language.setTheory.Structure M]
    {k n : ℕ} {α : Type*} (v : Fin k → α) (xs : α → M) (ys : Fin n → M)
    (t : Language.setTheory.Term (Empty ⊕ Fin (k + n))) :
    (t.relabel (closeToFreeVar v)).realize (Sum.elim xs ys) =
      t.realize (Sum.elim Empty.elim fun j : Fin (k + n) ↦
        if h : j.val < k then xs (v ⟨j.val, h⟩) else ys ⟨j.val - k, by omega⟩) := by
  induction t with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · dsimp [Term.realize_relabel, closeToFreeVar]
      split_ifs <;> rfl
  | func f _ => exact f.elim

/-- Auxiliary relabeling for `closeToFree` over `k + n` bound variables. -/
def closeToFreeAux {k : ℕ} {α : Type*} (v : Fin k → α) :
    ∀ {n : ℕ}, Language.setTheory.BoundedFormula Empty (k + n) →
      Language.setTheory.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.relabel (closeToFreeVar v)) (t₂.relabel (closeToFreeVar v))
  | _, .rel R ts => .rel R (fun i ↦ (ts i).relabel (closeToFreeVar v))
  | _, .imp φ₁ φ₂ => .imp (closeToFreeAux v φ₁) (closeToFreeAux v φ₂)
  | n, .all φ => .all (closeToFreeAux (n := n + 1) v φ)

private lemma realize_closeToFreeAux {M : Type*} [Language.setTheory.Structure M]
    {k : ℕ} {α : Type*} (v : Fin k → α) (xs : α → M) :
    ∀ {n : ℕ} (φ : Language.setTheory.BoundedFormula Empty (k + n)) (ys : Fin n → M),
      (closeToFreeAux v φ).Realize xs ys ↔
        φ.Realize Empty.elim (fun j : Fin (k + n) ↦
          if h : j.val < k then xs (v ⟨j.val, h⟩) else ys ⟨j.val - k, by omega⟩)
  | _, .falsum, _ => by simp [closeToFreeAux, BoundedFormula.Realize]
  | _, .equal t₁ t₂, ys => by
    simp only [closeToFreeAux, BoundedFormula.Realize, realize_closeToFreeVar]
  | _, .rel R ts, ys => by
    simp only [closeToFreeAux, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (Structure.RelMap R)
      (funext fun i ↦ realize_closeToFreeVar v xs ys _))
  | n, .imp φ₁ φ₂, ys => by
    simp only [closeToFreeAux, BoundedFormula.realize_imp, realize_closeToFreeAux v xs φ₁ ys,
      realize_closeToFreeAux v xs φ₂ ys]
  | n, .all φ, ys => by
    simp only [closeToFreeAux, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ (realize_closeToFreeAux v xs φ (Fin.snoc ys a)).trans ?_
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun j ↦ ?_))
    refine Fin.lastCases ?_ ?_ j
    · erw [Fin.snoc_last]
      have hnk : ¬ (↑(Fin.last (k + n)) < k) := by simp
      erw [dite_eq_right hnk]
      have hfl : (⟨↑(Fin.last (k + n)) - k, by
          have hl := (Fin.last (k + n)).isLt
          simp only [Fin.val_last] at hl ⊢; omega⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp)
      simpa using congrArg (Fin.snoc ys a) hfl
    · intro i
      erw [Fin.snoc_castSucc]
      by_cases hik : i.val < k
      · have hik' : (Fin.castSucc i).val < k := by simpa using hik
        rw [dite_eq_left hik', dite_eq_left hik]
        exact congrArg (fun x ↦ xs (v x)) (Fin.ext (by simp))
      · have hik' : ¬ (Fin.castSucc i).val < k := by simpa using hik
        have hilt : i.val - k < n := by
          have hi := i.isLt; simp only [Nat.add_eq] at hi; omega
        rw [dite_eq_right hik', dite_eq_right hik]
        have hcs : (⟨(Fin.castSucc i).val - k, by
            have hi := i.isLt; simp only [Fin.val_castSucc, Nat.add_eq] at hi ⊢; omega⟩ :
            Fin (n + 1)) = Fin.castSucc ⟨i.val - k, hilt⟩ :=
          Fin.ext (by simp)
        rw [hcs, Fin.snoc_castSucc]

/-- Close the bound variables of a `Language.setTheory` formula into free variables indexed by
`v : Fin k → α`. -/
def closeToFree {k : ℕ} {α : Type*} (φ : Language.setTheory.BoundedFormula Empty k)
    (v : Fin k → α) : Language.setTheory.BoundedFormula α 0 :=
  closeToFreeAux v (n := 0) φ

private lemma realize_closeToFree {M : Type*} [Language.setTheory.Structure M] {k : ℕ} {α : Type*}
    (φ : Language.setTheory.BoundedFormula Empty k) (v : Fin k → α) (xs : α → M) :
    (closeToFree φ v).Realize xs default ↔ φ.Realize Empty.elim (fun i ↦ xs (v i)) := by
  rw [closeToFree, realize_closeToFreeAux]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ dite_eq_left i.isLt))

/-- Formula `&0 = 1` (unique successor of the empty set), `IsLevyDelta0`. -/
def isOneFormula : Language.setTheory.BoundedFormula Empty 1 :=
  bdExMem (&0) (isEmptyFormula.substBound ![&1] ⊓ isSuccFormula.substBound ![&1, &0])

theorem isOneFormula_def :
    isOneFormula =
      bdExMem (&0) (isEmptyFormula.substBound ![&1] ⊓ isSuccFormula.substBound ![&1, &0]) := rfl

theorem isLevyDelta0_isOneFormula : isOneFormula.IsLevyDelta0 :=
  .bdExMem _ ((isLevyDelta0_substBound isLevyDelta0_isEmptyFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_isSuccFormula _))

@[simp, grind =] theorem realize_isOneFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x : M) :
    isOneFormula.Realize Empty.elim ![x] ↔
      ∃ e : M, (∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) ∧
        isSuccFormula.Realize Empty.elim ![e, x] := by
  simp only [isOneFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst1,
    realize_subst2, realize_bvar_M, realize_isEmptyFormula_iff]
  exact ⟨fun ⟨e, _, he, hs⟩ ↦ ⟨e, he, hs⟩,
    fun ⟨e, he, hs⟩ ↦ ⟨e, ((realize_isSuccFormula_iff e x).1 hs e).2 (Or.inr rfl), he, hs⟩⟩

/-- Canonical interpretation of `Language.arithmetic` on the finite ordinals of a model of
`kripkePlatekTheory`. -/
def finOrdinalInterp : Language.setTheory.SyntacticInterpretation Language.arithmetic where
  domFormula := closeToFree isFiniteOrdinalFormula id
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula {m} f := match m, f with
    | 0, .inl .zero => closeToFree isEmptyFormula (fun _ ↦ Sum.inr 0)
    | 0, .inl .one => closeToFree isOneFormula (fun _ ↦ Sum.inr 0)
    | 2, .inl .add => closeToFree addFormula ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
    | 2, .inl .mul => closeToFree mulFormula ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
    | _, .inr f => f.elim
  relFormula {m} R := match m, R with
    | 2, .inr .le => closeToFree (memFormula (&0) (&1) ⊔ (&0 =' &1)) id
    | _, .inl r => r.elim

theorem finOrdinalInterp_domFormula :
    finOrdinalInterp.domFormula = closeToFree isFiniteOrdinalFormula id := rfl

theorem finOrdinalInterp_eqFormula :
    finOrdinalInterp.eqFormula = (Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)) := rfl

private lemma realize_finOrdinalInterp_zero {M : Type*} [Language.setTheory.Structure M]
    (zs : Fin 0 → M) (y : M) :
    (finOrdinalInterp.funFormula Arithmetic.zeroFunc).Realize
        (Sum.elim zs (fun _ ↦ y)) default ↔
      ∀ z : M, ¬ memM z y := by
  change (closeToFree isEmptyFormula (fun _ ↦ Sum.inr 0)).Realize _ default ↔ _
  rw [realize_closeToFree (M := M)]
  have hv : (fun _ : Fin 1 ↦ Sum.elim zs (fun _ : Fin 1 ↦ y) (Sum.inr 0)) = ![y] := by
    ext i; fin_cases i; rfl
  exact (iff_of_eq (congrArg (isEmptyFormula.Realize Empty.elim) hv)).trans
    (realize_isEmptyFormula_iff y)

private lemma realize_finOrdinalInterp_one {M : Type*} [Language.setTheory.Structure M]
    (zs : Fin 0 → M) (y : M) :
    (finOrdinalInterp.funFormula Arithmetic.oneFunc).Realize
        (Sum.elim zs (fun _ ↦ y)) default ↔
      isOneFormula.Realize Empty.elim ![y] := by
  change (closeToFree isOneFormula (fun _ ↦ Sum.inr 0)).Realize _ default ↔ _
  rw [realize_closeToFree (M := M)]
  have hv : (fun _ : Fin 1 ↦ Sum.elim zs (fun _ : Fin 1 ↦ y) (Sum.inr 0)) = ![y] := by
    ext i; fin_cases i; rfl
  exact iff_of_eq (congrArg (isOneFormula.Realize Empty.elim) hv)

private lemma realize_finOrdinalInterp_add {M : Type*} [Language.setTheory.Structure M]
    (zs : Fin 2 → M) (y : M) :
    (finOrdinalInterp.funFormula Arithmetic.addFunc).Realize
        (Sum.elim zs (fun _ ↦ y)) default ↔
      addFormula.Realize Empty.elim ![zs 0, zs 1, y] := by
  change (closeToFree addFormula ![Sum.inl 0, Sum.inl 1, Sum.inr 0]).Realize _ default ↔ _
  rw [realize_closeToFree (M := M)]
  have hv : (fun i : Fin 3 ↦
      Sum.elim zs (fun _ : Fin 1 ↦ y) (![Sum.inl 0, Sum.inl 1, Sum.inr 0] i)) =
      ![zs 0, zs 1, y] := by
    ext i; fin_cases i <;> rfl
  exact iff_of_eq (congrArg (addFormula.Realize Empty.elim) hv)

private lemma realize_finOrdinalInterp_mul {M : Type*} [Language.setTheory.Structure M]
    (zs : Fin 2 → M) (y : M) :
    (finOrdinalInterp.funFormula Arithmetic.mulFunc).Realize
        (Sum.elim zs (fun _ ↦ y)) default ↔
      mulFormula.Realize Empty.elim ![zs 0, zs 1, y] := by
  change (closeToFree mulFormula ![Sum.inl 0, Sum.inl 1, Sum.inr 0]).Realize _ default ↔ _
  rw [realize_closeToFree (M := M)]
  have hv : (fun i : Fin 3 ↦
      Sum.elim zs (fun _ : Fin 1 ↦ y) (![Sum.inl 0, Sum.inl 1, Sum.inr 0] i)) =
      ![zs 0, zs 1, y] := by
    ext i; fin_cases i <;> rfl
  exact iff_of_eq (congrArg (mulFormula.Realize Empty.elim) hv)

private lemma realize_finOrdinalInterp_le {M : Type*} [Language.setTheory.Structure M]
    (zs : Fin 2 → M) :
    (finOrdinalInterp.relFormula (Language.leSymb : Language.arithmetic.Relations 2)).Realize
        zs default ↔
      memM (zs 0) (zs 1) ∨ zs 0 = zs 1 := by
  change (closeToFree (memFormula (&0) (&1) ⊔ (&0 =' &1)) id).Realize zs default ↔ _
  rw [realize_closeToFree (M := M)]
  simp only [BoundedFormula.realize_sup, realize_memFormula, BoundedFormula.realize_bdEqual,
    realize_bvar_M]
  rfl

@[grind =] theorem mem_domSet_finOrdinalInterp_iff {M : Type*}
    [Language.setTheory.Structure M] (x : M) :
    x ∈ finOrdinalInterp.domSet M ↔ isFiniteOrdinalFormula.Realize Empty.elim ![x] := by
  rw [SyntacticInterpretation.mem_domSet_iff, finOrdinalInterp_domFormula, realize_closeToFree]
  exact iff_of_eq (congrArg (isFiniteOrdinalFormula.Realize Empty.elim)
    (funext fun i ↦ by fin_cases i; rfl))

/-- `finOrdinalInterp` is valid in every model of `kripkePlatekTheory`. -/
theorem finOrdinalInterp_validIn (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] : finOrdinalInterp.ValidIn M := by
  obtain ⟨e, he⟩ := kp_empty (M := M)
  have he_fin : e ∈ finOrdinalInterp.domSet M :=
    (mem_domSet_finOrdinalInterp_iff e).2 (isFiniteOrdinal_empty he)
  have hzero_uniq : ∀ {e₁ e₂ : M}, (∀ z, ¬ memM z e₁) → (∀ z, ¬ memM z e₂) → e₁ = e₂ :=
    fun h1 h2 ↦ kp_ext fun z ↦ ⟨fun h ↦ absurd h (h1 z), fun h ↦ absurd h (h2 z)⟩
  refine ⟨⟨e, he_fin⟩, ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro m f zs hzs
    rcases f with f | f
    · cases f with
      | zero => exact ⟨e, he_fin, (realize_finOrdinalInterp_zero zs e).2 he⟩
      | one =>
        obtain ⟨o, ho⟩ := kp_succ e
        have hos : isSuccFormula.Realize Empty.elim ![e, o] :=
          (realize_isSuccFormula_iff e o).2 ho
        exact ⟨o, (mem_domSet_finOrdinalInterp_iff o).2
          (isFiniteOrdinal_succ (isFiniteOrdinal_empty he) hos),
          (realize_finOrdinalInterp_one zs o).2
            ((realize_isOneFormula_iff o).2 ⟨e, he, hos⟩)⟩
      | add =>
        obtain ⟨c, hc, hadd⟩ := addFormula_exists
          ((mem_domSet_finOrdinalInterp_iff (zs 0)).1 (hzs 0))
          ((mem_domSet_finOrdinalInterp_iff (zs 1)).1 (hzs 1))
        exact ⟨c, (mem_domSet_finOrdinalInterp_iff c).2 hc,
          (realize_finOrdinalInterp_add zs c).2 hadd⟩
      | mul =>
        obtain ⟨c, hc, hmul⟩ := mulFormula_exists
          ((mem_domSet_finOrdinalInterp_iff (zs 0)).1 (hzs 0))
          ((mem_domSet_finOrdinalInterp_iff (zs 1)).1 (hzs 1))
        exact ⟨c, (mem_domSet_finOrdinalInterp_iff c).2 hc,
          (realize_finOrdinalInterp_mul zs c).2 hmul⟩
    · exact f.elim
  · intro m f zs hzs y₁ y₂ _ _ h₁ h₂
    change y₁ = y₂
    rcases f with f | f
    · cases f with
      | zero =>
        exact hzero_uniq
          ((realize_finOrdinalInterp_zero zs y₁).1 h₁)
          ((realize_finOrdinalInterp_zero zs y₂).1 h₂)
      | one =>
        obtain ⟨e₁, he₁, hs₁⟩ := (realize_isOneFormula_iff y₁).1
          ((realize_finOrdinalInterp_one zs y₁).1 h₁)
        obtain ⟨e₂, he₂, hs₂⟩ := (realize_isOneFormula_iff y₂).1
          ((realize_finOrdinalInterp_one zs y₂).1 h₂)
        obtain rfl := hzero_uniq he₁ he₂
        exact kp_ext fun z ↦ ((realize_isSuccFormula_iff e₁ y₁).1 hs₁ z).trans
          ((realize_isSuccFormula_iff e₁ y₂).1 hs₂ z).symm
      | add =>
        exact addFormula_unique ((mem_domSet_finOrdinalInterp_iff _).1 (hzs 1))
          ((realize_finOrdinalInterp_add zs y₁).1 h₁)
          ((realize_finOrdinalInterp_add zs y₂).1 h₂)
      | mul =>
        exact mulFormula_unique ((mem_domSet_finOrdinalInterp_iff _).1 (hzs 0))
          ((mem_domSet_finOrdinalInterp_iff _).1 (hzs 1))
          ((realize_finOrdinalInterp_mul zs y₁).1 h₁)
          ((realize_finOrdinalInterp_mul zs y₂).1 h₂)
    · exact f.elim
  · intro m f zs₁ zs₂ y₁ y₂ _ _ _ _ heq_zs heq_y h₁
    have hzs : zs₁ = zs₂ := funext fun i ↦ by
      have hi := heq_zs i
      simp only [finOrdinalInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inl, Fin.cases_zero] at hi
      exact hi
    have hy : y₁ = y₂ := by
      simp only [finOrdinalInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inl, Fin.cases_zero] at heq_y
      exact heq_y
    subst hzs; subst hy; exact h₁
  · intro m R zs₁ zs₂ _ _ heq_zs h₁
    have hzs : zs₁ = zs₂ := funext fun i ↦ by
      have hi := heq_zs i
      simp only [finOrdinalInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
        Sum.elim_inl, Fin.cases_zero] at hi
      exact hi
    subst hzs; exact h₁

/-- The interpreted quotient of `finOrdinalInterp` in any model of `kripkePlatekTheory` models
Robinson's `robinsonQ`. -/
theorem finOrdinalInterp_models_robinsonQ (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    let hV := finOrdinalInterp_validIn M
    let _ := hV.quotientStructure
    finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.robinsonQ := by
  intro hV _
  let Q := finOrdinalInterp.InterpretedQuotient M hV.equivalence
  have hI : finOrdinalInterp.Interprets M Q hV.proj := hV.interprets_quotient
  have hdom : ∀ q : Q, ∃ x : M, isFiniteOrdinalFormula.Realize Empty.elim ![x] ∧ hV.proj x = q :=
    fun q ↦ let ⟨x, hx, hxq⟩ := hI.surjOn_dom q
      ⟨x, (mem_domSet_finOrdinalInterp_iff x).1 hx, hxq⟩
  have hinj : ∀ {x y : M}, isFiniteOrdinalFormula.Realize Empty.elim ![x] →
      isFiniteOrdinalFormula.Realize Empty.elim ![y] → hV.proj x = hV.proj y → x = y := by
    intro x y hx hy heq
    have h := (hI.eqFormula_iff ((mem_domSet_finOrdinalInterp_iff x).2 hx)
      ((mem_domSet_finOrdinalInterp_iff y).2 hy)).2 heq
    simp only [finOrdinalInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl, Fin.cases_zero] at h
    exact h
  have hzero_iff : ∀ {x : M}, isFiniteOrdinalFormula.Realize Empty.elim ![x] →
      (hV.proj x = Structure.funMap Arithmetic.zeroFunc ![] ↔ ∀ z : M, ¬ memM z x) := by
    intro x hx
    have h := hI.funFormula_iff Arithmetic.zeroFunc ![] x (fun i ↦ i.elim0)
      ((mem_domSet_finOrdinalInterp_iff x).2 hx)
    rw [show hV.proj ∘ ![] = ![] from Subsingleton.elim _ _, eq_comm] at h
    rw [realize_finOrdinalInterp_zero] at h
    exact h.symm
  have hone_iff : ∀ {x : M}, isFiniteOrdinalFormula.Realize Empty.elim ![x] →
      (hV.proj x = Structure.funMap Arithmetic.oneFunc ![] ↔
        isOneFormula.Realize Empty.elim ![x]) := by
    intro x hx
    have h := hI.funFormula_iff Arithmetic.oneFunc ![] x (fun i ↦ i.elim0)
      ((mem_domSet_finOrdinalInterp_iff x).2 hx)
    rw [show hV.proj ∘ ![] = ![] from Subsingleton.elim _ _, eq_comm] at h
    rw [realize_finOrdinalInterp_one] at h
    exact h.symm
  have hadd_iff : ∀ {a b c : M}, isFiniteOrdinalFormula.Realize Empty.elim ![a] →
      isFiniteOrdinalFormula.Realize Empty.elim ![b] →
      isFiniteOrdinalFormula.Realize Empty.elim ![c] →
      (Structure.funMap Arithmetic.addFunc ![hV.proj a, hV.proj b] = hV.proj c ↔
        addFormula.Realize Empty.elim ![a, b, c]) := by
    intro a b c ha hb hc
    have h := hI.funFormula_iff Arithmetic.addFunc ![a, b] c
      (fun i ↦ by fin_cases i <;> exact (mem_domSet_finOrdinalInterp_iff _).2 ‹_›)
      ((mem_domSet_finOrdinalInterp_iff c).2 hc)
    rw [show hV.proj ∘ ![a, b] = ![hV.proj a, hV.proj b] by ext i; fin_cases i <;> rfl] at h
    rw [realize_finOrdinalInterp_add] at h
    exact h.symm
  have hmul_iff : ∀ {a b c : M}, isFiniteOrdinalFormula.Realize Empty.elim ![a] →
      isFiniteOrdinalFormula.Realize Empty.elim ![b] →
      isFiniteOrdinalFormula.Realize Empty.elim ![c] →
      (Structure.funMap Arithmetic.mulFunc ![hV.proj a, hV.proj b] = hV.proj c ↔
        mulFormula.Realize Empty.elim ![a, b, c]) := by
    intro a b c ha hb hc
    have h := hI.funFormula_iff Arithmetic.mulFunc ![a, b] c
      (fun i ↦ by fin_cases i <;> exact (mem_domSet_finOrdinalInterp_iff _).2 ‹_›)
      ((mem_domSet_finOrdinalInterp_iff c).2 hc)
    rw [show hV.proj ∘ ![a, b] = ![hV.proj a, hV.proj b] by ext i; fin_cases i <;> rfl] at h
    rw [realize_finOrdinalInterp_mul] at h
    exact h.symm
  have hle_iff : ∀ {a b : M}, isFiniteOrdinalFormula.Realize Empty.elim ![a] →
      isFiniteOrdinalFormula.Realize Empty.elim ![b] →
      (Structure.RelMap (Language.leSymb : Language.arithmetic.Relations 2)
        ![hV.proj a, hV.proj b] ↔ memM a b ∨ a = b) := by
    intro a b ha hb
    have h := hI.relFormula_iff (leSymb : Language.arithmetic.Relations 2) ![a, b]
      (fun i ↦ by fin_cases i <;> exact (mem_domSet_finOrdinalInterp_iff _).2 ‹_›)
    rw [show hV.proj ∘ ![a, b] = ![hV.proj a, hV.proj b] by ext i; fin_cases i <;> rfl] at h
    rw [realize_finOrdinalInterp_le] at h
    exact h.symm
  obtain ⟨e0, he0⟩ := kp_empty (M := M)
  have he0_fin := isFiniteOrdinal_empty he0
  obtain ⟨o1, ho1⟩ := kp_succ e0
  have ho1_succ := (realize_isSuccFormula_iff e0 o1).2 ho1
  have ho1_fin := isFiniteOrdinal_succ he0_fin ho1_succ
  have ho1_proj : hV.proj o1 = Structure.funMap Arithmetic.oneFunc ![] :=
    (hone_iff ho1_fin).2 ((realize_isOneFormula_iff o1).2 ⟨e0, he0, ho1_succ⟩)
  have he0_proj : hV.proj e0 = Structure.funMap Arithmetic.zeroFunc ![] :=
    (hzero_iff he0_fin).2 he0
  have hadd_one : ∀ {a s : M}, isFiniteOrdinalFormula.Realize Empty.elim ![a] →
      isSuccFormula.Realize Empty.elim ![a, s] →
      Structure.funMap Arithmetic.addFunc ![hV.proj a, Structure.funMap Arithmetic.oneFunc ![] ] =
        hV.proj s := by
    intro a s ha hs
    have hs_fin := isFiniteOrdinal_succ ha hs
    rw [← ho1_proj, hadd_iff ha ho1_fin hs_fin]
    obtain ⟨f₀, hf₀_fn, hf₀_mem⟩ := singleton_isFunction e0 a
    have hne01 : e0 ≠ o1 := fun h ↦ he0 e0 (h ▸ (ho1 e0).2 (Or.inr rfl))
    have hnotin : ∀ v : M, ¬ hasPairFormula.Realize Empty.elim ![f₀, o1, v] := by
      intro v hv
      obtain ⟨p, hpf₀, hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hv
      obtain ⟨rfl, _⟩ := kuratowskiPair_inj hkp ((hf₀_mem p).1 hpf₀)
      exact hne01 rfl
    obtain ⟨f, hf_fn, hf_mem⟩ := insertPair_isFunction hf₀_fn o1 s hnotin
    obtain ⟨kp0, hkp0⟩ := kp_kuratowskiPair e0 a
    obtain ⟨kp1, hkp1⟩ := kp_kuratowskiPair o1 s
    have hfe0 : hasPairFormula.Realize Empty.elim ![f, e0, a] :=
      (realize_hasPairFormula_iff _ _ _).2 ⟨kp0, (hf_mem kp0).2 (Or.inl ((hf₀_mem kp0).2 hkp0)),
        hkp0⟩
    have hfo1 : hasPairFormula.Realize Empty.elim ![f, o1, s] :=
      (realize_hasPairFormula_iff _ _ _).2 ⟨kp1, (hf_mem kp1).2 (Or.inr hkp1), hkp1⟩
    rw [addFormula_def]; simp only [BoundedFormula.realize_ex, fin_snoc_triple]
    refine ⟨f, (realize_isAddTableFormula_iff _ _ _ _).2
      ⟨hf_fn, ⟨e0, (realize_isEmptyFormula_iff e0).2 he0, hfe0⟩, hfo1, fun p hp ↦ ?_⟩⟩
    rcases (hf_mem p).1 hp with hpf₀ | hkp'
    · exact ⟨e0, a, (hf₀_mem p).1 hpf₀, Or.inl ⟨(realize_isEmptyFormula_iff e0).2 he0, rfl⟩⟩
    · exact ⟨o1, s, hkp', Or.inr ⟨e0, a, (ho1 e0).2 (Or.inr rfl), ho1_succ, hfe0, hs⟩⟩
  have hadd_zero_left : ∀ {b : M}, isFiniteOrdinalFormula.Realize Empty.elim ![b] →
      addFormula.Realize Empty.elim ![e0, b, b] := by
    let φ : Language.setTheory.BoundedFormula Empty 2 := addFormula.substBound ![&0, &1, &1]
    have hφ : φ.IsLevySigma 1 := isLevySigma_substBound isLevySigma_addFormula _
    have hind := finiteOrdinal_sigma1_induction M hφ ![e0] (fun e he ↦ ?_)
      (fun x s hx ih hs ↦ ?_)
    · intro b hb
      have h := hind b hb
      simp only [φ, realize_subst3, realize_bvar_M, fin_snoc_single,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    · simp only [φ, realize_subst3, realize_bvar_M, fin_snoc_single,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ⊢
      obtain ⟨c, _, hadd⟩ := addFormula_exists he0_fin (isFiniteOrdinal_empty he)
      have hce0 : c = e0 := addFormula_zero_right he hadd
      rw [hce0] at hadd
      have hee0 : e = e0 := kp_ext fun z ↦ ⟨fun h ↦ absurd h (he z), fun h ↦ absurd h (he0 z)⟩
      rw [hee0] at hadd ⊢; exact hadd
    · simp only [φ, realize_subst3, realize_bvar_M, fin_snoc_single] at ih ⊢
      obtain ⟨c, _, hadd⟩ := addFormula_exists he0_fin (isFiniteOrdinal_succ hx hs)
      obtain ⟨c', hadd', hsc'⟩ := addFormula_succ_right hs hadd
      have hc'x : c' = x := addFormula_unique hx hadd' ih
      rw [hc'x] at hsc'
      have hcs : c = s := kp_ext fun z ↦ (((realize_isSuccFormula_iff x c).1 hsc' z).trans
        ((realize_isSuccFormula_iff x s).1 hs z).symm)
      rwa [hcs] at hadd
  have hadd_succ_left : ∀ {a s b c : M},
      isFiniteOrdinalFormula.Realize Empty.elim ![a] →
      isFiniteOrdinalFormula.Realize Empty.elim ![b] →
      isSuccFormula.Realize Empty.elim ![a, s] →
      addFormula.Realize Empty.elim ![a, b, c] →
      ∃ sc : M, isFiniteOrdinalFormula.Realize Empty.elim ![sc] ∧
        isSuccFormula.Realize Empty.elim ![c, sc] ∧
        addFormula.Realize Empty.elim ![s, b, sc] := by
    intro a s b c ha hb has hadd
    let φ : Language.setTheory.BoundedFormula Empty 3 :=
      ∃' ∃' (isFiniteOrdinalFormula.substBound ![&4] ⊓
        addFormula.substBound ![&0, &2, &3] ⊓
        isSuccFormula.substBound ![&3, &4] ⊓
        addFormula.substBound ![&1, &2, &4])
    have hφ : φ.IsLevySigma 1 :=
      (((((isLevyDelta0_substBound isLevyDelta0_isFiniteOrdinalFormula _).isLevySigma 1).inf
        (isLevySigma_substBound isLevySigma_addFormula _)).inf
        ((isLevyDelta0_substBound isLevyDelta0_isSuccFormula _).isLevySigma 1)).inf
        (isLevySigma_substBound isLevySigma_addFormula _)).ex.ex
    have hind := finiteOrdinal_sigma1_induction M hφ ![a, s] (fun e he ↦ ?_)
      (fun x sx hx ih hsx ↦ ?_) b hb
    · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
        realize_subst2, realize_subst3, realize_bvar_M, fin_snoc_pair] at hind
      obtain ⟨c', sc', ⟨⟨⟨hc's, hadd1⟩, hsc'⟩, hadd2⟩⟩ := hind
      obtain rfl : c' = c := addFormula_unique hb hadd1 hadd
      exact ⟨sc', hc's, hsc', hadd2⟩
    · have he_fin := isFiniteOrdinal_empty he
      obtain ⟨c0, _, hadd0⟩ := addFormula_exists ha he_fin
      have hc0a : c0 = a := addFormula_zero_right he hadd0
      rw [hc0a] at hadd0
      obtain ⟨sc0, _, hadds⟩ := addFormula_exists (isFiniteOrdinal_succ ha has) he_fin
      have hsc0s : sc0 = s := addFormula_zero_right he hadds
      rw [hsc0s] at hadds
      simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
        realize_subst2, realize_subst3, realize_bvar_M, fin_snoc_pair]
      exact ⟨a, s, ⟨⟨⟨isFiniteOrdinal_succ ha has, hadd0⟩, has⟩, hadds⟩⟩
    · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
        realize_subst2, realize_subst3, realize_bvar_M, fin_snoc_pair] at ih ⊢
      obtain ⟨c', sc', ⟨⟨⟨_, hadd1⟩, hsc'⟩, hadd2⟩⟩ := ih
      have hx_succ := isFiniteOrdinal_succ hx hsx
      obtain ⟨c1, hc1, hadd_c1⟩ := addFormula_exists ha hx_succ
      obtain ⟨c1', hadd_c1', hsc1⟩ := addFormula_succ_right hsx hadd_c1
      have hc1' : c1' = c' := addFormula_unique hx hadd_c1' hadd1
      rw [hc1'] at hsc1
      obtain ⟨sc1, _, hadd_sc1⟩ := addFormula_exists (isFiniteOrdinal_succ ha has) hx_succ
      obtain ⟨sc1', hadd_sc1', hsc1'⟩ := addFormula_succ_right hsx hadd_sc1
      have hsc1'eq : sc1' = sc' := addFormula_unique hx hadd_sc1' hadd2
      rw [hsc1'eq] at hsc1'
      obtain ⟨ssc', hssc'⟩ := kp_succ sc'
      have hsc_succ := (realize_isSuccFormula_iff sc' ssc').2 hssc'
      have hc1_eq : c1 = sc' := kp_ext fun z ↦ (((realize_isSuccFormula_iff c' c1).1 hsc1 z).trans
        ((realize_isSuccFormula_iff c' sc').1 hsc' z).symm)
      have hsc1_eq : sc1 = ssc' := kp_ext fun z ↦
        (((realize_isSuccFormula_iff sc' sc1).1 hsc1' z).trans
        ((realize_isSuccFormula_iff sc' ssc').1 hsc_succ z).symm)
      rw [hc1_eq] at hc1 hadd_c1
      rw [hsc1_eq] at hadd_sc1
      exact ⟨sc', ssc', ⟨⟨⟨isFiniteOrdinal_succ hc1 hsc_succ, hadd_c1⟩, hsc_succ⟩, hadd_sc1⟩⟩
  have hle_add_iff : ∀ {a b : M}, isFiniteOrdinalFormula.Realize Empty.elim ![a] →
      isFiniteOrdinalFormula.Realize Empty.elim ![b] →
      ((memM a b ∨ a = b) ↔ ∃ z : M, isFiniteOrdinalFormula.Realize Empty.elim ![z] ∧
        addFormula.Realize Empty.elim ![z, a, b]) := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · intro hab
      let ψ : Language.setTheory.BoundedFormula Empty 2 :=
        (∼(memFormula (&0) (&1) ⊔ (&0 =' &1))) ⊔
          ∃' (isFiniteOrdinalFormula.substBound ![&2] ⊓ addFormula.substBound ![&2, &0, &1])
      have hψ : ψ.IsLevySigma 1 :=
        (isLevyDelta0_memFormula _ _ |>.sup (.equal _ _) |>.not |>.isLevySigma 1).sup
          (((isLevyDelta0_substBound isLevyDelta0_isFiniteOrdinalFormula _).isLevySigma 1).inf
            (isLevySigma_substBound isLevySigma_addFormula _) |>.ex)
      have hind := finiteOrdinal_sigma1_induction M hψ ![a] (fun e he ↦ ?_)
        (fun x s hx ih hs ↦ ?_) b hb
      · simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_not, realize_memFormula,
          BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
          realize_subst1, realize_subst3, realize_bvar_M, fin_snoc_single] at hind
        exact hind.resolve_left (not_not.2 hab)
      · simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_not, realize_memFormula,
          BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
          realize_subst1, realize_subst3, realize_bvar_M, fin_snoc_single]
        by_cases hax : a = e
        · have hee0 : e = e0 := kp_ext fun z ↦ ⟨fun h ↦ absurd h (he z), fun h ↦ absurd h (he0 z)⟩
          have hae0 : a = e0 := hax.trans hee0
          have h0 : addFormula.Realize Empty.elim ![e, a, e] := by
            rw [hae0, hee0]; exact hadd_zero_left (hae0 ▸ ha)
          exact Or.inr ⟨e, isFiniteOrdinal_empty he, by simpa [fin_snoc_pair] using h0⟩
        · exact Or.inl (fun h ↦ h.elim (he a) fun h' ↦ hax (by simpa using h'))
      · simp only [ψ, BoundedFormula.realize_sup, BoundedFormula.realize_not, realize_memFormula,
          BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
          realize_subst1, realize_subst3, realize_bvar_M, fin_snoc_single] at ih ⊢
        by_cases has : memM a s ∨ a = s
        · rcases has with has | rfl
          · rcases ((realize_isSuccFormula_iff x s).1 hs a).1 has with hax | rfl
            · obtain ⟨z, hz, hadd⟩ := ih.resolve_left (not_not.2 (Or.inl hax))
              obtain ⟨sz, hsz⟩ := kp_succ z
              have hsz_succ := (realize_isSuccFormula_iff z sz).2 hsz
              obtain ⟨sc, _, hsc, hadd_s⟩ := hadd_succ_left hz ha hsz_succ hadd
              have hscs : sc = s := kp_ext fun w ↦
                (((realize_isSuccFormula_iff x sc).1 hsc w).trans
                  ((realize_isSuccFormula_iff x s).1 hs w).symm)
              rw [hscs] at hadd_s
              exact Or.inr ⟨sz, isFiniteOrdinal_succ hz hsz_succ, hadd_s⟩
            · obtain ⟨z, hz, hadd⟩ := ih.resolve_left (not_not.2 (Or.inr rfl))
              obtain ⟨sz, hsz⟩ := kp_succ z
              have hsz_succ := (realize_isSuccFormula_iff z sz).2 hsz
              obtain ⟨sc, _, hsc, hadd_s⟩ := hadd_succ_left hz ha hsz_succ hadd
              have hscs : sc = s := kp_ext fun w ↦
                (((realize_isSuccFormula_iff a sc).1 hsc w).trans
                  ((realize_isSuccFormula_iff a s).1 hs w).symm)
              rw [hscs] at hadd_s
              exact Or.inr ⟨sz, isFiniteOrdinal_succ hz hsz_succ, hadd_s⟩
          · exact Or.inr ⟨e0, he0_fin, hadd_zero_left ha⟩
        · exact Or.inl has
    · rintro ⟨z, hz, hadd⟩
      let φ : Language.setTheory.BoundedFormula Empty 2 :=
        ∃' (isFiniteOrdinalFormula.substBound ![&2] ⊓ addFormula.substBound ![&1, &0, &2] ⊓
          (memFormula (&0) (&2) ⊔ (&0 =' &2)))
      have hφ : φ.IsLevySigma 1 :=
        (((isLevyDelta0_substBound isLevyDelta0_isFiniteOrdinalFormula _).isLevySigma 1).inf
          (isLevySigma_substBound isLevySigma_addFormula _)).inf
          ((isLevyDelta0_memFormula _ _ |>.sup (.equal _ _)).isLevySigma 1) |>.ex
      have hind := finiteOrdinal_sigma1_induction M hφ ![a] (fun e he ↦ ?_)
        (fun x s hx ih hs ↦ ?_) z hz
      · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
          realize_subst3, realize_memFormula, BoundedFormula.realize_sup,
          BoundedFormula.realize_bdEqual, realize_bvar_M, fin_snoc_single] at hind
        obtain ⟨c, ⟨_, hadd_c⟩, hac⟩ := hind
        have hcb : c = b := addFormula_unique ha hadd_c hadd
        rwa [hcb] at hac
      · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
          realize_subst3, realize_memFormula, BoundedFormula.realize_sup,
          BoundedFormula.realize_bdEqual, realize_bvar_M, fin_snoc_single]
        have heq : e = e0 := kp_ext fun w ↦ ⟨fun h ↦ absurd h (he w), fun h ↦ absurd h (he0 w)⟩
        exact ⟨a, ⟨ha, heq ▸ hadd_zero_left ha⟩, Or.inr rfl⟩
      · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
          realize_subst3, realize_memFormula, BoundedFormula.realize_sup,
          BoundedFormula.realize_bdEqual, realize_bvar_M, fin_snoc_single, fin_snoc_pair,
          Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ih ⊢
        obtain ⟨c', ⟨_, hadd'⟩, hac'⟩ := ih
        obtain ⟨sc, hsc_fin, hsc, hadd_s⟩ := hadd_succ_left hx ha hs hadd'
        refine ⟨sc, ⟨hsc_fin, hadd_s⟩, Or.inl ?_⟩
        rcases hac' with hac' | hca
        · exact ((realize_isSuccFormula_iff c' sc).1 hsc a).2 (Or.inl hac')
        · exact ((realize_isSuccFormula_iff c' sc).1 hsc a).2 (Or.inr hca)
  let _ := Arithmetic.zeroOfStructure Q; let _ := Arithmetic.oneOfStructure Q
  let _ := Arithmetic.addOfStructure Q; let _ := Arithmetic.mulOfStructure Q
  let _ := Arithmetic.leOfStructure Q; let _ := Arithmetic.compatibleArithmeticOfStructure Q
  rw [Arithmetic.robinsonQ_def, Theory.model_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → Q) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Term.realize_le, Arithmetic.realize_add,
    Arithmetic.realize_mul, Arithmetic.realize_zero, Arithmetic.realize_one,
    Arithmetic.leOfStructure_le_iff, fin_snoc_default1, fin_snoc_single, fin_snoc_pair]
  have realize_qvar : ∀ {n} (xs : Fin n → Q) (i : Fin n),
      (&i : Language.arithmetic.Term (Empty ⊕ Fin n)).realize (Sum.elim Empty.elim xs) = xs i :=
    fun _ _ ↦ rfl
  simp only [realize_qvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h0_eq : (0 : Q) = Structure.funMap Arithmetic.zeroFunc ![] := rfl
  have h1_eq : (1 : Q) = Structure.funMap Arithmetic.oneFunc ![] := rfl
  have hadd_eq : ∀ x y : Q, x + y = Structure.funMap Arithmetic.addFunc ![x, y] := fun _ _ ↦ rfl
  have hmul_eq : ∀ x y : Q, x * y = Structure.funMap Arithmetic.mulFunc ![x, y] := fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨a, ha, rfl⟩ := hdom q
    obtain ⟨s, hs⟩ := kp_succ a
    have hs_succ := (realize_isSuccFormula_iff a s).2 hs
    rw [hadd_eq, h1_eq, hadd_one ha hs_succ, h0_eq, ← he0_proj]
    intro heq
    exact succ_ne_empty hs_succ he0 (hinj (isFiniteOrdinal_succ ha hs_succ) he0_fin heq)
  · intro q₁ q₂ heq
    obtain ⟨a, ha, rfl⟩ := hdom q₁; obtain ⟨b, hb, rfl⟩ := hdom q₂
    obtain ⟨sa, hsa⟩ := kp_succ a; have hsa_s := (realize_isSuccFormula_iff a sa).2 hsa
    obtain ⟨sb, hsb⟩ := kp_succ b; have hsb_s := (realize_isSuccFormula_iff b sb).2 hsb
    rw [hadd_eq, hadd_eq, h1_eq, hadd_one ha hsa_s, hadd_one hb hsb_s] at heq
    have hs_eq := hinj (isFiniteOrdinal_succ ha hsa_s) (isFiniteOrdinal_succ hb hsb_s) heq
    rw [succ_inj hsa_s (hs_eq ▸ hsb_s)]
  · intro q
    obtain ⟨a, ha, rfl⟩ := hdom q
    rcases ((realize_isFiniteOrdinalFormula_iff a).1 ha).2.1 with he | ⟨y, hya, hys⟩
    · exact Or.inl (h0_eq ▸ (hzero_iff ha).2 he)
    · have hy := isFiniteOrdinal_of_mem ha hya
      exact Or.inr ⟨hV.proj y, (hadd_one hy hys).symm⟩
  · intro q
    obtain ⟨a, ha, rfl⟩ := hdom q
    obtain ⟨c, _, hadd⟩ := addFormula_exists ha he0_fin
    obtain rfl : c = a := addFormula_zero_right he0 hadd
    rw [hadd_eq, h0_eq, ← he0_proj, hadd_iff ha he0_fin ha]; exact hadd
  · intro q₁ q₂
    obtain ⟨a, ha, rfl⟩ := hdom q₁; obtain ⟨b, hb, rfl⟩ := hdom q₂
    obtain ⟨sb, hsb⟩ := kp_succ b; have hsb_s := (realize_isSuccFormula_iff b sb).2 hsb
    have hsb_fin := isFiniteOrdinal_succ hb hsb_s
    obtain ⟨c, hc, hadd⟩ := addFormula_exists ha hsb_fin
    obtain ⟨c', hadd', hsc'⟩ := addFormula_succ_right hsb_s hadd
    have hc'_fin : isFiniteOrdinalFormula.Realize Empty.elim ![c'] := by
      obtain ⟨c'', hc'', hadd''⟩ := addFormula_exists ha hb
      rwa [addFormula_unique hb hadd' hadd'']
    rw [hadd_eq (hV.proj b) 1, h1_eq, hadd_one hb hsb_s, hadd_eq, (hadd_iff ha hsb_fin hc).2 hadd,
      hadd_eq (hV.proj a) (hV.proj b), (hadd_iff ha hb hc'_fin).2 hadd', hadd_eq (hV.proj c') _,
      hadd_one hc'_fin hsc']
  · intro q
    obtain ⟨a, ha, rfl⟩ := hdom q
    obtain ⟨c, hc, hmul⟩ := mulFormula_exists ha he0_fin
    have hc0 := mulFormula_zero_right he0 hmul
    have heq : c = e0 := kp_ext fun z ↦ ⟨fun h ↦ absurd h (hc0 z), fun h ↦ absurd h (he0 z)⟩
    subst heq
    rw [hmul_eq, h0_eq, ← he0_proj, hmul_iff ha he0_fin hc]
    exact hmul
  · intro q₁ q₂
    obtain ⟨a, ha, rfl⟩ := hdom q₁; obtain ⟨b, hb, rfl⟩ := hdom q₂
    obtain ⟨sb, hsb⟩ := kp_succ b; have hsb_s := (realize_isSuccFormula_iff b sb).2 hsb
    have hsb_fin := isFiniteOrdinal_succ hb hsb_s
    obtain ⟨c, hc, hmul⟩ := mulFormula_exists ha hsb_fin
    obtain ⟨c', hmul', hadd'⟩ := mulFormula_succ_right hsb_s hmul
    have hc'_fin : isFiniteOrdinalFormula.Realize Empty.elim ![c'] := by
      obtain ⟨c'', hc'', hmul''⟩ := mulFormula_exists ha hb
      rwa [mulFormula_unique ha hb hmul' hmul'']
    rw [hadd_eq (hV.proj b) 1, h1_eq, hadd_one hb hsb_s, hmul_eq, (hmul_iff ha hsb_fin hc).2 hmul,
      hmul_eq (hV.proj a) (hV.proj b), (hmul_iff ha hb hc'_fin).2 hmul', hadd_eq,
      (hadd_iff hc'_fin ha hc).2 hadd']
  · intro q₁ q₂
    obtain ⟨a, ha, rfl⟩ := hdom q₁; obtain ⟨b, hb, rfl⟩ := hdom q₂
    rw [hle_iff ha hb, hle_add_iff ha hb]
    refine ⟨fun ⟨z, hz, hadd⟩ ↦ ⟨hV.proj z, ?_⟩, ?_⟩
    · rw [hadd_eq, (hadd_iff hz ha hb).2 hadd]
    · rintro ⟨qz, hqz⟩
      obtain ⟨z, hz, rfl⟩ := hdom qz
      rw [hadd_eq, hadd_iff hz ha hb] at hqz
      exact ⟨z, hz, hqz⟩

/-- `kripkePlatekTheory` interprets Robinson's `robinsonQ` via `finOrdinalInterp`. -/
theorem kripkePlatekTheory_interpretsVia_robinsonQ :
    kripkePlatekTheory.InterpretsVia Arithmetic.robinsonQ finOrdinalInterp := by
  refine ⟨fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  · exact ((SyntacticInterpretation.models_validityTheory_iff finOrdinalInterp M).2
      (finOrdinalInterp_validIn M)).realize_of_mem σ hσ
  · have hV := finOrdinalInterp_validIn M
    let _ := hV.quotientStructure
    exact (finOrdinalInterp.realize_translateSentence_iff hV.interprets_quotient σ).2
      (@Theory.realize_sentence_of_mem _ _ _ Arithmetic.robinsonQ
        (finOrdinalInterp_models_robinsonQ M) σ hσ)

/-- `kripkePlatekTheory` interprets Tarski–Mostowski–Robinson's `theoryR` via
`finOrdinalInterp`. -/
theorem kripkePlatekTheory_interpretsVia_theoryR :
    kripkePlatekTheory.InterpretsVia Arithmetic.theoryR finOrdinalInterp := by
  refine ⟨kripkePlatekTheory_interpretsVia_robinsonQ.1,
    fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  have hV := finOrdinalInterp_validIn M
  let _ := hV.quotientStructure
  have _ : finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.robinsonQ :=
    finOrdinalInterp_models_robinsonQ M
  have hR := Arithmetic.models_theoryR_of_models_robinsonQ
    (finOrdinalInterp.InterpretedQuotient M hV.equivalence)
  exact (finOrdinalInterp.realize_translateSentence_iff hV.interprets_quotient σ).2
    (@Theory.realize_sentence_of_mem _ _ _ Arithmetic.theoryR hR σ hσ)

/-- `kripkePlatekTheory` interprets `theoryR` (`Theory.Interprets`). -/
theorem kripkePlatekTheory_interprets_theoryR :
    kripkePlatekTheory.Interprets Arithmetic.theoryR :=
  ⟨finOrdinalInterp, kripkePlatekTheory_interpretsVia_theoryR⟩

end KPInterpretationR

/-! ### 2. Canonical Finite Ordinals & Strong Representability -/

section KPCanonicalFiniteOrdinals

/-- Canonical finite von Neumann ordinal `evalFinOrd M n` in any model `M ⊨ kripkePlatekTheory`. -/
noncomputable def evalFinOrd (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] : ℕ → M
  | 0 => Classical.choose (kp_empty (M := M))
  | n + 1 => Classical.choose (kp_succ (evalFinOrd M n))

/-- `evalFinOrd M 0` has no elements. -/
theorem evalFinOrd_zero_empty (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (z : M) :
    ¬ Structure.RelMap Language.setTheory.memSymb ![z, evalFinOrd M 0] :=
  Classical.choose_spec (kp_empty (M := M)) z

/-- `evalFinOrd M (n + 1)` is the set-theoretic successor of `evalFinOrd M n`. -/
theorem evalFinOrd_succ_spec (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (n : ℕ) :
    isSuccFormula.Realize Empty.elim ![evalFinOrd M n, evalFinOrd M (n + 1)] :=
  (realize_isSuccFormula_iff (evalFinOrd M n) (evalFinOrd M (n + 1))).2
    (Classical.choose_spec (kp_succ (evalFinOrd M n)))

/-- Every canonical finite ordinal `evalFinOrd M n` satisfies `isFiniteOrdinalFormula`. -/
theorem isFiniteOrdinal_evalFinOrd (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    ∀ n : ℕ, isFiniteOrdinalFormula.Realize Empty.elim ![evalFinOrd M n]
  | 0 => isFiniteOrdinal_empty (evalFinOrd_zero_empty M)
  | n + 1 => isFiniteOrdinal_succ (isFiniteOrdinal_evalFinOrd M n) (evalFinOrd_succ_spec M n)

/-- Projection of `evalFinOrd M n` equals `Arithmetic.evalNumeral` on the interpreted quotient. -/
theorem proj_evalFinOrd_eq_evalNumeral (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    let hV := finOrdinalInterp_validIn M
    let _ := hV.quotientStructure
    ∀ n : ℕ, hV.proj (evalFinOrd M n) =
      Arithmetic.evalNumeral (finOrdinalInterp.InterpretedQuotient M hV.equivalence) n := by
  intro hV _ n
  let Q := finOrdinalInterp.InterpretedQuotient M hV.equivalence
  have hI : finOrdinalInterp.Interprets M Q hV.proj := hV.interprets_quotient
  have _ : Q ⊨ Arithmetic.robinsonQ := finOrdinalInterp_models_robinsonQ M
  have _ : Q ⊨ Arithmetic.theoryR := Arithmetic.models_theoryR_of_models_robinsonQ Q
  induction n with
  | zero =>
    rw [Arithmetic.evalNumeral_zero, eq_comm,
      show ![] = hV.proj ∘ (![] : Fin 0 → M) from Subsingleton.elim _ _]
    exact (hI.funFormula_iff Arithmetic.zeroFunc ![] (evalFinOrd M 0) (fun i ↦ i.elim0)
      ((mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M 0))).1
      ((realize_finOrdinalInterp_zero _ _).2 (evalFinOrd_zero_empty M))
  | succ n ih =>
    rw [Arithmetic.evalNumeral_succ, ← ih]
    have hs := evalFinOrd_succ_spec M n
    have hsn_fin := isFiniteOrdinal_evalFinOrd M (n + 1)
    have ho1_fin := isFiniteOrdinal_evalFinOrd M 1
    have ho1 : hV.proj (evalFinOrd M 1) = Structure.funMap Arithmetic.oneFunc ![] := by
      rw [eq_comm, show ![] = hV.proj ∘ (![] : Fin 0 → M) from Subsingleton.elim _ _]
      exact (hI.funFormula_iff Arithmetic.oneFunc ![] (evalFinOrd M 1) (fun i ↦ i.elim0)
        ((mem_domSet_finOrdinalInterp_iff _).2 ho1_fin)).1
        ((realize_finOrdinalInterp_one _ _).2 ((realize_isOneFormula_iff _).2
          ⟨evalFinOrd M 0, evalFinOrd_zero_empty M, by simpa using evalFinOrd_succ_spec M 0⟩))
    rw [← ho1, eq_comm]
    have hcomp : ![hV.proj (evalFinOrd M n), hV.proj (evalFinOrd M 1)] =
        hV.proj ∘ ![evalFinOrd M n, evalFinOrd M 1] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    refine (hI.funFormula_iff Arithmetic.addFunc ![evalFinOrd M n, evalFinOrd M 1]
      (evalFinOrd M (n + 1))
      (fun i ↦ by
        fin_cases i
        · exact (mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M n)
        · exact (mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M 1))
      ((mem_domSet_finOrdinalInterp_iff _).2 hsn_fin)).1 ?_
    rw [realize_finOrdinalInterp_add]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    obtain ⟨f₀, hf₀_fn, hf₀_mem⟩ := singleton_isFunction (evalFinOrd M 0) (evalFinOrd M n)
    have hne01 : evalFinOrd M 0 ≠ evalFinOrd M 1 := fun h ↦
      evalFinOrd_zero_empty M (evalFinOrd M 0)
        (h ▸ ((realize_isSuccFormula_iff (evalFinOrd M 0) (evalFinOrd M 1)).1
          (evalFinOrd_succ_spec M 0) (evalFinOrd M 0)).2 (Or.inr rfl))
    have hnotin : ∀ v : M, ¬ hasPairFormula.Realize Empty.elim ![f₀, evalFinOrd M 1, v] := by
      intro v hv
      obtain ⟨p, hpf₀, hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hv
      obtain ⟨heq, _⟩ := kuratowskiPair_inj hkp ((hf₀_mem p).1 hpf₀)
      exact hne01 heq.symm
    obtain ⟨f, hf_fn, hf_mem⟩ := insertPair_isFunction hf₀_fn (evalFinOrd M 1)
      (evalFinOrd M (n + 1)) hnotin
    obtain ⟨kp0, hkp0⟩ := kp_kuratowskiPair (evalFinOrd M 0) (evalFinOrd M n)
    obtain ⟨kp1, hkp1⟩ := kp_kuratowskiPair (evalFinOrd M 1) (evalFinOrd M (n + 1))
    have hfe0 : hasPairFormula.Realize Empty.elim ![f, evalFinOrd M 0, evalFinOrd M n] :=
      (realize_hasPairFormula_iff _ _ _).2 ⟨kp0, (hf_mem kp0).2 (Or.inl ((hf₀_mem kp0).2 hkp0)),
        hkp0⟩
    have hfo1 : hasPairFormula.Realize Empty.elim ![f, evalFinOrd M 1, evalFinOrd M (n + 1)] :=
      (realize_hasPairFormula_iff _ _ _).2 ⟨kp1, (hf_mem kp1).2 (Or.inr hkp1), hkp1⟩
    rw [addFormula_def]; simp only [BoundedFormula.realize_ex, fin_snoc_triple]
    refine ⟨f, (realize_isAddTableFormula_iff _ _ _ _).2
      ⟨hf_fn, ⟨evalFinOrd M 0, (realize_isEmptyFormula_iff _).2 (evalFinOrd_zero_empty M), hfe0⟩,
        hfo1, fun p hp ↦ ?_⟩⟩
    rcases (hf_mem p).1 hp with hpf₀ | hkp'
    · exact ⟨evalFinOrd M 0, evalFinOrd M n, (hf₀_mem p).1 hpf₀,
        Or.inl ⟨(realize_isEmptyFormula_iff _).2 (evalFinOrd_zero_empty M), rfl⟩⟩
    · exact ⟨evalFinOrd M 1, evalFinOrd M (n + 1), hkp', Or.inr ⟨evalFinOrd M 0, evalFinOrd M n,
        ((realize_isSuccFormula_iff _ _).1 (evalFinOrd_succ_spec M 0) _).2 (Or.inr rfl),
        evalFinOrd_succ_spec M 0, hfe0, hs⟩⟩

private lemma quotient_models_theoryR (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    let hV := finOrdinalInterp_validIn M
    let _ := hV.quotientStructure
    finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.theoryR := by
  intro hV _
  have _ : finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.robinsonQ :=
    finOrdinalInterp_models_robinsonQ M
  exact Arithmetic.models_theoryR_of_models_robinsonQ _

/-- `evalFinOrd M` is injective in any model `M ⊨ kripkePlatekTheory`. -/
theorem evalFinOrd_inj (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] : Function.Injective (evalFinOrd M) := by
  intro m n hmn
  let hV := finOrdinalInterp_validIn M
  let _ := hV.quotientStructure
  have _ : finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.theoryR :=
    quotient_models_theoryR M
  have hq : hV.proj (evalFinOrd M m) = hV.proj (evalFinOrd M n) := congrArg hV.proj hmn
  rw [proj_evalFinOrd_eq_evalNumeral M m, proj_evalFinOrd_eq_evalNumeral M n] at hq
  exact Arithmetic.evalNumeral_injective hq

/-- Characterization of membership in `evalFinOrd M n`. -/
theorem mem_evalFinOrd_iff (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (x : M) (n : ℕ) :
    Structure.RelMap Language.setTheory.memSymb ![x, evalFinOrd M n] ↔
      ∃ k < n, x = evalFinOrd M k := by
  induction n generalizing x with
  | zero => simp only [evalFinOrd_zero_empty M, Nat.not_lt_zero, false_and, exists_false]
  | succ n ih =>
    rw [(realize_isSuccFormula_iff (evalFinOrd M n) (evalFinOrd M (n + 1))).1
      (evalFinOrd_succ_spec M n) x, ih x]
    exact ⟨by
        rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩,
      by
        rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact Or.inl ⟨k, hk, rfl⟩
        · exact Or.inr rfl⟩

end KPCanonicalFiniteOrdinals

section KPRepresentability

private lemma realize_repEntails {P : ℕ → Prop}
    {φ : Language.arithmetic.BoundedFormula Empty 1}
    (h1 : ∀ n, P n → Arithmetic.theoryR ⊨ᵇ
      φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))])
    (h2 : ∀ n, ¬ P n → Arithmetic.theoryR ⊨ᵇ
      ∼(φ.substBound ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0))]))
    (M : Type*) [Language.arithmetic.Structure M] [M ⊨ Arithmetic.theoryR] (n : ℕ) :
    φ.Realize Empty.elim ![Arithmetic.evalNumeral M n] ↔ P n := by
  let _ : Nonempty M := ⟨Arithmetic.evalNumeral M 0⟩
  refine ⟨fun hφ ↦ by_contra fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have hM := (h2 n hn).realize_sentence M
    rw [Sentence.realize_not, Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → M) Empty.elim, realize_subst1,
      Arithmetic.realize_natCast_eq_evalNumeral] at hM
    exact hM hφ
  · have hM := (h1 n hn).realize_sentence M
    rwa [Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
      realize_subst1, Arithmetic.realize_natCast_eq_evalNumeral] at hM

private lemma realize_pairFormula_evalNumeral {M : Type*} [Language.arithmetic.Structure M]
    [M ⊨ Arithmetic.theoryR] (m n : ℕ) (p : M) :
    Arithmetic.pairFormula.Realize Empty.elim
        ![Arithmetic.evalNumeral M m, Arithmetic.evalNumeral M n, p] ↔
      p = Arithmetic.evalNumeral M (Nat.pair m n) := by
  let _ := Arithmetic.zeroOfStructure M; let _ := Arithmetic.oneOfStructure M
  let _ := Arithmetic.addOfStructure M; let _ := Arithmetic.mulOfStructure M
  let _ := Arithmetic.leOfStructure M; let _ := Arithmetic.compatibleArithmeticOfStructure M
  have hlt : (Arithmetic.evalNumeral M m ≤ Arithmetic.evalNumeral M n ∧
      ¬ Arithmetic.evalNumeral M n ≤ Arithmetic.evalNumeral M m) ↔ m < n := by
    rw [Arithmetic.leOfStructure_le_iff, Arithmetic.leOfStructure_le_iff,
      Arithmetic.evalNumeral_le_evalNumeral_iff, Arithmetic.evalNumeral_le_evalNumeral_iff]
    omega
  have hle : Arithmetic.evalNumeral M n ≤ Arithmetic.evalNumeral M m ↔ n ≤ m := by
    rw [Arithmetic.leOfStructure_le_iff, Arithmetic.evalNumeral_le_evalNumeral_iff]
  rw [Arithmetic.pairFormula_def]
  simp only [Term.lt, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.realize_le, BoundedFormula.realize_bdEqual,
    Arithmetic.realize_add, Arithmetic.realize_mul, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hm : ∀ a b : ℕ, Arithmetic.evalNumeral M a * Arithmetic.evalNumeral M b =
      Arithmetic.evalNumeral M (a * b) := Arithmetic.evalNumeral_mul
  have ha : ∀ a b : ℕ, Arithmetic.evalNumeral M a + Arithmetic.evalNumeral M b =
      Arithmetic.evalNumeral M (a + b) := Arithmetic.evalNumeral_add
  rw [hlt, hle, hm, ha, hm, ha, ha, Nat.pair]
  split_ifs with h
  · exact ⟨fun h1 ↦ h1.elim And.right fun ⟨hl, _⟩ ↦ absurd hl (Nat.not_le_of_lt h),
      fun hp ↦ Or.inl ⟨h, hp⟩⟩
  · exact ⟨fun h1 ↦ h1.elim (fun ⟨hl, _⟩ ↦ (h hl).elim) And.right,
      fun hp ↦ Or.inr ⟨Nat.le_of_not_lt h, hp⟩⟩

/-- Unary strongly representing `Language.arithmetic`-formula in `theoryR`. -/
noncomputable def arithRepPred1 {P : ℕ → Prop} (hP : ComputablePred P) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  Classical.choose (Arithmetic.exists_strong_rep_entails_of_computablePred hP)

private lemma realize_arithRepPred1 {P : ℕ → Prop} (hP : ComputablePred P)
    (M : Type*) [Language.arithmetic.Structure M] [M ⊨ Arithmetic.theoryR] (n : ℕ) :
    (arithRepPred1 hP).Realize Empty.elim ![Arithmetic.evalNumeral M n] ↔ P n :=
  let h := Classical.choose_spec (Arithmetic.exists_strong_rep_entails_of_computablePred hP)
  realize_repEntails h.1 h.2 M n

/-- Binary strongly representing `Language.arithmetic`-formula in `theoryR`. -/
noncomputable def arithRepPred2 {P : ℕ × ℕ → Prop} (hP : ComputablePred P) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  let _ : DecidablePred P := hP.choose
  ∃' (Arithmetic.pairFormula ⊓
    (arithRepPred1 (Computable.computablePred (hP.decide.comp Primrec.unpair.to_comp))).substBound
      ![&2])

private lemma realize_arithRepPred2 {P : ℕ × ℕ → Prop} (hP : ComputablePred P)
    (M : Type*) [Language.arithmetic.Structure M] [M ⊨ Arithmetic.theoryR] (m n : ℕ) :
    (arithRepPred2 hP).Realize Empty.elim
        ![Arithmetic.evalNumeral M m, Arithmetic.evalNumeral M n] ↔ P (m, n) := by
  let _ : DecidablePred P := hP.choose
  simp only [arithRepPred2, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
    fin_snoc_pair, realize_bvar_M, Matrix.cons_val_two, Matrix.tail_cons,
    realize_pairFormula_evalNumeral]
  exact ⟨by rintro ⟨_, rfl, hψ⟩; simpa [Nat.unpair_pair] using
      (realize_arithRepPred1 _ M (Nat.pair m n)).mp hψ,
    fun hmn ↦ ⟨_, rfl, (realize_arithRepPred1 _ M (Nat.pair m n)).mpr
      (by simpa [Nat.unpair_pair])⟩⟩

/-- Translate an `n`-ary `Language.arithmetic`-formula via `finOrdinalInterp` into
`Language.setTheory`. -/
def translateFinOrdFormula {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty n) :
    Language.setTheory.BoundedFormula Empty n :=
  finOrdinalInterp.translateFormula false φ

private lemma realize_translateFinOrdFormula (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty n)
    (xs : Fin n → ℕ) :
    (translateFinOrdFormula φ).Realize Empty.elim (fun i ↦ evalFinOrd M (xs i)) ↔
      let hV := finOrdinalInterp_validIn M
      let _ := hV.quotientStructure
      φ.Realize Empty.elim (fun i ↦
        Arithmetic.evalNumeral (finOrdinalInterp.InterpretedQuotient M hV.equivalence) (xs i)) := by
  let hV := finOrdinalInterp_validIn M
  let Q := finOrdinalInterp.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  have hI : finOrdinalInterp.Interprets M Q hV.proj := hV.interprets_quotient
  rw [translateFinOrdFormula, finOrdinalInterp.realize_translateFormula_iff hI φ false
    (v := Empty.elim) (fun e ↦ e.elim)
    (fun j ↦ (mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M (xs j)))]
  simp only [Function.comp_def, proj_evalFinOrd_eq_evalNumeral]
  exact iff_of_eq (congrArg (fun f ↦ φ.Realize f _) (funext fun e ↦ e.elim))

/-- Unary strong representability in `kripkePlatekTheory` over `evalFinOrd`. -/
noncomputable def repPred1 {P : ℕ → Prop} (hP : ComputablePred P) :
    Language.setTheory.BoundedFormula Empty 1 :=
  translateFinOrdFormula (arithRepPred1 hP)

/-- Realization of `repPred1 hP` at `evalFinOrd M n` is equivalent to `P n`. -/
theorem realize_repPred1_iff {P : ℕ → Prop} (hP : ComputablePred P)
    (M : Type*) [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory] (n : ℕ) :
    (repPred1 hP).Realize Empty.elim ![evalFinOrd M n] ↔ P n := by
  let hV := finOrdinalInterp_validIn M
  let _ := hV.quotientStructure
  have _ : finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.theoryR :=
    quotient_models_theoryR M
  have h := realize_translateFinOrdFormula M (arithRepPred1 hP) ![n]
  simp only [show (fun i : Fin 1 ↦ evalFinOrd M (![n] i)) = ![evalFinOrd M n] by
    ext i; fin_cases i; rfl] at h
  rw [repPred1, h, show (fun i : Fin 1 ↦ Arithmetic.evalNumeral
      (finOrdinalInterp.InterpretedQuotient M hV.equivalence) (![n] i)) =
    ![Arithmetic.evalNumeral _ n] by ext i; fin_cases i; rfl]
  exact realize_arithRepPred1 hP _ n

/-- Binary strong representability in `kripkePlatekTheory` over `evalFinOrd`. -/
noncomputable def repPred2 {P : ℕ × ℕ → Prop} (hP : ComputablePred P) :
    Language.setTheory.BoundedFormula Empty 2 :=
  translateFinOrdFormula (arithRepPred2 hP)

/-- Realization of `repPred2 hP` at `![evalFinOrd M m, evalFinOrd M n]` is equivalent to
`P (m, n)`. -/
theorem realize_repPred2_iff {P : ℕ × ℕ → Prop} (hP : ComputablePred P)
    (M : Type*) [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory] (m n : ℕ) :
    (repPred2 hP).Realize Empty.elim ![evalFinOrd M m, evalFinOrd M n] ↔ P (m, n) := by
  let hV := finOrdinalInterp_validIn M
  let _ := hV.quotientStructure
  have _ : finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.theoryR :=
    quotient_models_theoryR M
  have h := realize_translateFinOrdFormula M (arithRepPred2 hP) ![m, n]
  simp only [show (fun i : Fin 2 ↦ evalFinOrd M (![m, n] i)) =
    ![evalFinOrd M m, evalFinOrd M n] by ext i; fin_cases i <;> rfl] at h
  rw [repPred2, h, show (fun i : Fin 2 ↦ Arithmetic.evalNumeral
      (finOrdinalInterp.InterpretedQuotient M hV.equivalence) (![m, n] i)) =
    ![Arithmetic.evalNumeral _ m, Arithmetic.evalNumeral _ n] by ext i; fin_cases i <;> rfl]
  exact realize_arithRepPred2 hP _ m n

/-- Ternary strong representability in `kripkePlatekTheory` over `evalFinOrd`. -/
noncomputable def repPred3 {P : (ℕ × ℕ) × ℕ → Prop} (hP : ComputablePred P) :
    Language.setTheory.BoundedFormula Empty 3 :=
  let _ : DecidablePred P := hP.choose
  translateFinOrdFormula (∃' (Arithmetic.pairFormula.substBound ![&0, &1, &3] ⊓
    (arithRepPred2 (Computable.computablePred (hP.decide.comp
      ((Primrec.unpair.to_comp.comp Computable.fst).pair Computable.snd)))).substBound ![&3, &2]))

/-- Realization of `repPred3 hP` at `![evalFinOrd M a, evalFinOrd M b, evalFinOrd M c]` is
equivalent to `P ((a, b), c)`. -/
theorem realize_repPred3_iff {P : (ℕ × ℕ) × ℕ → Prop} (hP : ComputablePred P)
    (M : Type*) [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory] (a b c : ℕ) :
    (repPred3 hP).Realize Empty.elim ![evalFinOrd M a, evalFinOrd M b, evalFinOrd M c] ↔
      P ((a, b), c) := by
  let _ : DecidablePred P := hP.choose
  let hV := finOrdinalInterp_validIn M
  let _ := hV.quotientStructure
  have _ : finOrdinalInterp.InterpretedQuotient M hV.equivalence ⊨ Arithmetic.theoryR :=
    quotient_models_theoryR M
  let φ : Language.arithmetic.BoundedFormula Empty 3 :=
    ∃' (Arithmetic.pairFormula.substBound ![&0, &1, &3] ⊓
      (arithRepPred2 (Computable.computablePred (hP.decide.comp
        ((Primrec.unpair.to_comp.comp Computable.fst).pair Computable.snd)))).substBound
          ![&3, &2])
  have h := realize_translateFinOrdFormula M φ ![a, b, c]
  simp only [show (fun i : Fin 3 ↦ evalFinOrd M (![a, b, c] i)) =
    ![evalFinOrd M a, evalFinOrd M b, evalFinOrd M c] by ext i; fin_cases i <;> rfl] at h
  change (translateFinOrdFormula φ).Realize Empty.elim
    ![evalFinOrd M a, evalFinOrd M b, evalFinOrd M c] ↔ P ((a, b), c)
  rw [h, show (fun i : Fin 3 ↦ Arithmetic.evalNumeral
      (finOrdinalInterp.InterpretedQuotient M hV.equivalence) (![a, b, c] i)) =
    ![Arithmetic.evalNumeral _ a, Arithmetic.evalNumeral _ b, Arithmetic.evalNumeral _ c] by
    ext i; fin_cases i <;> rfl]
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3,
    realize_subst2, fin_snoc_triple, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    realize_pairFormula_evalNumeral]
  exact ⟨by rintro ⟨_, rfl, hψ⟩; simpa [Nat.unpair_pair] using
      (realize_arithRepPred2 _ _ (Nat.pair a b) c).mp hψ,
    fun habc ↦ ⟨_, rfl, (realize_arithRepPred2 _ _ (Nat.pair a b) c).mpr
      (by simpa [Nat.unpair_pair])⟩⟩

/-- Unary functional representability in `kripkePlatekTheory`: `repFun1 hf` holds at
`![evalFinOrd M n, y]` (for arbitrary `y : M`) iff `y = evalFinOrd M (f n)`. -/
noncomputable def repFun1 {f : ℕ → ℕ} (hf : Computable f) :
    Language.setTheory.BoundedFormula Empty 2 :=
  let ψ := arithRepPred2 (Computable.computablePred (Primrec.eq.decide.to_comp.comp
    (hf.comp Computable.fst) Computable.snd))
  isFiniteOrdinalFormula.substBound ![&1] ⊓
    translateFinOrdFormula (ψ ⊓ ∀' (Term.le (L := Language.arithmetic) (&2) (&1) ⟹
      ((&2 =' &1) ⊔ ∼(ψ.substBound ![&0, &2]))))

/-- Realization of `repFun1 hf` at `![evalFinOrd M n, y]` (even for nonstandard `y : M`) is
equivalent to `y = evalFinOrd M (f n)`. -/
theorem realize_repFun1_iff {f : ℕ → ℕ} (hf : Computable f)
    (M : Type*) [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory] (n : ℕ) (y : M) :
    (repFun1 hf).Realize Empty.elim ![evalFinOrd M n, y] ↔ y = evalFinOrd M (f n) := by
  let hV := finOrdinalInterp_validIn M
  let Q := finOrdinalInterp.InterpretedQuotient M hV.equivalence
  let _ := hV.quotientStructure
  have hI : finOrdinalInterp.Interprets M Q hV.proj := hV.interprets_quotient
  have _ : Q ⊨ Arithmetic.robinsonQ := finOrdinalInterp_models_robinsonQ M
  have _ : Q ⊨ Arithmetic.theoryR := Arithmetic.models_theoryR_of_models_robinsonQ Q
  let ψ := arithRepPred2 (Computable.computablePred (Primrec.eq.decide.to_comp.comp
    (hf.comp Computable.fst) Computable.snd))
  let θ : Language.arithmetic.BoundedFormula Empty 2 :=
    ψ ⊓ ∀' (Term.le (L := Language.arithmetic) (&2) (&1) ⟹
      ((&2 =' &1) ⊔ ∼(ψ.substBound ![&0, &2])))
  have hθ_trans : ∀ {a : M}, isFiniteOrdinalFormula.Realize Empty.elim ![a] →
      ((translateFinOrdFormula θ).Realize Empty.elim ![evalFinOrd M n, a] ↔
        θ.Realize Empty.elim ![Arithmetic.evalNumeral Q n, hV.proj a]) := fun {a} ha ↦ by
    have hcomp : hV.proj ∘ ![evalFinOrd M n, a] = ![Arithmetic.evalNumeral Q n, hV.proj a] := by
      ext i; fin_cases i <;> [exact proj_evalFinOrd_eq_evalNumeral M n; rfl]
    rw [translateFinOrdFormula, finOrdinalInterp.realize_translateFormula_iff hI θ false
      (v := Empty.elim) (fun e ↦ e.elim)
      (fun j ↦ by
        fin_cases j
        · exact (mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M n)
        · exact (mem_domSet_finOrdinalInterp_iff _).2 ha),
      Subsingleton.elim (hV.proj ∘ Empty.elim) Empty.elim, hcomp]
  let _ := Arithmetic.leOfStructure Q; let _ := Arithmetic.compatibleArithmeticOfStructure Q
  have hθ_real : ∀ q : Q, θ.Realize Empty.elim ![Arithmetic.evalNumeral Q n, q] ↔
      q = Arithmetic.evalNumeral Q (f n) := fun q ↦ by
    simp only [θ, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_le, Arithmetic.leOfStructure_le_iff,
      realize_subst2, fin_snoc_pair, realize_bvar_M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_⟩
    · rintro ⟨hq, hmin⟩
      rcases Arithmetic.relMap_le_evalNumeral_or q (f n) with hle | hge
      · obtain ⟨k, _, rfl⟩ := (Arithmetic.relMap_le_evalNumeral_iff q (f n)).mp hle
        exact congrArg (Arithmetic.evalNumeral Q) ((realize_arithRepPred2 _ Q n k).1 hq).symm
      · refine (hmin (Arithmetic.evalNumeral Q (f n)) hge).elim Eq.symm fun hn ↦ False.elim ?_
        exact hn ((realize_arithRepPred2 _ Q n (f n)).2 rfl)
    · rintro rfl
      refine ⟨(realize_arithRepPred2 _ Q n (f n)).2 rfl, fun z hz ↦ ?_⟩
      obtain ⟨k, _, rfl⟩ := (Arithmetic.relMap_le_evalNumeral_iff z (f n)).mp hz
      by_cases hkf : k = f n
      · exact Or.inl (congrArg _ hkf)
      · exact Or.inr fun hpk ↦ hkf ((realize_arithRepPred2 _ Q n k).1 hpk).symm
  refine ⟨?_, ?_⟩
  · simp only [repFun1, BoundedFormula.realize_inf, realize_subst1, realize_bvar_M,
      Matrix.cons_val_one]
    rintro ⟨hy_fin, hθy⟩
    have hq : hV.proj y = hV.proj (evalFinOrd M (f n)) := by
      rw [proj_evalFinOrd_eq_evalNumeral M (f n)]
      exact (hθ_real (hV.proj y)).1 ((hθ_trans hy_fin).1 hθy)
    have heq := (hI.eqFormula_iff ((mem_domSet_finOrdinalInterp_iff y).2 hy_fin)
      ((mem_domSet_finOrdinalInterp_iff _).2 (isFiniteOrdinal_evalFinOrd M (f n)))).2 hq
    simp only [finOrdinalInterp_eqFormula, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl, Fin.cases_zero] at heq
    exact heq
  · rintro rfl
    simp only [repFun1, BoundedFormula.realize_inf, realize_subst1, realize_bvar_M,
      Matrix.cons_val_one]
    refine ⟨isFiniteOrdinal_evalFinOrd M (f n), (hθ_trans (isFiniteOrdinal_evalFinOrd M (f n))).2
      ((hθ_real _).2 (proj_evalFinOrd_eq_evalNumeral M (f n)))⟩

end KPRepresentability

end FirstOrder.SetTheory

end
