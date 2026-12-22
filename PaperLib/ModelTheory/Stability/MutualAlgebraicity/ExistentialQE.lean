module

public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.QFReduction
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Existential Quantifier Elimination for Mutual Algebraicity

This module establishes Laskowski's existential quantifier elimination theorem for mutually
algebraic structures (Laskowski 2009, Theorem 4.2): over any mutually algebraic `L`-structure `M`,
every `L[[M]]`-formula is equivalent in `M` to a Boolean combination of relabeled existential
formulas `∃ z_0 … z_{k-1}, θ` where `θ` is quantifier-free and mutually algebraic on all variables.

## Main declarations

- `PaperLib.FirstOrder.Language.Formula.IsBCExistentialQFMA`: inductive predicate for Boolean
  combinations
  of relabeled existential formulas `∃ z_0 … z_{k-1}, θ` with `θ` quantifier-free and mutually
  algebraic on all `m + k` variables.
- `PaperLib.FirstOrder.Language.Formula.exists_isBCExistentialQFMA_of_elim_literal_conj`:
  one-variable
  existential elimination over conjunctions of existential QF-MA literals.
- `PaperLib.FirstOrder.Language.Formula.exists_isBCExistentialQFMA_of_boundedFormula`: Laskowski's
  existential quantifier elimination theorem (Theorem 4.2) for bounded formulas.
- `PaperLib.FirstOrder.Language.Structure.exists_isBCExistentialQFMA`: Laskowski's existential
  quantifier
  elimination theorem (Theorem 4.2) for formulas on `Fin n`.

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u' w w'

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Boolean Combinations of Existential Quantifier-Free Mutually Algebraic Formulas -/

namespace Formula

section IsBCExistentialQFMA

variable {L : Language.{u, v}}

/-- Boolean combinations of relabeled existential formulas `θ.iExs (Fin k)` where
`θ : L[[M]].Formula (Fin m ⊕ Fin k)` is quantifier-free and mutually algebraic on `Fin m ⊕ Fin k`.
-/
inductive IsBCExistentialQFMA (M : Type w) [L.Structure M] :
    {n : ℕ} → L[[M]].Formula (Fin n) → Prop
  | of_relabel {m k n : ℕ} {θ : L[[M]].Formula (Fin m ⊕ Fin k)}
      (hqf : θ.IsQF) (hMA : IsMutuallyAlgebraic M θ) (ι : Fin m ↪ Fin n) :
      IsBCExistentialQFMA M ((θ.iExs (Fin k)).relabel ι)
  | bot {n : ℕ} : IsBCExistentialQFMA M (⊥ : L[[M]].Formula (Fin n))
  | imp {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)} :
      IsBCExistentialQFMA M φ₁ → IsBCExistentialQFMA M φ₂ → IsBCExistentialQFMA M (φ₁.imp φ₂)

namespace IsBCExistentialQFMA

variable {M : Type w} [L.Structure M]

/-- Every `IsBCExistentialQFMA` formula is a Boolean combination of mutually algebraic formulas. -/
lemma isBC {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : IsBCExistentialQFMA M φ) :
    IsBooleanCombinationOfMutuallyAlgebraic M φ := by
  induction hφ with
  | of_relabel _ hMA ι => exact IsBooleanCombinationOfMutuallyAlgebraic.of_relabel hMA.iExs ι
  | bot => exact IsBooleanCombinationOfMutuallyAlgebraic.bot
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Verum `⊤` belongs to `IsBCExistentialQFMA`. -/
lemma top {n : ℕ} : IsBCExistentialQFMA M (⊤ : L[[M]].Formula (Fin n)) := bot.imp bot

/-- Negation preserves `IsBCExistentialQFMA`. -/
lemma not {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : IsBCExistentialQFMA M φ) :
    IsBCExistentialQFMA M (∼φ) := hφ.imp bot

/-- Disjunction preserves `IsBCExistentialQFMA`. -/
lemma sup {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)}
    (h₁ : IsBCExistentialQFMA M φ₁) (h₂ : IsBCExistentialQFMA M φ₂) :
    IsBCExistentialQFMA M (φ₁ ⊔ φ₂) := h₁.not.imp h₂

/-- Conjunction preserves `IsBCExistentialQFMA`. -/
lemma inf {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)}
    (h₁ : IsBCExistentialQFMA M φ₁) (h₂ : IsBCExistentialQFMA M φ₂) :
    IsBCExistentialQFMA M (φ₁ ⊓ φ₂) := (h₁.imp h₂.not).not

/-- Bi-implication preserves `IsBCExistentialQFMA`. -/
lemma iff {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)}
    (h₁ : IsBCExistentialQFMA M φ₁) (h₂ : IsBCExistentialQFMA M φ₂) :
    IsBCExistentialQFMA M (φ₁.iff φ₂) := (h₁.imp h₂).inf (h₂.imp h₁)

/-- Finite list conjunction preserves `IsBCExistentialQFMA`. -/
lemma listInf {n : ℕ} {fs : List (L[[M]].Formula (Fin n))}
    (hfs : ∀ φ ∈ fs, IsBCExistentialQFMA M φ) :
    IsBCExistentialQFMA M (BoundedFormula.listInf fs) := by
  induction fs with
  | nil => exact top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).inf (ih fun ψ h ↦ hfs ψ (List.mem_cons_of_mem φ h))

/-- Finite list disjunction preserves `IsBCExistentialQFMA`. -/
lemma listSup {n : ℕ} {fs : List (L[[M]].Formula (Fin n))}
    (hfs : ∀ φ ∈ fs, IsBCExistentialQFMA M φ) :
    IsBCExistentialQFMA M (BoundedFormula.listSup fs) := by
  induction fs with
  | nil => exact bot
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).sup (ih fun ψ h ↦ hfs ψ (List.mem_cons_of_mem φ h))

/-- Every `IsBCQFMA` formula is equivalent in `M` to an `IsBCExistentialQFMA` formula (using `0`
existential variables on each atom). -/
lemma exists_isBCExistentialQFMA_of_isBCQFMA {n : ℕ} {φ : L[[M]].Formula (Fin n)}
    (hφ : IsBCQFMA M φ) :
    ∃ ψ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧ IsBCExistentialQFMA M ψ := by
  induction hφ with
  | @of_relabel m n ψ hqf hMA ι =>
    let ψ₀ : L[[M]].Formula (Fin m ⊕ Fin 0) := ψ.relabel Sum.inl
    have hqf₀ : ψ₀.IsQF := IsBCQFMA.isQF_formula_relabel Sum.inl hqf
    have hMA₀ : IsMutuallyAlgebraic M ψ₀ :=
      (isMutuallyAlgebraic_relabel_equiv
        { toFun := Sum.inl, invFun := Sum.elim id Fin.elim0,
          left_inv := fun _ ↦ rfl,
          right_inv := fun x ↦ by cases x with | inl _ => rfl | inr j => exact j.elim0 }
        ψ).mpr hMA
    refine ⟨(ψ₀.iExs (Fin 0)).relabel ι, fun a ↦ ?_, of_relabel hqf₀ hMA₀ ι⟩
    rw [Formula.realize_relabel, Formula.realize_relabel, Formula.realize_iExs]
    refine ⟨fun h ↦ ⟨Fin.elim0, ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    · dsimp only [ψ₀]; rw [Formula.realize_relabel]; exact h
    · dsimp only [ψ₀] at hw; rw [Formula.realize_relabel] at hw; exact hw
  | bot => exact ⟨⊥, fun _ ↦ Iff.rfl, bot⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, he₁, hb₁⟩ := ih₁; obtain ⟨ψ₂, he₂, hb₂⟩ := ih₂
    exact ⟨ψ₁.imp ψ₂, fun a ↦ by rw [Formula.Realize, BoundedFormula.realize_imp, ← Formula.Realize,
      ← Formula.Realize, he₁ a, he₂ a]; rfl, hb₁.imp hb₂⟩

/-- Relabeling an `IsBCExistentialQFMA` formula along an injective embedding `ι : Fin n ↪ Fin n'`
preserves `IsBCExistentialQFMA`. -/
lemma relabel_emb {n n' : ℕ} (ι' : Fin n ↪ Fin n') {φ : L[[M]].Formula (Fin n)}
    (hφ : IsBCExistentialQFMA M φ) : IsBCExistentialQFMA M (φ.relabel ι') := by
  revert n'
  induction hφ with
  | of_relabel hqf hMA ι =>
    intro n' ι'; rw [relabel_relabel]; exact of_relabel hqf hMA (ι.trans ι')
  | bot => intro _ _; exact bot
  | imp _ _ ih₁ ih₂ => intro n' ι'; exact (ih₁ ι').imp (ih₂ ι')

private inductive ExGenBool {L' : Language.{u, v}} {α : Type u'} (Atom : L'.Formula α → Prop) :
    L'.Formula α → Prop
  | of_atom {φ : L'.Formula α} (h : Atom φ) : ExGenBool Atom φ
  | bot : ExGenBool Atom ⊥
  | imp {φ₁ φ₂ : L'.Formula α} : ExGenBool Atom φ₁ → ExGenBool Atom φ₂ → ExGenBool Atom (φ₁.imp φ₂)

private theorem exGenBool_exists_dnf {L' : Language.{u, v}} {M' : Type w} [L'.Structure M']
    {α : Type u'} {Atom : L'.Formula α → Prop} {φ : L'.Formula α} (hφ : ExGenBool Atom φ) :
    ∃ clauses : List (List (L'.Formula α)),
      (∀ a : α → M', φ.Realize a ↔
        Formula.Realize (BoundedFormula.listSup (clauses.map BoundedFormula.listInf)) a) ∧
      (∀ cl ∈ clauses, ∀ lit ∈ cl, ∃ ψ : L'.Formula α, Atom ψ ∧ (lit = ψ ∨ lit = ∼ψ)) := by
  have hboth : ∃ pos neg : List (List (L'.Formula α)),
      (∀ a : α → M', φ.Realize a ↔
        Formula.Realize (BoundedFormula.listSup (pos.map BoundedFormula.listInf)) a) ∧
      (∀ a : α → M', Formula.Realize (∼φ) a ↔
        Formula.Realize (BoundedFormula.listSup (neg.map BoundedFormula.listInf)) a) ∧
      (∀ cl ∈ pos, ∀ lit ∈ cl, ∃ ψ, Atom ψ ∧ (lit = ψ ∨ lit = ∼ψ)) ∧
      (∀ cl ∈ neg, ∀ lit ∈ cl, ∃ ψ, Atom ψ ∧ (lit = ψ ∨ lit = ∼ψ)) := by
    induction hφ with
    | of_atom hψ =>
      rename_i ψ
      refine ⟨[([ψ])], [([∼ψ])], fun _ ↦ by simp [Formula.Realize],
        fun _ ↦ by simp [Formula.Realize], ?_, ?_⟩
      · intro cl hc lit hl; rw [List.mem_singleton] at hc; rw [hc, List.mem_singleton] at hl
        exact ⟨ψ, hψ, Or.inl hl⟩
      · intro cl hc lit hl; rw [List.mem_singleton] at hc; rw [hc, List.mem_singleton] at hl
        exact ⟨ψ, hψ, Or.inr hl⟩
    | bot =>
      refine ⟨[], [([])], fun _ ↦ by simp [Formula.Realize], fun _ ↦ by simp [Formula.Realize],
        fun _ h ↦ by simp at h,
        fun cl hc _ hl ↦ by rw [List.mem_singleton] at hc; subst hc; simp at hl⟩
    | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
      obtain ⟨p₁, n₁, hp₁, hn₁, hpg₁, hng₁⟩ := ih₁
      obtain ⟨p₂, n₂, hp₂, hn₂, hpg₂, hng₂⟩ := ih₂
      refine ⟨n₁.append p₂, p₁.flatMap fun c₁ ↦ n₂.map fun c₂ ↦ c₁ ++ c₂, ?_, ?_, ?_, ?_⟩
      · intro a
        simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_imp,
          BoundedFormula.realize_listSup, List.mem_map, exists_exists_and_eq_and] at hn₁ hp₂ ⊢
        simp only [List.append_eq, List.mem_append]; rw [imp_iff_not_or, hn₁ a, hp₂ a]
        exact ⟨fun h ↦ h.elim (fun ⟨c, hc, hs⟩ ↦ ⟨c, Or.inl hc, hs⟩)
            (fun ⟨c, hc, hs⟩ ↦ ⟨c, Or.inr hc, hs⟩),
          fun ⟨c, hc, hs⟩ ↦ hc.elim (fun h ↦ Or.inl ⟨c, h, hs⟩) (fun h ↦ Or.inr ⟨c, h, hs⟩)⟩
      · intro a
        simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_imp,
          not_imp, BoundedFormula.realize_listSup, List.mem_map, exists_exists_and_eq_and]
          at hp₁ hn₂ ⊢
        rw [hp₁ a, hn₂ a]
        simp only [List.mem_flatMap, List.mem_map, BoundedFormula.realize_listInf]
        exact ⟨fun ⟨⟨c₁, hc₁, hs₁⟩, ⟨c₂, hc₂, hs₂⟩⟩ ↦ ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
            fun l hl ↦ (List.mem_append.mp hl).elim (hs₁ l) (hs₂ l)⟩,
          fun ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hs⟩ ↦
            ⟨⟨c₁, hc₁, fun l hl ↦ hs l (List.mem_append_left _ hl)⟩,
              ⟨c₂, hc₂, fun l hl ↦ hs l (List.mem_append_right _ hl)⟩⟩⟩
      · exact fun cl hc lit hl ↦
          (List.mem_append.mp hc).elim (fun h ↦ hng₁ cl h lit hl) (fun h ↦ hpg₂ cl h lit hl)
      · intro cl hc lit hl; simp only [List.mem_flatMap, List.mem_map] at hc
        rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
        exact (List.mem_append.mp hl).elim (hpg₁ c₁ hc₁ lit) (hng₂ c₂ hc₂ lit)
  obtain ⟨pos, _, hpos, _, hlit, _⟩ := hboth; exact ⟨pos, hpos, hlit⟩

/-- Disjunctive normal form for `IsBCExistentialQFMA`: every `IsBCExistentialQFMA` formula is
equivalent in `M` to a disjunction of conjunctions of positive or negated relabeled existential
QF-MA atoms. -/
theorem exists_dnf {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : IsBCExistentialQFMA M φ) :
    ∃ clauses : List (List (L[[M]].Formula (Fin n))),
      (∀ a : Fin n → M, φ.Realize a ↔
        Formula.Realize (BoundedFormula.listSup (clauses.map BoundedFormula.listInf)) a) ∧
      (∀ cl ∈ clauses, ∀ lit ∈ cl,
        ∃ (m k : ℕ) (θ : L[[M]].Formula (Fin m ⊕ Fin k)) (ι : Fin m ↪ Fin n),
          θ.IsQF ∧ IsMutuallyAlgebraic M θ ∧
            (lit = (θ.iExs (Fin k)).relabel ι ∨ lit = ∼((θ.iExs (Fin k)).relabel ι))) := by
  have hg : ExGenBool (fun χ ↦ ∃ (m k : ℕ) (θ : L[[M]].Formula (Fin m ⊕ Fin k)) (ι : Fin m ↪ Fin n),
      θ.IsQF ∧ IsMutuallyAlgebraic M θ ∧ χ = (θ.iExs (Fin k)).relabel ι) φ := by
    induction hφ with
    | of_relabel hqf hMA ι => exact ExGenBool.of_atom ⟨_, _, _, ι, hqf, hMA, rfl⟩
    | bot => exact ExGenBool.bot
    | imp _ _ ih₁ ih₂ => exact ExGenBool.imp ih₁ ih₂
  obtain ⟨cls, hcls, hlit⟩ := exGenBool_exists_dnf (M' := M) hg
  refine ⟨cls, hcls, fun cl hcl lit hl ↦ ?_⟩
  obtain ⟨χ, ⟨m, k, θ, ι, hqf, hMA, rfl⟩, rfl | rfl⟩ := hlit cl hcl lit hl <;>
    [exact ⟨m, k, θ, ι, hqf, hMA, Or.inl rfl⟩; exact ⟨m, k, θ, ι, hqf, hMA, Or.inr rfl⟩]

end IsBCExistentialQFMA

end IsBCExistentialQFMA

/-! ### 2. One-Variable Quantifier Elimination and Laskowski's Theorem 4.2 -/

section ExistentialQEProof

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private abbrev ExQFEdge (L : Language.{u, v}) (M : Type w) (n : ℕ) :=
  Σ (m k : ℕ), L[[M]].Formula (Fin m ⊕ Fin k) × (Fin m ↪ Fin n ⊕ Fin 1)

private abbrev ExQFUnary (L : Language.{u, v}) (M : Type w) :=
  Σ (k : ℕ), L[[M]].Formula (Fin 1 ⊕ Fin k)

private noncomputable def extractInl {n : ℕ} : ∀ (x : Fin n ⊕ Fin 1), x ≠ Sum.inr 0 → Fin n
  | Sum.inl i, _ => i
  | Sum.inr r, h => False.elim (h (congrArg Sum.inr (Fin.eq_zero r)))

private lemma extractInl_inl {n : ℕ} {x : Fin n ⊕ Fin 1} (hx : x ≠ Sum.inr 0) :
    (Sum.inl (extractInl x hx) : Fin n ⊕ Fin 1) = x := by
  cases x with
  | inl i => rfl
  | inr r => exact False.elim (hx (congrArg Sum.inr (Fin.eq_zero r)))

private lemma extractInl_inj {n : ℕ} {x y : Fin n ⊕ Fin 1} (hx : x ≠ Sum.inr 0)
    (hy : y ≠ Sum.inr 0) (h : extractInl x hx = extractInl y hy) : x = y := by
  rw [← extractInl_inl hx, ← extractInl_inl hy, h]

private lemma substConstExQFEdge {n : ℕ} (e : ExQFEdge L M n)
    (hMA : IsMutuallyAlgebraic M e.2.2.1) (hqf : e.2.2.1.IsQF)
    (hr : Sum.inr 0 ∈ Set.range e.2.2.2) (y₀ : M) :
    ∃ χ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M,
        ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize (Sum.elim a fun _ ↦ y₀) ↔
          χ.Realize a) ∧
      IsBCExistentialQFMA M χ := by
  classical
  rcases e with ⟨m, k, θ, ι⟩
  obtain ⟨r₀, hr₀⟩ := hr
  let S : Finset (Fin m) := Finset.univ.erase r₀
  let eS : ↥S ≃ Fin S.card := S.equivFin
  let toSum : Fin m → Fin S.card ⊕ Fin 1 := fun i ↦
    if hi : i = r₀ then Sum.inr 0
    else Sum.inl (eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)
  let ofSum : Fin S.card ⊕ Fin 1 → Fin m := Sum.elim (fun j ↦ (eS.symm j).val) (fun _ ↦ r₀)
  let e₁ : Fin m ≃ Fin S.card ⊕ Fin 1 :=
    { toFun := toSum, invFun := ofSum
      left_inv := fun i ↦ by
        dsimp only [toSum, ofSum]; split_ifs with hi
        · exact hi.symm
        · simp
      right_inv := fun u ↦ by
        rcases u with j | r
        · have hne : (eS.symm j).val ≠ r₀ := (Finset.mem_erase.mp (eS.symm j).property).1
          dsimp only [toSum, ofSum]; split_ifs with h; exacts [absurd h hne, by simp]
        · rw [Fin.eq_zero r]; dsimp only [toSum, ofSum]; simp }
  let e₁Sum : (Fin m ⊕ Fin k) ≃ (Fin S.card ⊕ Fin k) ⊕ Fin 1 :=
    { toFun := Sum.elim (fun i ↦ Sum.map Sum.inl id (e₁ i)) (fun z ↦ Sum.inl (Sum.inr z))
      invFun := Sum.elim (Sum.elim (fun j ↦ Sum.inl (e₁.symm (Sum.inl j))) Sum.inr)
        (fun _ ↦ Sum.inl (e₁.symm (Sum.inr 0)))
      left_inv := fun x ↦ by
        rcases x with i | z
        · cases h : e₁ i with
          | inl j =>
            have h1 : e₁.symm (Sum.inl j) = i := e₁.symm_apply_eq.mpr h.symm
            simp [h, h1]
          | inr r =>
            rw [Fin.eq_zero r] at h
            have h1 : e₁.symm (Sum.inr 0) = i := e₁.symm_apply_eq.mpr h.symm
            simp [h, h1]
        · rfl
      right_inv := fun x ↦ by
        rcases x with (j | z) | r
        · simp
        · rfl
        · rw [Fin.eq_zero r]; simp }
  let θ₁ : L[[M]].Formula ((Fin S.card ⊕ Fin k) ⊕ Fin 1) := θ.relabel e₁Sum
  have hθ₁_qf : θ₁.IsQF := IsBCQFMA.isQF_formula_relabel e₁Sum hqf
  have hθ₁_MA : IsMutuallyAlgebraic M θ₁ := (isMutuallyAlgebraic_relabel_equiv e₁Sum θ).mpr hMA
  let θ₂ : L[[M]].Formula (Fin S.card ⊕ Fin k) :=
    θ₁.subst (Sum.elim Term.var fun (_ : Fin 1) ↦ (L.con y₀).term)
  have hθ₂_qf : θ₂.IsQF := isQF_formula_subst hθ₁_qf _
  have hθ₂_MA : IsMutuallyAlgebraic M θ₂ := hθ₁_MA.subst_sum_const (fun _ ↦ y₀)
  have hne_inr : ∀ j : Fin S.card, ι (eS.symm j).val ≠ Sum.inr 0 := fun j h ↦
    (Finset.mem_erase.mp (eS.symm j).property).1 (ι.injective (h.trans hr₀.symm))
  let ι' : Fin S.card ↪ Fin n :=
    { toFun := fun j ↦ extractInl (ι (eS.symm j).val) (hne_inr j)
      inj' := fun j₁ j₂ hEq ↦ eS.symm.injective (Subtype.ext (ι.injective
        (extractInl_inj (hne_inr j₁) (hne_inr j₂) hEq))) }
  have hι'_eq : ∀ j : Fin S.card, (Sum.inl (ι' j) : Fin n ⊕ Fin 1) = ι (eS.symm j).val := fun j ↦
    extractInl_inl (hne_inr j)
  refine ⟨(θ₂.iExs (Fin k)).relabel ι', fun a ↦ ?_,
    IsBCExistentialQFMA.of_relabel hθ₂_qf hθ₂_MA ι'⟩
  rw [Formula.realize_relabel, Formula.realize_relabel, Formula.realize_iExs, Formula.realize_iExs]
  refine exists_congr fun zs ↦ ?_
  change BoundedFormula.Realize θ (Sum.elim ((Sum.elim a fun _ ↦ y₀) ∘ ⇑ι) zs) default ↔
    BoundedFormula.Realize
      (θ₁.subst (Sum.elim Term.var fun (_ : Fin 1) ↦ (L.con y₀).term))
      (Sum.elim (a ∘ ⇑ι') zs) default
  rw [BoundedFormula.realize_subst]
  have hsub : (fun u : (Fin S.card ⊕ Fin k) ⊕ Fin 1 ↦
        Term.realize (Sum.elim (a ∘ ⇑ι') zs)
          (Sum.elim Term.var (fun (_ : Fin 1) ↦ (L.con y₀).term) u)) =
      Sum.elim (Sum.elim (a ∘ ⇑ι') zs) (fun (_ : Fin 1) ↦ y₀) := by
    ext u; rcases u with (j | z) | r <;> [simp; simp; (simp [Constants.term, Language.con]; rfl)]
  change _ ↔ θ₁.Realize (fun u ↦ _)
  rw [hsub]; dsimp only [θ₁]; rw [Formula.realize_relabel]
  have hEq : Sum.elim (Sum.elim (a ∘ ⇑ι') zs) (fun _ ↦ y₀) ∘ ⇑e₁Sum =
      Sum.elim (Sum.elim a (fun _ ↦ y₀) ∘ ⇑ι) zs := by
    ext x; rcases x with i | z
    · dsimp only [Function.comp_apply, e₁Sum, Equiv.coe_fn_mk, Sum.elim_inl, e₁, toSum]
      split_ifs with hi
      · rw [hi, hr₀]; rfl
      · have h1 := hι'_eq (eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)
        simp only [eS.symm_apply_apply] at h1
        have h2 : Sum.elim a (fun _ ↦ y₀) (Sum.inl (ι' (eS ⟨i, _⟩))) =
            Sum.elim a (fun _ ↦ y₀) (ι i) :=
          congrArg (Sum.elim a fun _ ↦ y₀) h1
        simpa using h2
    · rfl
  change θ.Realize _ ↔ θ.Realize _
  rw [hEq]

private lemma split_exqf_lits {n : ℕ} (lits : List (L[[M]].Formula (Fin n ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits,
      ∃ (m k : ℕ) (θ : L[[M]].Formula (Fin m ⊕ Fin k)) (ι : Fin m ↪ Fin n ⊕ Fin 1),
        θ.IsQF ∧ IsMutuallyAlgebraic M θ ∧
          (lit = (θ.iExs (Fin k)).relabel ι ∨ lit = ∼((θ.iExs (Fin k)).relabel ι))) :
    ∃ (freePart : L[[M]].Formula (Fin n))
      (posUnaries negUnaries : List (ExQFUnary L M))
      (posEdges negEdges : List (ExQFEdge L M n)),
      IsBCExistentialQFMA M freePart ∧
      (∀ u ∈ posUnaries, u.2.IsQF ∧ IsMutuallyAlgebraic M u.2) ∧
      (∀ u ∈ negUnaries, u.2.IsQF ∧ IsMutuallyAlgebraic M u.2) ∧
      (∀ e ∈ posEdges, e.2.2.1.IsQF ∧ IsMutuallyAlgebraic M e.2.2.1 ∧
        2 ≤ e.1 ∧ Sum.inr 0 ∈ Set.range e.2.2.2) ∧
      (∀ e ∈ negEdges, e.2.2.1.IsQF ∧ IsMutuallyAlgebraic M e.2.2.1 ∧
        2 ≤ e.1 ∧ Sum.inr 0 ∈ Set.range e.2.2.2) ∧
      ∀ (a : Fin n → M) (y : M),
        Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y) ↔
          freePart.Realize a ∧
            (∀ u ∈ posUnaries, (u.2.iExs (Fin u.1)).Realize (fun _ ↦ y)) ∧
            (∀ u ∈ negUnaries, ¬ (u.2.iExs (Fin u.1)).Realize (fun _ ↦ y)) ∧
            (∀ e ∈ posEdges,
              ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize (Sum.elim a fun _ ↦ y)) ∧
            (∀ e ∈ negEdges,
              ¬ ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize (Sum.elim a fun _ ↦ y)) := by
  classical
  induction lits with
  | nil =>
    exact ⟨⊤, [], [], [], [], IsBCExistentialQFMA.top,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ _ ↦ by simp [Formula.Realize]⟩
  | cons lit rest ih =>
    obtain ⟨fR, puR, nuR, peR, neR, hfR, hpuR, hnuR, hpeR, hneR, hR⟩ :=
      ih fun l hl ↦ hlits l (List.mem_cons_of_mem _ hl)
    have hcons : ∀ (l : L[[M]].Formula (Fin n ⊕ Fin 1)) (a : Fin n → M) (y : M),
        Formula.Realize (BoundedFormula.listInf (l :: rest)) (Sum.elim a fun _ ↦ y) ↔
          l.Realize (Sum.elim a fun _ ↦ y) ∧
            Formula.Realize (BoundedFormula.listInf rest) (Sum.elim a fun _ ↦ y) :=
      fun _ _ _ ↦ by simp [Formula.Realize, BoundedFormula.realize_listInf]
    obtain ⟨m, k, θ, ι, hqf, hMA, hlit⟩ := hlits lit List.mem_cons_self
    by_cases hr : Sum.inr 0 ∈ Set.range ι
    · cases m with
      | zero => exact False.elim (by obtain ⟨r, _⟩ := hr; exact r.elim0)
      | succ m₁ =>
        cases m₁ with
        | zero =>
          have hι0 : ∀ (a : Fin n → M) (y : M),
              Sum.elim a (fun _ ↦ y) ∘ ⇑ι = fun _ ↦ y := fun a y ↦ by
            obtain ⟨r, hr0⟩ := hr; ext i; rw [Fin.eq_zero i, Fin.eq_zero r] at *; simp [hr0]
          let uItem : ExQFUnary L M := ⟨k, θ⟩
          rcases hlit with rfl | rfl
          · refine ⟨fR, uItem :: puR, nuR, peR, neR, hfR,
              fun u hu ↦ by
                rcases List.mem_cons.mp hu with rfl | h'; exacts [⟨hqf, hMA⟩, hpuR u h'],
              hnuR, hpeR, hneR, fun a y ↦ ?_⟩
            rw [hcons, Formula.realize_relabel, hι0 a y, hR a y]
            simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h2, ⟨h1, h3⟩, h4, h5, h6⟩,
              fun ⟨h2, ⟨h1, h3⟩, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
          · refine ⟨fR, puR, uItem :: nuR, peR, neR, hfR, hpuR,
              fun u hu ↦ by
                rcases List.mem_cons.mp hu with rfl | h'; exacts [⟨hqf, hMA⟩, hnuR u h'],
              hpeR, hneR, fun a y ↦ ?_⟩
            rw [hcons, Formula.Realize, BoundedFormula.realize_not, ← Formula.Realize,
              Formula.realize_relabel, hι0 a y, hR a y]
            simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h2, h3, ⟨h1, h4⟩, h5, h6⟩,
              fun ⟨h2, h3, ⟨h1, h4⟩, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
        | succ m' =>
          let edge : ExQFEdge L M n := ⟨m' + 2, k, θ, ι⟩
          rcases hlit with rfl | rfl
          · refine ⟨fR, puR, nuR, edge :: peR, neR, hfR, hpuR, hnuR,
              fun e he ↦ by
                rcases List.mem_cons.mp he with rfl | h'
                · exact ⟨hqf, hMA, by dsimp only [edge]; omega, hr⟩
                · exact hpeR e h',
              hneR, fun a y ↦ ?_⟩
            rw [hcons, hR a y]; simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h2, h3, h4, ⟨h1, h5⟩, h6⟩,
              fun ⟨h2, h3, h4, ⟨h1, h5⟩, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
          · refine ⟨fR, puR, nuR, peR, edge :: neR, hfR, hpuR, hnuR, hpeR,
              fun e he ↦ by
                rcases List.mem_cons.mp he with rfl | h'
                · exact ⟨hqf, hMA, by dsimp only [edge]; omega, hr⟩
                · exact hneR e h',
              fun a y ↦ ?_⟩
            rw [hcons, hR a y]; simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h2, h3, h4, h5, ⟨h1, h6⟩⟩,
              fun ⟨h2, h3, h4, h5, ⟨h1, h6⟩⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · have hne : ∀ i : Fin m, ι i ≠ Sum.inr 0 := fun i h ↦ hr ⟨i, h⟩
      let ι' : Fin m ↪ Fin n :=
        { toFun := fun i ↦ extractInl (ι i) (hne i)
          inj' := fun i₁ i₂ hEq ↦ ι.injective (extractInl_inj (hne i₁) (hne i₂) hEq) }
      have hιeq : ∀ (a : Fin n → M) (y : M), Sum.elim a (fun _ ↦ y) ∘ ⇑ι = a ∘ ⇑ι' := fun a y ↦ by
        ext i; dsimp only [Function.comp_apply]; rw [← extractInl_inl (hne i)]; rfl
      rcases hlit with rfl | rfl
      · refine ⟨((θ.iExs (Fin k)).relabel ι') ⊓ fR, puR, nuR, peR, neR,
          (IsBCExistentialQFMA.of_relabel hqf hMA ι').inf hfR, hpuR, hnuR, hpeR, hneR, fun a y ↦ ?_⟩
        rw [hcons, Formula.realize_relabel, hιeq a y, hR a y]
        have hrel' : Formula.Realize (((θ.iExs (Fin k)).relabel ι') ⊓ fR) a ↔
            (θ.iExs (Fin k)).Realize (a ∘ ⇑ι') ∧ fR.Realize a := by
          rw [Formula.Realize, BoundedFormula.realize_inf,
            ← Formula.Realize, Formula.realize_relabel]; rfl
        rw [hrel']; exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩,
          fun ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
      · refine ⟨(∼((θ.iExs (Fin k)).relabel ι')) ⊓ fR, puR, nuR, peR, neR,
          (IsBCExistentialQFMA.of_relabel hqf hMA ι').not.inf hfR, hpuR, hnuR, hpeR, hneR,
          fun a y ↦ ?_⟩
        rw [hcons, Formula.Realize, BoundedFormula.realize_not, ← Formula.Realize,
          Formula.realize_relabel, hιeq a y, hR a y]
        have hrel' : Formula.Realize ((∼((θ.iExs (Fin k)).relabel ι')) ⊓ fR) a ↔
            (¬ (θ.iExs (Fin k)).Realize (a ∘ ⇑ι')) ∧ fR.Realize a := by
          rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
            ← Formula.Realize, Formula.realize_relabel]; rfl
        rw [hrel']; exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩,
          fun ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

private lemma encard_ge_iff_exists_injective' {α : Type*} (S : Set α) (s : ℕ) :
    (s : ℕ∞) ≤ S.encard ↔ ∃ ys : Fin s → α, Function.Injective ys ∧ ∀ u : Fin s, ys u ∈ S := by
  constructor
  · intro hs; rcases S.finite_or_infinite with hfin | hinf
    · have hle : s ≤ hfin.toFinset.card := by
        rw [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]; exact hs
      obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le (by simpa using hle) :
        Nonempty (Fin s ↪ ↥hfin.toFinset))
      exact ⟨fun u ↦ (f u).val, fun _ _ h ↦ f.injective (Subtype.ext h),
        fun u ↦ hfin.mem_toFinset.mp (f u).property⟩
    · obtain ⟨t, htS, hcard⟩ := hinf.exists_subset_card_eq s
      let e := (Fintype.equivFinOfCardEq (by simp [hcard]) : ↥t ≃ Fin s).symm
      exact ⟨fun u ↦ (e u).val, fun _ _ h ↦ e.injective (Subtype.ext h), fun u ↦ htS (e u).property⟩
  · rintro ⟨ys, hinj, hmem⟩
    have hcard : (s : ℕ∞) = (Set.range ys).encard := by
      rw [← Set.image_univ, hinj.encard_image]; simp
    rw [hcard]; exact Set.encard_mono (Set.range_subset_iff.mpr hmem)

private inductive AuxVar {L : Language.{u, v}} {M : Type w} {n s : ℕ}
    (edgeList : Fin s → List (ExQFEdge L M n)) (unaryList : Fin s → List (ExQFUnary L M)) : Type
  | edge (item : Σ u : Fin s, Fin (edgeList u).length) (z : Fin ((edgeList item.1).get item.2).2.1)
  | unary (item : Σ u : Fin s, Fin (unaryList u).length) (z : Fin ((unaryList item.1).get item.2).1)

private instance instFintypeAuxVar {L : Language.{u, v}} {M : Type w} {n s : ℕ}
    (edgeList : Fin s → List (ExQFEdge L M n)) (unaryList : Fin s → List (ExQFUnary L M)) :
    Fintype (AuxVar edgeList unaryList) :=
  Fintype.ofEquiv
    ((Σ item : (Σ u : Fin s, Fin (edgeList u).length), Fin ((edgeList item.1).get item.2).2.1) ⊕
      (Σ item : (Σ u : Fin s, Fin (unaryList u).length), Fin ((unaryList item.1).get item.2).1))
    { toFun := Sum.elim (fun p ↦ AuxVar.edge p.1 p.2) (fun p ↦ AuxVar.unary p.1 p.2)
      invFun := fun x ↦ match x with
        | AuxVar.edge item z => Sum.inl ⟨item, z⟩
        | AuxVar.unary item z => Sum.inr ⟨item, z⟩
      left_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

private lemma exists_hasAtLeast_isBCExQFMA {n s : ℕ} (hs : 1 ≤ s)
    (anchor : ExQFEdge L M n) (hanch_m : 2 ≤ anchor.1)
    (hanch_r : Sum.inr 0 ∈ Set.range anchor.2.2.2)
    (edgeList : Fin s → List (ExQFEdge L M n))
    (unaryList : Fin s → List (ExQFUnary L M))
    (hEdgeOK : ∀ u : Fin s, ∀ e ∈ edgeList u,
      e.2.2.1.IsQF ∧ IsMutuallyAlgebraic M e.2.2.1 ∧ Sum.inr 0 ∈ Set.range e.2.2.2)
    (hUnaryOK : ∀ u : Fin s, ∀ w ∈ unaryList u,
      w.2.IsQF ∧ IsMutuallyAlgebraic M w.2)
    (hanch_mem : ∀ u : Fin s, anchor ∈ edgeList u) :
    ∃ χ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, χ.Realize a ↔
        ∃ ys : Fin s → M, Function.Injective ys ∧
          (∀ (u : Fin s), ∀ e ∈ edgeList u,
            ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize (Sum.elim a fun _ ↦ ys u)) ∧
          (∀ (u : Fin s), ∀ w ∈ unaryList u,
            (w.2.iExs (Fin w.1)).Realize (fun _ ↦ ys u))) ∧
      IsBCExistentialQFMA M χ := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
    ∃ u : Fin s, ∃ e ∈ edgeList u, Sum.inl x ∈ Set.range e.2.2.2
  let eU : ↥U ≃ Fin U.card := U.equivFin
  obtain ⟨x₀, hx₀U, i₀_anch, hi₀_anch⟩ :
      ∃ x₀ : Fin n, x₀ ∈ U ∧ ∃ i₀ : Fin anchor.1, anchor.2.2.2 i₀ = Sum.inl x₀ := by
    obtain ⟨r₀, hr₀⟩ := hanch_r
    let i₀ : Fin anchor.1 := if r₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi₀ : i₀ ≠ r₀ := by
      dsimp only [i₀]; split_ifs with h
      · exact fun heq ↦ absurd (Fin.mk.inj (heq.trans h)) (by decide)
      · exact Ne.symm h
    have hne : anchor.2.2.2 i₀ ≠ Sum.inr 0 :=
      fun h ↦ hi₀ (anchor.2.2.2.injective (h.trans hr₀.symm))
    cases hval : anchor.2.2.2 i₀ with
    | inr r => rw [Fin.eq_zero r] at hval; exact False.elim (hne hval)
    | inl x₀ =>
      let u₀ : Fin s := ⟨0, by omega⟩
      exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, anchor, hanch_mem u₀, i₀, hval⟩,
        i₀, hval⟩
  let embedVal (u : Fin s) (e : ExQFEdge L M n) (he : e ∈ edgeList u) :
      Fin e.1 → Fin U.card ⊕ Fin s := fun i ↦
    match h : e.2.2.2 i with
    | Sum.inl x => Sum.inl (eU ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, e, he, i, h⟩⟩)
    | Sum.inr _ => Sum.inr u
  have hembed_inl : ∀ u e he i x, e.2.2.2 i = Sum.inl x →
      ∃ hx : x ∈ U, embedVal u e he i = Sum.inl (eU ⟨x, hx⟩) := fun u e he i x hi ↦ by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, e, he, i, hi⟩, ?_⟩
    dsimp only [embedVal]; split
    · rename_i x' hx'; have := Sum.inl.inj (hi.symm.trans hx'); subst this; rfl
    · rename_i hx'; exact absurd (hi.symm.trans hx') (by simp)
  have hembed_inr : ∀ u e he i r, e.2.2.2 i = Sum.inr r →
      embedVal u e he i = Sum.inr u := fun u e he i r hi ↦ by
    dsimp only [embedVal]; split
    · rename_i hx'; exact absurd (hi.symm.trans hx') (by simp)
    · rfl
  let Base := Fin (U.card + s)
  let edgeItems : List (Σ u : Fin s, Fin (edgeList u).length) :=
    (List.finRange s).flatMap fun u ↦ (List.finRange (edgeList u).length).map fun idx ↦ ⟨u, idx⟩
  let unaryItems : List (Σ u : Fin s, Fin (unaryList u).length) :=
    (List.finRange s).flatMap fun u ↦ (List.finRange (unaryList u).length).map fun idx ↦ ⟨u, idx⟩
  let eAux : AuxVar edgeList unaryList ≃ Fin (Fintype.card (AuxVar edgeList unaryList)) :=
    Fintype.equivFin _
  let nAux : ℕ := Fintype.card (AuxVar edgeList unaryList)
  let Total := Fin ((U.card + s) + nAux)
  let liftBase (b : Base) : Total := finSumFinEquiv (Sum.inl b)
  let liftAux (z : AuxVar edgeList unaryList) : Total := finSumFinEquiv (Sum.inr (eAux z))
  let edgeToFun (item : Σ u : Fin s, Fin (edgeList u).length) :
      Fin (((edgeList item.1).get item.2).1 + ((edgeList item.1).get item.2).2.1) → Total :=
    fun idx ↦ match finSumFinEquiv.symm idx with
      | Sum.inl i => liftBase (finSumFinEquiv (embedVal item.1 _ (List.get_mem _ _) i))
      | Sum.inr z => liftAux (AuxVar.edge item z)
  let edgeHyper (item : Σ u : Fin s, Fin (edgeList u).length) :
      Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Total) :=
    let u := item.1; let e := (edgeList u).get item.2; let he : e ∈ edgeList u := List.get_mem _ _
    ⟨e.1 + e.2.1, e.2.2.1.relabel ⇑finSumFinEquiv,
      { toFun := edgeToFun item
        inj' := fun idx₁ idx₂ hEq ↦ by
          dsimp only [edgeToFun] at hEq
          apply finSumFinEquiv.symm.injective
          cases h₁ : finSumFinEquiv.symm idx₁ with
          | inl i₁ =>
            cases h₂ : finSumFinEquiv.symm idx₂ with
            | inl i₂ =>
              rw [h₁, h₂] at hEq
              have hb := finSumFinEquiv.injective (Sum.inl.inj (finSumFinEquiv.injective hEq))
              congr 1
              cases hi₁ : e.2.2.2 i₁ with
              | inl x₁ =>
                obtain ⟨_, heq₁⟩ := hembed_inl u e he i₁ x₁ hi₁
                cases hi₂ : e.2.2.2 i₂ with
                | inl x₂ =>
                  obtain ⟨_, heq₂⟩ := hembed_inl u e he i₂ x₂ hi₂
                  rw [heq₁, heq₂] at hb; apply e.2.2.2.injective; rw [hi₁, hi₂]
                  exact congrArg Sum.inl (congrArg Subtype.val (eU.injective (Sum.inl.inj hb)))
                | inr r₂ => rw [heq₁, hembed_inr u e he i₂ r₂ hi₂] at hb; simp at hb
              | inr r₁ =>
                rw [hembed_inr u e he i₁ r₁ hi₁] at hb
                cases hi₂ : e.2.2.2 i₂ with
                | inl x₂ =>
                  obtain ⟨_, heq₂⟩ := hembed_inl u e he i₂ x₂ hi₂; rw [heq₂] at hb; simp at hb
                | inr r₂ =>
                  apply e.2.2.2.injective; rw [hi₁, hi₂]
                  exact congrArg Sum.inr (Subsingleton.elim r₁ r₂)
            | inr z₂ => rw [h₁, h₂] at hEq; exact absurd (finSumFinEquiv.injective hEq) (by simp)
          | inr z₁ =>
            cases h₂ : finSumFinEquiv.symm idx₂ with
            | inl i₂ => rw [h₁, h₂] at hEq; exact absurd (finSumFinEquiv.injective hEq) (by simp)
            | inr z₂ =>
              rw [h₁, h₂] at hEq
              have hz := eAux.injective (Sum.inr.inj (finSumFinEquiv.injective hEq))
              have hz' : z₁ = z₂ := eq_of_heq (AuxVar.edge.inj hz).2
              rw [hz'] }⟩
  let unaryToFun (item : Σ u : Fin s, Fin (unaryList u).length) :
      Fin (1 + ((unaryList item.1).get item.2).1) → Total :=
    fun idx ↦ match finSumFinEquiv.symm idx with
      | Sum.inl _ => liftBase (finSumFinEquiv (Sum.inr item.1))
      | Sum.inr z => liftAux (AuxVar.unary item z)
  let unaryHyper (item : Σ u : Fin s, Fin (unaryList u).length) :
      Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Total) :=
    let u := item.1; let w := (unaryList u).get item.2
    ⟨1 + w.1, w.2.relabel ⇑finSumFinEquiv,
      { toFun := unaryToFun item
        inj' := fun idx₁ idx₂ hEq ↦ by
          dsimp only [unaryToFun] at hEq
          apply finSumFinEquiv.symm.injective
          cases h₁ : finSumFinEquiv.symm idx₁ with
          | inl i₁ =>
            cases h₂ : finSumFinEquiv.symm idx₂ with
            | inl i₂ => rw [Subsingleton.elim i₁ i₂]
            | inr z₂ => rw [h₁, h₂] at hEq; exact absurd (finSumFinEquiv.injective hEq) (by simp)
          | inr z₁ =>
            cases h₂ : finSumFinEquiv.symm idx₂ with
            | inl i₂ => rw [h₁, h₂] at hEq; exact absurd (finSumFinEquiv.injective hEq) (by simp)
            | inr z₂ =>
              rw [h₁, h₂] at hEq
              have hz := eAux.injective (Sum.inr.inj (finSumFinEquiv.injective hEq))
              have hz' : z₁ = z₂ := eq_of_heq (AuxVar.unary.inj hz).2
              rw [hz'] }⟩
  have edgeHyper_inl (u : Fin s) (idx : Fin (edgeList u).length)
      (i : Fin ((edgeList u).get idx).1) :
      (edgeHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inl i)) =
        liftBase (finSumFinEquiv (embedVal u ((edgeList u).get idx) (List.get_mem _ _) i)) := by
    change edgeToFun ⟨u, idx⟩ (finSumFinEquiv (Sum.inl i)) = _
    dsimp only [edgeToFun]; rw [finSumFinEquiv.symm_apply_apply]
  have edgeHyper_inr (u : Fin s) (idx : Fin (edgeList u).length)
      (z : Fin ((edgeList u).get idx).2.1) :
      (edgeHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inr z)) =
        liftAux (AuxVar.edge ⟨u, idx⟩ z) := by
    change edgeToFun ⟨u, idx⟩ (finSumFinEquiv (Sum.inr z)) = _
    dsimp only [edgeToFun]; rw [finSumFinEquiv.symm_apply_apply]
  have unaryHyper_inl (u : Fin s) (idx : Fin (unaryList u).length) (i : Fin 1) :
      (unaryHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inl i)) =
        liftBase (finSumFinEquiv (Sum.inr u)) := by
    change unaryToFun ⟨u, idx⟩ (finSumFinEquiv (Sum.inl i)) = _
    dsimp only [unaryToFun]; rw [finSumFinEquiv.symm_apply_apply]
  have unaryHyper_inr (u : Fin s) (idx : Fin (unaryList u).length)
      (z : Fin ((unaryList u).get idx).1) :
      (unaryHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inr z)) =
        liftAux (AuxVar.unary ⟨u, idx⟩ z) := by
    change unaryToFun ⟨u, idx⟩ (finSumFinEquiv (Sum.inr z)) = _
    dsimp only [unaryToFun]; rw [finSumFinEquiv.symm_apply_apply]
  let allEdges : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Total)) :=
    edgeItems.map edgeHyper ++ unaryItems.map unaryHyper
  have hEdgesQF : ∀ f ∈ allEdges, f.2.1.IsQF := fun f hf ↦ by
    rcases List.mem_append.mp hf with hf₁ | hf₂ <;> rw [List.mem_map] at *
    · obtain ⟨item, _, rfl⟩ := hf₁
      exact IsBCQFMA.isQF_formula_relabel _ (hEdgeOK item.1 _ (List.get_mem _ _)).1
    · obtain ⟨item, _, rfl⟩ := hf₂
      exact IsBCQFMA.isQF_formula_relabel _ (hUnaryOK item.1 _ (List.get_mem _ _)).1
  have hEdgesMA : ∀ f ∈ allEdges, IsMutuallyAlgebraic M f.2.1 := fun f hf ↦ by
    rcases List.mem_append.mp hf with hf₁ | hf₂ <;> rw [List.mem_map] at *
    · obtain ⟨item, _, rfl⟩ := hf₁
      exact (isMutuallyAlgebraic_relabel_equiv finSumFinEquiv _).mpr
        (hEdgeOK item.1 _ (List.get_mem _ _)).2.1
    · obtain ⟨item, _, rfl⟩ := hf₂
      exact (isMutuallyAlgebraic_relabel_equiv finSumFinEquiv _).mpr
        (hUnaryOK item.1 _ (List.get_mem _ _)).2
  have hconn : ∀ A : Finset Total, A.Nonempty → (Finset.univ \ A).Nonempty →
      ∃ f ∈ allEdges, (∃ i : Fin f.1, f.2.2 i ∈ A) ∧ (∃ j : Fin f.1, f.2.2 j ∉ A) := by
    intro A hAne hAcne
    let baseOfAux (z : AuxVar edgeList unaryList) : Fin s := match z with
      | AuxVar.edge ⟨u, _⟩ _ => u
      | AuxVar.unary ⟨u, _⟩ _ => u
    by_cases hAuxSplit : ∃ (z : AuxVar edgeList unaryList),
        (liftAux z ∈ A ↔ liftBase (finSumFinEquiv (Sum.inr (baseOfAux z))) ∉ A)
    · obtain ⟨zVar, hz⟩ := hAuxSplit
      cases zVar with
      | edge item z =>
        rcases item with ⟨u, idx⟩
        obtain ⟨r₀, hr₀⟩ := (hEdgeOK u _ (List.get_mem _ _)).2.2
        let f := edgeHyper ⟨u, idx⟩
        have hf : f ∈ allEdges := List.mem_append_left _
          (List.mem_map.mpr ⟨⟨u, idx⟩, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
            List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩⟩, rfl⟩)
        have hBaseVal : f.2.2 (finSumFinEquiv (Sum.inl r₀)) =
            liftBase (finSumFinEquiv (Sum.inr u)) := by
          rw [edgeHyper_inl, hembed_inr u _ (List.get_mem _ _) r₀ 0 hr₀]
        have hAuxVal : f.2.2 (finSumFinEquiv (Sum.inr z)) = liftAux (AuxVar.edge ⟨u, idx⟩ z) :=
          edgeHyper_inr u idx z
        by_cases hIn : liftAux (AuxVar.edge ⟨u, idx⟩ z) ∈ A
        · refine ⟨f, hf, ⟨_, by rw [hAuxVal]; exact hIn⟩, ⟨_, by rw [hBaseVal]; exact hz.mp hIn⟩⟩
        · refine ⟨f, hf, ⟨_, by rw [hBaseVal]; by_contra hnot; exact hIn (hz.mpr hnot)⟩,
            ⟨_, by rw [hAuxVal]; exact hIn⟩⟩
      | unary item z =>
        rcases item with ⟨u, idx⟩
        let f := unaryHyper ⟨u, idx⟩
        have hf : f ∈ allEdges := List.mem_append_right _
          (List.mem_map.mpr ⟨⟨u, idx⟩, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
            List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩⟩, rfl⟩)
        have hBaseVal : f.2.2 (finSumFinEquiv (Sum.inl (0 : Fin 1))) =
            liftBase (finSumFinEquiv (Sum.inr u)) := unaryHyper_inl u idx 0
        have hAuxVal : f.2.2 (finSumFinEquiv (Sum.inr z)) = liftAux (AuxVar.unary ⟨u, idx⟩ z) :=
          unaryHyper_inr u idx z
        by_cases hIn : liftAux (AuxVar.unary ⟨u, idx⟩ z) ∈ A
        · refine ⟨f, hf, ⟨_, by rw [hAuxVal]; exact hIn⟩, ⟨_, by rw [hBaseVal]; exact hz.mp hIn⟩⟩
        · refine ⟨f, hf, ⟨_, by rw [hBaseVal]; by_contra hnot; exact hIn (hz.mpr hnot)⟩,
            ⟨_, by rw [hAuxVal]; exact hIn⟩⟩
    · push Not at hAuxSplit
      have hAuxAgree : ∀ z : AuxVar edgeList unaryList,
          liftAux z ∈ A ↔ liftBase (finSumFinEquiv (Sum.inr (baseOfAux z))) ∈ A := fun z ↦ by
        have h1 := hAuxSplit z; tauto
      let B : Finset Base := Finset.univ.filter fun b : Base ↦ liftBase b ∈ A
      have hBne : B.Nonempty := by
        obtain ⟨t, htA⟩ := hAne
        rcases h : finSumFinEquiv.symm t with b | zIdx
        · have ht : t = liftBase b := finSumFinEquiv.symm.injective (by simp [liftBase, h])
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ htA⟩⟩
        · have ht : t = liftAux (eAux.symm zIdx) :=
            finSumFinEquiv.symm.injective (by simp [liftAux, h])
          rw [ht, hAuxAgree] at htA
          exact ⟨finSumFinEquiv (Sum.inr (baseOfAux (eAux.symm zIdx))),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htA⟩⟩
      have hBcne : (Finset.univ \ B).Nonempty := by
        obtain ⟨t, htAc⟩ := hAcne
        have htNotA : t ∉ A := (Finset.mem_sdiff.mp htAc).2
        rcases h : finSumFinEquiv.symm t with b | zIdx
        · have ht : t = liftBase b := finSumFinEquiv.symm.injective (by simp [liftBase, h])
          exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hmem ↦ htNotA (ht ▸ (Finset.mem_filter.mp hmem).2)⟩⟩
        · have ht : t = liftAux (eAux.symm zIdx) :=
            finSumFinEquiv.symm.injective (by simp [liftAux, h])
          rw [ht, hAuxAgree] at htNotA
          exact ⟨finSumFinEquiv (Sum.inr (baseOfAux (eAux.symm zIdx))),
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hmem ↦ htNotA (Finset.mem_filter.mp hmem).2⟩⟩
      let xPt (x : ↥U) : Base := finSumFinEquiv (Sum.inl (eU x))
      let yPt (u : Fin s) : Base := finSumFinEquiv (Sum.inr u)
      have hy_covers_x : ∀ x : ↥U, ∃ (u : Fin s) (idx : Fin (edgeList u).length)
          (i : Fin ((edgeList u).get idx).1),
          (edgeHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inl i)) = liftBase (xPt x) := by
        intro ⟨x, hx⟩
        obtain ⟨u, e, he, i, hi⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp he
        obtain ⟨_, heq⟩ := hembed_inl u ((edgeList u).get idx) (List.get_mem _ _) i x hi
        exact ⟨u, idx, i, by rw [edgeHyper_inl, heq]⟩
      have hCross : ∃ (u : Fin s) (idx : Fin (edgeList u).length)
          (i j : Fin ((edgeList u).get idx).1),
          (edgeHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inl i)) ∈ A ∧
            (edgeHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inl j)) ∉ A := by
        by_cases hySame : ∃ (uIn uOut : Fin s), yPt uIn ∈ B ∧ yPt uOut ∉ B
        · obtain ⟨uIn, uOut, huIn, huOut⟩ := hySame
          obtain ⟨r₀, hr₀⟩ := hanch_r
          choose idxAnch hidxAnch using fun u : Fin s ↦ List.mem_iff_get.mp (hanch_mem u)
          let x₀Pt := xPt ⟨x₀, hx₀U⟩
          have hx₀_edge : ∀ u : Fin s,
              (edgeHyper ⟨u, idxAnch u⟩).2.2 (finSumFinEquiv (Sum.inl (hidxAnch u ▸ i₀_anch))) =
                liftBase x₀Pt := fun u ↦ by
            have hi₀' :
                ((edgeList u).get (idxAnch u)).2.2.2 (hidxAnch u ▸ i₀_anch) = Sum.inl x₀ := by
              have h := hidxAnch u; cases h; exact hi₀_anch
            obtain ⟨_, heq⟩ := hembed_inl u _ (List.get_mem _ _) (hidxAnch u ▸ i₀_anch) x₀ hi₀'
            rw [edgeHyper_inl, heq]
          have hy_edge : ∀ u : Fin s,
              (edgeHyper ⟨u, idxAnch u⟩).2.2 (finSumFinEquiv (Sum.inl (hidxAnch u ▸ r₀))) =
                liftBase (yPt u) := fun u ↦ by
            have hr₀' : ((edgeList u).get (idxAnch u)).2.2.2 (hidxAnch u ▸ r₀) = Sum.inr 0 := by
              have h := hidxAnch u; cases h; exact hr₀
            rw [edgeHyper_inl,
              hembed_inr u ((edgeList u).get (idxAnch u)) (List.get_mem _ _) _ 0 hr₀']
          by_cases hx₀A : liftBase x₀Pt ∈ A
          · exact ⟨uOut, idxAnch uOut, hidxAnch uOut ▸ i₀_anch, hidxAnch uOut ▸ r₀,
              by rw [hx₀_edge]; exact hx₀A,
              by rw [hy_edge]; exact fun hm ↦ huOut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
          · exact ⟨uIn, idxAnch uIn, hidxAnch uIn ▸ r₀, hidxAnch uIn ▸ i₀_anch,
              by rw [hy_edge]; exact (Finset.mem_filter.mp huIn).2,
              by rw [hx₀_edge]; exact hx₀A⟩
        · push Not at hySame
          let u₀ : Fin s := ⟨0, by omega⟩
          by_cases hy₀B : yPt u₀ ∈ B
          · have hallY : ∀ u : Fin s, yPt u ∈ B := fun u ↦ hySame u₀ u hy₀B
            obtain ⟨bOut, hbOut⟩ := hBcne
            have hbOutNotA : liftBase bOut ∉ A := fun hmem ↦
              (Finset.mem_sdiff.mp hbOut).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
            rcases hsum : finSumFinEquiv.symm bOut with j | u
            · have hbEq : bOut = xPt (eU.symm j) := by
                apply finSumFinEquiv.symm.injective; simp [xPt, hsum]
              obtain ⟨u, idx, i, hi⟩ := hy_covers_x (eU.symm j)
              obtain ⟨r₀, hr₀⟩ := (hEdgeOK u _ (List.get_mem _ _)).2.2
              have hyVal : (edgeHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inl r₀)) =
                  liftBase (yPt u) := by
                rw [edgeHyper_inl, hembed_inr u _ (List.get_mem _ _) r₀ 0 hr₀]
              exact ⟨u, idx, r₀, i,
                by rw [hyVal]; exact (Finset.mem_filter.mp (hallY u)).2,
                by rw [hi, ← hbEq]; exact hbOutNotA⟩
            · have hbEq : bOut = yPt u := finSumFinEquiv.symm.injective (by simpa [yPt] using hsum)
              exact False.elim (hbOutNotA (hbEq ▸ (Finset.mem_filter.mp (hallY u)).2))
          · have hnoY : ∀ u : Fin s, yPt u ∉ B := fun u huB ↦ hy₀B (hySame u u₀ huB)
            obtain ⟨bIn, hbIn⟩ := hBne
            have hbInA : liftBase bIn ∈ A := (Finset.mem_filter.mp hbIn).2
            rcases hsum : finSumFinEquiv.symm bIn with j | u
            · have hbEq : bIn = xPt (eU.symm j) := by
                apply finSumFinEquiv.symm.injective; simp [xPt, hsum]
              obtain ⟨u, idx, i, hi⟩ := hy_covers_x (eU.symm j)
              obtain ⟨r₀, hr₀⟩ := (hEdgeOK u _ (List.get_mem _ _)).2.2
              have hyVal : (edgeHyper ⟨u, idx⟩).2.2 (finSumFinEquiv (Sum.inl r₀)) =
                  liftBase (yPt u) := by
                rw [edgeHyper_inl, hembed_inr u _ (List.get_mem _ _) r₀ 0 hr₀]
              exact ⟨u, idx, i, r₀,
                by rw [hi, ← hbEq]; exact hbInA,
                by rw [hyVal]; exact fun hmem ↦
                  hnoY u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
            · have hbEq : bIn = yPt u := finSumFinEquiv.symm.injective (by simpa [yPt] using hsum)
              exact False.elim (hnoY u (hbEq ▸ hbIn))
      obtain ⟨u, idx, i, j, hiA, hjA⟩ := hCross
      refine ⟨edgeHyper ⟨u, idx⟩, List.mem_append_left _
        (List.mem_map.mpr ⟨⟨u, idx⟩, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
          List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩⟩, rfl⟩),
        ⟨finSumFinEquiv (Sum.inl i), hiA⟩, ⟨finSumFinEquiv (Sum.inl j), hjA⟩⟩
  let conjAll : L[[M]].Formula Total :=
    BoundedFormula.listInf (allEdges.map fun f ↦ (f.2.1.relabel ⇑f.2.2 : L[[M]].Formula Total))
  have hConjQF : conjAll.IsQF := BoundedFormula.IsQF.listInf fun _ hf ↦ by
    rw [List.mem_map] at hf; obtain ⟨f, _, rfl⟩ := hf
    exact IsBCQFMA.isQF_formula_relabel _ (hEdgesQF f ‹_›)
  have hConjMA : IsMutuallyAlgebraic M conjAll :=
    isMutuallyAlgebraic_of_connected_hypergraph allEdges hEdgesMA hconn
  let splitTotal : Total ≃ (Fin U.card ⊕ (Fin s ⊕ Fin (nAux))) :=
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm (_root_.Equiv.refl _))).trans (Equiv.sumAssoc _ _ _)
  let Φsum : L[[M]].Formula (Fin U.card ⊕ (Fin s ⊕ Fin (nAux))) := conjAll.relabel ⇑splitTotal
  have hΦsumQF : Φsum.IsQF := IsBCQFMA.isQF_formula_relabel _ hConjQF
  have hΦsumMA : IsMutuallyAlgebraic M Φsum :=
    (isMutuallyAlgebraic_relabel_equiv splitTotal conjAll).mpr hConjMA
  let distinctPairs : List (Fin s × Fin s) :=
    ((List.finRange s).product (List.finRange s)).filter fun p ↦ p.1 ≠ p.2
  let distinctYs : L[[M]].Formula (Fin U.card ⊕ (Fin s ⊕ Fin (nAux))) :=
    BoundedFormula.listInf (distinctPairs.map fun p ↦
      ∼((Term.var (Sum.inr (Sum.inl p.1))).equal (Term.var (Sum.inr (Sum.inl p.2)))))
  have hDistinctQF : distinctYs.IsQF := BoundedFormula.IsQF.listInf fun _ hf ↦ by
    rw [List.mem_map] at hf; obtain ⟨p, _, rfl⟩ := hf
    exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  let Φmat : L[[M]].Formula (Fin U.card ⊕ (Fin s ⊕ Fin (nAux))) := Φsum ⊓ distinctYs
  have hΦmatQF : Φmat.IsQF := hΦsumQF.inf hDistinctQF
  have hΦmatMA : IsMutuallyAlgebraic M Φmat := hΦsumMA.inf_left distinctYs
  let eWitness : (Fin s ⊕ Fin (nAux)) ≃ Fin (s + nAux) := finSumFinEquiv
  let ΦmatFin : L[[M]].Formula (Fin U.card ⊕ Fin (s + nAux)) := Φmat.relabel (Sum.map id eWitness)
  have hΦmatFinQF : ΦmatFin.IsQF := IsBCQFMA.isQF_formula_relabel _ hΦmatQF
  have hΦmatFinMA : IsMutuallyAlgebraic M ΦmatFin :=
    (isMutuallyAlgebraic_relabel_equiv (Equiv.sumCongr (_root_.Equiv.refl _) eWitness) Φmat).mpr
      hΦmatMA
  let Φex : L[[M]].Formula (Fin U.card) := ΦmatFin.iExs (Fin (s + nAux))
  let ι_U : Fin U.card ↪ Fin n :=
    ⟨fun j ↦ (eU.symm j).val, fun _ _ h ↦ eU.symm.injective (Subtype.ext h)⟩
  refine ⟨Φex.relabel ι_U, fun a ↦ ?_, IsBCExistentialQFMA.of_relabel hΦmatFinQF hΦmatFinMA ι_U⟩
  rw [Formula.realize_relabel]
  change (ΦmatFin.iExs (Fin (s + nAux))).Realize (a ∘ ⇑ι_U) ↔ _
  rw [Formula.realize_iExs]
  have hdist : ∀ (ys : Fin s → M) (zs : Fin (nAux) → M),
      distinctYs.Realize (Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs)) ↔ Function.Injective ys := by
    intro ys zs
    dsimp only [distinctYs]; rw [Formula.Realize, BoundedFormula.realize_listInf]
    simp only [List.mem_map]
    constructor
    · intro h u v huv; by_contra hne
      have hmem : (u, v) ∈ distinctPairs := List.mem_filter.mpr
        ⟨List.mem_product.mpr ⟨List.mem_finRange u, List.mem_finRange v⟩, by simpa using hne⟩
      have h1 := h _ ⟨(u, v), hmem, rfl⟩
      rw [BoundedFormula.realize_not] at h1
      simp only [Term.equal, BoundedFormula.realize_bdEqual] at h1; exact h1 huv
    · rintro hinj _ ⟨p, hp, rfl⟩
      have hne : p.1 ≠ p.2 := by simpa [distinctPairs] using (List.mem_filter.mp hp).2
      rw [BoundedFormula.realize_not]
      simp only [Term.equal, BoundedFormula.realize_bdEqual]; exact fun huv ↦ hne (hinj huv)
  have hsplit_base : ∀ (ys : Fin s → M) (zs : Fin (nAux) → M) (b : Base),
      Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs) (splitTotal (liftBase b)) =
        Sum.elim (a ∘ ⇑ι_U) ys (finSumFinEquiv.symm b) := by
    intro ys zs b; dsimp only [splitTotal, liftBase]
    simp only [Equiv.trans_apply, finSumFinEquiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl]
    cases finSumFinEquiv.symm b <;> rfl
  have hsplit_aux : ∀ (ys : Fin s → M) (zs : Fin (nAux) → M) (z : AuxVar edgeList unaryList),
      Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs) (splitTotal (liftAux z)) = zs (eAux z) := by
    intro ys zs z; dsimp only [splitTotal, liftAux]
    simp only [Equiv.trans_apply, finSumFinEquiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr, _root_.Equiv.refl_apply, Equiv.sumAssoc_apply_inr, Sum.elim_inr]
  have hΦeq : ∀ (ys : Fin s → M) (zs : Fin (nAux) → M),
      Φsum.Realize (Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs)) ↔
        (∀ (u : Fin s) (idx : Fin (edgeList u).length),
          ((edgeList u).get idx).2.2.1.Realize
            (Sum.elim (Sum.elim a (fun _ ↦ ys u) ∘ ⇑((edgeList u).get idx).2.2.2)
              fun z ↦ zs (eAux (AuxVar.edge ⟨u, idx⟩ z)))) ∧
        (∀ (u : Fin s) (idx : Fin (unaryList u).length),
          ((unaryList u).get idx).2.Realize (Sum.elim (fun _ ↦ ys u)
            fun z ↦ zs (eAux (AuxVar.unary ⟨u, idx⟩ z)))) := by
    intro ys zs
    dsimp only [Φsum, conjAll]; rw [Formula.realize_relabel]
    simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, allEdges,
      List.mem_append, edgeItems, unaryItems, List.mem_flatMap, List.mem_finRange, true_and]
    have hcomp_edge : ∀ (u : Fin s) (idx : Fin (edgeList u).length),
        ((Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs) ∘ ⇑splitTotal) ∘
          ⇑(edgeHyper ⟨u, idx⟩).2.2) ∘ ⇑finSumFinEquiv =
        Sum.elim (Sum.elim a (fun _ ↦ ys u) ∘ ⇑((edgeList u).get idx).2.2.2)
          fun z ↦ zs (eAux (AuxVar.edge ⟨u, idx⟩ z)) := by
      intro u idx; ext v
      rcases v with i | z
      · dsimp only [Function.comp_apply, Sum.elim_inl]
        rw [edgeHyper_inl, hsplit_base, finSumFinEquiv.symm_apply_apply]
        cases h : ((edgeList u).get idx).2.2.2 i with
        | inl x =>
          obtain ⟨hxU, heq⟩ := hembed_inl u _ (List.get_mem _ _) i x h; rw [heq]
          have hι_U : ι_U (eU ⟨x, hxU⟩) = x := by
            change (eU.symm (eU ⟨x, hxU⟩)).val = x; rw [eU.symm_apply_apply]
          dsimp only [Sum.elim_inl, Function.comp_apply]; rw [hι_U]
        | inr r => rw [hembed_inr u _ (List.get_mem _ _) i r h]; rfl
      · dsimp only [Function.comp_apply]; rw [edgeHyper_inr, hsplit_aux]; rfl
    have hcomp_unary : ∀ (u : Fin s) (idx : Fin (unaryList u).length),
        ((Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs) ∘ ⇑splitTotal) ∘
          ⇑(unaryHyper ⟨u, idx⟩).2.2) ∘ ⇑finSumFinEquiv =
        Sum.elim (fun _ ↦ ys u) fun z ↦ zs (eAux (AuxVar.unary ⟨u, idx⟩ z)) := by
      intro u idx; ext v
      rcases v with _ | z
      · dsimp only [Function.comp_apply]; rw [unaryHyper_inl, hsplit_base,
          finSumFinEquiv.symm_apply_apply]; rfl
      · dsimp only [Function.comp_apply]; rw [unaryHyper_inr, hsplit_aux]; rfl
    constructor
    · intro h
      refine ⟨fun u idx ↦ ?_, fun u idx ↦ ?_⟩
      · have h1 := h _ ⟨edgeHyper ⟨u, idx⟩,
          Or.inl ⟨⟨u, idx⟩, ⟨u, idx, rfl⟩, rfl⟩, rfl⟩
        change Formula.Realize ((edgeHyper ⟨u, idx⟩).2.1.relabel _) _ at h1
        rw [Formula.realize_relabel] at h1; dsimp only [edgeHyper] at h1
        rw [Formula.realize_relabel, hcomp_edge u idx] at h1; exact h1
      · have h1 := h _ ⟨unaryHyper ⟨u, idx⟩,
          Or.inr ⟨⟨u, idx⟩, ⟨u, idx, rfl⟩, rfl⟩, rfl⟩
        change Formula.Realize ((unaryHyper ⟨u, idx⟩).2.1.relabel _) _ at h1
        rw [Formula.realize_relabel] at h1; dsimp only [unaryHyper] at h1
        rw [Formula.realize_relabel, hcomp_unary u idx] at h1; exact h1
    · rintro ⟨hedge, hunary⟩ _ ⟨f, hf, rfl⟩
      rcases hf with ⟨⟨u, idx⟩, _, rfl⟩ | ⟨⟨u, idx⟩, _, rfl⟩
      · change Formula.Realize ((edgeHyper ⟨u, idx⟩).2.1.relabel _) _
        rw [Formula.realize_relabel]; dsimp only [edgeHyper]
        rw [Formula.realize_relabel, hcomp_edge u idx]; exact hedge u idx
      · change Formula.Realize ((unaryHyper ⟨u, idx⟩).2.1.relabel _) _
        rw [Formula.realize_relabel]; dsimp only [unaryHyper]
        rw [Formula.realize_relabel, hcomp_unary u idx]; exact hunary u idx
  have hmat_iff : ∀ (ys : Fin s → M) (zs : Fin (nAux) → M),
      ΦmatFin.Realize (Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs ∘ ⇑eWitness.symm)) ↔
        Φmat.Realize (Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs)) := by
    intro ys zs
    dsimp only [ΦmatFin]; rw [Formula.realize_relabel]
    have hcomp : Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs ∘ ⇑eWitness.symm) ∘ Sum.map id ⇑eWitness =
        Sum.elim (a ∘ ⇑ι_U) (Sum.elim ys zs) := by
      ext x; rcases x with i | j <;> simp
    rw [hcomp]
  constructor
  · rintro ⟨wit, hwit⟩
    let ys : Fin s → M := fun u ↦ wit (eWitness (Sum.inl u))
    let zs : Fin (nAux) → M := fun j ↦ wit (eWitness (Sum.inr j))
    have hwit_eq : wit = Sum.elim ys zs ∘ ⇑eWitness.symm := by
      ext k; rcases h : eWitness.symm k with u | j
      · have hk : k = eWitness (Sum.inl u) := eWitness.symm.injective (by simpa using h)
        simp [ys, hk]
      · have hk : k = eWitness (Sum.inr j) := eWitness.symm.injective (by simpa using h)
        simp [zs, hk]
    rw [hwit_eq, hmat_iff] at hwit
    obtain ⟨hΦs, hd⟩ := BoundedFormula.realize_inf.mp hwit
    obtain ⟨hedge, hunary⟩ := (hΦeq ys zs).mp hΦs
    refine ⟨ys, (hdist ys zs).mp hd, fun u e he ↦ ?_, fun u w hw ↦ ?_⟩
    · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp he
      rw [Formula.realize_relabel, Formula.realize_iExs]
      exact ⟨fun z ↦ zs (eAux (AuxVar.edge ⟨u, idx⟩ z)), hedge u idx⟩
    · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hw
      rw [Formula.realize_iExs]
      exact ⟨fun z ↦ zs (eAux (AuxVar.unary ⟨u, idx⟩ z)), hunary u idx⟩
  · rintro ⟨ys, hinj, hedge, hunary⟩
    have hex_edge : ∀ (item : Σ u : Fin s, Fin (edgeList u).length),
        ∃ zvec : Fin ((edgeList item.1).get item.2).2.1 → M,
          ((edgeList item.1).get item.2).2.2.1.Realize
            (Sum.elim
              (Sum.elim a (fun _ ↦ ys item.1) ∘ ⇑((edgeList item.1).get item.2).2.2.2) zvec) := by
      intro ⟨u, idx⟩
      have h1 := hedge u ((edgeList u).get idx) (List.get_mem (edgeList u) idx)
      rw [Formula.realize_relabel, Formula.realize_iExs] at h1
      exact h1
    have hex_unary : ∀ (item : Σ u : Fin s, Fin (unaryList u).length),
        ∃ zvec : Fin ((unaryList item.1).get item.2).1 → M,
          ((unaryList item.1).get item.2).2.Realize (Sum.elim (fun _ ↦ ys item.1) zvec) := by
      intro ⟨u, idx⟩
      have h1 := hunary u ((unaryList u).get idx) (List.get_mem (unaryList u) idx)
      rw [Formula.realize_iExs] at h1
      exact h1
    choose zEdge hzEdge using hex_edge
    choose zUnary hzUnary using hex_unary
    let zs : Fin (nAux) → M := fun j ↦
      match eAux.symm j with
      | AuxVar.edge item z => zEdge item z
      | AuxVar.unary item z => zUnary item z
    have hzs_inl : ∀ (u : Fin s) (idx : Fin (edgeList u).length)
        (z : Fin ((edgeList u).get idx).2.1),
        zs (eAux (AuxVar.edge ⟨u, idx⟩ z)) = zEdge ⟨u, idx⟩ z := by
      intro u idx z; dsimp only [zs]; rw [eAux.symm_apply_apply]
    have hzs_inr : ∀ (u : Fin s) (idx : Fin (unaryList u).length)
        (z : Fin ((unaryList u).get idx).1),
        zs (eAux (AuxVar.unary ⟨u, idx⟩ z)) = zUnary ⟨u, idx⟩ z := by
      intro u idx z; dsimp only [zs]; rw [eAux.symm_apply_apply]
    refine ⟨Sum.elim ys zs ∘ ⇑eWitness.symm, ?_⟩
    rw [hmat_iff]
    refine BoundedFormula.realize_inf.mpr ⟨(hΦeq ys zs).mpr ⟨fun u idx ↦ ?_, fun u idx ↦ ?_⟩,
      (hdist ys zs).mpr hinj⟩
    · have hfun : (fun z ↦ zs (eAux (AuxVar.edge ⟨u, idx⟩ z))) = zEdge ⟨u, idx⟩ :=
        funext (hzs_inl u idx)
      rw [hfun]; exact hzEdge ⟨u, idx⟩
    · have hfun : (fun z ↦ zs (eAux (AuxVar.unary ⟨u, idx⟩ z))) = zUnary ⟨u, idx⟩ :=
        funext (hzs_inr u idx)
      rw [hfun]; exact hzUnary ⟨u, idx⟩

/-- Eliminating one existential quantifier over a finite conjunction of positive and negated
relabeled existential QF-MA literals yields an `IsBCExistentialQFMA` formula. -/
theorem exists_isBCExistentialQFMA_of_elim_literal_conj {n : ℕ}
    (lits : List (L[[M]].Formula (Fin n ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits,
      ∃ (m k : ℕ) (θ : L[[M]].Formula (Fin m ⊕ Fin k)) (ι : Fin m ↪ Fin n ⊕ Fin 1),
        θ.IsQF ∧ IsMutuallyAlgebraic M θ ∧
          (lit = (θ.iExs (Fin k)).relabel ι ∨ lit = ∼((θ.iExs (Fin k)).relabel ι))) :
    ∃ χ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M,
        (∃ y : M, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
          χ.Realize a) ∧
      IsBCExistentialQFMA M χ := by
  classical
  obtain ⟨freePart, posUnaries, negUnaries, posEdges, negEdges,
    hFreeBC, hPosUOK, hNegUOK, hPosEOK, hNegEOK, hmaster⟩ := split_exqf_lits lits hlits
  cases hpos : posEdges with
  | nil =>
    let P : M → Prop := fun y ↦
      (∀ u ∈ posUnaries, (u.2.iExs (Fin u.1)).Realize (fun _ ↦ y)) ∧
      (∀ u ∈ negUnaries, ¬ (u.2.iExs (Fin u.1)).Realize (fun _ ↦ y))
    rcases Set.finite_or_infinite {y : M | P y} with hfin | hinf
    · choose subF hsubEq hsubBC using fun (y₀ : M) (e : {e // e ∈ negEdges}) ↦
        substConstExQFEdge e.val (hNegEOK e.val e.property).2.1 (hNegEOK e.val e.property).1
            (hNegEOK e.val e.property).2.2.2 y₀
      let branch (y₀ : M) : L[[M]].Formula (Fin n) :=
        BoundedFormula.listInf (negEdges.attach.map fun e ↦ ∼(subF y₀ e))
      have hbranchBC : ∀ y₀, IsBCExistentialQFMA M (branch y₀) := fun y₀ ↦
        IsBCExistentialQFMA.listInf fun φ hφ ↦ by
          rw [List.mem_map] at hφ; obtain ⟨e, _, rfl⟩ := hφ; exact (hsubBC y₀ e).not
      have hbranchEq : ∀ y₀ a, (branch y₀).Realize a ↔
          ∀ e ∈ negEdges,
            ¬ ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize (Sum.elim a fun _ ↦ y₀) := by
        intro y₀ a
        simp only [branch, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map]
        refine ⟨fun h e he ↦ ?_, fun h φ hφ ↦ ?_⟩
        · have h1 := h (∼(subF y₀ ⟨e, he⟩)) ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩
          rw [BoundedFormula.realize_not, ← Formula.Realize] at h1
          exact fun hsat ↦ h1 ((hsubEq y₀ ⟨e, he⟩ a).mp hsat)
        · obtain ⟨⟨e, he⟩, _, rfl⟩ := hφ
          rw [BoundedFormula.realize_not, ← Formula.Realize]
          exact fun hsub ↦ h e he ((hsubEq y₀ ⟨e, he⟩ a).mpr hsub)
      refine ⟨freePart ⊓ BoundedFormula.listSup (hfin.toFinset.toList.map branch), fun a ↦ ?_,
        hFreeBC.inf (IsBCExistentialQFMA.listSup fun _ hφ ↦ by
          rw [List.mem_map] at hφ; obtain ⟨y₀, _, rfl⟩ := hφ; exact hbranchBC y₀)⟩
      rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_listSup]
      simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨hf, hpu, hnu, _, hneg⟩ := (hmaster a y).mp hy; rw [hpos] at *
        exact ⟨hf, branch y, ⟨y, ⟨hpu, hnu⟩, rfl⟩, (hbranchEq y a).mpr hneg⟩
      · rintro ⟨hf, _, ⟨y₀, ⟨hpu, hnu⟩, rfl⟩, hby⟩
        exact ⟨y₀, (hmaster a y₀).mpr ⟨hf, hpu, hnu,
          fun e he ↦ by rw [hpos] at he; simp at he, (hbranchEq y₀ a).mp hby⟩⟩
    · refine ⟨freePart, fun a ↦ ?_, hFreeBC⟩
      constructor
      · rintro ⟨y, hy⟩; exact ((hmaster a y).mp hy).1
      · intro hf
        have hBadFin :
            (⋃ e ∈ negEdges,
              {y : M | ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize
                (Sum.elim a fun _ ↦ y)}).Finite := by
          refine Set.Finite.biUnion negEdges.finite_toSet fun e he ↦ ?_
          obtain ⟨_, hMA, hm2, hr⟩ := hNegEOK e he
          obtain ⟨k, hk⟩ := hMA.iExs
          have hset : {y : M | ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize
                (Sum.elim a fun _ ↦ y)} =
              {y : M | (e.2.2.1.iExs (Fin e.2.1)).Realize ((Sum.elim a fun _ ↦ y) ∘ ⇑e.2.2.2)} :=
            Set.ext fun _ ↦ Formula.realize_relabel
          rw [hset]
          exact Set.finite_of_encard_le_coe (hk.fiber_encard_le hm2 e.2.2.2 hr a)
        obtain ⟨y, hyP, hyGood⟩ := (hinf.sdiff hBadFin).nonempty
        refine ⟨y, (hmaster a y).mpr ⟨hf, hyP.1, hyP.2,
          fun e he ↦ by rw [hpos] at he; simp at he,
          fun e he hsat ↦ hyGood (Set.mem_iUnion₂.mpr ⟨e, he, hsat⟩)⟩⟩
  | cons anchor posRest =>
    obtain ⟨hanch_qf, hanch_MA, hm₀, hr₀⟩ :=
      hPosEOK anchor (by rw [hpos]; exact List.mem_cons_self)
    obtain ⟨k₀, hk₀⟩ := hanch_MA.iExs
    rw [hpos] at hmaster hPosEOK
    let posEdges' := anchor :: posRest
    have hPosOK' : ∀ e ∈ posEdges',
        e.2.2.1.IsQF ∧ IsMutuallyAlgebraic M e.2.2.1 ∧ Sum.inr 0 ∈ Set.range e.2.2.2 := by
      intro e he; rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hanch_qf, hanch_MA, hr₀⟩
      · have h1 := hPosEOK e (List.mem_cons_of_mem _ he')
        exact ⟨h1.1, h1.2.1, h1.2.2.2⟩
    let A (a : Fin n → M) : Set M :=
      {y : M |
        (∀ e ∈ posEdges',
          ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize (Sum.elim a fun _ ↦ y)) ∧
        (∀ w ∈ posUnaries, (w.2.iExs (Fin w.1)).Realize (fun _ ↦ y))}
    let B (a : Fin n → M) : Set M :=
      {y ∈ A a |
        (∃ e ∈ negEdges,
          ((e.2.2.1.iExs (Fin e.2.1)).relabel e.2.2.2).Realize (Sum.elim a fun _ ↦ y)) ∨
        (∃ w ∈ negUnaries, (w.2.iExs (Fin w.1)).Realize (fun _ ↦ y))}
    have hAle : ∀ a : Fin n → M, (A a).encard ≤ k₀ := fun a ↦
      (Set.encard_mono fun _ hy ↦ Formula.realize_relabel.mp
        ((Set.mem_ofPred_eq.mp hy).1 anchor List.mem_cons_self)).trans
        (hk₀.fiber_encard_le hm₀ anchor.2.2.2 hr₀ a)
    have hhasA : ∀ r : ℕ, ∃ χ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, χ.Realize a ↔ ((r + 1 : ℕ) : ℕ∞) ≤ (A a).encard) ∧
        IsBCExistentialQFMA M χ := by
      intro r
      obtain ⟨χ, hχeq, hχbc⟩ := exists_hasAtLeast_isBCExQFMA (Nat.succ_pos r) anchor hm₀ hr₀
        (fun (_ : Fin (r + 1)) ↦ posEdges')
        (fun (_ : Fin (r + 1)) ↦ posUnaries)
        (fun _ e he ↦ hPosOK' e he) (fun _ w hw ↦ hPosUOK w hw)
        (fun _ ↦ List.mem_cons_self)
      refine ⟨χ, fun a ↦ (hχeq a).trans ?_, hχbc⟩
      rw [encard_ge_iff_exists_injective']
      exact ⟨fun ⟨ys, hinj, he, hw⟩ ↦ ⟨ys, hinj, fun u ↦ ⟨he u, hw u⟩⟩,
        fun ⟨ys, hinj, hmem⟩ ↦ ⟨ys, hinj, fun u ↦ (hmem u).1, fun u ↦ (hmem u).2⟩⟩
    let NegChoice := Fin negEdges.length ⊕ Fin negUnaries.length
    have hhasB : ∀ r : ℕ, ∃ χ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, χ.Realize a ↔ ((r + 1 : ℕ) : ℕ∞) ≤ (B a).encard) ∧
        IsBCExistentialQFMA M χ := by
      intro r
      choose F_σ hFeq hFbc using fun (σ : Fin (r + 1) → NegChoice) ↦
        exists_hasAtLeast_isBCExQFMA (Nat.succ_pos r) anchor hm₀ hr₀
          (fun u ↦ match σ u with
            | Sum.inl idx => negEdges.get idx :: posEdges'
            | Sum.inr _ => posEdges')
          (fun u ↦ match σ u with
            | Sum.inl _ => posUnaries
            | Sum.inr idx => negUnaries.get idx :: posUnaries)
          (fun u e he ↦ by
            cases hσ : σ u with
            | inl idx =>
              rw [hσ] at he; rcases List.mem_cons.mp he with rfl | he'
              · have h1 := hNegEOK (negEdges.get idx) (List.get_mem negEdges idx)
                exact ⟨h1.1, h1.2.1, h1.2.2.2⟩
              · exact hPosOK' e he'
            | inr idx => rw [hσ] at he; exact hPosOK' e he)
          (fun u w hw ↦ by
            cases hσ : σ u with
            | inl idx => rw [hσ] at hw; exact hPosUOK w hw
            | inr idx =>
              rw [hσ] at hw; rcases List.mem_cons.mp hw with rfl | hw'
              · exact hNegUOK (negUnaries.get idx) (List.get_mem negUnaries idx)
              · exact hPosUOK w hw')
          (fun u ↦ by
            cases σ u with
            | inl _ => exact List.mem_cons_of_mem _ List.mem_cons_self
            | inr _ => exact List.mem_cons_self)
      let allσ : List (Fin (r + 1) → NegChoice) := Finset.univ.toList
      refine ⟨BoundedFormula.listSup (allσ.map F_σ), fun a ↦ ?_,
        IsBCExistentialQFMA.listSup fun _ hφ ↦ by
          rw [List.mem_map] at hφ; obtain ⟨σ, _, rfl⟩ := hφ; exact hFbc σ⟩
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map, allσ,
        Finset.mem_toList, Finset.mem_univ, true_and]
      rw [encard_ge_iff_exists_injective']
      constructor
      · rintro ⟨_, ⟨σ, rfl⟩, hsat⟩
        obtain ⟨ys, hinj, he, hw⟩ := (hFeq σ a).mp hsat
        refine ⟨ys, hinj, fun u ↦ ?_⟩
        cases hσ : σ u with
        | inl idx =>
          have heu := he u; have hwu := hw u; simp only [hσ] at heu hwu
          refine ⟨⟨fun e he' ↦ heu e (List.mem_cons_of_mem _ he'), hwu⟩,
            Or.inl ⟨negEdges.get idx, List.get_mem _ _, heu _ List.mem_cons_self⟩⟩
        | inr idx =>
          have heu := he u; have hwu := hw u; simp only [hσ] at heu hwu
          refine ⟨⟨heu, fun w hw' ↦ hwu w (List.mem_cons_of_mem _ hw')⟩,
            Or.inr ⟨negUnaries.get idx, List.get_mem _ _, hwu _ List.mem_cons_self⟩⟩
      · rintro ⟨ys, hinj, hmem⟩
        have hidx : ∀ u : Fin (r + 1), ∃ c : NegChoice,
            match c with
            | Sum.inl idx =>
              (((negEdges.get idx).2.2.1.iExs (Fin (negEdges.get idx).2.1)).relabel
                (negEdges.get idx).2.2.2).Realize (Sum.elim a fun _ ↦ ys u)
            | Sum.inr idx =>
              ((negUnaries.get idx).2.iExs (Fin (negUnaries.get idx).1)).Realize
                (fun _ ↦ ys u) := by
          intro u; rcases (hmem u).2 with ⟨e, he, hsat⟩ | ⟨w, hw, hsat⟩
          · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp he; exact ⟨Sum.inl idx, hsat⟩
          · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hw; exact ⟨Sum.inr idx, hsat⟩
        choose σ hσ using hidx
        refine ⟨F_σ σ, ⟨σ, rfl⟩, (hFeq σ a).mpr ⟨ys, hinj, fun u e he ↦ ?_, fun u w hw ↦ ?_⟩⟩
        · have hσu := hσ u; cases hc : σ u with
          | inl idx =>
            rw [hc] at he hσu
            rcases List.mem_cons.mp he with rfl | he'; exacts [hσu, (hmem u).1.1 e he']
          | inr idx => rw [hc] at he; exact (hmem u).1.1 e he
        · have hσu := hσ u; cases hc : σ u with
          | inl idx => rw [hc] at hw; exact (hmem u).1.2 w hw
          | inr idx =>
            rw [hc] at hw hσu
            rcases List.mem_cons.mp hw with rfl | hw'; exacts [hσu, (hmem u).1.2 w hw']
    choose chiA hAeq hABC using hhasA
    choose chiB hBeq hBBC using hhasB
    let diffCond : L[[M]].Formula (Fin n) :=
      BoundedFormula.listSup ((List.range k₀).map fun r ↦ chiA r ⊓ ∼(chiB r))
    refine ⟨freePart ⊓ diffCond, fun a ↦ ?_,
      hFreeBC.inf (IsBCExistentialQFMA.listSup fun _ hφ ↦ by
        rw [List.mem_map] at hφ; obtain ⟨r, _, rfl⟩ := hφ; exact (hABC r).inf (hBBC r).not)⟩
    have hdiff_iff : diffCond.Realize a ↔ (A a \ B a).Nonempty := by
      simp only [diffCond, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
        List.mem_range]
      have hAfin : (A a).Finite := Set.finite_of_encard_le_coe (hAle a)
      have hBsub : B a ⊆ A a := fun _ hy ↦ hy.1
      have hBfin : (B a).Finite := hAfin.subset hBsub
      constructor
      · rintro ⟨_, ⟨r, _, rfl⟩, hsat⟩
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, ← Formula.Realize,
          ← Formula.Realize, hAeq, hBeq] at hsat
        obtain ⟨hA_ge, hB_lt⟩ := hsat
        have h1 : r + 1 ≤ hAfin.toFinset.card := by
          rw [← Nat.cast_le (α := ℕ∞), ← hAfin.encard_eq_coe_toFinset_card]; exact hA_ge
        have h2 : ¬ (r + 1 ≤ hBfin.toFinset.card) := fun hle ↦ hB_lt (by
          rw [hBfin.encard_eq_coe_toFinset_card]; exact Nat.cast_le.mpr hle)
        obtain ⟨y, hyA, hyB⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun y hy ↦ hAfin.mem_toFinset.mpr (hBsub (hBfin.mem_toFinset.mp hy)),
            fun heq ↦ h2 (heq ▸ h1)⟩)
        exact ⟨y, hAfin.mem_toFinset.mp hyA, fun hyB' ↦ hyB (hBfin.mem_toFinset.mpr hyB')⟩
      · rintro ⟨y, hyA, hyB⟩
        have hA_le_k : hAfin.toFinset.card ≤ k₀ := by
          rw [← Nat.cast_le (α := ℕ∞), ← hAfin.encard_eq_coe_toFinset_card]; exact hAle a
        have hlt : hBfin.toFinset.card < hAfin.toFinset.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦
            hAfin.mem_toFinset.mpr (hBsub (hBfin.mem_toFinset.mp hz)),
            fun heq ↦ hyB (hBfin.mem_toFinset.mp (heq ▸ hAfin.mem_toFinset.mpr hyA))⟩)
        refine ⟨chiA (hAfin.toFinset.card - 1) ⊓ ∼(chiB (hAfin.toFinset.card - 1)),
          ⟨hAfin.toFinset.card - 1, by omega, rfl⟩, ?_⟩
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, ← Formula.Realize,
          ← Formula.Realize, hAeq, hBeq]
        refine ⟨?_, fun hle ↦ ?_⟩
        · rw [hAfin.encard_eq_coe_toFinset_card]; exact Nat.cast_le.mpr (by omega)
        · rw [hBfin.encard_eq_coe_toFinset_card] at hle
          have hle' := Nat.cast_le.mp hle; omega
    rw [Formula.Realize, BoundedFormula.realize_inf]
    change (∃ y : M, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
      freePart.Realize a ∧ diffCond.Realize a
    rw [hdiff_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ by
        obtain ⟨hf, hpu, hnu, hpos', hneg'⟩ := (hmaster a y).mp hy
        exact ⟨hf, y, ⟨hpos', hpu⟩, fun ⟨_, hbad⟩ ↦
          hbad.elim (fun ⟨e, he, hsat⟩ ↦ hneg' e he hsat) (fun ⟨w, hw, hsat⟩ ↦ hnu w hw hsat)⟩,
      fun ⟨hf, y, hyA, hyB⟩ ↦
        ⟨y, (hmaster a y).mpr ⟨hf, hyA.2, fun w hw hsat ↦ hyB ⟨hyA, Or.inr ⟨w, hw, hsat⟩⟩,
          hyA.1, fun e he hsat ↦ hyB ⟨hyA, Or.inl ⟨e, he, hsat⟩⟩⟩⟩⟩

/-- **Laskowski's Existential Quantifier Elimination Theorem (Laskowski 2009, Theorem 4.2)** for
bounded formulas: over a mutually algebraic `L`-structure `M`, every `L[[M]]`-bounded formula on
`Fin n` with `b` bound variables is equivalent in `M` to an `IsBCExistentialQFMA` formula on
`Fin (n + b)`. -/
theorem exists_isBCExistentialQFMA_of_boundedFormula
    (hMA : Structure.IsMutuallyAlgebraic L M) :
    ∀ (n b : ℕ) (φ : L[[M]].BoundedFormula (Fin n) b),
      ∃ ψ : L[[M]].Formula (Fin (n + b)),
        (∀ (a : Fin n → M) (xs : Fin b → M),
          φ.Realize a xs ↔ ψ.Realize (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm)) ∧
        IsBCExistentialQFMA M ψ := by
  classical
  intro n b φ
  induction φ with
  | falsum => exact ⟨⊥, fun _ _ ↦ Iff.rfl, IsBCExistentialQFMA.bot⟩
  | @equal k' t₁ t₂ =>
    let eqN : L[[M]].Formula (Fin (n + k')) := (t₁.equal t₂).relabel ⇑finSumFinEquiv
    obtain ⟨ψ₀, hψ₀eq, hψ₀bc⟩ := Structure.exists_isBCQFMA_of_isQF hMA (n + k') eqN
      (IsBCQFMA.isQF_formula_relabel _ (BoundedFormula.IsAtomic.equal _ _).isQF)
    obtain ⟨ψ, hψeq, hψbc⟩ := IsBCExistentialQFMA.exists_isBCExistentialQFMA_of_isBCQFMA hψ₀bc
    refine ⟨ψ, fun a xs ↦ ?_, hψbc⟩
    rw [← hψeq (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm),
      ← hψ₀eq (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm)]
    have hcomp : (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv = Sum.elim a xs := by
      ext x; simp
    have heq : eqN.Realize (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm) ↔
        (t₁.equal t₂).Realize (Sum.elim a xs) := by
      dsimp only [eqN]; rw [Formula.realize_relabel, hcomp]
    rw [heq]; simp [Formula.Realize, Term.equal, BoundedFormula.Realize, Term.realize_relabel]
  | @rel k' l R ts =>
    let relN : L[[M]].Formula (Fin (n + k')) := (R.formula ts).relabel ⇑finSumFinEquiv
    obtain ⟨ψ₀, hψ₀eq, hψ₀bc⟩ := Structure.exists_isBCQFMA_of_isQF hMA (n + k') relN
      (IsBCQFMA.isQF_formula_relabel _ (BoundedFormula.IsAtomic.rel _ _).isQF)
    obtain ⟨ψ, hψeq, hψbc⟩ := IsBCExistentialQFMA.exists_isBCExistentialQFMA_of_isBCQFMA hψ₀bc
    refine ⟨ψ, fun a xs ↦ ?_, hψbc⟩
    rw [← hψeq (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm),
      ← hψ₀eq (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm)]
    have hcomp : (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv = Sum.elim a xs := by
      ext x; simp
    have heq : relN.Realize (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm) ↔
        (R.formula ts).Realize (Sum.elim a xs) := by
      dsimp only [relN]; rw [Formula.realize_relabel, hcomp]
    rw [heq]; dsimp only [Formula.Realize, Relations.formula, Relations.boundedFormula]
    have hts : (fun i : Fin l ↦ Term.realize (Sum.elim (Sum.elim a xs) (default : Fin 0 → M))
          ((ts i).relabel Sum.inl)) = fun i ↦ Term.realize (Sum.elim a xs) (ts i) := by
      funext i; rw [Term.realize_relabel]; rfl
    change Structure.RelMap R _ ↔ Structure.RelMap R _; rw [hts]
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, he₁, hb₁⟩ := ih₁; obtain ⟨ψ₂, he₂, hb₂⟩ := ih₂
    refine ⟨ψ₁.imp ψ₂, fun a xs ↦ ?_, hb₁.imp hb₂⟩
    rw [BoundedFormula.realize_imp, he₁ a xs, he₂ a xs]; rfl
  | @all k' θ ih =>
    obtain ⟨ψ, he, hb⟩ := ih
    let e_mid : (Fin n ⊕ Fin (k' + 1)) ≃ (Fin n ⊕ Fin k') ⊕ Fin 1 :=
      { toFun := Sum.elim (Sum.inl ∘ Sum.inl)
          (Fin.lastCases (Sum.inr 0) fun j ↦ Sum.inl (Sum.inr j))
        invFun := Sum.elim (Sum.elim Sum.inl fun j ↦ Sum.inr j.castSucc)
          fun _ ↦ Sum.inr (Fin.last k')
        left_inv := fun x ↦ by
          rcases x with i | j; · rfl
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
            simp [Fin.lastCases_last, Fin.lastCases_castSucc]
        right_inv := fun x ↦ by
          rcases x with (i | j) | r; · rfl
          · simp [Fin.lastCases_castSucc]
          · simp [Fin.lastCases_last, Fin.eq_zero r] }
    let e_swap : Fin (n + (k' + 1)) ≃ Fin (n + k') ⊕ Fin 1 :=
      ((finSumFinEquiv : Fin n ⊕ Fin (k' + 1) ≃ Fin (n + (k' + 1))).symm.trans e_mid).trans
        (Equiv.sumCongr (finSumFinEquiv : Fin n ⊕ Fin k' ≃ Fin (n + k'))
          (_root_.Equiv.refl (Fin 1)))
    obtain ⟨clauses, hdnf, hlits⟩ := hb.not.exists_dnf
    have hlits' : ∀ cl ∈ clauses, ∀ lit ∈ cl.map (Formula.relabel ⇑e_swap),
        ∃ (m k : ℕ) (θ₀ : L[[M]].Formula (Fin m ⊕ Fin k)) (ι : Fin m ↪ Fin (n + k') ⊕ Fin 1),
          θ₀.IsQF ∧ IsMutuallyAlgebraic M θ₀ ∧
            (lit = (θ₀.iExs (Fin k)).relabel ι ∨ lit = ∼((θ₀.iExs (Fin k)).relabel ι)) := by
      intro cl hcl lit hlit
      rw [List.mem_map] at hlit; obtain ⟨lit₀, hlit₀, rfl⟩ := hlit
      obtain ⟨m, k, θ₀, ι₀, hqf₀, hMA₀, hform⟩ := hlits cl hcl lit₀ hlit₀
      rcases hform with rfl | rfl
      · exact ⟨m, k, θ₀, ι₀.trans e_swap.toEmbedding, hqf₀, hMA₀,
          Or.inl (by rw [Formula.relabel_relabel]; rfl)⟩
      · refine ⟨m, k, θ₀, ι₀.trans e_swap.toEmbedding, hqf₀, hMA₀, Or.inr ?_⟩
        dsimp only [Formula.relabel]; rw [BoundedFormula.relabel_not]
        change ∼(Formula.relabel ⇑e_swap (Formula.relabel ⇑ι₀ (θ₀.iExs (Fin k)))) = _
        rw [Formula.relabel_relabel]; rfl
    choose chiCl hclEq hclBC using fun (cl : List (L[[M]].Formula (Fin (n + (k' + 1)))))
        (hcl : cl ∈ clauses) ↦
      exists_isBCExistentialQFMA_of_elim_literal_conj
        (cl.map (Formula.relabel ⇑e_swap)) (hlits' cl hcl)
    let bigDisj : L[[M]].Formula (Fin (n + k')) :=
      BoundedFormula.listSup (clauses.attach.map fun cl ↦ chiCl cl.val cl.property)
    have hbigBC : IsBCExistentialQFMA M bigDisj :=
      IsBCExistentialQFMA.listSup fun _ hφ ↦ by
        rw [List.mem_map] at hφ; obtain ⟨cl, _, rfl⟩ := hφ; exact hclBC cl.val cl.property
    refine ⟨∼bigDisj, fun a xs ↦ ?_, hbigBC.not⟩
    rw [BoundedFormula.realize_all, Formula.Realize, BoundedFormula.realize_not, ← Formula.Realize]
    have hnot : (∀ y : M, θ.Realize a (Fin.snoc xs y)) ↔
        ¬ ∃ y : M, ¬ θ.Realize a (Fin.snoc xs y) := by push Not; rfl
    rw [hnot]; refine not_congr ?_
    simp only [bigDisj, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
      List.mem_attach, true_and, Subtype.exists]
    have hvec : ∀ (a : Fin n → M) (xs : Fin k' → M) (y : M),
        (Sum.elim (Sum.elim a xs ∘ ⇑finSumFinEquiv.symm) (fun _ ↦ y) ∘ ⇑e_swap) =
          Sum.elim a (Fin.snoc xs y) ∘ ⇑finSumFinEquiv.symm := by
      intro a xs y; ext idx
      simp only [Function.comp_apply, e_swap, Equiv.trans_apply]
      rcases finSumFinEquiv.symm idx with i | j
      · simp [e_mid]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
          simp [e_mid, Fin.lastCases_last, Fin.lastCases_castSucc]
    constructor
    · rintro ⟨y, hy⟩
      have hy' : Formula.Realize (∼ψ) (Sum.elim a (Fin.snoc xs y) ∘ ⇑finSumFinEquiv.symm) := by
        change ¬ ψ.Realize _; rw [← he a (Fin.snoc xs y)]; exact hy
      rw [hdnf] at hy'
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map] at hy'
      obtain ⟨_, ⟨cl, hcl, rfl⟩, hsatCl⟩ := hy'
      refine ⟨chiCl cl hcl, ⟨cl, hcl, rfl⟩, (hclEq cl hcl _).mp ⟨y, ?_⟩⟩
      simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map] at hsatCl ⊢
      rintro _ ⟨lit₀, hlit₀, rfl⟩
      change Formula.Realize (Formula.relabel ⇑e_swap lit₀) _
      rw [Formula.realize_relabel, hvec]; exact hsatCl lit₀ hlit₀
    · rintro ⟨_, ⟨cl, hcl, rfl⟩, hsat⟩
      obtain ⟨y, hy⟩ := (hclEq cl hcl _).mpr hsat
      refine ⟨y, ?_⟩; rw [he a (Fin.snoc xs y)]; by_contra hψy
      have hnotψ :
          Formula.Realize (BoundedFormula.listSup (List.map BoundedFormula.listInf clauses))
            (Sum.elim a (Fin.snoc xs y) ∘ ⇑finSumFinEquiv.symm) := by
        simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map]
        refine ⟨BoundedFormula.listInf cl, ⟨cl, hcl, rfl⟩, ?_⟩
        simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map] at hy
        simp only [BoundedFormula.realize_listInf]
        intro lit₀ hlit₀
        have h1 : Formula.Realize (Formula.relabel ⇑e_swap lit₀) _ :=
          hy (Formula.relabel ⇑e_swap lit₀) ⟨lit₀, hlit₀, rfl⟩
        rw [Formula.realize_relabel, hvec] at h1; exact h1
      exact ((hdnf _).mpr hnotψ) hψy

end ExistentialQEProof

end Formula

namespace Structure

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- **Laskowski's Existential Quantifier Elimination Theorem (Laskowski 2009, Theorem 4.2)**:
if `M` is a mutually algebraic `L`-structure, then every `L[[M]]`-formula `φ` on `Fin n` is
equivalent in `M` to a Boolean combination of relabeled existential formulas `θ.iExs (Fin k)` where
`θ` is quantifier-free and mutually algebraic over `M`. -/
theorem exists_isBCExistentialQFMA (hMA : Structure.IsMutuallyAlgebraic L M)
    {n : ℕ} (φ : L[[M]].Formula (Fin n)) :
    ∃ ψ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧ Formula.IsBCExistentialQFMA M ψ := by
  obtain ⟨ψ, hψeq, hψbc⟩ := Formula.exists_isBCExistentialQFMA_of_boundedFormula hMA n 0 φ
  refine ⟨ψ, fun a ↦ ?_, hψbc⟩
  have h1 := hψeq a Fin.elim0
  have hvec : (Sum.elim a (Fin.elim0 : Fin 0 → M) ∘ ⇑finSumFinEquiv.symm) = a := by
    ext idx; dsimp only [Function.comp_apply]
    rcases h : finSumFinEquiv.symm idx with i | j
    · have hi : idx = i := Fin.ext (by
        have := congrArg Fin.val (finSumFinEquiv.symm_apply_eq.mp h)
        rwa [finSumFinEquiv_apply_left, Fin.val_castAdd] at this)
      rw [hi]; rfl
    · exact j.elim0
  rw [hvec] at h1; exact h1

end Structure

end PaperLib.FirstOrder.Language
