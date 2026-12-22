module

public import PaperLib.Logic.Temporal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Canonical Grid Behaviors of Order-Preserving Binary Operations on `ℚ`

This module proves infinite and finite pair Ramsey theorems and classifies the canonical
behavior of every `<`-preserving binary operation `g : (Fin 2 → ℚ) → ℚ` on finite product grids:
on every product of an infinite increasing sequence and a sufficiently large finite (or infinite)
increasing sequence, `g` induces one of the six canonical weak orders (`pi1`, `lex12`,
`lex12Neg`, `pi2`, `lex21`, `lex21Neg`).

## Main definitions

* `PaperLib.Temporal.GridType`, `PaperLib.Temporal.GridType.Le`: the six canonical `<`-preserving
  weak orders on `ℚ × ℚ`.

## Main results

* `PaperLib.Temporal.infRamsey_of_finite`: infinite multicolor pair Ramsey theorem.
* `PaperLib.Temporal.finRamsey_of_finite`: finite multicolor pair Ramsey theorem.
* `PaperLib.Temporal.product_ramsey_lt_preserving_on`: product Ramsey classification with an
  explicit finite Ramsey threshold parameter.
* `PaperLib.Temporal.product_ramsey_lt_preserving_threshold`: canonical threshold form of the
  product Ramsey classification for `<`-preserving binary operations on `ℚ × ℚ`.
* `PaperLib.Temporal.product_ramsey_lt_preserving`: product Ramsey classification on a product of
  two infinite strictly increasing sequences in `ℚ`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2):1–41, 2010, doi:10.1145/1667053.1667058.
-/

public section

namespace PaperLib.Temporal

open PaperLib.UniversalAlgebra

section FiniteAndInfiniteRamsey

/-- Infinite pair Ramsey theorem for finitely many colors. -/
theorem infRamsey_of_finite {α : Type*} [Finite α] (c : ℕ → ℕ → α) :
    ∃ (col : α) (f : ℕ → ℕ), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = col := by
  classical
  have hstep : ∀ (S : Set ℕ), S.Infinite →
      ∃ (x : ℕ) (col : α) (T : Set ℕ), x ∈ S ∧ T ⊆ S ∧ T.Infinite ∧
        (∀ y ∈ T, x < y ∧ c x y = col) := by
    intro S hS
    obtain ⟨x, hx⟩ := hS.nonempty
    let S' : Set ℕ := {y ∈ S | x < y}
    have hS'_inf : S'.Infinite := by
      refine hS.sdiff (Set.finite_le_nat x) |>.mono ?_
      rintro y ⟨hyS, hyle⟩
      exact ⟨hyS, lt_of_not_ge hyle⟩
    have : Infinite S' := hS'_inf.to_subtype
    obtain ⟨col, hcol_inf⟩ := Finite.exists_infinite_fiber (fun y : S' => c x y.val)
    let T : Set ℕ := Subtype.val '' ((fun y : S' => c x y.val) ⁻¹' {col})
    refine ⟨x, col, T, hx, ?_, (Set.infinite_coe_iff.mp hcol_inf).image Subtype.val_injective.injOn,
      ?_⟩
    · rintro _ ⟨⟨y, hyS, _⟩, _, rfl⟩; exact hyS
    · rintro _ ⟨⟨y, _, hxy⟩, hcy, rfl⟩; exact ⟨hxy, hcy⟩
  let next : {p : ℕ × α × Set ℕ // p.2.2.Infinite} → {p : ℕ × α × Set ℕ // p.2.2.Infinite} :=
    fun ⟨⟨_, _, T⟩, hT⟩ =>
      let h := hstep T hT
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h),
        Classical.choose (Classical.choose_spec (Classical.choose_spec h))),
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.1⟩
  have h0_inf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  let init : {p : ℕ × α × Set ℕ // p.2.2.Infinite} :=
    let h := hstep Set.univ h0_inf
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h))),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.1⟩
  let seq : ℕ → {p : ℕ × α × Set ℕ // p.2.2.Infinite} := fun n => next^[n] init
  have hseq_succ : ∀ n, (seq (n + 1)).val.1 ∈ (seq n).val.2.2 ∧
      (seq (n + 1)).val.2.2 ⊆ (seq n).val.2.2 := by
    intro n
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hstep (seq n).val.2.2 (seq n).property)))
    have hsn : seq (n + 1) = next (seq n) := Function.iterate_succ_apply' next n init
    rw [hsn]
    exact ⟨hspec.1, hspec.2.1⟩
  have hseq_color : ∀ n, ∀ y ∈ (seq n).val.2.2,
      (seq n).val.1 < y ∧ c (seq n).val.1 y = (seq n).val.2.1 := by
    intro n
    cases n with
    | zero =>
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hstep Set.univ h0_inf)))).2.2.2
    | succ n =>
      have hsn : seq (n + 1) = next (seq n) := Function.iterate_succ_apply' next n init
      rw [hsn]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hstep (seq n).val.2.2 (seq n).property)))).2.2.2
  have hmem_later : ∀ i j, i < j → (seq j).val.1 ∈ (seq i).val.2.2 := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction d with
    | zero => exact (hseq_succ i).1
    | succ d ih =>
      have hsub : ∀ k, (seq (i + 1 + k)).val.2.2 ⊆ (seq i).val.2.2 := by
        intro k
        induction k with
        | zero => exact (hseq_succ i).2
        | succ k ihk => exact (hseq_succ (i + 1 + k)).2.trans ihk
      have hmem := hsub d (hseq_succ (i + 1 + d)).1
      have hidx : i + 1 + d + 1 = i + (d + 1) + 1 := by omega
      exact hidx ▸ hmem
  obtain ⟨col, hcol_inf⟩ := Finite.exists_infinite_fiber (fun n : ℕ => (seq n).val.2.1)
  have hcol_set : {n : ℕ | (seq n).val.2.1 = col}.Infinite := Set.infinite_coe_iff.mp hcol_inf
  let g : ℕ → ℕ := Nat.nth (fun n => (seq n).val.2.1 = col)
  have hg_mono : StrictMono g := Nat.nth_strictMono hcol_set
  have hg_mem : ∀ k, (seq (g k)).val.2.1 = col := fun k => Nat.nth_mem_of_infinite hcol_set k
  refine ⟨col, fun k => (seq (g k)).val.1, ?_, ?_⟩
  · intro i j hij
    exact (hseq_color (g i) (seq (g j)).val.1 (hmem_later (g i) (g j) (hg_mono hij))).1
  · intro i j hij
    rw [← hg_mem i]
    exact (hseq_color (g i) (seq (g j)).val.1 (hmem_later (g i) (g j) (hg_mono hij))).2

private theorem finRamsey_two (a b : ℕ) :
    ∃ M : ℕ, ∀ c : Fin M → Fin M → Bool,
      (∃ f : Fin a → Fin M, StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = true) ∨
      (∃ f : Fin b → Fin M, StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = false) := by
  induction hn : a + b generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact ⟨0, fun _ => Or.inl ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ s ih =>
    cases a with
    | zero =>
      exact ⟨0, fun _ => Or.inl ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
    | succ a =>
      cases b with
      | zero =>
        exact ⟨0, fun _ => Or.inr ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      | succ b =>
        obtain ⟨M1, hM1⟩ := ih a (b + 1) (by omega)
        obtain ⟨M2, hM2⟩ := ih (a + 1) b (by omega)
        refine ⟨M1 + M2 + 1, fun c => ?_⟩
        let x0 : Fin (M1 + M2 + 1) := ⟨0, by omega⟩
        let rest : Finset (Fin (M1 + M2 + 1)) := Finset.univ.erase x0
        let T := rest.filter fun y => c x0 y = true
        let F := rest.filter fun y => c x0 y = false
        have hcard_sum : T.card + F.card = M1 + M2 := by
          have hdisj : Disjoint T F := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
            rw [h1] at h2; exact Bool.noConfusion h2
          have hunion : T ∪ F = rest := by
            ext y; simp only [T, F, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h
              by_cases hc : c x0 y = true
              · exact Or.inl ⟨h, hc⟩
              · exact Or.inr ⟨h, Bool.eq_false_iff.mpr hc⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem
            (Finset.mem_univ x0), Finset.card_univ, Fintype.card_fin]
          omega
        by_cases hT : M1 ≤ T.card
        · let e : Fin T.card ≃o T := T.orderIsoOfFin rfl
          let emb : Fin M1 → Fin (M1 + M2 + 1) := fun i => (e ⟨i.val, lt_of_lt_of_le i.isLt hT⟩).val
          have hemb_mono : StrictMono emb := fun i j hij =>
            e.strictMono (show (⟨i.val, _⟩ : Fin T.card) < ⟨j.val, _⟩ from hij)
          have hemb_T : ∀ i : Fin M1, emb i ∈ T := fun i =>
            (e ⟨i.val, lt_of_lt_of_le i.isLt hT⟩).property
          rcases hM1 (fun i j => c (emb i) (emb j)) with ⟨f, hf_m, hf_c⟩ | ⟨f, hf_m, hf_c⟩
          · left
            refine ⟨Fin.cons x0 (emb ∘ f), ?_, ?_⟩
            · intro i j hij
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => exact absurd hij (lt_irrefl _)
                | succ j =>
                  have hne : emb (f j) ≠ x0 :=
                    (Finset.mem_erase.mp (Finset.mem_filter.mp (hemb_T (f j))).1).1
                  change (0 : ℕ) < (emb (f j)).val
                  exact Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              | succ i =>
                cases j using Fin.cases with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ j => exact hemb_mono (hf_m (Fin.succ_lt_succ_iff.mp hij))
            · intro i j hij
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => exact absurd hij (lt_irrefl _)
                | succ j => exact (Finset.mem_filter.mp (hemb_T (f j))).2
              | succ i =>
                cases j using Fin.cases with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ j => exact hf_c i j (Fin.succ_lt_succ_iff.mp hij)
          · right
            exact ⟨emb ∘ f, hemb_mono.comp hf_m, fun i j hij => hf_c i j hij⟩
        · have hF : M2 ≤ F.card := by omega
          let e : Fin F.card ≃o F := F.orderIsoOfFin rfl
          let emb : Fin M2 → Fin (M1 + M2 + 1) := fun i => (e ⟨i.val, lt_of_lt_of_le i.isLt hF⟩).val
          have hemb_mono : StrictMono emb := fun i j hij =>
            e.strictMono (show (⟨i.val, _⟩ : Fin F.card) < ⟨j.val, _⟩ from hij)
          have hemb_F : ∀ i : Fin M2, emb i ∈ F := fun i =>
            (e ⟨i.val, lt_of_lt_of_le i.isLt hF⟩).property
          rcases hM2 (fun i j => c (emb i) (emb j)) with ⟨f, hf_m, hf_c⟩ | ⟨f, hf_m, hf_c⟩
          · left
            exact ⟨emb ∘ f, hemb_mono.comp hf_m, fun i j hij => hf_c i j hij⟩
          · right
            refine ⟨Fin.cons x0 (emb ∘ f), ?_, ?_⟩
            · intro i j hij
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => exact absurd hij (lt_irrefl _)
                | succ j =>
                  have hne : emb (f j) ≠ x0 :=
                    (Finset.mem_erase.mp (Finset.mem_filter.mp (hemb_F (f j))).1).1
                  change (0 : ℕ) < (emb (f j)).val
                  exact Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              | succ i =>
                cases j using Fin.cases with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ j => exact hemb_mono (hf_m (Fin.succ_lt_succ_iff.mp hij))
            · intro i j hij
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => exact absurd hij (lt_irrefl _)
                | succ j => exact (Finset.mem_filter.mp (hemb_F (f j))).2
              | succ i =>
                cases j using Fin.cases with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ j => exact hf_c i j (Fin.succ_lt_succ_iff.mp hij)

private theorem finRamsey_fin (k N : ℕ) (hk : 1 ≤ k) :
    ∃ M : ℕ, ∀ c : Fin M → Fin M → Fin k,
      ∃ (col : Fin k) (f : Fin N → Fin M), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = col := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨N, fun c => ⟨0, id, strictMono_id, fun i j _ => Fin.ext (by omega)⟩⟩
    | succ k' =>
      obtain ⟨M', hM'⟩ := ih (by omega)
      obtain ⟨M, hM⟩ := finRamsey_two N M'
      refine ⟨M, fun c => ?_⟩
      let top : Fin (k' + 2) := ⟨k' + 1, by omega⟩
      rcases hM (fun i j => decide (c i j = top)) with ⟨f, hf_m, hf_c⟩ | ⟨f, hf_m, hf_c⟩
      · exact ⟨top, f, hf_m, fun i j hij => of_decide_eq_true (hf_c i j hij)⟩
      · let c' : Fin M' → Fin M' → Fin (k' + 1) := fun i j =>
          if h : (c (f i) (f j)).val < k' + 1 then ⟨(c (f i) (f j)).val, h⟩ else ⟨0, by omega⟩
        obtain ⟨col', g, hg_m, hg_c⟩ := hM' c'
        refine ⟨⟨col'.val, by omega⟩, f ∘ g, hf_m.comp hg_m, fun i j hij => ?_⟩
        have hne : c (f (g i)) (f (g j)) ≠ top :=
          of_decide_eq_false (hf_c (g i) (g j) (hg_m hij))
        have hlt : (c (f (g i)) (f (g j))).val < k' + 1 := by
          have h1 := (c (f (g i)) (f (g j))).isLt
          have h2 : (c (f (g i)) (f (g j))).val ≠ k' + 1 := fun heq => hne (Fin.ext heq)
          omega
        have hval := congrArg Fin.val (hg_c i j hij)
        simp only [c', hlt, ↓reduceDIte] at hval
        exact Fin.ext hval

/-- Finite pair Ramsey theorem for finitely many colors. -/
theorem finRamsey_of_finite {α : Type*} [Finite α] [Nonempty α] (N : ℕ) :
    ∃ M : ℕ, ∀ c : Fin M → Fin M → α,
      ∃ (col : α) (f : Fin N → Fin M), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = col := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hk : 1 ≤ Fintype.card α := Fintype.card_pos
  obtain ⟨M, hM⟩ := finRamsey_fin (Fintype.card α) N hk
  refine ⟨M, fun c => ?_⟩
  obtain ⟨col, f, hf_m, hf_c⟩ := hM (fun i j => e (c i j))
  exact ⟨e.symm col, f, hf_m, fun i j hij => by rw [← hf_c i j hij, Equiv.symm_apply_apply]⟩

end FiniteAndInfiniteRamsey

section CanonicalGridBehavior

/-- The six canonical `<`-preserving binary behaviors on `ℚ × ℚ`. -/
inductive GridType where
  | pi1 | lex12 | lex12Neg | pi2 | lex21 | lex21Neg
  deriving DecidableEq

instance : Fintype GridType where
  elems := {.pi1, .lex12, .lex12Neg, .pi2, .lex21, .lex21Neg}
  complete := fun t => by cases t <;> simp

/-- Whether the second coordinate dominates in `GridType`. -/
@[expose] def GridType.isSecondDom : GridType → Bool
  | .pi2 | .lex21 | .lex21Neg => true
  | .pi1 | .lex12 | .lex12Neg => false

@[simp] theorem GridType.isSecondDom_pi1 : GridType.pi1.isSecondDom = false := rfl

@[simp] theorem GridType.isSecondDom_lex12 : GridType.lex12.isSecondDom = false := rfl

@[simp] theorem GridType.isSecondDom_lex12Neg : GridType.lex12Neg.isSecondDom = false := rfl

@[simp] theorem GridType.isSecondDom_pi2 : GridType.pi2.isSecondDom = true := rfl

@[simp] theorem GridType.isSecondDom_lex21 : GridType.lex21.isSecondDom = true := rfl

@[simp] theorem GridType.isSecondDom_lex21Neg : GridType.lex21Neg.isSecondDom = true := rfl

/-- Swaps the first and second coordinates of a `GridType`. -/
@[expose] def GridType.swap : GridType → GridType
  | .pi1 => .pi2
  | .lex12 => .lex21
  | .lex12Neg => .lex21Neg
  | .pi2 => .pi1
  | .lex21 => .lex12
  | .lex21Neg => .lex12Neg

/-- Canonical weak order on `ℚ × ℚ` associated to a `GridType`. -/
@[expose] def GridType.Le (t : GridType) (x₁ y₁ x₂ y₂ : ℚ) : Prop :=
  match t with
  | .pi1 => x₁ ≤ x₂
  | .lex12 => x₁ < x₂ ∨ (x₁ = x₂ ∧ y₁ ≤ y₂)
  | .lex12Neg => x₁ < x₂ ∨ (x₁ = x₂ ∧ y₂ ≤ y₁)
  | .pi2 => y₁ ≤ y₂
  | .lex21 => y₁ < y₂ ∨ (y₁ = y₂ ∧ x₁ ≤ x₂)
  | .lex21Neg => y₁ < y₂ ∨ (y₁ = y₂ ∧ x₂ ≤ x₁)

@[simp] theorem GridType.le_pi1 (x₁ y₁ x₂ y₂ : ℚ) :
    GridType.pi1.Le x₁ y₁ x₂ y₂ ↔ x₁ ≤ x₂ := Iff.rfl

theorem GridType.le_lex12 (x₁ y₁ x₂ y₂ : ℚ) :
    GridType.lex12.Le x₁ y₁ x₂ y₂ ↔ x₁ < x₂ ∨ (x₁ = x₂ ∧ y₁ ≤ y₂) := Iff.rfl

theorem GridType.le_lex12Neg (x₁ y₁ x₂ y₂ : ℚ) :
    GridType.lex12Neg.Le x₁ y₁ x₂ y₂ ↔ x₁ < x₂ ∨ (x₁ = x₂ ∧ y₂ ≤ y₁) := Iff.rfl

@[simp] theorem GridType.le_pi2 (x₁ y₁ x₂ y₂ : ℚ) :
    GridType.pi2.Le x₁ y₁ x₂ y₂ ↔ y₁ ≤ y₂ := Iff.rfl

theorem GridType.le_lex21 (x₁ y₁ x₂ y₂ : ℚ) :
    GridType.lex21.Le x₁ y₁ x₂ y₂ ↔ y₁ < y₂ ∨ (y₁ = y₂ ∧ x₁ ≤ x₂) := Iff.rfl

theorem GridType.le_lex21Neg (x₁ y₁ x₂ y₂ : ℚ) :
    GridType.lex21Neg.Le x₁ y₁ x₂ y₂ ↔ y₁ < y₂ ∨ (y₁ = y₂ ∧ x₂ ≤ x₁) := Iff.rfl

theorem GridType.le_swap_iff (t : GridType) (x₁ y₁ x₂ y₂ : ℚ) :
    t.swap.Le x₁ y₁ x₂ y₂ ↔ t.Le y₁ x₁ y₂ x₂ := by
  cases t <;> rfl

theorem GridType.isSecondDom_swap (t : GridType) (h : t.isSecondDom = false) :
    t.swap.isSecondDom = true := by
  cases t <;> simp [GridType.isSecondDom, GridType.swap] at h ⊢

private def ratCmp (a b : ℚ) : Fin 3 :=
  if a < b then 0 else if a = b then 1 else 2

private theorem ratCmp_eq_zero {a b : ℚ} : ratCmp a b = 0 ↔ a < b := by
  unfold ratCmp; split_ifs with h1 h2 <;> simp [h1]

private theorem ratCmp_eq_one {a b : ℚ} : ratCmp a b = 1 ↔ a = b := by
  unfold ratCmp; split_ifs with h1 h2
  · exact iff_of_false (by decide) (ne_of_lt h1)
  · exact iff_of_true rfl h2
  · exact iff_of_false (by decide) h2

private theorem ratCmp_eq_two {a b : ℚ} : ratCmp a b = 2 ↔ b < a := by
  unfold ratCmp; split_ifs with h1 h2
  · exact iff_of_false (by decide) (not_lt.mpr h1.le)
  · exact iff_of_false (by decide) (h2 ▸ lt_irrefl _)
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))

/-- Product Ramsey theorem for `<`-preserving binary operations on `ℚ × ℚ`, parameterized by an
explicit finite Ramsey threshold `hM`. See `product_ramsey_lt_preserving_threshold` and
`product_ramsey_lt_preserving` for the encapsulated forms. -/
theorem product_ramsey_lt_preserving_on {g : (Fin 2 → ℚ) → ℚ}
    (hglt : IsPolymorphism g relLt) {u : ℕ → ℚ} (hu : StrictMono u)
    {M N : ℕ} (v : Fin M → ℚ) (hv : StrictMono v)
    (hM : ∀ c : Fin M → Fin M → Fin 3 × Fin 3 × Fin 3,
      ∃ (col : Fin 3 × Fin 3 × Fin 3) (f : Fin (N + 3) → Fin M),
        StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = col) :
    ∃ (t : GridType) (x : Fin N → ℚ) (y : Fin N → ℚ),
      StrictMono x ∧ StrictMono y ∧
      (∀ i, x i ∈ Set.range u) ∧ (∀ j, y j ∈ Set.range v) ∧
      ∀ i₁ i₂ j₁ j₂ : Fin N,
        g ![x i₁, y j₁] ≤ g ![x i₂, y j₂] ↔ t.Le (x i₁) (y j₁) (x i₂) (y j₂) := by
  classical
  have hlt_mon : ∀ {a₁ a₂ b₁ b₂ : ℚ}, a₁ < a₂ → b₁ < b₂ → g ![a₁, b₁] < g ![a₂, b₂] := by
    intro a₁ a₂ b₁ b₂ ha hb
    let rows : Fin 2 → Fin 2 → ℚ := ![![a₁, a₂], ![b₁, b₂] ]
    have h := hglt rows (fun j => by fin_cases j <;> assumption)
    change g (fun j => rows j 0) < g (fun j => rows j 1) at h
    have h0 : (fun j : Fin 2 => rows j 0) = ![a₁, b₁] := by ext j; fin_cases j <;> rfl
    have h1 : (fun j : Fin 2 => rows j 1) = ![a₂, b₂] := by ext j; fin_cases j <;> rfl
    rwa [h0, h1] at h
  -- Color pairs `i < j` of `ℕ` by the finite comparison table over `Fin M × Fin M`.
  let colU : ℕ → ℕ → (Fin M → Fin M → Fin 3 × Fin 3) := fun i j a b =>
    (ratCmp (g ![u i, v a]) (g ![u j, v b]), ratCmp (g ![u i, v a]) (g ![u i, v b]))
  obtain ⟨tbl, fu, hfu_m, hfu_c⟩ := infRamsey_of_finite colU
  let u' : ℕ → ℚ := u ∘ fu
  have hu' : StrictMono u' := hu.comp hfu_m
  have htbl_ij : ∀ i j, i < j → ∀ a b : Fin M,
      ratCmp (g ![u' i, v a]) (g ![u' j, v b]) = (tbl a b).1 ∧
      ratCmp (g ![u' i, v a]) (g ![u' i, v b]) = (tbl a b).2 := fun i j hij a b => by
    have h := congrFun (congrFun (hfu_c i j hij) a) b
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  -- Color pairs `a < b` of `Fin M` by `(H, V, D)` at `u' 0, u' 1`.
  let colV : Fin M → Fin M → Fin 3 × Fin 3 × Fin 3 := fun a b =>
    (ratCmp (g ![u' 0, v a]) (g ![u' 1, v a]),
     ratCmp (g ![u' 0, v a]) (g ![u' 0, v b]),
     ratCmp (g ![u' 0, v b]) (g ![u' 1, v a]))
  obtain ⟨⟨cH, cV, cD⟩, fv, hfv_m, hfv_c⟩ := hM colV
  let x3 : Fin (N + 3) → ℚ := fun i => u' i.val
  let y3 : Fin (N + 3) → ℚ := fun j => v (fv j)
  have hx3 : StrictMono x3 := fun i j hij => hu' hij
  have hy3 : StrictMono y3 := hv.comp hfv_m
  have hH_all : ∀ i₁ i₂ j : Fin (N + 3), i₁ < i₂ → j.val < N + 2 →
      ratCmp (g ![x3 i₁, y3 j]) (g ![x3 i₂, y3 j]) = cH := by
    intro i₁ i₂ j hij hj
    have h1 := (htbl_ij i₁.val i₂.val hij (fv j) (fv j)).1
    have h2 := (htbl_ij 0 1 (by omega) (fv j) (fv j)).1
    let j' : Fin (N + 3) := ⟨j.val + 1, by omega⟩
    have hc := congrArg Prod.fst (hfv_c j j' (by change j.val < j.val + 1; omega))
    exact h1.trans (h2.symm.trans hc)
  have hV_all : ∀ i j₁ j₂ : Fin (N + 3), j₁ < j₂ →
      ratCmp (g ![x3 i, y3 j₁]) (g ![x3 i, y3 j₂]) = cV := by
    intro i j₁ j₂ hj
    have h1 := (htbl_ij i.val (i.val + 1) (by omega) (fv j₁) (fv j₂)).2
    have h2 := (htbl_ij 0 1 (by omega) (fv j₁) (fv j₂)).2
    have hc := congrArg (fun p => p.2.1) (hfv_c j₁ j₂ hj)
    exact h1.trans (h2.symm.trans hc)
  have hD_all : ∀ i₁ i₂ j₁ j₂ : Fin (N + 3), i₁ < i₂ → j₁ < j₂ →
      ratCmp (g ![x3 i₁, y3 j₂]) (g ![x3 i₂, y3 j₁]) = cD := by
    intro i₁ i₂ j₁ j₂ hi hj
    have h1 := (htbl_ij i₁.val i₂.val hi (fv j₂) (fv j₁)).1
    have h2 := (htbl_ij 0 1 (by omega) (fv j₂) (fv j₁)).1
    have hc := congrArg (fun p => p.2.2) (hfv_c j₁ j₂ hj)
    exact h1.trans (h2.symm.trans hc)
  -- Helper points `p0, p1, p2 : Fin (N + 3)` to rule out inconsistent `(cH, cV, cD)` triples!
  let i0 : Fin (N + 3) := ⟨0, by omega⟩
  let i1 : Fin (N + 3) := ⟨1, by omega⟩
  let i2 : Fin (N + 3) := ⟨2, by omega⟩
  have hlt01 : i0 < i1 := by change (0 : ℕ) < 1; omega
  have hlt12 : i1 < i2 := by change (1 : ℕ) < 2; omega
  have hlt02 : i0 < i2 := by change (0 : ℕ) < 2; omega
  -- Exclude `cD = 1`: `g(x0, y2) = g(x1, y1) = g(x2, y0) = g(x0, y1)` forces `cH = 1`,
  -- contradicting `g(x0, y0) < g(x1, y1)`.
  have hcD_ne1 : cD ≠ 1 := by
    intro h1
    have e1 : g ![x3 i0, y3 i2] = g ![x3 i1, y3 i1] :=
      ratCmp_eq_one.mp ((hD_all i0 i1 i1 i2 hlt01 hlt12).trans h1)
    have e2 : g ![x3 i0, y3 i1] = g ![x3 i1, y3 i0] :=
      ratCmp_eq_one.mp ((hD_all i0 i1 i0 i1 hlt01 hlt01).trans h1)
    have e4 : g ![x3 i0, y3 i2] = g ![x3 i2, y3 i0] :=
      ratCmp_eq_one.mp ((hD_all i0 i2 i0 i2 hlt02 hlt02).trans h1)
    have lt1 : g ![x3 i0, y3 i0] < g ![x3 i1, y3 i1] := hlt_mon (hx3 hlt01) (hy3 hlt01)
    have hH0 : ratCmp (g ![x3 i0, y3 i1]) (g ![x3 i1, y3 i1]) = cH :=
      hH_all i0 i1 i1 hlt01 (by change 1 < N + 2; omega)
    have e5 : g ![x3 i0, y3 i1] = g ![x3 i2, y3 i0] :=
      ratCmp_eq_one.mp ((hD_all i0 i2 i0 i1 hlt02 hlt01).trans h1)
    have eq_01_11 : g ![x3 i0, y3 i1] = g ![x3 i1, y3 i1] := e5.trans (e4.symm.trans e1)
    have hcH1 : cH = 1 := hH0.symm.trans (ratCmp_eq_one.mpr eq_01_11)
    have eq_00_10 : g ![x3 i0, y3 i0] = g ![x3 i1, y3 i0] :=
      ratCmp_eq_one.mp ((hH_all i0 i1 i0 hlt01 (by change 0 < N + 2; omega)).trans hcH1)
    linarith [eq_00_10, e2, eq_01_11, lt1]
  -- Now determine `t : GridType` from `(cH, cV, cD)`!
  have hgrid : ∃ t : GridType,
      ∀ i₁ i₂ j₁ j₂ : Fin N,
        let a₁ : Fin (N + 3) := ⟨i₁.val, by omega⟩
        let a₂ : Fin (N + 3) := ⟨i₂.val, by omega⟩
        let b₁ : Fin (N + 3) := ⟨j₁.val, by omega⟩
        let b₂ : Fin (N + 3) := ⟨j₂.val, by omega⟩
        g ![x3 a₁, y3 b₁] ≤ g ![x3 a₂, y3 b₂] ↔ t.Le (x3 a₁) (y3 b₁) (x3 a₂) (y3 b₂) := by
    have hD_cases : cD = 0 ∨ cD = 2 := by fin_cases cD <;> simp_all
    rcases hD_cases with hcD0 | hcD2
    · have hcH0 : cH = 0 := by
        have hlt_m : g ![x3 i0, y3 i0] < g ![x3 i1, y3 i1] := hlt_mon (hx3 hlt01) (hy3 hlt01)
        have hlt_d2 : g ![x3 i1, y3 i1] < g ![x3 i2, y3 i0] :=
          ratCmp_eq_zero.mp ((hD_all i1 i2 i0 i1 hlt12 hlt01).trans hcD0)
        have hlt02' : g ![x3 i0, y3 i0] < g ![x3 i2, y3 i0] := hlt_m.trans hlt_d2
        exact (hH_all i0 i2 i0 hlt02 (by change 0 < N + 2; omega)).symm.trans
          (ratCmp_eq_zero.mpr hlt02')
      have hsub : ∀ (a₁ a₂ b₁ b₂ : Fin (N + 3)) (hb1 : b₁.val < N + 2) (t : GridType),
          (t = .lex12 ∧ cV = 0 ∨ t = .pi1 ∧ cV = 1 ∨ t = .lex12Neg ∧ cV = 2) →
          (g ![x3 a₁, y3 b₁] ≤ g ![x3 a₂, y3 b₂] ↔ t.Le (x3 a₁) (y3 b₁) (x3 a₂) (y3 b₂)) := by
        intro a₁ a₂ b₁ b₂ hb1 t ht
        rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
        · have hxa : x3 a₁ < x3 a₂ := hx3 ha
          have hg_lt : g ![x3 a₁, y3 b₁] < g ![x3 a₂, y3 b₂] := by
            rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
            · exact hlt_mon hxa (hy3 hb)
            · exact ratCmp_eq_zero.mp ((hH_all a₁ a₂ b₁ ha hb1).trans hcH0)
            · exact ratCmp_eq_zero.mp ((hD_all a₁ a₂ b₂ b₁ ha hb).trans hcD0)
          rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact iff_of_true hg_lt.le (Or.inl hxa)
          · exact iff_of_true hg_lt.le hxa.le
          · exact iff_of_true hg_lt.le (Or.inl hxa)
        · rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
          · have hyb : y3 b₁ < y3 b₂ := hy3 hb
            have hcmp := hV_all a₁ b₁ b₂ hb
            rcases ht with ⟨rfl, hcV⟩ | ⟨rfl, hcV⟩ | ⟨rfl, hcV⟩
            · have hlt := ratCmp_eq_zero.mp (hcmp.trans hcV)
              exact iff_of_true hlt.le (Or.inr ⟨rfl, hyb.le⟩)
            · have heq := ratCmp_eq_one.mp (hcmp.trans hcV)
              exact iff_of_true heq.le le_rfl
            · have hgt := ratCmp_eq_two.mp (hcmp.trans hcV)
              exact iff_of_false (not_le.mpr hgt) (by simp [GridType.Le, not_le.mpr hyb])
          · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              exact iff_of_true le_rfl (by simp [GridType.Le])
          · have hyb : y3 b₂ < y3 b₁ := hy3 hb
            have hcmp := hV_all a₁ b₂ b₁ hb
            rcases ht with ⟨rfl, hcV⟩ | ⟨rfl, hcV⟩ | ⟨rfl, hcV⟩
            · have hlt := ratCmp_eq_zero.mp (hcmp.trans hcV)
              exact iff_of_false (not_le.mpr hlt) (by simp [GridType.Le, not_le.mpr hyb])
            · have heq := ratCmp_eq_one.mp (hcmp.trans hcV)
              exact iff_of_true heq.ge le_rfl
            · have hgt := ratCmp_eq_two.mp (hcmp.trans hcV)
              exact iff_of_true hgt.le (Or.inr ⟨rfl, hyb.le⟩)
        · have hxa : x3 a₂ < x3 a₁ := hx3 ha
          have hg_gt : g ![x3 a₂, y3 b₂] < g ![x3 a₁, y3 b₁] := by
            rcases lt_trichotomy b₂ b₁ with hb | rfl | hb
            · exact hlt_mon hxa (hy3 hb)
            · exact ratCmp_eq_zero.mp ((hH_all a₂ a₁ b₂ ha hb1).trans hcH0)
            · exact ratCmp_eq_zero.mp ((hD_all a₂ a₁ b₁ b₂ ha hb).trans hcD0)
          rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact iff_of_false (not_le.mpr hg_gt) (by simp [GridType.Le, hxa.not_gt, hxa.ne'])
          · exact iff_of_false (not_le.mpr hg_gt) (not_le.mpr hxa)
          · exact iff_of_false (not_le.mpr hg_gt) (by simp [GridType.Le, hxa.not_gt, hxa.ne'])
      fin_cases cV
      · exact ⟨.lex12, fun i₁ i₂ j₁ j₂ =>
          hsub ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
            (by change j₁.val < N + 2; omega) .lex12 (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨.pi1, fun i₁ i₂ j₁ j₂ =>
          hsub ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
            (by change j₁.val < N + 2; omega) .pi1 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨.lex12Neg, fun i₁ i₂ j₁ j₂ =>
          hsub ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
            (by change j₁.val < N + 2; omega) .lex12Neg (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · have hcV0 : cV = 0 := by
        have hlt_m : g ![x3 i0, y3 i0] < g ![x3 i1, y3 i1] := hlt_mon (hx3 hlt01) (hy3 hlt01)
        have hlt_d2 : g ![x3 i1, y3 i1] < g ![x3 i0, y3 i2] :=
          ratCmp_eq_two.mp ((hD_all i0 i1 i1 i2 hlt01 hlt12).trans hcD2)
        have hlt02' : g ![x3 i0, y3 i0] < g ![x3 i0, y3 i2] := hlt_m.trans hlt_d2
        exact (hV_all i0 i0 i2 hlt02).symm.trans (ratCmp_eq_zero.mpr hlt02')
      have hsub : ∀ (a₁ a₂ b₁ b₂ : Fin (N + 3)) (hb1 : b₁.val < N + 2) (t : GridType),
          (t = .lex21 ∧ cH = 0 ∨ t = .pi2 ∧ cH = 1 ∨ t = .lex21Neg ∧ cH = 2) →
          (g ![x3 a₁, y3 b₁] ≤ g ![x3 a₂, y3 b₂] ↔ t.Le (x3 a₁) (y3 b₁) (x3 a₂) (y3 b₂)) := by
        intro a₁ a₂ b₁ b₂ hb1 t ht
        rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
        · have hyb : y3 b₁ < y3 b₂ := hy3 hb
          have hg_lt : g ![x3 a₁, y3 b₁] < g ![x3 a₂, y3 b₂] := by
            rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
            · exact hlt_mon (hx3 ha) hyb
            · exact ratCmp_eq_zero.mp ((hV_all a₁ b₁ b₂ hb).trans hcV0)
            · exact ratCmp_eq_two.mp ((hD_all a₂ a₁ b₁ b₂ ha hb).trans hcD2)
          rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact iff_of_true hg_lt.le (Or.inl hyb)
          · exact iff_of_true hg_lt.le hyb.le
          · exact iff_of_true hg_lt.le (Or.inl hyb)
        · rcases lt_trichotomy a₁ a₂ with ha | rfl | ha
          · have hxa : x3 a₁ < x3 a₂ := hx3 ha
            have hcmp := hH_all a₁ a₂ b₁ ha hb1
            rcases ht with ⟨rfl, hcH⟩ | ⟨rfl, hcH⟩ | ⟨rfl, hcH⟩
            · have hlt := ratCmp_eq_zero.mp (hcmp.trans hcH)
              exact iff_of_true hlt.le (Or.inr ⟨rfl, hxa.le⟩)
            · have heq := ratCmp_eq_one.mp (hcmp.trans hcH)
              exact iff_of_true heq.le le_rfl
            · have hgt := ratCmp_eq_two.mp (hcmp.trans hcH)
              exact iff_of_false (not_le.mpr hgt) (by simp [GridType.Le, not_le.mpr hxa])
          · rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              exact iff_of_true le_rfl (by simp [GridType.Le])
          · have hxa : x3 a₂ < x3 a₁ := hx3 ha
            have hcmp := hH_all a₂ a₁ b₁ ha hb1
            rcases ht with ⟨rfl, hcH⟩ | ⟨rfl, hcH⟩ | ⟨rfl, hcH⟩
            · have hlt := ratCmp_eq_zero.mp (hcmp.trans hcH)
              exact iff_of_false (not_le.mpr hlt) (by simp [GridType.Le, not_le.mpr hxa])
            · have heq := ratCmp_eq_one.mp (hcmp.trans hcH)
              exact iff_of_true heq.ge le_rfl
            · have hgt := ratCmp_eq_two.mp (hcmp.trans hcH)
              exact iff_of_true hgt.le (Or.inr ⟨rfl, hxa.le⟩)
        · have hyb : y3 b₂ < y3 b₁ := hy3 hb
          have hg_gt : g ![x3 a₂, y3 b₂] < g ![x3 a₁, y3 b₁] := by
            rcases lt_trichotomy a₂ a₁ with ha | rfl | ha
            · exact hlt_mon (hx3 ha) hyb
            · exact ratCmp_eq_zero.mp ((hV_all a₂ b₂ b₁ hb).trans hcV0)
            · exact ratCmp_eq_two.mp ((hD_all a₁ a₂ b₂ b₁ ha hb).trans hcD2)
          rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact iff_of_false (not_le.mpr hg_gt) (by simp [GridType.Le, hyb.not_gt, hyb.ne'])
          · exact iff_of_false (not_le.mpr hg_gt) (not_le.mpr hyb)
          · exact iff_of_false (not_le.mpr hg_gt) (by simp [GridType.Le, hyb.not_gt, hyb.ne'])
      fin_cases cH
      · exact ⟨.lex21, fun i₁ i₂ j₁ j₂ =>
          hsub ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
            (by change j₁.val < N + 2; omega) .lex21 (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨.pi2, fun i₁ i₂ j₁ j₂ =>
          hsub ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
            (by change j₁.val < N + 2; omega) .pi2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨.lex21Neg, fun i₁ i₂ j₁ j₂ =>
          hsub ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
            (by change j₁.val < N + 2; omega) .lex21Neg (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  obtain ⟨t, ht⟩ := hgrid
  refine ⟨t, fun i => x3 ⟨i.val, by omega⟩, fun j => y3 ⟨j.val, by omega⟩,
    fun i j hij => hx3 hij, fun i j hij => hy3 hij,
    fun i => ⟨fu i.val, rfl⟩, fun j => ⟨fv ⟨j.val, by omega⟩, rfl⟩, ht⟩

/-- Canonical threshold form of the product Ramsey theorem for `<`-preserving binary operations
on `ℚ × ℚ`: for every grid size `N`, there exists a finite threshold `M` such that every
`<`-preserving binary operation induces one of the six canonical `GridType` weak orders on an
`N × N` subgrid drawn from any infinite strictly increasing sequence `u` and any finite strictly
increasing sequence `v` of length `M`. -/
theorem product_ramsey_lt_preserving_threshold (N : ℕ) :
    ∃ M : ℕ, ∀ {g : (Fin 2 → ℚ) → ℚ}, IsPolymorphism g relLt →
      ∀ {u : ℕ → ℚ}, StrictMono u → ∀ {v : Fin M → ℚ}, StrictMono v →
        ∃ (t : GridType) (x : Fin N → ℚ) (y : Fin N → ℚ),
          StrictMono x ∧ StrictMono y ∧
          (∀ i, x i ∈ Set.range u) ∧ (∀ j, y j ∈ Set.range v) ∧
          ∀ i₁ i₂ j₁ j₂ : Fin N,
            g ![x i₁, y j₁] ≤ g ![x i₂, y j₂] ↔ t.Le (x i₁) (y j₁) (x i₂) (y j₂) := by
  obtain ⟨M, hM⟩ := finRamsey_of_finite (α := Fin 3 × Fin 3 × Fin 3) (N + 3)
  refine ⟨M, ?_⟩
  intro _ hglt _ hu v hv
  exact product_ramsey_lt_preserving_on hglt hu v hv hM

/-- Product Ramsey theorem for `<`-preserving binary operations on a product of two infinite
strictly increasing sequences in `ℚ`. -/
theorem product_ramsey_lt_preserving {g : (Fin 2 → ℚ) → ℚ}
    (hglt : IsPolymorphism g relLt) {u v : ℕ → ℚ} (hu : StrictMono u) (hv : StrictMono v)
    (N : ℕ) :
    ∃ (t : GridType) (x : Fin N → ℚ) (y : Fin N → ℚ),
      StrictMono x ∧ StrictMono y ∧
      (∀ i, x i ∈ Set.range u) ∧ (∀ j, y j ∈ Set.range v) ∧
      ∀ i₁ i₂ j₁ j₂ : Fin N,
        g ![x i₁, y j₁] ≤ g ![x i₂, y j₂] ↔ t.Le (x i₁) (y j₁) (x i₂) (y j₂) := by
  obtain ⟨M, hM⟩ := product_ramsey_lt_preserving_threshold N
  let v' : Fin M → ℚ := fun j => v j.val
  have hv' : StrictMono v' := fun _ _ hij => hv hij
  obtain ⟨t, x, y, hx, hy, hxu, hyv, hle⟩ := hM hglt hu hv'
  refine ⟨t, x, y, hx, hy, hxu, fun j => ?_, hle⟩
  obtain ⟨k, hk⟩ := hyv j
  exact ⟨k.val, hk⟩

end CanonicalGridBehavior

end PaperLib.Temporal
