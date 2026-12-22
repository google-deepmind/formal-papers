/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Ordinal.SeriesSum
public import Mathlib.SetTheory.Ordinal.Principal

import PaperLib.Order.Hom.SigmaLex
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# $\omega$-Indexed Ordinal Series, Subset-Supremum Closure, and Sierpiński's Theorem

This module develops the theory of $\mathbb{N}$-indexed and `Fin`-indexed ordinal series,
proves the countable closure of subset suprema `{ sSup X | X ⊆ C }` on `Ordinal` for any
countable set `C`, establishes Wacław Sierpiński's rearrangement theorem (1949) that the set of
all bijective rearrangement sums $\bigl\{\sum_{n \in \mathbb{N}} \alpha_{\varphi(n)} \;\big|\;
\varphi : \mathbb{N} \to \mathbb{N} \text{ bijective}\bigr\}$ of an $\omega$-series of ordinals is
always finite, and proves sharpness when `Bijective` is relaxed to `Injective`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Ordinal.iSum_fin_zero`, `PaperLib.Ordinal.iSum_fin_succ`,
  `PaperLib.Ordinal.iSum_fin_cons`, `PaperLib.Ordinal.iSum_fin_eq_foldr_ofFn`,
  `PaperLib.Ordinal.iSum_fin_le_iSum_nat`: finite partial sums over `Fin n` and `List.foldr`
  evaluation.
* `PaperLib.Ordinal.iSum_nat_eq_iSup`, `PaperLib.Ordinal.iSum_nat_split`,
  `PaperLib.Ordinal.iSum_nat_succ`, `PaperLib.Ordinal.iSum_nat_tail_antitone`,
  `PaperLib.Ordinal.iSum_nat_le_of_strictMono`,
  `PaperLib.Ordinal.iSum_nat_le_iSum_nat_of_frequently_le`,
  `PaperLib.Ordinal.iSum_nat_le_of_isPrincipal_add`,
  `PaperLib.Ordinal.mul_omega0_le_iSum_nat`: partial-sum supremum, splitting, frequency
  domination, and additively principal bounds for $\mathbb{N}$-indexed ordinal series.
* `PaperLib.Ordinal.countable_sSup_subsets`: for any countable set `C : Set Ordinal.{u}`,
  the set of subset suprema `{ θ | ∃ X ⊆ C, θ = sSup X }` is countable.
* `PaperLib.Ordinal.finite_iSum_bijective_nat`, `PaperLib.Ordinal.finite_iSum_perm_nat`,
  `PaperLib.Ordinal.finite_sumIio_omega0_bijective`: Sierpiński's theorem (1949) on finiteness
  of the set of bijective rearrangement sums of an $\omega$-series of ordinals.
* `PaperLib.Ordinal.infinite_iSum_injective_nat_parity`: sharpness example showing that
  injective rearrangement sums of an $\omega$-series of ordinals can be infinite.

## References

* Wacław Sierpiński, *"Sur les séries infinies de nombres ordinaux"*,
  *Fundamenta Mathematicae* **36** (1949), 248–253, `doi:10.4064/fm-36-1-248-253`.
* Wacław Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, Warsaw,
  1958.
* Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, `ISBN 978-3-540-44085-7`.
* Marco Trombetti, *A note on the series' of ordinal numbers*, arXiv:2201.07345 (2022) (source
  licensed under CC BY 4.0).

## Tags

set theory, ordinals, ordinal series, subset supremum, Sierpiński rearrangement theorem
-/

public section

noncomputable section

open Function Order Set
open scoped Cardinal Ordinal

universe u v

namespace PaperLib.Ordinal

open _root_.Ordinal

section NatAndFinSums

private def sumLexOrderIsoOfEquiv {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    (e : α ⊕ β ≃ γ)
    (h₁ : ∀ a₁ a₂ : α, e (Sum.inl a₁) ≤ e (Sum.inl a₂) ↔ a₁ ≤ a₂)
    (h₂ : ∀ b₁ b₂ : β, e (Sum.inr b₁) ≤ e (Sum.inr b₂) ↔ b₁ ≤ b₂)
    (h₁₂ : ∀ (a : α) (b : β), e (Sum.inl a) < e (Sum.inr b)) :
    α ⊕ₗ β ≃o γ where
  toFun s := e (ofLex s)
  invFun x := toLex (e.symm x)
  left_inv s := by
    induction s using Lex.rec with | h s =>
    simp
  right_inv x := by
    simp
  map_rel_iff' {s₁ s₂} := by
    induction s₁ using Lex.rec with | h s₁ =>
    induction s₂ using Lex.rec with | h s₂ =>
    cases s₁ with
    | inl a₁ =>
      cases s₂ with
      | inl a₂ =>
        dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
        rw [Sum.Lex.inl_le_inl_iff, h₁]
      | inr b₂ =>
        dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
        exact iff_of_true (h₁₂ a₁ b₂).le (Sum.Lex.inl_le_inr _ _)
    | inr b₁ =>
      cases s₂ with
      | inl a₂ =>
        dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
        exact iff_of_false (not_le_of_gt (h₁₂ a₂ b₁)) Sum.Lex.not_inr_le_inl
      | inr b₂ =>
        dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
        rw [Sum.Lex.inr_le_inr_iff, h₂]

private lemma iSum_eq_add_of_sumLexOrderIso {α β γ : Type u}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    [LinearOrder γ] [WellFoundedLT γ]
    (e : α ⊕ₗ β ≃o γ) (f : γ → Ordinal.{v}) :
    iSum f = iSum (fun a : α ↦ f (e (Sum.inlₗ a))) + iSum (fun b : β ↦ f (e (Sum.inrₗ b))) := by
  let g : α ⊕ₗ β → Ordinal.{v} :=
    fun s ↦ Sum.elim (fun a ↦ f (e (Sum.inlₗ a))) (fun b ↦ f (e (Sum.inrₗ b))) (ofLex s)
  have hc : iSum f = iSum g :=
    iSum_congr e.symm fun x ↦ by
      rcases hs : ofLex (e.symm x) with a | b
      · have his : e.symm x = Sum.inlₗ a := by rw [← toLex_ofLex (e.symm x), hs]
        have hx : x = e (Sum.inlₗ a) := by rw [← his, e.apply_symm_apply]
        have hgx : g (e.symm x) = f (e (Sum.inlₗ a)) := by dsimp only [g]; rw [hs, Sum.elim_inl]
        rw [hgx, hx]
      · have his : e.symm x = Sum.inrₗ b := by rw [← toLex_ofLex (e.symm x), hs]
        have hx : x = e (Sum.inrₗ b) := by rw [← his, e.apply_symm_apply]
        have hgx : g (e.symm x) = f (e (Sum.inrₗ b)) := by dsimp only [g]; rw [hs, Sum.elim_inr]
        rw [hgx, hx]
  rw [hc, iSum_sumLex]
  rfl

/-- An `Ordinal.iSum` over `Fin 0` is `0`. -/
theorem iSum_fin_zero (f : Fin 0 → Ordinal.{v}) : iSum f = 0 :=
  iSum_empty f

/-- Right-peeling recurrence for `Ordinal.iSum` over `Fin (n + 1)`:
$\sum_{k < n + 1} f(k) = \sum_{k < n} f(k) + f(n)$. -/
theorem iSum_fin_succ (n : ℕ) (f : Fin (n + 1) → Ordinal.{v}) :
    iSum f = iSum (fun k : Fin n ↦ f k.castSucc) + f (Fin.last n) := by
  let eqv : Fin n ⊕ PUnit ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc fun _ ↦ Fin.last n
      invFun := fun i ↦ if h : i.val < n then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
      left_inv := fun s ↦ by
        cases s with
        | inl k => simp [k.isLt]
        | inr u => cases u; simp
      right_inv := fun i ↦ by
        by_cases h : i.val < n
        · simp [h]
        · have hi : i.val = n := Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp h)
          simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext hi.symm }
  let e : Fin n ⊕ₗ PUnit ≃o Fin (n + 1) :=
    sumLexOrderIsoOfEquiv eqv (fun _ _ ↦ Iff.rfl) (fun ⟨⟩ ⟨⟩ ↦ by simp) (fun k ⟨⟩ ↦ k.isLt)
  rw [iSum_eq_add_of_sumLexOrderIso e f]
  congr 1
  rw [iSum_unique, lift_uzero]
  rfl

/-- Left-peeling recurrence for `Ordinal.iSum` over `Fin (n + 1)`:
$\sum_{k < n + 1} f(k) = f(0) + \sum_{k < n} f(k + 1)$. -/
theorem iSum_fin_cons (n : ℕ) (f : Fin (n + 1) → Ordinal.{v}) :
    iSum f = f 0 + iSum (fun k : Fin n ↦ f k.succ) := by
  let eqv : PUnit ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun s ↦ by
        cases s with
        | inl u => cases u; rfl
        | inr k => simp
      right_inv := fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro k; simp }
  let e : PUnit ⊕ₗ Fin n ≃o Fin (n + 1) :=
    sumLexOrderIsoOfEquiv eqv (fun ⟨⟩ ⟨⟩ ↦ by simp) (fun _ _ ↦ Fin.succ_le_succ_iff)
      (fun ⟨⟩ k ↦ Fin.succ_pos k)
  rw [iSum_eq_add_of_sumLexOrderIso e f]
  congr 1
  rw [iSum_unique, lift_uzero]
  rfl

/-- Evaluating `Ordinal.iSum` on `Fin n` agrees with folding ordinal addition over
`List.ofFn f`. -/
theorem iSum_fin_eq_foldr_ofFn {n : ℕ} (f : Fin n → Ordinal.{v}) :
    iSum f = (List.ofFn f).foldr (· + ·) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [iSum_fin_cons, List.ofFn_succ, List.foldr_cons, ih]

/-- Any finite prefix sum $\sum_{k < n} f(k)$ is bounded by the $\mathbb{N}$-indexed sum
$\sum_{k \in \mathbb{N}} f(k)$. -/
theorem iSum_fin_le_iSum_nat (f : ℕ → Ordinal.{v}) (n : ℕ) :
    iSum (fun k : Fin n ↦ f k.val) ≤ iSum f :=
  iSum_le_iSum_of_embedding ⟨Fin.valEmbedding, Iff.rfl⟩ fun _ ↦ le_rfl

/-- An $\mathbb{N}$-indexed ordinal sum equals the supremum of its finite partial sums. -/
theorem iSum_nat_eq_iSup (f : ℕ → Ordinal.{v}) :
    iSum f = ⨆ n : ℕ, iSum (fun k : Fin n ↦ f k.val) := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro c hc
    let instWO : IsWellOrder (Σₗ n : ℕ, (f n).ToType) (· < ·) := isWellOrderSigmaLex
    rw [iSum_def] at hc
    obtain ⟨x₀, rfl⟩ := typein_surj (· < ·) hc
    induction x₀ using Lex.rec with | h x₀ =>
    obtain ⟨n₀, y₀⟩ := x₀
    let instWOn : IsWellOrder (Σₗ k : Fin (n₀ + 1), (f k.val).ToType) (· < ·) := isWellOrderSigmaLex
    let bigEmb : (Σₗ k : Fin (n₀ + 1), (f k.val).ToType) ↪o (Σₗ n : ℕ, (f n).ToType) :=
      OrderEmbedding.sigmaLexMap ⟨Fin.valEmbedding, Iff.rfl⟩ fun _ ↦ OrderEmbedding.id _
    let q₀ : Σₗ k : Fin (n₀ + 1), (f k.val).ToType := toLex ⟨Fin.last n₀, y₀⟩
    have hq₀ : bigEmb q₀ = toLex ⟨n₀, y₀⟩ := rfl
    have hpre : ∀ p : Σₗ n : ℕ, (f n).ToType, p < toLex ⟨n₀, y₀⟩ → ∃ q, bigEmb q = p := by
      intro p hp
      induction p using Lex.rec with | h p =>
      obtain ⟨n', z'⟩ := p
      have hn'_le : n' ≤ n₀ := by
        rw [Sigma.Lex.lt_def] at hp
        rcases hp with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      exact ⟨toLex ⟨⟨n', Nat.lt_succ_of_le hn'_le⟩, z'⟩, rfl⟩
    have hc_lt : typein LT.lt (toLex ⟨n₀, y₀⟩ : Σₗ n : ℕ, (f n).ToType) <
        iSum (fun k : Fin (n₀ + 1) ↦ f k.val) := by
      simpa [iSum_def] using typein_lt_type_of_initial_embedding bigEmb hq₀ hpre
    exact lt_of_lt_of_le hc_lt
      (Ordinal.le_iSup (fun n ↦ iSum (fun k : Fin n ↦ f k.val)) (n₀ + 1))
  · exact Ordinal.iSup_le (iSum_fin_le_iSum_nat f)

/-- Splitting an $\mathbb{N}$-indexed ordinal sum at index `m : ℕ`:
$\sum_{n \in \mathbb{N}} f(n) = \sum_{k < m} f(k) + \sum_{n \in \mathbb{N}} f(m + n)$. -/
theorem iSum_nat_split (f : ℕ → Ordinal.{v}) (m : ℕ) :
    iSum f = iSum (fun k : Fin m ↦ f k.val) + iSum (fun n : ℕ ↦ f (m + n)) := by
  let eqv : Fin m ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim Fin.val (m + ·)
      invFun := fun k ↦ if h : k < m then Sum.inl ⟨k, h⟩ else Sum.inr (k - m)
      left_inv := fun s ↦ by
        cases s with
        | inl k => simp [k.isLt]
        | inr n =>
          have hnot : ¬ m + n < m := Nat.not_lt.mpr (Nat.le_add_right m n)
          simp [hnot]
      right_inv := fun k ↦ by
        by_cases h : k < m
        · simp [h]
        · simp [h, Nat.add_sub_cancel' (Nat.not_lt.mp h)] }
  let e : Fin m ⊕ₗ ℕ ≃o ℕ :=
    sumLexOrderIsoOfEquiv eqv (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Nat.add_le_add_iff_left)
      (fun k n ↦ k.isLt.trans_le (Nat.le_add_right m n))
  exact iSum_eq_add_of_sumLexOrderIso e f

/-- Peeling off the initial term of an $\mathbb{N}$-indexed ordinal sum:
$\sum_{n \in \mathbb{N}} f(n) = f(0) + \sum_{n \in \mathbb{N}} f(n + 1)$. -/
theorem iSum_nat_succ (f : ℕ → Ordinal.{v}) :
    iSum f = f 0 + iSum (fun n : ℕ ↦ f (n + 1)) := by
  rw [iSum_nat_split f 1, iSum_unique, lift_uzero]
  congr 2
  ext n
  rw [Nat.add_comm 1 n]

/-- Tail sums $\sum_{k \in \mathbb{N}} f(n + k)$ are antitone in the cutoff `n : ℕ`. -/
theorem iSum_nat_tail_antitone (f : ℕ → Ordinal.{v}) {m n : ℕ} (h : m ≤ n) :
    iSum (fun k : ℕ ↦ f (n + k)) ≤ iSum (fun k : ℕ ↦ f (m + k)) := by
  let emb : ℕ ↪o ℕ :=
    ⟨⟨fun k ↦ (n - m) + k, fun _ _ hab ↦ Nat.add_left_cancel hab⟩,
      fun {_ _} ↦ Nat.add_le_add_iff_left⟩
  refine iSum_le_iSum_of_embedding emb fun k ↦ ?_
  have hadd : m + ((n - m) + k) = n + k := by omega
  change f (n + k) ≤ f (m + ((n - m) + k))
  rw [hadd]

/-- Any strictly increasing subsequence of an $\mathbb{N}$-indexed ordinal series has a sum
at most the full series sum. -/
theorem iSum_nat_le_of_strictMono {f : ℕ → Ordinal.{v}} {g : ℕ → ℕ} (hg : StrictMono g) :
    iSum (fun n : ℕ ↦ f (g n)) ≤ iSum f :=
  iSum_le_iSum_of_embedding ⟨⟨g, hg.injective⟩, hg.le_iff_le⟩ fun _ ↦ le_rfl

/-- Frequency domination for $\mathbb{N}$-indexed ordinal sums: if every summand `α n` is bounded
above by infinitely many summands `β k` (`∀ n m, ∃ k ≥ m, α n ≤ β k`), then `iSum α ≤ iSum β`. -/
theorem iSum_nat_le_iSum_nat_of_frequently_le {α β : ℕ → Ordinal.{v}}
    (h : ∀ n m : ℕ, ∃ k ≥ m, α n ≤ β k) :
    iSum α ≤ iSum β := by
  let g : ℕ → ℕ := Nat.rec (h 0 0).choose fun n prev ↦ (h (n + 1) (prev + 1)).choose
  have hg_lt : ∀ n : ℕ, g n < g (n + 1) := fun n ↦ by
    change g n < (h (n + 1) (g n + 1)).choose
    exact Nat.lt_of_succ_le (h (n + 1) (g n + 1)).choose_spec.1
  have hg_le : ∀ n : ℕ, α n ≤ β (g n) := fun n ↦ by
    cases n with
    | zero => exact (h 0 0).choose_spec.2
    | succ n => exact (h (n + 1) _).choose_spec.2
  have hg_strict : StrictMono g := strictMono_nat_of_lt_succ hg_lt
  rw [iSum_nat_eq_iSup]
  apply Ordinal.iSup_le
  intro N
  let emb : Fin N ↪o ℕ := ⟨⟨fun k ↦ g k.val, fun _ _ hab ↦ Fin.ext (hg_strict.injective hab)⟩,
    fun {_ _} ↦ hg_strict.le_iff_le⟩
  exact iSum_le_iSum_of_embedding emb fun k ↦ hg_le k.val

/-- An $\mathbb{N}$-indexed ordinal sum of terms strictly below an additively principal ordinal `P`
is at most `P`. -/
theorem iSum_nat_le_of_isPrincipal_add {P : Ordinal.{v}} (hP : IsPrincipal (· + ·) P)
    {f : ℕ → Ordinal.{v}} (hf : ∀ n : ℕ, f n < P) :
    iSum f ≤ P := by
  have hP_pos : 0 < P := lt_of_le_of_lt zero_le (hf 0)
  rw [iSum_nat_eq_iSup]
  apply Ordinal.iSup_le
  intro n
  have hlt : iSum (fun k : Fin n ↦ f k.val) < P := by
    induction n with
    | zero =>
      rw [iSum_fin_zero]
      exact hP_pos
    | succ n ih =>
      rw [iSum_fin_succ]
      exact hP ih (hf n)
  exact hlt.le

/-- If `c ≤ f n` holds for infinitely many indices `n : ℕ`, then `c * ω ≤ iSum f`. -/
theorem mul_omega0_le_iSum_nat {c : Ordinal.{v}} {f : ℕ → Ordinal.{v}}
    (h : ∀ m : ℕ, ∃ n ≥ m, c ≤ f n) :
    c * ω ≤ iSum f := by
  have hconst : iSum (fun _ : ℕ ↦ c) = c * ω := by
    rw [iSum_const, lift_uzero, type_nat_lt, lift_omega0]
  rw [← hconst]
  exact iSum_nat_le_iSum_nat_of_frequently_le fun _ m ↦ h m

end NatAndFinSums

section CountableSup

/-- For any countable set `C : Set Ordinal.{u}`, the set of all suprema `{ sSup X | X ⊆ C }`
is countable. -/
theorem countable_sSup_subsets {C : Set Ordinal.{u}} (hC : C.Countable) :
    { θ : Ordinal.{u} | ∃ X ⊆ C, θ = sSup X }.Countable := by
  -- Step 1: Bound `C` and cover every subset supremum by `0`, `sSup C`, or `sSup (C ∩ Iio c)`.
  have : Countable C := hC.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat C
  have : Small.{u} C := small_of_injective he
  have hbddC : BddAbove C := bddAbove_of_small
  let S : Set Ordinal.{u} :=
    insert 0 (insert (sSup C) (Set.range fun c : C ↦ sSup (C ∩ Set.Iio c.val)))
  have hS : S.Countable :=
    ((countable_range _).insert _).insert _
  refine hS.mono ?_
  rintro θ ⟨X, hXC, rfl⟩
  -- Step 2: Handle empty and cofinal subsets of `C`.
  by_cases hX : X = ∅
  · subst hX
    rw [sSup_empty, Ordinal.bot_eq_zero]
    exact Set.mem_insert 0 _
  · have hXne : X.Nonempty := Set.ne_empty_iff_nonempty.mp hX
    have hbddX : BddAbove X := hbddC.mono hXC
    by_cases hcof : ∀ c ∈ C, ∃ x ∈ X, c ≤ x
    · have hle : sSup C ≤ sSup X := by
        apply csSup_le'
        intro c hc
        obtain ⟨x, hx, hcx⟩ := hcof c hc
        exact hcx.trans (le_csSup hbddX hx)
      have hge : sSup X ≤ sSup C := csSup_le_csSup' hbddC hXC
      rw [le_antisymm hge hle]
      exact Set.mem_insert_of_mem 0 (Set.mem_insert (sSup C) _)
    -- Step 3: For non-cofinal nonempty `X`, match `sSup X` with `sSup (C ∩ Iio (sInf T))`.
    · push Not at hcof
      let T : Set Ordinal.{u} := { c ∈ C | ∀ x ∈ X, x < c }
      have hTne : T.Nonempty := by
        obtain ⟨c, hcC, hcx⟩ := hcof
        exact ⟨c, hcC, fun x hx ↦ hcx x hx⟩
      have hc₀ : sInf T ∈ T := csInf_mem hTne
      have hc₀C : sInf T ∈ C := hc₀.1
      have hX_sub : X ⊆ C ∩ Set.Iio (sInf T) :=
        fun x hx ↦ ⟨hXC hx, hc₀.2 x hx⟩
      have hbddInter : BddAbove (C ∩ Set.Iio (sInf T)) :=
        hbddC.mono Set.inter_subset_left
      have hle : sSup X ≤ sSup (C ∩ Set.Iio (sInf T)) :=
        csSup_le_csSup hbddInter hXne hX_sub
      have hge : sSup (C ∩ Set.Iio (sInf T)) ≤ sSup X := by
        apply csSup_le'
        rintro y ⟨hyC, hy_lt⟩
        have hy_not : y ∉ T :=
          fun hyT ↦ (not_le_of_gt hy_lt) (csInf_le (OrderBot.bddBelow T) hyT)
        have hEx : ∃ x ∈ X, y ≤ x := by
          by_contra! hno
          exact hy_not ⟨hyC, hno⟩
        obtain ⟨x, hxX, hyx⟩ := hEx
        exact hyx.trans (le_csSup hbddX hxX)
      refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨⟨sInf T, hc₀C⟩, ?_⟩)
      exact (le_antisymm hle hge).symm

end CountableSup

section SierpinskiRearrangement

private def dominantIndices (α : ℕ → Ordinal.{u}) : Set ℕ :=
  { i : ℕ | { j : ℕ | α i ≤ α j }.Finite }

private lemma finite_dominantIndices (α : ℕ → Ordinal.{u}) :
    (dominantIndices α).Finite := by
  by_cases hne : (dominantIndices α).Nonempty
  · obtain ⟨i₀, hi₀D, hi₀Eq⟩ := csInf_mem (hne.image α)
    have hsub : dominantIndices α ⊆ { j : ℕ | α i₀ ≤ α j } := fun j hjD ↦ by
      have hjmem : α j ∈ α '' dominantIndices α := ⟨j, hjD, rfl⟩
      rw [hi₀Eq]
      exact csInf_le (OrderBot.bddBelow _) hjmem
    exact hi₀D.subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

private lemma foldr_zero_add (L : List Ordinal.{u}) (μ : Ordinal.{u}) :
    L.foldr (· + ·) 0 + μ = L.foldr (· + ·) μ := by
  induction L with
  | nil => exact zero_add μ
  | cons x xs ih => rw [List.foldr_cons, List.foldr_cons, add_assoc, ih]

private lemma le_foldr_add (L : List Ordinal.{u}) (μ : Ordinal.{u}) :
    μ ≤ L.foldr (· + ·) μ := by
  induction L with
  | nil => exact le_rfl
  | cons _ xs ih => exact ih.trans le_add_self

private lemma exists_ge_le_of_notMem_dominantIndices {α : ℕ → Ordinal.{u}} {i : ℕ}
    (hi : i ∉ dominantIndices α) (m₀ m : ℕ) :
    ∃ k ≥ m, α i ≤ α (m₀ + k) := by
  have hinf : { j : ℕ | α i ≤ α j }.Infinite := hi
  obtain ⟨j, hjle, hjnot⟩ := (hinf.sdiff (Set.finite_lt_nat (m₀ + m))).nonempty
  have hjm : m₀ + m ≤ j := Nat.not_lt.mp hjnot
  refine ⟨j - m₀, by omega, ?_⟩
  have hadd : m₀ + (j - m₀) = j := by omega
  rwa [hadd]

private lemma tail_eq_of_disjoint_dominantIndices {α : ℕ → Ordinal.{u}} {m₀ : ℕ}
    (hm₀ : ∀ i ∈ dominantIndices α, i < m₀) {φ : ℕ → ℕ} (hφ : Function.Bijective φ)
    {M : ℕ} (hM : ∀ k : ℕ, M ≤ k → φ k ∉ dominantIndices α) :
    iSum (fun n : ℕ ↦ α (φ (M + n))) = iSum (fun n : ℕ ↦ α (m₀ + n)) := by
  apply le_antisymm
  · refine iSum_nat_le_iSum_nat_of_frequently_le fun n m ↦ ?_
    exact exists_ge_le_of_notMem_dominantIndices (hM (M + n) (Nat.le_add_right M n)) m₀ m
  · refine iSum_nat_le_iSum_nat_of_frequently_le fun n m ↦ ?_
    have hnot : m₀ + n ∉ dominantIndices α :=
      fun hmem ↦ Nat.not_lt.mpr (Nat.le_add_right m₀ n) (hm₀ _ hmem)
    have hinf : { j : ℕ | α (m₀ + n) ≤ α j }.Infinite := hnot
    have himg : φ '' (φ ⁻¹' { j : ℕ | α (m₀ + n) ≤ α j }) = { j : ℕ | α (m₀ + n) ≤ α j } :=
      Set.image_preimage_eq _ hφ.2
    have hpre_inf : (φ ⁻¹' { j : ℕ | α (m₀ + n) ≤ α j }).Infinite := by
      intro hfin
      exact hinf (himg ▸ hfin.image φ)
    obtain ⟨r, hr, hrnot⟩ := (hpre_inf.sdiff (Set.finite_lt_nat (M + m))).nonempty
    have hrm : M + m ≤ r := Nat.not_lt.mp hrnot
    refine ⟨r - M, by omega, ?_⟩
    have hadd : M + (r - M) = r := by omega
    rw [hadd]
    exact hr

private lemma add_eq_right_of_notMem_dominantIndices {α : ℕ → Ordinal.{u}} {m₀ : ℕ}
    {i : ℕ} (hi : i ∉ dominantIndices α) {R : Ordinal.{u}}
    (hR : iSum (fun n : ℕ ↦ α (m₀ + n)) ≤ R) :
    α i + R = R := by
  set μ₀ := iSum (fun n : ℕ ↦ α (m₀ + n))
  have hmul : α i * ω ≤ μ₀ :=
    mul_omega0_le_iSum_nat (exists_ge_le_of_notMem_dominantIndices hi m₀)
  by_cases hμ : μ₀ = 0
  · have hzero : α i * ω = 0 := le_antisymm (hmul.trans_eq hμ) zero_le
    have hα0 : α i = 0 := (mul_eq_zero.mp hzero).resolve_right omega0_ne_zero
    rw [hα0, zero_add]
  · set b := log ω μ₀
    set P := (ω : Ordinal.{u}) ^ b
    have hP_le : P ≤ μ₀ := opow_log_le_self ω hμ
    have hμ_lt : μ₀ < P * ω := by
      have h1 : μ₀ < ω ^ Order.succ b := lt_opow_succ_log_self one_lt_omega0 μ₀
      rwa [Order.succ_eq_add_one, opow_add, opow_one] at h1
    have hα_lt : α i < P := by
      by_contra! hge
      have hPmul : P * ω ≤ α i * ω := by
        simpa [iSum_const, lift_uzero, type_nat_lt, lift_omega0] using
          iSum_mono (fun _ : ℕ ↦ hge)
      exact (not_le_of_gt hμ_lt) (hPmul.trans hmul)
    exact (isPrincipal_add_omega0_opow b).add_eq_right_of_le hα_lt (hP_le.trans hR)

private lemma finite_lists_bounded_length {S : Set ℕ} (hS : S.Finite) :
    ∀ n : ℕ, { L : List ℕ | L.length ≤ n ∧ ∀ x ∈ L, x ∈ S }.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List ℕ)).subset ?_
    rintro L ⟨hlen, _⟩
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
  | n + 1 => by
    have ih := finite_lists_bounded_length hS n
    let T := (fun p : ℕ × List ℕ ↦ p.1 :: p.2) ''
      (S ×ˢ { L : List ℕ | L.length ≤ n ∧ ∀ x ∈ L, x ∈ S })
    have hT : (insert ([] : List ℕ) T).Finite := ((hS.prod ih).image _).insert []
    refine hT.subset ?_
    rintro L ⟨hlen, hmem⟩
    cases L with
    | nil => exact Set.mem_insert [] T
    | cons x xs =>
      refine Set.mem_insert_of_mem [] ⟨(x, xs), ⟨hmem x List.mem_cons_self, ?_, ?_⟩, rfl⟩
      · exact Nat.le_of_succ_le_succ hlen
      · exact fun y hy ↦ hmem y (List.mem_cons_of_mem x hy)

/-- **Sierpiński's rearrangement theorem** (1949): for any $\mathbb{N}$-indexed sequence of
ordinals $\alpha : \mathbb{N} \to \mathrm{Ordinal}$, the set of sums
$\bigl\{\sum_{n \in \mathbb{N}} \alpha_{\varphi(n)} \;\big|\;
\varphi : \mathbb{N} \to \mathbb{N} \text{ bijective}\bigr\}$ is finite. -/
theorem finite_iSum_bijective_nat (α : ℕ → Ordinal.{u}) :
    { x : Ordinal.{u} | ∃ φ : ℕ → ℕ, Function.Bijective φ ∧ x = iSum (α ∘ φ) }.Finite := by
  classical
  -- Step 1: Isolate the finite set `F` of dominant indices and the invariant tail sum `μ₀`.
  have hD : (dominantIndices α).Finite := finite_dominantIndices α
  let F : Finset ℕ := hD.toFinset
  let m₀ : ℕ := (F.sup id) + 1
  have hm₀ : ∀ i ∈ dominantIndices α, i < m₀ := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (hD.mem_toFinset.mpr hi))
  set μ₀ := iSum (fun n : ℕ ↦ α (m₀ + n))
  -- Step 2: Show non-dominant prefix terms are absorbed into the tail sum `μ₀`.
  have hfold_filter : ∀ L : List ℕ,
      (L.map α).foldr (· + ·) μ₀ =
        ((L.filter (· ∈ F)).map α).foldr (· + ·) μ₀ := by
    intro L
    induction L with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.foldr_cons, ih, List.filter_cons]
      by_cases hi : i ∈ F
      · simp only [hi, decide_true, ↓reduceIte, List.map_cons, List.foldr_cons]
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hiD : i ∉ dominantIndices α := fun h ↦ hi (hD.mem_toFinset.mpr h)
        exact add_eq_right_of_notMem_dominantIndices hiD (le_foldr_add _ μ₀)
  let Cand : Set (List ℕ) := { L : List ℕ | L.length ≤ F.card ∧ ∀ x ∈ L, x ∈ dominantIndices α }
  have hCand : Cand.Finite := finite_lists_bounded_length hD F.card
  refine (hCand.image fun L : List ℕ ↦ (L.map α).foldr (· + ·) μ₀).subset ?_
  -- Step 3: Split any bijective rearrangement past all preimages of `F` and reduce to `L₁ ∈ Cand`.
  rintro _ ⟨φ, hφ, rfl⟩
  let e : ℕ ≃ ℕ := Equiv.ofBijective φ hφ
  let M : ℕ := ((F.image e.symm).sup id) + 1
  have hM : ∀ k : ℕ, M ≤ k → φ k ∉ dominantIndices α := by
    intro k hk hmem
    have hk_mem : k ∈ F.image e.symm := by
      refine Finset.mem_image.mpr ⟨φ k, hD.mem_toFinset.mpr hmem, ?_⟩
      exact e.symm_apply_apply k
    have hle : k ≤ (F.image e.symm).sup id := Finset.le_sup (f := id) hk_mem
    omega
  have hsplit : iSum (α ∘ φ) = iSum (fun k : Fin M ↦ α (φ k.val)) + μ₀ := by
    rw [iSum_nat_split (α ∘ φ) M]
    congr 1
    exact tail_eq_of_disjoint_dominantIndices hm₀ hφ hM
  let L₀ : List ℕ := List.ofFn (fun k : Fin M ↦ φ k.val)
  have hprefix : iSum (fun k : Fin M ↦ α (φ k.val)) = (L₀.map α).foldr (· + ·) 0 := by
    rw [iSum_fin_eq_foldr_ofFn]
    congr 1
    simp [L₀, List.ofFn_eq_map]
  rw [hsplit, hprefix, foldr_zero_add, hfold_filter]
  let L₁ : List ℕ := L₀.filter (· ∈ F)
  have hnodup₀ : L₀.Nodup := by
    rw [List.nodup_ofFn]
    exact fun a b hab ↦ Fin.ext (hφ.1 hab)
  have hnodup₁ : L₁.Nodup := hnodup₀.filter _
  have hsub₁ : L₁.toFinset ⊆ F := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have hlen₁ : L₁.length ≤ F.card := by
    have hcard : L₁.toFinset.card = L₁.length := by
      rw [List.toFinset_card_of_nodup hnodup₁]
    rw [← hcard]
    exact Finset.card_le_card hsub₁
  refine ⟨L₁, ⟨hlen₁, ?_⟩, rfl⟩
  intro x hx
  exact hD.mem_toFinset.mp (of_decide_eq_true (List.mem_filter.mp hx).2)

/-- Permutation formulation of Sierpiński's rearrangement theorem: for any
$\alpha : \mathbb{N} \to \mathrm{Ordinal}$, the set `{ iSum (α ∘ φ) | φ : Equiv.Perm ℕ }`
is finite. -/
theorem finite_iSum_perm_nat (α : ℕ → Ordinal.{u}) :
    (Set.range fun φ : Equiv.Perm ℕ ↦ iSum (α ∘ φ)).Finite := by
  refine (finite_iSum_bijective_nat α).subset ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨φ, φ.bijective, rfl⟩

/-- Initial-segment `ω` formulation of Sierpiński's rearrangement theorem: for any
`S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}`, the set of bijective rearrangement sums over
`Set.Iio ω` is finite. -/
theorem finite_sumIio_omega0_bijective (S : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    { x : Ordinal.{u} |
      ∃ φ : Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u}),
        Function.Bijective φ ∧ x = sumIio ω (S ∘ φ) }.Finite := by
  let eNat : ℕ ≃ Set.Iio (ω : Ordinal.{u}) :=
    (natOrderIsoOmega0ToType.{u}.trans ToType.mk.symm).toEquiv
  have heNat_apply : ∀ n : ℕ, (eNat n).val = (n : Ordinal.{u}) := fun n ↦ by
    change (natOrderIsoOmega0ToType.{u} n).toOrd.val = (n : Ordinal.{u})
    rw [natOrderIsoOmega0ToType_apply]
    exact congrArg Subtype.val (ToType.mk.symm_apply_apply _)
  refine (finite_iSum_bijective_nat (S ∘ eNat)).subset ?_
  rintro _ ⟨φ, hφ, rfl⟩
  let ψ : ℕ → ℕ := eNat.symm ∘ φ ∘ eNat
  have hψ : Function.Bijective ψ :=
    eNat.symm.bijective.comp (hφ.comp eNat.bijective)
  refine ⟨ψ, hψ, ?_⟩
  rw [sumIio_omega0]
  refine iSum_congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply, ψ]
  rw [eNat.apply_symm_apply]
  congr 2
  exact Subtype.ext (heNat_apply n).symm

/-- Sharpness of `Function.Bijective` in `PaperLib.Ordinal.finite_iSum_bijective_nat`: for the
parity sequence `n ↦ if n % 2 = 0 then 0 else 1`, the set of injective rearrangement sums
`{ x | ∃ φ : ℕ → ℕ, Function.Injective φ ∧ x = iSum (α ∘ φ) }` is infinite. -/
theorem infinite_iSum_injective_nat_parity :
    { x : Ordinal.{u} |
      ∃ φ : ℕ → ℕ, Function.Injective φ ∧
        x = iSum ((fun n : ℕ ↦
          if n % 2 = 0 then (0 : Ordinal.{u}) else 1) ∘ φ) }.Infinite := by
  let α : ℕ → Ordinal.{u} := fun n ↦ if n % 2 = 0 then 0 else 1
  have hrange : Set.range (Nat.cast : ℕ → Ordinal.{u}) ⊆
      { x : Ordinal.{u} | ∃ φ : ℕ → ℕ, Function.Injective φ ∧ x = iSum (α ∘ φ) } := by
    rintro _ ⟨m, rfl⟩
    let φ : ℕ → ℕ := fun k ↦ if k < m then 2 * k + 1 else 2 * k
    have hφ : Function.Injective φ := by
      intro a b hab
      dsimp only [φ] at hab
      split_ifs at hab <;> omega
    refine ⟨φ, hφ, ?_⟩
    rw [iSum_nat_split (α ∘ φ) m]
    have hhead : iSum (fun k : Fin m ↦ (α ∘ φ) k.val) = (m : Ordinal.{u}) := by
      have h1 : (fun k : Fin m ↦ (α ∘ φ) k.val) = fun _ : Fin m ↦ (1 : Ordinal.{u}) := by
        ext k
        have hk : k.val < m := k.isLt
        simp [α, φ, hk]
      rw [h1, iSum_const, lift_uzero, one_mul, type_fin, lift_natCast]
    have htail : iSum (fun n : ℕ ↦ (α ∘ φ) (m + n)) = 0 := by
      rw [iSum_eq_zero_iff]
      intro n
      have hnot : ¬ m + n < m := by omega
      have heven : (2 * (m + n)) % 2 = 0 := by omega
      simp [α, φ, hnot, heven]
    rw [hhead, htail, add_zero]
  exact (Set.infinite_range_of_injective Nat.cast_injective).mono hrange

end SierpinskiRearrangement

end PaperLib.Ordinal
