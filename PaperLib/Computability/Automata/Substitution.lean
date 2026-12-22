module

public import Mathlib.Algebra.Ring.Periodic
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# Deterministic Finite Automata with Output, `k`-Automaticity, and Uniform Substitutions

This module extends `TauCeti.Computability.DFAO` and `TauCeti.Computability.AutomaticSequence` with
word-output computation and leading-zero invariance on deterministic automata with output,
`k`-automatic word maps over arbitrary finite alphabets, base-`k` digit-automatic sequences and
their equivalence with `TauCeti.IsAutomatic`, position-word evaluation in uniform tile substitutions
together with the tile appearance preorder, irreducibility, and primitivity, sequence periodicity
and dyadic period-halving, and unary eventual periodicity with base-`k` repunits.

## Main declarations

* `TauCeti.DFAO.compute`: word map `w ↦ M.output (M.eval w)` computed by `M : TauCeti.DFAO α σ Δ`,
  with `TauCeti.DFAO.accepts_toDFA_eq_setOf_compute`, functoriality, and leading-zero invariance
  (`TauCeti.DFAO.evalFrom_replicate_append_of_step_eq`,
  `TauCeti.DFAO.eval_replicate_append_of_step_start_eq`,
  `TauCeti.DFAO.compute_replicate_append_of_step_start_eq`).
* `TauCeti.IsKAutomaticWordMap`: `k`-automaticity of `f : List α → Δ` (`Nat.card α = k`).
* `TauCeti.IsKAutomaticSeq`, `TauCeti.isKAutomaticSeq_iff_isAutomatic`: base-`k` digit-automaticity
  of `s : ℕ → Δ` via `TauCeti.DFAO ℕ Q Δ` on `Nat.digits k n` (`2 ≤ k`) and its equivalence with
  `TauCeti.IsAutomatic k s`.
* `TauCeti.supertileTileAt`, `TauCeti.TileAppearsIn`, `TauCeti.IsIrreducibleSubOn`,
  `TauCeti.IsPrimitiveSubOn`: uniform tile substitutions bridged to `TauCeti.DFAO.evalFrom`, tile
  appearance preorder, star-hub irreducibility (`TauCeti.IsIrreducibleSubOn.of_starHub`), and
  self-appearing tile primitivity (`TauCeti.IsPrimitiveSubOn.of_isIrreducibleSubOn_of_sub_eq`).
* `Function.IsPeriodicSeq`, `Function.IsEventuallyPeriodicSeq`, `Function.IsNonperiodicSeq`:
  sequence periodicity predicates (with `Function.IsEventuallyPeriodicSeq.isAutomatic`), injective
  post-composition invariance, and dyadic period-halving (`Function.period_halving_of_double_eq`,
  `Function.exists_odd_period_of_double_eq_of_isPeriodicSeq`).
* `TauCeti.DFAO.isEventuallyPeriodicSeq_compute_replicate`, `Nat.baseRepunit`,
  `Nat.digits_baseRepunit`, `TauCeti.exists_not_isKAutomaticWordMap`,
  `TauCeti.exists_not_isKAutomaticSeq`, `TauCeti.exists_not_isAutomatic`: unary eventual periodicity
  of finite-state automata, base-`k` repunits, and non-automatic word maps and sequences.

## References

* Zhi-Xiong Wen, Wen Wu, Jie-Meng Zhang, *On the regular sum-free sets*, arXiv:1405.6493 (2014)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace TauCeti

/-! ### Word computation and idempotent-prefix invariance on `TauCeti.DFAO` -/

namespace DFAO

section Compute

variable {α σ Δ : Type*} (M : DFAO α σ Δ)

/-- The output `M.output (M.eval w)` computed by `M` on an input word `w : List α`. -/
def compute (w : List α) : Δ := M.output (M.eval w)

/-- Unfolded definition of `TauCeti.DFAO.compute` as `M.output (M.eval w)`. -/
theorem compute_def (w : List α) : M.compute w = M.output (M.eval w) := rfl

/-- Evaluating `TauCeti.DFAO.compute` on `[]` returns `M.output M.start`. -/
@[simp, grind =]
theorem compute_nil : M.compute [] = M.output M.start := by rw [compute_def, eval_nil]

/-- Evaluating `TauCeti.DFAO.compute` on `[a]` returns `M.output (M.step M.start a)`. -/
@[simp, grind =]
theorem compute_singleton (a : α) : M.compute [a] = M.output (M.step M.start a) := by
  rw [compute_def, eval_singleton]

/-- The language accepted by `M.toDFA S` is `{w | M.compute w ∈ S}`. -/
@[simp, grind =]
theorem accepts_toDFA_eq_setOf_compute (S : Set Δ) :
    (M.toDFA S).accepts = {w : List α | M.compute w ∈ S} :=
  Set.ext fun _ ↦ M.mem_accepts_toDFA

/-- Post-composing the output of `M` with `g : Δ → Δ'` composes `TauCeti.DFAO.compute` with `g`. -/
@[simp, grind =]
theorem compute_mapOutput {Δ' : Type*} (g : Δ → Δ') (w : List α) :
    (M.mapOutput g).compute w = g (M.compute w) := by simp [compute_def]

/-- Changing inputs along `h : α' → α` maps `compute` on `w` to `M.compute (w.map h)`. -/
@[simp, grind =]
theorem compute_comap {α' : Type*} (h : α' → α) (w : List α') :
    (M.comap h).compute w = M.compute (w.map h) := by simp [compute_def]

/-- Relabelling states along an equivalence `e : σ ≃ σ'` preserves `TauCeti.DFAO.compute`. -/
@[simp, grind =]
theorem compute_reindex {σ' : Type*} (e : σ ≃ σ') (w : List α) :
    (reindex e M).compute w = M.compute w := by
  rw [compute_def, output_eval_reindex, ← compute_def]

/-- If `M.step q a₀ = q`, reading `List.replicate k a₀` from `q` leaves `M` in state `q`. -/
theorem evalFrom_replicate_of_step_eq {q : σ} {a₀ : α} (h : M.step q a₀ = q) (k : ℕ) :
    M.evalFrom q (List.replicate k a₀) = q := by
  induction k with
  | zero => exact M.evalFrom_nil q
  | succ k ih => rw [List.replicate_succ, evalFrom_cons, h, ih]

/-- If `M.step q a₀ = q`, prepending `k` copies of `a₀` to `w` preserves `M.evalFrom q`. -/
theorem evalFrom_replicate_append_of_step_eq {q : σ} {a₀ : α} (h : M.step q a₀ = q) (k : ℕ)
    (w : List α) : M.evalFrom q (List.replicate k a₀ ++ w) = M.evalFrom q w := by
  rw [evalFrom_append, M.evalFrom_replicate_of_step_eq h]

/-- Leading-zero invariance on pure prefixes when `M.step M.start a₀ = M.start`. -/
theorem eval_replicate_of_step_start_eq {a₀ : α} (h : M.step M.start a₀ = M.start) (k : ℕ) :
    M.eval (List.replicate k a₀) = M.start := by
  rw [eval_eq_evalFrom]; exact M.evalFrom_replicate_of_step_eq h k

/-- Leading-zero state invariance: when `M.step M.start a₀ = M.start`, prepending `k` copies of
`a₀` to `w` preserves `M.eval`. -/
theorem eval_replicate_append_of_step_start_eq {a₀ : α} (h : M.step M.start a₀ = M.start) (k : ℕ)
    (w : List α) : M.eval (List.replicate k a₀ ++ w) = M.eval w := by
  rw [eval_eq_evalFrom, M.evalFrom_replicate_append_of_step_eq h, ← eval_eq_evalFrom]

/-- Leading-zero output invariance: when `M.step M.start a₀ = M.start`, prepending `k` copies of
`a₀` to `w` preserves `M.compute`. -/
theorem compute_replicate_append_of_step_start_eq {a₀ : α} (h : M.step M.start a₀ = M.start)
    (k : ℕ) (w : List α) : M.compute (List.replicate k a₀ ++ w) = M.compute w := by
  rw [compute_def, M.eval_replicate_append_of_step_start_eq h, ← compute_def]

end Compute

end DFAO

/-! ### `k`-automatic word maps and base-`k` digit-automatic sequences -/

section AutomaticWordMapAndSeq

variable {α α' σ Δ Δ' : Type*}

/-- A word map `f : List α → Δ` is `k`-automatic (`TauCeti.IsKAutomaticWordMap`) if `α` is finite
with `Nat.card α = k` and some finite-state `TauCeti.DFAO α Q Δ` computes `f` on every word. -/
def IsKAutomaticWordMap (k : ℕ) (f : List α → Δ) : Prop :=
  Finite α ∧ Nat.card α = k ∧
    ∃ (Q : Type) (_ : Finite Q) (M : DFAO α Q Δ), ∀ w : List α, M.compute w = f w

/-- Unfolded definition of `TauCeti.IsKAutomaticWordMap`. -/
theorem isKAutomaticWordMap_def (k : ℕ) (f : List α → Δ) :
    IsKAutomaticWordMap k f = (Finite α ∧ Nat.card α = k ∧
      ∃ (Q : Type) (_ : Finite Q) (M : DFAO α Q Δ), ∀ w : List α, M.compute w = f w) := rfl

/-- Characterization of `TauCeti.IsKAutomaticWordMap`. -/
@[simp, grind =]
theorem isKAutomaticWordMap_iff {k : ℕ} {f : List α → Δ} :
    IsKAutomaticWordMap k f ↔ Finite α ∧ Nat.card α = k ∧
      ∃ (Q : Type) (_ : Finite Q) (M : DFAO α Q Δ), ∀ w : List α, M.compute w = f w := Iff.rfl

/-- Constructor for `TauCeti.IsKAutomaticWordMap` from a finite-state `TauCeti.DFAO` in any
universe. -/
theorem IsKAutomaticWordMap.of_dfao [Finite α] {k : ℕ} {f : List α → Δ}
    (hcard : Nat.card α = k) [Finite σ] (M : DFAO α σ Δ) (hM : ∀ w : List α, M.compute w = f w) :
    IsKAutomaticWordMap k f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  exact ⟨‹Finite α›, hcard, Fin n, inferInstance, DFAO.reindex e M, fun w ↦ by simp [hM w]⟩

/-- Constructor for `TauCeti.IsKAutomaticWordMap` when `α` carries `[Fintype α]` of card `k`. -/
theorem IsKAutomaticWordMap.of_fintype_dfao [Fintype α] {k : ℕ} {f : List α → Δ}
    (hcard : Fintype.card α = k) [Finite σ] (M : DFAO α σ Δ)
    (hM : ∀ w : List α, M.compute w = f w) : IsKAutomaticWordMap k f :=
  IsKAutomaticWordMap.of_dfao (Nat.card_eq_fintype_card.trans hcard) M hM

/-- Post-composing a `k`-automatic word map with `g : Δ → Δ'` preserves `IsKAutomaticWordMap`. -/
theorem IsKAutomaticWordMap.mapOutput {k : ℕ} {f : List α → Δ} (hf : IsKAutomaticWordMap k f)
    (g : Δ → Δ') : IsKAutomaticWordMap k (g ∘ f) := by
  rcases hf with ⟨hfin, hcard, Q, hQ, M, hM⟩
  exact ⟨hfin, hcard, Q, hQ, M.mapOutput g, fun w ↦ by simp [hM w]⟩

/-- Transporting the input alphabet across `e : α' ≃ α` preserves `IsKAutomaticWordMap`. -/
theorem IsKAutomaticWordMap.comap_equiv {k : ℕ} {f : List α → Δ} (hf : IsKAutomaticWordMap k f)
    (e : α' ≃ α) : IsKAutomaticWordMap k (fun w ↦ f (w.map e)) := by
  rcases hf with ⟨hfin, hcard, Q, hQ, M, hM⟩
  exact ⟨@Finite.of_equiv α' α hfin e.symm, (Nat.card_congr e).trans hcard, Q, hQ, M.comap e,
    fun w ↦ by simp [hM]⟩

/-- Non-vacuity witness: on any nonempty finite `α` and `Nontrivial` `Δ`, there exists a
non-constant `|α|`-automatic word map `f : List α → Δ`. -/
theorem exists_isKAutomaticWordMap_nonconstant [Finite α] [Nonempty α] [Nontrivial Δ] :
    ∃ f : List α → Δ, IsKAutomaticWordMap (Nat.card α) f ∧ ∃ w₁ w₂ : List α, f w₁ ≠ f w₂ := by
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Δ
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let M : DFAO α Bool Δ := ⟨fun b _ ↦ !b, false, fun b ↦ cond b y₁ y₀⟩
  refine ⟨M.compute, IsKAutomaticWordMap.of_dfao rfl M (fun _ ↦ rfl), [], [a₀], ?_⟩
  simpa [M] using hy

/-- Non-tautology witness: when `Nat.card α ≠ k`, no word map `f : List α → Δ` is `k`-automatic. -/
theorem not_isKAutomaticWordMap_of_natCard_ne {k : ℕ} (hk : Nat.card α ≠ k) (f : List α → Δ) :
    ¬ IsKAutomaticWordMap k f := fun h ↦ hk h.2.1

/-- A sequence `s : ℕ → Δ` is base-`k` digit-automatic (`TauCeti.IsKAutomaticSeq`) if `2 ≤ k` and
some finite-state `M : TauCeti.DFAO ℕ Q Δ` computes `s n` on `Nat.digits k n` for every `n : ℕ`. -/
def IsKAutomaticSeq (k : ℕ) (s : ℕ → Δ) : Prop :=
  2 ≤ k ∧ ∃ (Q : Type) (_ : Finite Q) (M : DFAO ℕ Q Δ), ∀ n : ℕ, M.compute (Nat.digits k n) = s n

/-- Unfolded definition of `TauCeti.IsKAutomaticSeq`. -/
theorem isKAutomaticSeq_def (k : ℕ) (s : ℕ → Δ) :
    IsKAutomaticSeq k s = (2 ≤ k ∧
      ∃ (Q : Type) (_ : Finite Q) (M : DFAO ℕ Q Δ), ∀ n : ℕ, M.compute (Nat.digits k n) = s n) :=
  rfl

/-- Characterization of `TauCeti.IsKAutomaticSeq`. -/
@[simp, grind =]
theorem isKAutomaticSeq_iff {k : ℕ} {s : ℕ → Δ} :
    IsKAutomaticSeq k s ↔ 2 ≤ k ∧
      ∃ (Q : Type) (_ : Finite Q) (M : DFAO ℕ Q Δ), ∀ n : ℕ, M.compute (Nat.digits k n) = s n :=
  Iff.rfl

/-- Constructor for `TauCeti.IsKAutomaticSeq` from a finite-state `TauCeti.DFAO` in any universe. -/
theorem IsKAutomaticSeq.of_dfao {k : ℕ} {s : ℕ → Δ} (hk : 2 ≤ k) [Finite σ] (M : DFAO ℕ σ Δ)
    (hM : ∀ n : ℕ, M.compute (Nat.digits k n) = s n) : IsKAutomaticSeq k s := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  exact ⟨hk, Fin m, inferInstance, DFAO.reindex e M, fun n ↦ by simp [hM n]⟩

/-- Post-composing `s : ℕ → Δ` with `g : Δ → Δ'` preserves `TauCeti.IsKAutomaticSeq`. -/
theorem IsKAutomaticSeq.mapOutput {k : ℕ} {s : ℕ → Δ} (hs : IsKAutomaticSeq k s) (g : Δ → Δ') :
    IsKAutomaticSeq k (g ∘ s) := by
  rcases hs with ⟨hk, Q, hQ, M, hM⟩
  exact ⟨hk, Q, hQ, M.mapOutput g, fun n ↦ by simp [hM n]⟩

/-- Equivalence between base-`k` digit-automaticity (`TauCeti.IsKAutomaticSeq`) over `ℕ` and
canonical radix `k`-automaticity (`TauCeti.IsAutomatic`) over `Fin k` for every base `k ≥ 2`. -/
theorem isKAutomaticSeq_iff_isAutomatic {k : ℕ} [NeZero k] (hk : 2 ≤ k) (s : ℕ → Δ) :
    IsKAutomaticSeq k s ↔ IsAutomatic k s := by
  constructor
  · rintro ⟨-, Q, hQ, M, hM⟩
    convert (M.comap Fin.val).isAutomatic with n
    rw [DFAO.comap_output, DFAO.eval_comap, Nat.map_val_map_ofNat_digits hk, ← DFAO.compute_def,
      hM n]
  · intro hs
    obtain ⟨Q, _, M, hM⟩ := isAutomatic_iff.mp hs
    refine ⟨hk, Q, inferInstance, M.comap (Fin.ofNat k), fun n ↦ ?_⟩
    rw [DFAO.compute_comap, DFAO.compute_def, ← hM n]

/-- Non-vacuity witness: for every `k ≥ 2` and `Nontrivial` `Δ`, there exists a non-constant
base-`k` digit-automatic sequence `s : ℕ → Δ`. -/
theorem exists_isKAutomaticSeq_nonconstant {k : ℕ} (hk : 2 ≤ k) [Nontrivial Δ] :
    ∃ s : ℕ → Δ, IsKAutomaticSeq k s ∧ ∃ n₁ n₂ : ℕ, s n₁ ≠ s n₂ := by
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Δ
  let M : DFAO ℕ Bool Δ := ⟨fun b _ ↦ !b, false, fun b ↦ cond b y₁ y₀⟩
  refine ⟨fun n ↦ M.compute (Nat.digits k n), IsKAutomaticSeq.of_dfao hk M (fun _ ↦ rfl), 0, 1, ?_⟩
  have h1 : Nat.digits k 1 = [1] := Nat.digits_of_lt k 1 one_ne_zero hk
  simpa [M, h1] using hy

/-- Non-tautology witness: when `k < 2`, no sequence `s : ℕ → Δ` satisfies `IsKAutomaticSeq k s`. -/
theorem not_isKAutomaticSeq_of_lt_two {k : ℕ} (hk : k < 2) (s : ℕ → Δ) :
    ¬ IsKAutomaticSeq k s := fun h ↦ Nat.not_le_of_gt hk h.1

end AutomaticWordMapAndSeq

/-! ### Uniform tile substitutions, appearance preorder, irreducibility, and primitivity -/

section UniformSubstitutions

variable {Pos Tile : Type*}

/-- The tile (`TauCeti.supertileTileAt`) at position word `w : List Pos` inside the `|w|`-supertile
of `t : Tile` under a uniform substitution rule `sub : Pos → Tile → Tile`. -/
def supertileTileAt (sub : Pos → Tile → Tile) (w : List Pos) (t : Tile) : Tile :=
  w.foldl (fun cur d ↦ sub d cur) t

/-- Unfolded definition of `TauCeti.supertileTileAt`. -/
theorem supertileTileAt_def (sub : Pos → Tile → Tile) (w : List Pos) (t : Tile) :
    supertileTileAt sub w t = w.foldl (fun cur d ↦ sub d cur) t := rfl

/-- At the empty position word `[]`, `TauCeti.supertileTileAt` returns `t`. -/
@[simp, grind =]
theorem supertileTileAt_nil (sub : Pos → Tile → Tile) (t : Tile) :
    supertileTileAt sub [] t = t := rfl

/-- Evaluating `TauCeti.supertileTileAt` at `d :: w` applies `sub d` first and then evaluates
at `w`. -/
@[simp, grind =]
theorem supertileTileAt_cons (sub : Pos → Tile → Tile) (d : Pos) (w : List Pos) (t : Tile) :
    supertileTileAt sub (d :: w) t = supertileTileAt sub w (sub d t) := rfl

/-- Evaluating `w₁ ++ w₂` in a supertile equals evaluating `w₂` from `supertileTileAt sub w₁ t`. -/
@[simp, grind =]
theorem supertileTileAt_append (sub : Pos → Tile → Tile) (w₁ w₂ : List Pos) (t : Tile) :
    supertileTileAt sub (w₁ ++ w₂) t = supertileTileAt sub w₂ (supertileTileAt sub w₁ t) := by
  simp [supertileTileAt_def]

/-- At a single position `[d]`, `TauCeti.supertileTileAt` returns `sub d t`. -/
@[grind =]
theorem supertileTileAt_singleton (sub : Pos → Tile → Tile) (d : Pos) (t : Tile) :
    supertileTileAt sub [d] t = sub d t := rfl

/-- Extended word evaluation (`TauCeti.DFAO.evalFrom`) of the substitution `TauCeti.DFAO` with
transition `(cur, d) ↦ sub d cur` from `t` on `w` equals `TauCeti.supertileTileAt sub w t`. -/
@[simp]
theorem evalFrom_dfao_mk_sub (sub : Pos → Tile → Tile) (w : List Pos) (q t : Tile) :
    (DFAO.mk (fun cur d ↦ sub d cur) q id).evalFrom t w = supertileTileAt sub w t := by
  induction w generalizing t with
  | nil => simp
  | cons d w ih => simp [ih]

/-- Bridge expressing `TauCeti.supertileTileAt` via `TauCeti.DFAO.evalFrom`. -/
theorem supertileTileAt_eq_evalFrom_dfao_mk (sub : Pos → Tile → Tile) (w : List Pos) (t : Tile) :
    supertileTileAt sub w t = (DFAO.mk (fun cur d ↦ sub d cur) t id).evalFrom t w :=
  (evalFrom_dfao_mk_sub sub w t t).symm

/-- If `sub d₀ t₀ = t₀`, then the tile at `List.replicate k d₀` in the `k`-supertile of `t₀` is
`t₀` for every `k : ℕ`. -/
theorem supertileTileAt_replicate_of_sub_eq {sub : Pos → Tile → Tile} {d₀ : Pos} {t₀ : Tile}
    (h : sub d₀ t₀ = t₀) (k : ℕ) : supertileTileAt sub (List.replicate k d₀) t₀ = t₀ := by
  rw [supertileTileAt_eq_evalFrom_dfao_mk]
  exact (DFAO.mk (fun cur d ↦ sub d cur) t₀ id).evalFrom_replicate_of_step_eq h k

/-- Evaluating the constant-target substitution `(fun _ _ ↦ t₀)` from `t₀` returns `t₀`. -/
@[simp, grind =]
theorem supertileTileAt_const (w : List Pos) (t₀ : Tile) :
    supertileTileAt (fun _ _ ↦ t₀) w t₀ = t₀ := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Tile appearance relation (`TauCeti.TileAppearsIn`) under `sub : Pos → Tile → Tile`, holding when
`t'` occurs at some position word `w : List Pos` in the `|w|`-supertile of `t`. -/
def TileAppearsIn (sub : Pos → Tile → Tile) (t t' : Tile) : Prop :=
  ∃ w : List Pos, supertileTileAt sub w t = t'

/-- Unfolded definition of `TauCeti.TileAppearsIn`. -/
theorem tileAppearsIn_def (sub : Pos → Tile → Tile) (t t' : Tile) :
    TileAppearsIn sub t t' = (∃ w : List Pos, supertileTileAt sub w t = t') := rfl

/-- Characterization of `TauCeti.TileAppearsIn`. -/
@[simp, grind =]
theorem tileAppearsIn_iff {sub : Pos → Tile → Tile} {t t' : Tile} :
    TileAppearsIn sub t t' ↔ ∃ w : List Pos, supertileTileAt sub w t = t' := Iff.rfl

/-- Reflexivity of `TauCeti.TileAppearsIn`: every tile appears in its `0`-supertile at `[]`. -/
@[refl]
theorem TileAppearsIn.refl (sub : Pos → Tile → Tile) (t : Tile) : TileAppearsIn sub t t :=
  ⟨[], rfl⟩

/-- Transitivity of `TauCeti.TileAppearsIn` by concatenating witnessing position words. -/
@[trans]
theorem TileAppearsIn.trans {sub : Pos → Tile → Tile} {t₁ t₂ t₃ : Tile}
    (h₁₂ : TileAppearsIn sub t₁ t₂) (h₂₃ : TileAppearsIn sub t₂ t₃) :
    TileAppearsIn sub t₁ t₃ := by
  rcases h₁₂ with ⟨w₁, rfl⟩
  rcases h₂₃ with ⟨w₂, rfl⟩
  exact ⟨w₁ ++ w₂, supertileTileAt_append sub w₁ w₂ t₁⟩

/-- Single-step tile appearance: if `sub d t = t'`, then `TileAppearsIn sub t t'`. -/
theorem TileAppearsIn.of_sub_eq {sub : Pos → Tile → Tile} {t t' : Tile} (d : Pos)
    (h : sub d t = t') : TileAppearsIn sub t t' := ⟨[d], h⟩

/-- Every immediate sub-tile `sub d t` appears in the `1`-supertile of `t`. -/
theorem tileAppearsIn_sub (sub : Pos → Tile → Tile) (d : Pos) (t : Tile) :
    TileAppearsIn sub t (sub d t) := ⟨[d], rfl⟩

/-- Fixed-length supertile characterization of `TauCeti.TileAppearsIn`. -/
theorem tileAppearsIn_iff_exists_length (sub : Pos → Tile → Tile) (t t' : Tile) :
    TileAppearsIn sub t t' ↔
      ∃ k : ℕ, ∃ w : List Pos, w.length = k ∧ supertileTileAt sub w t = t' :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w.length, w, rfl, hw⟩, fun ⟨_, w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- Non-vacuity witness for `TauCeti.TileAppearsIn` on distinct tiles `t ≠ t'`. -/
theorem exists_ne_tileAppearsIn [Nonempty Pos] [Nontrivial Tile] :
    ∃ (sub : Pos → Tile → Tile) (t t' : Tile), t ≠ t' ∧ TileAppearsIn sub t t' := by
  obtain ⟨d₀⟩ := ‹Nonempty Pos›
  obtain ⟨t₁, t₂, hne⟩ := exists_pair_ne Tile
  exact ⟨fun _ _ ↦ t₂, t₁, t₂, hne, [d₀], rfl⟩

/-- Non-tautology witness for `TauCeti.TileAppearsIn`: there exist `sub`, `d`, and `t, t'` with
`sub d t' ≠ t'` and `¬ TileAppearsIn sub t t'`. -/
theorem exists_not_tileAppearsIn [Nonempty Pos] [Nontrivial Tile] :
    ∃ (sub : Pos → Tile → Tile) (d : Pos) (t t' : Tile),
      sub d t' ≠ t' ∧ ¬ TileAppearsIn sub t t' := by
  obtain ⟨d₀⟩ := ‹Nonempty Pos›
  obtain ⟨t₀, t₁, hne⟩ := exists_pair_ne Tile
  exact ⟨fun _ _ ↦ t₀, d₀, t₀, t₁, hne, fun ⟨w, hw⟩ ↦
    hne ((supertileTileAt_const w t₀).symm.trans hw)⟩

/-- A uniform substitution rule `sub : Pos → Tile → Tile` is irreducible on `S : Set Tile`
(`TauCeti.IsIrreducibleSubOn`) if `TileAppearsIn sub t t'` holds for all `t, t' ∈ S`. -/
def IsIrreducibleSubOn (sub : Pos → Tile → Tile) (S : Set Tile) : Prop :=
  ∀ t ∈ S, ∀ t' ∈ S, TileAppearsIn sub t t'

/-- Unfolded definition of `TauCeti.IsIrreducibleSubOn`. -/
theorem isIrreducibleSubOn_def (sub : Pos → Tile → Tile) (S : Set Tile) :
    IsIrreducibleSubOn sub S = (∀ t ∈ S, ∀ t' ∈ S, TileAppearsIn sub t t') := rfl

/-- Characterization of `TauCeti.IsIrreducibleSubOn`. -/
@[simp, grind =]
theorem isIrreducibleSubOn_iff {sub : Pos → Tile → Tile} {S : Set Tile} :
    IsIrreducibleSubOn sub S ↔ ∀ t ∈ S, ∀ t' ∈ S, TileAppearsIn sub t t' := Iff.rfl

/-- Star-hub criterion for irreducibility: if some hub tile `t₀ : Tile` reaches and is reached from
every `t ∈ S` under `TauCeti.TileAppearsIn`, then `sub` is irreducible on `S`. -/
theorem IsIrreducibleSubOn.of_starHub {sub : Pos → Tile → Tile} {S : Set Tile} {t₀ : Tile}
    (h_to : ∀ t ∈ S, TileAppearsIn sub t t₀) (h_from : ∀ t ∈ S, TileAppearsIn sub t₀ t) :
    IsIrreducibleSubOn sub S :=
  fun t ht t' ht' ↦ (h_to t ht).trans (h_from t' ht')

/-- Bundled-conjunction form of `TauCeti.IsIrreducibleSubOn.of_starHub`. -/
theorem IsIrreducibleSubOn.of_starHub_and {sub : Pos → Tile → Tile} {S : Set Tile} {t₀ : Tile}
    (h : ∀ t ∈ S, TileAppearsIn sub t t₀ ∧ TileAppearsIn sub t₀ t) : IsIrreducibleSubOn sub S :=
  IsIrreducibleSubOn.of_starHub (fun t ht ↦ (h t ht).1) (fun t ht ↦ (h t ht).2)

/-- A uniform substitution rule `sub : Pos → Tile → Tile` is primitive on `S : Set Tile`
(`TauCeti.IsPrimitiveSubOn`) if there exists a uniform level `K : ℕ` such that for all `t, t' ∈ S`,
`t'` appears in the `K`-supertile of `t`. -/
def IsPrimitiveSubOn (sub : Pos → Tile → Tile) (S : Set Tile) : Prop :=
  ∃ K : ℕ, ∀ t ∈ S, ∀ t' ∈ S, ∃ w : List Pos, w.length = K ∧ supertileTileAt sub w t = t'

/-- Unfolded definition of `TauCeti.IsPrimitiveSubOn`. -/
theorem isPrimitiveSubOn_def (sub : Pos → Tile → Tile) (S : Set Tile) :
    IsPrimitiveSubOn sub S =
      (∃ K : ℕ, ∀ t ∈ S, ∀ t' ∈ S, ∃ w : List Pos, w.length = K ∧ supertileTileAt sub w t = t') :=
  rfl

/-- Characterization of `TauCeti.IsPrimitiveSubOn`. -/
@[simp, grind =]
theorem isPrimitiveSubOn_iff {sub : Pos → Tile → Tile} {S : Set Tile} :
    IsPrimitiveSubOn sub S ↔
      ∃ K : ℕ, ∀ t ∈ S, ∀ t' ∈ S, ∃ w : List Pos, w.length = K ∧ supertileTileAt sub w t = t' :=
  Iff.rfl

/-- Primitivity (`TauCeti.IsPrimitiveSubOn`) on `S` implies irreducibility
(`TauCeti.IsIrreducibleSubOn`) on `S`. -/
theorem IsPrimitiveSubOn.isIrreducibleSubOn {sub : Pos → Tile → Tile} {S : Set Tile}
    (h : IsPrimitiveSubOn sub S) : IsIrreducibleSubOn sub S := by
  rcases h with ⟨K, hK⟩
  exact fun t ht t' ht' ↦ let ⟨w, _, hw⟩ := hK t ht t' ht'; ⟨w, hw⟩

/-- Fixed-point / self-appearing tile primitivity theorem: if `S : Set Tile` is finite, `sub` is
irreducible on `S`, and there exist `t₀ ∈ S` and `d₀ : Pos` with `sub d₀ t₀ = t₀`, then `sub` is
primitive on `S`. -/
theorem IsPrimitiveSubOn.of_isIrreducibleSubOn_of_sub_eq {sub : Pos → Tile → Tile} {S : Set Tile}
    (hS : S.Finite) (hirr : IsIrreducibleSubOn sub S) {t₀ : Tile} (ht₀ : t₀ ∈ S) {d₀ : Pos}
    (hd₀ : sub d₀ t₀ = t₀) : IsPrimitiveSubOn sub S := by
  classical
  let wTo : Tile → List Pos := fun t ↦ if h : t ∈ S then (hirr t h t₀ ht₀).choose else []
  let wFrom : Tile → List Pos := fun t ↦ if h : t ∈ S then (hirr t₀ ht₀ t h).choose else []
  have hwTo : ∀ t ∈ S, supertileTileAt sub (wTo t) t = t₀ := fun t ht ↦ by
    simp only [wTo, ht, ↓reduceDIte]; exact (hirr t ht t₀ ht₀).choose_spec
  have hwFrom : ∀ t ∈ S, supertileTileAt sub (wFrom t) t₀ = t := fun t ht ↦ by
    simp only [wFrom, ht, ↓reduceDIte]; exact (hirr t₀ ht₀ t ht).choose_spec
  let m : ℕ := hS.toFinset.sup (fun t ↦ (wTo t).length)
  let n : ℕ := hS.toFinset.sup (fun t ↦ (wFrom t).length)
  refine ⟨m + n, fun t ht t' ht' ↦ ?_⟩
  have hm : (wTo t).length ≤ m :=
    Finset.le_sup (f := fun x ↦ (wTo x).length) (hS.mem_toFinset.mpr ht)
  have hn : (wFrom t').length ≤ n :=
    Finset.le_sup (f := fun x ↦ (wFrom x).length) (hS.mem_toFinset.mpr ht')
  let pad := List.replicate ((m - (wTo t).length) + (n - (wFrom t').length)) d₀
  refine ⟨wTo t ++ pad ++ wFrom t', ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, pad]; omega
  · rw [supertileTileAt_append, supertileTileAt_append, hwTo t ht,
      supertileTileAt_replicate_of_sub_eq hd₀, hwFrom t' ht']

/-- Non-vacuity witness for `TauCeti.IsPrimitiveSubOn` on `Nontrivial` `Pos` and `Tile`. -/
theorem exists_nontrivial_isPrimitiveSubOn [Nontrivial Pos] [Nontrivial Tile] :
    ∃ (sub : Pos → Tile → Tile) (S : Set Tile),
      S.Nontrivial ∧ (∃ d : Pos, ∃ t₁ ∈ S, ∃ t₂ ∈ S, sub d t₁ ≠ sub d t₂) ∧
        IsPrimitiveSubOn sub S := by
  classical
  obtain ⟨d₀, d₁, hd⟩ := exists_pair_ne Pos
  obtain ⟨t₀, t₁, ht⟩ := exists_pair_ne Tile
  let sub : Pos → Tile → Tile := fun d t ↦ if d = d₀ then t else if t = t₀ then t₁ else t₀
  refine ⟨sub, {t₀, t₁}, ⟨t₀, by simp, t₁, by simp, ht⟩,
    ⟨d₀, t₀, by simp, t₁, by simp, by simp [sub, ht]⟩, 1, fun t ht_mem t' ht'_mem ↦ ?_⟩
  rcases ht_mem with rfl | rfl <;> rcases ht'_mem with rfl | rfl
  · exact ⟨[d₀], rfl, by simp [sub]⟩
  · exact ⟨[d₁], rfl, by simp [sub, hd.symm]⟩
  · exact ⟨[d₁], rfl, by simp [sub, hd.symm, ht.symm]⟩
  · exact ⟨[d₀], rfl, by simp [sub]⟩

/-- Non-vacuity witness for `TauCeti.IsIrreducibleSubOn` on `Nontrivial` `Pos` and `Tile`. -/
theorem exists_nontrivial_isIrreducibleSubOn [Nontrivial Pos] [Nontrivial Tile] :
    ∃ (sub : Pos → Tile → Tile) (S : Set Tile),
      S.Nontrivial ∧ (∃ d : Pos, ∃ t₁ ∈ S, ∃ t₂ ∈ S, sub d t₁ ≠ sub d t₂) ∧
        IsIrreducibleSubOn sub S := by
  obtain ⟨sub, S, hS, hdep, hprim⟩ :=
    exists_nontrivial_isPrimitiveSubOn (Pos := Pos) (Tile := Tile)
  exact ⟨sub, S, hS, hdep, hprim.isIrreducibleSubOn⟩

/-- Non-tautology witness for `TauCeti.IsIrreducibleSubOn` on nonempty `Pos` and `Nontrivial`
`Tile`. -/
theorem exists_not_isIrreducibleSubOn [Nonempty Pos] [Nontrivial Tile] :
    ∃ (sub : Pos → Tile → Tile) (S : Set Tile),
      S.Nontrivial ∧ (∃ d : Pos, ∃ t ∈ S, sub d t ≠ t) ∧ ¬ IsIrreducibleSubOn sub S := by
  obtain ⟨d₀⟩ := ‹Nonempty Pos›
  obtain ⟨t₀, t₁, hne⟩ := exists_pair_ne Tile
  refine ⟨fun _ _ ↦ t₀, {t₀, t₁}, ⟨t₀, by simp, t₁, by simp, hne⟩, ⟨d₀, t₁, by simp, hne⟩,
    fun hirr ↦ ?_⟩
  rcases hirr t₀ (by simp) t₁ (by simp) with ⟨w, hw⟩
  exact hne ((supertileTileAt_const w t₀).symm.trans hw)

/-- Separation witness: the period-`2` swap on `{t₀, t₁}` (`t₀ ≠ t₁`) is irreducible yet not
primitive. -/
theorem exists_isIrreducibleSubOn_and_not_isPrimitiveSubOn [Nonempty Pos] [Nontrivial Tile] :
    ∃ (sub : Pos → Tile → Tile) (S : Set Tile),
      S.Nontrivial ∧ IsIrreducibleSubOn sub S ∧ ¬ IsPrimitiveSubOn sub S := by
  classical
  obtain ⟨d₀⟩ := ‹Nonempty Pos›
  obtain ⟨t₀, t₁, ht⟩ := exists_pair_ne Tile
  let sub : Pos → Tile → Tile := fun _ t ↦ if t = t₀ then t₁ else t₀
  have hpar : ∀ w : List Pos,
      supertileTileAt sub w t₀ = (if w.length % 2 = 0 then t₀ else t₁) ∧
        supertileTileAt sub w t₁ = (if w.length % 2 = 0 then t₁ else t₀) := fun w ↦ by
    induction w with
    | nil => simp
    | cons _ w ih =>
      simp only [supertileTileAt_cons, sub, ↓reduceIte, ht.symm, ih.1, ih.2, List.length_cons]
      by_cases hmod : w.length % 2 = 0
      · have hmod1 : (w.length + 1) % 2 ≠ 0 := by omega
        simp [hmod, hmod1]
      · have hmod1 : (w.length + 1) % 2 = 0 := by omega
        simp [hmod, hmod1]
  have hirr : IsIrreducibleSubOn sub {t₀, t₁} := by
    refine IsIrreducibleSubOn.of_starHub (t₀ := t₀) (fun t hmem ↦ ?_) (fun t hmem ↦ ?_)
    · rcases hmem with rfl | rfl
      · exact ⟨[], rfl⟩
      · exact ⟨[d₀], by simp [sub, ht.symm]⟩
    · rcases hmem with rfl | rfl
      · exact ⟨[], rfl⟩
      · exact ⟨[d₀], by simp [sub]⟩
  refine ⟨sub, {t₀, t₁}, ⟨t₀, by simp, t₁, by simp, ht⟩, hirr, fun ⟨K, hK⟩ ↦ ?_⟩
  rcases hK t₀ (by simp) t₀ (by simp) with ⟨w₀, hlen₀, hw₀⟩
  rcases hK t₀ (by simp) t₁ (by simp) with ⟨w₁, hlen₁, hw₁⟩
  rw [(hpar w₀).1, hlen₀] at hw₀; rw [(hpar w₁).1, hlen₁] at hw₁
  exact ht (hw₀.symm.trans hw₁)

end UniformSubstitutions

end TauCeti

/-! ### Sequence periodicity, eventual periodicity, and dyadic period-halving -/

namespace Function

section SequencePeriodicity

variable {α β : Type*}

/-- A sequence `s : ℕ → α` is periodic (`Function.IsPeriodicSeq`) if it admits a positive period
`m > 0` satisfying `Function.Periodic s m` (`∀ n : ℕ, s (n + m) = s n`). -/
def IsPeriodicSeq (s : ℕ → α) : Prop := ∃ m > 0, Periodic s m

/-- Unfolded definition of `Function.IsPeriodicSeq`. -/
theorem isPeriodicSeq_def (s : ℕ → α) : IsPeriodicSeq s = (∃ m > 0, Periodic s m) := rfl

/-- Unfolded characterization of `Function.IsPeriodicSeq`. -/
@[simp, grind =]
theorem isPeriodicSeq_iff {s : ℕ → α} : IsPeriodicSeq s ↔ ∃ m > 0, Periodic s m := Iff.rfl

/-- Pointwise shift characterization of `Function.IsPeriodicSeq`. -/
theorem isPeriodicSeq_iff_forall {s : ℕ → α} :
    IsPeriodicSeq s ↔ ∃ m > 0, ∀ n : ℕ, s (n + m) = s n := Iff.rfl

/-- Every constant sequence `fun _ : ℕ ↦ c` is periodic with period `1`. -/
theorem isPeriodicSeq_const (c : α) : IsPeriodicSeq (fun _ : ℕ ↦ c) :=
  ⟨1, Nat.one_pos, fun _ ↦ rfl⟩

/-- A sequence `s : ℕ → α` is eventually periodic (`Function.IsEventuallyPeriodicSeq`) if there
exist `N : ℕ` and `m > 0` such that `s (n + m) = s n` for all `n ≥ N`. -/
def IsEventuallyPeriodicSeq (s : ℕ → α) : Prop := ∃ N : ℕ, ∃ m > 0, ∀ n ≥ N, s (n + m) = s n

/-- Unfolded definition of `Function.IsEventuallyPeriodicSeq`. -/
theorem isEventuallyPeriodicSeq_def (s : ℕ → α) :
    IsEventuallyPeriodicSeq s = (∃ N : ℕ, ∃ m > 0, ∀ n ≥ N, s (n + m) = s n) := rfl

/-- Unfolded characterization of `Function.IsEventuallyPeriodicSeq`. -/
@[simp, grind =]
theorem isEventuallyPeriodicSeq_iff {s : ℕ → α} :
    IsEventuallyPeriodicSeq s ↔ ∃ N : ℕ, ∃ m > 0, ∀ n ≥ N, s (n + m) = s n := Iff.rfl

/-- Every eventually periodic sequence is `k`-automatic (`TauCeti.IsAutomatic`) in every nonzero
base `k`. -/
theorem IsEventuallyPeriodicSeq.isAutomatic {k : ℕ} [NeZero k] {s : ℕ → α}
    (hs : IsEventuallyPeriodicSeq s) : TauCeti.IsAutomatic k s :=
  let ⟨_, _, hm, hper⟩ := hs; TauCeti.isAutomatic_of_eventually_periodic hm hper

/-- A sequence `s : ℕ → α` is nonperiodic (`Function.IsNonperiodicSeq`) if `¬ IsPeriodicSeq s`. -/
def IsNonperiodicSeq (s : ℕ → α) : Prop := ¬ IsPeriodicSeq s

/-- Unfolded definition of `Function.IsNonperiodicSeq`. -/
theorem isNonperiodicSeq_def (s : ℕ → α) : IsNonperiodicSeq s = ¬ IsPeriodicSeq s := rfl

/-- Unfolded characterization of `Function.IsNonperiodicSeq`. -/
@[simp, grind =]
theorem isNonperiodicSeq_iff {s : ℕ → α} : IsNonperiodicSeq s ↔ ¬ IsPeriodicSeq s := Iff.rfl

/-- Negated characterization of `Function.IsPeriodicSeq`. -/
theorem not_isPeriodicSeq_iff {s : ℕ → α} :
    ¬ IsPeriodicSeq s ↔ ∀ m > 0, ∃ n : ℕ, s (n + m) ≠ s n := by simp [Periodic]

/-- Pointwise characterization of `Function.IsNonperiodicSeq`. -/
theorem isNonperiodicSeq_iff_forall {s : ℕ → α} :
    IsNonperiodicSeq s ↔ ∀ m > 0, ∃ n : ℕ, s (n + m) ≠ s n := not_isPeriodicSeq_iff

/-- Negated characterization of `Function.IsEventuallyPeriodicSeq`. -/
theorem not_isEventuallyPeriodicSeq_iff {s : ℕ → α} :
    ¬ IsEventuallyPeriodicSeq s ↔ ∀ N : ℕ, ∀ m > 0, ∃ n ≥ N, s (n + m) ≠ s n := by
  simp [isEventuallyPeriodicSeq_iff]

/-- Tail-multiple periodicity (complementing `Function.Periodic.nat_mul` on global periods): if
`s (n + m) = s n` holds for all `n ≥ N`, then `s (n + k * m) = s n` for all `k : ℕ` and `n ≥ N`. -/
theorem add_mul_eventually_period_eq {s : ℕ → α} {N m : ℕ} (hm : ∀ n ≥ N, s (n + m) = s n)
    (k : ℕ) {n : ℕ} (hn : n ≥ N) : s (n + k * m) = s n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_step : n + (k + 1) * m = (n + k * m) + m := by rw [Nat.succ_mul, ← Nat.add_assoc]
    rw [h_step, hm (n + k * m) (Nat.le_add_right_of_le hn), ih]

/-- Every periodic sequence is eventually periodic (with preperiod `N = 0`). -/
theorem IsPeriodicSeq.isEventuallyPeriodicSeq {s : ℕ → α} (h : IsPeriodicSeq s) :
    IsEventuallyPeriodicSeq s := let ⟨m, hm, hper⟩ := h; ⟨0, m, hm, fun n _ ↦ hper n⟩

/-- Any sequence that is not eventually periodic is nonperiodic. -/
theorem IsNonperiodicSeq.of_not_isEventuallyPeriodicSeq {s : ℕ → α}
    (h : ¬ IsEventuallyPeriodicSeq s) : IsNonperiodicSeq s :=
  fun hper ↦ h hper.isEventuallyPeriodicSeq

/-- Post-composition with `g : α → β` preserves `Function.IsPeriodicSeq`. -/
theorem IsPeriodicSeq.comp {s : ℕ → α} (h : IsPeriodicSeq s) (g : α → β) :
    IsPeriodicSeq (g ∘ s) := let ⟨m, hm, hper⟩ := h; ⟨m, hm, hper.comp g⟩

/-- Post-composition with `g : α → β` preserves `Function.IsEventuallyPeriodicSeq`. -/
theorem IsEventuallyPeriodicSeq.comp {s : ℕ → α} (h : IsEventuallyPeriodicSeq s) (g : α → β) :
    IsEventuallyPeriodicSeq (g ∘ s) :=
  let ⟨N, m, hm, hper⟩ := h; ⟨N, m, hm, fun n hn ↦ congrArg g (hper n hn)⟩

/-- If `g : α → β` is injective and `g ∘ s` is periodic, then `s` is periodic. -/
theorem IsPeriodicSeq.of_comp_injective {s : ℕ → α} {g : α → β} (hg : Injective g)
    (h : IsPeriodicSeq (g ∘ s)) : IsPeriodicSeq s :=
  let ⟨m, hm, hper⟩ := h; ⟨m, hm, fun n ↦ hg (hper n)⟩

/-- Invariance of `Function.IsPeriodicSeq` under injective post-composition. -/
theorem IsPeriodicSeq.comp_injective_iff {s : ℕ → α} {g : α → β} (hg : Injective g) :
    IsPeriodicSeq (g ∘ s) ↔ IsPeriodicSeq s :=
  ⟨IsPeriodicSeq.of_comp_injective hg, fun h ↦ h.comp g⟩

/-- If `g : α → β` is injective and `g ∘ s` is eventually periodic, then `s` is eventually
periodic. -/
theorem IsEventuallyPeriodicSeq.of_comp_injective {s : ℕ → α} {g : α → β} (hg : Injective g)
    (h : IsEventuallyPeriodicSeq (g ∘ s)) : IsEventuallyPeriodicSeq s :=
  let ⟨N, m, hm, hper⟩ := h; ⟨N, m, hm, fun n hn ↦ hg (hper n hn)⟩

/-- Invariance of `Function.IsEventuallyPeriodicSeq` under injective post-composition. -/
theorem IsEventuallyPeriodicSeq.comp_injective_iff {s : ℕ → α} {g : α → β} (hg : Injective g) :
    IsEventuallyPeriodicSeq (g ∘ s) ↔ IsEventuallyPeriodicSeq s :=
  ⟨IsEventuallyPeriodicSeq.of_comp_injective hg, fun h ↦ h.comp g⟩

/-- Invariance of `Function.IsNonperiodicSeq` under injective post-composition. -/
theorem IsNonperiodicSeq.comp_injective_iff {s : ℕ → α} {g : α → β} (hg : Injective g) :
    IsNonperiodicSeq (g ∘ s) ↔ IsNonperiodicSeq s :=
  not_congr (IsPeriodicSeq.comp_injective_iff hg)

/-- Dyadic period-halving: if `f (2 * n) = f n` for all `n : ℕ` and `2 * m` is a period of `f`,
then `m` is also a period of `f`. -/
theorem period_halving_of_double_eq {f : ℕ → α} {m : ℕ} (h_double : ∀ n : ℕ, f (2 * n) = f n)
    (h_period : ∀ n : ℕ, f (n + 2 * m) = f n) (n : ℕ) : f (n + m) = f n := by
  calc
    f (n + m) = f (2 * (n + m)) := (h_double (n + m)).symm
    _ = f (2 * n + 2 * m) := by rw [Nat.mul_add]
    _ = f (2 * n) := h_period (2 * n)
    _ = f n := h_double n

/-- Odd-period reduction: if `f (2 * n) = f n` for all `n : ℕ` and `f` is periodic, then `f`
admits an odd positive period `m > 0`. -/
theorem exists_odd_period_of_double_eq_of_isPeriodicSeq {f : ℕ → α}
    (h_double : ∀ n : ℕ, f (2 * n) = f n) (h_per : IsPeriodicSeq f) :
    ∃ m > 0, Odd m ∧ ∀ n : ℕ, f (n + m) = f n := by
  rcases h_per with ⟨m, hm, hperiod⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · have hk_per : Periodic f k := fun n ↦
        period_halving_of_double_eq h_double (fun x ↦ by simpa [Nat.two_mul] using hperiod x) n
      exact ih k (by omega) (by omega) hk_per
    · exact ⟨m, hm, hodd, hperiod⟩

/-- Non-vacuity witness: on any `Nontrivial` `α`, there exists a non-constant periodic sequence. -/
theorem exists_isPeriodicSeq_nonconstant [Nontrivial α] :
    ∃ s : ℕ → α, IsPeriodicSeq s ∧ ∃ n₁ n₂ : ℕ, s n₁ ≠ s n₂ := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne α
  refine ⟨fun n ↦ if n % 2 = 0 then x₀ else x₁, ⟨2, two_pos, fun n ↦ ?_⟩, 0, 1, by simpa using hne⟩
  simp [Nat.add_mod_right]

/-- Non-tautology witness for `Function.IsNonperiodicSeq` on any `Nontrivial` `α`. -/
theorem exists_not_isNonperiodicSeq [Nontrivial α] : ∃ s : ℕ → α, ¬ IsNonperiodicSeq s := by
  obtain ⟨s, hs, -⟩ := exists_isPeriodicSeq_nonconstant (α := α); exact ⟨s, not_not.mpr hs⟩

/-- Separation witness: `IsEventuallyPeriodicSeq` and `IsNonperiodicSeq` are jointly satisfiable on
any `Nontrivial` `α`. -/
theorem exists_isEventuallyPeriodicSeq_and_isNonperiodicSeq [Nontrivial α] :
    ∃ s : ℕ → α, IsEventuallyPeriodicSeq s ∧ IsNonperiodicSeq s := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne α
  refine ⟨fun n ↦ if n = 0 then x₀ else x₁, ⟨1, 1, Nat.one_pos, fun n hn ↦ ?_⟩, ?_⟩
  · have hn0 : n ≠ 0 := by omega
    simp [hn0]
  · rw [isNonperiodicSeq_iff_forall]; intro m hm
    have hm0 : m ≠ 0 := by omega
    exact ⟨0, by simpa [hm0] using hne.symm⟩

/-- Square-indicator separation witness on any `Nontrivial` `α`: there exists a nonperiodic
sequence `s : ℕ → α` that is not eventually periodic. -/
theorem exists_isNonperiodicSeq_and_not_isEventuallyPeriodicSeq [Nontrivial α] :
    ∃ s : ℕ → α, IsNonperiodicSeq s ∧ ¬ IsEventuallyPeriodicSeq s := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne α
  let isSq : ℕ → Prop := fun n ↦ ∃ r : ℕ, r * r = n
  have hnot_ep : ¬ IsEventuallyPeriodicSeq (fun n ↦ if isSq n then x₁ else x₀) := by
    rw [not_isEventuallyPeriodicSeq_iff]
    intro N m hm
    let k : ℕ := N + m
    have hk_sq : isSq (k * k) := ⟨k, rfl⟩
    have hnot_sq : ¬ isSq (k * k + m) := by
      rintro ⟨r, hr⟩
      rcases le_or_gt r k with hle | hgt
      · have hmul : r * r ≤ k * k := Nat.mul_le_mul hle hle
        omega
      · have hmul : (k + 1) * (k + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
        have hexp : (k + 1) * (k + 1) = k * k + k + k + 1 := by ring
        omega
    have hk_le_sq : k ≤ k * k := by simpa using Nat.mul_le_mul_left k (by omega : 1 ≤ k)
    exact ⟨k * k, by omega, by simpa [hk_sq, hnot_sq] using hne⟩
  exact ⟨_, IsNonperiodicSeq.of_not_isEventuallyPeriodicSeq hnot_ep, hnot_ep⟩

/-- Non-vacuity witness for `Function.IsNonperiodicSeq` on any `Nontrivial` `α`. -/
theorem exists_isNonperiodicSeq [Nontrivial α] : ∃ s : ℕ → α, IsNonperiodicSeq s := by
  obtain ⟨s, hs, -⟩ := exists_isNonperiodicSeq_and_not_isEventuallyPeriodicSeq (α := α)
  exact ⟨s, hs⟩

end SequencePeriodicity

end Function

/-! ### Base-`k` repunits, unary eventual periodicity, and non-automatic witnesses -/

namespace Nat

/-- The base-`k` repunit `R_k(m) = ∑_{i=0}^{m-1} k^i`, defined recursively by
`baseRepunit k 0 = 0` and `baseRepunit k (m + 1) = 1 + k * baseRepunit k m`. -/
def baseRepunit (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + k * baseRepunit k m

/-- Unfolded step characterization of `Nat.baseRepunit`. -/
theorem baseRepunit_def (k m : ℕ) :
    baseRepunit k m = match m with | 0 => 0 | m + 1 => 1 + k * baseRepunit k m := by
  cases m <;> rfl

/-- The `0`-digit base-`k` repunit is `0`. -/
@[simp, grind =]
theorem baseRepunit_zero (k : ℕ) : baseRepunit k 0 = 0 := rfl

/-- Step recurrence `baseRepunit k (m + 1) = 1 + k * baseRepunit k m`. -/
@[simp, grind =]
theorem baseRepunit_succ (k m : ℕ) : baseRepunit k (m + 1) = 1 + k * baseRepunit k m := rfl

/-- For `k ≥ 2` and `m : ℕ`, the base-`k` digit expansion of `Nat.baseRepunit k m` is
`List.replicate m 1`. -/
theorem digits_baseRepunit {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Nat.digits k (baseRepunit k m) = List.replicate m 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [baseRepunit_succ, Nat.digits_add k (by omega) 1 (baseRepunit k m) (by omega)
      (Or.inl Nat.one_ne_zero), ih, List.replicate_succ]

end Nat

namespace TauCeti

section UnaryPeriodicityAndNonAutomatic

variable {α σ Δ : Type*}

/-- For any finite-state `TauCeti.DFAO` `M` and `a₀ : α`, the unary state sequence
`n ↦ M.eval (List.replicate n a₀)` is eventually periodic (`Function.IsEventuallyPeriodicSeq`). -/
theorem DFAO.isEventuallyPeriodicSeq_eval_replicate [Finite σ] (M : DFAO α σ Δ) (a₀ : α) :
    Function.IsEventuallyPeriodicSeq (fun n ↦ M.eval (List.replicate n a₀)) := by
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ M.eval (List.replicate n a₀))
  have hord : ∃ N m : ℕ, 0 < m ∧
      M.eval (List.replicate (N + m) a₀) = M.eval (List.replicate N a₀) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j - i, by omega, by rw [Nat.add_sub_of_le hlt.le]; exact heq.symm⟩
    · exact ⟨j, i - j, by omega, by rwa [Nat.add_sub_of_le hgt.le]⟩
  rcases hord with ⟨N, m, hm, hNm⟩
  have hshift : ∀ d : ℕ,
      M.eval (List.replicate (N + d + m) a₀) = M.eval (List.replicate (N + d) a₀) := fun d ↦ by
    induction d with
    | zero => simpa using hNm
    | succ d ih =>
      have h1 : N + (d + 1) + m = (N + d + m) + 1 := by omega
      have h2 : N + (d + 1) = (N + d) + 1 := by omega
      rw [h1, h2, List.replicate_succ', List.replicate_succ', DFAO.eval_append_singleton,
        DFAO.eval_append_singleton, ih]
  refine ⟨N, m, hm, fun n hn ↦ ?_⟩
  simpa [Nat.add_sub_of_le hn] using hshift (n - N)

/-- For any finite-state `TauCeti.DFAO` `M` and `a₀ : α`, the unary output sequence
`n ↦ M.compute (List.replicate n a₀)` is eventually periodic. -/
theorem DFAO.isEventuallyPeriodicSeq_compute_replicate [Finite σ] (M : DFAO α σ Δ) (a₀ : α) :
    Function.IsEventuallyPeriodicSeq (fun n ↦ M.compute (List.replicate n a₀)) :=
  (M.isEventuallyPeriodicSeq_eval_replicate a₀).comp M.output

/-- If `f : List α → Δ` is `k`-automatic (`TauCeti.IsKAutomaticWordMap`), then for every `a₀ : α`
the unary sequence `n ↦ f (List.replicate n a₀)` is eventually periodic. -/
theorem IsKAutomaticWordMap.isEventuallyPeriodicSeq_replicate {k : ℕ} {f : List α → Δ}
    (hf : IsKAutomaticWordMap k f) (a₀ : α) :
    Function.IsEventuallyPeriodicSeq (fun n ↦ f (List.replicate n a₀)) := by
  rcases hf with ⟨-, -, Q, hQ, M, hM⟩
  have hEq : (fun n ↦ f (List.replicate n a₀)) = fun n ↦ M.compute (List.replicate n a₀) :=
    funext fun n ↦ (hM (List.replicate n a₀)).symm
  rw [hEq]; exact M.isEventuallyPeriodicSeq_compute_replicate a₀

/-- Active-domain non-automatic word-map witness: on any nonempty `α` and `Nontrivial` `Δ`, there
exists `f : List α → Δ` that is not `|α|`-automatic. -/
theorem exists_not_isKAutomaticWordMap [Nonempty α] [Nontrivial Δ] :
    ∃ f : List α → Δ, ¬ IsKAutomaticWordMap (Nat.card α) f := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨g, -, hg⟩ := Function.exists_isNonperiodicSeq_and_not_isEventuallyPeriodicSeq (α := Δ)
  exact ⟨fun w ↦ g w.length, fun hf ↦ hg (by simpa using hf.isEventuallyPeriodicSeq_replicate a₀)⟩

/-- Active-domain non-automatic word-map witness on `Fin k` for `k > 0` and `Nontrivial` `Δ`. -/
theorem exists_not_isKAutomaticWordMap_fin {k : ℕ} (hk : 0 < k) [Nontrivial Δ] :
    ∃ f : List (Fin k) → Δ, ¬ IsKAutomaticWordMap k f := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  simpa [Nat.card_fin] using exists_not_isKAutomaticWordMap (α := Fin k) (Δ := Δ)

/-- If `s : ℕ → Δ` is base-`k` digit-automatic (`TauCeti.IsKAutomaticSeq`), then
`m ↦ s (Nat.baseRepunit k m)` is eventually periodic. -/
theorem IsKAutomaticSeq.isEventuallyPeriodicSeq_comp_baseRepunit {k : ℕ} {s : ℕ → Δ}
    (hs : IsKAutomaticSeq k s) :
    Function.IsEventuallyPeriodicSeq (fun m ↦ s (Nat.baseRepunit k m)) := by
  rcases hs with ⟨hk, Q, hQ, M, hM⟩
  have hEq : (fun m ↦ s (Nat.baseRepunit k m)) = fun m ↦ M.compute (List.replicate m 1) :=
    funext fun m ↦ by rw [← hM (Nat.baseRepunit k m), Nat.digits_baseRepunit hk m]
  rw [hEq]; exact M.isEventuallyPeriodicSeq_compute_replicate 1

/-- If `s : ℕ → Δ` is `k`-automatic (`TauCeti.IsAutomatic`) for `2 ≤ k`, then
`m ↦ s (Nat.baseRepunit k m)` is eventually periodic. -/
theorem IsAutomatic.isEventuallyPeriodicSeq_comp_baseRepunit {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {s : ℕ → Δ} (hs : IsAutomatic k s) :
    Function.IsEventuallyPeriodicSeq (fun m ↦ s (Nat.baseRepunit k m)) :=
  ((isKAutomaticSeq_iff_isAutomatic hk s).mpr hs).isEventuallyPeriodicSeq_comp_baseRepunit

/-- For any `Nontrivial` `Δ` and any `k : ℕ`, there exists `s : ℕ → Δ` that is not base-`k`
digit-automatic (`TauCeti.IsKAutomaticSeq`). -/
theorem exists_not_isKAutomaticSeq [Nontrivial Δ] (k : ℕ) :
    ∃ s : ℕ → Δ, ¬ IsKAutomaticSeq k s := by
  obtain ⟨g, -, hg⟩ := Function.exists_isNonperiodicSeq_and_not_isEventuallyPeriodicSeq (α := Δ)
  refine ⟨fun n ↦ g (Nat.digits k n).length, fun hs ↦ hg ?_⟩
  have hk : 2 ≤ k := hs.1
  have hEq : g = fun m ↦ g (Nat.digits k (Nat.baseRepunit k m)).length :=
    funext fun m ↦ by simp [Nat.digits_baseRepunit hk m]
  rw [hEq]; exact hs.isEventuallyPeriodicSeq_comp_baseRepunit

/-- For any nonzero base `k` (`[NeZero k]`) and `Nontrivial` `Δ`, there exists `s : ℕ → Δ` that is
not `k`-automatic (`TauCeti.IsAutomatic k s`). -/
theorem exists_not_isAutomatic (k : ℕ) [NeZero k] [Nontrivial Δ] :
    ∃ s : ℕ → Δ, ¬ IsAutomatic k s := by
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by have := NeZero.ne k; omega
  · obtain ⟨g, -, hg⟩ := Function.exists_isNonperiodicSeq_and_not_isEventuallyPeriodicSeq (α := Δ)
    refine ⟨g, fun hs ↦ hg ?_⟩
    obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff.mp hs
    have hEq : g = fun n ↦ M.compute (List.replicate n (Fin.ofNat 1 1)) :=
      funext fun n ↦ by simp [hM n, Nat.digits_one, List.map_replicate, DFAO.compute_def]
    rw [hEq]; exact M.isEventuallyPeriodicSeq_compute_replicate (Fin.ofNat 1 1)
  · obtain ⟨s, hs⟩ := exists_not_isKAutomaticSeq (Δ := Δ) k
    exact ⟨s, fun ha ↦ hs ((isKAutomaticSeq_iff_isAutomatic hk s).mpr ha)⟩

end UnaryPeriodicityAndNonAutomatic

end TauCeti
