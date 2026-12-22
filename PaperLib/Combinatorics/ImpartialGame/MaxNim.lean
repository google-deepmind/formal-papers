module

public import PaperLib.Combinatorics.ImpartialGame.Grundy

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Maximum Nim, Levine's Theorem, and Half-Pile Maximum Nim

This module develops the combinatorial game theory of **Maximum Nim** (`Digraph.maxNim f`) on `ℕ`,
parametrized by a move-bound rule function `f : ℕ → ℕ` in which a legal move from a heap of size
`x` removes `u` tokens satisfying `1 ≤ u ≤ min (f x) x` (landing at `x - u`), together with
**Levine's Theorem** for sublinear rule functions and the complete `2`-adic Grundy classification
of **Half-Pile Maximum Nim** (`Digraph.maxNimHalf`, where `f x = x / 2`):

1. **Maximum Nim game digraph (`Digraph.maxNim`)**:
   - Definition `Digraph.maxNim` on `ℕ`, unfolding `Digraph.maxNim_def`, and `@[simp, grind =]`
     adjacency characterization `Digraph.maxNim_adj_iff`.
   - Reverse-move well-foundedness `Digraph.maxNim_wellFounded_flip` via `id` potential, and
     out-local finiteness `Digraph.maxNim_isOutLocallyFinite` via `Set.Iio x`.
   - Interval option characterization `Digraph.maxNim_adj_iff_sub_le` and terminal-position
     characterization `Digraph.maxNim_isSink_iff` under `∀ x, f x ≤ x`.
2. **Levine's Theorem for sublinear rule functions**:
   - Under `f 0 = 0` and `f (m - 1) ≤ f m ≤ f (m - 1) + 1` for all `m ≥ 1`:
     - rule self-bound `Digraph.maxNim_rule_le_self` (`f x ≤ x`);
     - base value `Digraph.grundy_maxNim_zero` (`g 0 = 0`);
     - upper bound `Digraph.grundy_maxNim_le` (`g x ≤ f x`);
     - plateau recurrence `Digraph.grundy_maxNim_eq_of_eq` (`g x = g (x - f x - 1)` whenever
       `x ≥ 1` and `f x = f (x - 1)`);
     - jump evaluation `Digraph.grundy_maxNim_eq_of_lt` (`g x = f x` whenever `x ≥ 1` and
       `f (x - 1) < f x`).
3. **Half-Pile Maximum Nim (`Digraph.maxNimHalf`)**:
   - Definition `Digraph.maxNimHalf` for `f x = x / 2`, with `Digraph.maxNimHalf_def` and
     `@[simp, grind =]` characterization `Digraph.maxNimHalf_adj_iff`.
   - Even-heap evaluation `Digraph.grundy_maxNimHalf_two_mul`, odd-heap evaluation
     `Digraph.grundy_maxNimHalf_two_pow_mul_sub_one`, and complete `2`-adic equivalence
     `Digraph.grundy_maxNimHalf_eq_iff`.
   - Concrete Grundy, disjunctive-sum P/N-position, and sublinearity-sharpness witnesses in
     `Digraph.maxNimHalf_witness`.

## Main declarations

- `Digraph.maxNim`, `Digraph.maxNim_def`, `Digraph.maxNim_adj_iff`,
  `Digraph.maxNim_wellFounded_flip`, `Digraph.maxNim_isOutLocallyFinite`,
  `Digraph.maxNim_adj_iff_sub_le`, `Digraph.maxNim_isSink_iff`
- `Digraph.maxNim_rule_le_self`, `Digraph.grundy_maxNim_zero`, `Digraph.grundy_maxNim_le`,
  `Digraph.grundy_maxNim_eq_of_eq`, `Digraph.grundy_maxNim_eq_of_lt`
- `Digraph.maxNimHalf`, `Digraph.maxNimHalf_def`, `Digraph.maxNimHalf_adj_iff`,
  `Digraph.grundy_maxNimHalf_two_mul`, `Digraph.grundy_maxNimHalf_two_pow_mul_sub_one`,
  `Digraph.grundy_maxNimHalf_eq_iff`, `Digraph.maxNimHalf_witness`

## References

* Ryohei Miyadera, Shoei Takahashi, Aoi Murakami, Akito Tsujii, Hikaru Manabe, *Impartial and
  Partizan Restricted Chocolate Bar Games*, arXiv:2308.06694 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Function Set

namespace Digraph

section MaxNimDigraph

/-- The **Maximum Nim** game digraph on `ℕ` parametrized by a rule function `f : ℕ → ℕ`: from a
heap of size `x`, a legal move removes `u` tokens with `1 ≤ u ≤ min (f x) x`, reaching `x - u`. -/
def maxNim (f : ℕ → ℕ) : Digraph ℕ where
  Adj x y := ∃ u : ℕ, 1 ≤ u ∧ u ≤ f x ∧ u ≤ x ∧ y = x - u

/-- Definitional unfolding of `Digraph.maxNim`. -/
lemma maxNim_def (f : ℕ → ℕ) :
    maxNim f = ⟨fun x y ↦ ∃ u : ℕ, 1 ≤ u ∧ u ≤ f x ∧ u ≤ x ∧ y = x - u⟩ := rfl

/-- Adjacency in `Digraph.maxNim f`: `(maxNim f).Adj x y` holds if and only if `y = x - u` for
some `1 ≤ u` with `u ≤ f x` and `u ≤ x`. -/
@[simp, grind =]
theorem maxNim_adj_iff {f : ℕ → ℕ} {x y : ℕ} :
    (maxNim f).Adj x y ↔ ∃ u : ℕ, 1 ≤ u ∧ u ≤ f x ∧ u ≤ x ∧ y = x - u := .rfl

/-- Every Maximum Nim digraph `maxNim f` has well-founded reverse adjacency since each move strictly
decreases the heap size `id : ℕ → ℕ`. -/
theorem maxNim_wellFounded_flip (f : ℕ → ℕ) : WellFounded (flip (maxNim f).Adj) :=
  wellFounded_flip_of_measure (f := id) fun h ↦ by
    rcases h with ⟨u, hu1, _, hux, rfl⟩
    dsimp
    omega

/-- Every Maximum Nim digraph `maxNim f` is out-locally finite since every option of `x` lies in
`Set.Iio x`. -/
theorem maxNim_isOutLocallyFinite (f : ℕ → ℕ) : (maxNim f).IsOutLocallyFinite :=
  fun x ↦ (Set.finite_lt_nat x).subset fun y hy ↦ by
    rcases hy with ⟨u, hu1, _, hux, rfl⟩
    exact Nat.sub_lt (by omega) hu1

/-- When `∀ x, f x ≤ x`, legal moves in `maxNim f` from `x` reach precisely the interval
`[x - f x, x)`. -/
theorem maxNim_adj_iff_sub_le {f : ℕ → ℕ} (hle : ∀ x, f x ≤ x) {x y : ℕ} :
    (maxNim f).Adj x y ↔ x - f x ≤ y ∧ y < x := by
  have hfx := hle x
  constructor
  · rintro ⟨u, hu1, huf, hux, rfl⟩
    omega
  · rintro ⟨hsub, hyx⟩
    exact ⟨x - y, by omega, by omega, by omega, by omega⟩

/-- When `∀ x, f x ≤ x`, a heap `x` is a sink (terminal position) of `maxNim f` if and only if
`f x = 0`. -/
theorem maxNim_isSink_iff {f : ℕ → ℕ} (hle : ∀ x, f x ≤ x) {x : ℕ} :
    (maxNim f).IsSink x ↔ f x = 0 := by
  have hfx := hle x
  rw [isSink_iff]
  simp only [maxNim_adj_iff_sub_le hle]
  constructor
  · intro hs
    by_contra hne
    exact hs (x - 1) ⟨by omega, by omega⟩
  · intro hf0 y ⟨hsub, hyx⟩
    omega

end MaxNimDigraph

section LevinesTheorem

/-- Any sublinear rule function `f : ℕ → ℕ` satisfying `f 0 = 0` and
`f (m - 1) ≤ f m ≤ f (m - 1) + 1` for all `m ≥ 1` satisfies `f x ≤ x` for all `x : ℕ`. -/
theorem maxNim_rule_le_self {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1) (x : ℕ) : f x ≤ x := by
  induction x with
  | zero => exact hf0.le
  | succ m ih =>
    have hstep := (hf (m + 1) (Nat.succ_pos m)).2
    rw [Nat.add_sub_cancel] at hstep
    omega

/-- At heap size `0`, the Grundy value of `maxNim f` vanishes whenever `f 0 = 0`. -/
theorem grundy_maxNim_zero (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    (maxNim f).grundy (maxNim_wellFounded_flip f) (maxNim_isOutLocallyFinite f) 0 = 0 := by
  refine grundy_eq_zero_of_isSink fun y hy ↦ ?_
  rw [maxNim_adj_iff, hf0] at hy
  rcases hy with ⟨u, hu1, hu0, _⟩
  omega

private noncomputable abbrev maxNimGrundy (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  (maxNim f).grundy (maxNim_wellFounded_flip f) (maxNim_isOutLocallyFinite f) x

private lemma maxNim_rule_mono {f : ℕ → ℕ}
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1) : Monotone f := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih =>
    have hstep := (hf (c + 1) (Nat.succ_pos c)).1
    rw [Nat.add_sub_cancel] at hstep
    exact ih.trans hstep

private noncomputable def maxNimWindow (f : ℕ → ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range (f x)).image (fun i ↦ maxNimGrundy f (x - 1 - i))

private lemma grundy_maxNim_eq_mex_window {f : ℕ → ℕ} (hle : ∀ x, f x ≤ x) (x : ℕ) :
    maxNimGrundy f x = (maxNimWindow f x).mex := by
  refine grundy_eq_iff.mpr ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩
  · rw [maxNim_adj_iff_sub_le hle] at hy
    have hfx := hle x
    have hmem : maxNimGrundy f y ∈ maxNimWindow f x :=
      Finset.mem_image.mpr ⟨x - 1 - y, Finset.mem_range.mpr (by omega),
        by congr 1; omega⟩
    exact fun heq ↦ (maxNimWindow f x).mex_notMem (heq ▸ hmem)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.of_lt_mex hb)
    rw [Finset.mem_range] at hi
    have hfx := hle x
    exact ⟨x - 1 - i, (maxNim_adj_iff_sub_le hle).mpr ⟨by omega, by omega⟩, rfl⟩

private lemma mex_range_erase {N a : ℕ} (ha : a < N) :
    ((Finset.range N).erase a).mex = a :=
  Finset.mex_eq_iff.mpr ⟨Finset.notMem_erase a _, fun _ hb ↦
    Finset.mem_erase.mpr ⟨Nat.ne_of_lt hb, Finset.mem_range.mpr (lt_trans hb ha)⟩⟩

private lemma insert_grundy_maxNim_window_of_ih {f : ℕ → ℕ}
    (hmono : Monotone f) (hle : ∀ x, f x ≤ x) {m : ℕ}
    (ih_le : ∀ k ≤ m, maxNimGrundy f k ≤ f k)
    (ih_inj : Set.InjOn (fun i ↦ maxNimGrundy f (m - 1 - i)) (Finset.range (f m))) :
    insert (maxNimGrundy f m) (maxNimWindow f m) = Finset.range (f m + 1) := by
  have hsub : maxNimWindow f m ⊆ (Finset.range (f m + 1)).erase (maxNimGrundy f m) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
    · intro heq
      rw [grundy_maxNim_eq_mex_window hle m] at heq
      exact (maxNimWindow f m).mex_notMem (heq ▸ hy)
    · have hle1 : maxNimGrundy f (m - 1 - i) ≤ f (m - 1 - i) := ih_le _ (by omega)
      have hle2 : f (m - 1 - i) ≤ f m := hmono (by omega)
      omega
  have hcard_w : (maxNimWindow f m).card = f m := by
    rw [maxNimWindow, Finset.card_image_of_injOn ih_inj, Finset.card_range]
  have hmem_gm : maxNimGrundy f m ∈ Finset.range (f m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (ih_le m le_rfl))
  have hcard_e : ((Finset.range (f m + 1)).erase (maxNimGrundy f m)).card = f m := by
    rw [Finset.card_erase_of_mem hmem_gm, Finset.card_range, Nat.add_sub_cancel]
  have heq : maxNimWindow f m = (Finset.range (f m + 1)).erase (maxNimGrundy f m) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [heq, Finset.insert_erase hmem_gm]

private lemma injOn_pred_sub_of_ih {f : ℕ → ℕ} (hle : ∀ x, f x ≤ x) {m : ℕ}
    (ih_inj : Set.InjOn (fun i ↦ maxNimGrundy f (m - 1 - i)) (Finset.range (f m))) :
    Set.InjOn (fun i ↦ maxNimGrundy f (m - i)) (Finset.range (f m + 1)) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  rcases i₁ with _ | j₁ <;> rcases i₂ with _ | j₂
  · rfl
  · exfalso
    have hmem : maxNimGrundy f (m - 1 - j₂) ∈ maxNimWindow f m :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hsub_eq : m - (j₂ + 1) = m - 1 - j₂ := by rw [Nat.add_comm j₂ 1, Nat.sub_add_eq]
    have hgm : maxNimGrundy f (m - 1 - j₂) = maxNimGrundy f m := by
      dsimp only at heq
      rw [← hsub_eq]
      exact heq.symm
    rw [hgm, grundy_maxNim_eq_mex_window hle m] at hmem
    exact (maxNimWindow f m).mex_notMem hmem
  · exfalso
    have hmem : maxNimGrundy f (m - 1 - j₁) ∈ maxNimWindow f m :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hsub_eq : m - (j₁ + 1) = m - 1 - j₁ := by rw [Nat.add_comm j₁ 1, Nat.sub_add_eq]
    have hgm : maxNimGrundy f (m - 1 - j₁) = maxNimGrundy f m := by
      dsimp only at heq
      rw [← hsub_eq]
      exact heq
    rw [hgm, grundy_maxNim_eq_mex_window hle m] at hmem
    exact (maxNimWindow f m).mex_notMem hmem
  · have hsub₁ : m - (j₁ + 1) = m - 1 - j₁ := by rw [Nat.add_comm j₁ 1, Nat.sub_add_eq]
    have hsub₂ : m - (j₂ + 1) = m - 1 - j₂ := by rw [Nat.add_comm j₂ 1, Nat.sub_add_eq]
    have heq' : maxNimGrundy f (m - 1 - j₁) = maxNimGrundy f (m - 1 - j₂) := by
      dsimp only at heq
      rwa [← hsub₁, ← hsub₂]
    have hinj := ih_inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq'
    omega

private lemma image_range_succ_eq_insert (f : ℕ → ℕ) (m n : ℕ) :
    (Finset.range (n + 1)).image (fun i ↦ maxNimGrundy f (m - i)) =
      insert (maxNimGrundy f m)
        ((Finset.range n).image (fun j ↦ maxNimGrundy f (m - 1 - j))) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | j
    · exact .inl rfl
    · exact .inr ⟨j, by omega, by rw [Nat.add_comm j 1, Nat.sub_add_eq]⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨0, Nat.zero_lt_succ n, rfl⟩
    · exact ⟨j + 1, by omega, by rw [Nat.add_comm j 1, Nat.sub_add_eq]⟩

private lemma maxNimWindow_succ_eq_image (f : ℕ → ℕ) (m : ℕ) :
    maxNimWindow f (m + 1) =
      (Finset.range (f (m + 1))).image (fun i ↦ maxNimGrundy f (m - i)) := by
  simp [maxNimWindow]

private lemma image_range_erase_of_injOn {φ : ℕ → ℕ} {N : ℕ}
    (hinj : Set.InjOn φ (Finset.range (N + 1)))
    (himg : (Finset.range (N + 1)).image φ = Finset.range (N + 1)) :
    (Finset.range N).image φ = (Finset.range (N + 1)).erase (φ N) ∧
      φ N ∈ Finset.range (N + 1) := by
  have hmem : φ N ∈ Finset.range (N + 1) := by
    rw [← himg]
    exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr (Nat.lt_succ_self N))
  refine ⟨?_, hmem⟩
  ext y
  rw [Finset.mem_erase, ← himg, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi_lt : i < N := Finset.mem_range.mp hi
    refine ⟨fun heq ↦ ?_, i, Finset.mem_range.mpr (Nat.lt_succ_of_lt hi_lt), rfl⟩
    have heq_idx := hinj (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi_lt))
      (Finset.mem_range.mpr (Nat.lt_succ_self N)) heq
    omega
  · rintro ⟨hne, i, hi, rfl⟩
    have hi_lt : i < N + 1 := Finset.mem_range.mp hi
    have hine : i ≠ N := fun h ↦ hne (h ▸ rfl)
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

private lemma grundy_maxNim_le_and_injOn {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1) (x : ℕ) :
    maxNimGrundy f x ≤ f x ∧
      Set.InjOn (fun i ↦ maxNimGrundy f (x - 1 - i)) (Finset.range (f x)) := by
  have hle : ∀ z, f z ≤ z := maxNim_rule_le_self hf0 hf
  have hmono : Monotone f := maxNim_rule_mono hf
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases x with _ | m
    · refine ⟨by rw [maxNimGrundy, grundy_maxNim_zero f hf0]; exact Nat.zero_le _, ?_⟩
      rw [hf0, Finset.range_zero, Finset.coe_empty]
      exact Set.injOn_empty _
    · have ih_le : ∀ k ≤ m, maxNimGrundy f k ≤ f k := fun k hk ↦ (ih k (Nat.lt_succ_of_le hk)).1
      have ih_inj : Set.InjOn (fun i ↦ maxNimGrundy f (m - 1 - i)) (Finset.range (f m)) :=
        (ih m (Nat.lt_succ_self m)).2
      have hstep := hf (m + 1) (Nat.succ_pos m)
      rw [Nat.add_sub_cancel] at hstep
      have hinj_full : Set.InjOn (fun i ↦ maxNimGrundy f (m - i)) (Finset.range (f m + 1)) :=
        injOn_pred_sub_of_ih hle ih_inj
      have hsub_rng :
          (Finset.range (f (m + 1)) : Set ℕ) ⊆ (Finset.range (f m + 1) : Set ℕ) :=
        fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hstep.2)
      have hinj_succ :
          Set.InjOn (fun i ↦ maxNimGrundy f ((m + 1) - 1 - i)) (Finset.range (f (m + 1))) := by
        simpa using hinj_full.mono hsub_rng
      refine ⟨?_, hinj_succ⟩
      rw [grundy_maxNim_eq_mex_window hle (m + 1), maxNimWindow_succ_eq_image]
      have himg_full : (Finset.range (f m + 1)).image (fun i ↦ maxNimGrundy f (m - i)) =
          Finset.range (f m + 1) :=
        (image_range_succ_eq_insert f m (f m)).trans
          (insert_grundy_maxNim_window_of_ih hmono hle ih_le ih_inj)
      rcases Nat.lt_or_eq_of_le hstep.2 with hlt | heq
      · have hfeq : f (m + 1) = f m := by omega
        obtain ⟨herase, hmem_gm⟩ := image_range_erase_of_injOn hinj_full himg_full
        rw [hfeq, herase, mex_range_erase (Finset.mem_range.mp hmem_gm)]
        exact Nat.le_of_lt_succ (Finset.mem_range.mp hmem_gm)
      · rw [heq, himg_full, Finset.mex_range]

/-- **Levine's Theorem (Upper Bound).** For any sublinear rule function `f : ℕ → ℕ` with `f 0 = 0`
and `f (m - 1) ≤ f m ≤ f (m - 1) + 1` for all `m ≥ 1`, the Grundy value of heap `x` in `maxNim f`
satisfies `g x ≤ f x`. -/
theorem grundy_maxNim_le {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1) (x : ℕ) :
    (maxNim f).grundy (maxNim_wellFounded_flip f) (maxNim_isOutLocallyFinite f) x ≤ f x :=
  (grundy_maxNim_le_and_injOn hf0 hf x).1

/-- **Levine's Theorem (Plateau Recurrence).** Under `f 0 = 0` and
`f (m - 1) ≤ f m ≤ f (m - 1) + 1` for all `m ≥ 1`, whenever `1 ≤ x` and `f x = f (x - 1)`, the
Grundy value of `x` in `maxNim f` equals the Grundy value of `x - f x - 1`. -/
theorem grundy_maxNim_eq_of_eq {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1)
    {x : ℕ} (hx : 1 ≤ x) (hfeq : f x = f (x - 1)) :
    (maxNim f).grundy (maxNim_wellFounded_flip f) (maxNim_isOutLocallyFinite f) x =
      (maxNim f).grundy (maxNim_wellFounded_flip f) (maxNim_isOutLocallyFinite f)
        (x - f x - 1) := by
  rcases x with _ | m
  · omega
  · rw [Nat.add_sub_cancel] at hfeq
    have hle : ∀ z, f z ≤ z := maxNim_rule_le_self hf0 hf
    have hmono : Monotone f := maxNim_rule_mono hf
    have ih_le : ∀ k ≤ m, maxNimGrundy f k ≤ f k := fun k _ ↦ grundy_maxNim_le hf0 hf k
    have ih_inj : Set.InjOn (fun i ↦ maxNimGrundy f (m - 1 - i)) (Finset.range (f m)) :=
      (grundy_maxNim_le_and_injOn hf0 hf m).2
    have hinj_full : Set.InjOn (fun i ↦ maxNimGrundy f (m - i)) (Finset.range (f m + 1)) :=
      injOn_pred_sub_of_ih hle ih_inj
    have himg_full : (Finset.range (f m + 1)).image (fun i ↦ maxNimGrundy f (m - i)) =
        Finset.range (f m + 1) :=
      (image_range_succ_eq_insert f m (f m)).trans
        (insert_grundy_maxNim_window_of_ih hmono hle ih_le ih_inj)
    obtain ⟨herase, hmem_gm⟩ := image_range_erase_of_injOn hinj_full himg_full
    change maxNimGrundy f (m + 1) = maxNimGrundy f (m + 1 - f (m + 1) - 1)
    rw [grundy_maxNim_eq_mex_window hle (m + 1), maxNimWindow_succ_eq_image, hfeq, herase,
      mex_range_erase (Finset.mem_range.mp hmem_gm)]
    congr 1
    omega

/-- **Levine's Theorem (Jump Evaluation).** Under `f 0 = 0` and
`f (m - 1) ≤ f m ≤ f (m - 1) + 1` for all `m ≥ 1`, whenever `1 ≤ x` and `f (x - 1) < f x`, the
Grundy value of `x` in `maxNim f` equals `f x`. -/
theorem grundy_maxNim_eq_of_lt {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hf : ∀ m : ℕ, 1 ≤ m → f (m - 1) ≤ f m ∧ f m ≤ f (m - 1) + 1)
    {x : ℕ} (hx : 1 ≤ x) (hflt : f (x - 1) < f x) :
    (maxNim f).grundy (maxNim_wellFounded_flip f) (maxNim_isOutLocallyFinite f) x = f x := by
  rcases x with _ | m
  · omega
  · rw [Nat.add_sub_cancel] at hflt
    have hle : ∀ z, f z ≤ z := maxNim_rule_le_self hf0 hf
    have hmono : Monotone f := maxNim_rule_mono hf
    have ih_le : ∀ k ≤ m, maxNimGrundy f k ≤ f k := fun k _ ↦ grundy_maxNim_le hf0 hf k
    have ih_inj : Set.InjOn (fun i ↦ maxNimGrundy f (m - 1 - i)) (Finset.range (f m)) :=
      (grundy_maxNim_le_and_injOn hf0 hf m).2
    have hstep := (hf (m + 1) (Nat.succ_pos m)).2
    rw [Nat.add_sub_cancel] at hstep
    have hfeq : f (m + 1) = f m + 1 := by omega
    change maxNimGrundy f (m + 1) = f (m + 1)
    rw [grundy_maxNim_eq_mex_window hle (m + 1), maxNimWindow_succ_eq_image, hfeq,
      image_range_succ_eq_insert]
    change (insert (maxNimGrundy f m) (maxNimWindow f m)).mex = f m + 1
    rw [insert_grundy_maxNim_window_of_ih hmono hle ih_le ih_inj, Finset.mex_range]

end LevinesTheorem

section HalfPileMaxNim

/-- **Half-Pile Maximum Nim**, the Maximum Nim game digraph `maxNim (· / 2)` on `ℕ` in which a
player may remove between `1` and `⌊x / 2⌋` tokens from a heap of size `x`. -/
def maxNimHalf : Digraph ℕ := maxNim (· / 2)

/-- Definitional unfolding of `Digraph.maxNimHalf`. -/
lemma maxNimHalf_def : maxNimHalf = maxNim (· / 2) := rfl

/-- Adjacency in `Digraph.maxNimHalf`: `maxNimHalf.Adj x y` holds if and only if `y = x - u` for
some `1 ≤ u` with `u ≤ x / 2` and `u ≤ x`. -/
@[simp, grind =]
theorem maxNimHalf_adj_iff {x y : ℕ} :
    maxNimHalf.Adj x y ↔ ∃ u : ℕ, 1 ≤ u ∧ u ≤ x / 2 ∧ u ≤ x ∧ y = x - u := .rfl

private lemma maxNimHalf_grundy_eq (x : ℕ) :
    maxNimHalf.grundy (maxNim_wellFounded_flip _) (maxNim_isOutLocallyFinite _) x =
      maxNimGrundy (· / 2) x :=
  rfl

private lemma half_sublinear :
    ∀ m : ℕ, 1 ≤ m → (m - 1) / 2 ≤ m / 2 ∧ m / 2 ≤ (m - 1) / 2 + 1 := by
  intro m hm
  omega

/-- On every even heap size `2 * m`, Half-Pile Maximum Nim has Grundy value `m`. -/
theorem grundy_maxNimHalf_two_mul (m : ℕ) :
    maxNimHalf.grundy (maxNim_wellFounded_flip _) (maxNim_isOutLocallyFinite _) (2 * m) = m := by
  rw [maxNimHalf_grundy_eq]
  rcases m with _ | k
  · exact grundy_maxNim_zero (· / 2) rfl
  · have hx : 1 ≤ 2 * (k + 1) := by omega
    have hflt : (2 * (k + 1) - 1) / 2 < (2 * (k + 1)) / 2 := by omega
    exact (grundy_maxNim_eq_of_lt (f := (· / 2)) rfl half_sublinear hx hflt).trans (by omega)

/-- For every `k ≥ 1` and `m : ℕ`, Half-Pile Maximum Nim on heap size `2 ^ k * (2 * m + 1) - 1`
has Grundy value `m`. -/
theorem grundy_maxNimHalf_two_pow_mul_sub_one (k m : ℕ) (hk : 1 ≤ k) :
    maxNimHalf.grundy (maxNim_wellFounded_flip _) (maxNim_isOutLocallyFinite _)
      (2 ^ k * (2 * m + 1) - 1) = m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction j with
  | zero =>
    have hx : 1 ≤ 2 ^ 1 * (2 * m + 1) - 1 := by omega
    have hfeq : (2 ^ 1 * (2 * m + 1) - 1) / 2 = (2 ^ 1 * (2 * m + 1) - 1 - 1) / 2 := by omega
    refine (grundy_maxNim_eq_of_eq (f := (· / 2)) rfl half_sublinear hx hfeq).trans ?_
    have hidx : 2 ^ 1 * (2 * m + 1) - 1 - (2 ^ 1 * (2 * m + 1) - 1) / 2 - 1 = 2 * m := by omega
    rw [hidx]
    exact grundy_maxNimHalf_two_mul m
  | succ j ih =>
    set N := 2 ^ (j + 1) * (2 * m + 1)
    have hN : 1 ≤ N := Nat.mul_pos Nat.one_le_two_pow (by omega)
    have hpow_step : 2 ^ (j + 2) * (2 * m + 1) = 2 * N := by
      rw [pow_succ', mul_assoc]
    have hx : 1 ≤ 2 ^ (j + 2) * (2 * m + 1) - 1 := by omega
    have hfeq : (2 ^ (j + 2) * (2 * m + 1) - 1) / 2 =
        (2 ^ (j + 2) * (2 * m + 1) - 1 - 1) / 2 := by
      rw [hpow_step]
      omega
    refine (grundy_maxNim_eq_of_eq (f := (· / 2)) rfl half_sublinear hx hfeq).trans ?_
    have hidx : 2 ^ (j + 2) * (2 * m + 1) - 1 - (2 ^ (j + 2) * (2 * m + 1) - 1) / 2 - 1 =
        N - 1 := by
      rw [hpow_step]
      omega
    rw [hidx]
    exact ih (Nat.succ_pos j)

/-- **Complete Characterization of Grundy Values in Half-Pile Maximum Nim.** A heap of size `x` in
`maxNimHalf` has Grundy value `n` if and only if `x = 2 ^ k * (2 * n + 1) - 1` for some `k : ℕ`
(equivalently, `x + 1 = 2 ^ k * (2 * n + 1)`). -/
theorem grundy_maxNimHalf_eq_iff (x n : ℕ) :
    maxNimHalf.grundy (maxNim_wellFounded_flip _) (maxNim_isOutLocallyFinite _) x = n ↔
      ∃ k : ℕ, x = 2 ^ k * (2 * n + 1) - 1 := by
  constructor
  · intro hgx
    obtain ⟨k, m, hm_odd, hx1⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
    obtain ⟨n', rfl⟩ := hm_odd
    have hx : x = 2 ^ k * (2 * n' + 1) - 1 := by omega
    have hgx' : maxNimHalf.grundy (maxNim_wellFounded_flip _) (maxNim_isOutLocallyFinite _) x =
        n' := by
      rw [hx]
      rcases k with _ | k'
      · simpa using grundy_maxNimHalf_two_mul n'
      · exact grundy_maxNimHalf_two_pow_mul_sub_one (k' + 1) n' (Nat.succ_pos k')
    exact ⟨k, hgx'.symm.trans hgx ▸ hx⟩
  · rintro ⟨k, rfl⟩
    rcases k with _ | k'
    · simpa using grundy_maxNimHalf_two_mul n
    · exact grundy_maxNimHalf_two_pow_mul_sub_one (k' + 1) n (Nat.succ_pos k')

/-- Non-vacuity and sublinearity-sharpness witness for Maximum Nim:
1. Concrete Grundy values of `maxNimHalf` at `x = 0, 1, 2, 3, 4, 5, 6, 7`
   (`0, 0, 1, 0, 2, 1, 3, 0`).
2. In the two-pile disjunctive sum `maxNimHalf.cartSum maxNimHalf`, `(2, 5)` is a non-trivial
   P-position with unequal heap sizes (`g 2 = 1 = g 5`), while `(4, 5)` is an N-position of Grundy
   value `3` admitting the winning move `(4, 5) → (2, 5)`.
3. Sharpness of the sublinear increment bound `f m ≤ f (m - 1) + 1`: for the monotone rule
   `f x := if x ≤ 1 then 0 else 2` (which satisfies `f 0 = 0`, `f (m - 1) ≤ f m`, and `f x ≤ x`,
   violating only `f 2 ≤ f 1 + 1`), both Levine equations fail: `f 1 < f 2` yet `g 2 = 1 ≠ 2 = f 2`,
   and `f 3 = f 2` yet `g 3 = 2 ≠ 0 = g (3 - f 3 - 1)`. -/
theorem maxNimHalf_witness :
    let g := maxNimHalf.grundy (maxNim_wellFounded_flip _) (maxNim_isOutLocallyFinite _)
    let G := maxNimHalf.cartSum maxNimHalf
    let hwfG := cartSum_wellFounded_flip (maxNim_wellFounded_flip _) (maxNim_wellFounded_flip _)
    let hfinG := (maxNim_isOutLocallyFinite _).cartSum (maxNim_isOutLocallyFinite _)
    let fSharp : ℕ → ℕ := fun x ↦ if x ≤ 1 then 0 else 2
    let gSharp := (maxNim fSharp).grundy
      (maxNim_wellFounded_flip fSharp) (maxNim_isOutLocallyFinite fSharp)
    (g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 1 ∧ g 3 = 0 ∧ g 4 = 2 ∧ g 5 = 1 ∧ g 6 = 3 ∧ g 7 = 0) ∧
      (G.IsPPosition hwfG (2, 5) ∧ G.grundy hwfG hfinG (4, 5) = 3 ∧
        G.IsNPosition hwfG (4, 5) ∧ G.Adj (4, 5) (2, 5)) ∧
      (fSharp 0 = 0 ∧ (∀ m : ℕ, 1 ≤ m → fSharp (m - 1) ≤ fSharp m) ∧
        fSharp (2 - 1) < fSharp 2 ∧ gSharp 2 ≠ fSharp 2 ∧
        fSharp 3 = fSharp (3 - 1) ∧ gSharp 3 ≠ gSharp (3 - fSharp 3 - 1)) := by
  dsimp only
  let hwfH : WellFounded (flip maxNimHalf.Adj) := maxNim_wellFounded_flip _
  let hfinH : maxNimHalf.IsOutLocallyFinite := maxNim_isOutLocallyFinite _
  have hg0 : maxNimHalf.grundy hwfH hfinH 0 = 0 := grundy_maxNimHalf_two_mul 0
  have hg1 : maxNimHalf.grundy hwfH hfinH 1 = 0 :=
    grundy_maxNimHalf_two_pow_mul_sub_one 1 0 le_rfl
  have hg2 : maxNimHalf.grundy hwfH hfinH 2 = 1 := grundy_maxNimHalf_two_mul 1
  have hg3 : maxNimHalf.grundy hwfH hfinH 3 = 0 :=
    grundy_maxNimHalf_two_pow_mul_sub_one 2 0 (by decide)
  have hg4 : maxNimHalf.grundy hwfH hfinH 4 = 2 := grundy_maxNimHalf_two_mul 2
  have hg5 : maxNimHalf.grundy hwfH hfinH 5 = 1 :=
    grundy_maxNimHalf_two_pow_mul_sub_one 1 1 le_rfl
  have hg6 : maxNimHalf.grundy hwfH hfinH 6 = 3 := grundy_maxNimHalf_two_mul 3
  have hg7 : maxNimHalf.grundy hwfH hfinH 7 = 0 :=
    grundy_maxNimHalf_two_pow_mul_sub_one 3 0 (by decide)
  have hP25 : (maxNimHalf.cartSum maxNimHalf).IsPPosition
      (cartSum_wellFounded_flip hwfH hwfH) (2, 5) :=
    (isPPosition_cartSum_iff (hwfG := hwfH) (hfinG := hfinH)
      (hwfH := hwfH) (hfinH := hfinH) 2 5).mpr (hg2.trans hg5.symm)
  have hg45 : (maxNimHalf.cartSum maxNimHalf).grundy
      (cartSum_wellFounded_flip hwfH hwfH) (hfinH.cartSum hfinH) (4, 5) = 3 := by
    rw [grundy_cartSum (hwfG := hwfH) (hfinG := hfinH) (hwfH := hwfH) (hfinH := hfinH), hg4, hg5]
    decide
  have hN45 : (maxNimHalf.cartSum maxNimHalf).IsNPosition
      (cartSum_wellFounded_flip hwfH hwfH) (4, 5) :=
    grundy_ne_zero_iff_isNPosition.mp (by omega)
  have hadj45 : (maxNimHalf.cartSum maxNimHalf).Adj (4, 5) (2, 5) :=
    .inl ⟨maxNimHalf_adj_iff.mpr ⟨2, by decide⟩, rfl⟩
  let fSharp : ℕ → ℕ := fun x ↦ if x ≤ 1 then 0 else 2
  let gSharp := (maxNim fSharp).grundy
    (maxNim_wellFounded_flip fSharp) (maxNim_isOutLocallyFinite fSharp)
  have hleSharp : ∀ x, fSharp x ≤ x := fun x ↦ by dsimp [fSharp]; split_ifs <;> omega
  have hs0 : gSharp 0 = 0 := grundy_maxNim_zero fSharp rfl
  have hs1 : gSharp 1 = 0 :=
    grundy_eq_zero_of_isSink ((maxNim_isSink_iff hleSharp).mpr rfl)
  have hs2 : gSharp 2 = 1 := by
    refine grundy_eq_iff.mpr ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [maxNim_adj_iff_sub_le hleSharp] at hy
      dsimp only [fSharp] at hy
      have hy01 : y = 0 ∨ y = 1 := by split_ifs at hy <;> omega
      rcases hy01 with rfl | rfl
      · change gSharp 0 ≠ 1; rw [hs0]; decide
      · change gSharp 1 ≠ 1; rw [hs1]; decide
    · obtain rfl : b = 0 := by omega
      exact ⟨1, (maxNim_adj_iff_sub_le hleSharp).mpr (by decide), hs1⟩
  have hs3 : gSharp 3 = 2 := by
    refine grundy_eq_iff.mpr ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [maxNim_adj_iff_sub_le hleSharp] at hy
      dsimp only [fSharp] at hy
      have hy12 : y = 1 ∨ y = 2 := by split_ifs at hy <;> omega
      rcases hy12 with rfl | rfl
      · change gSharp 1 ≠ 2; rw [hs1]; decide
      · change gSharp 2 ≠ 2; rw [hs2]; decide
    · have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · exact ⟨1, (maxNim_adj_iff_sub_le hleSharp).mpr (by decide), hs1⟩
      · exact ⟨2, (maxNim_adj_iff_sub_le hleSharp).mpr (by decide), hs2⟩
  refine ⟨⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩, ⟨hP25, hg45, hN45, hadj45⟩,
    rfl, fun m hm ↦ by split_ifs <;> omega,
    by decide, by
      change gSharp 2 ≠ (if 2 ≤ 1 then 0 else 2)
      rw [hs2]
      decide,
    by decide, by
      have h3sub : 3 - (if 3 ≤ 1 then 0 else 2) - 1 = 0 := by decide
      change gSharp 3 ≠ gSharp (3 - (if 3 ≤ 1 then 0 else 2) - 1)
      rw [h3sub, hs3, hs0]
      decide⟩

end HalfPileMaxNim

end Digraph
