module

public import PaperLib.Dynamics.CellularAutomaton.TwoDimensional
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Bitwise

/-!
# Bit-Packed Two-Dimensional Conway's Game of Life

This module constructs a verified bit-packed simulator on `ℕ` for two-dimensional Conway's Game of
Life (`B3/S23` on the eight-cell Moore neighborhood) inside a `W × H` window with a one-cell dead
boundary guard, proves step-by-step and iterated soundness on `ℤ × ℤ → Bool`, and bridges the
simulator to `Dynamics.conwayLife`, `Dynamics.IsFiniteOscillator`, and
`Dynamics.IsStrictlyVolatile`.

## Main declarations

* `Dynamics.packRows`: little-endian row packing `r₀ + s * (r₁ + ...)` with `packRows_def`,
  `packRows_nil`, `packRows_cons`, and `testBit_packRows`.
* `Dynamics.mkInteriorMaskGo`, `Dynamics.interiorMask`: interior bitmask for
  `[1, W - 2] × [1, H - 2]`, with `testBit_interiorMask` and `and_interiorMask_eq_self_iff`.
* `Dynamics.bitboardStep`, `Dynamics.safeBitboardStep`, `Dynamics.safeBitboardIter`: branchless
  bit-parallel `B3/S23` step and guarded `Option ℕ` iterator, with `safeBitboardIter_zero`,
  `safeBitboardIter_succ`, `safeBitboardIter_add`, and `safeBitboardIter_eq_some_and_mask`.
* `Dynamics.decodeBitboard`: decoding to `ℤ × ℤ → Bool`, with `decodeBitboard_apply_of_mem`,
  `decodeBitboard_apply_of_not_mem`, `decodeBitboard_finite`,
  `decodeBitboard_nonempty_of_and_eq`, and `decodeBitboard_injective_of_and_eq`.
* `Dynamics.decodeBitboard_bitboardStep`, `Dynamics.iterate_decodeBitboard_of_safeBitboardIter`,
  `Dynamics.conwayLife_decodeBitboard`, `Dynamics.conwayLife_iterate_of_safeBitboardIter`,
  `Dynamics.isFiniteOscillator_decodeBitboard_of_safeBitboardIter`: soundness against `conwayLife`
  and finite-oscillator transfer from guarded bitboard iteration.
* `Dynamics.bitboardOrbit`, `Dynamics.bitboardEverMask`, `Dynamics.bitboardDiffMask`,
  `Dynamics.isStrictlyVolatile_decodeBitboard_of_check`: bitboard orbit masks and bitmask
  decision criterion for `IsStrictlyVolatile conwayLife`.
* `Dynamics.blinker5x5Horiz`, `Dynamics.blinker5x5Vert`, `Dynamics.blinker5x5_witness`,
  `Dynamics.isFiniteOscillator_decodeBitboard_blinker5x5`,
  `Dynamics.safeBitboardStep_border_eq_none`: concrete period-`2` blinker and border-guard
  non-vacuity witnesses on a `5 × 5` bitboard.

## References

* Nico Brown, Carson Cheng, Tanner Jacobi, Maia Karpovich, Matthias Merzenich, et al., *Conway's
  Game of Life is Omniperiodic*, arXiv:2312.02799 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section Mask

/-- Packs row bitmasks into `ℕ` with row stride `s` via `r₀ + s * (r₁ + ...)`. When `s = 2 ^ W` and
each row is `< 2 ^ W`, row `y` occupies bit indices `[y * W, (y + 1) * W)`. -/
def packRows (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + s * packRows s rs

/-- Right-fold characterization of `packRows`. -/
theorem packRows_def (s : ℕ) (rs : List ℕ) :
    packRows s rs = rs.foldr (fun r acc ↦ r + s * acc) 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [packRows, List.foldr_cons, ih]

@[simp, grind =] theorem packRows_nil (s : ℕ) : packRows s [] = 0 := rfl

@[simp, grind =] theorem packRows_cons (s r : ℕ) (rs : List ℕ) :
    packRows s (r :: rs) = r + s * packRows s rs := rfl

private lemma div_mod_of_le {W k : ℕ} (hW : 0 < W) (hle : W ≤ k) :
    k / W = (k - W) / W + 1 ∧ k % W = (k - W) % W := by
  refine ⟨?_, ?_⟩ <;> conv_lhs => rw [← Nat.sub_add_cancel hle]
  · exact Nat.add_div_right (k - W) hW
  · exact Nat.add_mod_right (k - W) W

/-- Bit `k` of `packRows (2 ^ W) rs` extracts bit `k % W` of row `k / W` whenever `0 < W` and every
row entry is strictly bounded by `2 ^ W`. -/
theorem testBit_packRows {W : ℕ} (hW : 0 < W) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, r < 2 ^ W) (k : ℕ) :
    (packRows (2 ^ W) rs).testBit k = (rs.getD (k / W) 0).testBit (k % W) := by
  induction rs generalizing k with
  | nil => simp only [packRows_nil, List.getD_nil, Nat.zero_testBit]
  | cons r rs ih =>
    have hr : r < 2 ^ W := hrs r List.mem_cons_self
    have hrs' : ∀ r' ∈ rs, r' < 2 ^ W := fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr')
    rw [packRows_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hr]
    by_cases hk : k < W
    · simp only [hk, ↓reduceIte, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, List.getD_cons_zero]
    · obtain ⟨hdiv, hmod⟩ := div_mod_of_le hW (Nat.le_of_not_lt hk)
      simp only [hk, ↓reduceIte, ih hrs' (k - W), hdiv, hmod, List.getD_cons_succ]

/-- Repeats a single row mask `rowM` across `n` consecutive rows with stride `s`. -/
def mkInteriorMaskGo (s rowM : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rowM + s * mkInteriorMaskGo s rowM n

/-- Characterization of `mkInteriorMaskGo` as `packRows` on a replicated row list. -/
theorem mkInteriorMaskGo_def (s rowM n : ℕ) :
    mkInteriorMaskGo s rowM n = packRows s (List.replicate n rowM) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mkInteriorMaskGo, List.replicate_succ, packRows_cons, ih]

@[simp, grind =] theorem mkInteriorMaskGo_zero (s rowM : ℕ) : mkInteriorMaskGo s rowM 0 = 0 := rfl

@[simp, grind =] theorem mkInteriorMaskGo_succ (s rowM n : ℕ) :
    mkInteriorMaskGo s rowM (n + 1) = rowM + s * mkInteriorMaskGo s rowM n := rfl

/-- Bitmask of strictly interior cells `(x, y)` with `1 ≤ x ≤ W - 2` and `1 ≤ y ≤ H - 2` inside a
`W × H` grid packed at bit position `y * W + x`. -/
def interiorMask (W H : ℕ) : ℕ :=
  let s := 2 ^ W
  s * mkInteriorMaskGo s ((2 ^ (W - 2) - 1) * 2) (H - 2)

/-- Unfolded expression for `interiorMask`. -/
theorem interiorMask_def (W H : ℕ) :
    interiorMask W H = 2 ^ W * mkInteriorMaskGo (2 ^ W) ((2 ^ (W - 2) - 1) * 2) (H - 2) := rfl

private lemma rowMask_lt_two_pow {W : ℕ} (hW : 3 ≤ W) : (2 ^ (W - 2) - 1) * 2 < 2 ^ W := by
  have h1 : 2 ^ (W - 2) - 1 < 2 ^ (W - 2) := Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have h2 : (2 ^ (W - 2) - 1) * 2 < 2 ^ (W - 1) := by
    rw [show W - 1 = (W - 2) + 1 by omega, Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right h1 Nat.zero_lt_two
  exact lt_trans h2 (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private lemma testBit_rowMask {W j : ℕ} (hW : 3 ≤ W) :
    (((2 ^ (W - 2) - 1) * 2).testBit j = true) ↔ 1 ≤ j ∧ j + 1 < W := by
  rw [show (2 ^ (W - 2) - 1) * 2 = (2 ^ (W - 2) - 1) * 2 ^ 1 by rw [Nat.pow_one],
    Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  omega

private lemma testBit_mkInteriorMaskGo {W rowM : ℕ} (hW : 0 < W) (hrow : rowM < 2 ^ W) :
    ∀ n m, (mkInteriorMaskGo (2 ^ W) rowM n).testBit m =
      (decide (m / W < n) && rowM.testBit (m % W))
  | 0, m => by simp only [mkInteriorMaskGo_zero, Nat.zero_testBit, Nat.not_lt_zero, decide_false,
      Bool.false_and]
  | n + 1, m => by
    rw [mkInteriorMaskGo_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hrow]
    by_cases hm : m < W
    · simp only [hm, ↓reduceIte, Nat.div_eq_of_lt hm, Nat.zero_lt_succ, decide_true, Bool.true_and,
        Nat.mod_eq_of_lt hm]
    · obtain ⟨hdiv, hmod⟩ := div_mod_of_le hW (Nat.le_of_not_lt hm)
      simp only [hm, ↓reduceIte, testBit_mkInteriorMaskGo hW hrow n (m - W), hdiv,
        Nat.add_lt_add_iff_right, hmod]

/-- For `3 ≤ W` and `3 ≤ H`, bit `k` of `interiorMask W H` is set if and only if both row index
`k / W` and column index `k % W` lie strictly inside `[1, H - 2]` and `[1, W - 2]`. -/
theorem testBit_interiorMask {W H k : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H) :
    (interiorMask W H).testBit k = true ↔
      1 ≤ k / W ∧ k / W + 1 < H ∧ 1 ≤ k % W ∧ k % W + 1 < W := by
  have hWpos : 0 < W := by omega
  rw [interiorMask_def, Nat.testBit_two_pow_mul,
    testBit_mkInteriorMaskGo hWpos (rowMask_lt_two_pow hW), Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, testBit_rowMask hW]
  by_cases hle : W ≤ k
  · obtain ⟨hdiv, hmod⟩ := div_mod_of_le hWpos hle
    rw [hdiv, ← hmod]
    generalize (k - W) / W = q; generalize k % W = r; omega
  · simp only [hle, false_and, Nat.div_eq_of_lt (Nat.lt_of_not_ge hle), false_iff]; omega

/-- Masking `g` with `interiorMask W H` leaves `g` unchanged if and only if every set bit of `g`
has row index in `[1, H - 2]` and column index in `[1, W - 2]`. -/
theorem and_interiorMask_eq_self_iff {W H g : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H) :
    g &&& interiorMask W H = g ↔
      ∀ k, g.testBit k = true →
        1 ≤ k / W ∧ k / W + 1 < H ∧ 1 ≤ k % W ∧ k % W + 1 < W := by
  refine ⟨fun hg k hk ↦ ?_, fun h ↦ Nat.eq_of_testBit_eq fun k ↦ ?_⟩
  · rw [← hg, Nat.testBit_and, Bool.and_eq_true] at hk
    exact (testBit_interiorMask hW hH).mp hk.2
  · rw [Nat.testBit_and]
    cases hk : g.testBit k
    · rfl
    · simp only [Bool.true_and]; exact (testBit_interiorMask hW hH).mpr (h k hk)

end Mask

/-! ### Bit-parallel B3/S23 transition and guarded iteration -/

section Step

/-- Branchless bit-parallel Conway's Game of Life (`B3/S23`) step on `ℕ` with row stride `s`:
accumulates horizontal half-adder (`p0`, `p1`) and full-adder (`h0`, `h1`) bitplanes, shifts them
vertically by `/ s` and `* s`, sums the eight-neighbor count bits via full adders (`s0`, `k1`,
`s1`, `k2`), and evaluates `(c = 3) ∨ (g ∧ c = 2)` at every bit simultaneously. -/
def bitboardStep (s g : ℕ) : ℕ :=
  let gl := g * 2
  let gr := g / 2
  let p0 := gl ^^^ gr
  let p1 := gl &&& gr
  let h0 := p0 ^^^ g
  let h1 := p1 ||| (p0 &&& g)
  let hu0 := h0 / s
  let hu1 := h1 / s
  let hd0 := h0 * s
  let hd1 := h1 * s
  let t0 := hu0 ^^^ hd0
  let s0 := t0 ^^^ p0
  let k1 := (hu0 &&& hd0) ||| (t0 &&& p0)
  let t1 := hu1 ^^^ hd1
  let s1 := t1 ^^^ p1
  let k2 := (hu1 &&& hd1) ||| (t1 &&& p1)
  let x := (k1 ^^^ s1) &&& (s0 ||| g)
  x ^^^ (x &&& k2)

/-- Definitional unfolding of `bitboardStep`. -/
theorem bitboardStep_def (s g : ℕ) :
    bitboardStep s g =
      let gl := g * 2; let gr := g / 2; let p0 := gl ^^^ gr; let p1 := gl &&& gr
      let h0 := p0 ^^^ g; let h1 := p1 ||| (p0 &&& g)
      let hu0 := h0 / s; let hu1 := h1 / s; let hd0 := h0 * s; let hd1 := h1 * s
      let t0 := hu0 ^^^ hd0; let s0 := t0 ^^^ p0; let k1 := (hu0 &&& hd0) ||| (t0 &&& p0)
      let t1 := hu1 ^^^ hd1; let s1 := t1 ^^^ p1; let k2 := (hu1 &&& hd1) ||| (t1 &&& p1)
      let x := (k1 ^^^ s1) &&& (s0 ||| g)
      x ^^^ (x &&& k2) := rfl

@[simp, grind =] theorem bitboardStep_zero_right (s : ℕ) : bitboardStep s 0 = 0 := by
  simp only [bitboardStep_def, Nat.zero_mul, Nat.zero_div, Nat.xor_self, Nat.and_self, Nat.or_self]

/-- Boundary-guarded single step: advances `some g` to `some (bitboardStep s g)` if `g` lies inside
`mask` (`g &&& mask = g`), and returns `none` otherwise. -/
def safeBitboardStep (s mask : ℕ) : Option ℕ → Option ℕ
  | none => none
  | some g => if g &&& mask = g then some (bitboardStep s g) else none

/-- Bind characterization of `safeBitboardStep`. -/
theorem safeBitboardStep_def (s mask : ℕ) (og : Option ℕ) :
    safeBitboardStep s mask og =
      og.bind fun g ↦ if g &&& mask = g then some (bitboardStep s g) else none := by
  cases og <;> rfl

@[simp, grind =] theorem safeBitboardStep_none (s mask : ℕ) :
    safeBitboardStep s mask none = none := rfl

@[simp, grind =] theorem safeBitboardStep_some (s mask g : ℕ) :
    safeBitboardStep s mask (some g) =
      if g &&& mask = g then some (bitboardStep s g) else none := rfl

/-- `safeBitboardStep s mask og` produces `some g'` iff `og = some g` for an interior-masked `g`
with `bitboardStep s g = g'`. -/
theorem safeBitboardStep_eq_some_iff {s mask : ℕ} {og : Option ℕ} {g' : ℕ} :
    safeBitboardStep s mask og = some g' ↔
      ∃ g, og = some g ∧ g &&& mask = g ∧ bitboardStep s g = g' := by
  cases og with
  | none => constructor <;> [rintro ⟨⟩; rintro ⟨_, ⟨⟩, _⟩]
  | some g =>
    simp only [safeBitboardStep_some, Option.some.injEq, exists_eq_left']
    by_cases h : g &&& mask = g <;>
      simp only [h, ↓reduceIte, Option.some.injEq, reduceCtorEq, true_and, false_and]

/-- Iterates `safeBitboardStep s mask` for `n` steps from an optional bitboard state `og`. -/
def safeBitboardIter (s mask : ℕ) : ℕ → Option ℕ → Option ℕ
  | 0, og => og
  | n + 1, og => safeBitboardIter s mask n (safeBitboardStep s mask og)

/-- Identification of `safeBitboardIter` with `Function.iterate` of `safeBitboardStep`. -/
theorem safeBitboardIter_def (s mask n : ℕ) (og : Option ℕ) :
    safeBitboardIter s mask n og = (safeBitboardStep s mask)^[n] og := by
  induction n generalizing og with
  | zero => rfl
  | succ n ih => simp only [safeBitboardIter, Function.iterate_succ_apply, ih]

@[simp, grind =] theorem safeBitboardIter_zero (s mask : ℕ) (og : Option ℕ) :
    safeBitboardIter s mask 0 og = og := rfl

@[simp, grind =] theorem safeBitboardIter_succ (s mask n : ℕ) (og : Option ℕ) :
    safeBitboardIter s mask (n + 1) og = safeBitboardIter s mask n (safeBitboardStep s mask og) :=
  rfl

@[simp, grind =] theorem safeBitboardIter_none (s mask n : ℕ) :
    safeBitboardIter s mask n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [safeBitboardIter_succ, safeBitboardStep_none, ih]

/-- Addition law: `m + n` guarded steps equal `m` steps followed by `n` steps. -/
theorem safeBitboardIter_add (s mask m n : ℕ) (og : Option ℕ) :
    safeBitboardIter s mask (m + n) og =
      safeBitboardIter s mask n (safeBitboardIter s mask m og) := by
  induction m generalizing og with
  | zero => simp only [Nat.zero_add, safeBitboardIter_zero]
  | succ m ih => rw [Nat.succ_add, safeBitboardIter_succ, safeBitboardIter_succ, ih]

/-- If `n` guarded steps from `some g` succeed with `some g'`, then every intermediate prefix
`m ≤ n` succeeds with `some gm`, and whenever `m < n` that state satisfies `gm &&& mask = gm`. -/
theorem safeBitboardIter_eq_some_and_mask {s mask n m g g' : ℕ}
    (h : safeBitboardIter s mask n (some g) = some g') (hm : m ≤ n) :
    ∃ gm, safeBitboardIter s mask m (some g) = some gm ∧ (m < n → gm &&& mask = gm) := by
  rw [show n = m + (n - m) from (Nat.add_sub_of_le hm).symm, safeBitboardIter_add] at h
  cases hgm : safeBitboardIter s mask m (some g) with
  | none => rw [hgm, safeBitboardIter_none] at h; cases h
  | some gm =>
    refine ⟨gm, rfl, fun hlt ↦ ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
    rw [hgm, hk, safeBitboardIter_succ] at h
    by_contra hmask
    simp only [safeBitboardStep_some, hmask, ↓reduceIte, safeBitboardIter_none, reduceCtorEq] at h

end Step

/-! ### Decoding bitboards to `ℤ × ℤ → Bool` -/

section Decode

/-- Decodes a `W × H` bitboard `g : ℕ` into a two-dimensional configuration `ℤ × ℤ → Bool`,
mapping `(x, y) ∈ [0, W) × [0, H)` to `g.testBit (y * W + x)` and outside coordinates to `false`. -/
def decodeBitboard (W H g : ℕ) (p : ℤ × ℤ) : Bool :=
  if 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H then
    g.testBit (p.2.toNat * W + p.1.toNat)
  else
    false

/-- Definitional unfolding of `decodeBitboard`. -/
theorem decodeBitboard_def (W H g : ℕ) (p : ℤ × ℤ) :
    decodeBitboard W H g p =
      if 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H then
        g.testBit (p.2.toNat * W + p.1.toNat)
      else
        false := rfl

@[simp, grind =]
theorem decodeBitboard_zero (W H : ℕ) (p : ℤ × ℤ) : decodeBitboard W H 0 p = false := by
  simp only [decodeBitboard_def, Nat.zero_testBit, ite_self]

/-- Inside the `[0, W) × [0, H)` window, `decodeBitboard` reads bit `p.2.toNat * W + p.1.toNat`. -/
theorem decodeBitboard_apply_of_mem {W H g : ℕ} {p : ℤ × ℤ}
    (hp : 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H) :
    decodeBitboard W H g p = g.testBit (p.2.toNat * W + p.1.toNat) := by
  simp only [decodeBitboard_def, hp, and_self, ↓reduceIte]

/-- Outside `[0, W) × [0, H)`, `decodeBitboard` evaluates to `false`. -/
theorem decodeBitboard_apply_of_not_mem {W H g : ℕ} {p : ℤ × ℤ}
    (hp : ¬(0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H)) :
    decodeBitboard W H g p = false := by
  simp only [decodeBitboard_def, hp, ↓reduceIte]

/-- Every decoded bitboard has finite live support in `ℤ × ℤ`. -/
theorem decodeBitboard_finite (W H g : ℕ) : {p | decodeBitboard W H g p = true}.Finite := by
  refine ((Finset.Ico (0 : ℤ) W ×ˢ Finset.Ico (0 : ℤ) H).finite_toSet).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp
  by_cases hmem : 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H
  · simp only [Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Set.mem_Ico]
    exact ⟨⟨hmem.1, hmem.2.1⟩, ⟨hmem.2.2.1, hmem.2.2.2⟩⟩
  · rw [decodeBitboard_apply_of_not_mem hmem] at hp
    exact absurd hp Bool.false_ne_true

private lemma testBit_eq_false_of_not_interior {W H g k : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g)
    (hk : ¬(1 ≤ k / W ∧ k / W + 1 < H ∧ 1 ≤ k % W ∧ k % W + 1 < W)) :
    g.testBit k = false := by
  cases hb : g.testBit k
  · rfl
  · exact absurd ((and_interiorMask_eq_self_iff hW hH).mp hg k hb) hk

/-- Any positive interior-masked bitboard decodes to a configuration with at least one live cell. -/
theorem decodeBitboard_nonempty_of_and_eq {W H g : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g) (hpos : 0 < g) :
    ∃ p, decodeBitboard W H g p = true := by
  have hk : g.testBit g.log2 = true := Nat.testBit_log2 (Nat.ne_of_gt hpos)
  obtain ⟨hy1, hy2, hx1, hx2⟩ := (and_interiorMask_eq_self_iff hW hH).mp hg g.log2 hk
  refine ⟨((g.log2 % W : ℕ), (g.log2 / W : ℕ)), ?_⟩
  rw [decodeBitboard_apply_of_mem (by omega)]
  simp only [Int.toNat_natCast]
  rwa [Nat.mul_comm, Nat.div_add_mod]

/-- `decodeBitboard W H` is injective on interior-masked bitboards. -/
theorem decodeBitboard_injective_of_and_eq {W H g₁ g₂ : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg₁ : g₁ &&& interiorMask W H = g₁) (hg₂ : g₂ &&& interiorMask W H = g₂)
    (hdec : decodeBitboard W H g₁ = decodeBitboard W H g₂) :
    g₁ = g₂ := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hint : 1 ≤ k / W ∧ k / W + 1 < H ∧ 1 ≤ k % W ∧ k % W + 1 < W
  · let p : ℤ × ℤ := ((k % W : ℕ), (k / W : ℕ))
    have hp : 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H := by dsimp only [p]; omega
    have heval := congrFun hdec p
    rw [decodeBitboard_apply_of_mem hp, decodeBitboard_apply_of_mem hp] at heval
    dsimp only [p] at heval; simp only [Int.toNat_natCast] at heval
    rwa [Nat.mul_comm, Nat.div_add_mod] at heval
  · rw [testBit_eq_false_of_not_interior hW hH hg₁ hint,
      testBit_eq_false_of_not_interior hW hH hg₂ hint]

end Decode

section Soundness

private lemma fullAdder_spec (a b c : Bool) :
    ((a ^^ c) ^^ b).toNat + 2 * ((a && c) || ((a ^^ c) && b)).toNat =
      a.toNat + b.toNat + c.toNat := by cases a <;> cases b <;> cases c <;> rfl

private lemma halfAdder_spec (a c : Bool) :
    (a ^^ c).toNat + 2 * (a && c).toNat = a.toNat + c.toNat := by cases a <;> cases c <;> rfl

private lemma b3s23_combiner_spec (s0 k1 s1 k2 g0 : Bool) :
    let x := (k1 ^^ s1) && (s0 || g0); let c := s0.toNat + 2 * (k1.toNat + s1.toNat) + 4 * k2.toNat
    (x ^^ (x && k2)) = if g0 then decide (c = 2 ∨ c = 3) else decide (c = 3) := by
  cases s0 <;> cases k1 <;> cases s1 <;> cases k2 <;> cases g0 <;> rfl

private lemma guard_fullAdder0 (d a b c : Bool) :
    (d && ((a ^^ c) ^^ b)) = (((d && a) ^^ (d && c)) ^^ (d && b)) := by
  cases d <;> cases a <;> cases b <;> cases c <;> rfl

private lemma guard_fullAdder1 (d a b c : Bool) :
    (d && ((a && c) || ((a ^^ c) && b))) =
      (((d && a) && (d && c)) || (((d && a) ^^ (d && c)) && (d && b))) := by
  cases d <;> cases a <;> cases b <;> cases c <;> rfl

private lemma bool_toNat_eq_ite (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl

private def bitboardCircuit (b_mm b_0m b_pm b_m0 b_00 b_p0 b_mp b_0p b_pp : Bool) : Bool :=
  let hu0 := (b_mp ^^ b_pp) ^^ b_0p; let hu1 := (b_mp && b_pp) || ((b_mp ^^ b_pp) && b_0p)
  let hd0 := (b_mm ^^ b_pm) ^^ b_0m; let hd1 := (b_mm && b_pm) || ((b_mm ^^ b_pm) && b_0m)
  let p0 := b_m0 ^^ b_p0; let p1 := b_m0 && b_p0
  let t0 := hu0 ^^ hd0; let s0 := t0 ^^ p0; let k1 := (hu0 && hd0) || (t0 && p0)
  let t1 := hu1 ^^ hd1; let s1 := t1 ^^ p1; let k2 := (hu1 && hd1) || (t1 && p1)
  let x := (k1 ^^ s1) && (s0 || b_00); x ^^ (x && k2)

private lemma bitboardCircuit_eq_b3s23 (b_mm b_0m b_pm b_m0 b_00 b_p0 b_mp b_0p b_pp : Bool) :
    let c := b_mm.toNat + b_0m.toNat + b_pm.toNat + b_m0.toNat + b_p0.toNat +
      b_mp.toNat + b_0p.toNat + b_pp.toNat
    bitboardCircuit b_mm b_0m b_pm b_m0 b_00 b_p0 b_mp b_0p b_pp =
      if b_00 then decide (c = 2 ∨ c = 3) else decide (c = 3) := by
  dsimp only [bitboardCircuit]
  let hu0 := (b_mp ^^ b_pp) ^^ b_0p; let hu1 := (b_mp && b_pp) || ((b_mp ^^ b_pp) && b_0p)
  let hd0 := (b_mm ^^ b_pm) ^^ b_0m; let hd1 := (b_mm && b_pm) || ((b_mm ^^ b_pm) && b_0m)
  let p0 := b_m0 ^^ b_p0; let p1 := b_m0 && b_p0
  let s0 := (hu0 ^^ hd0) ^^ p0; let k1 := (hu0 && hd0) || ((hu0 ^^ hd0) && p0)
  let s1 := (hu1 ^^ hd1) ^^ p1; let k2 := (hu1 && hd1) || ((hu1 ^^ hd1) && p1)
  have hcount : b_mm.toNat + b_0m.toNat + b_pm.toNat + b_m0.toNat +
      b_p0.toNat + b_mp.toNat + b_0p.toNat + b_pp.toNat =
      s0.toNat + 2 * (k1.toNat + s1.toNat) + 4 * k2.toNat := by
    have h_u := fullAdder_spec b_mp b_0p b_pp; have h_d := fullAdder_spec b_mm b_0m b_pm
    have h_m := halfAdder_spec b_m0 b_p0
    have h_0 := fullAdder_spec hu0 p0 hd0; have h_1 := fullAdder_spec hu1 p1 hd1
    dsimp only [hu0, hu1, hd0, hd1, p0, p1, s0, k1, s1, k2] at h_0 h_1 ⊢; omega
  rw [hcount]; exact b3s23_combiner_spec s0 k1 s1 k2 b_00

private lemma testBit_bitboardStep_raw (W g k : ℕ) :
    let b_mm := decide (W ≤ k) && (decide (1 ≤ k - W) && g.testBit (k - W - 1))
    let b_0m := decide (W ≤ k) && g.testBit (k - W)
    let b_pm := decide (W ≤ k) && g.testBit (k - W + 1)
    let b_m0 := decide (1 ≤ k) && g.testBit (k - 1); let b_00 := g.testBit k
    let b_p0 := g.testBit (k + 1); let b_mp := decide (1 ≤ k + W) && g.testBit (k + W - 1)
    let b_0p := g.testBit (k + W); let b_pp := g.testBit (k + W + 1)
    let c := b_mm.toNat + b_0m.toNat + b_pm.toNat + b_m0.toNat +
      b_p0.toNat + b_mp.toNat + b_0p.toNat + b_pp.toNat
    (bitboardStep (2 ^ W) g).testBit k =
      if b_00 then decide (c = 2 ∨ c = 3) else decide (c = 3) := by
  dsimp only
  have hmul2 : ∀ m, (g * 2).testBit m = (decide (1 ≤ m) && g.testBit (m - 1)) := fun m ↦ by
    change (g * 2 ^ 1).testBit m = _; exact Nat.testBit_mul_two_pow g m 1
  rw [← bitboardCircuit_eq_b3s23]
  simp only [bitboardStep_def, bitboardCircuit, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two, hmul2,
    guard_fullAdder0, guard_fullAdder1]

private lemma decodeBitboard_eq_false_of_not_interior {W H g : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g) {q : ℤ × ℤ}
    (hq : ¬(1 ≤ q.1 ∧ q.1 + 1 < W ∧ 1 ≤ q.2 ∧ q.2 + 1 < H)) :
    decodeBitboard W H g q = false := by
  by_cases hmem : 0 ≤ q.1 ∧ q.1 < W ∧ 0 ≤ q.2 ∧ q.2 < H
  · rw [decodeBitboard_apply_of_mem hmem]
    refine testBit_eq_false_of_not_interior hW hH hg fun ⟨hy1, hy2, hx1, hx2⟩ ↦ hq ?_
    have hqx_lt : q.1.toNat < W := by omega
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < W), Nat.div_eq_of_lt hqx_lt,
      Nat.add_zero] at hy1 hy2
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hqx_lt] at hx1 hx2; omega
  · exact decodeBitboard_apply_of_not_mem hmem

private lemma mul_add_le_mul_of_lt {a b w : ℤ} (hw : 0 ≤ w) (hab : a < b) :
    a * w + w ≤ b * w := by
  simpa only [add_mul, one_mul] using Int.mul_le_mul_of_nonneg_right (by omega : a + 1 ≤ b) hw

private lemma neighbor_bit_eq_decodeBitboard {W H g : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g) {px py dx dy : ℤ}
    (hpx : 0 ≤ px ∧ px < W) (hdx : -1 ≤ dx ∧ dx ≤ 1) :
    decodeBitboard W H g (px + dx, py + dy) =
      (decide (0 ≤ (py + dy) * (W : ℤ) + (px + dx)) &&
        g.testBit ((py + dy) * (W : ℤ) + (px + dx)).toNat) := by
  set qx := px + dx; set qy := py + dy; set z : ℤ := qy * (W : ℤ) + qx
  by_cases hq : 0 ≤ qx ∧ qx < W ∧ 0 ≤ qy ∧ qy < H
  · rw [decodeBitboard_apply_of_mem hq]
    have hz : 0 ≤ z := by have := Int.mul_nonneg hq.2.2.1 (by omega : (0 : ℤ) ≤ W); omega
    have hznat : z.toNat = qy.toNat * W + qx.toNat := by
      have hcast : (z.toNat : ℤ) = ((qy.toNat * W + qx.toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hz, Nat.cast_add, Nat.cast_mul,
          Int.toNat_of_nonneg hq.2.2.1, Int.toNat_of_nonneg hq.1]
      exact Int.ofNat.inj hcast
    simp only [hz, decide_true, Bool.true_and, hznat]
  · rw [decodeBitboard_apply_of_not_mem hq]
    by_cases hz : 0 ≤ z
    · simp only [hz, decide_true, Bool.true_and]
      refine (testBit_eq_false_of_not_interior (k := z.toNat) hW hH hg
        fun ⟨hy1, hy2, hx1, hx2⟩ ↦ hq ?_).symm
      let ry : ℤ := (z.toNat / W : ℕ); let rx : ℤ := (z.toNat % W : ℕ)
      have hdecomp : ry * (W : ℤ) + rx = qy * (W : ℤ) + qx := by
        have hcast : ((z.toNat / W * W + z.toNat % W : ℕ) : ℤ) = (z.toNat : ℤ) :=
          congrArg Nat.cast (by rw [Nat.mul_comm]; exact Nat.div_add_mod z.toNat W)
        rwa [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hz] at hcast
      have hry_le : qy ≤ ry := by
        by_contra hlt; have := mul_add_le_mul_of_lt (by omega : (0 : ℤ) ≤ W) (by omega : ry < qy)
        omega
      have hqy_le : ry ≤ qy := by
        by_contra hlt; have := mul_add_le_mul_of_lt (by omega : (0 : ℤ) ≤ W) (by omega : qy < ry)
        omega
      have hyeq : qy = ry := by omega
      have hxeq : qx = rx := by rw [hyeq] at hdecomp; omega
      omega
    · simp only [hz, decide_false, Bool.false_and]

private lemma decodeBitboard_neighbor_add {W H g : ℕ} (k δ : ℕ) (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g) {px py dx dy : ℤ}
    (hpx : 0 ≤ px ∧ px < W) (hdx : -1 ≤ dx ∧ dx ≤ 1)
    (hz : (py + dy) * (W : ℤ) + (px + dx) = (k : ℤ) + (δ : ℤ)) :
    decodeBitboard W H g (px + dx, py + dy) = g.testBit (k + δ) := by
  rw [neighbor_bit_eq_decodeBitboard hW hH hg hpx hdx, hz]
  have hpos : 0 ≤ (k : ℤ) + (δ : ℤ) := by omega
  simp only [hpos, decide_true, Bool.true_and, show ((k : ℤ) + (δ : ℤ)).toNat = k + δ by omega]

private lemma decodeBitboard_neighbor_sub {W H g : ℕ} (k δ : ℕ) (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g) {px py dx dy : ℤ}
    (hpx : 0 ≤ px ∧ px < W) (hdx : -1 ≤ dx ∧ dx ≤ 1)
    (hz : (py + dy) * (W : ℤ) + (px + dx) = (k : ℤ) - (δ : ℤ)) :
    decodeBitboard W H g (px + dx, py + dy) = (decide (δ ≤ k) && g.testBit (k - δ)) := by
  rw [neighbor_bit_eq_decodeBitboard hW hH hg hpx hdx, hz]
  by_cases hle : δ ≤ k
  · have hpos : 0 ≤ (k : ℤ) - (δ : ℤ) := by omega
    simp only [hle, hpos, decide_true, Bool.true_and,
      show ((k : ℤ) - (δ : ℤ)).toNat = k - δ by omega]
  · have hneg : ¬(0 ≤ (k : ℤ) - (δ : ℤ)) := by omega
    simp only [hle, hneg, decide_false, Bool.false_and]

/-- **Soundness of `bitboardStep`**: for `3 ≤ W`, `3 ≤ H`, and any interior-masked bitboard `g`,
decoding `bitboardStep (2 ^ W) g` at any coordinate `p : ℤ × ℤ` computes the exact `B3/S23` local
transition from the eight Moore neighbors of `decodeBitboard W H g`. -/
theorem decodeBitboard_bitboardStep {W H g : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g) (p : ℤ × ℤ) :
    let x := decodeBitboard W H g
    let c := (if x (p.1 - 1, p.2 - 1) then 1 else 0) + (if x (p.1, p.2 - 1) then 1 else 0) +
      (if x (p.1 + 1, p.2 - 1) then 1 else 0) + (if x (p.1 - 1, p.2) then 1 else 0) +
      (if x (p.1 + 1, p.2) then 1 else 0) + (if x (p.1 - 1, p.2 + 1) then 1 else 0) +
      (if x (p.1, p.2 + 1) then 1 else 0) + (if x (p.1 + 1, p.2 + 1) then 1 else 0)
    decodeBitboard W H (bitboardStep (2 ^ W) g) p =
      if x p then decide (c = 2 ∨ c = 3) else decide (c = 3) := by
  dsimp only
  by_cases hp : 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H
  · rw [decodeBitboard_apply_of_mem hp, testBit_bitboardStep_raw]
    set k := p.2.toNat * W + p.1.toNat
    have hpx : 0 ≤ p.1 ∧ p.1 < W := ⟨hp.1, hp.2.1⟩
    have hk_cast : p.2 * (W : ℤ) + p.1 = (k : ℤ) := by
      dsimp only [k]
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp.2.2.1, Int.toNat_of_nonneg hp.1]
    have hx_00 : decodeBitboard W H g p = g.testBit k := decodeBitboard_apply_of_mem hp
    have hx_mm : decodeBitboard W H g (p.1 - 1, p.2 - 1) =
        (decide (W ≤ k) && (decide (1 ≤ k - W) && g.testBit (k - W - 1))) := by
      rw [show (p.1 - 1, p.2 - 1) = (p.1 + -1, p.2 + -1) by rfl,
        decodeBitboard_neighbor_sub k (W + 1) hW hH hg hpx (by omega)
          (by simp only [add_mul, neg_mul, one_mul, Nat.cast_add, Nat.cast_one]; omega)]
      have hdec : decide (W + 1 ≤ k) = (decide (W ≤ k) && decide (1 ≤ k - W)) := by
        by_cases h1 : W + 1 ≤ k
        · simp only [h1, show W ≤ k by omega, show 1 ≤ k - W by omega, decide_true, Bool.and_self]
        · rw [decide_eq_false h1]; symm
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
      rw [hdec, Bool.and_assoc, Nat.sub_sub]
    have hx_0m : decodeBitboard W H g (p.1, p.2 - 1) = (decide (W ≤ k) && g.testBit (k - W)) := by
      rw [show (p.1, p.2 - 1) = (p.1 + 0, p.2 + -1) by simp only [add_zero]; rfl]
      exact decodeBitboard_neighbor_sub k W hW hH hg hpx (by omega)
        (by simp only [add_mul, neg_mul, one_mul, add_zero]; omega)
    have hx_pm : decodeBitboard W H g (p.1 + 1, p.2 - 1) =
        (decide (W ≤ k) && g.testBit (k - W + 1)) := by
      rw [show (p.1 + 1, p.2 - 1) = (p.1 + 1, p.2 + -1) by rfl,
        neighbor_bit_eq_decodeBitboard hW hH hg hpx (by omega),
        show (p.2 + -1) * (W : ℤ) + (p.1 + 1) = (k : ℤ) - (W : ℤ) + 1 by
          simp only [add_mul, neg_mul, one_mul]; omega]
      by_cases h1 : W ≤ k
      · have hpos : 0 ≤ (k : ℤ) - (W : ℤ) + 1 := by omega
        simp only [h1, hpos, decide_true, Bool.true_and,
          show ((k : ℤ) - (W : ℤ) + 1).toNat = k - W + 1 by omega]
      · by_cases hk1 : k + 1 = W
        · have hg0 : g.testBit 0 = false :=
            testBit_eq_false_of_not_interior hW hH hg (by rw [Nat.zero_div]; omega)
          simp only [show (k : ℤ) - (W : ℤ) + 1 = 0 by omega, le_refl, decide_true,
            Int.toNat_zero, hg0, h1, decide_false, Bool.false_and, Bool.and_false]
        · have hneg : ¬(0 ≤ (k : ℤ) - (W : ℤ) + 1) := by omega
          simp only [h1, hneg, decide_false, Bool.false_and]
    have hx_m0 : decodeBitboard W H g (p.1 - 1, p.2) = (decide (1 ≤ k) && g.testBit (k - 1)) := by
      rw [show (p.1 - 1, p.2) = (p.1 + -1, p.2 + 0) by simp only [add_zero]; rfl]
      exact decodeBitboard_neighbor_sub k 1 hW hH hg hpx (by omega)
        (by simp only [add_zero, Nat.cast_one]; omega)
    have hx_p0 : decodeBitboard W H g (p.1 + 1, p.2) = g.testBit (k + 1) := by
      rw [show (p.1 + 1, p.2) = (p.1 + 1, p.2 + 0) by simp only [add_zero]]
      exact decodeBitboard_neighbor_add k 1 hW hH hg hpx (by omega)
        (by simp only [add_zero, Nat.cast_one]; omega)
    have hx_mp : decodeBitboard W H g (p.1 - 1, p.2 + 1) =
        (decide (1 ≤ k + W) && g.testBit (k + W - 1)) := by
      rw [show (p.1 - 1, p.2 + 1) = (p.1 + -1, p.2 + 1) by rfl,
        decodeBitboard_neighbor_add k (W - 1) hW hH hg hpx (by omega)
          (by simp only [add_mul, one_mul, Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_one]; omega)]
      have h1 : 1 ≤ k + W := by omega
      simp only [h1, decide_true, Bool.true_and]; rw [show k + (W - 1) = k + W - 1 by omega]
    have hx_0p : decodeBitboard W H g (p.1, p.2 + 1) = g.testBit (k + W) := by
      rw [show (p.1, p.2 + 1) = (p.1 + 0, p.2 + 1) by simp only [add_zero]]
      exact decodeBitboard_neighbor_add k W hW hH hg hpx (by omega)
        (by simp only [add_mul, one_mul, add_zero]; omega)
    have hx_pp : decodeBitboard W H g (p.1 + 1, p.2 + 1) = g.testBit (k + W + 1) := by
      rw [decodeBitboard_neighbor_add k (W + 1) hW hH hg hpx (by omega)
        (by simp only [add_mul, one_mul, Nat.cast_add, Nat.cast_one]; omega),
        ← Nat.add_assoc k W 1]
    simp only [hx_00, hx_mm, hx_0m, hx_pm, hx_m0, hx_p0, hx_mp, hx_0p, hx_pp, bool_toNat_eq_ite]
  · rw [decodeBitboard_apply_of_not_mem hp, decodeBitboard_apply_of_not_mem hp]
    have hdead : ∀ dx dy : ℤ, -1 ≤ dx ∧ dx ≤ 1 → -1 ≤ dy ∧ dy ≤ 1 →
        decodeBitboard W H g (p.1 + dx, p.2 + dy) = false := fun dx dy hdx hdy ↦
      decodeBitboard_eq_false_of_not_interior hW hH hg (by dsimp only; omega)
    have h2 := hdead 0 (-1) (by omega) (by omega); have h4 := hdead (-1) 0 (by omega) (by omega)
    have h5 := hdead 1 0 (by omega) (by omega); have h7 := hdead 0 1 (by omega) (by omega)
    simp only [sub_eq_add_neg]; simp only [add_zero] at h2 h4 h5 h7
    rw [hdead (-1) (-1) (by omega) (by omega), h2, hdead 1 (-1) (by omega) (by omega), h4, h5,
      hdead (-1) 1 (by omega) (by omega), h7, hdead 1 1 (by omega) (by omega)]; rfl

/-- Any transition `F : (ℤ × ℤ → Bool) → ℤ × ℤ → Bool` agreeing with `bitboardStep (2 ^ W)` on all
interior-masked bitboards intertwines `safeBitboardIter`: whenever `n` guarded steps from `some g`
yield `some g'`, `F^[n] (decodeBitboard W H g) = decodeBitboard W H g'`, and for `0 < n` the
initial bitboard `g` satisfies `g &&& interiorMask W H = g`. -/
theorem iterate_decodeBitboard_of_safeBitboardIter {W H : ℕ}
    {F : (ℤ × ℤ → Bool) → ℤ × ℤ → Bool}
    (hF : ∀ g, g &&& interiorMask W H = g →
      F (decodeBitboard W H g) = decodeBitboard W H (bitboardStep (2 ^ W) g))
    {n g g' : ℕ}
    (hiter : safeBitboardIter (2 ^ W) (interiorMask W H) n (some g) = some g') :
    F^[n] (decodeBitboard W H g) = decodeBitboard W H g' ∧
      (0 < n → g &&& interiorMask W H = g) := by
  induction n generalizing g with
  | zero =>
    simp only [safeBitboardIter_zero, Option.some.injEq] at hiter; subst hiter
    exact ⟨rfl, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
  | succ n ih =>
    rw [safeBitboardIter_succ] at hiter
    by_cases hg : g &&& interiorMask W H = g
    · simp only [safeBitboardStep_some, hg, ↓reduceIte] at hiter
      rw [Function.iterate_succ_apply, hF g hg]
      exact ⟨(ih hiter).1, fun _ ↦ hg⟩
    · simp only [safeBitboardStep_some, hg, ↓reduceIte, safeBitboardIter_none, reduceCtorEq]
        at hiter

end Soundness

/-! ### Bridge to `conwayLife`, finite oscillators, and strict volatility -/

section ConwayLifeBridge

private lemma mooreNeighbors_eq_finset :
    mooreNeighbors =
      {(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)} := by
  rw [mooreNeighbors_def]; decide

private lemma mooreLiveCount_eq_sum (x : ℤ × ℤ → Bool) (p : ℤ × ℤ) :
    mooreLiveCount x p =
      (if x (p.1 - 1, p.2 - 1) then 1 else 0) + (if x (p.1, p.2 - 1) then 1 else 0) +
      (if x (p.1 + 1, p.2 - 1) then 1 else 0) + (if x (p.1 - 1, p.2) then 1 else 0) +
      (if x (p.1 + 1, p.2) then 1 else 0) + (if x (p.1 - 1, p.2 + 1) then 1 else 0) +
      (if x (p.1, p.2 + 1) then 1 else 0) + (if x (p.1 + 1, p.2 + 1) then 1 else 0) := by
  rcases p with ⟨px, py⟩
  rw [mooreLiveCount_def, Finset.card_filter, mooreNeighbors_eq_finset,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg, add_assoc]

/-- **Conway's Game of Life single-step bridge**: for `3 ≤ W`, `3 ≤ H`, and interior-masked `g`,
`conwayLife (decodeBitboard W H g)` equals `decodeBitboard W H (bitboardStep (2 ^ W) g)`. -/
theorem conwayLife_decodeBitboard {W H g : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hg : g &&& interiorMask W H = g) :
    conwayLife (decodeBitboard W H g) = decodeBitboard W H (bitboardStep (2 ^ W) g) := by
  funext p; rw [conwayLife_apply, decodeBitboard_bitboardStep hW hH hg p, mooreLiveCount_eq_sum]

/-- **Conway's Game of Life iterated bridge**: if `n` guarded bitboard steps from `some g` yield
`some g'`, then `conwayLife^[n] (decodeBitboard W H g) = decodeBitboard W H g'`. -/
theorem conwayLife_iterate_of_safeBitboardIter {W H n g g' : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hiter : safeBitboardIter (2 ^ W) (interiorMask W H) n (some g) = some g') :
    conwayLife^[n] (decodeBitboard W H g) = decodeBitboard W H g' :=
  (iterate_decodeBitboard_of_safeBitboardIter
    (fun _ hg ↦ conwayLife_decodeBitboard hW hH hg) hiter).1

/-- **Finite oscillator certificate**: if `0 < p`, `0 < g`, `safeBitboardIter` returns `some g` at
step `p`, and does not return `some g` at `p / q` for any prime `q ∣ p`, then `decodeBitboard W H g`
is a finite oscillator of `conwayLife` of exact period `p`. -/
theorem isFiniteOscillator_decodeBitboard_of_safeBitboardIter {W H p g : ℕ}
    (hW : 3 ≤ W) (hH : 3 ≤ H) (hp : 0 < p) (hg : 0 < g)
    (hper : safeBitboardIter (2 ^ W) (interiorMask W H) p (some g) = some g)
    (hne : ∀ q, Nat.Prime q → q ∣ p →
      safeBitboardIter (2 ^ W) (interiorMask W H) (p / q) (some g) ≠ some g) :
    IsFiniteOscillator conwayLife (decodeBitboard W H g) p := by
  have hg_mask : g &&& interiorMask W H = g :=
    (iterate_decodeBitboard_of_safeBitboardIter
      (fun _ h ↦ conwayLife_decodeBitboard hW hH h) hper).2 hp
  refine ⟨decodeBitboard_finite W H g, isOscillator_of_prime_dvd_ne
    (decodeBitboard_nonempty_of_and_eq hW hH hg_mask hg) hp
    (conwayLife_iterate_of_safeBitboardIter hW hH hper) fun q hq hdvd hfix ↦ ?_⟩
  obtain ⟨gm, hgm, hgm_mask⟩ := safeBitboardIter_eq_some_and_mask hper (Nat.div_le_self p q)
  have hgm_int : gm &&& interiorMask W H = gm := hgm_mask (Nat.div_lt_self hp hq.one_lt)
  rw [conwayLife_iterate_of_safeBitboardIter hW hH hgm] at hfix
  exact hne q hq hdvd (hgm ▸ congrArg some
    (decodeBitboard_injective_of_and_eq hW hH hgm_int hg_mask hfix))

/-- Collects the length-`n` orbit `[g, bitboardStep s g, ..., (bitboardStep s)^[n - 1] g]`. -/
def bitboardOrbit (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, g => g :: bitboardOrbit s n (bitboardStep s g)

@[simp, grind =] theorem bitboardOrbit_zero (s g : ℕ) : bitboardOrbit s 0 g = [] := rfl

@[simp, grind =] theorem bitboardOrbit_succ (s n g : ℕ) :
    bitboardOrbit s (n + 1) g = g :: bitboardOrbit s n (bitboardStep s g) := rfl

@[simp, grind =] theorem length_bitboardOrbit (s n g : ℕ) : (bitboardOrbit s n g).length = n := by
  induction n generalizing g with | zero => rfl | succ n ih => simp [bitboardOrbit_succ, ih]

@[simp, grind =] theorem getElem_bitboardOrbit {s n g i : ℕ}
    (hi : i < (bitboardOrbit s n g).length) :
    (bitboardOrbit s n g)[i] = (bitboardStep s)^[i] g := by
  induction n generalizing i g with
  | zero => cases hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [bitboardOrbit_succ, List.getElem_cons_succ, Function.iterate_succ_apply]
      exact ih (Nat.lt_of_succ_lt_succ (by simpa only [length_bitboardOrbit] using hi))

/-- Characterization of `bitboardOrbit` as mapping `(bitboardStep s)^[i] g` over `List.range n`. -/
theorem bitboardOrbit_def (s n g : ℕ) :
    bitboardOrbit s n g = (List.range n).map fun i ↦ (bitboardStep s)^[i] g := by
  refine List.ext_getElem (by simp only [length_bitboardOrbit, List.length_map,
    List.length_range]) fun i hi _ ↦ ?_
  simp only [getElem_bitboardOrbit hi, List.getElem_map, List.getElem_range]

private lemma safeBitboardIter_eq_some_iterate {s mask n g g' i : ℕ}
    (hiter : safeBitboardIter s mask n (some g) = some g') (hi : i ≤ n) :
    safeBitboardIter s mask i (some g) = some ((bitboardStep s)^[i] g) := by
  induction i generalizing n g with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [safeBitboardIter_succ] at hiter ⊢
      by_cases hg : g &&& mask = g
      · simp only [safeBitboardStep_some, hg, ↓reduceIte] at hiter ⊢
        rw [Function.iterate_succ_apply]; exact ih hiter (Nat.le_of_succ_le_succ hi)
      · simp only [safeBitboardStep_some, hg, ↓reduceIte, safeBitboardIter_none,
          reduceCtorEq] at hiter

/-- If `n` guarded steps from `some g` succeed with `some g'`, then for every `i < n`,
`safeBitboardIter s mask i (some g)` equals `some (bitboardOrbit s n g)[i]`. -/
theorem safeBitboardIter_getElem_bitboardOrbit {s mask n g g' i : ℕ}
    (hiter : safeBitboardIter s mask n (some g) = some g')
    (hi : i < (bitboardOrbit s n g).length) :
    safeBitboardIter s mask i (some g) = some (bitboardOrbit s n g)[i] := by
  rw [getElem_bitboardOrbit hi]
  exact safeBitboardIter_eq_some_iterate hiter (Nat.le_of_lt (length_bitboardOrbit s n g ▸ hi))

private lemma testBit_foldl_or_map {α : Type*} (l : List α) (f : α → ℕ) (init k : ℕ) :
    (l.foldl (fun acc x ↦ acc ||| f x) init).testBit k = true ↔
      init.testBit k = true ∨ ∃ x ∈ l, (f x).testBit k = true := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp, or_assoc]

/-- Bitwise OR of all bitboards appearing along an orbit `orb : List ℕ`. -/
def bitboardEverMask (orb : List ℕ) : ℕ := orb.foldl (· ||| ·) 0

/-- Definitional expansion of `bitboardEverMask`. -/
theorem bitboardEverMask_def (orb : List ℕ) : bitboardEverMask orb = orb.foldl (· ||| ·) 0 := rfl

@[simp, grind =] theorem bitboardEverMask_nil : bitboardEverMask [] = 0 := rfl

/-- Bit `k` of `bitboardEverMask orb` is set iff bit `k` is set in some entry of `orb`. -/
theorem testBit_bitboardEverMask_iff (orb : List ℕ) (k : ℕ) :
    (bitboardEverMask orb).testBit k = true ↔ ∃ g ∈ orb, g.testBit k = true := by
  change (orb.foldl (fun acc x ↦ acc ||| id x) 0).testBit k = true ↔ _
  rw [testBit_foldl_or_map]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, id_eq]

/-- Bitmask of bit positions `k` whose state changes after shifting by `d` steps modulo
`orb.length` at least once along the orbit `orb`. -/
def bitboardDiffMask (orb : List ℕ) (d : ℕ) : ℕ :=
  (List.range orb.length).foldl
    (fun acc i ↦ acc ||| (orb.getD i 0 ^^^ orb.getD ((i + d) % orb.length) 0)) 0

/-- Definitional expansion of `bitboardDiffMask`. -/
theorem bitboardDiffMask_def (orb : List ℕ) (d : ℕ) :
    bitboardDiffMask orb d = (List.range orb.length).foldl
      (fun acc i ↦ acc ||| (orb.getD i 0 ^^^ orb.getD ((i + d) % orb.length) 0)) 0 := rfl

@[simp, grind =] theorem bitboardDiffMask_nil (d : ℕ) : bitboardDiffMask [] d = 0 := rfl

private lemma bxor_eq_true (a b : Bool) : (a ^^ b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private lemma list_getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  induction l generalizing i with
  | nil => cases hi
  | cons _ _ ih => cases i with | zero => rfl | succ i => exact ih (Nat.succ_lt_succ_iff.mp hi)

/-- Bit `k` of `bitboardDiffMask orb d` is set iff some orbit index `i < orb.length` differs at
bit `k` from index `(i + d) % orb.length`. -/
theorem testBit_bitboardDiffMask_iff (orb : List ℕ) (d k : ℕ) :
    (bitboardDiffMask orb d).testBit k = true ↔
      ∃ (i : ℕ) (hi : i < orb.length),
        (orb[i]).testBit k ≠
          (orb[(i + d) % orb.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).testBit k := by
  rw [bitboardDiffMask_def, testBit_foldl_or_map]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, Nat.testBit_xor,
    bxor_eq_true]
  refine exists_congr fun i ↦ ⟨fun ⟨hi, hd⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hd⟩ ↦ ⟨hi, ?_⟩⟩
  · rwa [list_getD_eq_getElem hi, list_getD_eq_getElem (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))] at hd
  · rwa [list_getD_eq_getElem hi, list_getD_eq_getElem (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))]

/-- **Strict-volatility bitmask certificate**: if `decodeBitboard W H g` is a finite oscillator of
`conwayLife` of period `p` witnessed by `safeBitboardIter`, and for every prime divisor `q ∣ p`
every bit ever set in `bitboardOrbit (2 ^ W) p g` belongs to `bitboardDiffMask _ (p / q)`, then
`decodeBitboard W H g` is strictly volatile of period `p`. -/
theorem isStrictlyVolatile_decodeBitboard_of_check {W H p g : ℕ} (hW : 3 ≤ W) (hH : 3 ≤ H)
    (hosc : IsFiniteOscillator conwayLife (decodeBitboard W H g) p)
    (hper : safeBitboardIter (2 ^ W) (interiorMask W H) p (some g) = some g)
    (hcheck : ∀ q, Nat.Prime q → q ∣ p →
      (bitboardEverMask (bitboardOrbit (2 ^ W) p g) &&&
        bitboardDiffMask (bitboardOrbit (2 ^ W) p g) (p / q)) =
      bitboardEverMask (bitboardOrbit (2 ^ W) p g)) :
    IsStrictlyVolatile conwayLife (decodeBitboard W H g) p := by
  let x := decodeBitboard W H g; let orb := bitboardOrbit (2 ^ W) p g
  have hlen : orb.length = p := length_bitboardOrbit (2 ^ W) p g; have hp : 0 < p := hosc.2.pos
  have hmod : ∀ t : ℕ, conwayLife^[t] x = conwayLife^[t % p] x := fun t ↦ by
    conv_lhs => rw [← Nat.div_add_mod t p, add_comm, Function.iterate_add_apply,
      (hosc.2.periodic.mul_const (t / p)).eq]
  have horb_dec : ∀ (i : ℕ) (hi : i < orb.length), conwayLife^[i] x = decodeBitboard W H orb[i] :=
    fun i hi ↦ conwayLife_iterate_of_safeBitboardIter hW hH
      (safeBitboardIter_getElem_bitboardOrbit hper hi)
  refine ⟨hosc, fun c ⟨t₀, ht₀⟩ ↦ ?_⟩
  let seq : ℕ → Bool := fun t ↦ (conwayLife^[t] x) c
  have hper_seq : Function.Periodic seq p := fun t ↦ by
    dsimp only [seq]; rw [Function.iterate_add_apply, hosc.2.iterate_eq]
  have ht₀_lt : t₀ % p < orb.length := by rw [hlen]; exact Nat.mod_lt t₀ hp
  have ht₀' : decodeBitboard W H orb[t₀ % p] c = true := by
    rw [← horb_dec (t₀ % p) ht₀_lt, ← hmod t₀]; exact ht₀
  have hc_mem : 0 ≤ c.1 ∧ c.1 < W ∧ 0 ≤ c.2 ∧ c.2 < H := by
    by_contra hnot; rw [decodeBitboard_apply_of_not_mem hnot] at ht₀'
    exact absurd ht₀' Bool.false_ne_true
  let k := c.2.toNat * W + c.1.toNat
  have hseq_bit : ∀ (i : ℕ) (hi : i < orb.length), seq i = orb[i].testBit k := fun i hi ↦ by
    dsimp only [seq]; rw [horb_dec i hi, decodeBitboard_apply_of_mem hc_mem]
  have hever : (bitboardEverMask orb).testBit k = true := (testBit_bitboardEverMask_iff orb k).mpr
    ⟨orb[t₀ % p], List.mem_iff_getElem.mpr ⟨t₀ % p, ht₀_lt, rfl⟩,
      by rwa [decodeBitboard_apply_of_mem hc_mem] at ht₀'⟩
  refine ⟨hp, hper_seq, fun m hm hper_m ↦ ?_⟩
  let r := seqMinimalPeriod seq
  by_cases hrp : r = p
  · exact Nat.le_of_dvd hm (hrp ▸ periodic_iff_seqMinimalPeriod_dvd.mp hper_m)
  · rcases periodic_iff_seqMinimalPeriod_dvd.mp hper_seq with ⟨u, hu⟩
    have hu_gt : 1 < u := by
      have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu; omega
      have hu1 : u ≠ 1 := fun h1 ↦ hrp (by simp [h1] at hu; exact hu.symm); omega
    let q := u.minFac; have hq : q.Prime := Nat.minFac_prime (by omega)
    rcases Nat.minFac_dvd u with ⟨v, hv⟩
    have hp_eq : p = q * (r * v) := by rw [hu, hv]; ring
    have hdiv : p / q = r * v := by rw [hp_eq, Nat.mul_div_cancel_left _ hq.pos]
    have hdiff_bit : (bitboardDiffMask orb (p / q)).testBit k = true := by
      have hband := congrArg (fun n ↦ n.testBit k) (hcheck q hq ⟨r * v, hp_eq⟩)
      rwa [Nat.testBit_and, hever, Bool.true_and] at hband
    obtain ⟨i, hi, hne⟩ := (testBit_bitboardDiffMask_iff orb (p / q) k).mp hdiff_bit
    have hj : (i + p / q) % orb.length < orb.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
    have hseq_i := (periodic_iff_seqMinimalPeriod_dvd.mpr ⟨v, hdiv⟩) i
    have hseq_eq : seq (i + p / q) = seq ((i + p / q) % orb.length) := by
      dsimp only [seq]; rw [hlen, hmod (i + p / q)]
    rw [hseq_eq, hseq_bit i hi, hseq_bit ((i + p / q) % orb.length) hj] at hseq_i
    exact absurd hseq_i.symm hne

end ConwayLifeBridge

section Witnesses

/-- Horizontal `3 × 1` blinker centered at `(2, 2)` on a `5 × 5` bitboard (`y = 2, x ∈ {1, 2, 3}`,
row mask `2 + 4 + 8 = 14`). -/
def blinker5x5Horiz : ℕ := packRows (2 ^ 5) [0, 0, 14, 0, 0]

/-- Definitional unfolding of `blinker5x5Horiz`. -/
theorem blinker5x5Horiz_def : blinker5x5Horiz = packRows (2 ^ 5) [0, 0, 14, 0, 0] := rfl

/-- Vertical `1 × 3` blinker centered at `(2, 2)` on a `5 × 5` bitboard (`x = 2, y ∈ {1, 2, 3}`,
row mask `4`). -/
def blinker5x5Vert : ℕ := packRows (2 ^ 5) [0, 4, 4, 4, 0]

/-- Definitional unfolding of `blinker5x5Vert`. -/
theorem blinker5x5Vert_def : blinker5x5Vert = packRows (2 ^ 5) [0, 4, 4, 4, 0] := rfl

/-- Concrete `[Nontrivial]` sanity witness on a `5 × 5` bitboard: the horizontal `3 × 1` blinker
lies strictly inside `interiorMask 5 5`, steps at `t = 1` to the distinct vertical `1 × 3`
blinker (both as packed integers and as decoded `ℤ × ℤ → Bool` configurations), returns to its
initial state at `t = 2`, and evolves with period `2` for all `n : ℕ` under `safeBitboardIter`. -/
theorem blinker5x5_witness :
    blinker5x5Horiz &&& interiorMask 5 5 = blinker5x5Horiz ∧
      0 < blinker5x5Horiz ∧
      safeBitboardStep (2 ^ 5) (interiorMask 5 5) (some blinker5x5Horiz) =
        some blinker5x5Vert ∧
      blinker5x5Vert ≠ blinker5x5Horiz ∧
      decodeBitboard 5 5 blinker5x5Vert ≠ decodeBitboard 5 5 blinker5x5Horiz ∧
      safeBitboardIter (2 ^ 5) (interiorMask 5 5) 2 (some blinker5x5Horiz) =
        some blinker5x5Horiz ∧
      ∀ n, safeBitboardIter (2 ^ 5) (interiorMask 5 5) (n + 2) (some blinker5x5Horiz) =
        safeBitboardIter (2 ^ 5) (interiorMask 5 5) n (some blinker5x5Horiz) := by
  have hne : blinker5x5Vert ≠ blinker5x5Horiz := by decide
  have hdec_ne : decodeBitboard 5 5 blinker5x5Vert ≠ decodeBitboard 5 5 blinker5x5Horiz :=
    fun h ↦ hne (decodeBitboard_injective_of_and_eq (by omega) (by omega) rfl rfl h)
  have hstep2 : safeBitboardIter (2 ^ 5) (interiorMask 5 5) 2 (some blinker5x5Horiz) =
      some blinker5x5Horiz := rfl
  refine ⟨rfl, by decide, rfl, hne, hdec_ne, hstep2, fun n ↦ ?_⟩
  rw [Nat.add_comm n 2, safeBitboardIter_add, hstep2]

/-- `decodeBitboard 5 5 blinker5x5Horiz` is a finite oscillator of `conwayLife` of period `2`. -/
theorem isFiniteOscillator_decodeBitboard_blinker5x5 :
    IsFiniteOscillator conwayLife (decodeBitboard 5 5 blinker5x5Horiz) 2 := by
  refine isFiniteOscillator_decodeBitboard_of_safeBitboardIter (by decide) (by decide) (by decide)
    blinker5x5_witness.2.1 blinker5x5_witness.2.2.2.2.2.1 fun q hq hdvd ↦ ?_
  have hq2 : q = 2 := ((Nat.Prime.dvd_iff_eq Nat.prime_two hq.ne_one).mp hdvd).symm
  subst hq2
  rw [Nat.div_self (by decide), safeBitboardIter_succ, safeBitboardIter_zero,
    blinker5x5_witness.2.2.1]
  exact fun h ↦ blinker5x5_witness.2.2.2.1 (Option.some.inj h)

/-- Boundary-guard witness: a configuration with a live cell on row `0` (`g = 1`, cell `(0, 0)`)
fails the `interiorMask 5 5` check and is rejected with `none` by `safeBitboardStep`. -/
theorem safeBitboardStep_border_eq_none :
    safeBitboardStep (2 ^ 5) (interiorMask 5 5) (some 1) = none := rfl

end Witnesses

end Dynamics
