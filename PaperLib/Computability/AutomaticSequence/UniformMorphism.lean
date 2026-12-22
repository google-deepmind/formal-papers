module

public import TauCeti.Computability.AutomaticSequence

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Computability.AutomaticSequence.ReadingDirection

/-!
# Prolongable Uniform Morphisms and Cobham's Morphic Theorem

A `k`-uniform word morphism specification (`UniformMorphism k α`) assigns to each letter `a : α`
and digit `d : Fin k` the `d`-th symbol `φ.block a d` of a length-`k` word `φ.wordBlock a`.
Concatenation defines the word endomorphism `φ.expandWord : List α → List α`, the finite iterates
`φ.iterWord a₀ m = φ.expandWord^[m] [a₀]` of length `k ^ m`, and the morphic sequence
`φ.fixedPoint a₀ : ℕ → α` obtained by running `φ.block` from `a₀` on canonical base-`k` digits read
most significant digit first.

For `2 ≤ k` and `φ.IsProlongable a₀` (`φ.block a₀ 0 = a₀`), we establish self-similarity and the
unique fixed-point characterization (`eq_fixedPoint_iff`), prefix coherence of `φ.iterWord a₀ m`
(`getElem_iterWord`, `iterWord_isPrefix_succ`), **Cobham's uniform-morphism theorem**
(`isAutomatic_iff_exists_uniformMorphism`), morphism composition and block powers (`comp`, `pow`,
`fixedPoint_pow`), and the binary expansion-length parity witness (`digitsLengthParity`,
`not_exists_card_le_two_uniformMorphism_digitsLengthParity`) showing that adjoining a fresh
prolongable initial symbol in Cobham's construction is genuinely necessary.

## Main declarations

- `TauCeti.UniformMorphism`, `TauCeti.UniformMorphism.wordBlock`,
  `TauCeti.UniformMorphism.expandWord`, `TauCeti.UniformMorphism.toDFAO`.
- `TauCeti.UniformMorphism.IsProlongable`, `TauCeti.UniformMorphism.iterWord`,
  `TauCeti.UniformMorphism.fixedPoint`.
- `TauCeti.UniformMorphism.IsProlongable.fixedPoint_mul_add`,
  `TauCeti.UniformMorphism.IsProlongable.eq_fixedPoint_iff`,
  `TauCeti.UniformMorphism.IsProlongable.getElem_iterWord`,
  `TauCeti.UniformMorphism.IsProlongable.iterWord_isPrefix_succ`.
- `TauCeti.UniformMorphism.ofDFAO`, `TauCeti.UniformMorphism.isAutomatic_map_fixedPoint`,
  `TauCeti.IsAutomatic.exists_uniformMorphism`,
  `TauCeti.isAutomatic_iff_exists_uniformMorphism`.
- `TauCeti.UniformMorphism.comp`, `TauCeti.UniformMorphism.pow`,
  `TauCeti.UniformMorphism.IsProlongable.fixedPoint_pow`.
- `TauCeti.digitsLengthParity`, `TauCeti.isAutomatic_digitsLengthParity`,
  `TauCeti.not_exists_card_le_two_uniformMorphism_digitsLengthParity`,
  `TauCeti.not_exists_bool_uniformMorphism_digitsLengthParity`.

## References

* Zhi-Xiong Wen, Wen Wu, Jie-Meng Zhang, *On the regular sum-free sets*, arXiv:1405.6493 (2014)
  (source licensed under CC BY 3.0).
-/

public section

universe u v w

namespace TauCeti

/-- A **`k`-uniform word morphism specification** on an alphabet `α`, assigning to each letter
`a : α` and digit `d : Fin k` the `d`-th symbol `block a d : α` of the length-`k` block of `a`. -/
@[ext]
structure UniformMorphism (k : ℕ) (α : Type u) where
  /-- The `d`-th letter of the length-`k` block image of `a : α`. -/
  block : α → Fin k → α

namespace UniformMorphism

section WordAction

variable {k : ℕ} {α : Type u} {Δ : Type v} {Δ' : Type w}

/-- The length-`k` word `(φ.block a 0, …, φ.block a (k - 1))` assigned to `a : α` by `φ`. -/
def wordBlock (φ : UniformMorphism k α) (a : α) : List α :=
  (List.finRange k).map (φ.block a)

/-- Definitional unfolding of `UniformMorphism.wordBlock`. -/
theorem wordBlock_def (φ : UniformMorphism k α) (a : α) :
    φ.wordBlock a = (List.finRange k).map (φ.block a) := (rfl)

/-- Every single-letter image block of a `k`-uniform morphism has length `k`. -/
@[simp, grind =]
theorem length_wordBlock (φ : UniformMorphism k α) (a : α) : (φ.wordBlock a).length = k := by
  simp [wordBlock_def]

/-- The `i`-th symbol of `φ.wordBlock a` is `φ.block a ⟨i, …⟩`. -/
@[simp, grind =]
theorem getElem_wordBlock (φ : UniformMorphism k α) (a : α) (i : ℕ)
    (h : i < (φ.wordBlock a).length) :
    (φ.wordBlock a)[i] = φ.block a ⟨i, φ.length_wordBlock a ▸ h⟩ := by
  simp only [wordBlock_def, List.getElem_map, List.getElem_finRange]; rfl

/-- The word endomorphism `List α → List α` induced by `φ`, replacing each letter `a` of `w` with
the length-`k` block `φ.wordBlock a`. -/
def expandWord (φ : UniformMorphism k α) (w : List α) : List α :=
  w.flatMap φ.wordBlock

/-- Definitional unfolding of `UniformMorphism.expandWord`. -/
theorem expandWord_def (φ : UniformMorphism k α) (w : List α) :
    φ.expandWord w = w.flatMap φ.wordBlock := (rfl)

/-- Expanding the empty word produces the empty word. -/
@[simp, grind =]
theorem expandWord_nil (φ : UniformMorphism k α) : φ.expandWord [] = [] := (rfl)

/-- Expanding a cons word `a :: w` prepends `φ.wordBlock a` to `φ.expandWord w`. -/
@[simp, grind =]
theorem expandWord_cons (φ : UniformMorphism k α) (a : α) (w : List α) :
    φ.expandWord (a :: w) = φ.wordBlock a ++ φ.expandWord w := (rfl)

/-- Expanding a one-letter word `[a]` produces the single-letter block `φ.wordBlock a`. -/
theorem expandWord_singleton (φ : UniformMorphism k α) (a : α) :
    φ.expandWord [a] = φ.wordBlock a := by simp

/-- Word expansion is a monoid endomorphism of `List α` under concatenation. -/
@[simp, grind =]
theorem expandWord_append (φ : UniformMorphism k α) (u v : List α) :
    φ.expandWord (u ++ v) = φ.expandWord u ++ φ.expandWord v := by simp [expandWord_def]

/-- Expanding a word `w` under a `k`-uniform morphism multiplies its length by `k`. -/
@[simp, grind =]
theorem length_expandWord (φ : UniformMorphism k α) (w : List α) :
    (φ.expandWord w).length = k * w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [expandWord_cons, List.length_append, length_wordBlock, ih, List.length_cons]
    ring

/-- Any valid index `n < (φ.expandWord w).length` has quotient `n / k < w.length`. -/
theorem div_lt_length_of_lt_length_expandWord {φ : UniformMorphism k α} {w : List α} {n : ℕ}
    (hn : n < (φ.expandWord w).length) : n / k < w.length := by
  rw [φ.length_expandWord] at hn
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  exact (Nat.div_lt_iff_lt_mul hk0).2 (mul_comm k w.length ▸ hn)

/-- Any valid index `n < (φ.expandWord w).length` has remainder `n % k < k`. -/
theorem mod_lt_of_lt_length_expandWord {φ : UniformMorphism k α} {w : List α} {n : ℕ}
    (hn : n < (φ.expandWord w).length) : n % k < k := by
  rw [φ.length_expandWord] at hn
  exact Nat.mod_lt n (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn)

/-- The `n`-th symbol of `φ.expandWord w` is the `(n % k)`-th block symbol of `w[n / k]`. -/
theorem getElem_expandWord (φ : UniformMorphism k α) (w : List α) (n : ℕ)
    (hn : n < (φ.expandWord w).length) :
    (φ.expandWord w)[n] =
      φ.block (w[n / k]'(div_lt_length_of_lt_length_expandWord hn))
        ⟨n % k, mod_lt_of_lt_length_expandWord hn⟩ := by
  induction w generalizing n with
  | nil => simp at hn
  | cons a u ih =>
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
    have hlen_wb : (φ.wordBlock a).length = k := φ.length_wordBlock a
    by_cases hnk : n < k
    · have hn_wb : n < (φ.wordBlock a).length := hlen_wb.symm ▸ hnk
      have hhead : (φ.expandWord (a :: u))[n] = (φ.wordBlock a)[n]'hn_wb :=
        List.getElem_append_left hn_wb
      rw [hhead, φ.getElem_wordBlock]
      congr 1
      · simp [Nat.div_eq_of_lt hnk]
      · ext; exact (Nat.mod_eq_of_lt hnk).symm
    · have hkn : k ≤ n := not_lt.mp hnk
      have hn_sub : n - k < (φ.expandWord u).length := by
        rw [φ.length_expandWord, List.length_cons, Nat.mul_succ] at hn
        rw [φ.length_expandWord]; omega
      have hn_eq : n = n - k + k := (Nat.sub_add_cancel hkn).symm
      have htail :
          (φ.expandWord (a :: u))[n] =
            (φ.expandWord u)[n - (φ.wordBlock a).length]'(hlen_wb.symm ▸ hn_sub) :=
        List.getElem_append_right (hlen_wb.symm ▸ hkn)
      have htail' : (φ.expandWord (a :: u))[n] = (φ.expandWord u)[n - k]'hn_sub := by
        rw [htail]; congr 1; exact congrArg (n - ·) hlen_wb
      rw [htail', ih (n - k) hn_sub]
      congr 1
      · have hdiv : n / k = (n - k) / k + 1 := by
          conv_lhs => rw [hn_eq]
          exact Nat.add_div_right (n - k) hk0
        simp [hdiv]
      · ext
        change (n - k) % k = n % k
        conv_rhs => rw [hn_eq]
        exact (Nat.add_mod_right (n - k) k).symm

/-- View `(φ, a₀, τ)` as a deterministic automaton with output over `Fin k` with state type `α`. -/
def toDFAO (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) : DFAO (Fin k) α Δ :=
  ⟨φ.block, a₀, τ⟩

/-- Definitional unfolding of `UniformMorphism.toDFAO`. -/
theorem toDFAO_def (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) :
    φ.toDFAO a₀ τ = ⟨φ.block, a₀, τ⟩ := (rfl)

/-- Transition function of `φ.toDFAO a₀ τ` is `φ.block`. -/
@[simp, grind =]
theorem toDFAO_step (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) :
    (φ.toDFAO a₀ τ).step = φ.block := (rfl)

/-- Initial state of `φ.toDFAO a₀ τ` is `a₀`. -/
@[simp, grind =]
theorem toDFAO_start (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) :
    (φ.toDFAO a₀ τ).start = a₀ := (rfl)

/-- Output map of `φ.toDFAO a₀ τ` is `τ`. -/
@[simp, grind =]
theorem toDFAO_output (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) :
    (φ.toDFAO a₀ τ).output = τ := (rfl)

/-- Post-composing the output of `φ.toDFAO a₀ τ` with `f` gives `φ.toDFAO a₀ (f ∘ τ)`. -/
@[simp, grind =]
theorem mapOutput_toDFAO (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) (f : Δ → Δ') :
    (φ.toDFAO a₀ τ).mapOutput f = φ.toDFAO a₀ (f ∘ τ) := by
  ext <;> simp [Function.comp_def]

/-- Changing the coding map of `φ.toDFAO` is `DFAO.mapOutput` applied to `φ.toDFAO a₀ id`. -/
theorem toDFAO_eq_mapOutput (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) :
    φ.toDFAO a₀ τ = (φ.toDFAO a₀ id).mapOutput τ := by ext <;> simp

/-- The `m`-th iterated prefix word `φ.expandWord^[m] [a₀]` generated from `a₀` by `φ`. -/
def iterWord (φ : UniformMorphism k α) (a₀ : α) (m : ℕ) : List α :=
  φ.expandWord^[m] [a₀]

/-- Definitional unfolding of `UniformMorphism.iterWord`. -/
theorem iterWord_def (φ : UniformMorphism k α) (a₀ : α) (m : ℕ) :
    φ.iterWord a₀ m = φ.expandWord^[m] [a₀] := (rfl)

/-- The $0$-th iterated prefix word of `φ` at `a₀` is `[a₀]`. -/
@[simp, grind =]
theorem iterWord_zero (φ : UniformMorphism k α) (a₀ : α) : φ.iterWord a₀ 0 = [a₀] := (rfl)

/-- The first iterated word of `φ` at `a₀` is `φ.wordBlock a₀`. -/
theorem iterWord_one (φ : UniformMorphism k α) (a₀ : α) :
    φ.iterWord a₀ 1 = φ.wordBlock a₀ := by simp [iterWord_def]

/-- Applying one further morphism step to `φ.iterWord a₀ m` gives `φ.iterWord a₀ (m + 1)`. -/
theorem iterWord_succ (φ : UniformMorphism k α) (a₀ : α) (m : ℕ) :
    φ.iterWord a₀ (m + 1) = φ.expandWord (φ.iterWord a₀ m) :=
  Function.iterate_succ_apply' φ.expandWord m [a₀]

/-- Alternative unfolding of `φ.iterWord a₀ (m + 1)` applying `φ.expandWord^[m]` to
`φ.wordBlock a₀`. -/
theorem iterWord_succ' (φ : UniformMorphism k α) (a₀ : α) (m : ℕ) :
    φ.iterWord a₀ (m + 1) = φ.expandWord^[m] (φ.wordBlock a₀) := by
  rw [iterWord_def, Function.iterate_succ_apply, expandWord_singleton]

/-- The `m`-th iterated prefix word generated by a `k`-uniform morphism has length `k ^ m`. -/
@[simp, grind =]
theorem length_iterWord (φ : UniformMorphism k α) (a₀ : α) (m : ℕ) :
    (φ.iterWord a₀ m).length = k ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterWord_succ, length_expandWord, ih, pow_succ']

end WordAction

section ProlongableDefs

variable {k : ℕ} [NeZero k] {α : Type u} {Δ : Type v}

/-- A `k`-uniform morphism `φ` is **prolongable** at `a₀ : α` if `φ.block a₀ 0 = a₀`. -/
def IsProlongable (φ : UniformMorphism k α) (a₀ : α) : Prop :=
  φ.block a₀ 0 = a₀

/-- Definitional unfolding of `UniformMorphism.IsProlongable`. -/
theorem isProlongable_def (φ : UniformMorphism k α) (a₀ : α) :
    φ.IsProlongable a₀ = (φ.block a₀ 0 = a₀) := (rfl)

/-- Prolongability characterization: `φ` is prolongable at `a₀` iff `φ.block a₀ 0 = a₀`. -/
@[simp, grind =]
theorem isProlongable_iff (φ : UniformMorphism k α) (a₀ : α) :
    φ.IsProlongable a₀ ↔ φ.block a₀ 0 = a₀ := Iff.rfl

/-- Projection extracting `φ.block a₀ 0 = a₀` from `hφ : φ.IsProlongable a₀`. -/
theorem IsProlongable.block_zero {φ : UniformMorphism k α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) : φ.block a₀ 0 = a₀ := hφ

/-- The morphic sequence `ℕ → α` generated in base `k` from `a₀` by running `φ.toDFAO a₀ id` on
the reversed canonical base-`k` digits of `n` (most significant digit first). -/
def fixedPoint (φ : UniformMorphism k α) (a₀ : α) (n : ℕ) : α :=
  (φ.toDFAO a₀ id).eval (((Nat.digits k n).map (Fin.ofNat k)).reverse)

/-- Definitional unfolding of `UniformMorphism.fixedPoint`. -/
theorem fixedPoint_def (φ : UniformMorphism k α) (a₀ : α) (n : ℕ) :
    φ.fixedPoint a₀ n =
      (φ.toDFAO a₀ id).eval (((Nat.digits k n).map (Fin.ofNat k)).reverse) := (rfl)

/-- At `n = 0`, the canonical digit expansion is empty, so `φ.fixedPoint a₀ 0 = a₀`. -/
@[simp, grind =]
theorem fixedPoint_zero (φ : UniformMorphism k α) (a₀ : α) : φ.fixedPoint a₀ 0 = a₀ := by
  simp [fixedPoint_def]

/-- Running `φ.toDFAO a₀ τ` on the reversed base-`k` digits of `n` reaches `φ.fixedPoint a₀ n`. -/
theorem eval_toDFAO_digits_reverse (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ) (n : ℕ) :
    (φ.toDFAO a₀ τ).eval (((Nat.digits k n).map (Fin.ofNat k)).reverse) =
      φ.fixedPoint a₀ n := by
  rw [toDFAO_eq_mapOutput, DFAO.eval_mapOutput, ← fixedPoint_def]

end ProlongableDefs

section FixedPointProperties

variable {k : ℕ} [NeZero k] {α : Type u} {φ : UniformMorphism k α} {a₀ : α}

/-- **Self-similarity of the morphic fixed point**: for `2 ≤ k` and `φ` prolongable at `a₀`,
`φ.fixedPoint a₀ (k * n + d) = φ.block (φ.fixedPoint a₀ n) d` for all `n : ℕ` and `d : Fin k`. -/
theorem IsProlongable.fixedPoint_mul_add (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀)
    (d : Fin k) (n : ℕ) :
    φ.fixedPoint a₀ (k * n + d) = φ.block (φ.fixedPoint a₀ n) d := by
  by_cases h : (d : ℕ) = 0 ∧ n = 0
  · rcases h with ⟨hd0, rfl⟩
    obtain rfl : d = 0 := Fin.ext hd0
    simpa using hφ.block_zero.symm
  · have hdig : Nat.digits k (k * n + d) = (d : ℕ) :: Nat.digits k n := by
      rw [add_comm]
      exact Nat.digits_add k hk d n d.isLt (not_and_or.mp h)
    simp [fixedPoint_def, hdig]

/-- Specialization of `IsProlongable.fixedPoint_mul_add` at digit `0 : Fin k`. -/
theorem IsProlongable.fixedPoint_mul (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (n : ℕ) :
    φ.fixedPoint a₀ (k * n) = φ.block (φ.fixedPoint a₀ n) 0 := by
  simpa using hφ.fixedPoint_mul_add hk 0 n

/-- Euclidean-division form of self-similarity: for `2 ≤ k` and `φ` prolongable at `a₀`,
`φ.fixedPoint a₀ n` is obtained from `φ.fixedPoint a₀ (n / k)` at digit `n % k`. -/
theorem IsProlongable.fixedPoint_div_mod (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (n : ℕ) :
    φ.fixedPoint a₀ n =
      φ.block (φ.fixedPoint a₀ (n / k)) ⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩ := by
  conv_lhs => rw [← Nat.div_add_mod n k]
  exact hφ.fixedPoint_mul_add hk ⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩ (n / k)

/-- **Unique fixed-point characterization**: for `2 ≤ k` and `φ` prolongable at `a₀`, a sequence
`x : ℕ → α` equals `φ.fixedPoint a₀` if and only if `x 0 = a₀` and
`x (k * n + d) = φ.block (x n) d` for all `n : ℕ` and `d : Fin k`. -/
theorem IsProlongable.eq_fixedPoint_iff (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) {x : ℕ → α} :
    x = φ.fixedPoint a₀ ↔
      x 0 = a₀ ∧ ∀ (n : ℕ) (d : Fin k), x (k * n + d) = φ.block (x n) d := by
  constructor
  · rintro rfl
    exact ⟨φ.fixedPoint_zero a₀, fun n d ↦ hφ.fixedPoint_mul_add hk d n⟩
  · rintro ⟨hx0, hstep⟩
    funext m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [hx0, φ.fixedPoint_zero]
      · have hlt : m / k < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hk
        let d : Fin k := ⟨m % k, Nat.mod_lt m (NeZero.pos k)⟩
        calc
          x m = x (k * (m / k) + d) := congrArg x (Nat.div_add_mod m k).symm
          _ = φ.block (x (m / k)) d := hstep (m / k) d
          _ = φ.block (φ.fixedPoint a₀ (m / k)) d := by rw [ih (m / k) hlt]
          _ = φ.fixedPoint a₀ m := (hφ.fixedPoint_div_mod hk m).symm

/-- Every entry `(φ.iterWord a₀ m)[n]` of the `m`-th iterated prefix word (`n < k ^ m`) agrees
with the infinite fixed-point sequence `φ.fixedPoint a₀ n`. -/
theorem IsProlongable.getElem_iterWord (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (m : ℕ) {n : ℕ}
    (hn : n < (φ.iterWord a₀ m).length) :
    (φ.iterWord a₀ m)[n] = φ.fixedPoint a₀ n := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    simp
  | succ m ih =>
    have hn' : n < (φ.expandWord (φ.iterWord a₀ m)).length := by simpa [iterWord_succ] using hn
    have hdiv : n / k < (φ.iterWord a₀ m).length := div_lt_length_of_lt_length_expandWord hn'
    have hstep :
        (φ.iterWord a₀ (m + 1))[n] =
          φ.block ((φ.iterWord a₀ m)[n / k]'hdiv)
            ⟨n % k, mod_lt_of_lt_length_expandWord hn'⟩ := by
      simp only [iterWord_succ]
      exact φ.getElem_expandWord (φ.iterWord a₀ m) n hn'
    rw [hstep, ih hdiv]
    exact (hφ.fixedPoint_div_mod hk n).symm

/-- For `2 ≤ k` and `φ` prolongable at `a₀`, `φ.iterWord a₀ m` is the image of `List.range (k ^ m)`
under `φ.fixedPoint a₀`. -/
theorem IsProlongable.iterWord_eq_map_range (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (m : ℕ) :
    φ.iterWord a₀ m = (List.range (k ^ m)).map (φ.fixedPoint a₀) := by
  refine List.ext_getElem (by simp) fun n hn₁ _ ↦ ?_
  rw [hφ.getElem_iterWord hk m hn₁, List.getElem_map, List.getElem_range]

/-- Monotonicity of iterated prefix words: for `2 ≤ k`, `φ` prolongable at `a₀`, and `m₁ ≤ m₂`,
`φ.iterWord a₀ m₁` is a prefix of `φ.iterWord a₀ m₂`. -/
theorem IsProlongable.iterWord_isPrefix_of_le (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    φ.iterWord a₀ m₁ <+: φ.iterWord a₀ m₂ := by
  rw [hφ.iterWord_eq_map_range hk m₁, hφ.iterWord_eq_map_range hk m₂]
  have hpow : k ^ m₁ ≤ k ^ m₂ := Nat.pow_le_pow_right (by omega) h
  have hpref : List.range (k ^ m₁) <+: List.range (k ^ m₂) := by
    have htake : (List.range (k ^ m₂)).take (k ^ m₁) = List.range (k ^ m₁) := by
      rw [List.take_range, Nat.min_eq_left hpow]
    rw [← htake]
    exact ⟨(List.range (k ^ m₂)).drop (k ^ m₁),
      List.take_append_drop (k ^ m₁) (List.range (k ^ m₂))⟩
  exact hpref.map (φ.fixedPoint a₀)

/-- Prefix coherence of consecutive iterates: for `2 ≤ k` and `φ` prolongable at `a₀`,
`φ.iterWord a₀ m` is a prefix of `φ.iterWord a₀ (m + 1)`. -/
theorem IsProlongable.iterWord_isPrefix_succ (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (m : ℕ) :
    φ.iterWord a₀ m <+: φ.iterWord a₀ (m + 1) :=
  hφ.iterWord_isPrefix_of_le hk (Nat.le_succ m)

end FixedPointProperties

section AutomatonBridge

variable {k : ℕ} {α : Type u} {σ : Type u} {Δ : Type v} {Δ' : Type w}

/-- Adjoin a fresh initial letter `none` to the state type `σ` of `M : DFAO (Fin k) σ Δ`, fixing
`none` on digit `0` and following `M.step` from `M.start` on nonzero digits and from `some q` on
all digits. -/
def ofDFAO (M : DFAO (Fin k) σ Δ) : UniformMorphism k (Option σ) where
  block
    | none, d => if (d : ℕ) = 0 then none else some (M.step M.start d)
    | some q, d => some (M.step q d)

/-- Definitional unfolding of `UniformMorphism.ofDFAO`. -/
theorem ofDFAO_def (M : DFAO (Fin k) σ Δ) :
    ofDFAO M =
      ⟨fun x d ↦ match x with
        | none => if (d : ℕ) = 0 then none else some (M.step M.start d)
        | some q => some (M.step q d)⟩ := by ext (_ | _) _ <;> rfl

/-- On an existing state `some q`, `ofDFAO M` follows `M.step q d`. -/
@[simp, grind =]
theorem ofDFAO_block_some (M : DFAO (Fin k) σ Δ) (q : σ) (d : Fin k) :
    (ofDFAO M).block (some q) d = some (M.step q d) := (rfl)

/-- On digit `0`, `ofDFAO M` fixes the adjoined initial state `none`. -/
@[simp, grind =]
theorem ofDFAO_block_none_zero [NeZero k] (M : DFAO (Fin k) σ Δ) :
    (ofDFAO M).block none 0 = none := by simp [ofDFAO]

/-- On any nonzero digit `d`, `ofDFAO M` transitions from `none` to `some (M.step M.start d)`. -/
theorem ofDFAO_block_none_of_ne_zero (M : DFAO (Fin k) σ Δ) {d : Fin k} (hd : (d : ℕ) ≠ 0) :
    (ofDFAO M).block none d = some (M.step M.start d) := by simp [ofDFAO, hd]

/-- The adjoined-state morphism `ofDFAO M` is prolongable at `none`. -/
theorem isProlongable_ofDFAO [NeZero k] (M : DFAO (Fin k) σ Δ) :
    (ofDFAO M).IsProlongable none := by simp

/-- From any state `some q`, running `(ofDFAO M).toDFAO` on a digit word `u` tracks `M.evalFrom`. -/
@[simp]
theorem evalFrom_toDFAO_ofDFAO_some (M : DFAO (Fin k) σ Δ) (x₀ : Option σ) (τ : Option σ → Δ')
    (q : σ) (u : List (Fin k)) :
    ((ofDFAO M).toDFAO x₀ τ).evalFrom (some q) u = some (M.evalFrom q u) := by
  induction u generalizing q with
  | nil => simp
  | cons d u ih => simp [ih]

/-- For `2 ≤ k`, projecting `(ofDFAO M).fixedPoint none n` via `Option.getD · M.start` recovers
the state reached by `M` on the reversed canonical base-`k` digits of `n`. -/
theorem getD_fixedPoint_ofDFAO [NeZero k] (hk : 2 ≤ k) (M : DFAO (Fin k) σ Δ) (n : ℕ) :
    ((ofDFAO M).fixedPoint none n).getD M.start =
      M.eval (((Nat.digits k n).map (Fin.ofNat k)).reverse) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hL : Nat.digits k n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    let c : ℕ := (Nat.digits k n).getLast hL
    let init : List ℕ := (Nat.digits k n).dropLast
    have hdecomp : Nat.digits k n = init ++ [c] := (List.dropLast_append_getLast hL).symm
    have hc_lt : c < k := Nat.digits_lt_base hk (List.getLast_mem hL)
    let d₁ : Fin k := Fin.ofNat k c
    have hd₁ : (d₁ : ℕ) ≠ 0 := by
      simpa [d₁, Fin.val_ofNat, Nat.mod_eq_of_lt hc_lt] using Nat.getLast_digit_ne_zero k hn
    have hrev :
        ((Nat.digits k n).map (Fin.ofNat k)).reverse =
          d₁ :: (init.map (Fin.ofNat k)).reverse := by simp [hdecomp, d₁]
    rw [fixedPoint_def, hrev, DFAO.eval_cons, toDFAO_start, toDFAO_step,
      ofDFAO_block_none_of_ne_zero M hd₁, evalFrom_toDFAO_ofDFAO_some, Option.getD_some,
      ← DFAO.eval_cons]

/-- Over a finite alphabet `α`, every letter-to-letter coding `τ` of `φ.fixedPoint a₀` is
`k`-automatic. -/
theorem isAutomatic_map_fixedPoint [NeZero k] [Finite α] (φ : UniformMorphism k α) (a₀ : α)
    (τ : α → Δ) :
    IsAutomatic k fun n ↦ τ (φ.fixedPoint a₀ n) := by
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin α
  refine isAutomatic_iff_exists_dfao_reverse.mpr
    ⟨Fin m, inferInstance, DFAO.reindex g (φ.toDFAO a₀ τ), fun n ↦ ?_⟩
  rw [DFAO.output_eval_reindex, toDFAO_output, eval_toDFAO_digits_reverse]

/-- Over a finite alphabet `α`, the morphic sequence `φ.fixedPoint a₀` is `k`-automatic. -/
theorem isAutomatic_fixedPoint [NeZero k] [Finite α] (φ : UniformMorphism k α) (a₀ : α) :
    IsAutomatic k (φ.fixedPoint a₀) :=
  φ.isAutomatic_map_fixedPoint a₀ id

end AutomatonBridge

section Composition

variable {k l : ℕ} {α : Type u}

/-- Compose an `l`-uniform morphism `ψ` after a `k`-uniform morphism `φ`, forming the
`(k * l)`-uniform morphism whose block on `a` expands `φ.wordBlock a` under `ψ`. -/
def comp [NeZero l] (ψ : UniformMorphism l α) (φ : UniformMorphism k α) :
    UniformMorphism (k * l) α where
  block a d :=
    ψ.block (φ.block a ⟨(d : ℕ) / l, (Nat.div_lt_iff_lt_mul (NeZero.pos l)).2 d.isLt⟩)
      ⟨(d : ℕ) % l, Nat.mod_lt d (NeZero.pos l)⟩

/-- Definitional unfolding of `UniformMorphism.comp`. -/
theorem comp_def [NeZero l] (ψ : UniformMorphism l α) (φ : UniformMorphism k α) :
    ψ.comp φ =
      ⟨fun a d ↦
        ψ.block (φ.block a ⟨(d : ℕ) / l, (Nat.div_lt_iff_lt_mul (NeZero.pos l)).2 d.isLt⟩)
          ⟨(d : ℕ) % l, Nat.mod_lt d (NeZero.pos l)⟩⟩ := (rfl)

/-- Block-evaluation formula for `ψ.comp φ` splitting digit `d` by quotient and remainder modulo
`l`. -/
@[simp, grind =]
theorem comp_block [NeZero l] (ψ : UniformMorphism l α) (φ : UniformMorphism k α) (a : α)
    (d : Fin (k * l)) :
    (ψ.comp φ).block a d =
      ψ.block (φ.block a ⟨(d : ℕ) / l, (Nat.div_lt_iff_lt_mul (NeZero.pos l)).2 d.isLt⟩)
        ⟨(d : ℕ) % l, Nat.mod_lt d (NeZero.pos l)⟩ := (rfl)

/-- The single-letter block of `ψ.comp φ` on `a` equals `ψ.expandWord (φ.wordBlock a)`. -/
@[simp, grind =]
theorem wordBlock_comp [NeZero l] (ψ : UniformMorphism l α) (φ : UniformMorphism k α) (a : α) :
    (ψ.comp φ).wordBlock a = ψ.expandWord (φ.wordBlock a) := by
  refine List.ext_getElem (by simp [mul_comm]) fun d hd₁ hd₂ ↦ ?_
  rw [getElem_wordBlock, ψ.getElem_expandWord (φ.wordBlock a) d hd₂, φ.getElem_wordBlock,
    comp_block]

/-- Word expansion under `ψ.comp φ` is the composition `ψ.expandWord ∘ φ.expandWord`. -/
@[simp, grind =]
theorem expandWord_comp [NeZero l] (ψ : UniformMorphism l α) (φ : UniformMorphism k α)
    (w : List α) :
    (ψ.comp φ).expandWord w = ψ.expandWord (φ.expandWord w) := by
  induction w with
  | nil => simp
  | cons a u ih => simp [ih]

/-- If both `ψ` and `φ` are prolongable at `a₀`, then `ψ.comp φ` is prolongable at `a₀`. -/
theorem IsProlongable.comp [NeZero k] [NeZero l] {ψ : UniformMorphism l α}
    {φ : UniformMorphism k α} {a₀ : α} (hψ : ψ.IsProlongable a₀) (hφ : φ.IsProlongable a₀) :
    (ψ.comp φ).IsProlongable a₀ := by
  simp [hφ.block_zero, hψ.block_zero]

/-- The `m`-fold self-composition of a `k`-uniform morphism `φ`, yielding a `(k ^ m)`-uniform
morphism on `α`. -/
def pow [NeZero k] (φ : UniformMorphism k α) : (m : ℕ) → UniformMorphism (k ^ m) α
  | 0 => ⟨fun a _ ↦ a⟩
  | m + 1 => φ.comp (φ.pow m)

/-- The $0$-th block power `φ.pow 0` acts as the identity on letters. -/
@[simp, grind =]
theorem pow_zero_block [NeZero k] (φ : UniformMorphism k α) (a : α) (d : Fin (k ^ 0)) :
    (φ.pow 0).block a d = a := (rfl)

/-- Explicit block evaluation of `φ.pow (m + 1)` on `d : Fin (k ^ (m + 1))`. -/
theorem pow_succ_block [NeZero k] (φ : UniformMorphism k α) (m : ℕ) (a : α)
    (d : Fin (k ^ (m + 1))) :
    (φ.pow (m + 1)).block a d =
      φ.block ((φ.pow m).block a
        ⟨(d : ℕ) / k, (Nat.div_lt_iff_lt_mul (NeZero.pos k)).2 (_root_.pow_succ k m ▸ d.isLt)⟩)
        ⟨(d : ℕ) % k, Nat.mod_lt d (NeZero.pos k)⟩ := (rfl)

private theorem wordBlock_pow_zero [NeZero k] (φ : UniformMorphism k α) (a : α) :
    (φ.pow 0).wordBlock a = [a] := (rfl)

private theorem wordBlock_pow_succ [NeZero k] (φ : UniformMorphism k α) (m : ℕ) (a : α) :
    (φ.pow (m + 1)).wordBlock a = φ.expandWord ((φ.pow m).wordBlock a) := by
  refine List.ext_getElem (by simp [_root_.pow_succ, mul_comm]) fun d hd₁ hd₂ ↦ ?_
  rw [getElem_wordBlock, φ.getElem_expandWord ((φ.pow m).wordBlock a) d hd₂,
    (φ.pow m).getElem_wordBlock, pow_succ_block]

/-- Word expansion under `φ.pow m` equals `m`-fold iteration of `φ.expandWord`. -/
@[simp, grind =]
theorem expandWord_pow [NeZero k] (φ : UniformMorphism k α) (m : ℕ) (w : List α) :
    (φ.pow m).expandWord w = φ.expandWord^[m] w := by
  induction m generalizing w with
  | zero =>
    rw [Function.iterate_zero_apply]
    induction w with
    | nil => rfl
    | cons a u ih => rw [expandWord_cons, wordBlock_pow_zero, List.singleton_append, ih]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    induction w with
    | nil => rfl
    | cons a u ihw => simp [wordBlock_pow_succ, ihw]

/-- The single-letter block of `φ.pow m` at `a₀` is `φ.iterWord a₀ m`. -/
@[simp, grind =]
theorem wordBlock_pow [NeZero k] (φ : UniformMorphism k α) (a₀ : α) (m : ℕ) :
    (φ.pow m).wordBlock a₀ = φ.iterWord a₀ m := by
  rw [← expandWord_singleton, expandWord_pow, iterWord_def]

/-- Iterating `φ.pow m` `r` times produces `φ.iterWord a₀ (m * r)`. -/
theorem iterWord_pow [NeZero k] (φ : UniformMorphism k α) (a₀ : α) (m r : ℕ) :
    (φ.pow m).iterWord a₀ r = φ.iterWord a₀ (m * r) := by
  have heq : (φ.pow m).expandWord = φ.expandWord^[m] := funext (φ.expandWord_pow m)
  rw [iterWord_def, heq, ← Function.iterate_mul, iterWord_def]

/-- Every block power `φ.pow m` of a prolongable morphism `φ` at `a₀` remains prolongable at
`a₀`. -/
theorem IsProlongable.pow [NeZero k] {φ : UniformMorphism k α} {a₀ : α}
    (hφ : φ.IsProlongable a₀) (m : ℕ) : (φ.pow m).IsProlongable a₀ := by
  induction m with
  | zero => exact rfl
  | succ m ih => simp [isProlongable_iff, pow_succ_block, ih.block_zero, hφ.block_zero]

/-- Multi-digit self-similarity: for `2 ≤ k` and `φ` prolongable at `a₀`, `φ.fixedPoint a₀`
satisfies the `(k ^ m)`-uniform recurrence of `φ.pow m` for every `m : ℕ`. -/
theorem IsProlongable.fixedPoint_pow_mul_add [NeZero k] {φ : UniformMorphism k α} {a₀ : α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) (m n : ℕ) (d : Fin (k ^ m)) :
    φ.fixedPoint a₀ (k ^ m * n + d) = (φ.pow m).block (φ.fixedPoint a₀ n) d := by
  induction m generalizing n with
  | zero =>
    have hd0 : (d : ℕ) = 0 := Nat.lt_one_iff.mp d.isLt
    simp [hd0]
  | succ m ih =>
    let dv : ℕ := d
    let q : Fin (k ^ m) :=
      ⟨dv / k, (Nat.div_lt_iff_lt_mul (NeZero.pos k)).2 (_root_.pow_succ k m ▸ d.isLt)⟩
    let r : Fin k := ⟨dv % k, Nat.mod_lt dv (NeZero.pos k)⟩
    have hd_eq : k ^ (m + 1) * n + dv = k * (k ^ m * n + q) + r := by
      have hdiv : k * (q : ℕ) + (r : ℕ) = dv := Nat.div_add_mod dv k
      calc
        k ^ (m + 1) * n + dv = k ^ m * k * n + (k * (q : ℕ) + (r : ℕ)) := by
          rw [_root_.pow_succ, hdiv]
        _ = k * (k ^ m * n + q) + r := by ring
    change φ.fixedPoint a₀ (k ^ (m + 1) * n + dv) = _
    rw [hd_eq, hφ.fixedPoint_mul_add hk r (k ^ m * n + q), ih n q, pow_succ_block]

/-- For `2 ≤ k`, `0 < m`, and `φ` prolongable at `a₀`, the `m`-fold block power `φ.pow m` in base
`k ^ m` generates the exact same infinite fixed-point sequence as `φ` in base `k`. -/
theorem IsProlongable.fixedPoint_pow [NeZero k] {φ : UniformMorphism k α} {a₀ : α} {m : ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (hφ : φ.IsProlongable a₀) (n : ℕ) :
    (φ.pow m).fixedPoint a₀ n = φ.fixedPoint a₀ n := by
  have hkm : 2 ≤ k ^ m := hk.trans (Nat.le_self_pow hm.ne' k)
  have heq : φ.fixedPoint a₀ = (φ.pow m).fixedPoint a₀ :=
    ((hφ.pow m).eq_fixedPoint_iff hkm).mpr
      ⟨φ.fixedPoint_zero a₀, fun j d ↦ hφ.fixedPoint_pow_mul_add hk m j d⟩
  exact congrFun heq.symm n

end Composition

section Witnesses

/-- Every initial letter `a₀ : α` admits a prolongable `k`-uniform morphism. -/
theorem exists_isProlongable (k : ℕ) [NeZero k] {α : Type u} (a₀ : α) :
    ∃ φ : UniformMorphism k α, φ.IsProlongable a₀ := ⟨⟨fun a _ ↦ a⟩, rfl⟩

/-- On any nontrivial alphabet `α`, every initial letter `a₀ : α` admits a non-prolongable
`k`-uniform morphism. -/
theorem exists_not_isProlongable (k : ℕ) [NeZero k] {α : Type u} [Nontrivial α] (a₀ : α) :
    ∃ φ : UniformMorphism k α, ¬ φ.IsProlongable a₀ := by
  obtain ⟨b, hb⟩ := exists_ne a₀
  exact ⟨⟨fun _ _ ↦ b⟩, hb⟩

/-- Concrete prolongable `2`-uniform morphism on `Bool` whose fixed point starting at `false`
takes both Boolean values (`false` at `0` and `true` at `1`). -/
theorem exists_bool_isProlongable :
    ∃ φ : UniformMorphism 2 Bool,
      φ.IsProlongable false ∧ φ.fixedPoint false 0 = false ∧ φ.fixedPoint false 1 = true := by
  let φ : UniformMorphism 2 Bool := ⟨fun b d ↦ if (d : ℕ) = 0 then b else !b⟩
  have hφ : φ.IsProlongable false := by simp [φ]
  refine ⟨φ, hφ, φ.fixedPoint_zero false, ?_⟩
  simpa [φ] using hφ.fixedPoint_mul_add (by decide) 1 0

/-- Concrete non-prolongable `2`-uniform morphism on `Bool` (bit-flipping on every digit). -/
theorem exists_bool_not_isProlongable :
    ∃ φ : UniformMorphism 2 Bool, ¬ φ.IsProlongable false :=
  ⟨⟨fun b _ ↦ !b⟩, by simp⟩

end Witnesses

end UniformMorphism

section CobhamMorphism

variable {k : ℕ} [NeZero k] {Δ : Type u} {a : ℕ → Δ}

/-- Converse direction of Cobham's uniform-morphism theorem: for `2 ≤ k`, every `k`-automatic
sequence is the letter-to-letter coding of the fixed point of a prolongable `k`-uniform morphism
over a finite alphabet. -/
theorem IsAutomatic.exists_uniformMorphism (hk : 2 ≤ k) (ha : IsAutomatic k a) :
    ∃ (α : Type) (_ : Fintype α) (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ),
      φ.IsProlongable a₀ ∧ ∀ n, a n = τ (φ.fixedPoint a₀ n) := by
  obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff_exists_dfao_reverse.mp ha
  refine ⟨Option σ, inferInstance, UniformMorphism.ofDFAO M, none,
    fun x ↦ M.output (x.getD M.start), UniformMorphism.isProlongable_ofDFAO M, fun n ↦ ?_⟩
  rw [hM n]
  exact congrArg M.output (UniformMorphism.getD_fixedPoint_ofDFAO hk M n).symm

/-- **Cobham's uniform-morphism theorem** (1972): for `2 ≤ k`, a sequence `a : ℕ → Δ` is
`k`-automatic if and only if there exist a finite alphabet `α`, a `k`-uniform morphism
`φ : UniformMorphism k α` prolongable at an initial letter `a₀ : α`, and a coding `τ : α → Δ`
such that `a n = τ (φ.fixedPoint a₀ n)` for every `n : ℕ`. -/
theorem isAutomatic_iff_exists_uniformMorphism (hk : 2 ≤ k) :
    IsAutomatic k a ↔
      ∃ (α : Type) (_ : Fintype α) (φ : UniformMorphism k α) (a₀ : α) (τ : α → Δ),
        φ.IsProlongable a₀ ∧ ∀ n, a n = τ (φ.fixedPoint a₀ n) := by
  constructor
  · exact fun ha ↦ ha.exists_uniformMorphism hk
  · rintro ⟨α, _, φ, a₀, τ, -, h⟩
    convert φ.isAutomatic_map_fixedPoint a₀ τ with n
    exact h n

end CobhamMorphism

section DigitsLengthParity

/-- Parity of the canonical binary expansion length `(Nat.digits 2 n).length`, equal to `true`
precisely when `(Nat.digits 2 n).length % 2 = 1`. This `2`-automatic sequence witnesses that
adjoining a fresh prolongable initial symbol in Cobham's uniform-morphism construction cannot in
general be avoided over a `2`-letter alphabet. -/
def digitsLengthParity (n : ℕ) : Bool :=
  decide ((Nat.digits 2 n).length % 2 = 1)

/-- Definitional unfolding of `digitsLengthParity`. -/
theorem digitsLengthParity_def (n : ℕ) :
    digitsLengthParity n = decide ((Nat.digits 2 n).length % 2 = 1) := (rfl)

/-- Value of `digitsLengthParity` at $0$ (empty binary expansion, even length). -/
@[simp, grind =]
theorem digitsLengthParity_zero : digitsLengthParity 0 = false := by decide

/-- Value of `digitsLengthParity` at $1$ (binary expansion of length $1$). -/
@[simp, grind =]
theorem digitsLengthParity_one : digitsLengthParity 1 = true := by decide

/-- Value of `digitsLengthParity` at $2$ (binary expansion of length $2$). -/
@[simp, grind =]
theorem digitsLengthParity_two : digitsLengthParity 2 = false := by decide

/-- Value of `digitsLengthParity` at $4$ (binary expansion of length $3$). -/
@[simp, grind =]
theorem digitsLengthParity_four : digitsLengthParity 4 = true := by decide

/-- Multiplying a positive integer `n` by `2` prepends a least-significant zero bit in
`Nat.digits 2`, flipping `digitsLengthParity`. -/
@[simp, grind =]
theorem digitsLengthParity_two_mul_of_pos {n : ℕ} (hn : 0 < n) :
    digitsLengthParity (2 * n) = !digitsLengthParity n := by
  have hdig : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    simpa using Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn.ne')
  rw [digitsLengthParity_def, digitsLengthParity_def, hdig, List.length_cons]
  rcases Nat.mod_two_eq_zero_or_one (Nat.digits 2 n).length with h | h <;>
    rw [Nat.add_mod, h] <;> decide

/-- The binary expansion-length parity sequence `digitsLengthParity` is `2`-automatic, computed by
the `2`-state least-significant-digit-first automaton on `Bool` that flips state on every bit. -/
theorem isAutomatic_digitsLengthParity : IsAutomatic 2 digitsLengthParity := by
  let M : DFAO (Fin 2) Bool Bool := ⟨fun q _ ↦ !q, false, id⟩
  have heval (q : Bool) (w : List (Fin 2)) :
      M.evalFrom q w = if w.length % 2 = 1 then !q else q := by
    induction w generalizing q with
    | nil => simp
    | cons d u ih =>
      rw [DFAO.evalFrom_cons, List.length_cons]
      change M.evalFrom (!q) u = _
      rw [ih (!q), Bool.not_not]
      rcases Nat.mod_two_eq_zero_or_one u.length with h | h <;> rw [Nat.add_mod, h] <;> simp
  convert M.isAutomatic with n
  rw [digitsLengthParity_def, DFAO.eval_eq_evalFrom, heval, List.length_map]
  by_cases h : (Nat.digits 2 n).length % 2 = 1 <;> simp [M, h]

/-- No alphabet `α` of cardinality `Fintype.card α ≤ 2` admits a `2`-uniform morphism
`φ : UniformMorphism 2 α` prolongable at `a₀ : α` and a coding `τ : α → Bool` generating
`digitsLengthParity`: thus adjoining a fresh prolongable initial symbol in
`IsAutomatic.exists_uniformMorphism` is genuinely necessary. -/
theorem not_exists_card_le_two_uniformMorphism_digitsLengthParity {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 2) :
    ¬ ∃ (φ : UniformMorphism 2 α) (a₀ : α) (τ : α → Bool),
        φ.IsProlongable a₀ ∧ ∀ n, digitsLengthParity n = τ (φ.fixedPoint a₀ n) := by
  rintro ⟨φ, a₀, τ, hφ, h⟩
  let w : ℕ → α := φ.fixedPoint a₀
  have h0 : τ a₀ = false := by simpa [φ.fixedPoint_zero] using (h 0).symm
  have h1 : τ (w 1) = true := by simpa [w] using (h 1).symm
  have h2 : τ (w 2) = false := by simpa [w] using (h 2).symm
  have h4 : τ (w 4) = true := by simpa [w] using (h 4).symm
  have hw10 : w 1 ≠ a₀ := fun heq ↦ by rw [heq, h0] at h1; exact Bool.noConfusion h1
  have hw21 : w 2 ≠ w 1 := fun heq ↦ by rw [heq, h1] at h2; exact Bool.noConfusion h2
  let f : Fin 3 → α := fun i ↦
    match (i : ℕ) with
    | 0 => a₀
    | 1 => w 1
    | _ => w 2
  have hlt : Fintype.card α < Fintype.card (Fin 3) :=
    (Fintype.card_fin 3).symm ▸ Nat.lt_of_le_of_lt hcard (by decide)
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hw20 : w 2 = a₀ := by
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
    · exact absurd rfl hij
    · exact absurd hfij.symm hw10
    · exact hfij.symm
    · omega
    · exact absurd hfij hw10
    · exact absurd rfl hij
    · exact absurd hfij.symm hw21
    · omega
    · exact hfij
    · exact absurd hfij hw21
    · exact absurd rfl hij
    · omega
    all_goals omega
  have hw40 : w 4 = a₀ := by
    calc
      w 4 = φ.fixedPoint a₀ (2 * 2 + (0 : Fin 2)) := rfl
      _ = φ.block (w 2) 0 := hφ.fixedPoint_mul_add (by decide) 0 2
      _ = φ.block a₀ 0 := by rw [hw20]
      _ = a₀ := hφ.block_zero
  rw [hw40, h0] at h4
  exact Bool.noConfusion h4

/-- Although `digitsLengthParity : ℕ → Bool` is `2`-automatic, it cannot be presented as a coding
of the fixed point of any prolongable `2`-uniform morphism on `Bool`. -/
theorem not_exists_bool_uniformMorphism_digitsLengthParity :
    ¬ ∃ (φ : UniformMorphism 2 Bool) (a₀ : Bool) (τ : Bool → Bool),
        φ.IsProlongable a₀ ∧ ∀ n, digitsLengthParity n = τ (φ.fixedPoint a₀ n) :=
  not_exists_card_le_two_uniformMorphism_digitsLengthParity (by decide)

end DigitsLengthParity

/-- Sharpness of `2 ≤ k` in Cobham's theorem: in unary base `k = 1`, every prolongable `1`-uniform
morphism generates a constant fixed point, whereas `n ↦ n % 2` is `1`-automatic and nonconstant. -/
example {α : Type*} (φ : UniformMorphism 1 α) (a₀ : α) (hφ : φ.IsProlongable a₀) (n : ℕ) :
    φ.fixedPoint a₀ n = a₀ := by
  have hrep : ((List.replicate n 1).map (Fin.ofNat 1)).reverse = List.replicate n 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ', List.map_append, List.reverse_append, ih]; rfl
  have heval (m : ℕ) : (φ.toDFAO a₀ id).evalFrom a₀ (List.replicate m 0) = a₀ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, DFAO.evalFrom_cons, UniformMorphism.toDFAO_step, hφ.block_zero, ih]
  rw [UniformMorphism.fixedPoint_def, Nat.digits_one, hrep, DFAO.eval_eq_evalFrom,
    UniformMorphism.toDFAO_start, heval]

end TauCeti
