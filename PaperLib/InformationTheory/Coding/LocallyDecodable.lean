module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Locally Decodable Codes and Adaptive Oracle Query Algorithms

This module formalizes adaptive `r`-query oracle decoding algorithms (`OracleQueryAlg`) and
`(r, δ, ε)`-locally decodable codes (`LocallyDecodableDecoder` and `IsLocallyDecodableCode`)
over arbitrary alphabets, together with monotonicity laws, positive witnesses for systematic and
repetition codes, an injectivity obstruction, and a concrete negative witness.

## Main declarations

* `InformationTheory.OracleQueryAlg`: adaptive decision trees making at most `r` queries to an
  oracle `y : Fin N → A`, with constructors `OracleQueryAlg.output` and `OracleQueryAlg.query`.
* `InformationTheory.OracleQueryAlg.run`, `InformationTheory.OracleQueryAlg.queriesMade`,
  `InformationTheory.OracleQueryAlg.queriesMade_le`, `InformationTheory.OracleQueryAlg.castLE`,
  `InformationTheory.OracleQueryAlg.run_castLE`, `InformationTheory.OracleQueryAlg.ofOneQuery`,
  `InformationTheory.OracleQueryAlg.ofThreeQueries`,
  `InformationTheory.OracleQueryAlg.queriedCoords`: execution semantics, query-count bounds,
  budget weakening, single-query and three-query constructors, and query localization.
* `InformationTheory.LocallyDecodableDecoder`, `InformationTheory.IsLocallyDecodableCode`,
  `InformationTheory.isLocallyDecodableCode_def`, `InformationTheory.isLocallyDecodableCode_iff`:
  randomized adaptive `(r, δ, ε)`-local decoders with a finite nonempty coin space and the
  corresponding code predicate.
* `InformationTheory.IsLocallyDecodableCode.mono_query`,
  `InformationTheory.IsLocallyDecodableCode.mono_error`,
  `InformationTheory.IsLocallyDecodableCode.mono_dist`,
  `InformationTheory.IsLocallyDecodableCode.mono`: monotonicity in the query budget `r`, error
  tolerance `ε`, and corruption radius `δ`.
* `InformationTheory.isLocallyDecodableCode_of_zero_msg`,
  `InformationTheory.isLocallyDecodableCode_of_systematic`,
  `InformationTheory.isLocallyDecodableCode_zero_error_of_trivial`,
  `InformationTheory.isLocallyDecodableCode_repetition`,
  `InformationTheory.isLocallyDecodableCode_repetition_three`: positive witnesses for trivial,
  systematic, and repetition codes.
* `InformationTheory.not_isLocallyDecodableCode_of_exists_eq_ne`,
  `InformationTheory.IsLocallyDecodableCode.injective`,
  `InformationTheory.not_isLocallyDecodableCode_zero_query`,
  `InformationTheory.not_isLocallyDecodableCode_proj`,
  `InformationTheory.not_isLocallyDecodableCode_proj_zmod_two`,
  `InformationTheory.exists_not_isLocallyDecodableCode`: general obstructions and concrete
  negative witnesses.

## References

* Sidhant Saraogi, *Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector
  Families*, arXiv:2608.27859 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

/-! ### Adaptive oracle query algorithms -/

section OracleQueryAlg

universe u

/-- An adaptive oracle query algorithm over a codeword of length `N` and alphabet `A` that makes
**at most** `r` queries before outputting an element of `A`.

Using `output {r : ℕ}` allows early termination with fewer than `r` queries and remains inhabited
even when `N = 0`. -/
inductive OracleQueryAlg (N : ℕ) (A : Type u) : ℕ → Type u where
  /-- Terminate immediately and return `a : A` without making further queries. -/
  | output {r : ℕ} (a : A) : OracleQueryAlg N A r
  /-- Query coordinate `idx : Fin N` and branch adaptively using at most `r` remaining queries. -/
  | query {r : ℕ} (idx : Fin N) (next : A → OracleQueryAlg N A r) : OracleQueryAlg N A (r + 1)

namespace OracleQueryAlg

/-- Evaluate an adaptive oracle query algorithm on an oracle word `y : Fin N → A`. -/
def run {N : ℕ} {A : Type u} (y : Fin N → A) : {r : ℕ} → OracleQueryAlg N A r → A
  | _, .output a => a
  | _, .query idx next => (next (y idx)).run y

/-- Evaluating an immediate output returns its stored symbol. -/
@[simp]
theorem run_output {N r : ℕ} {A : Type u} (y : Fin N → A) (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).run y = a := by
  rfl

/-- Evaluating a query step reads `y idx` and runs the chosen continuation. -/
@[simp]
theorem run_query {N r : ℕ} {A : Type u} (y : Fin N → A) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).run y = (next (y idx)).run y := by
  rfl

/-- Exact number of adaptive queries made by an algorithm on oracle `y : Fin N → A`. -/
def queriesMade {N : ℕ} {A : Type u} (y : Fin N → A) : {r : ℕ} → OracleQueryAlg N A r → ℕ
  | _, .output _ => 0
  | _, .query idx next => 1 + (next (y idx)).queriesMade y

/-- An immediate output makes `0` queries. -/
@[simp]
theorem queriesMade_output {N r : ℕ} {A : Type u} (y : Fin N → A) (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).queriesMade y = 0 := by
  rfl

/-- A query step increases the query count on `y` by `1` over the continuation on `y idx`. -/
@[simp]
theorem queriesMade_query {N r : ℕ} {A : Type u} (y : Fin N → A) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).queriesMade y = 1 + (next (y idx)).queriesMade y := by
  rfl

/-- Any `OracleQueryAlg N A r` makes at most `r` queries on every oracle `y`. -/
theorem queriesMade_le {N r : ℕ} {A : Type u} (y : Fin N → A) (alg : OracleQueryAlg N A r) :
    alg.queriesMade y ≤ r := by
  induction alg with
  | output _ => exact Nat.zero_le _
  | query idx _ ih =>
    rw [queriesMade_query]
    have h := ih (y idx)
    omega

/-- Any `OracleQueryAlg 0 A r` over an empty codeword must terminate immediately with `output`. -/
theorem eq_output_of_zero {r : ℕ} {A : Type u} (alg : OracleQueryAlg 0 A r) :
    ∃ a : A, alg = OracleQueryAlg.output a := by
  cases alg with
  | output a => exact ⟨a, rfl⟩
  | query idx _ => exact idx.elim0

/-- On an empty codeword `N = 0`, every algorithm makes `0` queries. -/
theorem queriesMade_zero_len {r : ℕ} {A : Type u} (y : Fin 0 → A) (alg : OracleQueryAlg 0 A r) :
    alg.queriesMade y = 0 := by
  obtain ⟨a, rfl⟩ := alg.eq_output_of_zero
  rfl

/-- Weaken the query budget of an `OracleQueryAlg` from `r` to `r'` along `r ≤ r'`. -/
def castLE {N : ℕ} {A : Type u} :
    {r r' : ℕ} → r ≤ r' → OracleQueryAlg N A r → OracleQueryAlg N A r'
  | _, _, _, .output a => .output a
  | _, 0, h, .query _ _ => False.elim (Nat.not_succ_le_zero _ h)
  | _, _ + 1, h, .query idx next =>
      .query idx (fun a ↦ (next a).castLE (Nat.le_of_succ_le_succ h))

/-- Weakening the query budget of an immediate output produces the same immediate output. -/
@[simp]
theorem castLE_output {N r r' : ℕ} {A : Type u} (h : r ≤ r') (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).castLE h = OracleQueryAlg.output a := by
  cases r' <;> rfl

/-- Weakening the query budget of a query step distributes into its continuation. -/
@[simp]
theorem castLE_query {N r r' : ℕ} {A : Type u} (h : r + 1 ≤ r' + 1) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).castLE h =
      OracleQueryAlg.query idx (fun a ↦ (next a).castLE (Nat.le_of_succ_le_succ h)) := by
  rfl

/-- Weakening the query budget preserves the output of `OracleQueryAlg.run`. -/
@[simp]
theorem run_castLE {N r r' : ℕ} {A : Type u} (h : r ≤ r') (alg : OracleQueryAlg N A r)
    (y : Fin N → A) :
    (alg.castLE h).run y = alg.run y := by
  induction alg generalizing r' with
  | output a => simp
  | query idx next ih =>
    cases r' with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ r'' =>
      rw [castLE_query, run_query, run_query]
      exact ih (y idx) (Nat.le_of_succ_le_succ h)

/-- Weakening the query budget preserves the exact number of queries made on `y`. -/
@[simp]
theorem queriesMade_castLE {N r r' : ℕ} {A : Type u} (h : r ≤ r')
    (alg : OracleQueryAlg N A r) (y : Fin N → A) :
    (alg.castLE h).queriesMade y = alg.queriesMade y := by
  induction alg generalizing r' with
  | output a => simp
  | query idx next ih =>
    cases r' with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ r'' =>
      rw [castLE_query, queriesMade_query, queriesMade_query, ih (y idx)]

/-- Finset of codeword coordinates queried by `alg` on oracle `y : Fin N → A`. -/
def queriedCoords {N : ℕ} {A : Type u} (y : Fin N → A) :
    {r : ℕ} → OracleQueryAlg N A r → Finset (Fin N)
  | _, .output _ => ∅
  | _, .query idx next => insert idx ((next (y idx)).queriedCoords y)

/-- An immediate output queries no coordinates. -/
@[simp]
theorem queriedCoords_output {N r : ℕ} {A : Type u} (y : Fin N → A) (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).queriedCoords y = ∅ := by
  rfl

/-- A query step inserts the queried coordinate `idx` into the continuation's queried set. -/
@[simp]
theorem queriedCoords_query {N r : ℕ} {A : Type u} (y : Fin N → A) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).queriedCoords y =
      insert idx ((next (y idx)).queriedCoords y) := by
  rfl

/-- The number of distinct coordinates queried on `y` is at most `queriesMade y`. -/
theorem card_queriedCoords_le_queriesMade {N r : ℕ} {A : Type u} (y : Fin N → A)
    (alg : OracleQueryAlg N A r) :
    (alg.queriedCoords y).card ≤ alg.queriesMade y := by
  induction alg with
  | output _ => simp
  | query idx _ ih =>
    rw [queriedCoords_query, queriesMade_query]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (y idx)) 1 |>.trans_eq
      (Nat.add_comm _ 1))

/-- An `OracleQueryAlg N A r` queries at most `r` distinct coordinates on any oracle `y`. -/
theorem card_queriedCoords_le {N r : ℕ} {A : Type u} (y : Fin N → A)
    (alg : OracleQueryAlg N A r) :
    (alg.queriedCoords y).card ≤ r :=
  (alg.card_queriedCoords_le_queriesMade y).trans (alg.queriesMade_le y)

/-- If two oracles `y₁` and `y₂` agree on all coordinates queried by `alg` on `y₁`, then `alg`
produces the same output on `y₁` and `y₂`. -/
theorem run_eq_of_eqOn_queriedCoords {N r : ℕ} {A : Type u} {y₁ y₂ : Fin N → A}
    (alg : OracleQueryAlg N A r) (h : ∀ j ∈ alg.queriedCoords y₁, y₁ j = y₂ j) :
    alg.run y₁ = alg.run y₂ := by
  induction alg with
  | output a => simp
  | query idx next ih =>
    have hidx : y₁ idx = y₂ idx := h idx (by simp)
    rw [run_query, run_query, ← hidx]
    apply ih (y₁ idx)
    intro j hj
    exact h j (by simp [hj])

/-- Construct a non-adaptive `1`-query oracle algorithm querying `q` and applying
`reconstruct`. -/
def ofOneQuery {N : ℕ} {A : Type u} (q : Fin N) (reconstruct : A → A) :
    OracleQueryAlg N A 1 :=
  .query q fun a ↦ .output (reconstruct a)

/-- Running `ofOneQuery q reconstruct` on `y` evaluates `reconstruct (y q)`. -/
@[simp]
theorem run_ofOneQuery {N : ℕ} {A : Type u} (q : Fin N) (reconstruct : A → A)
    (y : Fin N → A) :
    (ofOneQuery q reconstruct).run y = reconstruct (y q) := by
  rfl

/-- Construct a non-adaptive `3`-query oracle algorithm querying `q₀, q₁, q₂` and combining the
three answers with `reconstruct`. -/
def ofThreeQueries {N : ℕ} {A : Type u} (q₀ q₁ q₂ : Fin N) (reconstruct : A → A → A → A) :
    OracleQueryAlg N A 3 :=
  .query q₀ fun a₀ ↦ .query q₁ fun a₁ ↦ .query q₂ fun a₂ ↦ .output (reconstruct a₀ a₁ a₂)

/-- Running `ofThreeQueries q₀ q₁ q₂ reconstruct` on `y` evaluates
`reconstruct (y q₀) (y q₁) (y q₂)`. -/
@[simp]
theorem run_ofThreeQueries {N : ℕ} {A : Type u} (q₀ q₁ q₂ : Fin N)
    (reconstruct : A → A → A → A) (y : Fin N → A) :
    (ofThreeQueries q₀ q₁ q₂ reconstruct).run y = reconstruct (y q₀) (y q₁) (y q₂) := by
  rfl

end OracleQueryAlg

end OracleQueryAlg

/-! ### Locally decodable decoders, code predicate, and monotonicity -/

section LocallyDecodable

/-- An `(r, δ, ε)`-locally decodable decoder for a code `C : (Fin K → A) → (Fin N → A)` over
alphabet `A`, consisting of a finite nonempty coin space `Coin : Type v` and a randomized adaptive
`r`-query oracle algorithm `alg` that recovers each message symbol `x i` with probability at least
`1 - ε` from any received word `y` within Hamming distance `δ * N` of `C x`. -/
structure LocallyDecodableDecoder.{v, u} (r : ℕ) (δ ε : ℝ) {K N : ℕ} {A : Type u}
    [DecidableEq A] (C : (Fin K → A) → (Fin N → A)) : Type (max (v + 1) u) where
  /-- Finite sample space of random coins used by the decoder. -/
  Coin : Type v
  /-- Finiteness of the coin sample space. -/
  fintypeCoin : Fintype Coin
  /-- Nonemptiness of the coin sample space (ensuring positive total weight). -/
  nonemptyCoin : Nonempty Coin
  /-- Adaptive `r`-query decoding algorithm indexed by message coordinate and coin outcome. -/
  alg : Fin K → Coin → OracleQueryAlg N A r
  /-- Success probability lower bound `1 - ε` on every word within distance `δ * N` of `C x`. -/
  prob_correct_ge :
    ∀ (x : Fin K → A) (y : Fin N → A) (i : Fin K),
      (hammingDist y (C x) : ℝ) ≤ δ * (N : ℝ) →
      1 - ε ≤
        (((@Finset.univ Coin fintypeCoin).filter fun c : Coin ↦
            (alg i c).run y = x i).card : ℝ) /
          (@Fintype.card Coin fintypeCoin : ℝ)

attribute [instance] LocallyDecodableDecoder.fintypeCoin LocallyDecodableDecoder.nonemptyCoin

namespace LocallyDecodableDecoder

/-- The coin space of a locally decodable decoder has strictly positive cardinality. -/
theorem card_coin_pos.{v, u} {r K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ ε C) :
    0 < Fintype.card D.Coin :=
  Fintype.card_pos

/-- Cleared-denominator form of `prob_correct_ge`: the number of successful coin outcomes is at
least `(1 - ε) * Fintype.card D.Coin`. -/
theorem one_sub_mul_card_le.{v, u} {r K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ ε C)
    {x : Fin K → A} {y : Fin N → A} (i : Fin K)
    (hdist : (hammingDist y (C x) : ℝ) ≤ δ * (N : ℝ)) :
    (1 - ε) * (Fintype.card D.Coin : ℝ) ≤
      ((Finset.univ.filter fun c : D.Coin ↦ (D.alg i c).run y = x i).card : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card D.Coin : ℝ) := by
    exact_mod_cast D.card_coin_pos
  exact (le_div_iff₀ hpos).mp (D.prob_correct_ge x y i hdist)

/-- Monotonicity of `LocallyDecodableDecoder` in the query budget `r`. -/
def monoQuery.{v, u} {r₁ r₂ K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r₁ δ ε C)
    (hr : r₁ ≤ r₂) : LocallyDecodableDecoder.{v, u} r₂ δ ε C where
  Coin := D.Coin
  fintypeCoin := D.fintypeCoin
  nonemptyCoin := D.nonemptyCoin
  alg i c := (D.alg i c).castLE hr
  prob_correct_ge x y i hdist := by
    simpa [OracleQueryAlg.run_castLE] using D.prob_correct_ge x y i hdist

/-- Monotonicity of `LocallyDecodableDecoder` in the error tolerance `ε`. -/
def monoError.{v, u} {r K N : ℕ} {δ ε₁ ε₂ : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ ε₁ C)
    (hε : ε₁ ≤ ε₂) : LocallyDecodableDecoder.{v, u} r δ ε₂ C where
  Coin := D.Coin
  fintypeCoin := D.fintypeCoin
  nonemptyCoin := D.nonemptyCoin
  alg := D.alg
  prob_correct_ge x y i hdist := by
    have hprob := D.prob_correct_ge x y i hdist
    linarith

/-- Antitonicity of `LocallyDecodableDecoder` in the corruption radius `δ`. -/
def monoDist.{v, u} {r K N : ℕ} {δ₁ δ₂ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ₂ ε C)
    (hδ : δ₁ ≤ δ₂) : LocallyDecodableDecoder.{v, u} r δ₁ ε C where
  Coin := D.Coin
  fintypeCoin := D.fintypeCoin
  nonemptyCoin := D.nonemptyCoin
  alg := D.alg
  prob_correct_ge x y i hdist := by
    have hmul : δ₁ * (N : ℝ) ≤ δ₂ * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg N)
    exact D.prob_correct_ge x y i (hdist.trans hmul)

/-- Combined monotonicity of `LocallyDecodableDecoder` in `(r, δ, ε)`. -/
def mono.{v, u} {r₁ r₂ K N : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r₁ δ₂ ε₁ C)
    (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    LocallyDecodableDecoder.{v, u} r₂ δ₁ ε₂ C :=
  ((D.monoQuery hr).monoDist hδ).monoError hε

end LocallyDecodableDecoder

/-- A code `C : (Fin K → A) → (Fin N → A)` is **`(r, δ, ε)`-locally decodable** (with coin
universe `v`) if there exists a `LocallyDecodableDecoder.{v, u} r δ ε C`. -/
def IsLocallyDecodableCode.{v, u} (r : ℕ) (δ ε : ℝ) {K N : ℕ} {A : Type u} [DecidableEq A]
    (C : (Fin K → A) → (Fin N → A)) : Prop :=
  Nonempty (LocallyDecodableDecoder.{v, u} r δ ε C)

/-- Definitional equality characterizing `IsLocallyDecodableCode`. -/
theorem isLocallyDecodableCode_def.{v, u} (r : ℕ) (δ ε : ℝ) {K N : ℕ} {A : Type u}
    [DecidableEq A] (C : (Fin K → A) → (Fin N → A)) :
    IsLocallyDecodableCode.{v, u} r δ ε C =
      Nonempty (LocallyDecodableDecoder.{v, u} r δ ε C) := by
  rfl

/-- Unfolding equivalence characterizing `IsLocallyDecodableCode`. -/
@[simp, grind =]
theorem isLocallyDecodableCode_iff.{v, u} {r K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} :
    IsLocallyDecodableCode.{v, u} r δ ε C ↔
      Nonempty (LocallyDecodableDecoder.{v, u} r δ ε C) := by
  rfl

/-- Enlarging the query budget `r₁ ≤ r₂` preserves `(r, δ, ε)`-local decodability. -/
theorem IsLocallyDecodableCode.mono_query.{v, u} {r₁ r₂ K N : ℕ} {δ ε : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r₁ δ ε C) (hr : r₁ ≤ r₂) :
    IsLocallyDecodableCode.{v, u} r₂ δ ε C :=
  let ⟨D⟩ := h
  ⟨D.monoQuery hr⟩

/-- Enlarging the error tolerance `ε₁ ≤ ε₂` preserves `(r, δ, ε)`-local decodability. -/
theorem IsLocallyDecodableCode.mono_error.{v, u} {r K N : ℕ} {δ ε₁ ε₂ : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r δ ε₁ C) (hε : ε₁ ≤ ε₂) :
    IsLocallyDecodableCode.{v, u} r δ ε₂ C :=
  let ⟨D⟩ := h
  ⟨D.monoError hε⟩

/-- Shrinking the corruption radius `δ₁ ≤ δ₂` preserves `(r, δ, ε)`-local decodability. -/
theorem IsLocallyDecodableCode.mono_dist.{v, u} {r K N : ℕ} {δ₁ δ₂ ε : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r δ₂ ε C) (hδ : δ₁ ≤ δ₂) :
    IsLocallyDecodableCode.{v, u} r δ₁ ε C :=
  let ⟨D⟩ := h
  ⟨D.monoDist hδ⟩

/-- Combined monotonicity of `IsLocallyDecodableCode` in `(r, δ, ε)`. -/
theorem IsLocallyDecodableCode.mono.{v, u} {r₁ r₂ K N : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r₁ δ₂ ε₁ C)
    (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    IsLocallyDecodableCode.{v, u} r₂ δ₁ ε₂ C :=
  ((h.mono_query hr).mono_dist hδ).mono_error hε

end LocallyDecodable

/-! ### Positive witnesses: trivial, systematic, and repetition codes -/

section PositiveWitnesses

/-- Any code on an empty message (`K = 0`) is vacuously `(0, δ, ε)`-locally decodable for all
`δ, ε : ℝ`, since there are no message coordinates to recover. -/
theorem isLocallyDecodableCode_of_zero_msg.{v, u} {N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    (C : (Fin 0 → A) → (Fin N → A)) :
    IsLocallyDecodableCode.{v, u} 0 δ ε C := by
  refine ⟨⟨PUnit.{v + 1}, inferInstance, ⟨PUnit.unit⟩, fun i _ ↦ i.elim0, ?_⟩⟩
  intro x y i _
  exact i.elim0

/-- Any systematic code `C : (Fin K → A) → (Fin N → A)` admitting a coordinate map
`idx : Fin K → Fin N` with `∀ x i, C x (idx i) = x i` is `(1, 0, 0)`-locally decodable. -/
theorem isLocallyDecodableCode_of_systematic.{v, u} {K N : ℕ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (idx : Fin K → Fin N)
    (hsys : ∀ (x : Fin K → A) (i : Fin K), C x (idx i) = x i) :
    IsLocallyDecodableCode.{v, u} 1 0 0 C := by
  refine ⟨⟨PUnit.{v + 1}, inferInstance, ⟨PUnit.unit⟩,
    fun i _ ↦ OracleQueryAlg.ofOneQuery (idx i) id, ?_⟩⟩
  intro x y i hdist
  have hzero : hammingDist y (C x) = 0 := by
    have hle : (hammingDist y (C x) : ℝ) ≤ 0 := by simpa using hdist
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
  have hy : y = C x := eq_of_hammingDist_eq_zero hzero
  have hrun : (OracleQueryAlg.ofOneQuery (idx i) id).run y = x i := by
    rw [OracleQueryAlg.run_ofOneQuery, id_eq, hy, hsys]
  simp [hrun]

/-- The identity code `id : (Fin N → A) → (Fin N → A)` is `(1, 0, 0)`-locally decodable. -/
theorem isLocallyDecodableCode_zero_error_of_trivial.{v, u} (N : ℕ) {A : Type u} [DecidableEq A] :
    IsLocallyDecodableCode.{v, u} 1 0 0 (id : (Fin N → A) → (Fin N → A)) :=
  isLocallyDecodableCode_of_systematic.{v, u} id fun _ _ ↦ rfl

private lemma card_filter_eq_add_hammingDist.{u} {N : ℕ} {A : Type u} [DecidableEq A]
    (y : Fin N → A) (a : A) :
    (Finset.univ.filter fun j : Fin N ↦ y j = a).card +
      hammingDist y (fun _ : Fin N ↦ a) = N := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun j ↦ y j = a)
  simpa [hammingDist, Finset.card_univ, Fintype.card_fin] using hpart

/-- The `N`-fold repetition code `fun (x : Fin 1 → A) (_ : Fin N) ↦ x 0` (`0 < N`) is
`(1, δ, δ)`-locally decodable for any `δ : ℝ` via a single uniformly random coordinate query. -/
theorem isLocallyDecodableCode_repetition.{v, u} {N : ℕ} (hN : 0 < N) {A : Type u}
    [DecidableEq A] (δ : ℝ) :
    IsLocallyDecodableCode.{v, u} 1 δ δ (fun (x : Fin 1 → A) (_ : Fin N) ↦ x 0) := by
  let e : ULift.{v} (Fin N) ≃ Fin N := Equiv.ulift
  refine ⟨⟨ULift.{v} (Fin N), Fintype.ofEquiv (Fin N) e.symm, ⟨⟨⟨0, hN⟩⟩⟩,
    fun _ c ↦ OracleQueryAlg.ofOneQuery c.down id, ?_⟩⟩
  intro x y i hdist
  have hcard_coin : Fintype.card (ULift.{v} (Fin N)) = N := by
    rw [Fintype.card_ulift, Fintype.card_fin]
  have hfilter :
      (Finset.univ.filter fun c : ULift.{v} (Fin N) ↦
          (OracleQueryAlg.ofOneQuery c.down id).run y = x i).card =
        (Finset.univ.filter fun j : Fin N ↦ y j = x 0).card := by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    refine Finset.card_bij (fun c _ ↦ c.down) ?_ ?_ ?_
    · intro c hc
      simpa using hc
    · intro c₁ _ c₂ _ h
      exact ULift.down_injective h
    · intro j hj
      exact ⟨⟨j⟩, by simpa using hj, rfl⟩
  have hsum :
      (Finset.univ.filter fun j : Fin N ↦ y j = x 0).card +
        hammingDist y (fun _ : Fin N ↦ x 0) = N :=
    card_filter_eq_add_hammingDist y (x 0)
  have hsumR :
      ((Finset.univ.filter fun j : Fin N ↦ y j = x 0).card : ℝ) +
        (hammingDist y (fun _ : Fin N ↦ x 0) : ℝ) = (N : ℝ) := by
    exact_mod_cast hsum
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnum : (1 - δ) * (N : ℝ) ≤
      ((Finset.univ.filter fun j : Fin N ↦ y j = x 0).card : ℝ) := by
    linarith
  rw [hfilter, hcard_coin]
  exact (le_div_iff₀ hNpos).mpr hnum

/-- The `3`-fold repetition code `fun (x : Fin 1 → A) (_ : Fin 3) ↦ x 0` is deterministically
`(3, 1 / 3, 0)`-locally decodable via three-query majority vote. -/
theorem isLocallyDecodableCode_repetition_three.{v, u} {A : Type u} [DecidableEq A] :
    IsLocallyDecodableCode.{v, u} 3 (1 / 3) 0 (fun (x : Fin 1 → A) (_ : Fin 3) ↦ x 0) := by
  let maj : A → A → A → A := fun a b c ↦ if a = b then a else c
  refine ⟨⟨PUnit.{v + 1}, inferInstance, ⟨PUnit.unit⟩,
    fun _ _ ↦ OracleQueryAlg.ofThreeQueries 0 1 2 maj, ?_⟩⟩
  intro x y i hdist
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hdist_nat : hammingDist y (fun _ : Fin 3 ↦ x 0) ≤ 1 := by
    have hle : (hammingDist y (fun _ : Fin 3 ↦ x 0) : ℝ) ≤ 1 := by
      have h3 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
      exact hdist.trans_eq h3
    exact_mod_cast hle
  have hmaj : maj (y 0) (y 1) (y 2) = x 0 := by
    dsimp [maj]
    split_ifs with h01
    · by_contra hne0
      have hne1 : y 1 ≠ x 0 := h01 ▸ hne0
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [hne0, hne1]
      have hcard : 2 ≤ hammingDist y (fun _ : Fin 3 ↦ x 0) := by
        calc
          2 = ({0, 1} : Finset (Fin 3)).card := by decide
          _ ≤ (Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0).card :=
            Finset.card_le_card hsub
          _ = hammingDist y (fun _ : Fin 3 ↦ x 0) := rfl
      omega
    · by_contra hne2
      by_cases h0 : y 0 = x 0
      · have h1 : y 1 ≠ x 0 := fun h1 ↦ h01 (h0.trans h1.symm)
        have hsub : ({1, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [h1, hne2]
        have hcard : 2 ≤ hammingDist y (fun _ : Fin 3 ↦ x 0) := by
          calc
            2 = ({1, 2} : Finset (Fin 3)).card := by decide
            _ ≤ (Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0).card :=
              Finset.card_le_card hsub
            _ = hammingDist y (fun _ : Fin 3 ↦ x 0) := rfl
        omega
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [h0, hne2]
        have hcard : 2 ≤ hammingDist y (fun _ : Fin 3 ↦ x 0) := by
          calc
            2 = ({0, 2} : Finset (Fin 3)).card := by decide
            _ ≤ (Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0).card :=
              Finset.card_le_card hsub
            _ = hammingDist y (fun _ : Fin 3 ↦ x 0) := rfl
        omega
  have hrun : (OracleQueryAlg.ofThreeQueries 0 1 2 maj).run y = x 0 := by
    rw [OracleQueryAlg.run_ofThreeQueries]
    exact hmaj
  simp [hrun]

end PositiveWitnesses

/-! ### Structural obstructions and negative witnesses -/

section Obstructions

private lemma not_prob_ge_two_distinct.{v, u} {Coin : Type v} [Fintype Coin] [Nonempty Coin]
    {A : Type u} [DecidableEq A] (f : Coin → A) {a₀ a₁ : A} (hne : a₀ ≠ a₁) {ε : ℝ}
    (hε : ε < 1 / 2)
    (h0 : (1 - ε) * (Fintype.card Coin : ℝ) ≤
      ((Finset.univ.filter fun c : Coin ↦ f c = a₀).card : ℝ))
    (h1 : (1 - ε) * (Fintype.card Coin : ℝ) ≤
      ((Finset.univ.filter fun c : Coin ↦ f c = a₁).card : ℝ)) : False := by
  classical
  let S₀ : Finset Coin := Finset.univ.filter fun c : Coin ↦ f c = a₀
  let S₁ : Finset Coin := Finset.univ.filter fun c : Coin ↦ f c = a₁
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro c hc₀ hc₁
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀ hc₁
    exact hne (hc₀.symm.trans hc₁)
  have hcard_le : S₀.card + S₁.card ≤ Fintype.card Coin := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hcardR : (S₀.card : ℝ) + (S₁.card : ℝ) ≤ (Fintype.card Coin : ℝ) := by
    exact_mod_cast hcard_le
  have hpos : (0 : ℝ) < (Fintype.card Coin : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : 2 * (1 - ε) * (Fintype.card Coin : ℝ) ≤ 1 * (Fintype.card Coin : ℝ) := by
    linarith
  have h2 : 2 * (1 - ε) ≤ 1 := le_of_mul_le_mul_right hmul hpos
  linarith

/-- No code mapping two distinct messages `x₀, x₁` with `x₀ i ≠ x₁ i` to the same codeword
`C x₀ = C x₁` can be `(r, δ, ε)`-locally decodable when `0 ≤ δ` and `ε < 1 / 2`. -/
theorem not_isLocallyDecodableCode_of_exists_eq_ne.{v, u} {r K N : ℕ} {δ ε : ℝ}
    {A : Type u} [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (hδ : 0 ≤ δ) (hε : ε < 1 / 2)
    (hcoll : ∃ (x₀ x₁ : Fin K → A) (i : Fin K), C x₀ = C x₁ ∧ x₀ i ≠ x₁ i) :
    ¬ IsLocallyDecodableCode.{v, u} r δ ε C := by
  rintro ⟨D⟩
  rcases hcoll with ⟨x₀, x₁, i, hCeq, hne⟩
  have hdist0 : (hammingDist (C x₀) (C x₀) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have hdist1 : (hammingDist (C x₀) (C x₁) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hCeq, hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have h0 := D.one_sub_mul_card_le i hdist0
  have h1 := D.one_sub_mul_card_le i hdist1
  exact not_prob_ge_two_distinct (fun c ↦ (D.alg i c).run (C x₀)) hne hε h0 h1

/-- Any `(r, δ, ε)`-locally decodable code with `0 ≤ δ` and `ε < 1 / 2` is injective. -/
theorem IsLocallyDecodableCode.injective.{v, u} {r K N : ℕ} {δ ε : ℝ}
    {A : Type u} [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r δ ε C) (hδ : 0 ≤ δ) (hε : ε < 1 / 2) :
    Function.Injective C := by
  by_contra hinj
  rw [Function.Injective] at hinj
  push Not at hinj
  rcases hinj with ⟨x₀, x₁, hCeq, hne⟩
  have hex : ∃ i : Fin K, x₀ i ≠ x₁ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  exact not_isLocallyDecodableCode_of_exists_eq_ne hδ hε ⟨x₀, x₁, i, hCeq, hi⟩ h

/-- Over any nontrivial alphabet `A`, no code with `1 ≤ K` message coordinates can be
`(0, δ, ε)`-locally decodable when `0 ≤ δ` and `ε < 1 / 2`. -/
theorem not_isLocallyDecodableCode_zero_query.{v, u} {K N : ℕ} (hK : 0 < K) {δ ε : ℝ}
    {A : Type u} [DecidableEq A] [Nontrivial A] (C : (Fin K → A) → (Fin N → A))
    (hδ : 0 ≤ δ) (hε : ε < 1 / 2) :
    ¬ IsLocallyDecodableCode.{v, u} 0 δ ε C := by
  rintro ⟨D⟩
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  let x₀ : Fin K → A := fun _ ↦ a₀
  let x₁ : Fin K → A := fun _ ↦ a₁
  let i₀ : Fin K := ⟨0, hK⟩
  have hdist0 : (hammingDist (C x₀) (C x₀) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have hdist1 : (hammingDist (C x₁) (C x₁) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have hout : ∀ c : D.Coin, (D.alg i₀ c).run (C x₁) = (D.alg i₀ c).run (C x₀) := by
    intro c
    cases h : D.alg i₀ c with
    | output a => simp [OracleQueryAlg.run_output]
  have h0 := D.one_sub_mul_card_le i₀ hdist0
  have h1 := D.one_sub_mul_card_le i₀ hdist1
  have h1' : (1 - ε) * (Fintype.card D.Coin : ℝ) ≤
      ((Finset.univ.filter fun c : D.Coin ↦ (D.alg i₀ c).run (C x₀) = x₁ i₀).card : ℝ) := by
    simpa [hout] using h1
  exact not_prob_ge_two_distinct (fun c ↦ (D.alg i₀ c).run (C x₀)) hne hε h0 h1'

/-- Over any nontrivial alphabet `A`, the coordinate-dropping projection
`fun (x : Fin 2 → A) (_ : Fin 1) ↦ x 0` is not `(r, δ, ε)`-locally decodable whenever `0 ≤ δ`
and `ε < 1 / 2`. -/
theorem not_isLocallyDecodableCode_proj.{v, u} {r : ℕ} {δ ε : ℝ} {A : Type u}
    [DecidableEq A] [Nontrivial A] (hδ : 0 ≤ δ) (hε : ε < 1 / 2) :
    ¬ IsLocallyDecodableCode.{v, u} r δ ε (fun (x : Fin 2 → A) (_ : Fin 1) ↦ x 0) := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  let x₀ : Fin 2 → A := fun _ ↦ a₀
  let x₁ : Fin 2 → A := fun j ↦ if j = 0 then a₀ else a₁
  have hC : (fun _ : Fin 1 ↦ x₀ 0) = (fun _ : Fin 1 ↦ x₁ 0) := by
    ext j
    simp [x₀, x₁]
  exact not_isLocallyDecodableCode_of_exists_eq_ne hδ hε ⟨x₀, x₁, 1, hC, by simp [x₀, x₁, hne]⟩

/-- Concrete binary negative witness: `fun (x : Fin 2 → ZMod 2) (_ : Fin 1) ↦ x 0` is not
`(3, 0, 1 / 4)`-locally decodable. -/
theorem not_isLocallyDecodableCode_proj_zmod_two.{v} :
    ¬ IsLocallyDecodableCode.{v} 3 0 (1 / 4)
        (fun (x : Fin 2 → ZMod 2) (_ : Fin 1) ↦ x 0) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  let x₀ : Fin 2 → ZMod 2 := fun _ ↦ 0
  let x₁ : Fin 2 → ZMod 2 := fun j ↦ if j = 0 then 0 else 1
  have hC : (fun _ : Fin 1 ↦ x₀ 0) = (fun _ : Fin 1 ↦ x₁ 0) := by
    ext j
    simp [x₀, x₁]
  exact not_isLocallyDecodableCode_of_exists_eq_ne (le_refl 0) (by norm_num)
    ⟨x₀, x₁, 1, hC, by simp [x₀, x₁, h01]⟩

/-- Existence of a binary `(Fin 2 → ZMod 2) → (Fin 1 → ZMod 2)` encoding that is not
`(3, 0, 1 / 4)`-locally decodable. -/
theorem exists_not_isLocallyDecodableCode.{v} :
    ∃ (C : (Fin 2 → ZMod 2) → (Fin 1 → ZMod 2)),
      ¬ IsLocallyDecodableCode.{v} 3 0 (1 / 4) C :=
  ⟨fun x _ ↦ x 0, not_isLocallyDecodableCode_proj_zmod_two.{v}⟩

end Obstructions

end InformationTheory
