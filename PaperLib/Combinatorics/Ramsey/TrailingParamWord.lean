module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graham--Rothschild Theorem for Parameter Words

This module defines rigid (last-occurrence) $m$-parameter words over an alphabet `α` and proves
the **Graham--Rothschild theorem**
(`Combinatorics.TrailingParamWord.exists_mono_in_high_dimension`) under standard Lean axioms:

1. **Rigid parameter words (`Combinatorics.TrailingParamWord`)**: An element
   `w: TrailingParamWord α m n` is a word
   `w.idxFun: Fin n → α ⊕ Fin m` in which every parameter `e: Fin m` occurs at least once
   (`proper`) and every occurrence of `e₁` strictly precedes some occurrence of `e₂` whenever
   `e₁ < e₂` (`rigid`) — equivalently, the last occurrence `w.lastOcc` is strictly monotone. We
   develop evaluation (`TrailingParamWord.toFun`, `CoeFun`), composition (`TrailingParamWord.comp`),
   monochromaticity (`TrailingParamWord.IsMono`), bridges to `Combinatorics.Subspace` and
   `Combinatorics.Line`, the `0`-parameter function equivalence (`TrailingParamWord.equivFun`), and
   alphabet maps (`TrailingParamWord.mapAlphabet`, `TrailingParamWord.mapAlphabetEquiv`).
2. **Reduction to the singleton alphabet `Unit`**: Using `Line.exists_mono_in_high_dimension`
   iteratively across `K` coordinate blocks (`LineSeq`), any Ramsey bound for
   `TrailingParamWord Unit m K`
   transfers to `TrailingParamWord α m N` for every nonempty finite alphabet `α`.
3. **Induction on the parameter dimension `m`**: For `α = Unit`, the base `m = 0` is immediate by
   subsingleton collapse, and the step `m → m + 1` combines a color-sum focusing induction with the
   dimension-`m` theorem over `Option Unit`. Separate handling of `Empty` and universe transport
   yields `Combinatorics.TrailingParamWord.exists_mono_in_high_dimension` for every finite
   alphabet `α`,
   every `m, M: ℕ`, and every finite color palette `κ`, together with the threshold-monotonicity
   version `Combinatorics.TrailingParamWord.exists_mono_in_high_dimension_ge`.
4. **Sharpness and concrete witnesses**:
   `Combinatorics.TrailingParamWord.exists_rigid_and_not_rigid_witness` exhibits a
   non-first-occurrence
   rigid parameter word alongside a combinatorial subspace that fails the last-occurrence rigidity
   condition.

## Main declarations

- `Combinatorics.TrailingParamWord`: rigid last-occurrence `m`-parameter words of length `n`
  over `α`.
- `Combinatorics.TrailingParamWord.lastOcc`, `Combinatorics.TrailingParamWord.lastOcc_strictMono`,
  `Combinatorics.TrailingParamWord.rigid_iff_forall_le_lastOcc`: last-occurrence coordinates and
  rigidity
  characterization.
- `Combinatorics.TrailingParamWord.toFun`, `Combinatorics.TrailingParamWord.comp`,
  `Combinatorics.TrailingParamWord.id`, `Combinatorics.TrailingParamWord.IsMono`: evaluation,
  composition, identity,
  and monochromaticity.
- `Combinatorics.TrailingParamWord.toSubspace`, `Combinatorics.TrailingParamWord.toLine`,
  `Combinatorics.TrailingParamWord.ofLine`, `Combinatorics.TrailingParamWord.lineEquiv`,
  `Combinatorics.TrailingParamWord.equivFun`, `Combinatorics.TrailingParamWord.mapAlphabet`,
  `Combinatorics.TrailingParamWord.mapAlphabetEquiv`: structural bridges and functoriality.
- `Combinatorics.TrailingParamWord.exists_mono_in_high_dimension`,
  `Combinatorics.TrailingParamWord.exists_mono_in_high_dimension_ge`: the Graham--Rothschild
  Ramsey theorem.
- `Combinatorics.TrailingParamWord.exists_rigid_and_not_rigid_witness`: positive and negative
  rigidity
  witnesses.

Formalizes the Graham--Rothschild theorem for rigid last-occurrence parameter words
(Graham--Rothschild 1971, *Trans. Amer. Math. Soc.* 159, 257--292) for
(

  ).

## References

* Panna Gehér, Arsenii Sagdeev, Géza Tóth, *Canonical theorems in geometric Ramsey theory*,
  arXiv:2404.11454 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function
open scoped BigOperators

namespace Combinatorics

/-! ### 1. Rigid Parameter Words and Basic API -/

/-- A rigid (last-occurrence) `m`-parameter word of length `n` over an alphabet `α`.
Coordinate `i : Fin n` holds either a constant letter `Sum.inl a` (`a : α`) or a parameter
variable `Sum.inr e` (`e : Fin m`), such that every parameter occurs at least once (`proper`) and
the last occurrence of `e₁` precedes the last occurrence of `e₂` whenever `e₁ < e₂` (`rigid`). -/
@[ext]
structure TrailingParamWord (α : Type*) (m n : ℕ) where
  /-- The coordinate word mapping `Fin n` into constant letters `Sum.inl a` or parameters
  `Sum.inr e`. -/
  idxFun : Fin n → α ⊕ Fin m
  /-- Every parameter `e : Fin m` appears at least once. -/
  proper : ∀ e : Fin m, ∃ i : Fin n, idxFun i = Sum.inr e
  /-- Whenever `e₁ < e₂`, every occurrence of `e₁` precedes some occurrence of `e₂`. -/
  rigid : ∀ {e₁ e₂ : Fin m}, e₁ < e₂ → ∀ i : Fin n, idxFun i = Sum.inr e₁ →
    ∃ j : Fin n, i < j ∧ idxFun j = Sum.inr e₂

namespace TrailingParamWord

section Basic

variable {α β κ κ' : Type*} {m M N n : ℕ}

/-- Any `TrailingParamWord α m n` over a finite alphabet `α` forms a finite type. -/
instance instFinite [Finite α] : Finite (TrailingParamWord α m n) :=
  Finite.of_injective idxFun (fun _ _ h ↦ TrailingParamWord.ext h)

/-- Over a subsingleton alphabet, there is at most one `0`-parameter word of length `n`. -/
instance instSubsingletonZero [Subsingleton α] : Subsingleton (TrailingParamWord α 0 n) :=
  ⟨fun w₁ w₂ ↦ by
    ext i
    rcases w₁.idxFun i with a₁ | e₁
    · rcases w₂.idxFun i with a₂ | e₂
      · exact congrArg Sum.inl (Subsingleton.elim a₁ a₂)
      · exact Fin.elim0 e₂
    · exact Fin.elim0 e₁⟩

/-- Over an empty alphabet, there is at most one `1`-parameter word of length `n`. -/
instance instSubsingletonEmptyOne [IsEmpty α] : Subsingleton (TrailingParamWord α 1 n) :=
  ⟨fun w₁ w₂ ↦ by
    ext i
    rcases w₁.idxFun i with a₁ | e₁
    · exact isEmptyElim a₁
    · rcases w₂.idxFun i with a₂ | e₂
      · exact isEmptyElim a₂
      · exact congrArg Sum.inr (Subsingleton.elim e₁ e₂)⟩

/-- Any inhabited `m`-parameter word of length `n` satisfies `m ≤ n`. -/
theorem le (w : TrailingParamWord α m n) : m ≤ n := by
  classical
  choose f hf using w.proper
  have hinj : Injective f := fun e₁ e₂ he ↦ by
    have h1 := hf e₁
    have h2 := hf e₂
    rw [he] at h1
    exact Sum.inr.inj (h1.symm.trans h2)
  simpa using Fintype.card_le_of_injective f hinj

/-- The last occurrence index in `Fin n` of parameter `e : Fin m` inside
`w : TrailingParamWord α m n`. -/
noncomputable def lastOcc (w : TrailingParamWord α m n) (e : Fin m) : Fin n := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ w.idxFun i = Sum.inr e).max'
    (let ⟨i, hi⟩ := w.proper e
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- Definitional formula for `TrailingParamWord.lastOcc`. -/
theorem lastOcc_def (w : TrailingParamWord α m n) (e : Fin m) :
    w.lastOcc e = by
      classical
      exact (Finset.univ.filter fun i : Fin n ↦ w.idxFun i = Sum.inr e).max'
        (let ⟨i, hi⟩ := w.proper e
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) := rfl

/-- At `w.lastOcc e`, the word `w` takes parameter `e`. -/
@[simp, grind =]
theorem idxFun_lastOcc (w : TrailingParamWord α m n) (e : Fin m) :
    w.idxFun (w.lastOcc e) = Sum.inr e := by
  classical
  have hmem := Finset.max'_mem (Finset.univ.filter fun i : Fin n ↦ w.idxFun i = Sum.inr e)
    (let ⟨i, hi⟩ := w.proper e
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every occurrence of parameter `e` precedes or equals `w.lastOcc e`. -/
theorem le_lastOcc (w : TrailingParamWord α m n) {e : Fin m} {i : Fin n}
    (hi : w.idxFun i = Sum.inr e) : i ≤ w.lastOcc e := by
  classical
  exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- The last-occurrence map `w.lastOcc : Fin m → Fin n` is strictly increasing. -/
theorem lastOcc_strictMono (w : TrailingParamWord α m n) : StrictMono w.lastOcc := by
  intro e₁ e₂ he
  obtain ⟨j, hj_lt, hj_eq⟩ := w.rigid he (w.lastOcc e₁) (w.idxFun_lastOcc e₁)
  exact lt_of_lt_of_le hj_lt (w.le_lastOcc hj_eq)

/-- A parameter word's rigidity condition is equivalent to every occurrence of `e₁` lying strictly
before `w.lastOcc e₂` whenever `e₁ < e₂`. -/
theorem rigid_iff_forall_le_lastOcc (w : TrailingParamWord α m n) :
    (∀ {e₁ e₂ : Fin m}, e₁ < e₂ → ∀ i : Fin n, w.idxFun i = Sum.inr e₁ → i < w.lastOcc e₂) ↔
      StrictMono w.lastOcc :=
  ⟨fun h _ _ he ↦ h he _ (w.idxFun_lastOcc _),
   fun h _ _ he _ hi ↦ lt_of_le_of_lt (w.le_lastOcc hi) (h he)⟩

/-- Consider a parameter word `w : TrailingParamWord α m n` as a function
`(Fin m → α) → Fin n → α`. -/
@[coe]
def toFun (w : TrailingParamWord α m n) (x : Fin m → α) (i : Fin n) : α :=
  (w.idxFun i).elim _root_.id x

/-- Coercion from `TrailingParamWord α m n` to `(Fin m → α) → Fin n → α`. -/
instance instCoeFun : CoeFun (TrailingParamWord α m n) (fun _ ↦ (Fin m → α) → Fin n → α) := ⟨toFun⟩

/-- Definitional formula for `TrailingParamWord.toFun`. -/
theorem toFun_def (w : TrailingParamWord α m n) (x : Fin m → α) (i : Fin n) :
    w.toFun x i = (w.idxFun i).elim _root_.id x := rfl

/-- Evaluation of a coerced parameter word `w : TrailingParamWord α m n` at `(x, i)`. -/
@[simp, grind =]
theorem coe_apply (w : TrailingParamWord α m n) (x : Fin m → α) (i : Fin n) :
    w x i = (w.idxFun i).elim _root_.id x := rfl

/-- At a constant coordinate `w.idxFun i = Sum.inl a`, `w x i` evaluates to `a`. -/
theorem apply_inl (w : TrailingParamWord α m n) {i : Fin n} {a : α} (h : w.idxFun i = Sum.inl a)
    (x : Fin m → α) : w x i = a := by
  simp [h]

/-- At a parameter coordinate `w.idxFun i = Sum.inr e`, `w x i` evaluates to `x e`. -/
theorem apply_inr (w : TrailingParamWord α m n) {i : Fin n} {e : Fin m} (h : w.idxFun i = Sum.inr e)
    (x : Fin m → α) : w x i = x e := by
  simp [h]

/-- The underlying combinatorial subspace of a parameter word `w : TrailingParamWord α m n`. -/
def toSubspace (w : TrailingParamWord α m n) : Combinatorics.Subspace (Fin m) α (Fin n) where
  idxFun := w.idxFun
  proper := w.proper

/-- Definitional formula for `TrailingParamWord.toSubspace`. -/
theorem toSubspace_def (w : TrailingParamWord α m n) : w.toSubspace = ⟨w.idxFun, w.proper⟩ := rfl

@[simp, grind =]
theorem toSubspace_idxFun (w : TrailingParamWord α m n) : w.toSubspace.idxFun = w.idxFun := rfl

@[simp, grind =]
theorem toSubspace_apply (w : TrailingParamWord α m n) (x : Fin m → α) :
    ⇑w.toSubspace x = w x := rfl

/-- `TrailingParamWord.toSubspace` is injective on `TrailingParamWord α m n`. -/
theorem toSubspace_injective : Injective (toSubspace (α := α) (m := m) (n := n)) := by
  intro w₁ w₂ h
  ext i
  exact congrFun (congrArg Combinatorics.Subspace.idxFun h) i

/-- Coercion to functions `(Fin m → α) → Fin n → α` is injective when `α` is nontrivial. -/
theorem coe_injective [Nontrivial α] :
    Injective ((⇑) : TrailingParamWord α m n → (Fin m → α) → Fin n → α) := by
  intro w₁ w₂ h
  exact toSubspace_injective (Combinatorics.Subspace.coe_injective (by
    ext x i
    simpa [toSubspace_apply] using congrFun (congrFun h x) i))

/-- The identity `m`-parameter word in `TrailingParamWord α m m`. -/
def id (α : Type*) (m : ℕ) : TrailingParamWord α m m where
  idxFun := Sum.inr
  proper e := ⟨e, rfl⟩
  rigid he i hi := ⟨_, by simpa [Sum.inr.inj hi] using he, rfl⟩

/-- Canonical inhabited instance on `TrailingParamWord α m m` given by `TrailingParamWord.id`. -/
instance instInhabited (α : Type*) (m : ℕ) : Inhabited (TrailingParamWord α m m) := ⟨id α m⟩

/-- Definitional formula for `TrailingParamWord.id`. -/
theorem id_def (α : Type*) (m : ℕ) : (id α m).idxFun = Sum.inr := rfl

@[simp, grind =]
theorem id_idxFun (α : Type*) (m : ℕ) (i : Fin m) : (id α m).idxFun i = Sum.inr i := rfl

@[simp, grind =]
theorem id_apply (α : Type*) (m : ℕ) (x : Fin m → α) : (id α m) x = x := by
  ext i; simp

/-- Composition `W.comp σ : TrailingParamWord α m N` substituting `σ : TrailingParamWord α m M`
for the `M` parameters of `W : TrailingParamWord α M N`. -/
def comp (W : TrailingParamWord α M N) (σ : TrailingParamWord α m M) : TrailingParamWord α m N where
  idxFun i := (W.idxFun i).elim Sum.inl σ.idxFun
  proper e := by
    obtain ⟨k, hk⟩ := σ.proper e
    obtain ⟨i, hi⟩ := W.proper k
    exact ⟨i, by simp [hi, hk]⟩
  rigid {e₁ e₂} he i hi := by
    cases hW : W.idxFun i with
    | inl a => simp [hW] at hi
    | inr k₁ =>
      simp only [hW, Sum.elim_inr] at hi
      obtain ⟨k₂, hk, hk₂⟩ := σ.rigid he k₁ hi
      obtain ⟨j, hj, hjW⟩ := W.rigid hk i hW
      exact ⟨j, hj, by simp [hjW, hk₂]⟩

/-- Definitional formula for `TrailingParamWord.comp`. -/
theorem comp_def (W : TrailingParamWord α M N) (σ : TrailingParamWord α m M) (i : Fin N) :
    (W.comp σ).idxFun i = (W.idxFun i).elim Sum.inl σ.idxFun := rfl

@[simp, grind =]
theorem comp_idxFun (W : TrailingParamWord α M N) (σ : TrailingParamWord α m M) (i : Fin N) :
    (W.comp σ).idxFun i = (W.idxFun i).elim Sum.inl σ.idxFun := rfl

@[simp, grind =]
theorem comp_apply (W : TrailingParamWord α M N) (σ : TrailingParamWord α m M) (x : Fin m → α) :
    (W.comp σ) x = W (σ x) := by
  ext i
  cases h : W.idxFun i <;> simp [h]

@[simp, grind =]
theorem id_comp (σ : TrailingParamWord α m M) : (id α M).comp σ = σ := by
  ext i; simp

@[simp, grind =]
theorem comp_id (W : TrailingParamWord α m N) : W.comp (id α m) = W := by
  ext i
  cases h : W.idxFun i <;> simp [h]

/-- Associativity of parameter-word composition. -/
theorem comp_assoc {k : ℕ} (W : TrailingParamWord α M N) (σ : TrailingParamWord α m M)
    (τ : TrailingParamWord α k m) :
    (W.comp σ).comp τ = W.comp (σ.comp τ) := by
  ext i
  cases h : W.idxFun i <;> simp [h]

/-- A parameter word `W : TrailingParamWord α M n` is monochromatic for a coloring
`c : TrailingParamWord α m n → κ`
if all `m`-parameter subwords `W.comp σ` receive the same color. -/
def IsMono (c : TrailingParamWord α m n → κ) (W : TrailingParamWord α M n) : Prop :=
  ∃ col : κ, ∀ σ : TrailingParamWord α m M, c (W.comp σ) = col

/-- Definitional formula for `TrailingParamWord.IsMono`. -/
theorem isMono_def (c : TrailingParamWord α m n → κ) (W : TrailingParamWord α M n) :
    W.IsMono c = ∃ col : κ, ∀ σ : TrailingParamWord α m M, c (W.comp σ) = col := rfl

@[simp, grind =]
theorem isMono_iff {c : TrailingParamWord α m n → κ} {W : TrailingParamWord α M n} :
    W.IsMono c ↔ ∃ col : κ, ∀ σ : TrailingParamWord α m M, c (W.comp σ) = col := Iff.rfl

/-- Composing a monochromatic parameter word on the right remains monochromatic. -/
theorem IsMono.comp {c : TrailingParamWord α m n → κ} {W : TrailingParamWord α M n}
    (hW : W.IsMono c)
    {M' : ℕ} (τ : TrailingParamWord α M' M) : (W.comp τ).IsMono c := by
  obtain ⟨col, hcol⟩ := hW
  exact ⟨col, fun σ ↦ by rw [comp_assoc, hcol]⟩

/-- Pushforward of monochromaticity along a palette map `f : κ → κ'`. -/
theorem IsMono.map_color {c : TrailingParamWord α m n → κ} {W : TrailingParamWord α M n}
    (hW : W.IsMono c)
    (f : κ → κ') : W.IsMono (f ∘ c) := by
  obtain ⟨col, hcol⟩ := hW
  exact ⟨f col, fun σ ↦ congrArg f (hcol σ)⟩

/-- Equivalence invariance of `TrailingParamWord.IsMono` under palette reindexing. -/
theorem isMono_comp_equiv (e : κ ≃ κ') {c : TrailingParamWord α m n → κ}
    {W : TrailingParamWord α M n} :
    W.IsMono (e ∘ c) ↔ W.IsMono c :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_color e.symm, fun h ↦ h.map_color e⟩

/-- View a `1`-parameter word as a combinatorial line in `Combinatorics.Line α (Fin n)`. -/
def toLine (w : TrailingParamWord α 1 n) : Combinatorics.Line α (Fin n) where
  idxFun i := (w.idxFun i).elim some (fun _ ↦ none)
  proper := let ⟨i, hi⟩ := w.proper 0; ⟨i, by simp [hi]⟩

/-- Definitional formula for `TrailingParamWord.toLine`. -/
theorem toLine_def (w : TrailingParamWord α 1 n) (i : Fin n) :
    w.toLine.idxFun i = (w.idxFun i).elim some (fun _ ↦ none) := rfl

/-- View a combinatorial line `l : Combinatorics.Line α (Fin n)` as a `1`-parameter word. -/
def ofLine (l : Combinatorics.Line α (Fin n)) : TrailingParamWord α 1 n where
  idxFun i := (l.idxFun i).elim (Sum.inr 0) Sum.inl
  proper e := by
    obtain rfl : e = 0 := Subsingleton.elim e 0
    obtain ⟨i, hi⟩ := l.proper
    exact ⟨i, by simp [hi]⟩
  rigid {e₁ e₂} he := absurd he (by omega)

/-- Definitional formula for `TrailingParamWord.ofLine`. -/
theorem ofLine_def (l : Combinatorics.Line α (Fin n)) (i : Fin n) :
    (ofLine l).idxFun i = (l.idxFun i).elim (Sum.inr 0) Sum.inl := rfl

@[simp, grind =]
theorem toLine_ofLine (l : Combinatorics.Line α (Fin n)) : (ofLine l).toLine = l := by
  ext i
  cases h : l.idxFun i <;> simp [toLine, ofLine, h]

@[simp, grind =]
theorem ofLine_toLine (w : TrailingParamWord α 1 n) : ofLine w.toLine = w := by
  ext i
  cases h : w.idxFun i with
  | inl a => simp [toLine, ofLine, h]
  | inr e =>
    obtain rfl : e = 0 := Subsingleton.elim e 0
    simp [toLine, ofLine, h]

@[simp, grind =]
theorem toLine_apply (w : TrailingParamWord α 1 n) (x : α) : ⇑w.toLine x = w (fun _ ↦ x) := by
  ext i
  cases h : w.idxFun i <;> simp [toLine, h, Combinatorics.Line.coe_apply]

@[simp, grind =]
theorem ofLine_apply (l : Combinatorics.Line α (Fin n)) (x : Fin 1 → α) :
    ofLine l x = l (x 0) := by
  ext i
  cases h : l.idxFun i <;> simp [ofLine, h, Combinatorics.Line.coe_apply]

/-- Equivalence between `1`-parameter words `TrailingParamWord α 1 n` and combinatorial lines
`Combinatorics.Line α (Fin n)`. -/
def lineEquiv (α : Type*) (n : ℕ) : TrailingParamWord α 1 n ≃ Combinatorics.Line α (Fin n) where
  toFun := toLine
  invFun := ofLine
  left_inv := ofLine_toLine
  right_inv := toLine_ofLine

@[simp, grind =]
theorem lineEquiv_apply (w : TrailingParamWord α 1 n) : lineEquiv α n w = w.toLine := rfl

@[simp, grind =]
theorem lineEquiv_symm_apply (l : Combinatorics.Line α (Fin n)) :
    (lineEquiv α n).symm l = ofLine l := rfl

/-- Equivalence between `0`-parameter words `TrailingParamWord α 0 n` and words `Fin n → α`. -/
def equivFun (α : Type*) (n : ℕ) : TrailingParamWord α 0 n ≃ (Fin n → α) where
  toFun w := w Fin.elim0
  invFun f :=
    { idxFun := Sum.inl ∘ f
      proper e := Fin.elim0 e
      rigid {e₁} _ _ _ := Fin.elim0 e₁ }
  left_inv w := by
    ext i
    rcases h : w.idxFun i with a | e
    · simp [h]
    · exact Fin.elim0 e
  right_inv f := by ext i; simp

/-- Definitional formula for `TrailingParamWord.equivFun`. -/
theorem equivFun_def (α : Type*) (n : ℕ) (w : TrailingParamWord α 0 n) :
    equivFun α n w = w Fin.elim0 := rfl

@[simp, grind =]
theorem equivFun_apply (w : TrailingParamWord α 0 n) (i : Fin n) :
    equivFun α n w i = (w.idxFun i).elim _root_.id Fin.elim0 := rfl

@[simp, grind =]
theorem equivFun_symm_apply (f : Fin n → α) (i : Fin n) :
    ((equivFun α n).symm f).idxFun i = Sum.inl (f i) := rfl

@[simp, grind =]
theorem equivFun_comp (W : TrailingParamWord α M N) (σ : TrailingParamWord α 0 M) :
    equivFun α N (W.comp σ) = W (equivFun α M σ) := by
  ext i
  cases h : W.idxFun i <;> simp [h]

/-- Monochromaticity of `W` for a coloring pulled back along `equivFun` is equivalent to
monochromaticity of the underlying combinatorial subspace `W.toSubspace`. -/
theorem isMono_comp_equivFun_iff {c : (Fin N → α) → κ} {W : TrailingParamWord α M N} :
    W.IsMono (c ∘ equivFun α N) ↔ W.toSubspace.IsMono c := by
  simp only [IsMono, Combinatorics.Subspace.IsMono, Function.comp_apply, equivFun_comp,
    toSubspace_apply]
  refine exists_congr fun col ↦ ⟨fun h x ↦ ?_, fun h σ ↦ h (equivFun α M σ)⟩
  simpa using h ((equivFun α M).symm x)

/-- Map the alphabet `α` of a parameter word along `f : α → β`. -/
def mapAlphabet (f : α → β) (w : TrailingParamWord α m n) : TrailingParamWord β m n where
  idxFun i := (w.idxFun i).map f _root_.id
  proper e := let ⟨i, hi⟩ := w.proper e; ⟨i, by simp [hi]⟩
  rigid {e₁ e₂} he i hi := by
    cases h : w.idxFun i with
    | inl a => simp [h] at hi
    | inr e =>
      simp only [h, Sum.map_inr, _root_.id, Sum.inr.injEq] at hi
      obtain ⟨j, hj, hjw⟩ := w.rigid he i (by simp [h, hi])
      exact ⟨j, hj, by simp [hjw]⟩

/-- Definitional formula for `TrailingParamWord.mapAlphabet`. -/
theorem mapAlphabet_def (f : α → β) (w : TrailingParamWord α m n) (i : Fin n) :
    (w.mapAlphabet f).idxFun i = (w.idxFun i).map f _root_.id := rfl

@[simp, grind =]
theorem mapAlphabet_idxFun (f : α → β) (w : TrailingParamWord α m n) (i : Fin n) :
    (w.mapAlphabet f).idxFun i = (w.idxFun i).map f _root_.id := rfl

@[simp, grind =]
theorem mapAlphabet_apply (f : α → β) (w : TrailingParamWord α m n) (x : Fin m → α) :
    (w.mapAlphabet f) (f ∘ x) = f ∘ w x := by
  ext i
  cases h : w.idxFun i <;> simp [h]

@[simp, grind =]
theorem mapAlphabet_comp (f : α → β) (W : TrailingParamWord α M N) (σ : TrailingParamWord α m M) :
    (W.mapAlphabet f).comp (σ.mapAlphabet f) = (W.comp σ).mapAlphabet f := by
  ext i
  cases h : W.idxFun i <;> simp [h]

@[simp, grind =]
theorem mapAlphabet_id (w : TrailingParamWord α m n) : w.mapAlphabet _root_.id = w := by
  ext i
  cases h : w.idxFun i <;> simp [h]

/-- Transport parameter words along an alphabet equivalence `e : α ≃ β`. -/
def mapAlphabetEquiv (e : α ≃ β) (m n : ℕ) : TrailingParamWord α m n ≃ TrailingParamWord β m n where
  toFun := mapAlphabet e
  invFun := mapAlphabet e.symm
  left_inv w := by ext i; cases h : w.idxFun i <;> simp [h]
  right_inv w := by ext i; cases h : w.idxFun i <;> simp [h]

@[simp, grind =]
theorem mapAlphabetEquiv_apply (e : α ≃ β) (w : TrailingParamWord α m n) :
    mapAlphabetEquiv e m n w = w.mapAlphabet e := rfl

@[simp, grind =]
theorem mapAlphabetEquiv_symm_apply (e : α ≃ β) (w : TrailingParamWord β m n) :
    (mapAlphabetEquiv e m n).symm w = w.mapAlphabet e.symm := rfl

/-- Equivalence invariance of `TrailingParamWord.IsMono` under alphabet reindexing. -/
theorem isMono_mapAlphabetEquiv_iff (e : α ≃ β) {c : TrailingParamWord β m N → κ}
    {W : TrailingParamWord α M N} :
    (W.mapAlphabet e).IsMono c ↔ W.IsMono (c ∘ mapAlphabetEquiv e m N) := by
  simp only [IsMono, mapAlphabetEquiv_apply, Function.comp_apply]
  refine exists_congr fun col ↦ ⟨fun h σ ↦ ?_, fun h σ ↦ ?_⟩
  · rw [← mapAlphabet_comp]
    exact h (σ.mapAlphabet e)
  · have hσ : σ = (σ.mapAlphabet e.symm).mapAlphabet e := by
      ext i; cases h' : σ.idxFun i <;> simp [h']
    rw [hσ, mapAlphabet_comp]
    exact h (σ.mapAlphabet e.symm)

end Basic

/-! ### 2. Reduction from General Nonempty Alphabets to `Unit` -/

section ReductionToUnit

private noncomputable def evalOnRaw {α : Type*} {m N : ℕ} {κ : Type*} [Nonempty κ]
    (c : TrailingParamWord α m N → κ) (u : Fin N → α ⊕ Fin m) : κ := by
  classical
  exact if h : (∀ e : Fin m, ∃ i : Fin N, u i = Sum.inr e) ∧
      (∀ {e₁ e₂ : Fin m}, e₁ < e₂ → ∀ i : Fin N, u i = Sum.inr e₁ →
        ∃ j : Fin N, i < j ∧ u j = Sum.inr e₂)
    then c ⟨u, h.1, h.2⟩ else Classical.arbitrary κ

private lemma evalOnRaw_eq {α : Type*} {m N : ℕ} {κ : Type*} [Nonempty κ]
    (c : TrailingParamWord α m N → κ) (w : TrailingParamWord α m N) :
    evalOnRaw c w.idxFun = c w := by
  classical
  simp only [evalOnRaw]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨w.proper, fun he i hi ↦ w.rigid he i hi⟩)

private inductive LineSeq (α : Type) : ℕ → ℕ → Type
  | nil : LineSeq α 0 0
  | cons {K n R : ℕ} (l : Combinatorics.Line α (Fin n)) (rest : LineSeq α K R) :
      LineSeq α (K + 1) (n + R)

private def LineSeq.eval {α : Type} {K N r : ℕ} :
    LineSeq α K N → (Fin K → Unit ⊕ Fin r) → (Fin K → α) → (Fin N → α ⊕ Fin r)
  | .nil, _, _ => Fin.elim0
  | .cons l rest, w, a =>
    let head : Fin _ → α ⊕ Fin r := match w 0 with
      | Sum.inl () => fun i ↦ Sum.inl (l (a 0) i)
      | Sum.inr e => fun i ↦ (l.idxFun i).elim (Sum.inr e) Sum.inl
    Sum.elim head (rest.eval (w ∘ Fin.succ) (a ∘ Fin.succ)) ∘ finSumFinEquiv.symm

private lemma LineSeq.exists_eval_eq_of_eq {α : Type} {K N r : ℕ} (s : LineSeq α K N)
    (w : Fin K → Unit ⊕ Fin r) (a : Fin K → α) {e : Fin r} {k : Fin K} (hk : w k = Sum.inr e) :
    ∃ p : Fin N, s.eval w a p = Sum.inr e := by
  induction s with
  | nil => exact Fin.elim0 k
  | @cons K n R l rest ih =>
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · obtain ⟨i, hi⟩ := l.proper
      refine ⟨finSumFinEquiv (Sum.inl i), ?_⟩
      simp [LineSeq.eval, hk, hi]
    · obtain ⟨p₀, hp₀⟩ := ih (w ∘ Fin.succ) (a ∘ Fin.succ) hk
      refine ⟨finSumFinEquiv (Sum.inr p₀), ?_⟩
      simpa [LineSeq.eval] using hp₀

private lemma LineSeq.exists_lt_eval_eq_of_lt {α : Type} {K N r : ℕ} (s : LineSeq α K N)
    (w : Fin K → Unit ⊕ Fin r) (a : Fin K → α) {p : Fin N} {e₁ e₂ : Fin r}
    (hp : s.eval w a p = Sum.inr e₁)
    (hrig : ∀ k : Fin K, w k = Sum.inr e₁ → ∃ k' : Fin K, k < k' ∧ w k' = Sum.inr e₂) :
    ∃ p' : Fin N, p < p' ∧ s.eval w a p' = Sum.inr e₂ := by
  induction s with
  | nil => exact Fin.elim0 p
  | @cons K n R l rest ih =>
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective p
    rcases u with i | p₀
    · cases hw0 : w 0 with
      | inl _ => simp [LineSeq.eval, hw0] at hp
      | inr e =>
        have he : e = e₁ := by
          cases hli : l.idxFun i
          · simpa [LineSeq.eval, hw0, hli] using hp
          · simp [LineSeq.eval, hw0, hli] at hp
        subst he
        obtain ⟨k', hk'_pos, hk'⟩ := hrig 0 hw0
        rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨k₀, rfl⟩
        · exact absurd hk'_pos (lt_irrefl 0)
        · obtain ⟨p₀, hp₀⟩ := rest.exists_eval_eq_of_eq (w ∘ Fin.succ) (a ∘ Fin.succ) hk'
          refine ⟨finSumFinEquiv (Sum.inr p₀), Fin.lt_def.mpr (by simp; omega), ?_⟩
          simpa [LineSeq.eval] using hp₀
    · have hp₀ : rest.eval (w ∘ Fin.succ) (a ∘ Fin.succ) p₀ = Sum.inr e₁ := by
        simpa [LineSeq.eval] using hp
      have hrig' : ∀ k₀ : Fin K, (w ∘ Fin.succ) k₀ = Sum.inr e₁ →
          ∃ k₀' : Fin K, k₀ < k₀' ∧ (w ∘ Fin.succ) k₀' = Sum.inr e₂ := by
        intro k₀ hk₀
        obtain ⟨k', hk', hk'_eq⟩ := hrig k₀.succ hk₀
        rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨k₀', rfl⟩
        · exact absurd hk' (Fin.not_lt_zero k₀.succ)
        · exact ⟨k₀', Fin.succ_lt_succ_iff.mp hk', hk'_eq⟩
      obtain ⟨p₀', hp₀_lt, hp₀'⟩ := ih (w ∘ Fin.succ) (a ∘ Fin.succ) hp₀ hrig'
      refine ⟨finSumFinEquiv (Sum.inr p₀'), ?_, ?_⟩
      · simpa [Fin.natAdd_lt_natAdd_iff] using hp₀_lt
      · simpa [LineSeq.eval] using hp₀'

private def LineSeq.toTrailingParamWord {α : Type} {K N r : ℕ} (s : LineSeq α K N)
    (w : TrailingParamWord Unit r K) (a : Fin K → α) : TrailingParamWord α r N where
  idxFun := s.eval w.idxFun a
  proper e := let ⟨_, hk⟩ := w.proper e; s.exists_eval_eq_of_eq w.idxFun a hk
  rigid he _ hp := s.exists_lt_eval_eq_of_lt w.idxFun a hp (fun _ hk ↦ w.rigid he _ hk)

private lemma LineSeq.eval_comp {α : Type} {K N m M : ℕ} (s : LineSeq α K N)
    (W' : Fin K → Unit ⊕ Fin M) (σ : Fin M → α ⊕ Fin m) (a₀ : α) :
    (fun p ↦ (s.eval W' (fun _ ↦ a₀) p).elim Sum.inl σ) =
      s.eval (fun k ↦ (W' k).elim Sum.inl (fun j ↦ (σ j).map (fun _ ↦ ()) _root_.id))
        (fun k ↦ match W' k with
          | Sum.inl () => a₀
          | Sum.inr j => (σ j).elim _root_.id (fun _ ↦ a₀)) := by
  induction s with
  | nil => ext p; exact Fin.elim0 p
  | @cons K n R l rest ih =>
    ext p
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective p
    rcases u with i | p₀
    · cases hW : W' 0 with
      | inl _ => simp [LineSeq.eval, hW]
      | inr j =>
        cases hli : l.idxFun i <;> cases hσ : σ j <;>
          simp [LineSeq.eval, hW, hli, hσ, Combinatorics.Line.coe_apply]
    · simpa [LineSeq.eval, Function.comp_def] using congrFun (ih (W' ∘ Fin.succ)) p₀

private lemma exists_lineSeq_invariant (α : Type) [Finite α] [Nonempty α] (m : ℕ)
    (κ : Type) [Finite κ] (K : ℕ) :
    ∀ (P : Type) [Finite P], ∃ N : ℕ, ∀ C : P → (Fin N → α ⊕ Fin m) → κ,
      ∃ s : LineSeq α K N, ∀ (p : P) (w : Fin K → Unit ⊕ Fin m) (a : Fin K → α),
        C p (s.eval w a) = C p (s.eval w (fun _ ↦ Classical.arbitrary α)) := by
  induction K with
  | zero =>
    intro P _
    exact ⟨0, fun _ ↦ ⟨LineSeq.nil, fun _ _ _ ↦ rfl⟩⟩
  | succ K ih =>
    intro P _
    obtain ⟨R, hR⟩ := ih (P × Option (Fin m))
    obtain ⟨ι, _, hι⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension α (P → (Fin R → α ⊕ Fin m) → κ)
    let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι + R, fun C ↦ ?_⟩
    let C_head : (ι → α) → (P → (Fin R → α ⊕ Fin m) → κ) := fun v p u ↦
      C p (Sum.elim (Sum.inl ∘ v ∘ eι.symm) u ∘ finSumFinEquiv.symm)
    obtain ⟨l₀, col₀, hl₀⟩ := hι C_head
    let l₀' : Combinatorics.Line α (Fin (Fintype.card ι)) :=
      ⟨l₀.idxFun ∘ eι.symm, let ⟨i, hi⟩ := l₀.proper; ⟨eι i, by simpa using hi⟩⟩
    have hl₀' : ∀ (x : α) (p : P) (u : Fin R → α ⊕ Fin m),
        C p (Sum.elim (fun i ↦ Sum.inl (l₀' x i)) u ∘ finSumFinEquiv.symm) = col₀ p u := by
      intro x p u
      have hv : (fun i : Fin (Fintype.card ι) ↦ l₀' x i) = l₀ x ∘ eι.symm := by
        ext i; simp [l₀', Combinatorics.Line.coe_apply]
      have hx := congrFun (congrFun (hl₀ x) p) u
      simpa [C_head, Function.comp_def, l₀', Combinatorics.Line.coe_apply] using hx
    let C' : P × Option (Fin m) → (Fin R → α ⊕ Fin m) → κ
      | (p, none), u => col₀ p u
      | (p, some e), u =>
        C p (Sum.elim (fun i ↦ (l₀'.idxFun i).elim (Sum.inr e) Sum.inl) u ∘ finSumFinEquiv.symm)
    obtain ⟨s', hs'⟩ := hR C'
    refine ⟨LineSeq.cons l₀' s', fun p w a ↦ ?_⟩
    cases hw0 : w 0 with
    | inl u0 =>
      obtain rfl : u0 = () := Subsingleton.elim u0 ()
      have h1 : C p ((LineSeq.cons l₀' s').eval w a) =
          C' (p, none) (s'.eval (w ∘ Fin.succ) (a ∘ Fin.succ)) := by
        simpa [LineSeq.eval, hw0, C', Combinatorics.Line.coe_apply] using
          hl₀' (a 0) p (s'.eval (w ∘ Fin.succ) (a ∘ Fin.succ))
      have h2 : C p ((LineSeq.cons l₀' s').eval w (fun _ ↦ Classical.arbitrary α)) =
          C' (p, none) (s'.eval (w ∘ Fin.succ) (fun _ ↦ Classical.arbitrary α)) := by
        simpa [LineSeq.eval, hw0, C', Combinatorics.Line.coe_apply, Function.comp_def] using
          hl₀' (Classical.arbitrary α) p (s'.eval (w ∘ Fin.succ) (fun _ ↦ Classical.arbitrary α))
      rw [h1, h2]
      exact hs' (p, none) (w ∘ Fin.succ) (a ∘ Fin.succ)
    | inr e =>
      simpa [LineSeq.eval, hw0, C', Function.comp_def] using
        hs' (p, some e) (w ∘ Fin.succ) (a ∘ Fin.succ)

private theorem gr_of_unit (α : Type) [Finite α] [Nonempty α] (m M : ℕ) (κ : Type) [Finite κ]
    [Nonempty κ]
    (hUnit : ∃ K : ℕ, ∀ c' : TrailingParamWord Unit m K → κ,
      ∃ W' : TrailingParamWord Unit M K, W'.IsMono c') :
    ∃ N : ℕ, ∀ c : TrailingParamWord α m N → κ, ∃ W : TrailingParamWord α M N, W.IsMono c := by
  classical
  obtain ⟨K, hK⟩ := hUnit
  obtain ⟨N, hN⟩ := exists_lineSeq_invariant α m κ K Unit
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨s, hs⟩ := hN (fun _ u ↦ evalOnRaw c u)
  let a₀ : α := Classical.arbitrary α
  let c' : TrailingParamWord Unit m K → κ := fun w' ↦ c (s.toTrailingParamWord w' (fun _ ↦ a₀))
  obtain ⟨W', col, hW'⟩ := hK c'
  refine ⟨s.toTrailingParamWord W' (fun _ ↦ a₀), col, fun σ ↦ ?_⟩
  let σ_unit : TrailingParamWord Unit m M := σ.mapAlphabet (fun _ ↦ ())
  let a_of : Fin K → α := fun k ↦ match W'.idxFun k with
    | Sum.inl () => a₀
    | Sum.inr j => (σ.idxFun j).elim _root_.id (fun _ ↦ a₀)
  have hidx_eq : (W'.comp σ_unit).idxFun =
      fun k ↦ (W'.idxFun k).elim Sum.inl (fun j ↦ (σ.idxFun j).map (fun _ ↦ ()) _root_.id) := by
    ext k; cases hW : W'.idxFun k <;> simp [σ_unit, hW]
  have hcomp_eq : ((s.toTrailingParamWord W' (fun _ ↦ a₀)).comp σ).idxFun =
      s.eval (W'.comp σ_unit).idxFun a_of := by
    rw [hidx_eq]
    ext p
    simpa [LineSeq.toTrailingParamWord, a_of] using
      congrFun (LineSeq.eval_comp s W'.idxFun σ.idxFun a₀) p
  calc
    c ((s.toTrailingParamWord W' (fun _ ↦ a₀)).comp σ)
        = evalOnRaw c ((s.toTrailingParamWord W' (fun _ ↦ a₀)).comp σ).idxFun :=
          (evalOnRaw_eq c _).symm
    _ = evalOnRaw c (s.eval (W'.comp σ_unit).idxFun a_of) := by rw [hcomp_eq]
    _ = evalOnRaw c (s.eval (W'.comp σ_unit).idxFun (fun _ ↦ a₀)) :=
          hs () (W'.comp σ_unit).idxFun a_of
    _ = c' (W'.comp σ_unit) := evalOnRaw_eq c (s.toTrailingParamWord (W'.comp σ_unit) (fun _ ↦ a₀))
    _ = col := hW' σ_unit

end ReductionToUnit

/-! ### 3. Inductive Proof of Graham--Rothschild over `Unit`, `Empty`, and General Alphabets -/

section InductionProof

private lemma fin_eq_last_or_castSucc {n : ℕ} (j : Fin (n + 1)) :
    j = Fin.last n ∨ ∃ j₀ : Fin n, j = j₀.castSucc := by
  by_cases h : j = Fin.last n
  · exact Or.inl h
  · refine Or.inr ⟨⟨j.val, Nat.lt_of_le_of_ne (Fin.is_le j) ?_⟩, Fin.ext rfl⟩
    intro heq
    exact h (Fin.ext heq)

private def constWord {α : Type*} (a : α) (n : ℕ) : TrailingParamWord α 0 n where
  idxFun _ := Sum.inl a
  proper e := Fin.elim0 e
  rigid {e₁} _ _ _ := Fin.elim0 e₁

private def padPrefix {α : Type*} (a : α) (m N : ℕ) (hm : m ≤ N) : TrailingParamWord α m N where
  idxFun i := if hi : i.val < m then Sum.inr ⟨i.val, hi⟩ else Sum.inl a
  proper e := ⟨⟨e.val, lt_of_lt_of_le e.isLt hm⟩, by simp [e.isLt]⟩
  rigid {e₁ e₂} _ i hi := by
    have hi_lt : i.val < m := by by_contra hnot; simp [hnot] at hi
    simp only [hi_lt, ↓reduceDIte, Sum.inr.injEq] at hi
    have h1 : i.val = e₁.val := congrArg Fin.val hi
    exact ⟨⟨e₂.val, lt_of_lt_of_le e₂.isLt hm⟩, by change i.val < e₂.val; omega, by simp [e₂.isLt]⟩

private lemma gr_unit_zero (M : ℕ) (κ : Type) :
    ∃ N : ℕ, ∀ c : TrailingParamWord Unit 0 N → κ,
      ∃ W : TrailingParamWord Unit M N, W.IsMono c := by
  refine ⟨M, fun c ↦ ⟨id Unit M, c (constWord () M), fun σ ↦ ?_⟩⟩
  rw [id_comp, Subsingleton.elim σ (constWord () M)]

private def truncUnit {M N : ℕ} (W₀ : TrailingParamWord Unit (M + 1) N) (K : ℕ) (hK : K ≤ M + 1) :
    TrailingParamWord Unit K N where
  idxFun p := match W₀.idxFun p with
    | Sum.inl () => Sum.inl ()
    | Sum.inr j => if hj : j.val < K then Sum.inr ⟨j.val, hj⟩ else Sum.inl ()
  proper e := by
    obtain ⟨p, hp⟩ := W₀.proper ⟨e.val, lt_of_lt_of_le e.isLt hK⟩
    exact ⟨p, by simp [hp, e.isLt]⟩
  rigid {e₁ e₂} he p hp := by
    cases hW : W₀.idxFun p with
    | inl _ => simp [hW] at hp
    | inr j =>
      simp only [hW] at hp
      split_ifs at hp with hj
      · obtain rfl : e₁ = ⟨j.val, hj⟩ := (Sum.inr.inj hp).symm
        obtain ⟨q, hq_lt, hq⟩ := W₀.rigid (show (⟨j.val, lt_of_lt_of_le hj hK⟩ : Fin (M + 1)) <
          ⟨e₂.val, lt_of_lt_of_le e₂.isLt hK⟩ from he) p hW
        exact ⟨q, hq_lt, by simp [hq, e₂.isLt]⟩

private def extendLastUnit {k0 N0 M : ℕ} (hN0 : N0 ≤ M)
    (D' : TrailingParamWord Unit k0 N0) : TrailingParamWord Unit (k0 + 1) (M + 1) where
  idxFun j :=
    if hj : j.val < N0 then (D'.idxFun ⟨j.val, hj⟩).map _root_.id Fin.castSucc
    else if j.val < M then Sum.inl ()
    else Sum.inr (Fin.last k0)
  proper e := by
    refine Fin.lastCases ⟨Fin.last M, ?_⟩ (fun e₀ ↦ ?_) e
    · have h1 : ¬ M < N0 := by omega
      simp [h1]
    · obtain ⟨j0, hj0⟩ := D'.proper e₀
      exact ⟨⟨j0.val, by omega⟩, by simp [j0.isLt, hj0]⟩
  rigid {e₁ e₂} he j hj := by
    have hjN0 : j.val < N0 := by
      by_contra hnot
      simp only [hnot, ↓reduceDIte] at hj
      split_ifs at hj
      have hlt_k0 : e₁.val < k0 := Nat.lt_of_lt_of_le he (Fin.is_le e₂)
      have hlast : (Fin.last k0 : Fin (k0 + 1)) = e₁ := Sum.inr.inj hj
      rw [← hlast] at hlt_k0
      simp at hlt_k0
    simp only [hjN0, ↓reduceDIte] at hj
    cases hD : D'.idxFun ⟨j.val, hjN0⟩ with
    | inl _ => simp [hD] at hj
    | inr d₁ =>
      simp only [hD, Sum.map_inr, Sum.inr.injEq] at hj
      rcases fin_eq_last_or_castSucc e₂ with rfl | ⟨d₂, rfl⟩
      · refine ⟨Fin.last M, by change j.val < M; omega, ?_⟩
        have h1 : ¬ M < N0 := by omega
        simp [h1]
      · have hd12 : d₁ < d₂ := by
          change d₁.val < d₂.val
          have h1 : e₁.val < d₂.val := by simpa [Fin.val_castSucc] using Fin.lt_def.mp he
          have h2 : d₁.val = e₁.val := congrArg Fin.val hj
          omega
        obtain ⟨j0', hj0'_lt, hj0'⟩ := D'.rigid hd12 ⟨j.val, hjN0⟩ hD
        exact ⟨⟨j0'.val, by omega⟩, hj0'_lt, by simp [j0'.isLt, hj0']⟩

private def dropLastUnit {m k0 : ℕ} (σ : TrailingParamWord Unit (m + 1) (k0 + 1))
    (hlast : σ.idxFun (Fin.last k0) = Sum.inl ()) : TrailingParamWord Unit (m + 1) k0 where
  idxFun e := σ.idxFun e.castSucc
  proper e := by
    obtain ⟨j, hj⟩ := σ.proper e
    rcases fin_eq_last_or_castSucc j with rfl | ⟨e₀, rfl⟩
    · rw [hlast] at hj; simp at hj
    · exact ⟨e₀, hj⟩
  rigid {e₁ e₂} he e hσ := by
    obtain ⟨j, hj, hjσ⟩ := σ.rigid he e.castSucc hσ
    rcases fin_eq_last_or_castSucc j with rfl | ⟨e₀, rfl⟩
    · rw [hlast] at hjσ; simp at hjσ
    · exact ⟨e₀, Fin.castSucc_lt_castSucc_iff.mp hj, hjσ⟩

private def toOptionUnitWord {m M : ℕ} (τ : TrailingParamWord Unit (m + 1) (M + 1))
    (hlast : τ.idxFun (Fin.last M) = Sum.inr (Fin.last m)) :
    TrailingParamWord (Option Unit) m M where
  idxFun j := match τ.idxFun j.castSucc with
    | Sum.inl () => Sum.inl none
    | Sum.inr e => Fin.lastCases (Sum.inl (some ())) Sum.inr e
  proper e := by
    obtain ⟨j, hj⟩ := τ.proper e.castSucc
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j₀, rfl⟩
    · rw [hlast] at hj
      exact absurd (Sum.inr.inj hj) (Fin.ne_of_gt (Fin.castSucc_lt_last e))
    · exact ⟨j₀, by simp [hj]⟩
  rigid {e₁ e₂} he j hj := by
    have hτj : τ.idxFun j.castSucc = Sum.inr e₁.castSucc := by
      cases h : τ.idxFun j.castSucc with
      | inl _ => simp [h] at hj
      | inr e =>
        simp only [h] at hj
        refine congrArg Sum.inr ?_
        revert hj
        refine Fin.lastCases (fun h ↦ by simp at h) (fun e₀ h ↦ ?_) e
        simp only [Fin.lastCases_castSucc, Sum.inr.injEq] at h
        rw [h]
    obtain ⟨q, hq_lt, hq⟩ := τ.rigid (Fin.castSucc_lt_castSucc_iff.mpr he) j.castSucc hτj
    rcases fin_eq_last_or_castSucc q with rfl | ⟨q₀, rfl⟩
    · rw [hlast] at hq
      exact absurd (Sum.inr.inj hq) (Fin.ne_of_gt (Fin.castSucc_lt_last e₂))
    · exact ⟨q₀, Fin.castSucc_lt_castSucc_iff.mp hq_lt, by simp [hq]⟩

private def appendNoneOptionUnit {m M : ℕ} (σ₀ : TrailingParamWord (Option Unit) m M) :
    TrailingParamWord (Option Unit) m (M + 1) where
  idxFun := Fin.lastCases (Sum.inl (some ())) σ₀.idxFun
  proper e := let ⟨j, hj⟩ := σ₀.proper e; ⟨j.castSucc, by simp [hj]⟩
  rigid {e₁ e₂} he j hj := by
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j₀, rfl⟩
    · simp at hj
    · simp only [Fin.lastCases_castSucc] at hj
      obtain ⟨q₀, hq₀_lt, hq₀⟩ := σ₀.rigid he j₀ hj
      exact ⟨q₀.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hq₀_lt, by simp [hq₀]⟩

private def ofOptionUnitLast {M N : ℕ} (L : TrailingParamWord (Option Unit) (M + 1) N) :
    TrailingParamWord Unit (M + 1) N where
  idxFun p := match L.idxFun p with
    | Sum.inl none => Sum.inl ()
    | Sum.inl (some ()) => Sum.inr (Fin.last M)
    | Sum.inr j => Sum.inr j
  proper j := let ⟨p, hp⟩ := L.proper j; ⟨p, by simp [hp]⟩
  rigid {j₁ j₂} hj p hp := by
    cases hL : L.idxFun p with
    | inl o =>
      cases o with
      | none => simp [hL] at hp
      | some _ =>
        simp only [hL, Sum.inr.injEq] at hp
        exact absurd hp.symm (Fin.ne_of_lt (lt_of_lt_of_le hj (Fin.le_last j₂)))
    | inr j =>
      simp only [hL, Sum.inr.injEq] at hp
      subst hp
      obtain ⟨q, hq_lt, hq⟩ := L.rigid hj p hL
      exact ⟨q, hq_lt, by simp [hq]⟩

private def toUnitSuccRaw {m N : ℕ} (u : Fin N → Option Unit ⊕ Fin m) :
    Fin N → Unit ⊕ Fin (m + 1) := fun p ↦ match u p with
  | Sum.inl none => Sum.inl ()
  | Sum.inl (some ()) => Sum.inr (Fin.last m)
  | Sum.inr e => Sum.inr e.castSucc

private lemma ofOptionUnitLast_comp_eq {m M N : ℕ} (L : TrailingParamWord (Option Unit) (M + 1) N)
    (τ : TrailingParamWord Unit (m + 1) (M + 1))
    (hlast : τ.idxFun (Fin.last M) = Sum.inr (Fin.last m)) :
    ((ofOptionUnitLast L).comp τ).idxFun =
      toUnitSuccRaw (L.comp (appendNoneOptionUnit (toOptionUnitWord τ hlast))).idxFun := by
  ext p
  cases hL : L.idxFun p with
  | inl o =>
    cases o with
    | none => simp [ofOptionUnitLast, toUnitSuccRaw, hL]
    | some _ => simp [ofOptionUnitLast, toUnitSuccRaw, hL, hlast]
  | inr j =>
    simp only [comp_idxFun, ofOptionUnitLast, hL, Sum.elim_inr, toUnitSuccRaw]
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j₀, rfl⟩
    · simp [appendNoneOptionUnit, hlast]
    · simp only [appendNoneOptionUnit, Fin.lastCases_castSucc, toOptionUnitWord]
      cases hτ : τ.idxFun j₀.castSucc with
      | inl u => simp
      | inr e => refine Fin.lastCases ?_ (fun e₀ ↦ ?_) e <;> simp

private def castParam {α : Type*} {m₁ m₂ n : ℕ} (h : m₁ = m₂) (w : TrailingParamWord α m₁ n) :
    TrailingParamWord α m₂ n := by
  subst h; exact w

private lemma exists_comp_castParam {α : Type*} {m m₁ m₂ n : ℕ} (h : m₁ = m₂)
    (W : TrailingParamWord α m₁ n) (σ : TrailingParamWord α m m₂) :
    ∃ σ' : TrailingParamWord α m m₁, (castParam h W).comp σ = W.comp σ' := by
  subst h
  exact ⟨σ, rfl⟩

private lemma gr_unit_succ_aux (m r : ℕ)
    (ih_opt : ∀ M' : ℕ, ∃ N : ℕ, ∀ c : TrailingParamWord (Option Unit) m N → Fin r,
      ∃ L : TrailingParamWord (Option Unit) M' N, L.IsMono c) :
    ∀ S : ℕ, ∀ k : Fin r → ℕ, (∀ i : Fin r, m ≤ k i) → (∑ i : Fin r, (k i - m)) = S →
      ∃ N : ℕ, ∀ c : TrailingParamWord Unit (m + 1) N → Fin r,
        ∃ i : Fin r, ∃ W : TrailingParamWord Unit (k i) N,
          ∀ σ : TrailingParamWord Unit (m + 1) (k i),
          c (W.comp σ) = i := by
  classical
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ihS =>
    intro k hk_ge hkS
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨m + 1, fun c ↦ Fin.elim0 (c (id Unit (m + 1)))⟩
    · by_cases hzero : ∃ i₀ : Fin r, k i₀ = m
      · obtain ⟨i₀, hi₀⟩ := hzero
        refine ⟨m, fun c ↦ ⟨i₀, ?_⟩⟩
        rw [hi₀]
        exact ⟨id Unit m, fun σ ↦ absurd σ.le (by omega)⟩
      · push Not at hzero
        have hk_gt : ∀ i : Fin r, m < k i := fun i ↦ lt_of_le_of_ne (hk_ge i) (Ne.symm (hzero i))
        have hlt : ∀ i₀ : Fin r, (∑ i : Fin r, (Function.update k i₀ (k i₀ - 1) i - m)) < S := by
          intro i₀
          have hsum_upd :
              (∑ i : Fin r, (Function.update k i₀ (k i₀ - 1) i - m)) + (k i₀ - m) =
                (∑ i : Fin r, (k i - m)) + (k i₀ - 1 - m) := by
            rw [← Finset.add_sum_erase _ (fun i ↦ Function.update k i₀ (k i₀ - 1) i - m)
                (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ (fun i ↦ k i - m) (Finset.mem_univ i₀)]
            have herase :
                ∑ i ∈ Finset.univ.erase i₀, (Function.update k i₀ (k i₀ - 1) i - m) =
                  ∑ i ∈ Finset.univ.erase i₀, (k i - m) :=
              Finset.sum_congr rfl fun i hi ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [Function.update_self, herase]
            omega
          have := hk_gt i₀
          omega
        have hk'_ge : ∀ (i₀ i : Fin r), m ≤ Function.update k i₀ (k i₀ - 1) i := by
          intro i₀ i
          by_cases hii₀ : i = i₀
          · subst hii₀; simp; have := hk_gt i; omega
          · rw [Function.update_of_ne hii₀]; exact hk_ge i
        choose N_rec hN_rec using fun i₀ : Fin r ↦
          ihS (∑ i : Fin r, (Function.update k i₀ (k i₀ - 1) i - m)) (hlt i₀)
            (Function.update k i₀ (k i₀ - 1)) (hk'_ge i₀) rfl
        let M : ℕ := Finset.univ.sup N_rec
        have hN_le : ∀ i₀ : Fin r, N_rec i₀ ≤ M := fun i₀ ↦
          Finset.le_sup (Finset.mem_univ i₀)
        obtain ⟨N, hN⟩ := ih_opt (M + 1)
        refine ⟨N, fun c ↦ ?_⟩
        have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩
        let c' : TrailingParamWord (Option Unit) m N → Fin r :=
          fun u ↦ evalOnRaw c (toUnitSuccRaw u.idxFun)
        obtain ⟨L, i₀, hL⟩ := hN c'
        let W₀ : TrailingParamWord Unit (M + 1) N := ofOptionUnitLast L
        have hW₀_last : ∀ τ : TrailingParamWord Unit (m + 1) (M + 1),
            τ.idxFun (Fin.last M) = Sum.inr (Fin.last m) → c (W₀.comp τ) = i₀ := by
          intro τ hτlast
          have heq := ofOptionUnitLast_comp_eq L τ hτlast
          have hc'_eq : c' (L.comp (appendNoneOptionUnit (toOptionUnitWord τ hτlast))) =
              c (W₀.comp τ) := by
            change evalOnRaw c (toUnitSuccRaw _) = c (W₀.comp τ)
            rw [← heq, evalOnRaw_eq]
          rw [← hc'_eq]
          exact hL (appendNoneOptionUnit (toOptionUnitWord τ hτlast))
        let E' : TrailingParamWord Unit (N_rec i₀) N :=
          truncUnit W₀ (N_rec i₀) (by have := hN_le i₀; omega)
        obtain ⟨i, D', hD'⟩ := hN_rec i₀ (fun w ↦ c (E'.comp w))
        by_cases hii₀ : i = i₀
        · subst hii₀
          have hk_eq : Function.update k i (k i - 1) i = k i - 1 := Function.update_self i _ k
          have hk_succ : Function.update k i (k i - 1) i + 1 = k i := by
            rw [hk_eq]; have := hk_gt i; omega
          let k0 := Function.update k i (k i - 1) i
          let D_ext : TrailingParamWord Unit (k0 + 1) (M + 1) := extendLastUnit (hN_le i) D'
          refine ⟨i, castParam hk_succ (W₀.comp D_ext), fun σ ↦ ?_⟩
          obtain ⟨σ0, hσ0⟩ := exists_comp_castParam hk_succ (W₀.comp D_ext) σ
          rw [hσ0, comp_assoc]
          cases hσlast : σ0.idxFun (Fin.last k0) with
          | inr e =>
            rcases fin_eq_last_or_castSucc e with rfl | ⟨e₀, rfl⟩
            · apply hW₀_last
              have h1 : ¬ M < N_rec i := by have := hN_le i; omega
              have hD_last : D_ext.idxFun (Fin.last M) = Sum.inr (Fin.last k0) := by
                simp [D_ext, extendLastUnit, h1]
              simp [hD_last, hσlast]
            · obtain ⟨q, hq, _⟩ := σ0.rigid (Fin.castSucc_lt_last e₀) (Fin.last k0) hσlast
              exact absurd hq (not_lt_of_ge (Fin.le_last q))
          | inl u =>
            obtain rfl : u = () := Subsingleton.elim u ()
            let σ_pre : TrailingParamWord Unit (m + 1) k0 := dropLastUnit σ0 hσlast
            have hcomp_eq : W₀.comp (D_ext.comp σ0) = E'.comp (D'.comp σ_pre) := by
              ext p
              cases hW : W₀.idxFun p with
              | inl _ => simp [hW, E', truncUnit]
              | inr j =>
                simp only [comp_idxFun, hW, Sum.elim_inr, E', truncUnit]
                by_cases hj : j.val < N_rec i
                · simp only [hj, ↓reduceDIte, D_ext, extendLastUnit, comp_idxFun, Sum.elim_inr]
                  cases D'.idxFun ⟨j.val, hj⟩ with
                  | inl _ => simp
                  | inr d => simp [σ_pre, dropLastUnit]
                · simp only [hj, ↓reduceDIte, D_ext, extendLastUnit]
                  by_cases hjM : j.val < M
                  · simp [hjM]
                  · have hj2 : j.val < M + 1 := j.isLt
                    have hj_last : j = Fin.last M := Fin.ext (by simp; omega)
                    rw [hj_last]
                    simp [hσlast]
            rw [hcomp_eq]
            exact hD' σ_pre
        · have hk_eq : Function.update k i₀ (k i₀ - 1) i = k i :=
            Function.update_of_ne hii₀ _ k
          refine ⟨i, castParam hk_eq (E'.comp D'), fun σ ↦ ?_⟩
          obtain ⟨σ', hσ'⟩ := exists_comp_castParam hk_eq (E'.comp D') σ
          rw [hσ', comp_assoc]
          exact hD' σ'

private theorem gr_unit_succ (m : ℕ)
    (ih_m : ∀ (M' : ℕ) (κ' : Type) [Finite κ'], ∃ N : ℕ, ∀ c : TrailingParamWord Unit m N → κ',
      ∃ L : TrailingParamWord Unit M' N, L.IsMono c) :
    ∀ (M : ℕ) (κ : Type) [Finite κ], ∃ N : ℕ, ∀ c : TrailingParamWord Unit (m + 1) N → κ,
      ∃ W : TrailingParamWord Unit M N, W.IsMono c := by
  intro M κ _
  by_cases hκ : IsEmpty κ
  · exact ⟨max (m + 1) M, fun c ↦
      isEmptyElim (c (padPrefix () (m + 1) (max (m + 1) M) (le_max_left _ _)))⟩
  · rw [not_isEmpty_iff] at hκ
    cases nonempty_fintype κ
    by_cases hM : M ≤ m
    · refine ⟨M, fun c ↦ ⟨id Unit M, Classical.arbitrary κ, fun σ ↦ absurd σ.le (by omega)⟩⟩
    · have hm_le : m ≤ M := by omega
      have ih_opt : ∀ M' : ℕ, ∃ N : ℕ,
          ∀ c : TrailingParamWord (Option Unit) m N → Fin (Fintype.card κ),
          ∃ L : TrailingParamWord (Option Unit) M' N, L.IsMono c := fun M' ↦
        gr_of_unit (Option Unit) m M' (Fin (Fintype.card κ)) (ih_m M' (Fin (Fintype.card κ)))
      obtain ⟨N, hN⟩ := gr_unit_succ_aux m (Fintype.card κ) ih_opt
        (∑ _ : Fin (Fintype.card κ), (M - m)) (fun _ ↦ M) (fun _ ↦ hm_le) rfl
      refine ⟨N, fun c ↦ ?_⟩
      let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
      obtain ⟨i, W, hW⟩ := hN (eκ ∘ c)
      refine ⟨W, eκ.symm i, fun σ ↦ eκ.injective (by simpa using hW σ)⟩

private theorem gr_unit_type0 :
    ∀ (m M : ℕ) (κ : Type) [Finite κ], ∃ N : ℕ, ∀ c : TrailingParamWord Unit m N → κ,
      ∃ W : TrailingParamWord Unit M N, W.IsMono c := by
  intro m
  induction m with
  | zero => intro M κ _; exact gr_unit_zero M κ
  | succ m ih => exact gr_unit_succ m ih

private def toEmptyLastRaw {m N : ℕ} (u : TrailingParamWord Unit m N) :
    Fin N → Empty ⊕ Fin (m + 1) :=
  fun p ↦ match u.idxFun p with
    | Sum.inl () => Sum.inr (Fin.last m)
    | Sum.inr e => Sum.inr e.castSucc

private def ofUnitToEmptyLast {M N : ℕ} (L : TrailingParamWord Unit (M + 1) N) :
    TrailingParamWord Empty (M + 1) N where
  idxFun p := match L.idxFun p with
    | Sum.inl () => Sum.inr (Fin.last M)
    | Sum.inr j => Sum.inr j
  proper j := let ⟨p, hp⟩ := L.proper j; ⟨p, by simp [hp]⟩
  rigid {j₁ j₂} hj p hp := by
    cases hL : L.idxFun p with
    | inl _ =>
      simp only [hL, Sum.inr.injEq] at hp
      exact absurd hp.symm (Fin.ne_of_lt (lt_of_lt_of_le hj (Fin.le_last j₂)))
    | inr j =>
      simp only [hL, Sum.inr.injEq] at hp
      subst hp
      obtain ⟨q, hq_lt, hq⟩ := L.rigid hj p hL
      exact ⟨q, hq_lt, by simp [hq]⟩

private def emptyToUnitPrefix {m M : ℕ} (σ : TrailingParamWord Empty (m + 1) (M + 1)) :
    TrailingParamWord Unit m (M + 1) where
  idxFun j := match σ.idxFun j with
    | Sum.inl a => Empty.elim a
    | Sum.inr e => Fin.lastCases (Sum.inl ()) Sum.inr e
  proper e := let ⟨j, hj⟩ := σ.proper e.castSucc; ⟨j, by simp [hj]⟩
  rigid {e₁ e₂} he j hj := by
    have hσj : σ.idxFun j = Sum.inr e₁.castSucc := by
      cases h : σ.idxFun j with
      | inl a => exact Empty.elim a
      | inr e =>
        simp only [h] at hj
        refine congrArg Sum.inr ?_
        revert hj
        refine Fin.lastCases (fun h ↦ by simp at h) (fun e₀ h ↦ ?_) e
        simp only [Fin.lastCases_castSucc, Sum.inr.injEq] at h
        rw [h]
    obtain ⟨q, hq_lt, hq⟩ := σ.rigid (Fin.castSucc_lt_castSucc_iff.mpr he) j hσj
    exact ⟨q, hq_lt, by simp [hq]⟩

private theorem gr_empty_type0 (m M : ℕ) (κ : Type) [Finite κ] :
    ∃ N : ℕ, ∀ c : TrailingParamWord Empty m N → κ,
      ∃ W : TrailingParamWord Empty M N, W.IsMono c := by
  classical
  by_cases hκ : IsEmpty κ
  · cases m with
    | zero => exact ⟨0, fun c ↦ isEmptyElim (c (id Empty 0))⟩
    | succ m => exact ⟨m + 1, fun c ↦ isEmptyElim (c (id Empty (m + 1)))⟩
  · rw [not_isEmpty_iff] at hκ
    by_cases hM : M < m
    · refine ⟨M, fun c ↦ ⟨id Empty M, Classical.arbitrary κ, fun σ ↦ absurd σ.le (by omega)⟩⟩
    · have hm_le : m ≤ M := by omega
      rcases m with _ | m
      · cases M with
        | zero =>
          refine ⟨0, fun c ↦ ⟨id Empty 0, c (id Empty 0), fun σ ↦ ?_⟩⟩
          rw [id_comp, Subsingleton.elim σ (id Empty 0)]
        | succ M =>
          refine ⟨M + 1, fun c ↦ ⟨id Empty (M + 1), Classical.arbitrary κ, fun σ ↦ ?_⟩⟩
          rcases σ.idxFun 0 with a | e
          · exact Empty.elim a
          · exact Fin.elim0 e
      · rcases m with _ | m
        · refine ⟨M, fun c ↦ ⟨id Empty M, c ⟨fun _ ↦ Sum.inr 0, fun e ↦ ?_,
            fun {e₁ e₂} he ↦ absurd he (by omega)⟩, fun σ ↦ ?_⟩⟩
          · obtain rfl : e = 0 := Fin.eq_zero e
            exact ⟨⟨0, hm_le⟩, rfl⟩
          · rw [id_comp]
            exact congrArg c
              (@Subsingleton.elim (TrailingParamWord Empty 1 M) instSubsingletonEmptyOne _ _)
        · have hM_pos : 0 < M := by omega
          obtain ⟨M0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hM_pos)
          obtain ⟨N, hN⟩ := gr_unit_type0 (m + 1) (M0 + 1) κ
          refine ⟨N, fun c ↦ ?_⟩
          let c' : TrailingParamWord Unit (m + 1) N → κ := fun u ↦ evalOnRaw c (toEmptyLastRaw u)
          obtain ⟨L, col, hL⟩ := hN c'
          let W := ofUnitToEmptyLast L
          refine ⟨W, col, fun σ ↦ ?_⟩
          have hσlast : σ.idxFun (Fin.last M0) = Sum.inr (Fin.last (m + 1)) := by
            cases h : σ.idxFun (Fin.last M0) with
            | inl a => exact Empty.elim a
            | inr e =>
              rcases fin_eq_last_or_castSucc e with rfl | ⟨e₀, rfl⟩
              · rfl
              · obtain ⟨q, hq, _⟩ := σ.rigid (Fin.castSucc_lt_last e₀) (Fin.last M0) h
                exact absurd hq (not_lt_of_ge (Fin.le_last q))
          let τ := emptyToUnitPrefix σ
          have heq : (W.comp σ).idxFun = toEmptyLastRaw (L.comp τ) := by
            ext p
            cases hLp : L.idxFun p with
            | inl _ => simp [W, ofUnitToEmptyLast, toEmptyLastRaw, hLp, hσlast]
            | inr j =>
              simp only [comp_idxFun, W, ofUnitToEmptyLast, hLp, Sum.elim_inr, toEmptyLastRaw, τ,
                emptyToUnitPrefix]
              cases hσj : σ.idxFun j with
              | inl a => exact Empty.elim a
              | inr e => refine Fin.lastCases ?_ (fun e₀ ↦ ?_) e <;> simp
          have hc'_eq : c' (L.comp τ) = c (W.comp σ) := by
            change evalOnRaw c (toEmptyLastRaw (L.comp τ)) = c (W.comp σ)
            rw [← heq, evalOnRaw_eq]
          rw [← hc'_eq]
          exact hL τ

private theorem exists_mono_in_high_dimension_type0 (α : Type) [Finite α] (m M : ℕ)
    (κ : Type) [Finite κ] :
    ∃ N : ℕ, ∀ c : TrailingParamWord α m N → κ, ∃ W : TrailingParamWord α M N, W.IsMono c := by
  by_cases hα : Nonempty α
  · by_cases hκ : IsEmpty κ
    · obtain ⟨a₀⟩ := hα
      exact ⟨max m M, fun c ↦
        isEmptyElim (c (padPrefix a₀ m (max m M) (le_max_left _ _)))⟩
    · rw [not_isEmpty_iff] at hκ
      exact gr_of_unit α m M κ (gr_unit_type0 m M κ)
  · rw [not_nonempty_iff] at hα
    obtain ⟨N, hN⟩ := gr_empty_type0 m M κ
    refine ⟨N, fun c ↦ ?_⟩
    let eα : α ≃ Empty := Equiv.equivEmpty α
    obtain ⟨W, hW⟩ := hN (c ∘ (mapAlphabetEquiv eα m N).symm)
    refine ⟨W.mapAlphabet eα.symm, ?_⟩
    rw [isMono_mapAlphabetEquiv_iff eα.symm]
    simpa [Function.comp_def] using hW

end InductionProof

section MainTheorem

/-- **Graham--Rothschild theorem for parameter words**: for any finite alphabet `α`, parameter
dimensions `m` and `M`, and finite color palette `κ`, there exists a length `N` such that every
`κ`-coloring of `TrailingParamWord α m N` admits a monochromatic word
`W : TrailingParamWord α M N`. -/
theorem exists_mono_in_high_dimension (α : Type*) [Finite α] (m M : ℕ) (κ : Type*) [Finite κ] :
    ∃ N : ℕ, ∀ c : TrailingParamWord α m N → κ, ∃ W : TrailingParamWord α M N, W.IsMono c := by
  cases nonempty_fintype α
  cases nonempty_fintype κ
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨N, hN⟩ :=
    exists_mono_in_high_dimension_type0 (Fin (Fintype.card α)) m M (Fin (Fintype.card κ))
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨W, hW⟩ := hN (eκ ∘ c ∘ (mapAlphabetEquiv eα m N).symm)
  refine ⟨W.mapAlphabet eα.symm, ?_⟩
  rw [isMono_mapAlphabetEquiv_iff eα.symm]
  have hW' : W.IsMono (eκ ∘ (c ∘ (mapAlphabetEquiv eα m N).symm)) := hW
  rw [isMono_comp_equiv] at hW'
  simpa [Function.comp_def] using hW'

private def padLeft {α : Type*} {r N₀ N : ℕ} (a : α) (h : N₀ ≤ N)
    (w : TrailingParamWord α r N₀) : TrailingParamWord α r N where
  idxFun i := if hi : i.val < N - N₀ then Sum.inl a else w.idxFun ⟨i.val - (N - N₀), by omega⟩
  proper e := by
    obtain ⟨j, hj⟩ := w.proper e
    refine ⟨⟨N - N₀ + j.val, by omega⟩, ?_⟩
    have hnot : ¬ N - N₀ + j.val < N - N₀ := by omega
    simp [hnot, hj]
  rigid {e₁ e₂} he i hi := by
    have hnot : ¬ i.val < N - N₀ := by by_contra hlt; simp [hlt] at hi
    simp only [hnot, ↓reduceDIte] at hi
    obtain ⟨j₀, hj₀_lt, hj₀⟩ := w.rigid he ⟨i.val - (N - N₀), by omega⟩ hi
    refine ⟨⟨N - N₀ + j₀.val, by omega⟩, ?_, ?_⟩
    · change i.val < N - N₀ + j₀.val
      change i.val - (N - N₀) < j₀.val at hj₀_lt
      omega
    · have hnot2 : ¬ N - N₀ + j₀.val < N - N₀ := by omega
      simp [hnot2, hj₀]

private lemma padLeft_comp {α : Type*} {m M N₀ N : ℕ} (a : α) (h : N₀ ≤ N)
    (W : TrailingParamWord α M N₀) (σ : TrailingParamWord α m M) :
    (padLeft a h W).comp σ = padLeft a h (W.comp σ) := by
  ext i
  by_cases hi : i.val < N - N₀ <;> simp [padLeft, hi]

private def stretchTail {α : Type*} {r N₀ N : ℕ} (h1 : 1 ≤ N₀) (h : N₀ ≤ N)
    (w : TrailingParamWord α r N₀) : TrailingParamWord α r N where
  idxFun i := w.idxFun ⟨min i.val (N₀ - 1), by omega⟩
  proper e := by
    obtain ⟨j, hj⟩ := w.proper e
    refine ⟨Fin.castLE h j, ?_⟩
    have hmin : min j.val (N₀ - 1) = j.val := min_eq_left (by omega)
    simpa [hmin] using hj
  rigid {e₁ e₂} he i hi := by
    have hmin_lt : min i.val (N₀ - 1) < N₀ - 1 := by
      by_contra hnot
      have hmin_eq : min i.val (N₀ - 1) = N₀ - 1 := by omega
      have hilast : (⟨min i.val (N₀ - 1), by omega⟩ : Fin N₀) = ⟨N₀ - 1, by omega⟩ :=
        Fin.ext hmin_eq
      rw [hilast] at hi
      obtain ⟨j, hj, _⟩ := w.rigid he ⟨N₀ - 1, by omega⟩ hi
      have hjl : j.val < N₀ := j.isLt
      have hij : N₀ - 1 < j.val := hj
      omega
    obtain ⟨j₀, hj₀_lt, hj₀⟩ := w.rigid he ⟨min i.val (N₀ - 1), by omega⟩ hi
    refine ⟨Fin.castLE h j₀, ?_, ?_⟩
    · change i.val < j₀.val
      change min i.val (N₀ - 1) < j₀.val at hj₀_lt
      omega
    · have hmin_j : min j₀.val (N₀ - 1) = j₀.val := min_eq_left (by omega)
      simpa [hmin_j] using hj₀

private lemma stretchTail_comp {α : Type*} {m M N₀ N : ℕ} (h1 : 1 ≤ N₀) (h : N₀ ≤ N)
    (W : TrailingParamWord α M N₀) (σ : TrailingParamWord α m M) :
    (stretchTail h1 h W).comp σ = stretchTail h1 h (W.comp σ) := by
  ext i
  simp [stretchTail]

/-- Threshold-monotonicity form of the Graham--Rothschild theorem: whenever `α` is nonempty or
`0 < M` (with `0 < m` or `Nonempty κ` to exclude empty-domain vacuity), there exists a threshold
`N₀` such that every length `N ≥ N₀` forces a monochromatic `M`-parameter word. -/
theorem exists_mono_in_high_dimension_ge (α : Type*) [Finite α] (m M : ℕ) (κ : Type*) [Finite κ]
    (h : Nonempty α ∨ (0 < M ∧ (0 < m ∨ Nonempty κ))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : TrailingParamWord α m N → κ,
      ∃ W : TrailingParamWord α M N, W.IsMono c := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    obtain ⟨N₀, hN₀⟩ := exists_mono_in_high_dimension α m M κ
    refine ⟨N₀, fun N hle c ↦ ?_⟩
    obtain ⟨W₀, col, hcol⟩ := hN₀ (fun w ↦ c (padLeft a₀ hle w))
    exact ⟨padLeft a₀ hle W₀, col, fun σ ↦ by simpa [padLeft_comp] using hcol σ⟩
  · rcases h with hα_pos | ⟨hM, hm_or_κ⟩
    · exact absurd hα_pos hα
    · by_cases hκ : IsEmpty κ
      · rcases hm_or_κ with hm | hne
        · refine ⟨m, fun N hle c ↦ ?_⟩
          exact isEmptyElim (c ⟨fun i ↦ if hi : i.val < m then Sum.inr ⟨i.val, hi⟩
            else Sum.inr ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩,
            fun e ↦ ⟨⟨e.val, lt_of_lt_of_le e.isLt hle⟩, by simp [e.isLt]⟩,
            fun {e₁ e₂} he i hi ↦ by
              by_cases hi_lt : i.val < m
              · simp only [hi_lt, ↓reduceDIte, Sum.inr.injEq] at hi
                have h1 : i.val = e₁.val := congrArg Fin.val hi
                exact ⟨⟨e₂.val, lt_of_lt_of_le e₂.isLt hle⟩, by change i.val < e₂.val; omega,
                  by simp [e₂.isLt]⟩
              · simp only [hi_lt, ↓reduceDIte, Sum.inr.injEq] at hi
                have h1 : e₁.val = m - 1 := congrArg Fin.val hi.symm
                have hlt : e₁.val < e₂.val := he
                omega⟩)
        · obtain ⟨k₀⟩ := hne
          exact isEmptyElim k₀
      · rw [not_isEmpty_iff] at hκ
        obtain ⟨N₀, hN₀⟩ := exists_mono_in_high_dimension α m M κ
        have hN₀_ge : M ≤ N₀ := by
          obtain ⟨W₀, _⟩ := hN₀ (fun _ ↦ Classical.arbitrary κ)
          exact W₀.le
        have h1 : 1 ≤ N₀ := lt_of_lt_of_le hM hN₀_ge
        refine ⟨N₀, fun N hle c ↦ ?_⟩
        obtain ⟨W₀, col, hcol⟩ := hN₀ (fun w ↦ c (stretchTail h1 hle w))
        exact ⟨stretchTail h1 hle W₀, col, fun σ ↦ by simpa [stretchTail_comp] using hcol σ⟩

end MainTheorem

/-! ### 4. Positive and Negative Rigidity Witnesses -/

section Witnesses

/-- Positive and negative witnesses separating rigid last-occurrence parameter words from arbitrary
combinatorial subspaces:
1. There exists `w : TrailingParamWord Bool 2 4` whose first parameter occurrence is `1` (failing
   first-occurrence rigidity) yet whose last occurrences satisfy `w.lastOcc 0 < w.lastOcc 1`.
2. There exists a `2`-dimensional combinatorial subspace
   `l : Combinatorics.Subspace (Fin 2) Bool (Fin 3)` (specifically
   `![Sum.inr 0, Sum.inr 1, Sum.inr 0]`) that does not arise from any rigid
   `TrailingParamWord Bool 2 3`. -/
theorem exists_rigid_and_not_rigid_witness :
    (∃ w : TrailingParamWord Bool 2 4, w.idxFun 0 = Sum.inr 1 ∧ w.idxFun 1 = Sum.inl true ∧
      w.idxFun 2 = Sum.inr 0 ∧ w.idxFun 3 = Sum.inr 1 ∧ w.lastOcc 0 < w.lastOcc 1) ∧
    (∃ l : Combinatorics.Subspace (Fin 2) Bool (Fin 3),
      ¬ ∃ w : TrailingParamWord Bool 2 3, w.toSubspace = l) := by
  refine ⟨⟨⟨![Sum.inr 1, Sum.inl true, Sum.inr 0, Sum.inr 1], by decide, by decide⟩,
      rfl, rfl, rfl, rfl, lastOcc_strictMono _ (by decide)⟩,
    ⟨⟨![Sum.inr 0, Sum.inr 1, Sum.inr 0], by decide⟩, ?_⟩⟩
  rintro ⟨w, hw⟩
  have h0 : w.idxFun 2 = Sum.inr 0 := by
    have := congrFun (congrArg Combinatorics.Subspace.idxFun hw) 2
    simpa using this
  obtain ⟨j, hj_lt, _⟩ := w.rigid (by decide : (0 : Fin 2) < 1) 2 h0
  exact absurd hj_lt (not_lt_of_ge (Fin.le_last j))

end Witnesses

end TrailingParamWord

end Combinatorics
