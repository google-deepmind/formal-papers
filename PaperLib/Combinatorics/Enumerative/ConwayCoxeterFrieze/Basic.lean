module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Conway–Coxeter Frieze Patterns

Canonical theory of classical positive integral closed Conway–Coxeter frieze patterns of width `m`
(period `n = m + 3`) over `ℤ`: the strip carrier, boundary zeros and ones, unimodular diamond rule,
shift and reflection symmetries, three-term diagonal recurrence, uniqueness from quiddity,
`SL₂(ℤ)` transfer matrices, `(m + 3)`-periodicity `(CC1)`, unimodular vector lifts, Ptolemy
identities, glide-reflection symmetry, ear detection (`quiddity = 1`), inverse V-strip cutting and
gluing bijections, and concrete small witnesses (`m = 0, 1, 2`).

## Main declarations

- `PaperLib.Combinatorics.ClassicalFrieze`: canonical positive integral closed frieze pattern of
  width `m`, with `ext_strip`, `ext_interior`, `mkStrip`, `quiddity`, `quiddityFin`, `natEntry`,
  `diagSeq`, `shift`, `shiftEquiv`, `reflect`, and `reflectEquiv`.
- `PaperLib.Combinatorics.ClassicalFrieze.recurrence`,
  `PaperLib.Combinatorics.ClassicalFrieze.eq_of_quiddity_eq`:
  three-term diagonal recurrence and uniqueness from the full quiddity sequence.
- `PaperLib.Combinatorics.ClassicalFrieze.transferMatrix`, `transferMatrixProd`,
  `transferMatrixProd_period`, `quiddity_add_period`, `entry_add_period`, `eq_of_quiddityFin_eq`:
  `SL₂(ℤ)` transfer matrices, period-`(m + 3)` antimonodromy `P = -1`, `(m + 3)`-periodicity
  `(CC1)`, and uniqueness from one period of quiddity values.
- `PaperLib.Combinatorics.ClassicalFrieze.vecLift`, `det_vecLift_eq_entry`, `ptolemy`, `glide`:
  anti-periodic unimodular vector lift in `ℤ²`, four-term Ptolemy identity, and unconditional
  glide-reflection symmetry `entry i j = entry j (i + m + 3)`.
- `PaperLib.Combinatorics.ClassicalFrieze.exists_quiddity_eq_one`,
  `two_le_quiddity_sub_one_of_eq_one`, `two_le_quiddity_add_one_of_eq_one`, `reduceAtZero`,
  `reduce`, `extendAtZero`, `cutZeroEquiv`, `cutEquiv`:
  ear existence in the quiddity row, neighbor lower bounds `≥ 2`, inverse V-strip cutting and
  gluing maps, and exact cutting/gluing bijections.
- `PaperLib.Combinatorics.ClassicalFrieze.triangleFrieze`, `instUniqueClassicalFriezeZero`,
  `quadFriezeZero`, `quadFriezeOne`, `pentagonFrieze`:
  canonical small frieze witnesses for `m = 0, 1, 2`.

## References

- H. S. M. Coxeter, *Frieze patterns*, Acta Arith. **18** (1971), 297–310,
  DOI `10.4064/aa-18-1-297-310`.
- J. H. Conway and H. S. M. Coxeter, *Triangulated polygons and frieze patterns*,
  Math. Gaz. **57** (1973), no. 401, 175–183, DOI `10.2307/3615561`.
- S. Morier-Genoud, *Coxeter's frieze patterns at the crossroads of algebra, geometry and
  combinatorics*, Bull. London Math. Soc. **47** (2015), no. 6, 895–938,
  DOI `10.1112/blms/bdv070`.
- R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781139871495`.
* Takeru Kuwana, Katsuhiko Matsuzaki, *A Conway-Coxeter theorem for decorated frieze patterns*,
  arXiv:2609.06029 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Classical Frieze Pattern Carrier and Symmetries -/

/-- A classical positive integral closed Conway–Coxeter frieze pattern of width `m` (and period
`n = m + 3`). Entries outside the strip `0 ≤ j - i ≤ m + 3` are normalized to `0`. -/
@[ext]
structure ClassicalFrieze (m : ℕ) where
  /-- Entry `W(i, j)` of the frieze pattern, normalized to `0` outside `0 ≤ j - i ≤ m + 3`. -/
  entry : ℤ → ℤ → ℤ
  /-- Top boundary diagonal `j = i` vanishes. -/
  zero_top : ∀ i : ℤ, entry i i = 0
  /-- Bottom boundary diagonal `j = i + m + 3` vanishes. -/
  zero_bot : ∀ i : ℤ, entry i (i + (m : ℤ) + 3) = 0
  /-- First nontrivial boundary row `j = i + 1` is identically `1`. -/
  one_top : ∀ i : ℤ, entry i (i + 1) = 1
  /-- Last nontrivial boundary row `j = i + m + 2` is identically `1`. -/
  one_bot : ∀ i : ℤ, entry i (i + (m : ℤ) + 2) = 1
  /-- Interior strip entries `1 ≤ j - i ≤ m + 2` are strictly positive integers. -/
  pos : ∀ i j : ℤ, 1 ≤ j - i → j - i ≤ (m : ℤ) + 2 → 0 < entry i j
  /-- Every elementary `2 × 2` diamond inside the strip is unimodular. -/
  diamond : ∀ i j : ℤ, 1 ≤ j - i → j - i ≤ (m : ℤ) + 2 →
    entry i j * entry (i + 1) (j + 1) - entry (i + 1) j * entry i (j + 1) = 1
  /-- Entries outside the strip `0 ≤ j - i ≤ m + 3` vanish. -/
  zero_outside : ∀ i j : ℤ, ¬ (0 ≤ j - i ∧ j - i ≤ (m : ℤ) + 3) → entry i j = 0

namespace ClassicalFrieze

/-- Two frieze patterns of width `m` are equal if their entries agree on `0 ≤ j - i ≤ m + 3`. -/
theorem ext_strip {m : ℕ} {F₁ F₂ : ClassicalFrieze m}
    (h : ∀ i j : ℤ, 0 ≤ j - i → j - i ≤ (m : ℤ) + 3 → F₁.entry i j = F₂.entry i j) :
    F₁ = F₂ := by
  ext i j
  by_cases hs : 0 ≤ j - i ∧ j - i ≤ (m : ℤ) + 3
  · exact h i j hs.1 hs.2
  · rw [F₁.zero_outside i j hs, F₂.zero_outside i j hs]

/-- Two frieze patterns of the same width are equal if their interior entries agree. -/
theorem ext_interior {m : ℕ} {F₁ F₂ : ClassicalFrieze m}
    (h : ∀ i j : ℤ, 1 ≤ j - i → j - i ≤ (m : ℤ) + 2 → F₁.entry i j = F₂.entry i j) :
    F₁ = F₂ := by
  refine ext_strip fun i j h1 h2 ↦ ?_
  by_cases h0 : j - i = 0
  · obtain rfl : j = i := by omega
    rw [F₁.zero_top, F₂.zero_top]
  · by_cases htop : j - i = (m : ℤ) + 3
    · obtain rfl : j = i + (m : ℤ) + 3 := by omega
      rw [F₁.zero_bot, F₂.zero_bot]
    · exact h i j (by omega) (by omega)

theorem entry_ne_zero {m : ℕ} (F : ClassicalFrieze m) {i j : ℤ}
    (h1 : 1 ≤ j - i) (h2 : j - i ≤ (m : ℤ) + 2) : F.entry i j ≠ 0 :=
  ne_of_gt (F.pos i j h1 h2)

theorem nonneg {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) : 0 ≤ F.entry i j := by
  by_cases hs : 0 ≤ j - i ∧ j - i ≤ (m : ℤ) + 3
  · by_cases h0 : j - i = 0
    · obtain rfl : j = i := by omega
      rw [F.zero_top]
    · by_cases htop : j - i = (m : ℤ) + 3
      · obtain rfl : j = i + (m : ℤ) + 3 := by omega
        rw [F.zero_bot]
      · exact le_of_lt (F.pos i j (by omega) (by omega))
  · rw [F.zero_outside i j hs]

/-- Construct a `ClassicalFrieze m` from any function `W : ℤ → ℤ → ℤ` satisfying the strip axioms,
automatically normalizing entries outside `0 ≤ j - i ≤ m + 3` to `0`. -/
def mkStrip (m : ℕ) (W : ℤ → ℤ → ℤ)
    (h0 : ∀ i : ℤ, W i i = 0)
    (hbot : ∀ i : ℤ, W i (i + (m : ℤ) + 3) = 0)
    (h1 : ∀ i : ℤ, W i (i + 1) = 1)
    (hone : ∀ i : ℤ, W i (i + (m : ℤ) + 2) = 1)
    (hpos : ∀ i j : ℤ, 1 ≤ j - i → j - i ≤ (m : ℤ) + 2 → 0 < W i j)
    (hdia : ∀ i j : ℤ, 1 ≤ j - i → j - i ≤ (m : ℤ) + 2 →
      W i j * W (i + 1) (j + 1) - W (i + 1) j * W i (j + 1) = 1) :
    ClassicalFrieze m where
  entry i j := if 0 ≤ j - i ∧ j - i ≤ (m : ℤ) + 3 then W i j else 0
  zero_top i := by rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; exact h0 i
  zero_bot i := by rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; exact hbot i
  one_top i := by rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; exact h1 i
  one_bot i := by rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; exact hone i
  pos i j hp1 hp2 := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; exact hpos i j hp1 hp2
  diamond i j hp1 hp2 := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    exact hdia i j hp1 hp2
  zero_outside i j h := by rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

@[grind =] theorem mkStrip_apply_of_mem {m : ℕ} {W : ℤ → ℤ → ℤ}
    {h0 hbot h1 hone hpos hdia} {i j : ℤ} (hlo : 0 ≤ j - i) (hhi : j - i ≤ (m : ℤ) + 3) :
    (mkStrip m W h0 hbot h1 hone hpos hdia).entry i j = W i j := by
  change (if 0 ≤ j - i ∧ j - i ≤ (m : ℤ) + 3 then W i j else 0) = W i j
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlo, hhi⟩ h]

theorem mkStrip_apply_of_not_mem {m : ℕ} {W : ℤ → ℤ → ℤ}
    {h0 hbot h1 hone hpos hdia} {i j : ℤ} (h : ¬ (0 ≤ j - i ∧ j - i ≤ (m : ℤ) + 3)) :
    (mkStrip m W h0 hbot h1 hone hpos hdia).entry i j = 0 :=
  (mkStrip m W h0 hbot h1 hone hpos hdia).zero_outside i j h

/-- The quiddity sequence `a_i = W(i, i + 2)` of a classical frieze pattern. -/
def quiddity {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) : ℤ := F.entry i (i + 2)

lemma quiddity_def {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) :
    F.quiddity i = F.entry i (i + 2) := by unfold quiddity; rfl

theorem quiddity_pos {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) : 0 < F.quiddity i :=
  F.pos i (i + 2) (by omega) (by omega)

theorem quiddity_ne_zero {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) : F.quiddity i ≠ 0 :=
  ne_of_gt (F.quiddity_pos i)

@[simp] theorem quiddity_eq_one_of_zero (F : ClassicalFrieze 0) (i : ℤ) : F.quiddity i = 1 := by
  simpa only [quiddity_def, Nat.cast_zero, add_zero] using F.one_bot i

/-- The finite-indexed quiddity tuple `Fin (m + 3) → ℤ` of a classical frieze pattern. -/
def quiddityFin {m : ℕ} (F : ClassicalFrieze m) (i : Fin (m + 3)) : ℤ := F.quiddity i.val

lemma quiddityFin_def {m : ℕ} (F : ClassicalFrieze m) (i : Fin (m + 3)) :
    F.quiddityFin i = F.quiddity i.val := by unfold quiddityFin; rfl

/-- The natural-number entry `W(i, j).toNat` of a classical frieze pattern. -/
def natEntry {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) : ℕ := (F.entry i j).toNat

lemma natEntry_def {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) :
    F.natEntry i j = (F.entry i j).toNat := by unfold natEntry; rfl

@[simp] theorem coe_natEntry {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) :
    (F.natEntry i j : ℤ) = F.entry i j :=
  Int.toNat_of_nonneg (F.nonneg i j)

theorem natEntry_pos {m : ℕ} (F : ClassicalFrieze m) {i j : ℤ}
    (h1 : 1 ≤ j - i) (h2 : j - i ≤ (m : ℤ) + 2) : 0 < F.natEntry i j := by
  rw [natEntry_def, Int.lt_toNat]; exact F.pos i j h1 h2

/-- The `r`-th entry along the downward-right diagonal starting at `(s, s)`. -/
def diagSeq {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) (r : ℕ) : ℤ := F.entry s (s + r)

lemma diagSeq_def {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) (r : ℕ) :
    F.diagSeq s r = F.entry s (s + r) := by unfold diagSeq; rfl

@[simp] theorem diagSeq_zero {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) : F.diagSeq s 0 = 0 := by
  simpa only [diagSeq_def, Nat.cast_zero, add_zero] using F.zero_top s

@[simp] theorem diagSeq_one {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) : F.diagSeq s 1 = 1 := by
  simpa only [diagSeq_def, Nat.cast_one] using F.one_top s

@[simp] theorem diagSeq_two {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) :
    F.diagSeq s 2 = F.quiddity s := by
  simp only [diagSeq_def, Nat.cast_ofNat, quiddity_def]

@[simp] theorem diagSeq_add_two {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) :
    F.diagSeq s (m + 2) = 1 := by
  simpa only [diagSeq_def, Nat.cast_add, Nat.cast_ofNat, add_assoc] using F.one_bot s

@[simp] theorem diagSeq_add_three {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) :
    F.diagSeq s (m + 3) = 0 := by
  simpa only [diagSeq_def, Nat.cast_add, Nat.cast_ofNat, add_assoc] using F.zero_bot s

/-- Translate a classical frieze pattern horizontally by `k : ℤ`. -/
def shift {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) : ClassicalFrieze m where
  entry i j := F.entry (i + k) (j + k)
  zero_top i := F.zero_top (i + k)
  zero_bot i := by rw [show i + (m : ℤ) + 3 + k = i + k + (m : ℤ) + 3 by ring]; exact F.zero_bot _
  one_top i := by rw [show i + 1 + k = i + k + 1 by ring]; exact F.one_top _
  one_bot i := by rw [show i + (m : ℤ) + 2 + k = i + k + (m : ℤ) + 2 by ring]; exact F.one_bot _
  pos i j h1 h2 := F.pos (i + k) (j + k) (by omega) (by omega)
  diamond i j h1 h2 := by
    simpa only [add_right_comm] using F.diamond (i + k) (j + k) (by omega) (by omega)
  zero_outside i j h := F.zero_outside (i + k) (j + k) (by simpa only [add_sub_add_right_eq_sub])

lemma shift_def {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) :
    (F.shift k).entry = fun i j ↦ F.entry (i + k) (j + k) := by unfold shift; rfl

@[simp, grind =] theorem shift_entry {m : ℕ} (F : ClassicalFrieze m) (k i j : ℤ) :
    (F.shift k).entry i j = F.entry (i + k) (j + k) := by rw [shift_def]

@[simp, grind =] theorem shift_quiddity {m : ℕ} (F : ClassicalFrieze m) (k i : ℤ) :
    (F.shift k).quiddity i = F.quiddity (i + k) := by
  simp only [quiddity_def, shift_entry, add_right_comm]

@[simp] theorem shift_zero {m : ℕ} (F : ClassicalFrieze m) : F.shift 0 = F := by ext i j; simp

@[simp] theorem shift_add {m : ℕ} (F : ClassicalFrieze m) (k₁ k₂ : ℤ) :
    (F.shift k₁).shift k₂ = F.shift (k₁ + k₂) := by ext i j; simp [add_assoc, add_comm k₂ k₁]

/-- Shifting a frieze pattern by `k : ℤ` as a bijection on `ClassicalFrieze m`. -/
def shiftEquiv (m : ℕ) (k : ℤ) : ClassicalFrieze m ≃ ClassicalFrieze m where
  toFun F := F.shift k
  invFun F := F.shift (-k)
  left_inv F := by simp
  right_inv F := by simp

lemma shiftEquiv_def (m : ℕ) (k : ℤ) :
    shiftEquiv m k =
      ⟨fun F ↦ F.shift k, fun F ↦ F.shift (-k), fun F ↦ by simp, fun F ↦ by simp⟩ := by
  unfold shiftEquiv; rfl

@[simp, grind =] lemma shiftEquiv_apply (m : ℕ) (k : ℤ) (F : ClassicalFrieze m) :
    shiftEquiv m k F = F.shift k := by rw [shiftEquiv_def]; rfl

@[simp, grind =] lemma shiftEquiv_symm_apply (m : ℕ) (k : ℤ) (F : ClassicalFrieze m) :
    (shiftEquiv m k).symm F = F.shift (-k) := by rw [shiftEquiv_def]; rfl

/-- Reflect a classical frieze pattern across the vertical symmetry `(i, j) ↦ (-j, -i)`. -/
def reflect {m : ℕ} (F : ClassicalFrieze m) : ClassicalFrieze m where
  entry i j := F.entry (-j) (-i)
  zero_top i := F.zero_top (-i)
  zero_bot i := by
    have h := F.zero_bot (-(i + (m : ℤ) + 3))
    rwa [show -(i + (m : ℤ) + 3) + (m : ℤ) + 3 = -i by ring] at h
  one_top i := by have h := F.one_top (-(i + 1)); rwa [show -(i + 1) + 1 = -i by ring] at h
  one_bot i := by
    have h := F.one_bot (-(i + (m : ℤ) + 2))
    rwa [show -(i + (m : ℤ) + 2) + (m : ℤ) + 2 = -i by ring] at h
  pos i j h1 h2 := F.pos (-j) (-i) (by omega) (by omega)
  diamond i j h1 h2 := by
    have hd := F.diamond (-j - 1) (-i - 1) (by omega) (by omega)
    rw [show (-j - 1 + 1 : ℤ) = -j by ring, show (-i - 1 + 1 : ℤ) = -i by ring] at hd
    rw [show -(j + 1) = -j - 1 by ring, show -(i + 1) = -i - 1 by ring]; linear_combination hd
  zero_outside i j h := F.zero_outside (-j) (-i) (by omega)

lemma reflect_def {m : ℕ} (F : ClassicalFrieze m) :
    F.reflect.entry = fun i j ↦ F.entry (-j) (-i) := by unfold reflect; rfl

@[simp, grind =] theorem reflect_entry {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) :
    F.reflect.entry i j = F.entry (-j) (-i) := by rw [reflect_def]

@[simp, grind =] theorem reflect_quiddity {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) :
    F.reflect.quiddity i = F.quiddity (-i - 2) := by
  simp only [quiddity_def, reflect_entry]
  rw [show -(i + 2) = -i - 2 by ring, show -i - 2 + 2 = -i by ring]

@[simp] theorem reflect_reflect {m : ℕ} (F : ClassicalFrieze m) :
    F.reflect.reflect = F := by ext i j; simp

/-- Strip reflection as an involutive bijection on `ClassicalFrieze m`. -/
def reflectEquiv (m : ℕ) : ClassicalFrieze m ≃ ClassicalFrieze m where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect

lemma reflectEquiv_def (m : ℕ) :
    reflectEquiv m = ⟨reflect, reflect, reflect_reflect, reflect_reflect⟩ := by
  unfold reflectEquiv; rfl

@[simp, grind =] lemma reflectEquiv_apply (m : ℕ) (F : ClassicalFrieze m) :
    reflectEquiv m F = F.reflect := by rw [reflectEquiv_def]; rfl

@[simp, grind =] lemma reflectEquiv_symm_apply (m : ℕ) (F : ClassicalFrieze m) :
    (reflectEquiv m).symm F = F.reflect := by rw [reflectEquiv_def]; rfl

/-! ### 2. Difference Recurrence and Uniqueness from Quiddity -/

/-- Three-term diagonal recurrence: `W(s, s + r + 2) = a_{s + r} * W(s, s + r + 1) - W(s, s + r)`
for all `s : ℤ` and `r ≤ m + 1`. -/
theorem recurrence {m : ℕ} (F : ClassicalFrieze m) :
    ∀ {r : ℕ}, r ≤ m + 1 → ∀ s : ℤ,
      F.entry s (s + r + 2) = F.quiddity (s + r) * F.entry s (s + r + 1) - F.entry s (s + r) := by
  intro r
  induction r with
  | zero =>
    intro _ s
    simp only [Nat.cast_zero, add_zero, F.one_top, mul_one, F.zero_top, sub_zero, quiddity_def]
  | succ r ih =>
    intro hr s
    have hd1 := F.diamond s (s + r + 1) (by omega) (by omega)
    have hd2 := F.diamond s (s + r + 2) (by omega) (by omega)
    rw [show s + (r : ℤ) + 1 + 1 = s + r + 2 by ring] at hd1
    rw [show s + (r : ℤ) + 2 + 1 = s + r + 3 by ring] at hd2
    have hih := ih (by omega) (s + 1)
    push_cast at hih ⊢
    rw [show s + 1 + (r : ℤ) + 2 = s + r + 3 by ring,
      show s + 1 + (r : ℤ) + 1 = s + r + 2 by ring,
      show s + 1 + (r : ℤ) = s + (r : ℤ) + 1 by ring] at hih
    have hpos : F.entry (s + 1) (s + r + 2) ≠ 0 :=
      F.entry_ne_zero (i := s + 1) (j := s + r + 2) (by omega) (by omega)
    have hcomb :
        F.entry (s + 1) (s + r + 2) * (F.entry s (s + r + 3) + F.entry s (s + r + 1)) =
        F.entry (s + 1) (s + r + 2) *
          (F.quiddity (s + (r : ℤ) + 1) * F.entry s (s + r + 2)) := by
      linear_combination (hd1 - hd2) + F.entry s (s + r + 2) * hih
    have hcancel := mul_left_cancel₀ hpos hcomb
    rw [show s + ((r : ℤ) + 1) + 2 = s + r + 3 by ring,
      show s + ((r : ℤ) + 1) + 1 = s + r + 2 by ring,
      show s + ((r : ℤ) + 1) = s + r + 1 by ring]
    linear_combination hcancel

theorem diagSeq_recurrence {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) {r : ℕ} (hr : r ≤ m + 1) :
    F.diagSeq s (r + 2) = F.quiddity (s + r) * F.diagSeq s (r + 1) - F.diagSeq s r := by
  simp only [diagSeq_def]; push_cast
  rw [show s + ((r : ℤ) + 2) = s + r + 2 by ring, show s + ((r : ℤ) + 1) = s + r + 1 by ring]
  exact F.recurrence hr s

/-- Explicit formula for the second nontrivial row `W(s, s + 3) = a_s * a_{s + 1} - 1`. -/
theorem entry_add_three {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) :
    F.entry s (s + 3) = F.quiddity s * F.quiddity (s + 1) - 1 := by
  have h := F.recurrence (r := 1) (by omega) s
  simp only [Nat.cast_one] at h
  rw [show s + 1 + 2 = s + 3 by ring, show s + 1 + 1 = s + 2 by ring] at h
  rw [h, F.one_top, ← F.quiddity_def s, mul_comm]

/-- Symmetry of the penultimate nontrivial row: `W(s, s + m + 1) = a_{s + m + 1}`. -/
theorem entry_add_sub_two {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) :
    F.entry s (s + (m : ℤ) + 1) = F.quiddity (s + (m : ℤ) + 1) := by
  have h := F.recurrence (r := m + 1) (le_refl _) s
  push_cast at h
  rw [show s + ((m : ℤ) + 1) + 2 = s + (m : ℤ) + 3 by ring,
    show s + ((m : ℤ) + 1) + 1 = s + (m : ℤ) + 2 by ring,
    show s + ((m : ℤ) + 1) = s + (m : ℤ) + 1 by ring,
    F.zero_bot, F.one_bot, mul_one] at h
  linarith

theorem entry_add_eq_of_quiddity_eq {m : ℕ} {F₁ F₂ : ClassicalFrieze m} {s : ℤ} {r : ℕ}
    (hr : r ≤ m + 3) (hq : ∀ k : ℕ, k ≤ m + 1 → F₁.quiddity (s + k) = F₂.quiddity (s + k)) :
    F₁.entry s (s + r) = F₂.entry s (s + r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp only [Nat.cast_zero, add_zero, F₁.zero_top, F₂.zero_top]
    | 1 => simp only [Nat.cast_one, F₁.one_top, F₂.one_top]
    | r + 2 =>
      have hrec1 := F₁.recurrence (r := r) (by omega) s
      have hrec2 := F₂.recurrence (r := r) (by omega) s
      have hih1 := ih (r + 1) (by omega) (by omega)
      have hih0 := ih r (by omega) (by omega)
      push_cast at hrec1 hrec2 hih1 hih0 ⊢
      rw [show s + ((r : ℤ) + 1) = s + r + 1 by ring] at hih1
      rw [show s + ((r : ℤ) + 2) = s + r + 2 by ring, hrec1, hrec2, hq r (by omega), hih1, hih0]

/-- Uniqueness from quiddity: two classical frieze patterns of width `m` with identical quiddity
sequences are equal. -/
theorem eq_of_quiddity_eq {m : ℕ} {F₁ F₂ : ClassicalFrieze m}
    (hq : ∀ i : ℤ, F₁.quiddity i = F₂.quiddity i) : F₁ = F₂ := by
  refine ext_strip fun i j hlo hhi ↦ ?_
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hlo
  rw [show j = i + r by omega]
  exact entry_add_eq_of_quiddity_eq (by omega) fun k _ ↦ hq (i + k)

theorem eq_of_zero {F₁ F₂ : ClassicalFrieze 0} : F₁ = F₂ :=
  eq_of_quiddity_eq fun i ↦ by simp only [quiddity_eq_one_of_zero]

/-! ### 3. Transfer Matrices and `(m + 3)`-Periodicity (`CC1`) -/

/-- The `2 × 2` unimodular transfer matrix `![[a, -1], [1, 0]]` over a ring `R`. -/
def transferMatrix {R : Type*} [Ring R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, -1; 1, 0]

lemma transferMatrix_def {R : Type*} [Ring R] (a : R) :
    transferMatrix a = !![a, -1; 1, 0] := by
  unfold transferMatrix; rfl

@[simp] theorem transferMatrix_zero_zero {R : Type*} [Ring R] (a : R) :
    transferMatrix a 0 0 = a := by
  rw [transferMatrix_def]; rfl

@[simp] theorem det_transferMatrix {R : Type*} [CommRing R] (a : R) :
    (transferMatrix a).det = 1 := by
  simp only [transferMatrix_def, Matrix.det_fin_two_of, mul_zero, neg_mul, one_mul, zero_sub,
    neg_neg]

theorem transferMatrix_mul_inv {R : Type*} [Ring R] (a : R) :
    transferMatrix a * !![0, 1; -1, a] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transferMatrix_def]

theorem inv_mul_transferMatrix {R : Type*} [Ring R] (a : R) :
    !![0, 1; -1, a] * transferMatrix a = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transferMatrix_def]

/-- Left-accumulated transfer-matrix product `T(q(s + k - 1)) * ... * T(q(s))`. -/
@[expose] def transferMatrixProd {R : Type*} [Ring R] (q : ℤ → R) (s : ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | k + 1 => transferMatrix (q (s + k)) * transferMatrixProd q s k

@[simp] theorem transferMatrixProd_zero {R : Type*} [Ring R] (q : ℤ → R) (s : ℤ) :
    transferMatrixProd q s 0 = 1 := rfl

@[simp] theorem transferMatrixProd_succ {R : Type*} [Ring R] (q : ℤ → R) (s : ℤ) (k : ℕ) :
    transferMatrixProd q s (k + 1) =
      transferMatrix (q (s + k)) * transferMatrixProd q s k := rfl

theorem transferMatrixProd_add {R : Type*} [Ring R] (q : ℤ → R) (s : ℤ) (a b : ℕ) :
    transferMatrixProd q s (a + b) =
      transferMatrixProd q (s + a) b * transferMatrixProd q s a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, transferMatrixProd_succ, transferMatrixProd_succ, ih, mul_assoc]
    push_cast; rw [add_assoc]

theorem transferMatrixProd_succ_right {R : Type*} [Ring R] (q : ℤ → R) (s : ℤ) (k : ℕ) :
    transferMatrixProd q s (k + 1) =
      transferMatrixProd q (s + 1) k * transferMatrix (q s) := by
  have h := transferMatrixProd_add q s 1 k
  rw [add_comm 1 k, Nat.cast_one] at h
  simpa only [transferMatrixProd_succ, Nat.cast_zero, add_zero, transferMatrixProd_zero,
    mul_one] using h

@[simp] theorem det_transferMatrixProd {R : Type*} [CommRing R] (q : ℤ → R) (s : ℤ) (k : ℕ) :
    (transferMatrixProd q s k).det = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [transferMatrixProd_succ, Matrix.det_mul, det_transferMatrix, ih, one_mul]

private def stripPairMatrix {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  !![F.entry s (s + k + 1), F.entry (s + 1) (s + k + 1);
     F.entry s (s + k),     F.entry (s + 1) (s + k)]

private lemma transferMatrixProd_mul_signDiag {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) :
    ∀ {k : ℕ}, 1 ≤ k → k ≤ m + 2 →
      transferMatrixProd F.quiddity s k * !![1, 0; 0, -1] = stripPairMatrix F s k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    by_cases hk0 : k = 0
    · subst hk0
      have h00 : F.entry s (s + ((0 + 1 : ℕ) : ℤ) + 1) = F.quiddity s := by
        rw [Nat.zero_add, Nat.cast_one, add_assoc, show (1 : ℤ) + 1 = 2 by ring, F.quiddity_def]
      have h01 : F.entry (s + 1) (s + ((0 + 1 : ℕ) : ℤ) + 1) = 1 := by
        rw [Nat.zero_add, Nat.cast_one, show s + 1 + 1 = (s + 1) + 1 by ring, F.one_top]
      have h10 : F.entry s (s + ((0 + 1 : ℕ) : ℤ)) = 1 := by
        rw [Nat.zero_add, Nat.cast_one, F.one_top]
      have h11 : F.entry (s + 1) (s + ((0 + 1 : ℕ) : ℤ)) = 0 := by
        rw [Nat.zero_add, Nat.cast_one, F.zero_top]
      rw [transferMatrixProd_succ, transferMatrixProd_zero, mul_one, Nat.cast_zero, add_zero,
        transferMatrix_def, stripPairMatrix, h00, h01, h10, h11]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have hk1 : 1 ≤ k := by omega
      rw [transferMatrixProd_succ, mul_assoc, ih hk1 (by omega)]
      have hrec0 := F.recurrence (r := k) (by omega) s
      have hrec1 := F.recurrence (r := k - 1) (by omega) (s + 1)
      have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by rw [Nat.cast_sub hk1]; ring
      rw [hcast] at hrec1
      rw [show s + 1 + ((k : ℤ) - 1) + 2 = s + k + 2 by ring,
        show s + 1 + ((k : ℤ) - 1) + 1 = s + k + 1 by ring,
        show s + 1 + ((k : ℤ) - 1) = s + k by ring] at hrec1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [transferMatrix_def, stripPairMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Nat.cast_add, Nat.cast_one,
          zero_mul, add_zero]
      · rw [show s + ((k : ℤ) + 1) + 1 = s + k + 2 by ring, hrec0]; ring
      · rw [show s + ((k : ℤ) + 1) + 1 = s + k + 2 by ring, hrec1]; ring
      · rw [one_mul, add_assoc]
      · rw [one_mul, add_assoc]

/-- Period-`(m + 3)` antimonodromy: the product of `m + 3` consecutive transfer matrices equals
`-1` (`-I₂`). -/
theorem transferMatrixProd_period {m : ℕ} (F : ClassicalFrieze m) (s : ℤ) :
    transferMatrixProd F.quiddity s (m + 3) = -1 := by
  have hmid := transferMatrixProd_mul_signDiag F s (k := m + 2) (by omega) (le_refl _)
  have hstrip : stripPairMatrix F s (m + 2) = !![0, 1; 1, F.quiddity (s + (m : ℤ) + 2)] := by
    have hpen := F.entry_add_sub_two (s + 1)
    rw [show s + 1 + (m : ℤ) + 1 = s + (m : ℤ) + 2 by ring] at hpen
    ext i j; fin_cases i <;> fin_cases j
    · change F.entry s (s + ((m + 2 : ℕ) : ℤ) + 1) = 0
      rw [show s + ((m + 2 : ℕ) : ℤ) + 1 = s + (m : ℤ) + 3 by push_cast; ring, F.zero_bot]
    · change F.entry (s + 1) (s + ((m + 2 : ℕ) : ℤ) + 1) = 1
      rw [show s + ((m + 2 : ℕ) : ℤ) + 1 = (s + 1) + (m : ℤ) + 2 by push_cast; ring, F.one_bot]
    · change F.entry s (s + ((m + 2 : ℕ) : ℤ)) = 1
      rw [show s + ((m + 2 : ℕ) : ℤ) = s + (m : ℤ) + 2 by push_cast; ring, F.one_bot]
    · change F.entry (s + 1) (s + ((m + 2 : ℕ) : ℤ)) = F.quiddity (s + (m : ℤ) + 2)
      rw [show s + ((m + 2 : ℕ) : ℤ) = s + (m : ℤ) + 2 by push_cast; ring, hpen]
  have hstep :
      transferMatrixProd F.quiddity s (m + 3) * !![1, 0; 0, -1] =
        -(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [transferMatrixProd_succ, mul_assoc, hmid, hstrip]
    ext i j; fin_cases i <;> fin_cases j <;> simp [transferMatrix_def, add_assoc]
  have hsq : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  calc
    transferMatrixProd F.quiddity s (m + 3)
        = (transferMatrixProd F.quiddity s (m + 3) * !![1, 0; 0, -1]) * !![1, 0; 0, -1] := by
          rw [mul_assoc, hsq, mul_one]
    _ = -1 := by rw [hstep, neg_mul, hsq]

/-- Periodicity `(CC1)` of the quiddity sequence: `a_{i + m + 3} = a_i`. -/
@[simp] theorem quiddity_add_period {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) :
    F.quiddity (i + ((m : ℤ) + 3)) = F.quiddity i := by
  have h1 := transferMatrixProd_succ F.quiddity i (m + 3)
  have h2 := transferMatrixProd_succ_right F.quiddity i (m + 3)
  rw [transferMatrixProd_period, mul_neg, mul_one] at h1
  rw [transferMatrixProd_period, neg_mul, one_mul] at h2
  have hmat : transferMatrix (F.quiddity (i + ((m : ℤ) + 3))) = transferMatrix (F.quiddity i) :=
    neg_inj.mp (by push_cast at h1 ⊢; rw [← h1, h2])
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmat

@[simp] theorem shift_period {m : ℕ} (F : ClassicalFrieze m) : F.shift ((m : ℤ) + 3) = F :=
  eq_of_quiddity_eq fun i ↦ by rw [shift_quiddity, F.quiddity_add_period]

/-- Periodicity `(CC1)` of all frieze entries: `W(i + m + 3, j + m + 3) = W(i, j)`. -/
@[simp] theorem entry_add_period {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) :
    F.entry (i + ((m : ℤ) + 3)) (j + ((m : ℤ) + 3)) = F.entry i j := by
  simpa only [shift_entry] using congrArg (fun G : ClassicalFrieze m ↦ G.entry i j) F.shift_period

theorem entry_add_zsmul_period {m : ℕ} (F : ClassicalFrieze m) (t i j : ℤ) :
    F.entry (i + t * ((m : ℤ) + 3)) (j + t * ((m : ℤ) + 3)) = F.entry i j := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show i + ((t : ℤ) + 1) * ((m : ℤ) + 3) = i + t * ((m : ℤ) + 3) + ((m : ℤ) + 3) by ring,
      show j + ((t : ℤ) + 1) * ((m : ℤ) + 3) = j + t * ((m : ℤ) + 3) + ((m : ℤ) + 3) by ring,
      F.entry_add_period, ih]
  | pred t ih =>
    have := F.entry_add_period (i + (-(t : ℤ) - 1) * ((m : ℤ) + 3))
      (j + (-(t : ℤ) - 1) * ((m : ℤ) + 3))
    rw [show i + (-(t : ℤ) - 1) * ((m : ℤ) + 3) + ((m : ℤ) + 3) = i + (-(t : ℤ)) * ((m : ℤ) + 3)
      by ring, show j + (-(t : ℤ) - 1) * ((m : ℤ) + 3) + ((m : ℤ) + 3) =
      j + (-(t : ℤ)) * ((m : ℤ) + 3) by ring] at this
    rw [← this, ih]

@[simp] theorem quiddity_emod_period {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) :
    F.quiddity (i % ((m : ℤ) + 3)) = F.quiddity i := by
  have h := F.entry_add_zsmul_period (i / ((m : ℤ) + 3)) (i % ((m : ℤ) + 3))
    (i % ((m : ℤ) + 3) + 2)
  have hid : i % ((m : ℤ) + 3) + i / ((m : ℤ) + 3) * ((m : ℤ) + 3) = i := by
    have := Int.emod_add_mul_ediv i ((m : ℤ) + 3); linarith
  simpa only [quiddity_def, add_right_comm (i % ((m : ℤ) + 3)) 2, hid] using h.symm

/-- Two frieze patterns of width `m` are equal whenever their quiddities agree on `0..m + 2`. -/
theorem eq_of_quiddity_eq_on {m : ℕ} {F₁ F₂ : ClassicalFrieze m}
    (hq : ∀ i : ℤ, 0 ≤ i → i < (m : ℤ) + 3 → F₁.quiddity i = F₂.quiddity i) : F₁ = F₂ := by
  refine eq_of_quiddity_eq fun i ↦ ?_
  rw [← F₁.quiddity_emod_period i, ← F₂.quiddity_emod_period i]
  exact hq _ (Int.emod_nonneg i (by omega)) (Int.emod_lt_of_pos i (by omega))

theorem eq_of_quiddityFin_eq {m : ℕ} {F₁ F₂ : ClassicalFrieze m}
    (hq : ∀ i : Fin (m + 3), F₁.quiddityFin i = F₂.quiddityFin i) : F₁ = F₂ := by
  refine eq_of_quiddity_eq_on fun i hi0 hi1 ↦ ?_
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0; exact hq ⟨k, by omega⟩

/-! ### 4. Unimodular Vector Lift, Ptolemy Relations, and Glide Symmetry -/

private lemma plucker_fin_two {R : Type*} [CommRing R] (a b c d : Fin 2 → R) :
    (Matrix.of ![a, c]).det * (Matrix.of ![b, d]).det -
      (Matrix.of ![b, c]).det * (Matrix.of ![a, d]).det =
    (Matrix.of ![a, b]).det * (Matrix.of ![c, d]).det := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma det_pair_eq {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    (Matrix.of ![u, v]).det = u 0 * v 1 - u 1 * v 0 := by rw [Matrix.det_fin_two]; rfl

private lemma det_shift_neg_period {u : ℤ → Fin 2 → ℤ} {P : ℤ}
    (hu : ∀ x : ℤ, u (x + P) = -u x) (t i j : ℤ) :
    (Matrix.of ![u (i + t * P), u (j + t * P)]).det = (Matrix.of ![u i, u j]).det := by
  have hsub : ∀ x : ℤ, u (x - P) = -u x := fun x ↦ by
    have h := hu (x - P); rw [sub_add_cancel] at h; exact neg_inj.mp (by rw [← h, neg_neg])
  have hneg : ∀ a b : Fin 2 → ℤ, (Matrix.of ![-a, -b]).det = (Matrix.of ![a, b]).det :=
    fun a b ↦ by simp only [det_pair_eq, Pi.neg_apply]; ring
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show i + ((t : ℤ) + 1) * P = i + t * P + P by ring,
      show j + ((t : ℤ) + 1) * P = j + t * P + P by ring, hu, hu, hneg, ih]
  | pred t ih =>
    rw [show i + (-(t : ℤ) - 1) * P = i + (-(t : ℤ)) * P - P by ring,
      show j + (-(t : ℤ) - 1) * P = j + (-(t : ℤ)) * P - P by ring, hsub, hsub, hneg, ih]

/-- Matrix state for the nonnegative-index unimodular vector lift of `F`. -/
@[expose] def vecLiftMatNat {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  transferMatrixProd F.quiddity 0 r * !![0, 1; 1, 0]

private lemma vecLiftMatNat_succ {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) :
    vecLiftMatNat F (r + 1) = transferMatrix (F.quiddity r) * vecLiftMatNat F r := by
  simp only [vecLiftMatNat, transferMatrixProd_succ, zero_add, mul_assoc]

private lemma vecLiftMatNat_det {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) :
    (vecLiftMatNat F r).det = -1 := by
  rw [vecLiftMatNat, Matrix.det_mul, det_transferMatrixProd, Matrix.det_fin_two_of]; ring

/-- Nonnegative-index unimodular vector lift `u_r ∈ ℤ²` of `F`. -/
@[expose] def vecLiftNat {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) : Fin 2 → ℤ :=
  vecLiftMatNat F r 1

private lemma vecLiftNat_zero {m : ℕ} (F : ClassicalFrieze m) : vecLiftNat F 0 = ![1, 0] := by
  ext j; fin_cases j <;> simp [vecLiftNat, vecLiftMatNat]

private lemma vecLiftNat_succ_eq_row_zero {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) :
    vecLiftNat F (r + 1) = vecLiftMatNat F r 0 := by
  ext j; fin_cases j <;>
    simp [vecLiftNat, vecLiftMatNat_succ, transferMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma vecLiftNat_one {m : ℕ} (F : ClassicalFrieze m) : vecLiftNat F 1 = ![0, 1] := by
  rw [vecLiftNat_succ_eq_row_zero]; ext j; fin_cases j <;> simp [vecLiftMatNat]

private lemma vecLiftNat_rec {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) :
    vecLiftNat F (r + 2) = F.quiddity r • vecLiftNat F (r + 1) - vecLiftNat F r := by
  rw [vecLiftNat_succ_eq_row_zero, vecLiftMatNat_succ, vecLiftNat_succ_eq_row_zero, vecLiftNat]
  ext j; fin_cases j <;>
    simp [transferMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

private lemma vecLiftNat_add_period {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) :
    vecLiftNat F (r + (m + 3)) = - vecLiftNat F r := by
  have hmat : vecLiftMatNat F (r + (m + 3)) = - vecLiftMatNat F r := by
    rw [vecLiftMatNat, transferMatrixProd_add, zero_add, transferMatrixProd_period, neg_mul,
      one_mul, neg_mul, vecLiftMatNat]
  ext j; simp only [vecLiftNat, hmat, Matrix.neg_apply, Pi.neg_apply]

private lemma vecLiftNat_add_mul_period {m : ℕ} (F : ClassicalFrieze m) (q r : ℕ) :
    vecLiftNat F (q * (m + 3) + r) = if q % 2 = 0 then vecLiftNat F r else - vecLiftNat F r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, add_right_comm, vecLiftNat_add_period, ih, Nat.add_mod]
    by_cases hq : q % 2 = 0
    · simp [hq]
    · simp [hq, show (q % 2 + 1 % 2) % 2 = 0 by omega]

private lemma det_vecLiftNat_succ {m : ℕ} (F : ClassicalFrieze m) (r : ℕ) :
    (Matrix.of ![vecLiftNat F r, vecLiftNat F (r + 1)]).det = 1 := by
  rw [vecLiftNat_succ_eq_row_zero]
  have hdet := vecLiftMatNat_det F r
  rw [Matrix.det_fin_two] at hdet
  rw [det_pair_eq, vecLiftNat]; linarith

private lemma det_vecLiftNat_eq_entry {m : ℕ} (F : ClassicalFrieze m) (s : ℕ) :
    ∀ {d : ℕ}, d ≤ m + 3 →
      (Matrix.of ![vecLiftNat F s, vecLiftNat F (s + d)]).det = F.entry s (s + d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    match d with
    | 0 => simp only [Nat.cast_zero, add_zero, F.zero_top, det_pair_eq]; ring
    | 1 => simpa [Nat.cast_one, F.one_top] using det_vecLiftNat_succ F s
    | d + 2 =>
      rw [show s + (d + 2) = (s + d) + 2 by ring, vecLiftNat_rec]
      have hdet :
          (Matrix.of ![vecLiftNat F s,
            F.quiddity (s + d : ℕ) • vecLiftNat F (s + d + 1) - vecLiftNat F (s + d)]).det =
          F.quiddity (s + d : ℕ) *
            (Matrix.of ![vecLiftNat F s, vecLiftNat F (s + (d + 1))]).det -
            (Matrix.of ![vecLiftNat F s, vecLiftNat F (s + d)]).det := by
        simp only [det_pair_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_assoc]; ring
      rw [hdet, ih (d + 1) (by omega) (by omega), ih d (by omega) (by omega)]
      have hrec := F.recurrence (r := d) (by omega) s
      push_cast at hrec ⊢
      rw [show (s : ℤ) + (d : ℤ) + 2 = (s : ℤ) + ((d : ℤ) + 2) by ring,
        show (s : ℤ) + (d : ℤ) + 1 = (s : ℤ) + ((d : ℤ) + 1) by ring] at hrec
      exact hrec.symm

/-- The canonical unimodular vector lift `u : ℤ → ℤ²` of a classical frieze pattern. -/
def vecLift {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) : Fin 2 → ℤ :=
  if k / ((m : ℤ) + 3) % 2 = 0 then
    vecLiftNat F (k % ((m : ℤ) + 3)).toNat
  else
    - vecLiftNat F (k % ((m : ℤ) + 3)).toNat

lemma vecLift_def {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) :
    F.vecLift k =
      if k / ((m : ℤ) + 3) % 2 = 0 then
        vecLiftNat F (k % ((m : ℤ) + 3)).toNat
      else
        - vecLiftNat F (k % ((m : ℤ) + 3)).toNat := by
  unfold vecLift; rfl

private lemma ediv_emod_eq {a b q r : ℤ} (hb : 0 < b) (hr0 : 0 ≤ r) (hrb : r < b)
    (h : r + b * q = a) : a / b = q ∧ a % b = r :=
  (Int.ediv_emod_unique hb).mpr ⟨h, hr0, hrb⟩

private lemma vecLift_ofNat {m : ℕ} (F : ClassicalFrieze m) (n : ℕ) :
    F.vecLift (n : ℤ) = vecLiftNat F n := by
  have hnat := Nat.div_add_mod n (m + 3)
  have hpair := ediv_emod_eq (a := (n : ℤ)) (b := (m : ℤ) + 3) (q := ((n / (m + 3) : ℕ) : ℤ))
    (r := ((n % (m + 3) : ℕ) : ℤ)) (by omega) (Int.natCast_nonneg _)
    (by exact_mod_cast Nat.mod_lt n (by omega : 0 < m + 3))
    (by exact_mod_cast (by linarith : n % (m + 3) + (m + 3) * (n / (m + 3)) = n))
  conv_rhs => rw [show n = (n / (m + 3)) * (m + 3) + n % (m + 3) by linarith,
    vecLiftNat_add_mul_period]
  rw [vecLift_def, hpair.1, hpair.2, Int.toNat_natCast]
  by_cases hp : (n / (m + 3)) % 2 = 0
  · have hpar : ((n / (m + 3) : ℕ) : ℤ) % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  · have hpar : ((n / (m + 3) : ℕ) : ℤ) % 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

@[simp] theorem vecLift_zero {m : ℕ} (F : ClassicalFrieze m) : F.vecLift 0 = ![1, 0] := by
  simpa only [Nat.cast_zero] using (vecLift_ofNat F 0).trans (vecLiftNat_zero F)

@[simp] theorem vecLift_one {m : ℕ} (F : ClassicalFrieze m) : F.vecLift 1 = ![0, 1] := by
  simpa only [Nat.cast_one] using (vecLift_ofNat F 1).trans (vecLiftNat_one F)

@[simp] theorem vecLift_add_period {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) :
    F.vecLift (k + ((m : ℤ) + 3)) = - F.vecLift k := by
  have hn : (0 : ℤ) < (m : ℤ) + 3 := by omega
  have h := ediv_emod_eq hn (Int.emod_nonneg k (ne_of_gt hn)) (Int.emod_lt_of_pos k hn)
    (by have := Int.emod_add_mul_ediv k ((m : ℤ) + 3); linarith :
      k % ((m : ℤ) + 3) + ((m : ℤ) + 3) * (k / ((m : ℤ) + 3) + 1) = k + ((m : ℤ) + 3))
  rw [vecLift_def, vecLift_def, h.1, h.2]
  by_cases hp : k / ((m : ℤ) + 3) % 2 = 0
  · have hp1 : (k / ((m : ℤ) + 3) + 1) % 2 ≠ 0 := by omega
    simp [hp, hp1]
  · have hp1 : (k / ((m : ℤ) + 3) + 1) % 2 = 0 := by omega
    simp [hp, hp1]

@[simp] theorem vecLift_sub_period {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) :
    F.vecLift (k - ((m : ℤ) + 3)) = - F.vecLift k := by
  have h := F.vecLift_add_period (k - ((m : ℤ) + 3))
  rw [sub_add_cancel] at h
  exact neg_inj.mp (by rw [← h, neg_neg])

/-- Three-term recurrence `u_{k + 2} = a_k u_{k + 1} - u_k` for all `k : ℤ`. -/
theorem vecLift_rec {m : ℕ} (F : ClassicalFrieze m) (k : ℤ) :
    F.vecLift (k + 2) = F.quiddity k • F.vecLift (k + 1) - F.vecLift k := by
  have hnat_mul : ∀ (t : ℕ) (x : ℤ),
      F.vecLift (x + (t : ℤ) * (2 * ((m : ℤ) + 3))) = F.vecLift x := by
    intro t x; induction t with
    | zero => simp
    | succ t ih =>
      rw [show x + ((t + 1 : ℕ) : ℤ) * (2 * ((m : ℤ) + 3)) =
          (x + (t : ℤ) * (2 * ((m : ℤ) + 3))) + ((m : ℤ) + 3) + ((m : ℤ) + 3) by push_cast; ring,
        F.vecLift_add_period, F.vecLift_add_period, neg_neg, ih]
  let t : ℕ := k.natAbs
  have ht : 0 ≤ k + (t : ℤ) * (2 * ((m : ℤ) + 3)) := by
    have : -(k.natAbs : ℤ) ≤ k := by omega
    nlinarith [show (0 : ℤ) ≤ (m : ℤ) + 3 by omega]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ht
  have hq : F.quiddity (k + (t : ℤ) * (2 * ((m : ℤ) + 3))) = F.quiddity k := by
    have := F.entry_add_zsmul_period (2 * (t : ℤ)) k (k + 2)
    simpa only [quiddity_def, show k + (t : ℤ) * (2 * ((m : ℤ) + 3)) =
      k + 2 * (t : ℤ) * ((m : ℤ) + 3) by ring, add_right_comm k 2] using this
  have hrec := vecLiftNat_rec F n
  rw [← vecLift_ofNat, ← vecLift_ofNat, ← vecLift_ofNat] at hrec
  push_cast at hrec; rw [← hn] at hrec
  have h0 := hnat_mul t k; have h1 := hnat_mul t (k + 1); have h2 := hnat_mul t (k + 2)
  rw [show k + 1 + (t : ℤ) * (2 * ((m : ℤ) + 3)) =
    k + (t : ℤ) * (2 * ((m : ℤ) + 3)) + 1 by ring] at h1
  rw [show k + 2 + (t : ℤ) * (2 * ((m : ℤ) + 3)) =
    k + (t : ℤ) * (2 * ((m : ℤ) + 3)) + 2 by ring] at h2
  rwa [h0, h1, h2, hq] at hrec

/-- Unimodular determinant representation: `det(u_i, u_j) = W(i, j)` for `0 ≤ j - i ≤ m + 3`. -/
theorem det_vecLift_eq_entry {m : ℕ} (F : ClassicalFrieze m) {i j : ℤ}
    (h1 : 0 ≤ j - i) (h2 : j - i ≤ (m : ℤ) + 3) :
    (Matrix.of ![F.vecLift i, F.vecLift j]).det = F.entry i j := by
  let t : ℤ := i.natAbs
  have hi0 : 0 ≤ i + t * ((m : ℤ) + 3) := by
    have : -(i.natAbs : ℤ) ≤ i := by omega
    nlinarith [show (0 : ℤ) ≤ (m : ℤ) + 3 by omega]
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h1
  have hj0 : (s + d : ℕ) = j + t * ((m : ℤ) + 3) := by push_cast; linarith
  rw [← det_shift_neg_period F.vecLift_add_period t i j, hs, ← hj0, vecLift_ofNat, vecLift_ofNat,
    det_vecLiftNat_eq_entry F s (by omega), ← hs, show i + t * ((m : ℤ) + 3) + (d : ℤ) =
      j + t * ((m : ℤ) + 3) by linarith, F.entry_add_zsmul_period]

@[simp] theorem det_vecLift_add_one {m : ℕ} (F : ClassicalFrieze m) (i : ℤ) :
    (Matrix.of ![F.vecLift i, F.vecLift (i + 1)]).det = 1 := by
  rw [F.det_vecLift_eq_entry (by omega) (by omega), F.one_top]

/-- Four-term Ptolemy relation inside the strip: for `i ≤ j ≤ k ≤ l ≤ i + m + 3`,
`W(i, k) * W(j, l) = W(i, j) * W(k, l) + W(i, l) * W(j, k)`. -/
theorem ptolemy {m : ℕ} (F : ClassicalFrieze m) {i j k l : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hil : l ≤ i + (m : ℤ) + 3) :
    F.entry i k * F.entry j l = F.entry i j * F.entry k l + F.entry i l * F.entry j k := by
  have hp := plucker_fin_two (F.vecLift i) (F.vecLift j) (F.vecLift k) (F.vecLift l)
  rw [F.det_vecLift_eq_entry (by omega) (by omega), F.det_vecLift_eq_entry (by omega) (by omega),
    F.det_vecLift_eq_entry (by omega) (by omega), F.det_vecLift_eq_entry (by omega) (by omega),
    F.det_vecLift_eq_entry (by omega) (by omega),
    F.det_vecLift_eq_entry (by omega) (by omega)] at hp
  linarith

/-- Unconditional glide-reflection symmetry: `W(i, j) = W(j, i + m + 3)` for all `i, j : ℤ`. -/
theorem glide {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) :
    F.entry i j = F.entry j (i + ((m : ℤ) + 3)) := by
  by_cases hs : 0 ≤ j - i ∧ j - i ≤ (m : ℤ) + 3
  · have hs' : 0 ≤ (i + ((m : ℤ) + 3)) - j ∧ (i + ((m : ℤ) + 3)) - j ≤ (m : ℤ) + 3 := by omega
    rw [← F.det_vecLift_eq_entry hs.1 hs.2, ← F.det_vecLift_eq_entry hs'.1 hs'.2,
      F.vecLift_add_period]
    simp only [det_pair_eq, Pi.neg_apply]; ring
  · have hs' : ¬ (0 ≤ (i + ((m : ℤ) + 3)) - j ∧ (i + ((m : ℤ) + 3)) - j ≤ (m : ℤ) + 3) := by
      omega
    rw [F.zero_outside i j hs, F.zero_outside j (i + ((m : ℤ) + 3)) hs']

/-- Shifted glide-reflection identity: `W(i, j) = W(j - (m + 3), i)`. -/
theorem glide_sub {m : ℕ} (F : ClassicalFrieze m) (i j : ℤ) :
    F.entry i j = F.entry (j - ((m : ℤ) + 3)) i := by
  have h := F.glide (j - ((m : ℤ) + 3)) i
  rw [sub_add_cancel] at h; exact h.symm

/-! ### 5. Ear Detection and Inverse V-Strip Cutting and Gluing -/

/-- Every classical frieze pattern of width `m` has a quiddity entry `1` in `0..m + 1`. -/
theorem exists_quiddity_eq_one {m : ℕ} (F : ClassicalFrieze m) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ (m : ℤ) + 1 ∧ F.quiddity i = 1 := by
  by_contra hno; push Not at hno
  have hge : ∀ r : ℕ, r ≤ m + 1 → 2 ≤ F.quiddity r := fun r hr ↦ by
    have := F.quiddity_pos r; have := hno r (Int.natCast_nonneg r) (by omega); omega
  have hdiff : ∀ r : ℕ, r ≤ m + 2 → 1 ≤ F.entry 0 (r + 1) - F.entry 0 r := by
    intro r; induction r with
    | zero =>
      intro _; simp only [Nat.cast_zero, zero_add]
      rw [show (1 : ℤ) = 0 + 1 by ring, F.one_top, F.zero_top]; omega
    | succ r ih =>
      intro hr; have hrec := F.recurrence (r := r) (by omega) 0; simp only [zero_add] at hrec
      have hpos : 0 < F.entry 0 ((r : ℤ) + 1) := F.pos 0 ((r : ℤ) + 1) (by omega) (by omega)
      have hq2 := hge r (by omega)
      have hmul : 0 ≤ (F.quiddity r - 2) * F.entry 0 ((r : ℤ) + 1) :=
        mul_nonneg (by omega) (le_of_lt hpos)
      have hih := ih (by omega); push_cast; rw [show (r : ℤ) + 1 + 1 = r + 2 by ring]; linarith
  have hbad := hdiff (m + 2) (le_refl _); push_cast at hbad
  rw [show ((m : ℤ) + 2) + 1 = 0 + (m : ℤ) + 3 by ring,
    show ((m : ℤ) + 2) = 0 + (m : ℤ) + 2 by ring, F.zero_bot, F.one_bot] at hbad; omega

theorem exists_quiddityFin_eq_one {m : ℕ} (F : ClassicalFrieze m) :
    ∃ i : Fin (m + 3), F.quiddityFin i = 1 := by
  obtain ⟨i, hi0, hi1, hi⟩ := F.exists_quiddity_eq_one
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  exact ⟨⟨k, by omega⟩, by simpa only [quiddityFin_def] using hi⟩

theorem two_le_quiddity_sub_one_of_eq_one {m : ℕ} {F : ClassicalFrieze (m + 1)} {i : ℤ}
    (hi : F.quiddity i = 1) : 2 ≤ F.quiddity (i - 1) := by
  have h3 := F.entry_add_three (i - 1); have := F.pos (i - 1) (i - 1 + 3) (by omega) (by omega)
  rw [sub_add_cancel, hi, mul_one] at h3; omega

theorem two_le_quiddity_add_one_of_eq_one {m : ℕ} {F : ClassicalFrieze (m + 1)} {i : ℤ}
    (hi : F.quiddity i = 1) : 2 ≤ F.quiddity (i + 1) := by
  have h3 := F.entry_add_three i; have := F.pos i (i + 3) (by omega) (by omega)
  rw [hi, one_mul] at h3; omega

theorem quiddity_add_one_ne_one_of_eq_one {m : ℕ} {F : ClassicalFrieze (m + 1)} {i : ℤ}
    (hi : F.quiddity i = 1) : F.quiddity (i + 1) ≠ 1 := by
  have := two_le_quiddity_add_one_of_eq_one hi; omega

/-- Vertex-skipping index map `φ_m : ℤ → ℤ` removing vertex `1 (mod m + 4)` periodically. -/
def skipIndex (m : ℕ) (k : ℤ) : ℤ :=
  (k / ((m : ℤ) + 3)) * ((m : ℤ) + 4) +
    if k % ((m : ℤ) + 3) = 0 then 0 else k % ((m : ℤ) + 3) + 1

lemma skipIndex_def (m : ℕ) (k : ℤ) :
    skipIndex m k =
      (k / ((m : ℤ) + 3)) * ((m : ℤ) + 4) +
        if k % ((m : ℤ) + 3) = 0 then 0 else k % ((m : ℤ) + 3) + 1 := by
  unfold skipIndex; rfl

@[simp] theorem skipIndex_add_period (m : ℕ) (k : ℤ) :
    skipIndex m (k + ((m : ℤ) + 3)) = skipIndex m k + ((m : ℤ) + 4) := by
  have hn : (0 : ℤ) < (m : ℤ) + 3 := by omega
  have h := ediv_emod_eq hn (Int.emod_nonneg k (ne_of_gt hn)) (Int.emod_lt_of_pos k hn)
    (by have := Int.emod_add_mul_ediv k ((m : ℤ) + 3); linarith :
      k % ((m : ℤ) + 3) + ((m : ℤ) + 3) * (k / ((m : ℤ) + 3) + 1) = k + ((m : ℤ) + 3))
  simp only [skipIndex_def, h.1, h.2]; ring

@[simp] theorem skipIndex_sub_period (m : ℕ) (k : ℤ) :
    skipIndex m (k - ((m : ℤ) + 3)) = skipIndex m k - ((m : ℤ) + 4) := by
  have h := skipIndex_add_period m (k - ((m : ℤ) + 3)); rw [sub_add_cancel] at h; omega

theorem skipIndex_add_one_sub_self (m : ℕ) (k : ℤ) :
    skipIndex m (k + 1) - skipIndex m k = if k % ((m : ℤ) + 3) = 0 then 2 else 1 := by
  have hn : (0 : ℤ) < (m : ℤ) + 3 := by omega
  have hr0 := Int.emod_nonneg k (ne_of_gt hn); have hrlt := Int.emod_lt_of_pos k hn
  have hdiv := Int.emod_add_mul_ediv k ((m : ℤ) + 3)
  by_cases h0 : k % ((m : ℤ) + 3) = 0
  · have h1 := ediv_emod_eq hn (by omega) (by omega)
      (by linarith : 1 + ((m : ℤ) + 3) * (k / _) = k + 1)
    simp only [skipIndex_def, h0, ↓reduceIte, h1.1, h1.2]
    rw [ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim]; ring
  · by_cases htop : k % ((m : ℤ) + 3) + 1 < (m : ℤ) + 3
    · have h1 := ediv_emod_eq hn (by omega) htop (by linarith : k % _ + 1 + _ * (k / _) = k + 1)
      simp only [skipIndex_def, h0, ↓reduceIte, h1.1, h1.2]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]; ring
    · have h1 := ediv_emod_eq hn (le_refl 0) hn (by linarith : 0 + _ * (k / _ + 1) = k + 1)
      simp only [skipIndex_def, h0, ↓reduceIte, h1.1, h1.2]; linarith

theorem skipIndex_strictMono (m : ℕ) : StrictMono (skipIndex m) := by
  have hstep : ∀ k : ℤ, skipIndex m k < skipIndex m (k + 1) := fun k ↦ by
    have := skipIndex_add_one_sub_self m k; split_ifs at this <;> omega
  intro a b hab
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ b - a)
  have haux : ∀ n : ℕ, 0 < n → skipIndex m a < skipIndex m (a + n) := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _; by_cases hn0 : n = 0
      · subst hn0; simpa using hstep a
      · have := ih (by omega); have hs := hstep (a + n)
        rw [show a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 by push_cast; ring]; omega
  simpa only [show a + d = b by linarith] using haux d (by omega)

@[simp] theorem skipIndex_zero (m : ℕ) : skipIndex m 0 = 0 := by simp [skipIndex_def]

@[simp] theorem skipIndex_neg_one (m : ℕ) : skipIndex m (-1) = -1 := by
  have h := ediv_emod_eq (a := -1) (b := (m : ℤ) + 3) (q := -1) (r := (m : ℤ) + 2)
    (by omega) (by omega) (by omega) (by ring)
  simp only [skipIndex_def, h.1, h.2]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]; ring

theorem skipIndex_of_pos_le {m : ℕ} {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ (m : ℤ) + 2) :
    skipIndex m k = k + 1 := by
  have h := ediv_emod_eq (a := k) (b := (m : ℤ) + 3) (q := 0) (r := k)
    (by omega) (by omega) (by omega) (by ring)
  simp only [skipIndex_def, h.1, h.2, zero_mul, zero_add]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma skipIndex_sub_bounds {m : ℕ} {r s : ℤ}
    (h1 : r ≤ s) (h2 : s ≤ r + ((m : ℤ) + 3)) :
    0 ≤ skipIndex m s - skipIndex m r ∧ skipIndex m s - skipIndex m r ≤ (m + 1 : ℕ) + 3 := by
  have hlo := (skipIndex_strictMono m).monotone h1
  have hhi := (skipIndex_strictMono m).monotone h2
  rw [skipIndex_add_period] at hhi; push_cast; omega

private lemma entry_skipIndex_succ {m : ℕ} (F : ClassicalFrieze (m + 1))
    (h0 : F.quiddity 0 = 1) (k : ℤ) :
    F.entry (skipIndex m k) (skipIndex m (k + 1)) = 1 := by
  have hstep := skipIndex_add_one_sub_self m k
  by_cases hmod : k % ((m : ℤ) + 3) = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)] at hstep
    rw [show skipIndex m (k + 1) = skipIndex m k + 2 by omega]
    have hdiv := Int.emod_add_mul_ediv k ((m : ℤ) + 3); rw [hmod, zero_add] at hdiv
    have hskip : skipIndex m k = (k / ((m : ℤ) + 3)) * ((m : ℤ) + 4) := by
      simp [skipIndex_def, hmod]
    have hper := F.entry_add_zsmul_period (k / ((m : ℤ) + 3)) 0 2; push_cast at hper
    rw [zero_add, show 2 + k / ((m : ℤ) + 3) * ((m : ℤ) + 1 + 3) =
        skipIndex m k + 2 by rw [hskip]; ring,
      show k / ((m : ℤ) + 3) * ((m : ℤ) + 1 + 3) = skipIndex m k by rw [hskip]; ring] at hper
    rw [hper]; exact h0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)] at hstep
    rw [show skipIndex m (k + 1) = skipIndex m k + 1 by omega]; exact F.one_top _

/-- Inverse V-strip cutting reduction at `a_0 = 1`: maps a width-`(m + 1)` frieze with
`F.quiddity 0 = 1` to a classical frieze pattern of width `m`. -/
def reduceAtZero {m : ℕ} (F : ClassicalFrieze (m + 1)) (h0 : F.quiddity 0 = 1) :
    ClassicalFrieze m :=
  mkStrip m (fun r s ↦ F.entry (skipIndex m r) (skipIndex m s))
    (fun r ↦ F.zero_top (skipIndex m r))
    (fun r ↦ by
      rw [show r + (m : ℤ) + 3 = r + ((m : ℤ) + 3) by ring, skipIndex_add_period,
        show skipIndex m r + ((m : ℤ) + 4) = skipIndex m r + ((m + 1 : ℕ) : ℤ) + 3 by
          push_cast; ring]
      exact F.zero_bot (skipIndex m r))
    (fun r ↦ by exact entry_skipIndex_succ F h0 r)
    (fun r ↦ by
      rw [show r + (m : ℤ) + 2 = (r - 1) + ((m : ℤ) + 3) by ring, skipIndex_add_period]
      have hg := F.glide (skipIndex m (r - 1)) (skipIndex m r); push_cast at hg
      rw [show skipIndex m (r - 1) + ((m : ℤ) + 1 + 3) =
          skipIndex m (r - 1) + ((m : ℤ) + 4) by ring] at hg
      have hes := entry_skipIndex_succ F h0 (r - 1)
      rwa [show (r - 1) + 1 = r by ring, hg] at hes)
    (fun r s h1 h2 ↦ by
      have hlt := skipIndex_strictMono m (by omega : r < s)
      have hle := skipIndex_strictMono m (by omega : s < r + ((m : ℤ) + 3))
      rw [skipIndex_add_period] at hle
      exact F.pos (skipIndex m r) (skipIndex m s) (by omega) (by omega))
    (fun r s h1 h2 ↦ by
      have hB := fun {u v : ℤ} huv1 huv2 ↦ skipIndex_sub_bounds (m := m) (r := u) (s := v) huv1 huv2
      rw [← F.det_vecLift_eq_entry (hB (by omega) (by omega)).1 (hB (by omega) (by omega)).2,
        ← F.det_vecLift_eq_entry (hB (by omega) (by omega)).1 (hB (by omega) (by omega)).2,
        ← F.det_vecLift_eq_entry (hB (by omega) (by omega)).1 (hB (by omega) (by omega)).2,
        ← F.det_vecLift_eq_entry (hB (by omega) (by omega)).1 (hB (by omega) (by omega)).2,
        plucker_fin_two,
        F.det_vecLift_eq_entry (hB (by omega) (by omega)).1 (hB (by omega) (by omega)).2,
        F.det_vecLift_eq_entry (hB (by omega) (by omega)).1 (hB (by omega) (by omega)).2,
        entry_skipIndex_succ F h0 r, entry_skipIndex_succ F h0 s, mul_one])

@[grind =] theorem reduceAtZero_entry {m : ℕ} (F : ClassicalFrieze (m + 1)) (h0 : F.quiddity 0 = 1)
    {r s : ℤ} (h1 : 0 ≤ s - r) (h2 : s - r ≤ (m : ℤ) + 3) :
    (F.reduceAtZero h0).entry r s = F.entry (skipIndex m r) (skipIndex m s) :=
  mkStrip_apply_of_mem h1 h2

@[simp] theorem quiddity_reduceAtZero_neg_one {m : ℕ} (F : ClassicalFrieze (m + 1))
    (h0 : F.quiddity 0 = 1) : (F.reduceAtZero h0).quiddity (-1) = F.quiddity (-1) - 1 := by
  have h3 := F.entry_add_three (-1)
  rw [show (-1 : ℤ) + 1 = 0 by ring, h0, mul_one, show (-1 : ℤ) + 3 = 2 by ring] at h3
  rw [quiddity_def, reduceAtZero_entry _ _ (by omega) (by omega), skipIndex_neg_one,
    skipIndex_of_pos_le (by omega) (by omega), show (-1 : ℤ) + 2 = 1 by ring,
    show (1 : ℤ) + 1 = 2 by ring, h3]

@[simp] theorem quiddity_reduceAtZero_zero {m : ℕ} (F : ClassicalFrieze (m + 1))
    (h0 : F.quiddity 0 = 1) : (F.reduceAtZero h0).quiddity 0 = F.quiddity 1 - 1 := by
  have h3 := F.entry_add_three 0
  rw [zero_add, h0, one_mul, zero_add] at h3
  rw [quiddity_def, reduceAtZero_entry _ _ (by omega) (by omega), skipIndex_zero,
    skipIndex_of_pos_le (by omega) (by omega), zero_add, show (2 : ℤ) + 1 = 3 by ring, h3]

theorem quiddity_reduceAtZero_of_pos_le {m : ℕ} (F : ClassicalFrieze (m + 1))
    (h0 : F.quiddity 0 = 1) {r : ℤ} (h1 : 1 ≤ r) (h2 : r ≤ (m : ℤ) + 1) :
    (F.reduceAtZero h0).quiddity r = F.quiddity (r + 1) := by
  rw [quiddity_def, reduceAtZero_entry _ _ (by omega) (by omega),
    skipIndex_of_pos_le h1 (by omega)]
  by_cases hr : r ≤ (m : ℤ)
  · rw [skipIndex_of_pos_le (by omega) (by omega), show r + 2 + 1 = r + 1 + 2 by ring,
      ← F.quiddity_def]
  · obtain rfl : r = (m : ℤ) + 1 := by omega
    rw [show (m : ℤ) + 1 + 2 = 0 + ((m : ℤ) + 3) by ring, skipIndex_add_period, skipIndex_zero,
      zero_add, show (m : ℤ) + 4 = ((m : ℤ) + 1 + 1) + 2 by ring, ← F.quiddity_def]

/-- Inverse V-strip cutting reduction at an arbitrary index `i : ℤ` with `F.quiddity i = 1`. -/
def reduce {m : ℕ} (F : ClassicalFrieze (m + 1)) (i : ℤ) (hi : F.quiddity i = 1) :
    ClassicalFrieze m :=
  (F.shift i).reduceAtZero (by simpa only [shift_quiddity, zero_add] using hi)

lemma reduce_def {m : ℕ} (F : ClassicalFrieze (m + 1)) (i : ℤ) (hi : F.quiddity i = 1) :
    F.reduce i hi =
      (F.shift i).reduceAtZero (by simpa only [shift_quiddity, zero_add] using hi) := by
  unfold reduce; rfl

@[simp] theorem quiddity_reduce_neg_one {m : ℕ} (F : ClassicalFrieze (m + 1)) (i : ℤ)
    (hi : F.quiddity i = 1) : (F.reduce i hi).quiddity (-1) = F.quiddity (i - 1) - 1 := by
  rw [reduce_def, quiddity_reduceAtZero_neg_one, shift_quiddity, show -1 + i = i - 1 by ring]

@[simp] theorem quiddity_reduce_zero {m : ℕ} (F : ClassicalFrieze (m + 1)) (i : ℤ)
    (hi : F.quiddity i = 1) : (F.reduce i hi).quiddity 0 = F.quiddity (i + 1) - 1 := by
  rw [reduce_def, quiddity_reduceAtZero_zero, shift_quiddity, add_comm 1 i]

theorem quiddity_reduce_of_pos_le {m : ℕ} (F : ClassicalFrieze (m + 1)) (i : ℤ)
    (hi : F.quiddity i = 1) {r : ℤ} (h1 : 1 ≤ r) (h2 : r ≤ (m : ℤ) + 1) :
    (F.reduce i hi).quiddity r = F.quiddity (i + r + 1) := by
  rw [reduce_def, quiddity_reduceAtZero_of_pos_le _ _ h1 h2, shift_quiddity,
    show r + 1 + i = i + r + 1 by ring]

/-- Glued unimodular vector sequence `u : ℤ → ℤ²` inserting a `1`-ear at `0 mod (m + 4)`. -/
@[expose] def extendVec {m : ℕ} (F' : ClassicalFrieze m) (x : ℤ) : Fin 2 → ℤ :=
  let q := x / ((m : ℤ) + 4)
  let r := x % ((m : ℤ) + 4)
  if r = 0 then F'.vecLift (q * ((m : ℤ) + 3))
  else if r = 1 then F'.vecLift (q * ((m : ℤ) + 3)) + F'.vecLift (q * ((m : ℤ) + 3) + 1)
  else F'.vecLift (q * ((m : ℤ) + 3) + (r - 1))

private lemma extendVec_add_period {m : ℕ} (F' : ClassicalFrieze m) (x : ℤ) :
    extendVec F' (x + ((m : ℤ) + 4)) = - extendVec F' x := by
  have hn : (0 : ℤ) < (m : ℤ) + 4 := by omega
  have h := ediv_emod_eq hn (Int.emod_nonneg x (ne_of_gt hn)) (Int.emod_lt_of_pos x hn)
    (by have := Int.emod_add_mul_ediv x ((m : ℤ) + 4); linarith :
      x % ((m : ℤ) + 4) + ((m : ℤ) + 4) * (x / ((m : ℤ) + 4) + 1) = x + ((m : ℤ) + 4))
  simp only [extendVec, h.1, h.2, add_mul, one_mul]
  split_ifs
  · exact F'.vecLift_add_period _
  · rw [F'.vecLift_add_period, add_right_comm, F'.vecLift_add_period, neg_add]
  · rw [add_right_comm, F'.vecLift_add_period]

private lemma det_extendVec_add_one {m : ℕ} (F' : ClassicalFrieze m) (x : ℤ) :
    (Matrix.of ![extendVec F' x, extendVec F' (x + 1)]).det = 1 := by
  have hn : (0 : ℤ) < (m : ℤ) + 4 := by omega
  have hr0 := Int.emod_nonneg x (ne_of_gt hn); have hrlt := Int.emod_lt_of_pos x hn
  have hdiv := Int.emod_add_mul_ediv x ((m : ℤ) + 4)
  by_cases h0 : x % ((m : ℤ) + 4) = 0
  · have h1 := ediv_emod_eq hn (by omega) (by omega) (by linarith : 1 + _ * (x / _) = x + 1)
    dsimp only [extendVec]
    rw [h0, h1.1, h1.2, ite_eq_left_iff.mpr (by tauto),
      ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim, ite_eq_left_iff.mpr (by tauto)]
    have hdet : ∀ a b : Fin 2 → ℤ, (Matrix.of ![a, a + b]).det = (Matrix.of ![a, b]).det :=
      fun a b ↦ by simp only [det_pair_eq, Pi.add_apply]; ring
    rw [hdet, F'.det_vecLift_add_one]
  · by_cases h1eq : x % ((m : ℤ) + 4) = 1
    · have h2 := ediv_emod_eq hn (by omega) (by omega) (by linarith : 2 + _ * (x / _) = x + 1)
      dsimp only [extendVec]
      rw [h1eq, h2.1, h2.2, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (by tauto), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), show (2 : ℤ) - 1 = 1 by ring]
      have hdet : ∀ a b : Fin 2 → ℤ, (Matrix.of ![a + b, b]).det = (Matrix.of ![a, b]).det :=
        fun a b ↦ by simp only [det_pair_eq, Pi.add_apply]; ring
      rw [hdet, F'.det_vecLift_add_one]
    · by_cases htop : x % ((m : ℤ) + 4) + 1 < (m : ℤ) + 4
      · have h2 := ediv_emod_eq hn (by omega) htop (by linarith : x % _ + 1 + _ * (x / _) = x + 1)
        dsimp only [extendVec]
        rw [h2.1, h2.2, ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ by omega),
          show x / ((m : ℤ) + 4) * ((m : ℤ) + 3) + (x % ((m : ℤ) + 4) + 1 - 1) =
            x / ((m : ℤ) + 4) * ((m : ℤ) + 3) + (x % ((m : ℤ) + 4) - 1) + 1 by ring,
          F'.det_vecLift_add_one]
      · have heq : x % ((m : ℤ) + 4) = (m : ℤ) + 3 := by omega
        have h2 := ediv_emod_eq hn (le_refl 0) hn (by linarith : 0 + _ * (x / _ + 1) = x + 1)
        dsimp only [extendVec]
        rw [heq, h2.1, h2.2, ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (by tauto),
          add_mul, one_mul, show (m : ℤ) + 3 - 1 = (m : ℤ) + 2 by ring,
          show x / ((m : ℤ) + 4) * ((m : ℤ) + 3) + ((m : ℤ) + 3) =
            x / ((m : ℤ) + 4) * ((m : ℤ) + 3) + ((m : ℤ) + 2) + 1 by ring,
          F'.det_vecLift_add_one]

private lemma extendVec_of_lt {m : ℕ} (F' : ClassicalFrieze m) {x : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < (m : ℤ) + 4) :
    extendVec F' x =
      if x = 0 then F'.vecLift 0
      else if x = 1 then F'.vecLift 0 + F'.vecLift 1
      else F'.vecLift (x - 1) := by
  have h := ediv_emod_eq (a := x) (b := (m : ℤ) + 4) (q := 0) (r := x)
    (by omega) hx0 hx1 (by ring)
  simp only [extendVec, h.1, h.2, zero_mul, zero_add]

private lemma extendVec_of_ge_lt {m : ℕ} (F' : ClassicalFrieze m) {x : ℤ}
    (hx0 : (m : ℤ) + 4 ≤ x) (hx1 : x < 2 * ((m : ℤ) + 4)) :
    extendVec F' x =
      if x = (m : ℤ) + 4 then F'.vecLift ((m : ℤ) + 3)
      else if x = (m : ℤ) + 5 then F'.vecLift ((m : ℤ) + 3) + F'.vecLift ((m : ℤ) + 4)
      else F'.vecLift (x - 2) := by
  have hper := extendVec_add_period F' (x - ((m : ℤ) + 4))
  rw [sub_add_cancel] at hper
  rw [hper, extendVec_of_lt F' (by omega) (by omega)]
  by_cases hx4 : x = (m : ℤ) + 4
  · subst hx4; rw [sub_self, ite_eq_left_iff.mpr (by tauto), ite_eq_left_iff.mpr (by tauto)]
    simpa only [zero_add] using (F'.vecLift_add_period 0).symm
  · by_cases hx5 : x = (m : ℤ) + 5
    · subst hx5
      rw [show (m : ℤ) + 5 - ((m : ℤ) + 4) = 1 by ring,
        ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim), ite_eq_left_iff.mpr (by tauto),
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (by tauto),
        neg_add, ← F'.vecLift_add_period 0, ← F'.vecLift_add_period 1, zero_add,
        show (1 : ℤ) + ((m : ℤ) + 3) = (m : ℤ) + 4 by ring]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        show x - 2 = (x - ((m : ℤ) + 4) - 1) + ((m : ℤ) + 3) by ring, F'.vecLift_add_period]

private lemma det_add_left_eq_entry {m : ℕ} (F' : ClassicalFrieze m) {a b c : ℤ}
    (ha1 : 0 ≤ c - a) (ha2 : c - a ≤ (m : ℤ) + 3)
    (hb1 : 0 ≤ c - b) (hb2 : c - b ≤ (m : ℤ) + 3) :
    (Matrix.of ![F'.vecLift a + F'.vecLift b, F'.vecLift c]).det =
      F'.entry a c + F'.entry b c := by
  rw [← F'.det_vecLift_eq_entry ha1 ha2, ← F'.det_vecLift_eq_entry hb1 hb2]
  simp only [det_pair_eq, Pi.add_apply]; ring

private lemma extendVec_pos_of_lt {m : ℕ} (F' : ClassicalFrieze m) {i j : ℤ}
    (hi0 : 0 ≤ i) (hi1 : i < (m : ℤ) + 4) (h1 : 1 ≤ j - i) (h2 : j - i ≤ (m : ℤ) + 3) :
    0 < (Matrix.of ![extendVec F' i, extendVec F' j]).det := by
  rw [extendVec_of_lt F' hi0 hi1]
  by_cases hi_zero : i = 0
  · subst hi_zero
    rw [ite_eq_left_iff.mpr (by tauto), extendVec_of_lt F' (by omega) (by omega)]
    split_ifs with hj0 hj1
    · omega
    · have := F'.det_vecLift_add_one 0
      simp only [det_pair_eq, Pi.add_apply, zero_add] at this ⊢; linarith
    · rw [F'.det_vecLift_eq_entry (by omega) (by omega)]
      exact F'.pos 0 (j - 1) (by omega) (by omega)
  · by_cases hi_one : i = 1
    · subst hi_one; rw [ite_eq_right_iff.mpr (by tauto), ite_eq_left_iff.mpr (by tauto)]
      by_cases hjlt : j < (m : ℤ) + 4
      · rw [extendVec_of_lt F' (by omega) hjlt,
          ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
          det_add_left_eq_entry F' (by omega) (by omega) (by omega) (by omega)]
        by_cases hj2 : j = 2
        · subst hj2; rw [show (2 : ℤ) - 1 = 0 + 1 by ring, F'.one_top,
            show (0 + 1 : ℤ) = 1 by ring, F'.zero_top]; omega
        · have := F'.pos 0 (j - 1) (by omega) (by omega)
          have := F'.pos 1 (j - 1) (by omega) (by omega); omega
      · have heq : j = (m : ℤ) + 4 := by omega
        subst heq
        rw [extendVec_of_ge_lt F' (le_refl _) (by omega), ite_eq_left_iff.mpr (by tauto),
          det_add_left_eq_entry F' (by omega) (by omega) (by omega) (by omega),
          show (m : ℤ) + 3 = 0 + (m : ℤ) + 3 by ring, F'.zero_bot,
          show 0 + (m : ℤ) + 3 = 1 + (m : ℤ) + 2 by ring, F'.one_bot]; omega
    · rw [ite_eq_right_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto)]
      by_cases hjlt : j < (m : ℤ) + 4
      · rw [extendVec_of_lt F' (by omega) hjlt, ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ by omega), F'.det_vecLift_eq_entry (by omega) (by omega)]
        exact F'.pos (i - 1) (j - 1) (by omega) (by omega)
      · rw [extendVec_of_ge_lt F' (by omega) (by omega)]
        split_ifs with hj4 hj5
        · subst hj4; rw [F'.det_vecLift_eq_entry (by omega) (by omega)]
          exact F'.pos (i - 1) ((m : ℤ) + 3) (by omega) (by omega)
        · subst hj5
          have hsum : (Matrix.of ![F'.vecLift (i - 1),
              F'.vecLift ((m : ℤ) + 3) + F'.vecLift ((m : ℤ) + 4)]).det =
              F'.entry (i - 1) ((m : ℤ) + 3) + F'.entry (i - 1) ((m : ℤ) + 4) := by
            rw [← F'.det_vecLift_eq_entry (by omega) (by omega),
              ← F'.det_vecLift_eq_entry (by omega) (by omega)]
            simp only [det_pair_eq, Pi.add_apply]; ring
          rw [hsum]
          have := F'.pos (i - 1) ((m : ℤ) + 3) (by omega) (by omega)
          have := F'.nonneg (i - 1) ((m : ℤ) + 4); omega
        · rw [F'.det_vecLift_eq_entry (by omega) (by omega)]
          exact F'.pos (i - 1) (j - 2) (by omega) (by omega)

/-- Inverse V-strip gluing map: inserts a new quiddity entry `1` at index `0` into any width-`m`
frieze pattern, yielding a classical frieze pattern of width `m + 1`. -/
def extendAtZero {m : ℕ} (F' : ClassicalFrieze m) : ClassicalFrieze (m + 1) :=
  mkStrip (m + 1) (fun i j ↦ (Matrix.of ![extendVec F' i, extendVec F' j]).det)
    (fun i ↦ by simp only [det_pair_eq]; ring)
    (fun i ↦ by
      rw [show i + ((m + 1 : ℕ) : ℤ) + 3 = i + ((m : ℤ) + 4) by push_cast; ring,
        extendVec_add_period]
      simp only [det_pair_eq, Pi.neg_apply]; ring)
    (fun i ↦ by exact det_extendVec_add_one F' i)
    (fun i ↦ by
      rw [show i + ((m + 1 : ℕ) : ℤ) + 2 = (i - 1) + ((m : ℤ) + 4) by push_cast; ring,
        extendVec_add_period]
      have hswap : (Matrix.of ![extendVec F' i, -extendVec F' (i - 1)]).det =
          (Matrix.of ![extendVec F' (i - 1), extendVec F' i]).det := by
        simp only [det_pair_eq, Pi.neg_apply]; ring
      rw [hswap]; have h1 := det_extendVec_add_one F' (i - 1)
      rwa [show (i - 1) + 1 = i by ring] at h1)
    (fun i j h1 h2 ↦ by
      have hn : (0 : ℤ) < (m : ℤ) + 4 := by omega
      let t := -(i / ((m : ℤ) + 4))
      rw [← det_shift_neg_period (extendVec_add_period F') t i j]
      have hid := Int.emod_add_mul_ediv i ((m : ℤ) + 4)
      have hi0 : 0 ≤ i + t * ((m : ℤ) + 4) := by
        have := Int.emod_nonneg i (ne_of_gt hn); dsimp only [t]; linarith
      have hi1 : i + t * ((m : ℤ) + 4) < (m : ℤ) + 4 := by
        have := Int.emod_lt_of_pos i hn; dsimp only [t]; linarith
      push_cast at h2; exact extendVec_pos_of_lt F' hi0 hi1 (by omega) (by omega))
    (fun i j _ _ ↦ by
      have hpl := plucker_fin_two (extendVec F' i) (extendVec F' (i + 1))
        (extendVec F' j) (extendVec F' (j + 1))
      rw [det_extendVec_add_one F' i, det_extendVec_add_one F' j, mul_one] at hpl; exact hpl)

@[grind =] theorem extendAtZero_entry {m : ℕ} (F' : ClassicalFrieze m) {i j : ℤ}
    (h1 : 0 ≤ j - i) (h2 : j - i ≤ (m + 1 : ℕ) + 3) :
    (extendAtZero F').entry i j = (Matrix.of ![extendVec F' i, extendVec F' j]).det :=
  mkStrip_apply_of_mem h1 h2

@[simp] theorem quiddity_extendAtZero_zero {m : ℕ} (F' : ClassicalFrieze m) :
    (extendAtZero F').quiddity 0 = 1 := by
  rw [quiddity_def, extendAtZero_entry _ (by omega) (by omega),
    extendVec_of_lt F' (le_refl 0) (by omega), extendVec_of_lt F' (by omega) (by omega),
    ite_eq_left_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto),
    ite_eq_right_iff.mpr (by tauto), show (0 + 2 - 1 : ℤ) = 0 + 1 by ring,
    F'.det_vecLift_add_one]

@[simp] theorem quiddity_extendAtZero_neg_one {m : ℕ} (F' : ClassicalFrieze m) :
    (extendAtZero F').quiddity (-1) = F'.quiddity (-1) + 1 := by
  have heq : -extendVec F' (-1 + ((m : ℤ) + 4)) = extendVec F' (-1) := by
    rw [extendVec_add_period, neg_neg]
  have hq : F'.entry (-1) 1 = F'.quiddity (-1) := rfl
  rw [quiddity_def, extendAtZero_entry _ (by omega) (by omega), ← heq,
    extendVec_of_lt F' (by omega) (by omega), extendVec_of_lt F' (by omega) (by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
    show -1 + ((m : ℤ) + 4) - 1 = (-1 : ℤ) + ((m : ℤ) + 3) by ring, F'.vecLift_add_period, neg_neg,
    show (Matrix.of ![F'.vecLift (-1), F'.vecLift 0 + F'.vecLift 1]).det =
      F'.entry (-1) 0 + F'.entry (-1) 1 by
        rw [← F'.det_vecLift_eq_entry (by omega) (by omega),
          ← F'.det_vecLift_eq_entry (by omega) (by omega)]
        simp only [det_pair_eq, Pi.add_apply]; ring,
    show (0 : ℤ) = (-1 : ℤ) + 1 by ring, F'.one_top, hq, add_comm]

@[simp] theorem quiddity_extendAtZero_one {m : ℕ} (F' : ClassicalFrieze m) :
    (extendAtZero F').quiddity 1 = F'.quiddity 0 + 1 := by
  rw [quiddity_def, extendAtZero_entry _ (by omega) (by omega),
    extendVec_of_lt F' (by omega) (by omega), extendVec_of_lt F' (by omega) (by omega),
    ite_eq_right_iff.mpr (by tauto), ite_eq_left_iff.mpr (by tauto),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
    show (1 : ℤ) + 2 - 1 = 2 by ring,
    det_add_left_eq_entry F' (by omega) (by omega) (by omega) (by omega),
    show (2 : ℤ) = 0 + 2 by ring, ← F'.quiddity_def,
    show (0 + 2 : ℤ) = 1 + 1 by ring, F'.one_top]

theorem quiddity_extendAtZero_of_two_le {m : ℕ} (F' : ClassicalFrieze m) {i : ℤ}
    (h1 : 2 ≤ i) (h2 : i ≤ (m : ℤ) + 2) :
    (extendAtZero F').quiddity i = F'.quiddity (i - 1) := by
  rw [quiddity_def, extendAtZero_entry _ (by omega) (by omega),
    extendVec_of_lt F' (by omega) (by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  by_cases hi : i < (m : ℤ) + 2
  · rw [extendVec_of_lt F' (by omega) (by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      F'.det_vecLift_eq_entry (by omega) (by omega),
      show i + 2 - 1 = (i - 1) + 2 by ring, ← F'.quiddity_def]
  · obtain rfl : i = (m : ℤ) + 2 := by omega
    rw [show (m : ℤ) + 2 + 2 = 0 + ((m : ℤ) + 4) by ring, extendVec_add_period,
      extendVec_of_lt F' (le_refl 0) (by omega), ite_eq_left_iff.mpr (by tauto),
      show -F'.vecLift 0 = F'.vecLift ((m : ℤ) + 3) by
        simpa only [zero_add] using (F'.vecLift_add_period 0).symm,
      F'.det_vecLift_eq_entry (by omega) (by omega),
      show (m : ℤ) + 3 = ((m : ℤ) + 2 - 1) + 2 by ring, ← F'.quiddity_def]

private lemma extendVec_skipIndex {m : ℕ} (F' : ClassicalFrieze m) (k : ℤ) :
    extendVec F' (skipIndex m k) = F'.vecLift k := by
  have hn : (0 : ℤ) < (m : ℤ) + 3 := by omega
  have hr0 := Int.emod_nonneg k (ne_of_gt hn); have hrlt := Int.emod_lt_of_pos k hn
  have hdiv := Int.emod_add_mul_ediv k ((m : ℤ) + 3)
  by_cases h0 : k % ((m : ℤ) + 3) = 0
  · have hs := ediv_emod_eq (a := skipIndex m k) (b := (m : ℤ) + 4) (q := k / ((m : ℤ) + 3))
      (r := 0) (by omega) (le_refl 0) (by omega) (by simp [skipIndex_def, h0]; ring)
    dsimp only [extendVec]; rw [hs.1, hs.2, ite_eq_left_iff.mpr (by tauto)]; congr 1; linarith
  · have hs := ediv_emod_eq (a := skipIndex m k) (b := (m : ℤ) + 4) (q := k / ((m : ℤ) + 3))
      (r := k % ((m : ℤ) + 3) + 1) (by omega) (by omega) (by omega)
      (by simp [skipIndex_def, h0]; ring)
    dsimp only [extendVec]
    rw [hs.1, hs.2, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]; congr 1; linarith

@[simp] theorem reduceAtZero_extendAtZero {m : ℕ} (F' : ClassicalFrieze m) :
    (extendAtZero F').reduceAtZero (quiddity_extendAtZero_zero F') = F' := by
  refine ext_strip fun r s h1 h2 ↦ ?_
  have hsk := skipIndex_sub_bounds (m := m) (by omega : r ≤ s) (by omega)
  rw [reduceAtZero_entry _ _ h1 h2, extendAtZero_entry _ hsk.1 hsk.2,
    extendVec_skipIndex, extendVec_skipIndex, F'.det_vecLift_eq_entry h1 h2]

@[simp] theorem extendAtZero_reduceAtZero {m : ℕ} (F : ClassicalFrieze (m + 1))
    (h0 : F.quiddity 0 = 1) : extendAtZero (F.reduceAtZero h0) = F := by
  refine eq_of_quiddity_eq_on fun i hi0 hi1 ↦ ?_
  push_cast at hi1
  by_cases hiz : i = 0
  · subst hiz; rw [quiddity_extendAtZero_zero, h0]
  · by_cases hio : i = 1
    · subst hio; rw [quiddity_extendAtZero_one, quiddity_reduceAtZero_zero]; omega
    · by_cases hi2 : i ≤ (m : ℤ) + 2
      · rw [quiddity_extendAtZero_of_two_le _ (by omega) hi2,
          quiddity_reduceAtZero_of_pos_le _ _ (by omega) (by omega),
          show i - 1 + 1 = i by ring]
      · obtain rfl : i = (m : ℤ) + 3 := by omega
        have hper1 := (extendAtZero (F.reduceAtZero h0)).quiddity_add_period (-1)
        have hper2 := F.quiddity_add_period (-1); push_cast at hper1 hper2
        rw [show (-1 : ℤ) + ((m : ℤ) + 1 + 3) = (m : ℤ) + 3 by ring] at hper1 hper2
        rw [hper1, hper2, quiddity_extendAtZero_neg_one, quiddity_reduceAtZero_neg_one]; omega

/-- Bijection between width-`(m + 1)` classical frieze patterns with `a_0 = 1` and width-`m`
classical frieze patterns. -/
def cutZeroEquiv (m : ℕ) :
    { F : ClassicalFrieze (m + 1) // F.quiddity 0 = 1 } ≃ ClassicalFrieze m where
  toFun F := F.val.reduceAtZero F.property
  invFun F' := ⟨extendAtZero F', quiddity_extendAtZero_zero F'⟩
  left_inv F := Subtype.ext (extendAtZero_reduceAtZero F.val F.property)
  right_inv F' := reduceAtZero_extendAtZero F'

lemma cutZeroEquiv_def (m : ℕ) :
    cutZeroEquiv m =
      ⟨fun F ↦ F.val.reduceAtZero F.property,
        fun F' ↦ ⟨extendAtZero F', quiddity_extendAtZero_zero F'⟩,
        fun F ↦ Subtype.ext (extendAtZero_reduceAtZero F.val F.property),
        fun F' ↦ reduceAtZero_extendAtZero F'⟩ := by
  unfold cutZeroEquiv; rfl

@[simp, grind =] lemma cutZeroEquiv_apply {m : ℕ}
    (F : { F : ClassicalFrieze (m + 1) // F.quiddity 0 = 1 }) :
    cutZeroEquiv m F = F.val.reduceAtZero F.property := by
  rw [cutZeroEquiv_def]; rfl

@[simp, grind =] lemma cutZeroEquiv_symm_apply {m : ℕ} (F' : ClassicalFrieze m) :
    ((cutZeroEquiv m).symm F').val = extendAtZero F' := by
  rw [cutZeroEquiv_def]; rfl

/-- Bijection between width-`(m + 1)` classical frieze patterns with `a_i = 1` and width-`m`
classical frieze patterns for any `i : ℤ`. -/
def cutEquiv (m : ℕ) (i : ℤ) :
    { F : ClassicalFrieze (m + 1) // F.quiddity i = 1 } ≃ ClassicalFrieze m :=
  ({ toFun := fun F ↦ ⟨F.val.shift i, by simpa only [shift_quiddity, zero_add] using F.property⟩
     invFun := fun F ↦ ⟨F.val.shift (-i), by simpa only [shift_quiddity,
       add_neg_cancel] using F.property⟩
     left_inv := fun F ↦ Subtype.ext (by simp)
     right_inv := fun F ↦ Subtype.ext (by simp) } :
      { F : ClassicalFrieze (m + 1) // F.quiddity i = 1 } ≃
        { F : ClassicalFrieze (m + 1) // F.quiddity 0 = 1 }).trans (cutZeroEquiv m)

@[simp, grind =] lemma cutEquiv_apply {m : ℕ} (i : ℤ)
    (F : { F : ClassicalFrieze (m + 1) // F.quiddity i = 1 }) :
    cutEquiv m i F = F.val.reduce i F.property := by
  unfold cutEquiv reduce; simp [cutZeroEquiv_apply]

@[simp, grind =] lemma cutEquiv_symm_apply {m : ℕ} (i : ℤ) (F' : ClassicalFrieze m) :
    ((cutEquiv m i).symm F').val = (extendAtZero F').shift (-i) := by
  unfold cutEquiv; simp [cutZeroEquiv_symm_apply]

/-! ### 6. Concrete Small Frieze Witnesses (`m = 0, 1, 2`) -/

/-- The unique classical frieze pattern of width `0` (`n = 3`, triangle). -/
@[expose] def triangleFrieze : ClassicalFrieze 0 :=
  mkStrip 0 (fun i j ↦ if j - i = 1 ∨ j - i = 2 then 1 else 0)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun i j h1 h2 ↦ by
      have h : j - i = 1 ∨ j - i = 2 := by omega
      rcases h with h | h <;> simp [h])
    (fun i j h1 h2 ↦ by
      have h : j - i = 1 ∨ j - i = 2 := by omega
      rcases h with h | h <;> simp [h, show j + 1 - (i + 1) = j - i by ring,
        show j - (i + 1) = j - i - 1 by ring, show j + 1 - i = j - i + 1 by ring])

theorem triangleFrieze_quiddity (i : ℤ) : triangleFrieze.quiddity i = 1 :=
  triangleFrieze.quiddity_eq_one_of_zero i

instance instUniqueClassicalFriezeZero : Unique (ClassicalFrieze 0) where
  default := triangleFrieze
  uniq _ := eq_of_zero

/-- The width-`1` (`n = 4`) frieze pattern with quiddity `(1, 2, 1, 2)`. -/
@[expose] def quadFriezeZero : ClassicalFrieze 1 := extendAtZero triangleFrieze

/-- The width-`1` (`n = 4`) frieze pattern with quiddity `(2, 1, 2, 1)`. -/
@[expose] def quadFriezeOne : ClassicalFrieze 1 := quadFriezeZero.shift 1

@[simp] theorem quadFriezeZero_quiddity_zero : quadFriezeZero.quiddity 0 = 1 :=
  quiddity_extendAtZero_zero triangleFrieze

@[simp] theorem quadFriezeZero_quiddity_one : quadFriezeZero.quiddity 1 = 2 := by
  simp [quadFriezeZero]

@[simp] theorem quadFriezeZero_quiddity_two : quadFriezeZero.quiddity 2 = 1 := by
  rw [quadFriezeZero, quiddity_extendAtZero_of_two_le _ (le_refl 2) (by omega),
    triangleFrieze_quiddity]

@[simp] theorem quadFriezeZero_quiddity_three : quadFriezeZero.quiddity 3 = 2 := by
  have h := quadFriezeZero.quiddity_add_period (-1); push_cast at h
  rw [h, quadFriezeZero, quiddity_extendAtZero_neg_one, triangleFrieze_quiddity]; ring

theorem quadFriezeZero_ne_quadFriezeOne : quadFriezeZero ≠ quadFriezeOne := by
  intro h
  have := congrArg (fun F : ClassicalFrieze 1 ↦ F.quiddity 0) h; simp [quadFriezeOne] at this

/-- The width-`2` (`n = 5`) frieze pattern with quiddity `(1, 2, 2, 1, 3)` on `{0, 1, 2, 3, 4}`. -/
@[expose] def pentagonFrieze : ClassicalFrieze 2 := extendAtZero quadFriezeZero

theorem pentagonFrieze_quiddity_values :
    pentagonFrieze.quiddity 0 = 1 ∧ pentagonFrieze.quiddity 1 = 2 ∧
      pentagonFrieze.quiddity 2 = 2 ∧ pentagonFrieze.quiddity 3 = 1 ∧
      pentagonFrieze.quiddity 4 = 3 := by
  have h4 := pentagonFrieze.quiddity_add_period (-1); push_cast at h4
  refine ⟨quiddity_extendAtZero_zero quadFriezeZero, ?_, ?_, ?_, ?_⟩
  · simp [pentagonFrieze]
  · rw [pentagonFrieze, quiddity_extendAtZero_of_two_le _ (by omega) (by omega)]
    exact quadFriezeZero_quiddity_one
  · rw [pentagonFrieze, quiddity_extendAtZero_of_two_le _ (by omega) (by omega)]
    exact quadFriezeZero_quiddity_two
  · have hm1 := quadFriezeZero.quiddity_add_period (-1); push_cast at hm1
    rw [h4, pentagonFrieze, quiddity_extendAtZero_neg_one, ← hm1,
      quadFriezeZero_quiddity_three]; ring

theorem pentagonFrieze_entry_sample :
    pentagonFrieze.entry 0 3 = 1 ∧ pentagonFrieze.entry 1 4 = 3 ∧
      pentagonFrieze.entry 4 7 = 2 := by
  obtain ⟨h0, h1, h2, _, h4⟩ := pentagonFrieze_quiddity_values
  have h5 := pentagonFrieze.quiddity_add_period 0; push_cast at h5
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 : ℤ) = 0 + 3 by ring, pentagonFrieze.entry_add_three 0, zero_add, h0, h1]; ring
  · rw [show (4 : ℤ) = 1 + 3 by ring, pentagonFrieze.entry_add_three 1,
      show (1 : ℤ) + 1 = 2 by ring, h1, h2]; ring
  · rw [show (7 : ℤ) = 4 + 3 by ring, pentagonFrieze.entry_add_three 4,
      show (4 : ℤ) + 1 = 5 by ring, h4, h5, h0]; ring

end ClassicalFrieze
end PaperLib.Combinatorics
