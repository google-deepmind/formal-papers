/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.SkewMotzkin.FirstReturn

/-!
# Pattern Amplitude, Pattern Height, Path Height, and Reversed Complement

Pattern amplitude `patternAmplitude` ($r_\pi$), word and skew-Motzkin pattern height
`wordPatternHeight` / `SkewMotzkinPath.patternHeight` ($h_\pi$), path height
`SkewMotzkinPath.pathHeight` ($h$), and reversed complement `reverseComplementWord` /
`SkewMotzkinPath.reverseComplement` ($\mathcal{C}$), together with amplitude lower bounds,
ground-touching occurrence formulas, high-height and ground-level arch decompositions, and
reversed-complement invariance on Motzkin paths (Baril–Kirgizov 2021).

## Main declarations

- `Combinatorics.SkewMotzkinStep.maxOrdinate`, `Combinatorics.SkewMotzkinStep.minOrdinate`,
  `Combinatorics.patternAmplitude`: trajectory ordinate extrema and vertical span $r_\pi$.
- `Combinatorics.occIndices`, `Combinatorics.wordOccHeight`, `Combinatorics.wordPatternHeight`,
  `Combinatorics.SkewMotzkinPath.occHeight`, `Combinatorics.SkewMotzkinPath.patternHeight`,
  `Combinatorics.SkewMotzkinPath.pathHeight`: occurrence clouds, occurrence heights, pattern
  height $h_\pi$, and path height $h = h_U$.
- `Combinatorics.SkewMotzkinPath.occHeight_eq_occMinHeight_add_patternAmplitude`,
  `Combinatorics.SkewMotzkinPath.patternAmplitude_le_patternHeight`,
  `Combinatorics.SkewMotzkinPath.patternHeight_archUD_zero_eq_iff`,
  `Combinatorics.SkewMotzkinPath.patternHeight_archUD_eq_and_le_iff`,
  `Combinatorics.SkewMotzkinPath.patternHeight_archUL_eq_iff`,
  `Combinatorics.SkewMotzkinPath.patternHeight_archULF_eq_iff`: amplitude bounds and high-height
  first-return decompositions.
- `Combinatorics.SkewMotzkinStep.complement`, `Combinatorics.reverseComplementWord`,
  `Combinatorics.SkewMotzkinPath.reverseComplement`,
  `Combinatorics.SkewMotzkinPath.patternHeight_reverseComplement`: reversed complement involution
  on Motzkin paths and pattern-height invariance for `L`-free patterns.

## References

* Jean-Luc Baril, Sergey Kirgizov, *Lattice paths with a first return decomposition constrained
  by the maximal height of a pattern*, arXiv:2110.02831 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Trajectory ordinate extrema and pattern amplitude -/

namespace SkewMotzkinStep

/-- Maximum ordinate visited along `w` starting from initial ordinate `y₀ ∈ ℤ`. -/
def maxOrdinate (y₀ : ℤ) : List SkewMotzkinStep → ℤ
  | [] => y₀
  | s :: w => max y₀ (maxOrdinate (y₀ + s.dy) w)

/-- Minimum ordinate visited along `w` starting from initial ordinate `y₀ ∈ ℤ`. -/
def minOrdinate (y₀ : ℤ) : List SkewMotzkinStep → ℤ
  | [] => y₀
  | s :: w => min y₀ (minOrdinate (y₀ + s.dy) w)

@[simp, grind =] theorem maxOrdinate_nil (y₀ : ℤ) : maxOrdinate y₀ [] = y₀ := rfl

@[simp, grind =] theorem maxOrdinate_cons (y₀ : ℤ) (s : SkewMotzkinStep)
    (w : List SkewMotzkinStep) :
    maxOrdinate y₀ (s :: w) = max y₀ (maxOrdinate (y₀ + s.dy) w) := rfl

@[simp, grind =] theorem minOrdinate_nil (y₀ : ℤ) : minOrdinate y₀ [] = y₀ := rfl

@[simp, grind =] theorem minOrdinate_cons (y₀ : ℤ) (s : SkewMotzkinStep)
    (w : List SkewMotzkinStep) :
    minOrdinate y₀ (s :: w) = min y₀ (minOrdinate (y₀ + s.dy) w) := rfl

/-- Translation covariance of `maxOrdinate` under shifting the initial ordinate by `δ`. -/
theorem maxOrdinate_add (y₀ δ : ℤ) (w : List SkewMotzkinStep) :
    maxOrdinate (y₀ + δ) w = maxOrdinate y₀ w + δ := by
  induction w generalizing y₀ with
  | nil => rfl
  | cons s w ih =>
    rw [maxOrdinate_cons, add_right_comm y₀ δ s.dy, ih, maxOrdinate_cons, max_add_add_right]

/-- Translation covariance of `minOrdinate` under shifting the initial ordinate by `δ`. -/
theorem minOrdinate_add (y₀ δ : ℤ) (w : List SkewMotzkinStep) :
    minOrdinate (y₀ + δ) w = minOrdinate y₀ w + δ := by
  induction w generalizing y₀ with
  | nil => rfl
  | cons s w ih =>
    rw [minOrdinate_cons, add_right_comm y₀ δ s.dy, ih, minOrdinate_cons, min_add_add_right]

/-- Every vertex in `scanPoints p₀ w` has ordinate at most `maxOrdinate p₀.2 w`. -/
theorem le_maxOrdinate_of_mem_scanPoints {p₀ pt : ℤ × ℤ} {w : List SkewMotzkinStep}
    (h : pt ∈ scanPoints p₀ w) : pt.2 ≤ maxOrdinate p₀.2 w := by
  induction w generalizing p₀ with
  | nil => simp only [scanPoints_nil, List.mem_singleton] at h; subst h; exact le_rfl
  | cons s w ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

/-- Every vertex in `scanPoints p₀ w` has ordinate at least `minOrdinate p₀.2 w`. -/
theorem minOrdinate_le_of_mem_scanPoints {p₀ pt : ℤ × ℤ} {w : List SkewMotzkinStep}
    (h : pt ∈ scanPoints p₀ w) : minOrdinate p₀.2 w ≤ pt.2 := by
  induction w generalizing p₀ with
  | nil => simp only [scanPoints_nil, List.mem_singleton] at h; subst h; exact le_rfl
  | cons s w ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h')

/-- Some vertex in `scanPoints p₀ w` attains `maxOrdinate p₀.2 w`. -/
theorem exists_mem_scanPoints_snd_eq_maxOrdinate (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    ∃ pt ∈ scanPoints p₀ w, pt.2 = maxOrdinate p₀.2 w := by
  induction w generalizing p₀ with
  | nil => exact ⟨p₀, self_mem_scanPoints _ _, rfl⟩
  | cons s w ih =>
    rcases le_total p₀.2 (maxOrdinate (p₀.2 + s.dy) w) with hle | hle
    · rcases ih (p₀.1 + s.dx, p₀.2 + s.dy) with ⟨pt, hpt, heq⟩
      exact ⟨pt, List.mem_cons_of_mem _ hpt, by rw [maxOrdinate_cons, max_eq_right hle, heq]⟩
    · exact ⟨p₀, self_mem_scanPoints _ _, by rw [maxOrdinate_cons, max_eq_left hle]⟩

/-- Some vertex in `scanPoints p₀ w` attains `minOrdinate p₀.2 w`. -/
theorem exists_mem_scanPoints_snd_eq_minOrdinate (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep) :
    ∃ pt ∈ scanPoints p₀ w, pt.2 = minOrdinate p₀.2 w := by
  induction w generalizing p₀ with
  | nil => exact ⟨p₀, self_mem_scanPoints _ _, rfl⟩
  | cons s w ih =>
    rcases le_total p₀.2 (minOrdinate (p₀.2 + s.dy) w) with hle | hle
    · exact ⟨p₀, self_mem_scanPoints _ _, by rw [minOrdinate_cons, min_eq_left hle]⟩
    · rcases ih (p₀.1 + s.dx, p₀.2 + s.dy) with ⟨pt, hpt, heq⟩
      exact ⟨pt, List.mem_cons_of_mem _ hpt, by rw [minOrdinate_cons, min_eq_right hle, heq]⟩

/-- Initial ordinate lower bound `y₀ ≤ maxOrdinate y₀ w`. -/
theorem self_le_maxOrdinate (y₀ : ℤ) (w : List SkewMotzkinStep) : y₀ ≤ maxOrdinate y₀ w :=
  le_maxOrdinate_of_mem_scanPoints (p₀ := (0, y₀)) (self_mem_scanPoints _ _)

/-- Initial ordinate upper bound `minOrdinate y₀ w ≤ y₀`. -/
theorem minOrdinate_le_self (y₀ : ℤ) (w : List SkewMotzkinStep) : minOrdinate y₀ w ≤ y₀ :=
  minOrdinate_le_of_mem_scanPoints (p₀ := (0, y₀)) (self_mem_scanPoints _ _)

/-- Ordering inequality `minOrdinate y₀ w ≤ maxOrdinate y₀ w`. -/
theorem minOrdinate_le_maxOrdinate (y₀ : ℤ) (w : List SkewMotzkinStep) :
    minOrdinate y₀ w ≤ maxOrdinate y₀ w :=
  (minOrdinate_le_self y₀ w).trans (self_le_maxOrdinate y₀ w)

theorem maxOrdinate_le_iff {p₀ : ℤ × ℤ} {w : List SkewMotzkinStep} {c : ℤ} :
    maxOrdinate p₀.2 w ≤ c ↔ ∀ pt ∈ scanPoints p₀ w, pt.2 ≤ c :=
  ⟨fun h _ hpt ↦ (le_maxOrdinate_of_mem_scanPoints hpt).trans h, fun h ↦ by
    rcases exists_mem_scanPoints_snd_eq_maxOrdinate p₀ w with ⟨pt, hpt, heq⟩
    exact heq ▸ h pt hpt⟩

theorem le_minOrdinate_iff {p₀ : ℤ × ℤ} {w : List SkewMotzkinStep} {c : ℤ} :
    c ≤ minOrdinate p₀.2 w ↔ ∀ pt ∈ scanPoints p₀ w, c ≤ pt.2 :=
  ⟨fun h _ hpt ↦ h.trans (minOrdinate_le_of_mem_scanPoints hpt), fun h ↦ by
    rcases exists_mem_scanPoints_snd_eq_minOrdinate p₀ w with ⟨pt, hpt, heq⟩
    exact heq ▸ h pt hpt⟩

/-- The `i`-th vertex of `scanPoints p₀ w` equals `endPoint p₀ (w.take i)`. -/
theorem getElem_scanPoints_eq_endPoint_take (p₀ : ℤ × ℤ) (w : List SkewMotzkinStep)
    {i : ℕ} (hi : i ≤ w.length) :
    (scanPoints p₀ w)[i]'(by simp; omega) = endPoint p₀ (w.take i) := by
  have hw : (w.take i) ++ (w.drop i) = w := List.take_append_drop i w
  have hlen : (w.take i).length = i := List.length_take_of_le hi
  have heq := getElem_scanPoints_append_left p₀ (w.take i) (w.drop i) (i := (w.take i).length)
    le_rfl
  rw [getElem_scanPoints_length] at heq
  have hsc : scanPoints p₀ w = scanPoints p₀ (w.take i ++ w.drop i) :=
    congrArg (scanPoints p₀) hw.symm
  calc (scanPoints p₀ w)[i]'(by simp; omega)
      = (scanPoints p₀ (w.take i ++ w.drop i))[(w.take i).length]'(by simp [hw, hlen]; omega) := by
        simp_rw [← hsc, hlen]
    _ = endPoint p₀ (w.take i) := heq

end SkewMotzkinStep

/-- Vertical amplitude $r_\pi = \max_t y_t(\pi) - \min_t y_t(\pi) \in \mathbb{N}$ of a step pattern
$\pi$. -/
def patternAmplitude (π : List SkewMotzkinStep) : ℕ :=
  (SkewMotzkinStep.maxOrdinate 0 π - SkewMotzkinStep.minOrdinate 0 π).natAbs

/-- Definitional unfolding of `patternAmplitude`. -/
theorem patternAmplitude_def (π : List SkewMotzkinStep) :
    patternAmplitude π =
      (SkewMotzkinStep.maxOrdinate 0 π - SkewMotzkinStep.minOrdinate 0 π).natAbs := rfl

@[simp, grind =] theorem patternAmplitude_nil : patternAmplitude [] = 0 := rfl

/-- Integer-cast identity `(patternAmplitude π : ℤ) = maxOrdinate 0 π - minOrdinate 0 π`. -/
theorem coe_patternAmplitude (π : List SkewMotzkinStep) :
    (patternAmplitude π : ℤ) =
      SkewMotzkinStep.maxOrdinate 0 π - SkewMotzkinStep.minOrdinate 0 π := by
  rw [patternAmplitude_def, Int.natAbs_of_nonneg]
  have := SkewMotzkinStep.minOrdinate_le_maxOrdinate 0 π; omega

/-- Translation invariance of `maxOrdinate y₀ π - minOrdinate y₀ π = patternAmplitude π`. -/
theorem maxOrdinate_sub_minOrdinate (y₀ : ℤ) (π : List SkewMotzkinStep) :
    SkewMotzkinStep.maxOrdinate y₀ π - SkewMotzkinStep.minOrdinate y₀ π =
      (patternAmplitude π : ℤ) := by
  have hy : y₀ = 0 + y₀ := (zero_add y₀).symm
  rw [hy, SkewMotzkinStep.maxOrdinate_add, SkewMotzkinStep.minOrdinate_add, coe_patternAmplitude]
  omega

/-- Benchmark: $r_{UUD} = 2$. -/
theorem patternAmplitude_uud : patternAmplitude [.up, .up, .down] = 2 := by decide

/-- A pattern has vertical amplitude `0` if and only if every step in `π` equals `flat`. -/
theorem patternAmplitude_eq_zero_iff (π : List SkewMotzkinStep) :
    patternAmplitude π = 0 ↔ ∀ s ∈ π, s = .flat := by
  have hcast : patternAmplitude π = 0 ↔ (patternAmplitude π : ℤ) = 0 := Nat.cast_eq_zero.symm
  rw [hcast, coe_patternAmplitude]
  have hmin0 := SkewMotzkinStep.minOrdinate_le_self 0 π
  have h0max := SkewMotzkinStep.self_le_maxOrdinate 0 π
  constructor
  · intro hdiff
    have hmax0 : SkewMotzkinStep.maxOrdinate 0 π ≤ 0 := by omega
    have hmin0' : 0 ≤ SkewMotzkinStep.minOrdinate 0 π := by omega
    have hall0 : ∀ pt ∈ SkewMotzkinStep.scanPoints (0, 0) π, pt.2 = 0 := fun pt hpt ↦
      le_antisymm (SkewMotzkinStep.maxOrdinate_le_iff.mp hmax0 pt hpt)
        (SkewMotzkinStep.le_minOrdinate_iff.mp hmin0' pt hpt)
    have haux : ∀ (w : List SkewMotzkinStep) (x₀ : ℤ),
        (∀ pt ∈ SkewMotzkinStep.scanPoints (x₀, 0) w, pt.2 = 0) → ∀ s ∈ w, s = .flat := by
      intro w; induction w with
      | nil => intro _ _ s hs; simp at hs
      | cons t w ih =>
        intro x₀ hpts s hs
        have ht0 : (0 : ℤ) + t.dy = 0 :=
          hpts (x₀ + t.dx, 0 + t.dy)
            (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))
        have ht : t = .flat := (SkewMotzkinStep.dy_eq_zero_iff t).mp (by omega)
        subst ht
        rcases List.mem_cons.mp hs with rfl | hs'
        · rfl
        · exact ih (x₀ + 1) (fun pt hpt ↦ hpts pt (List.mem_cons_of_mem _ hpt)) s hs'
    exact haux π 0 hall0
  · intro hall
    have haux : ∀ (w : List SkewMotzkinStep) (y₀ : ℤ), (∀ s ∈ w, s = .flat) →
        SkewMotzkinStep.maxOrdinate y₀ w = y₀ ∧ SkewMotzkinStep.minOrdinate y₀ w = y₀ := by
      intro w; induction w with
      | nil => intro y₀ _; exact ⟨rfl, rfl⟩
      | cons s w ih =>
        intro y₀ hw
        have hs := hw s List.mem_cons_self; subst hs
        rcases ih y₀ (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) with ⟨h1, h2⟩
        simp [h1, h2]
    rcases haux π 0 hall with ⟨h1, h2⟩; omega

/-! ### Occurrence clouds, word pattern height, skew-Motzkin pattern height, and path height -/

/-- Finite set of starting indices `0 ≤ i ≤ w.length - π.length` where `π` occurs as a contiguous
factor of `w`. -/
def occIndices (π w : List SkewMotzkinStep) : Finset ℕ :=
  (Finset.range (w.length + 1)).filter fun i ↦
    i + π.length ≤ w.length ∧ (w.drop i).take π.length = π

/-- Definitional unfolding of `occIndices`. -/
theorem occIndices_def (π w : List SkewMotzkinStep) :
    occIndices π w = (Finset.range (w.length + 1)).filter fun i ↦
      i + π.length ≤ w.length ∧ (w.drop i).take π.length = π := rfl

@[simp, grind =] theorem mem_occIndices {π w : List SkewMotzkinStep} {i : ℕ} :
    i ∈ occIndices π w ↔ i + π.length ≤ w.length ∧ (w.drop i).take π.length = π := by
  rw [occIndices_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

theorem nonempty_occIndices_iff {π w : List SkewMotzkinStep} :
    (occIndices π w).Nonempty ↔ π <:+: w := by
  constructor
  · rintro ⟨i, hi⟩
    rw [mem_occIndices] at hi
    refine ⟨w.take i, (w.drop i).drop π.length, ?_⟩
    have h1 := List.take_append_drop π.length (w.drop i)
    rw [hi.2] at h1
    rw [List.append_assoc, h1, List.take_append_drop]
  · rintro ⟨u, v, rfl⟩
    refine ⟨u.length, mem_occIndices.mpr ⟨by simp, ?_⟩⟩
    simp [List.append_assoc]

@[simp, grind =] theorem occIndices_eq_empty_iff {π w : List SkewMotzkinStep} :
    occIndices π w = ∅ ↔ ¬ π <:+: w := by
  rw [← Finset.not_nonempty_iff_eq_empty, nonempty_occIndices_iff]

/-- Maximal non-negative ordinate reached along the factor of length `π.length` starting at `i`
in `w` from `(0, 0)`. -/
def wordOccHeight (π w : List SkewMotzkinStep) (i : ℕ) : ℕ :=
  (max 0 (SkewMotzkinStep.maxOrdinate
    (SkewMotzkinStep.endPoint (0, 0) (w.take i)).2 ((w.drop i).take π.length))).natAbs

/-- Maximal occurrence height of pattern `π` across all occurrences in `w` (`0` if `π` does not
occur). -/
def wordPatternHeight (π w : List SkewMotzkinStep) : ℕ :=
  (occIndices π w).sup (wordOccHeight π w)

/-- Definitional unfolding of `wordPatternHeight`. -/
theorem wordPatternHeight_def (π w : List SkewMotzkinStep) :
    wordPatternHeight π w = (occIndices π w).sup (wordOccHeight π w) := rfl

namespace SkewMotzkinPath

/-- Maximal ordinate reached by `P` across the vertices of a putative occurrence of `π` at `i`. -/
def occHeight (π : List SkewMotzkinStep) (P : SkewMotzkinPath) (i : ℕ) : ℕ :=
  wordOccHeight π P.toList i

/-- Minimal ordinate reached by `P` across the vertices of a putative occurrence of `π` at `i`. -/
def occMinHeight (π : List SkewMotzkinStep) (P : SkewMotzkinPath) (i : ℕ) : ℕ :=
  (max 0 (SkewMotzkinStep.minOrdinate
    (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 ((P.toList.drop i).take π.length))).natAbs

/-- Pattern height $h_\pi(P)$: maximum of `occHeight π P i` over all occurrences `i` of `π` in `P`,
and `0` if `π` does not occur in `P`. -/
def patternHeight (π : List SkewMotzkinStep) (P : SkewMotzkinPath) : ℕ :=
  wordPatternHeight π P.toList

/-- Definitional unfolding of `SkewMotzkinPath.patternHeight`. -/
theorem patternHeight_def (π : List SkewMotzkinStep) (P : SkewMotzkinPath) :
    P.patternHeight π = (occIndices π P.toList).sup (P.occHeight π) := rfl

/-- Path height $h(P) = \max_{0 \le t \le |P|} y_t(P) \in \mathbb{N}$ of a skew Motzkin path `P`. -/
def pathHeight (P : SkewMotzkinPath) : ℕ :=
  (SkewMotzkinStep.maxOrdinate 0 P.toList).natAbs

/-- Definitional unfolding of `SkewMotzkinPath.pathHeight`. -/
theorem pathHeight_def (P : SkewMotzkinPath) :
    P.pathHeight = (SkewMotzkinStep.maxOrdinate 0 P.toList).natAbs := rfl

/-- Integer-cast identity `(P.pathHeight : ℤ) = maxOrdinate 0 P.toList`. -/
theorem coe_pathHeight (P : SkewMotzkinPath) :
    (P.pathHeight : ℤ) = SkewMotzkinStep.maxOrdinate 0 P.toList := by
  rw [pathHeight_def, Int.natAbs_of_nonneg (SkewMotzkinStep.self_le_maxOrdinate 0 P.toList)]

private lemma subfactor_scanPoints_subset (P : SkewMotzkinPath) (i m : ℕ) :
    ∀ pt ∈ SkewMotzkinStep.scanPoints (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i))
        ((P.toList.drop i).take m),
      pt ∈ SkewMotzkinStep.scanPoints (0, 0) P.toList := by
  intro pt hpt
  have hw : P.toList =
      P.toList.take i ++ ((P.toList.drop i).take m ++ (P.toList.drop i).drop m) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [hw, SkewMotzkinStep.mem_scanPoints_append]
  exact Or.inr (SkewMotzkinStep.mem_scanPoints_append.mpr (Or.inl hpt))

/-- Integer-cast identity expressing `P.occHeight π i` as `maxOrdinate` of the length-`π.length`
factor starting at `i`. -/
theorem coe_occHeight (P : SkewMotzkinPath) (π : List SkewMotzkinStep) (i : ℕ) :
    (P.occHeight π i : ℤ) = SkewMotzkinStep.maxOrdinate
      (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 ((P.toList.drop i).take π.length) := by
  have hnn : 0 ≤ SkewMotzkinStep.maxOrdinate
      (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 ((P.toList.drop i).take π.length) := by
    rcases SkewMotzkinStep.exists_mem_scanPoints_snd_eq_maxOrdinate
      (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)) ((P.toList.drop i).take π.length) with
      ⟨pt, hpt, heq⟩
    exact heq ▸ P.snd_nonneg_of_mem_scanPoints (subfactor_scanPoints_subset P i π.length pt hpt)
  simp only [occHeight, wordOccHeight, max_eq_right hnn, Int.natAbs_of_nonneg hnn]

/-- Integer-cast identity expressing `P.occMinHeight π i` as `minOrdinate` of the length-`π.length`
factor starting at `i`. -/
theorem coe_occMinHeight (P : SkewMotzkinPath) (π : List SkewMotzkinStep) (i : ℕ) :
    (P.occMinHeight π i : ℤ) = SkewMotzkinStep.minOrdinate
      (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 ((P.toList.drop i).take π.length) := by
  have hnn : 0 ≤ SkewMotzkinStep.minOrdinate
      (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 ((P.toList.drop i).take π.length) :=
    SkewMotzkinStep.le_minOrdinate_iff.mpr fun pt hpt ↦
      P.snd_nonneg_of_mem_scanPoints (subfactor_scanPoints_subset P i π.length pt hpt)
  simp only [occMinHeight, max_eq_right hnn, Int.natAbs_of_nonneg hnn]

/-- At any occurrence `i` of `π` in `P`, `occHeight = occMinHeight + patternAmplitude`. -/
theorem occHeight_eq_occMinHeight_add_patternAmplitude {P : SkewMotzkinPath}
    {π : List SkewMotzkinStep} {i : ℕ} (hi : i ∈ occIndices π P.toList) :
    P.occHeight π i = P.occMinHeight π i + patternAmplitude π := by
  have htake := (mem_occIndices.mp hi).2
  have h1 := P.coe_occHeight π i
  have h2 := P.coe_occMinHeight π i
  rw [htake] at h1 h2
  have hdiff := maxOrdinate_sub_minOrdinate
    (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 π
  omega

/-- Every occurrence of `π` in `P` has occurrence height at least `patternAmplitude π`. -/
theorem amplitude_le_occHeight {P : SkewMotzkinPath} {π : List SkewMotzkinStep} {i : ℕ}
    (hi : i ∈ occIndices π P.toList) :
    patternAmplitude π ≤ P.occHeight π i := by
  rw [occHeight_eq_occMinHeight_add_patternAmplitude hi]; omega

/-- Coordinates of vertex `i + t` along `P` inside an occurrence of `π` at index `i`. -/
theorem getElem_scanPoints_occurrence {P : SkewMotzkinPath} {π : List SkewMotzkinStep}
    {i t : ℕ} (hi : i ∈ occIndices π P.toList) (ht : t ≤ π.length) :
    (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + t]'(by
        have := (mem_occIndices.mp hi).1; simp; omega) =
      (SkewMotzkinStep.scanPoints (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)) π)[t]'(by
        simp; omega) := by
  rcases mem_occIndices.mp hi with ⟨hlen, htake⟩
  have hw : P.toList = P.toList.take i ++ (π ++ (P.toList.drop i).drop π.length) := by
    conv_lhs =>
      rw [← List.take_append_drop i P.toList,
        ← List.take_append_drop π.length (P.toList.drop i), htake]
  have hlen_take : (P.toList.take i).length = i := List.length_take_of_le (by omega)
  have h1 := SkewMotzkinStep.getElem_scanPoints_append_right (0, 0) (P.toList.take i)
    (π ++ (P.toList.drop i).drop π.length) (j := t) (by simp; omega)
  have h2 := SkewMotzkinStep.getElem_scanPoints_append_left
    (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)) π ((P.toList.drop i).drop π.length) ht
  calc (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + t]'(by simp; omega)
      = (SkewMotzkinStep.scanPoints (0, 0)
          (P.toList.take i ++ (π ++ (P.toList.drop i).drop π.length)))[
            (P.toList.take i).length + t]'(by simp [hlen_take]; omega) := by
        congr 1
        · exact congrArg (SkewMotzkinStep.scanPoints (0, 0)) hw
        · omega
    _ = _ := h1.trans h2

/-- Ground-touching occurrence lemma: any occurrence of `π` in `P` containing a vertex at ordinate
`0` has occurrence height equal to `patternAmplitude π`. -/
theorem occHeight_eq_patternAmplitude_of_exists_zero {P : SkewMotzkinPath}
    {π : List SkewMotzkinStep} {i : ℕ} (hi : i ∈ occIndices π P.toList)
    (hzero : ∃ t, ∃ ht : t ≤ π.length,
      ((SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + t]'(by
        have := (mem_occIndices.mp hi).1; simp; omega)).2 = 0) :
    P.occHeight π i = patternAmplitude π := by
  rcases hzero with ⟨t, ht, hy0⟩
  rw [getElem_scanPoints_occurrence hi ht] at hy0
  set p_i := SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)
  have hmem : (SkewMotzkinStep.scanPoints p_i π)[t]'(by simp; omega) ∈
      SkewMotzkinStep.scanPoints p_i π := List.getElem_mem _
  have hle := SkewMotzkinStep.minOrdinate_le_of_mem_scanPoints hmem
  rw [hy0] at hle
  have hmin0 : P.occMinHeight π i = 0 := by
    have hc := P.coe_occMinHeight π i
    rw [(mem_occIndices.mp hi).2] at hc
    dsimp [p_i] at hle; omega
  rw [occHeight_eq_occMinHeight_add_patternAmplitude hi, hmin0, zero_add]

/-- Every occurrence height at `i ∈ occIndices π P.toList` is bounded by `P.patternHeight π`. -/
theorem occHeight_le_patternHeight {P : SkewMotzkinPath} {π : List SkewMotzkinStep} {i : ℕ}
    (hi : i ∈ occIndices π P.toList) : P.occHeight π i ≤ P.patternHeight π :=
  Finset.le_sup hi

/-- When `π` occurs in `P`, some index `i ∈ occIndices π P.toList` attains `P.patternHeight π`. -/
theorem exists_mem_occIndices_eq_patternHeight {P : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (h : π <:+: P.toList) :
    ∃ i ∈ occIndices π P.toList, P.occHeight π i = P.patternHeight π := by
  rcases Finset.exists_mem_eq_sup (occIndices π P.toList) (nonempty_occIndices_iff.mpr h)
    (P.occHeight π) with ⟨i, hi, heq⟩
  exact ⟨i, hi, heq.symm⟩

/-- If `π` occurs in `P`, then `patternAmplitude π ≤ P.patternHeight π`. -/
theorem patternAmplitude_le_patternHeight {P : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (h : π <:+: P.toList) : patternAmplitude π ≤ P.patternHeight π := by
  rcases exists_mem_occIndices_eq_patternHeight h with ⟨i, hi, heq⟩
  exact heq ▸ amplitude_le_occHeight hi

/-- If `P.patternHeight π ≥ 1`, then `π` occurs in `P`. -/
theorem infix_of_one_le_patternHeight {P : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (h : 1 ≤ P.patternHeight π) : π <:+: P.toList := by
  by_contra hno
  have hemp : occIndices π P.toList = ∅ := occIndices_eq_empty_iff.mpr hno
  rw [patternHeight_def, hemp, Finset.sup_empty] at h
  exact absurd h (by decide)

/-- If `π` does not occur as an infix of `P.toList`, then `P.patternHeight π = 0`. -/
theorem patternHeight_eq_zero_of_not_infix {P : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (h : ¬ π <:+: P.toList) : P.patternHeight π = 0 := by
  rw [patternHeight_def, occIndices_eq_empty_iff.mpr h, Finset.sup_empty]; rfl

/-- No skew Motzkin path can have pattern height strictly between `1` and `patternAmplitude π`. -/
theorem patternHeight_ne_of_lt_patternAmplitude {P : SkewMotzkinPath} {π : List SkewMotzkinStep}
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < patternAmplitude π) :
    P.patternHeight π ≠ k := fun heq ↦ by
  have hinf := infix_of_one_le_patternHeight (heq ▸ hk1)
  have hle := patternAmplitude_le_patternHeight hinf
  omega

/-- When `1 ≤ patternAmplitude π`, `P.patternHeight π = 0 ↔ ¬ π <:+: P.toList`. -/
theorem patternHeight_eq_zero_iff_not_infix {P : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (hr : 1 ≤ patternAmplitude π) :
    P.patternHeight π = 0 ↔ ¬ π <:+: P.toList :=
  ⟨fun h0 hinf ↦ by have := patternAmplitude_le_patternHeight hinf; omega,
    patternHeight_eq_zero_of_not_infix⟩

@[simp, grind =] theorem patternHeight_zero (π : List SkewMotzkinStep) :
    (0 : SkewMotzkinPath).patternHeight π = 0 := by
  rw [patternHeight_def]
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Nat.zero_le _)
  have hlen := (mem_occIndices.mp hi).1
  simp only [toList_zero, List.length_nil] at hlen
  obtain rfl : i = 0 := by omega
  have hπ : π = [] := List.length_eq_zero_iff.mp (by omega)
  subst hπ; decide

/-- $h_\pi(F) = 0$ for every pattern $\pi$. -/
@[simp, grind =] theorem patternHeight_flatCons_zero (π : List SkewMotzkinStep) :
    (flatCons 0).patternHeight π = 0 := by
  rw [patternHeight_def]
  refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) (Nat.zero_le _)
  have h1 := coe_occHeight (flatCons 0) π i
  have hle : SkewMotzkinStep.maxOrdinate
      (SkewMotzkinStep.endPoint (0, 0) ((flatCons 0).toList.take i)).2
      (((flatCons 0).toList.drop i).take π.length) ≤ 0 := by
    refine SkewMotzkinStep.maxOrdinate_le_iff.mpr fun pt hpt ↦ ?_
    have hmem := subfactor_scanPoints_subset (flatCons 0) i π.length pt hpt
    simp only [toList_flatCons, toList_zero, SkewMotzkinStep.scanPoints_cons,
      SkewMotzkinStep.scanPoints_nil, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · decide
    · decide
    · cases hmem
  omega

/-- Dyck path `UUDUUDUDDD` serving as the canonical pattern-height benchmark. -/
def uudBenchmarkPath : SkewMotzkinPath :=
  ⟨[.up, .up, .down, .up, .up, .down, .up, .down, .down, .down], by decide⟩

/-- Benchmark: $h_{UUD}(UUDUUDUDDD) = 3$. -/
theorem patternHeight_uud_benchmark :
    uudBenchmarkPath.patternHeight [.up, .up, .down] = 3 := by decide

/-- Path height equals the pattern height of the single up-step `U`: $h(P) = h_U(P)$. -/
theorem pathHeight_eq_patternHeight_up (P : SkewMotzkinPath) :
    P.pathHeight = P.patternHeight [.up] := by
  refine le_antisymm ?_ ?_
  · by_cases h0 : P.pathHeight = 0
    · rw [h0]; exact Nat.zero_le _
    · have hpos : 1 ≤ P.pathHeight := by omega
      set pts := SkewMotzkinStep.scanPoints (0, 0) P.toList
      have hex : ∃ pt ∈ pts, decide (pt.2 = (P.pathHeight : ℤ)) = true := by
        rcases SkewMotzkinStep.exists_mem_scanPoints_snd_eq_maxOrdinate (0, 0) P.toList with
          ⟨pt, hpt, heq⟩
        exact ⟨pt, hpt, decide_eq_true (heq.trans P.coe_pathHeight.symm)⟩
      set m := pts.findIdx fun pt ↦ decide (pt.2 = (P.pathHeight : ℤ))
      have hm_lt : m < pts.length := List.findIdx_lt_length_of_exists hex
      have hm_eq : (pts[m]'hm_lt).2 = (P.pathHeight : ℤ) :=
        of_decide_eq_true (List.findIdx_getElem (w := hm_lt))
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_z : m = 0 := by omega
        have hpt0 : pts[0].2 = (P.pathHeight : ℤ) := by
          have : pts[0] = pts[m] := by congr 1; exact hm_z.symm
          rw [this]; exact hm_eq
        rw [SkewMotzkinStep.getElem_scanPoints_zero] at hpt0; omega
      set i := m - 1
      have hi_lt : i < P.toList.length := by
        simp only [pts, SkewMotzkinStep.length_scanPoints] at hm_lt; omega
      have him : i + 1 = m := by omega
      have hi_lt_h : (pts[i]'(by simp [pts]; omega)).2 < (P.pathHeight : ℤ) := by
        have hne : decide (pts[i].2 = (P.pathHeight : ℤ)) = false :=
          List.not_of_lt_findIdx (by omega : i < m)
        simp only [decide_eq_false_iff_not] at hne
        have hle := SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints (List.getElem_mem (l := pts)
          (by simp [pts]; omega : i < pts.length))
        rw [← P.coe_pathHeight] at hle; omega
      have hstep := SkewMotzkinStep.getElem_scanPoints_succ (0, 0) P.toList hi_lt
      have hdy1 : (P.toList[i]'hi_lt).dy = 1 := by
        have h2 := congrArg Prod.snd hstep
        have hm' : (pts[i + 1]'(by simp [pts]; omega)).2 = (P.pathHeight : ℤ) := by
          have : pts[i + 1] = pts[m] := by congr 1
          rw [this]; exact hm_eq
        have hle1 := (P.toList[i]'hi_lt).dy_le_one
        change (pts[i + 1]'(by simp [pts]; omega)).2 =
          (pts[i]'(by simp [pts]; omega)).2 + (P.toList[i]'hi_lt).dy at h2
        omega
      have hup : P.toList[i]'hi_lt = .up := (SkewMotzkinStep.dy_eq_one_iff _).mp hdy1
      have hocc : i ∈ occIndices [.up] P.toList := by
        rw [mem_occIndices]
        refine ⟨by simp; omega, ?_⟩
        rw [List.drop_eq_getElem_cons hi_lt, hup]; rfl
      refine le_trans ?_ (occHeight_le_patternHeight hocc)
      have hco := P.coe_occHeight [.up] i
      rw [(mem_occIndices.mp hocc).2, SkewMotzkinStep.maxOrdinate_cons,
        SkewMotzkinStep.maxOrdinate_nil] at hco
      have hpti := SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) P.toList hi_lt.le
      rw [← hpti, SkewMotzkinStep.dy_up] at hco
      have h2 := congrArg Prod.snd hstep
      have hm' : (pts[i + 1]'(by simp [pts]; omega)).2 = (P.pathHeight : ℤ) := by
        have : pts[i + 1] = pts[m] := by congr 1
        rw [this]; exact hm_eq
      change (pts[i + 1]'(by simp [pts]; omega)).2 =
        (pts[i]'(by simp [pts]; omega)).2 + (P.toList[i]'hi_lt).dy at h2
      rw [hdy1] at h2
      dsimp [pts] at hm' h2; omega
  · rw [patternHeight_def]
    refine Finset.sup_le fun i hi ↦ ?_
    have hco := P.coe_occHeight [.up] i
    have hmax := P.coe_pathHeight
    have hle : SkewMotzkinStep.maxOrdinate
        (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2
        ((P.toList.drop i).take 1) ≤ SkewMotzkinStep.maxOrdinate 0 P.toList :=
      SkewMotzkinStep.maxOrdinate_le_iff.mpr fun pt hpt ↦
        SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints (subfactor_scanPoints_subset P i 1 pt hpt)
    simp only [List.length_singleton] at hco; omega

/-! ### Recursive pattern-height decompositions across arches and concatenations -/

private lemma singleArch_patternHeight {P α : SkewMotzkinPath} {s : SkewMotzkinStep}
    (hP : P.toList = .up :: (α.toList ++ [s])) (π : List SkewMotzkinStep) :
    (π <:+: α.toList → P.patternHeight π = α.patternHeight π + 1) ∧
    (¬ π <:+: α.toList →
      P.patternHeight π = if π <:+: P.toList then patternAmplitude π else 0) := by
  have hPlen : P.toList.length = α.toList.length + 2 := by simp [hP]
  have hint_mem : ∀ j ∈ occIndices π α.toList, j + 1 ∈ occIndices π P.toList ∧
      P.occHeight π (j + 1) = α.occHeight π j + 1 := by
    intro j hj
    rcases mem_occIndices.mp hj with ⟨hjlen, hjtake⟩
    have hj1_occ : j + 1 ∈ occIndices π P.toList := by
      rw [mem_occIndices, hPlen]
      refine ⟨by omega, ?_⟩
      rw [hP, List.drop_succ_cons, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega), hjtake]
    refine ⟨hj1_occ, ?_⟩
    have hcP := P.coe_occHeight π (j + 1)
    have hcα := α.coe_occHeight π j
    rw [(mem_occIndices.mp hj1_occ).2] at hcP
    rw [hjtake] at hcα
    have htakeP : P.toList.take (j + 1) = .up :: α.toList.take j := by
      rw [hP, List.take_succ_cons, List.take_append_of_le_length (by omega)]
    have hend1 : (SkewMotzkinStep.endPoint (0, 0) (.up :: α.toList.take j)).2 =
        (SkewMotzkinStep.endPoint (0, 0) (α.toList.take j)).2 + 1 := by
      have hsh := SkewMotzkinStep.endPoint_add (0, 0) (1, 1) (α.toList.take j)
      have hz : ((0 : ℤ), (0 : ℤ)) + (1, 1) = (1, 1) := rfl
      rw [SkewMotzkinStep.endPoint_cons]
      change (SkewMotzkinStep.endPoint (1, 1) (α.toList.take j)).2 = _
      rw [← hz, hsh]; rfl
    rw [htakeP, hend1, SkewMotzkinStep.maxOrdinate_add] at hcP; omega
  have hcases : ∀ i ∈ occIndices π P.toList,
      P.occHeight π i = patternAmplitude π ∨
        (1 ≤ i ∧ i - 1 ∈ occIndices π α.toList ∧ P.occHeight π i = α.occHeight π (i - 1) + 1) := by
    intro i hi
    rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
    rw [hPlen] at hilen
    by_cases hi0 : i = 0
    · subst hi0; left
      refine occHeight_eq_patternAmplitude_of_exists_zero hi ⟨0, Nat.zero_le _, ?_⟩
      simp [SkewMotzkinStep.getElem_scanPoints_zero]
    · by_cases hiend : i + π.length = α.toList.length + 2
      · left
        refine occHeight_eq_patternAmplitude_of_exists_zero hi ⟨π.length, le_rfl, ?_⟩
        have heq : i + π.length = P.toList.length := by rw [hPlen]; exact hiend
        have hget : (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + π.length]'(by
            simp [hPlen]; omega) =
            (SkewMotzkinStep.scanPoints (0, 0) P.toList)[P.toList.length]'(by simp) := by
          congr 1
        rw [hget, SkewMotzkinStep.getElem_scanPoints_length]; exact P.endPoint_snd
      · right
        have hi1 : 1 ≤ i := by omega
        set j := i - 1
        have hij : j + 1 = i := by omega
        have hjlen : j + π.length ≤ α.toList.length := by omega
        have hj_occ : j ∈ occIndices π α.toList := by
          rw [mem_occIndices]
          refine ⟨hjlen, ?_⟩
          rw [← hij, hP, List.drop_succ_cons, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)] at hitake
          exact hitake
        exact ⟨hi1, hj_occ, hij ▸ (hint_mem j hj_occ).2⟩
  refine ⟨fun hinf ↦ ?_, fun hno ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [patternHeight_def]
      refine Finset.sup_le fun i hi ↦ ?_
      rcases hcases i hi with hbd | ⟨_, hj, heq⟩
      · have hle := patternAmplitude_le_patternHeight hinf; omega
      · have hle := occHeight_le_patternHeight hj; omega
    · rcases exists_mem_occIndices_eq_patternHeight hinf with ⟨j, hj, heq⟩
      rcases hint_mem j hj with ⟨hj1, hval⟩
      have hle := occHeight_le_patternHeight hj1; omega
  · split_ifs with hinfP
    · refine le_antisymm ?_ (patternAmplitude_le_patternHeight hinfP)
      rw [patternHeight_def]
      refine Finset.sup_le fun i hi ↦ ?_
      rcases hcases i hi with hbd | ⟨_, hj, _⟩
      · omega
      · exact absurd (nonempty_occIndices_iff.mp ⟨_, hj⟩) hno
    · exact patternHeight_eq_zero_of_not_infix hinfP

private lemma concat_patternHeight {P A B : SkewMotzkinPath}
    (hcat : P.toList = A.toList ++ B.toList) (π : List SkewMotzkinStep) :
    A.patternHeight π ≤ P.patternHeight π ∧
    B.patternHeight π ≤ P.patternHeight π ∧
    (∀ i ∈ occIndices π P.toList,
      P.occHeight π i ≤ A.patternHeight π ∨
      P.occHeight π i ≤ B.patternHeight π ∨
      P.occHeight π i = patternAmplitude π) := by
  have hPlen : P.toList.length = A.toList.length + B.toList.length := by simp [hcat]
  have hleft : ∀ i ∈ occIndices π A.toList,
      i ∈ occIndices π P.toList ∧ P.occHeight π i = A.occHeight π i := by
    intro i hi
    rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
    have hiP : i ∈ occIndices π P.toList := by
      rw [mem_occIndices, hPlen]
      refine ⟨by omega, ?_⟩
      rw [hcat, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega), hitake]
    refine ⟨hiP, ?_⟩
    have hcP := P.coe_occHeight π i
    have hcA := A.coe_occHeight π i
    rw [(mem_occIndices.mp hiP).2, hcat, List.take_append_of_le_length (by omega)] at hcP
    rw [hitake] at hcA; omega
  have hright : ∀ j ∈ occIndices π B.toList,
      A.toList.length + j ∈ occIndices π P.toList ∧
      P.occHeight π (A.toList.length + j) = B.occHeight π j := by
    intro j hj
    rcases mem_occIndices.mp hj with ⟨hjlen, hjtake⟩
    have hjP : A.toList.length + j ∈ occIndices π P.toList := by
      rw [mem_occIndices, hPlen]
      refine ⟨by omega, ?_⟩
      rw [hcat, ← List.drop_drop, List.drop_left, hjtake]
    refine ⟨hjP, ?_⟩
    have hcP := P.coe_occHeight π (A.toList.length + j)
    have hcB := B.coe_occHeight π j
    rw [(mem_occIndices.mp hjP).2] at hcP; rw [hjtake] at hcB
    have htakeP : P.toList.take (A.toList.length + j) = A.toList ++ B.toList.take j := by
      rw [hcat, List.take_append]
      simp
    have hendP : (SkewMotzkinStep.endPoint (0, 0) (A.toList ++ B.toList.take j)).2 =
        (SkewMotzkinStep.endPoint (0, 0) (B.toList.take j)).2 := by
      rw [SkewMotzkinStep.endPoint_append]
      set pA := SkewMotzkinStep.endPoint (0, 0) A.toList
      have hpA : pA = (0, 0) + pA := (zero_add pA).symm
      rw [hpA, SkewMotzkinStep.endPoint_add]
      have hpA2 : pA.2 = 0 := A.endPoint_snd
      dsimp; omega
    rw [htakeP, hendP] at hcP; omega
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [patternHeight_def]
    exact Finset.sup_le fun i hi ↦ (hleft i hi).2 ▸ occHeight_le_patternHeight (hleft i hi).1
  · rw [patternHeight_def]
    exact Finset.sup_le fun j hj ↦ (hright j hj).2 ▸ occHeight_le_patternHeight (hright j hj).1
  · rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
    rw [hPlen] at hilen
    by_cases hleA : i + π.length ≤ A.toList.length
    · have hiA : i ∈ occIndices π A.toList := by
        rw [mem_occIndices]; refine ⟨hleA, ?_⟩
        rw [hcat, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp; omega)] at hitake
        exact hitake
      exact Or.inl ((hleft i hiA).2 ▸ occHeight_le_patternHeight hiA)
    · by_cases hgeA : A.toList.length ≤ i
      · set j := i - A.toList.length
        have hij : A.toList.length + j = i := by omega
        have hjB : j ∈ occIndices π B.toList := by
          rw [mem_occIndices]; refine ⟨by omega, ?_⟩
          rw [← hij, hcat, ← List.drop_drop, List.drop_left] at hitake
          exact hitake
        exact Or.inr (Or.inl (hij ▸ (hright j hjB).2 ▸ occHeight_le_patternHeight hjB))
      · refine Or.inr (Or.inr (occHeight_eq_patternAmplitude_of_exists_zero hi
          ⟨A.toList.length - i, by omega, ?_⟩))
        have hidx : i + (A.toList.length - i) = A.toList.length := by omega
        have hget : (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + (A.toList.length - i)]'(by
            simp [hPlen]; omega) =
            (SkewMotzkinStep.scanPoints (0, 0) A.toList)[A.toList.length]'(by simp) := by
          have h1 := SkewMotzkinStep.getElem_scanPoints_append_left (0, 0) A.toList B.toList
            (i := A.toList.length) le_rfl
          have hsc : SkewMotzkinStep.scanPoints (0, 0) P.toList =
              SkewMotzkinStep.scanPoints (0, 0) (A.toList ++ B.toList) :=
            congrArg (SkewMotzkinStep.scanPoints (0, 0)) hcat
          calc (SkewMotzkinStep.scanPoints (0, 0) P.toList)[i + (A.toList.length - i)]'(by
                  simp [hPlen]; omega)
              = (SkewMotzkinStep.scanPoints (0, 0) (A.toList ++ B.toList))[A.toList.length]'(by
                  simp) := by
                simp_rw [hsc, hidx]
            _ = _ := h1
        rw [hget, SkewMotzkinStep.getElem_scanPoints_length]; exact A.endPoint_snd

/-- If `π` occurs in `α`, then `(archUD α 0).patternHeight π = α.patternHeight π + 1`. -/
theorem patternHeight_archUD_zero_of_infix {α : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (h : π <:+: α.toList) :
    (archUD α 0).patternHeight π = α.patternHeight π + 1 :=
  (singleArch_patternHeight (toList_archUD α 0) π).1 h

/-- Ground-arch bound: if `π` occurs in `α`, then
`patternAmplitude π + 1 ≤ (archUD α 0).patternHeight π`. -/
theorem patternAmplitude_add_one_le_patternHeight_archUD_zero {α : SkewMotzkinPath}
    {π : List SkewMotzkinStep} (h : π <:+: α.toList) :
    patternAmplitude π + 1 ≤ (archUD α 0).patternHeight π := by
  rw [patternHeight_archUD_zero_of_infix h]
  exact Nat.add_le_add_right (patternAmplitude_le_patternHeight h) 1

/-- Ground-arch formula: if `π` does not occur in `α`, then `(archUD α 0).patternHeight π` equals
`patternAmplitude π` when `π` occurs in `archUD α 0`, and `0` otherwise. -/
theorem patternHeight_archUD_zero_of_not_infix {α : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (h : ¬ π <:+: α.toList) :
    (archUD α 0).patternHeight π =
      if π <:+: (archUD α 0).toList then patternAmplitude π else 0 :=
  (singleArch_patternHeight (toList_archUD α 0) π).2 h

/-- High-height decomposition for `U α D`: when `k ≥ max (patternAmplitude π + 1) 2`,
`(archUD α 0).patternHeight π = k ↔ α.patternHeight π = k - 1`. -/
theorem patternHeight_archUD_zero_eq_iff {α : SkewMotzkinPath} {π : List SkewMotzkinStep}
    {k : ℕ} (hk : max (patternAmplitude π + 1) 2 ≤ k) :
    (archUD α 0).patternHeight π = k ↔ α.patternHeight π = k - 1 := by
  have hk2 : 2 ≤ k := le_of_max_le_right hk
  have hkr : patternAmplitude π + 1 ≤ k := le_of_max_le_left hk
  rcases singleArch_patternHeight (toList_archUD α 0) π with ⟨h1, h2⟩
  by_cases hinf : π <:+: α.toList
  · rw [h1 hinf]; omega
  · rw [h2 hinf, patternHeight_eq_zero_of_not_infix hinf]
    split_ifs <;> omega

private lemma concat_patternHeight_eq_iff_max {P A B : SkewMotzkinPath}
    (hcat : P.toList = A.toList ++ B.toList) {π : List SkewMotzkinStep} {k : ℕ}
    (hkr : patternAmplitude π + 1 ≤ k) :
    P.patternHeight π = k ↔ max (A.patternHeight π) (B.patternHeight π) = k := by
  rcases concat_patternHeight hcat π with ⟨hA, hB, hall⟩
  constructor
  · intro heq
    refine le_antisymm (heq ▸ max_le hA hB) ?_
    have hinf : π <:+: P.toList := infix_of_one_le_patternHeight (by omega)
    rcases exists_mem_occIndices_eq_patternHeight hinf with ⟨i, hi, hval⟩
    rw [heq] at hval
    rcases hall i hi with h | h | h
    · exact (hval ▸ h).trans (le_max_left _ _)
    · exact (hval ▸ h).trans (le_max_right _ _)
    · omega
  · intro hmax
    refine le_antisymm ?_ (hmax ▸ max_le hA hB)
    rw [patternHeight_def]
    refine Finset.sup_le fun i hi ↦ ?_
    rcases hall i hi with h | h | h
    · exact h.trans ((le_max_left _ _).trans hmax.le)
    · exact h.trans ((le_max_right _ _).trans hmax.le)
    · omega

private lemma concat_patternHeight_ground {P A B : SkewMotzkinPath}
    (hcat : P.toList = A.toList ++ B.toList) {π : List SkewMotzkinStep}
    (hA : A.patternHeight π ≤ patternAmplitude π)
    (hB : B.patternHeight π ≤ patternAmplitude π) :
    P.patternHeight π = if π <:+: P.toList then patternAmplitude π else 0 := by
  rcases concat_patternHeight hcat π with ⟨_, _, hall⟩
  split_ifs with hinf
  · refine le_antisymm ?_ (patternAmplitude_le_patternHeight hinf)
    rw [patternHeight_def]
    refine Finset.sup_le fun i hi ↦ ?_
    rcases hall i hi with h | h | h <;> omega
  · exact patternHeight_eq_zero_of_not_infix hinf

/-- High-height decomposition for `U α D β`: when `k ≥ max (patternAmplitude π + 1) 2`,
`(archUD α β).patternHeight π = k ∧ β.patternHeight π ≤ (archUD α 0).patternHeight π` holds iff
`α.patternHeight π = k - 1 ∧ β.patternHeight π ≤ k`. -/
theorem patternHeight_archUD_eq_and_le_iff {α β : SkewMotzkinPath} {π : List SkewMotzkinStep}
    {k : ℕ} (hk : max (patternAmplitude π + 1) 2 ≤ k) :
    (archUD α β).patternHeight π = k ∧ β.patternHeight π ≤ (archUD α 0).patternHeight π ↔
      α.patternHeight π = k - 1 ∧ β.patternHeight π ≤ k := by
  have hcat : (archUD α β).toList = (archUD α 0).toList ++ β.toList := by simp
  rw [concat_patternHeight_eq_iff_max hcat (le_of_max_le_left hk),
    ← patternHeight_archUD_zero_eq_iff hk]
  constructor
  · rintro ⟨hm, hle⟩; rw [max_eq_left hle] at hm; exact ⟨hm, hm ▸ hle⟩
  · rintro ⟨h1, h2⟩; subst h1; exact ⟨max_eq_left h2, h2⟩

/-- High-height decomposition for `U α L`: when `k ≥ max (patternAmplitude π + 1) 2`,
`(archUL α hα).patternHeight π = k ↔ α.patternHeight π = k - 1`. -/
theorem patternHeight_archUL_eq_iff {α : SkewMotzkinPath} (hα : α ≠ 0)
    {π : List SkewMotzkinStep} {k : ℕ} (hk : max (patternAmplitude π + 1) 2 ≤ k) :
    (archUL α hα).patternHeight π = k ↔ α.patternHeight π = k - 1 := by
  have hk2 : 2 ≤ k := le_of_max_le_right hk
  have hkr : patternAmplitude π + 1 ≤ k := le_of_max_le_left hk
  rcases singleArch_patternHeight (toList_archUL α hα) π with ⟨h1, h2⟩
  by_cases hinf : π <:+: α.toList
  · rw [h1 hinf]; omega
  · rw [h2 hinf, patternHeight_eq_zero_of_not_infix hinf]
    split_ifs <;> omega

/-- When `2 ≤ k`, any path `α` with `α.patternHeight π = k - 1` is nonempty (`α ≠ 0`). -/
theorem ne_zero_of_patternHeight_eq_sub_one {α : SkewMotzkinPath} {π : List SkewMotzkinStep}
    {k : ℕ} (hk : 2 ≤ k) (h : α.patternHeight π = k - 1) : α ≠ 0 := by
  rintro rfl; rw [patternHeight_zero] at h; omega

/-- High-height decomposition for `U α L F γ`: if `γ.patternHeight π = 0` and
`k ≥ max (patternAmplitude π + 1) 2`, then
`(archULF α hα γ).patternHeight π = k ↔ α.patternHeight π = k - 1`. -/
theorem patternHeight_archULF_eq_iff {α : SkewMotzkinPath} (hα : α ≠ 0)
    {γ : SkewMotzkinPath} {π : List SkewMotzkinStep} {k : ℕ}
    (hγ : γ.patternHeight π = 0) (hk : max (patternAmplitude π + 1) 2 ≤ k) :
    (archULF α hα γ).patternHeight π = k ↔ α.patternHeight π = k - 1 := by
  have hkr : patternAmplitude π + 1 ≤ k := le_of_max_le_left hk
  have hcatF : (flatCons γ).toList = (flatCons 0).toList ++ γ.toList := rfl
  have hF_le : (flatCons γ).patternHeight π ≤ patternAmplitude π := by
    rw [concat_patternHeight_ground hcatF (by simp) (by omega)]
    split_ifs <;> omega
  have hcat : (archULF α hα γ).toList = (archUL α hα).toList ++ (flatCons γ).toList := by simp
  rw [concat_patternHeight_eq_iff_max hcat hkr, ← patternHeight_archUL_eq_iff hα hk]
  omega

/-- Ground-level decomposition for `U α D β`: if `π` avoids both `α` and `β`, then
`(archUD α β).patternHeight π` equals `patternAmplitude π` when `π` occurs in `archUD α β`, and
`0` otherwise. -/
theorem patternHeight_archUD_of_not_infix {α β : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (hα : ¬ π <:+: α.toList) (hβ : ¬ π <:+: β.toList) :
    (archUD α β).patternHeight π =
      if π <:+: (archUD α β).toList then patternAmplitude π else 0 := by
  have hcat : (archUD α β).toList = (archUD α 0).toList ++ β.toList := by simp
  refine concat_patternHeight_ground hcat ?_ ?_
  · rw [patternHeight_archUD_zero_of_not_infix hα]; split_ifs <;> omega
  · rw [patternHeight_eq_zero_of_not_infix hβ]; exact Nat.zero_le _

/-- Ground-level decomposition for `F γ`: if `π` avoids `γ`, then `(flatCons γ).patternHeight π`
equals `patternAmplitude π` when `π` occurs in `flatCons γ`, and `0` otherwise. -/
theorem patternHeight_flatCons_of_not_infix {γ : SkewMotzkinPath} {π : List SkewMotzkinStep}
    (hγ : ¬ π <:+: γ.toList) :
    (flatCons γ).patternHeight π =
      if π <:+: (flatCons γ).toList then patternAmplitude π else 0 := by
  have hcat : (flatCons γ).toList = (flatCons 0).toList ++ γ.toList := rfl
  refine concat_patternHeight_ground hcat (by simp) ?_
  rw [patternHeight_eq_zero_of_not_infix hγ]; exact Nat.zero_le _

end SkewMotzkinPath

/-! ### Reversed complement on step words and Motzkin paths -/

namespace SkewMotzkinStep

/-- Involutive step complement swapping `up` and `down` and fixing `flat` and `left`. -/
def complement : SkewMotzkinStep → SkewMotzkinStep
  | .up => .down
  | .down => .up
  | .flat => .flat
  | .left => .left

@[simp, grind =] theorem complement_up : complement .up = .down := rfl

@[simp, grind =] theorem complement_down : complement .down = .up := rfl

@[simp, grind =] theorem complement_flat : complement .flat = .flat := rfl

@[simp, grind =] theorem complement_left : complement .left = .left := rfl

@[simp, grind =] theorem complement_complement (s : SkewMotzkinStep) :
    s.complement.complement = s := by cases s <;> rfl

@[simp, grind =] theorem complement_eq_left_iff (s : SkewMotzkinStep) :
    s.complement = .left ↔ s = .left := by cases s <;> decide

@[simp, grind =] theorem complement_eq_flat_iff (s : SkewMotzkinStep) :
    s.complement = .flat ↔ s = .flat := by cases s <;> decide

@[simp, grind =] theorem complement_eq_up_iff (s : SkewMotzkinStep) :
    s.complement = .up ↔ s = .down := by cases s <;> decide

/-- Complementing any Motzkin step (`≠ .left`) negates its vertical displacement `dy`. -/
theorem dy_complement_of_ne_left {s : SkewMotzkinStep} (hs : s ≠ .left) :
    s.complement.dy = -s.dy := by cases s <;> [rfl; rfl; rfl; exact absurd rfl hs]

end SkewMotzkinStep

/-- Reversed complement $\mathcal{C}(w)$ of a step word `w`, reversing `w` and swapping
`up ↔ down`. -/
def reverseComplementWord (w : List SkewMotzkinStep) : List SkewMotzkinStep :=
  (w.map SkewMotzkinStep.complement).reverse

/-- Definitional unfolding of `reverseComplementWord`. -/
theorem reverseComplementWord_def (w : List SkewMotzkinStep) :
    reverseComplementWord w = (w.map SkewMotzkinStep.complement).reverse := rfl

@[simp, grind =] theorem reverseComplementWord_nil : reverseComplementWord [] = [] := rfl

@[simp, grind =] theorem reverseComplementWord_singleton (s : SkewMotzkinStep) :
    reverseComplementWord [s] = [s.complement] := rfl

@[simp, grind =] theorem reverseComplementWord_cons (s : SkewMotzkinStep)
    (w : List SkewMotzkinStep) :
    reverseComplementWord (s :: w) = reverseComplementWord w ++ [s.complement] := by
  simp [reverseComplementWord]

@[simp, grind =] theorem reverseComplementWord_append (u v : List SkewMotzkinStep) :
    reverseComplementWord (u ++ v) = reverseComplementWord v ++ reverseComplementWord u := by
  simp [reverseComplementWord]

@[simp, grind =] theorem length_reverseComplementWord (w : List SkewMotzkinStep) :
    (reverseComplementWord w).length = w.length := by simp [reverseComplementWord]

@[simp, grind =] theorem reverseComplementWord_reverseComplementWord (w : List SkewMotzkinStep) :
    reverseComplementWord (reverseComplementWord w) = w := by
  simp [reverseComplementWord, List.map_reverse, Function.comp_def]

@[simp, grind =] theorem mem_reverseComplementWord {s : SkewMotzkinStep}
    {w : List SkewMotzkinStep} :
    s ∈ reverseComplementWord w ↔ s.complement ∈ w := by
  simp only [reverseComplementWord, List.mem_reverse, List.mem_map]
  exact ⟨fun ⟨t, ht, heq⟩ ↦ by subst heq; simpa using ht,
    fun h ↦ ⟨s.complement, h, SkewMotzkinStep.complement_complement s⟩⟩

/-- Benchmark: $\mathcal{C}(UFDD) = UUFD$. -/
theorem reverseComplementWord_ufdd :
    reverseComplementWord [.up, .flat, .down, .down] = [.up, .up, .flat, .down] := rfl

theorem reverseComplementWord_infix_iff {π w : List SkewMotzkinStep} :
    reverseComplementWord π <:+: reverseComplementWord w ↔ π <:+: w := by
  have himp : ∀ u v : List SkewMotzkinStep,
      u <:+: v → reverseComplementWord u <:+: reverseComplementWord v := by
    rintro u v ⟨a, b, rfl⟩
    refine ⟨reverseComplementWord b, reverseComplementWord a, ?_⟩
    simp [List.append_assoc]
  exact ⟨fun h ↦ by
      simpa only [reverseComplementWord_reverseComplementWord] using himp _ _ h,
    himp π w⟩

private lemma endPoint_snd_reverseComplementWord {w : List SkewMotzkinStep}
    (hw : ∀ s ∈ w, s ≠ .left) (p₀ : ℤ × ℤ) :
    (SkewMotzkinStep.endPoint p₀ (reverseComplementWord w)).2 =
      p₀.2 - (SkewMotzkinStep.endPoint (0, 0) w).2 := by
  induction w generalizing p₀ with
  | nil => simp
  | cons s w ih =>
    have hs : s ≠ .left := hw s List.mem_cons_self
    have hw' : ∀ t ∈ w, t ≠ .left := fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)
    rw [reverseComplementWord_cons, SkewMotzkinStep.endPoint_append, SkewMotzkinStep.endPoint_cons,
      SkewMotzkinStep.endPoint_nil, ih hw' p₀, SkewMotzkinStep.dy_complement_of_ne_left hs]
    have hsh := SkewMotzkinStep.endPoint_add (0, 0) (s.dx, s.dy) w
    rw [SkewMotzkinStep.endPoint_cons]
    have hpt : ((0 : ℤ), (0 : ℤ)) + (s.dx, s.dy) = ((0, 0).1 + s.dx, (0, 0).2 + s.dy) := rfl
    rw [← hpt, hsh]; dsimp; omega

private lemma endPoint_take_reverseComplementWord_snd {w : List SkewMotzkinStep}
    (hw : ∀ s ∈ w, s ≠ .left) {t : ℕ} (ht : t ≤ w.length) :
    (SkewMotzkinStep.endPoint (0, 0) ((reverseComplementWord w).take t)).2 =
      (SkewMotzkinStep.endPoint (0, 0) (w.take (w.length - t))).2 -
        (SkewMotzkinStep.endPoint (0, 0) w).2 := by
  have hsplit : w = w.take (w.length - t) ++ w.drop (w.length - t) :=
    (List.take_append_drop _ _).symm
  have hrc : reverseComplementWord w =
      reverseComplementWord (w.drop (w.length - t)) ++
        reverseComplementWord (w.take (w.length - t)) := by
    conv_lhs => rw [hsplit, reverseComplementWord_append]
  have hlen : (reverseComplementWord (w.drop (w.length - t))).length = t := by simp; omega
  have htake : (reverseComplementWord w).take t =
      reverseComplementWord (w.drop (w.length - t)) := by
    rw [hrc, List.take_left' hlen]
  have hdrop_nl : ∀ s ∈ w.drop (w.length - t), s ≠ .left :=
    fun s hs ↦ hw s (List.mem_of_mem_drop hs)
  rw [htake, endPoint_snd_reverseComplementWord hdrop_nl (0, 0)]
  have hend_w : (SkewMotzkinStep.endPoint (0, 0) w).2 =
      (SkewMotzkinStep.endPoint (0, 0) (w.take (w.length - t))).2 +
        (SkewMotzkinStep.endPoint (0, 0) (w.drop (w.length - t))).2 := by
    conv_lhs => rw [hsplit, SkewMotzkinStep.endPoint_append]
    set p1 := SkewMotzkinStep.endPoint (0, 0) (w.take (w.length - t))
    have hp1 : p1 = (0, 0) + p1 := (zero_add p1).symm
    rw [hp1, SkewMotzkinStep.endPoint_add]; dsimp; omega
  omega

private lemma maxOrdinate_reverseComplementWord {w : List SkewMotzkinStep}
    (hw : ∀ s ∈ w, s ≠ .left) :
    SkewMotzkinStep.maxOrdinate 0 (reverseComplementWord w) =
      SkewMotzkinStep.maxOrdinate 0 w - (SkewMotzkinStep.endPoint (0, 0) w).2 := by
  refine le_antisymm ?_ ?_
  · refine SkewMotzkinStep.maxOrdinate_le_iff (p₀ := (0, 0)).mpr fun pt hpt ↦ ?_
    rcases List.mem_iff_getElem.mp hpt with ⟨t, ht, rfl⟩
    simp only [SkewMotzkinStep.length_scanPoints, length_reverseComplementWord] at ht
    rw [SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) _ (by simp; omega),
      endPoint_take_reverseComplementWord_snd hw (by omega)]
    have hmem : SkewMotzkinStep.endPoint (0, 0) (w.take (w.length - t)) ∈
        SkewMotzkinStep.scanPoints (0, 0) w := by
      rw [← SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) w (by omega)]
      exact List.getElem_mem _
    have hle := SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints hmem
    dsimp at hle; omega
  · rcases SkewMotzkinStep.exists_mem_scanPoints_snd_eq_maxOrdinate (0, 0) w with ⟨pt, hpt, heq⟩
    rcases List.mem_iff_getElem.mp hpt with ⟨j, hj, rfl⟩
    simp only [SkewMotzkinStep.length_scanPoints] at hj
    set t := w.length - j
    have htj : w.length - t = j := by omega
    have hmem : SkewMotzkinStep.endPoint (0, 0) ((reverseComplementWord w).take t) ∈
        SkewMotzkinStep.scanPoints (0, 0) (reverseComplementWord w) := by
      rw [← SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) _ (by simp; omega)]
      exact List.getElem_mem _
    have hle := SkewMotzkinStep.le_maxOrdinate_of_mem_scanPoints hmem
    rw [endPoint_take_reverseComplementWord_snd hw (by omega), htj,
      ← SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) w (by omega)] at hle
    dsimp at heq hle; omega

private lemma minOrdinate_reverseComplementWord {w : List SkewMotzkinStep}
    (hw : ∀ s ∈ w, s ≠ .left) :
    SkewMotzkinStep.minOrdinate 0 (reverseComplementWord w) =
      SkewMotzkinStep.minOrdinate 0 w - (SkewMotzkinStep.endPoint (0, 0) w).2 := by
  refine le_antisymm ?_ ?_
  · rcases SkewMotzkinStep.exists_mem_scanPoints_snd_eq_minOrdinate (0, 0) w with ⟨pt, hpt, heq⟩
    rcases List.mem_iff_getElem.mp hpt with ⟨j, hj, rfl⟩
    simp only [SkewMotzkinStep.length_scanPoints] at hj
    set t := w.length - j
    have htj : w.length - t = j := by omega
    have hmem : SkewMotzkinStep.endPoint (0, 0) ((reverseComplementWord w).take t) ∈
        SkewMotzkinStep.scanPoints (0, 0) (reverseComplementWord w) := by
      rw [← SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) _ (by simp; omega)]
      exact List.getElem_mem _
    have hle := SkewMotzkinStep.minOrdinate_le_of_mem_scanPoints hmem
    rw [endPoint_take_reverseComplementWord_snd hw (by omega), htj,
      ← SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) w (by omega)] at hle
    dsimp at heq hle; omega
  · refine SkewMotzkinStep.le_minOrdinate_iff (p₀ := (0, 0)).mpr fun pt hpt ↦ ?_
    rcases List.mem_iff_getElem.mp hpt with ⟨t, ht, rfl⟩
    simp only [SkewMotzkinStep.length_scanPoints, length_reverseComplementWord] at ht
    rw [SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) _ (by simp; omega),
      endPoint_take_reverseComplementWord_snd hw (by omega)]
    have hmem : SkewMotzkinStep.endPoint (0, 0) (w.take (w.length - t)) ∈
        SkewMotzkinStep.scanPoints (0, 0) w := by
      rw [← SkewMotzkinStep.getElem_scanPoints_eq_endPoint_take (0, 0) w (by omega)]
      exact List.getElem_mem _
    have hle := SkewMotzkinStep.minOrdinate_le_of_mem_scanPoints hmem
    dsimp at hle; omega

/-- Pattern amplitude is preserved by `reverseComplementWord` on every `L`-free pattern `π`. -/
theorem patternAmplitude_reverseComplementWord {π : List SkewMotzkinStep}
    (hπ : ∀ s ∈ π, s ≠ .left) :
    patternAmplitude (reverseComplementWord π) = patternAmplitude π := by
  have h1 := coe_patternAmplitude (reverseComplementWord π)
  have h2 := coe_patternAmplitude π
  rw [maxOrdinate_reverseComplementWord hπ, minOrdinate_reverseComplementWord hπ] at h1
  omega

namespace SkewMotzkinPath

/-- Closure of Motzkin words under `reverseComplementWord`. -/
theorem isSkewMotzkinWord_reverseComplement {P : SkewMotzkinPath} (hP : P.IsMotzkin) :
    IsSkewMotzkinWord (reverseComplementWord P.toList) := by
  rw [isSkewMotzkinWord_iff_snd_nonneg]
  have hnl : ∀ s ∈ reverseComplementWord P.toList, s ≠ .left := by
    intro s hs; rw [mem_reverseComplementWord] at hs
    intro hl; subst hl; exact hP .left hs rfl
  refine ⟨fun pt hpt ↦ ?_, ?_, ?_⟩
  · have hmin := SkewMotzkinStep.minOrdinate_le_of_mem_scanPoints hpt
    have hrc := minOrdinate_reverseComplementWord hP
    rw [P.endPoint_snd, sub_zero] at hrc
    have h0 : 0 ≤ SkewMotzkinStep.minOrdinate 0 P.toList :=
      SkewMotzkinStep.le_minOrdinate_iff.mpr fun q hq ↦ P.snd_nonneg_of_mem_scanPoints hq
    dsimp at hmin; omega
  · rw [endPoint_snd_reverseComplementWord hP (0, 0), P.endPoint_snd]; rfl
  · rw [SkewMotzkinStep.leftSegments_eq_empty_of_forall_ne_left _ hnl]
    exact Finset.disjoint_empty_right _

/-- Reversed complement $\mathcal{C}(P)$ of a Motzkin path $P \in \mathcal{M}$. -/
def reverseComplement (P : SkewMotzkinPath) (hP : P.IsMotzkin) : SkewMotzkinPath :=
  ⟨reverseComplementWord P.toList, isSkewMotzkinWord_reverseComplement hP⟩

@[simp, grind =] theorem toList_reverseComplement (P : SkewMotzkinPath) (hP : P.IsMotzkin) :
    (P.reverseComplement hP).toList = reverseComplementWord P.toList := rfl

/-- `reverseComplement` preserves `IsMotzkin`. -/
theorem isMotzkin_reverseComplement (P : SkewMotzkinPath) (hP : P.IsMotzkin) :
    (P.reverseComplement hP).IsMotzkin := by
  intro s hs; rw [toList_reverseComplement, mem_reverseComplementWord] at hs
  intro hl; subst hl; exact hP .left hs rfl

@[simp, grind =] theorem length_reverseComplement (P : SkewMotzkinPath) (hP : P.IsMotzkin) :
    (P.reverseComplement hP).length = P.length := by simp [length_def]

@[simp, grind =] theorem semilength_reverseComplement (P : SkewMotzkinPath) (hP : P.IsMotzkin) :
    (P.reverseComplement hP).semilength = P.semilength := by
  simp only [semilength_def, toList_reverseComplement, reverseComplementWord, List.count_reverse]
  have hcomp_inj : Function.Injective SkewMotzkinStep.complement := fun a b h ↦ by
    simpa using congrArg SkewMotzkinStep.complement h
  have hcnt : (P.toList.map SkewMotzkinStep.complement).count .up = P.toList.count .down := by
    rw [← SkewMotzkinStep.complement_down, List.count_map_of_injective _ _ hcomp_inj]
  have hbal := P.count_up_eq_count_down_add_count_left
  have hl0 : P.toList.count .left = 0 := List.count_eq_zero.mpr fun hm ↦ hP .left hm rfl
  omega

/-- `reverseComplement` is an involution on Motzkin paths. -/
@[simp, grind =] theorem reverseComplement_reverseComplement (P : SkewMotzkinPath)
    (hP : P.IsMotzkin) :
    (P.reverseComplement hP).reverseComplement (P.isMotzkin_reverseComplement hP) = P := by
  ext1; simp

/-- `reverseComplement` preserves `IsDyck` on Motzkin paths. -/
@[simp, grind =] theorem isDyck_reverseComplement (P : SkewMotzkinPath) (hP : P.IsMotzkin) :
    (P.reverseComplement hP).IsDyck ↔ P.IsDyck := by
  simp only [isDyck_iff_isMotzkin_and_isSkewDyck, isMotzkin_reverseComplement P hP, hP, true_and,
    isSkewDyck_iff, toList_reverseComplement, mem_reverseComplementWord]
  exact ⟨fun h s hs hsf ↦ h .flat (by simpa [hsf] using hs) rfl,
    fun h s hs hsf ↦ h .flat (by simpa [hsf] using hs) rfl⟩

/-- Compatibility of `reverseComplement` with a single Motzkin arch `U α D`:
$\mathcal{C}(U \alpha D) = U \mathcal{C}(\alpha) D$. -/
theorem reverseComplement_archUD_zero (α : SkewMotzkinPath) (hα : α.IsMotzkin) :
    (archUD α 0).reverseComplement ((isMotzkin_archUD α 0).mpr ⟨hα, isMotzkin_zero⟩) =
      archUD (α.reverseComplement hα) 0 := by
  ext1; simp

/-- Occurrence symmetry under `reverseComplement`: `reverseComplementWord π` occurs in
`P.reverseComplement hP` iff `π` occurs in `P`. -/
theorem infix_reverseComplement_iff {P : SkewMotzkinPath} (hP : P.IsMotzkin)
    {π : List SkewMotzkinStep} :
    reverseComplementWord π <:+: (P.reverseComplement hP).toList ↔ π <:+: P.toList :=
  reverseComplementWord_infix_iff

private lemma patternHeight_le_reverseComplement {P : SkewMotzkinPath} (hP : P.IsMotzkin)
    {π : List SkewMotzkinStep} (hπ : ∀ s ∈ π, s ≠ .left) :
    P.patternHeight π ≤ (P.reverseComplement hP).patternHeight (reverseComplementWord π) := by
  rw [patternHeight_def]
  refine Finset.sup_le fun i hi ↦ ?_
  rcases mem_occIndices.mp hi with ⟨hilen, hitake⟩
  set j := P.toList.length - (i + π.length)
  have hsplit : P.toList = P.toList.take i ++ (π ++ (P.toList.drop i).drop π.length) := by
    conv_lhs =>
      rw [← List.take_append_drop i P.toList,
        ← List.take_append_drop π.length (P.toList.drop i), hitake]
  have hrc_eq : (P.reverseComplement hP).toList =
      reverseComplementWord ((P.toList.drop i).drop π.length) ++
        (reverseComplementWord π ++ reverseComplementWord (P.toList.take i)) := by
    rw [toList_reverseComplement]
    conv_lhs => rw [hsplit]
    simp [List.append_assoc]
  have hlen_pref : (reverseComplementWord ((P.toList.drop i).drop π.length)).length = j := by
    simp; omega
  have hj_occ : j ∈ occIndices (reverseComplementWord π) (P.reverseComplement hP).toList := by
    rw [mem_occIndices]
    refine ⟨by simp; omega, ?_⟩
    rw [hrc_eq, ← hlen_pref, List.drop_left,
      show (reverseComplementWord π).length = (reverseComplementWord π).length from rfl,
      List.take_left]
  refine le_trans ?_ (occHeight_le_patternHeight hj_occ)
  have hc1 := P.coe_occHeight π i
  have hc2 := (P.reverseComplement hP).coe_occHeight (reverseComplementWord π) j
  rw [hitake] at hc1
  rw [(mem_occIndices.mp hj_occ).2] at hc2
  have h01 : (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 =
      0 + (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 := (zero_add _).symm
  have h02 : (SkewMotzkinStep.endPoint (0, 0) ((P.reverseComplement hP).toList.take j)).2 =
      0 + (SkewMotzkinStep.endPoint (0, 0) ((P.reverseComplement hP).toList.take j)).2 :=
    (zero_add _).symm
  rw [h01, SkewMotzkinStep.maxOrdinate_add] at hc1
  rw [h02, SkewMotzkinStep.maxOrdinate_add, maxOrdinate_reverseComplementWord hπ,
    toList_reverseComplement, endPoint_take_reverseComplementWord_snd hP (by omega),
    P.endPoint_snd, sub_zero, show P.toList.length - j = i + π.length by omega] at hc2
  have htake_sum : P.toList.take (i + π.length) = P.toList.take i ++ π := by
    conv_lhs => rw [hsplit]
    have hlen_i : (P.toList.take i).length = i := List.length_take_of_le (by omega)
    rw [List.take_append, hlen_i, show i + π.length - i = π.length by omega]
    simp [hlen_i]
  have hend_sum : (SkewMotzkinStep.endPoint (0, 0) (P.toList.take (i + π.length))).2 =
      (SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)).2 +
        (SkewMotzkinStep.endPoint (0, 0) π).2 := by
    rw [htake_sum, SkewMotzkinStep.endPoint_append]
    set pi := SkewMotzkinStep.endPoint (0, 0) (P.toList.take i)
    have hpi : pi = (0, 0) + pi := (zero_add pi).symm
    conv_lhs => rw [hpi, SkewMotzkinStep.endPoint_add]
    dsimp; omega
  rw [hend_sum] at hc2
  omega

/-- Reversed-complement invariance of pattern height on Motzkin paths (Baril–Kirgizov 2021):
for every Motzkin path $P \in \mathcal{M}$ and every `L`-free pattern $\pi \in \{U, D, F\}^*$,
$h_{\mathcal{C}(\pi)}(\mathcal{C}(P)) = h_\pi(P)$. -/
theorem patternHeight_reverseComplement {P : SkewMotzkinPath} (hP : P.IsMotzkin)
    {π : List SkewMotzkinStep} (hπ : ∀ s ∈ π, s ≠ .left) :
    (P.reverseComplement hP).patternHeight (reverseComplementWord π) = P.patternHeight π := by
  refine le_antisymm ?_ (patternHeight_le_reverseComplement hP hπ)
  have hrcπ : ∀ s ∈ reverseComplementWord π, s ≠ .left := by
    intro s hs; rw [mem_reverseComplementWord] at hs
    intro hl; subst hl; exact hπ .left hs rfl
  have h := patternHeight_le_reverseComplement (P.isMotzkin_reverseComplement hP) hrcπ
  simpa only [reverseComplement_reverseComplement, reverseComplementWord_reverseComplementWord]
    using h

end SkewMotzkinPath

end Combinatorics

