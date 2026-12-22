module

public import PaperLib.Combinatorics.LatticePath.ExcursionArea
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Motzkin, Dyck, and Schröder Lattice Paths and Labelled Path Fibers

This module develops the foundational combinatorics of Motzkin, Dyck, Schröder, and $0$-Schröder
lattice paths in the first quadrant $\mathbb{N} \times \mathbb{N}$, together with height-indexed
step-label fibers following Flajolet (1980), *Discrete Math.* 32, 125--161, and Viennot (1983),
*Une théorie combinatoire des polynômes orthogonaux*:

1. **Step alphabets and lattice paths**:
   `PaperLib.WeightedLatticePath.MotzkinStep`, `PaperLib.WeightedLatticePath.DyckStep`,
   `PaperLib.WeightedLatticePath.SchroderStep`, `PaperLib.WeightedLatticePath.MotzkinPath`,
   `PaperLib.WeightedLatticePath.DyckPath` (embedding and level-free subtype equivalence into
   `MotzkinPath (2 * n)`), `PaperLib.WeightedLatticePath.SchroderPath`, and
   `PaperLib.WeightedLatticePath.ZeroSchroderPath`, together with canonical equivalences to
   `Combinatorics.MotzkinStep`, `Combinatorics.MotzkinPath`, `Combinatorics.DyckPath`,
   `Combinatorics.MotzkinStepSeq`, `Combinatorics.DyckStepSeq`, and Mathlib's `DyckStep` /
   `DyckWord`.
2. **Parity invariant**:
   `PaperLib.WeightedLatticePath.SchroderPath.abscissaBefore_mod_two_eq_heightBefore_mod_two` and
   its corollary `PaperLib.WeightedLatticePath.SchroderPath.even_abscissaBefore_of_isZeroSchroder`
   for long level steps of $0$-Schröder paths.
3. **Labelled lattice paths**:
   `PaperLib.WeightedLatticePath.LabelledMotzkinPath`,
   `PaperLib.WeightedLatticePath.LabelledDyckPath`,
   `PaperLib.WeightedLatticePath.LabelledSchroderPath`, and
   `PaperLib.WeightedLatticePath.LabelledZeroSchroderPath`, equipped with finite-type and
   decidable-equality instances across arbitrary universe levels.

## Main definitions

- `PaperLib.WeightedLatticePath.MotzkinStep`, `PaperLib.WeightedLatticePath.DyckStep`,
  `PaperLib.WeightedLatticePath.SchroderStep`
- `PaperLib.WeightedLatticePath.MotzkinStep.equivCombinatorics`,
  `PaperLib.WeightedLatticePath.DyckStep.equivMathlib`
- `PaperLib.WeightedLatticePath.MotzkinPath`, `PaperLib.WeightedLatticePath.DyckPath`,
  `PaperLib.WeightedLatticePath.SchroderPath`, `PaperLib.WeightedLatticePath.ZeroSchroderPath`
- `PaperLib.WeightedLatticePath.MotzkinPath.equivCombinatorics`,
  `PaperLib.WeightedLatticePath.MotzkinPath.equivStepSeq`,
  `PaperLib.WeightedLatticePath.DyckPath.equivCombinatorics`,
  `PaperLib.WeightedLatticePath.DyckPath.equivStepSeq`,
  `PaperLib.WeightedLatticePath.DyckPath.equivDyckWord`
- `PaperLib.WeightedLatticePath.DyckPath.toMotzkinPath`,
  `PaperLib.WeightedLatticePath.DyckPath.motzkinSubtypeEquiv`
- `PaperLib.WeightedLatticePath.LabelledMotzkinPath`,
  `PaperLib.WeightedLatticePath.LabelledDyckPath`,
  `PaperLib.WeightedLatticePath.LabelledSchroderPath`,
  `PaperLib.WeightedLatticePath.LabelledZeroSchroderPath`

## Main results

- `PaperLib.WeightedLatticePath.SchroderPath.abscissaBefore_mod_two_eq_heightBefore_mod_two`,
  `PaperLib.WeightedLatticePath.SchroderPath.even_abscissaBefore_iff_even_heightBefore`,
  `PaperLib.WeightedLatticePath.SchroderPath.even_abscissaBefore_of_isZeroSchroder`

## References

- P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Math. **32** (1980),
  125--161, DOI: 10.1016/0012-365X(80)90050-3.
- J. Françon and G. Viennot, *Permutations selon leurs pics, creux, doubles montées et double
  descentes, nombres d'Euler et nombres de Genocchi*, Discrete Math. **28** (1979), 21--35,
  DOI: 10.1016/0012-365X(79)90182-1.
- I. Gessel and G. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv. Math.
  **58** (1985), 300--321, DOI: 10.1016/0001-8708(85)90121-5.
- G. Viennot, *Une théorie combinatoire des polynômes orthogonaux*, Notes de conférences,
  Université du Québec à Montréal, 1983.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  DOI: 10.1017/CBO9780511609589.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  DOI: 10.1017/CBO9780511801655.
* Bishal Deb, *Cyclic sieving phenomena via combinatorics of continued fractions*,
  arXiv:2508.13709 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.WeightedLatticePath

universe u₁ u₂ u₃

/-! ### 1. Step alphabets -/

/-- The Motzkin step alphabet: rise `(1, 1)`, fall `(1, -1)`, and level `(1, 0)`. -/
inductive MotzkinStep : Type
  /-- Upward diagonal step `(1, 1)`. -/
  | rise
  /-- Downward diagonal step `(1, -1)`. -/
  | fall
  /-- Horizontal unit step `(1, 0)`. -/
  | level
  deriving DecidableEq, Repr, Inhabited

/-- `Fintype` instance for `MotzkinStep`. -/
instance instFintypeMotzkinStep : Fintype MotzkinStep where
  elems := {.rise, .fall, .level}
  complete s := by cases s <;> simp

/-- Canonical equivalence between `MotzkinStep` and `Combinatorics.MotzkinStep`. -/
@[expose]
def MotzkinStep.equivCombinatorics : MotzkinStep ≃ Combinatorics.MotzkinStep where
  toFun
    | .rise => .up
    | .fall => .down
    | .level => .level
  invFun
    | .up => .rise
    | .down => .fall
    | .level => .level
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

@[simp] theorem MotzkinStep.equivCombinatorics_rise :
    MotzkinStep.rise.equivCombinatorics = .up := rfl

@[simp] theorem MotzkinStep.equivCombinatorics_fall :
    MotzkinStep.fall.equivCombinatorics = .down := rfl

@[simp] theorem MotzkinStep.equivCombinatorics_level :
    MotzkinStep.level.equivCombinatorics = .level := rfl

@[simp] theorem MotzkinStep.equivCombinatorics_symm_up :
    MotzkinStep.equivCombinatorics.symm .up = .rise := rfl

@[simp] theorem MotzkinStep.equivCombinatorics_symm_down :
    MotzkinStep.equivCombinatorics.symm .down = .fall := rfl

@[simp] theorem MotzkinStep.equivCombinatorics_symm_level :
    MotzkinStep.equivCombinatorics.symm .level = .level := rfl

/-- The Dyck step alphabet: rise `(1, 1)` and fall `(1, -1)`. -/
inductive DyckStep : Type
  /-- Upward diagonal step `(1, 1)`. -/
  | rise
  /-- Downward diagonal step `(1, -1)`. -/
  | fall
  deriving DecidableEq, Repr, Inhabited

/-- `Fintype` instance for `DyckStep`. -/
instance instFintypeDyckStep : Fintype DyckStep where
  elems := {.rise, .fall}
  complete s := by cases s <;> simp

/-- Canonical equivalence between `DyckStep` and Mathlib's `_root_.DyckStep`. -/
@[expose]
def DyckStep.equivMathlib : DyckStep ≃ _root_.DyckStep where
  toFun
    | .rise => .U
    | .fall => .D
  invFun
    | .U => .rise
    | .D => .fall
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

@[simp] theorem DyckStep.equivMathlib_rise :
    DyckStep.rise.equivMathlib = .U := rfl

@[simp] theorem DyckStep.equivMathlib_fall :
    DyckStep.fall.equivMathlib = .D := rfl

@[simp] theorem DyckStep.equivMathlib_symm_U :
    DyckStep.equivMathlib.symm .U = .rise := rfl

@[simp] theorem DyckStep.equivMathlib_symm_D :
    DyckStep.equivMathlib.symm .D = .fall := rfl

/-- Natural embedding of a `DyckStep` into `MotzkinStep`. -/
@[expose]
def DyckStep.toMotzkinStep : DyckStep → MotzkinStep
  | .rise => .rise | .fall => .fall

@[simp] theorem DyckStep.toMotzkinStep_rise : DyckStep.rise.toMotzkinStep = .rise := rfl

@[simp] theorem DyckStep.toMotzkinStep_fall : DyckStep.fall.toMotzkinStep = .fall := rfl

/-- Coercion from `DyckStep` to `MotzkinStep`. -/
instance instCoeDyckStepMotzkinStep : Coe DyckStep MotzkinStep := ⟨DyckStep.toMotzkinStep⟩

/-- Injectivity of `DyckStep.toMotzkinStep`. -/
theorem DyckStep.toMotzkinStep_injective : Function.Injective DyckStep.toMotzkinStep := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Bundled embedding `DyckStep ↪ MotzkinStep`. -/
@[expose]
def DyckStep.toMotzkinStepEmbedding : DyckStep ↪ MotzkinStep :=
  ⟨DyckStep.toMotzkinStep, DyckStep.toMotzkinStep_injective⟩

@[simp] theorem DyckStep.toMotzkinStepEmbedding_apply (s : DyckStep) :
    DyckStep.toMotzkinStepEmbedding s = s.toMotzkinStep := rfl

/-- The Schröder step alphabet: rise `(1, 1)`, fall `(1, -1)`, and long level `(2, 0)`. -/
inductive SchroderStep : Type
  /-- Upward diagonal step `(1, 1)`. -/
  | rise
  /-- Downward diagonal step `(1, -1)`. -/
  | fall
  /-- Horizontal double step `(2, 0)`. -/
  | longLevel
  deriving DecidableEq, Repr, Inhabited

/-- `Fintype` instance for `SchroderStep`. -/
instance instFintypeSchroderStep : Fintype SchroderStep where
  elems := {.rise, .fall, .longLevel}
  complete s := by cases s <;> simp

/-- Horizontal displacement `Δx` of a `SchroderStep` (`1, 1, 2`). -/
@[expose]
def SchroderStep.horizLen : SchroderStep → ℕ
  | .rise => 1 | .fall => 1 | .longLevel => 2

@[simp] theorem SchroderStep.horizLen_rise : SchroderStep.rise.horizLen = 1 := rfl

@[simp] theorem SchroderStep.horizLen_fall : SchroderStep.fall.horizLen = 1 := rfl

@[simp] theorem SchroderStep.horizLen_longLevel : SchroderStep.longLevel.horizLen = 2 := rfl

/-- Every `SchroderStep` has positive horizontal length. -/
theorem SchroderStep.horizLen_pos (s : SchroderStep) : 0 < s.horizLen := by cases s <;> decide

/-- Height after taking a `SchroderStep` from height `h`. -/
@[expose]
def SchroderStep.nextHeight (h : ℕ) : SchroderStep → ℕ
  | .rise => h + 1 | .fall => h - 1 | .longLevel => h

@[simp] theorem SchroderStep.nextHeight_rise (h : ℕ) :
    SchroderStep.rise.nextHeight h = h + 1 := rfl

@[simp] theorem SchroderStep.nextHeight_fall (h : ℕ) :
    SchroderStep.fall.nextHeight h = h - 1 := rfl

@[simp] theorem SchroderStep.nextHeight_longLevel (h : ℕ) :
    SchroderStep.longLevel.nextHeight h = h := rfl

/-- Executes a list of `SchroderStep`s from height `h`, returning `none` if a fall occurs at
height `0`. -/
@[expose]
def SchroderStep.runSteps : ℕ → List SchroderStep → Option ℕ
  | h, [] => some h
  | h, .rise :: t => runSteps (h + 1) t
  | 0, .fall :: _ => none
  | h + 1, .fall :: t => runSteps h t
  | h, .longLevel :: t => runSteps h t

@[simp] theorem SchroderStep.runSteps_nil (h : ℕ) : SchroderStep.runSteps h [] = some h := rfl

@[simp] theorem SchroderStep.runSteps_rise (h : ℕ) (t : List SchroderStep) :
    SchroderStep.runSteps h (.rise :: t) = SchroderStep.runSteps (h + 1) t := rfl

@[simp] theorem SchroderStep.runSteps_fall_zero (t : List SchroderStep) :
    SchroderStep.runSteps 0 (.fall :: t) = none := rfl

@[simp] theorem SchroderStep.runSteps_fall_succ (h : ℕ) (t : List SchroderStep) :
    SchroderStep.runSteps (h + 1) (.fall :: t) = SchroderStep.runSteps h t := rfl

@[simp] theorem SchroderStep.runSteps_longLevel (h : ℕ) (t : List SchroderStep) :
    SchroderStep.runSteps h (.longLevel :: t) = SchroderStep.runSteps h t := rfl

/-- Composition of `SchroderStep.runSteps` along list concatenation. -/
theorem SchroderStep.runSteps_append (h : ℕ) (p q : List SchroderStep) :
    SchroderStep.runSteps h (p ++ q) =
      (SchroderStep.runSteps h p).bind (SchroderStep.runSteps · q) := by
  induction p generalizing h with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | rise => exact ih (h + 1)
    | fall => cases h with | zero => rfl | succ h => exact ih h
    | longLevel => exact ih h

/-- If `p ++ q` executes validly from height `h`, so does the prefix `p`. -/
theorem SchroderStep.runSteps_of_append {h : ℕ} {p q : List SchroderStep} {h'' : ℕ}
    (hpq : SchroderStep.runSteps h (p ++ q) = some h'') :
    ∃ h', SchroderStep.runSteps h p = some h' := by
  rw [runSteps_append] at hpq
  cases hp : runSteps h p with
  | none => simp [hp] at hpq
  | some h' => exact ⟨h', rfl⟩

/-- Shifting a valid `SchroderStep` execution upward by height `d`. -/
theorem SchroderStep.runSteps_add (h d : ℕ) (p : List SchroderStep) {h' : ℕ}
    (hp : SchroderStep.runSteps h p = some h') :
    SchroderStep.runSteps (h + d) p = some (h' + d) := by
  induction p generalizing h with
  | nil =>
    simp only [runSteps_nil, Option.some.injEq] at hp
    simp [hp]
  | cons s t ih =>
    cases s with
    | rise =>
      simp only [runSteps_rise] at hp ⊢
      rw [show h + d + 1 = (h + 1) + d by omega]
      exact ih (h + 1) hp
    | fall =>
      cases h with
      | zero => simp at hp
      | succ h =>
        simp only [runSteps_fall_succ] at hp
        rw [show h + 1 + d = (h + d) + 1 by omega, runSteps_fall_succ]
        exact ih h hp
    | longLevel =>
      simp only [runSteps_longLevel] at hp ⊢
      exact ih h hp

/-- Shifting a `SchroderStep` execution downward by `d` when all intermediate heights stay `≥ d`. -/
theorem SchroderStep.runSteps_add_cancel {h d : ℕ} {p : List SchroderStep} {h' : ℕ}
    (hmin : ∀ i, i < p.length → ∀ k, SchroderStep.runSteps (h + d) (p.take i) = some k → d ≤ k)
    (hp : SchroderStep.runSteps (h + d) p = some (h' + d)) :
    SchroderStep.runSteps h p = some h' := by
  induction p generalizing h with
  | nil =>
    simp only [runSteps_nil, Option.some.injEq] at hp
    simp only [runSteps_nil, Option.some.injEq]
    omega
  | cons s t ih =>
    cases s with
    | rise =>
      simp only [runSteps_rise] at hp ⊢
      rw [show h + d + 1 = (h + 1) + d by omega] at hp
      refine ih (fun i hi k hk ↦ ?_) hp
      have hk' := hmin (i + 1) (by simp; omega) k
      simp only [List.take_succ_cons, runSteps_rise] at hk'
      rw [show h + 1 + d = h + d + 1 by omega] at hk
      exact hk' hk
    | longLevel =>
      simp only [runSteps_longLevel] at hp ⊢
      refine ih (fun i hi k hk ↦ ?_) hp
      have hk' := hmin (i + 1) (by simp; omega) k
      simp only [List.take_succ_cons, runSteps_longLevel] at hk'
      exact hk' hk
    | fall =>
      cases h with
      | zero =>
        cases d with
        | zero => simp at hp
        | succ d' =>
          cases t with
          | nil =>
            simp only [Nat.zero_add, runSteps_fall_succ, runSteps_nil, Option.some.injEq] at hp
            omega
          | cons _ _ =>
            have : d' + 1 ≤ d' := hmin 1 (by simp) d' (by simp)
            omega
      | succ h =>
        rw [show h + 1 + d = (h + d) + 1 by omega, runSteps_fall_succ] at hp
        simp only [runSteps_fall_succ]
        refine ih (fun i hi k hk ↦ ?_) hp
        have hk' := hmin (i + 1) (by simp; omega) k
        simp only [List.take_succ_cons, show h + 1 + d = (h + d) + 1 by omega,
          runSteps_fall_succ] at hk'
        exact hk' hk

/-- Parity relation for `SchroderStep.runSteps`: total horizontal displacement plus initial height
has the same parity as final height. -/
theorem SchroderStep.horizLen_mod_two_eq_height_mod_two :
    ∀ (p : List SchroderStep) {h₀ h₁ : ℕ},
      SchroderStep.runSteps h₀ p = some h₁ →
        ((p.map SchroderStep.horizLen).sum + h₀) % 2 = h₁ % 2
  | [], h₀, h₁, hp => by
    simp only [SchroderStep.runSteps_nil, Option.some.injEq] at hp
    simp [hp]
  | .rise :: t, h₀, h₁, hp => by
    have ih := SchroderStep.horizLen_mod_two_eq_height_mod_two t hp
    simp only [List.map_cons, SchroderStep.horizLen_rise, List.sum_cons]
    omega
  | .fall :: _, 0, _, hp => by simp at hp
  | .fall :: t, h₀ + 1, h₁, hp => by
    have ih := SchroderStep.horizLen_mod_two_eq_height_mod_two t hp
    simp only [List.map_cons, SchroderStep.horizLen_fall, List.sum_cons]
    omega
  | .longLevel :: t, h₀, h₁, hp => by
    have ih := SchroderStep.horizLen_mod_two_eq_height_mod_two t hp
    simp only [List.map_cons, SchroderStep.horizLen_longLevel, List.sum_cons]
    omega

/-! ### 2. Motzkin, Dyck, Schröder, and 0-Schröder lattice paths -/

/-- A Motzkin path of length `n`: a height profile `h : {0, ..., n} → ℕ` with `h(0) = h(n) = 0`
and unit steps in `{+1, -1, 0}`. -/
@[ext]
structure MotzkinPath (n : ℕ) : Type where
  /-- Height at abscissa `i ∈ {0, ..., n}`. -/
  height : Fin (n + 1) → ℕ
  /-- Initial height `h(0) = 0`. -/
  height_zero : height 0 = 0
  /-- Terminal height `h(n) = 0`. -/
  height_last : height (Fin.last n) = 0
  /-- Each step changes height by `+1`, `-1`, or `0`. -/
  step_valid : ∀ i : Fin n,
    height i.succ = height i.castSucc + 1 ∨
    height i.succ + 1 = height i.castSucc ∨
    height i.succ = height i.castSucc
  deriving DecidableEq

namespace MotzkinPath

/-- Height immediately before step `i`. -/
@[expose]
def heightBefore {n : ℕ} (ω : MotzkinPath n) (i : Fin n) : ℕ := ω.height i.castSucc

/-- Definitional expansion of `MotzkinPath.heightBefore`. -/
theorem heightBefore_def {n : ℕ} (ω : MotzkinPath n) (i : Fin n) :
    ω.heightBefore i = ω.height i.castSucc := rfl

/-- The `i`-th step of a Motzkin path `ω`. -/
@[expose]
def step {n : ℕ} (ω : MotzkinPath n) (i : Fin n) : MotzkinStep :=
  if ω.height i.succ = ω.height i.castSucc + 1 then .rise
  else if ω.height i.succ + 1 = ω.height i.castSucc then .fall
  else .level

/-- Definitional expansion of `MotzkinPath.step`. -/
theorem step_def {n : ℕ} (ω : MotzkinPath n) (i : Fin n) :
    ω.step i =
      if ω.height i.succ = ω.height i.castSucc + 1 then .rise
      else if ω.height i.succ + 1 = ω.height i.castSucc then .fall
      else .level := rfl

@[simp] theorem step_eq_rise_iff {n : ℕ} (ω : MotzkinPath n) (i : Fin n) :
    ω.step i = .rise ↔ ω.height i.succ = ω.height i.castSucc + 1 := by
  rw [step_def]
  split_ifs with h1 h2 <;> simp [h1]

@[simp] theorem step_eq_fall_iff {n : ℕ} (ω : MotzkinPath n) (i : Fin n) :
    ω.step i = .fall ↔ ω.height i.succ + 1 = ω.height i.castSucc := by
  rw [step_def]
  split_ifs with h1 h2
  · have hne : ω.height i.succ + 1 ≠ ω.height i.castSucc := by omega
    simp [hne]
  · simp [h2]
  · simp [h2]

@[simp] theorem step_eq_level_iff {n : ℕ} (ω : MotzkinPath n) (i : Fin n) :
    ω.step i = .level ↔ ω.height i.succ = ω.height i.castSucc := by
  rw [step_def]
  rcases ω.step_valid i with h | h | h
  · simp [h]
  · have h1 : ω.height i.succ ≠ ω.height i.castSucc + 1 := by omega
    have h2 : ω.height i.succ ≠ ω.height i.castSucc := by omega
    simp [h1, h2]
    omega
  · simp [h]

/-- Height increment on a rise step. -/
theorem height_succ_of_step_rise {n : ℕ} {ω : MotzkinPath n} {i : Fin n}
    (h : ω.step i = .rise) : ω.height i.succ = ω.heightBefore i + 1 :=
  (ω.step_eq_rise_iff i).mp h

/-- Height decrement on a fall step. -/
theorem height_succ_of_step_fall {n : ℕ} {ω : MotzkinPath n} {i : Fin n}
    (h : ω.step i = .fall) : ω.height i.succ + 1 = ω.heightBefore i :=
  (ω.step_eq_fall_iff i).mp h

/-- Height preservation on a level step. -/
theorem height_succ_of_step_level {n : ℕ} {ω : MotzkinPath n} {i : Fin n}
    (h : ω.step i = .level) : ω.height i.succ = ω.heightBefore i :=
  (ω.step_eq_level_iff i).mp h

/-- Left height bound: `ω.height i ≤ i.val`. -/
theorem height_le_idx {n : ℕ} (ω : MotzkinPath n) (i : Fin (n + 1)) : ω.height i ≤ i.val := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp [show (⟨0, hk⟩ : Fin (n + 1)) = 0 from rfl, ω.height_zero]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    have hprev := ih (Nat.lt_succ_of_lt hk')
    have hsv := ω.step_valid ⟨k, hk'⟩
    have hc : ω.height (⟨k, hk'⟩ : Fin n).castSucc = ω.height ⟨k, Nat.lt_succ_of_lt hk'⟩ := rfl
    have hs : ω.height (⟨k, hk'⟩ : Fin n).succ = ω.height ⟨k + 1, hk⟩ := rfl
    rw [hc, hs] at hsv
    rcases hsv with h | h | h <;> dsimp only at hprev h ⊢ <;> omega

/-- Right height bound: `ω.height i ≤ n - i.val`. -/
theorem height_le_sub {n : ℕ} (ω : MotzkinPath n) (i : Fin (n + 1)) :
    ω.height i ≤ n - i.val := by
  rcases i with ⟨k, hk⟩
  have hdesc : ∀ d k : ℕ, k + d = n → ∀ hk' : k < n + 1, ω.height ⟨k, hk'⟩ ≤ d := by
    intro d
    induction d with
    | zero =>
      intro k hkn hk'
      have hlast : (⟨k, hk'⟩ : Fin (n + 1)) = Fin.last n := by ext; simp [← hkn]
      rw [hlast, ω.height_last]
    | succ d ih =>
      intro k hkd hk'
      have hk_n : k < n := by omega
      have hk1 : k + 1 < n + 1 := by omega
      have hnext := ih (k + 1) (by omega) hk1
      have hsv := ω.step_valid ⟨k, hk_n⟩
      have hc : ω.height (⟨k, hk_n⟩ : Fin n).castSucc = ω.height ⟨k, hk'⟩ := rfl
      have hs : ω.height (⟨k, hk_n⟩ : Fin n).succ = ω.height ⟨k + 1, hk1⟩ := rfl
      rw [hc, hs] at hsv
      rcases hsv with h | h | h <;> omega
  exact hdesc (n - k) k (Nat.add_sub_cancel' (Nat.le_of_lt_succ hk)) hk

/-- Equivalence between `MotzkinPath n` and bounded height profiles in
`Fin (n + 1) → Fin (n + 1)`. -/
@[expose]
def boundedEquiv (n : ℕ) :
    MotzkinPath n ≃
      { f : Fin (n + 1) → Fin (n + 1) //
        f 0 = 0 ∧ f (Fin.last n) = 0 ∧ ∀ i : Fin n,
          (f i.succ).val = (f i.castSucc).val + 1 ∨
          (f i.succ).val + 1 = (f i.castSucc).val ∨
          (f i.succ).val = (f i.castSucc).val } where
  toFun ω :=
    ⟨fun i ↦ ⟨ω.height i,
        Nat.lt_succ_of_le (le_trans (ω.height_le_idx i) (Nat.le_of_lt_succ i.isLt))⟩,
      Fin.ext ω.height_zero, Fin.ext ω.height_last, fun i ↦ ω.step_valid i⟩
  invFun g :=
    ⟨fun i ↦ (g.val i).val, congrArg Fin.val g.property.1, congrArg Fin.val g.property.2.1, fun i
        ↦ g.property.2.2 i⟩
  left_inv ω := by ext i; rfl
  right_inv g := by ext i; rfl

/-- `Fintype` instance for `MotzkinPath n`. -/
instance instFintype (n : ℕ) : Fintype (MotzkinPath n) :=
  Fintype.ofEquiv _ (boundedEquiv n).symm

/-- `Unique` instance for `MotzkinPath 0`. -/
instance instUniqueZero : Unique (MotzkinPath 0) where
  default := ⟨fun _ ↦ 0, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  uniq ω := by ext i; fin_cases i; exact ω.height_zero

private lemma sum_filter_lt_equiv_delta {n : ℕ} (ω : MotzkinPath n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        (ω.step i).equivCombinatorics.delta =
        (ω.height ⟨k, Nat.lt_succ_of_le hk⟩ : ℤ)
  | 0, hk => by
    have hf : Finset.univ.filter (fun i : Fin n ↦ i.val < 0) = ∅ := by ext i; simp
    rw [hf, Finset.sum_empty]
    change (0 : ℤ) = (ω.height 0 : ℤ)
    rw [ω.height_zero]; rfl
  | k + 1, hk => by
    have hk' : k ≤ n := Nat.le_of_lt hk
    have ih := sum_filter_lt_equiv_delta ω k hk'
    have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hc : ω.height (⟨k, hk⟩ : Fin n).castSucc = ω.height ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
    have hs : ω.height (⟨k, hk⟩ : Fin n).succ = ω.height ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    rcases hst : ω.step ⟨k, hk⟩ with _ | _ | _
    · have h1 := ω.height_succ_of_step_rise hst
      rw [ω.heightBefore_def, hc, hs] at h1
      simp only [MotzkinStep.equivCombinatorics_rise, Combinatorics.MotzkinStep.delta_up]
      omega
    · have h1 := ω.height_succ_of_step_fall hst
      rw [ω.heightBefore_def, hc, hs] at h1
      simp only [MotzkinStep.equivCombinatorics_fall, Combinatorics.MotzkinStep.delta_down]
      omega
    · have h1 := ω.height_succ_of_step_level hst
      rw [ω.heightBefore_def, hc, hs] at h1
      simp only [MotzkinStep.equivCombinatorics_level, Combinatorics.MotzkinStep.delta_level]
      omega

/-- Canonical equivalence between `MotzkinPath n` and `Combinatorics.MotzkinPath n 0 0`. -/
@[expose]
def equivCombinatorics (n : ℕ) : MotzkinPath n ≃ Combinatorics.MotzkinPath n 0 0 where
  toFun ω :=
    (Combinatorics.motzkinPathEquivStepSeq n).symm
      ⟨fun i ↦ (ω.step i).equivCombinatorics.delta,
        fun i ↦ (ω.step i).equivCombinatorics.delta_mem_values,
        by
          have h := sum_filter_lt_equiv_delta ω n le_rfl
          have hall : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by
            ext i; simp
          rw [hall] at h
          have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
          rw [hlast, ω.height_last] at h
          exact h,
        fun k hk ↦ by
          rw [sum_filter_lt_equiv_delta ω k hk]
          exact Int.natCast_nonneg _⟩
  invFun η :=
    ⟨η.height, η.height_zero, η.height_last, fun i ↦ by
      have hd := η.height_succ_eq_add_delta i
      rcases (η.step i).delta_mem_values with h | h | h <;> rw [h] at hd <;> omega⟩
  left_inv ω := by
    ext t
    let s : Combinatorics.MotzkinStepSeq n :=
      ⟨fun i ↦ (ω.step i).equivCombinatorics.delta,
        fun i ↦ (ω.step i).equivCombinatorics.delta_mem_values,
        by
          have h := sum_filter_lt_equiv_delta ω n le_rfl
          have hall : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by
            ext i; simp
          rw [hall] at h
          have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
          rw [hlast, ω.height_last] at h
          exact h,
        fun k hk ↦ by
          rw [sum_filter_lt_equiv_delta ω k hk]
          exact Int.natCast_nonneg _⟩
    have h' := (Combinatorics.MotzkinPath.ofStepSeq s).height_eq_add_sum_delta t
    simp only [Nat.cast_zero, zero_add, Combinatorics.MotzkinPath.delta_step_ofStepSeq] at h'
    have hsum := sum_filter_lt_equiv_delta ω t.val (Nat.le_of_lt_succ t.isLt)
    apply Int.ofNat.inj
    change ((Combinatorics.MotzkinPath.ofStepSeq s).height t : ℤ) = (ω.height t : ℤ)
    rw [h', hsum]
  right_inv η := by
    refine Combinatorics.MotzkinPath.step_injective (funext fun i ↦ ?_)
    refine Combinatorics.MotzkinStep.delta_injective ?_
    change ((Combinatorics.MotzkinPath.ofStepSeq _).step i).delta = (η.step i).delta
    rw [Combinatorics.MotzkinPath.delta_step_ofStepSeq]
    dsimp only
    let ω' : MotzkinPath n :=
      ⟨η.height, η.height_zero, η.height_last, fun j ↦ by
        have hd := η.height_succ_eq_add_delta j
        rcases (η.step j).delta_mem_values with h | h | h <;> rw [h] at hd <;> omega⟩
    have hstep : ω'.step i = MotzkinStep.equivCombinatorics.symm (η.step i) := by
      have hd := η.height_succ_eq_add_delta i
      cases hs : η.step i with
      | up =>
        rw [hs, Combinatorics.MotzkinStep.delta_up] at hd
        rw [MotzkinStep.equivCombinatorics_symm_up, step_eq_rise_iff]
        dsimp only [ω']; omega
      | down =>
        rw [hs, Combinatorics.MotzkinStep.delta_down] at hd
        rw [MotzkinStep.equivCombinatorics_symm_down, step_eq_fall_iff]
        dsimp only [ω']; omega
      | level =>
        rw [hs, Combinatorics.MotzkinStep.delta_level] at hd
        rw [MotzkinStep.equivCombinatorics_symm_level, step_eq_level_iff]
        dsimp only [ω']; omega
    change (ω'.step i).equivCombinatorics.delta = (η.step i).delta
    rw [hstep, Equiv.apply_symm_apply]

@[simp] theorem step_equivCombinatorics {n : ℕ} (ω : MotzkinPath n) (i : Fin n) :
    (equivCombinatorics n ω).step i = (ω.step i).equivCombinatorics := by
  refine Combinatorics.MotzkinStep.delta_injective ?_
  change ((Combinatorics.MotzkinPath.ofStepSeq _).step i).delta = _
  rw [Combinatorics.MotzkinPath.delta_step_ofStepSeq]

@[simp] theorem height_equivCombinatorics {n : ℕ} (ω : MotzkinPath n) (t : Fin (n + 1)) :
    (equivCombinatorics n ω).height t = ω.height t := by
  have h := (equivCombinatorics n ω).height_eq_add_sum_delta t
  simp only [Nat.cast_zero, zero_add, step_equivCombinatorics] at h
  have hsum := sum_filter_lt_equiv_delta ω t.val (Nat.le_of_lt_succ t.isLt)
  rw [hsum] at h
  exact Int.ofNat.inj h

@[simp] theorem height_equivCombinatorics_symm {n : ℕ} (η : Combinatorics.MotzkinPath n 0 0)
    (t : Fin (n + 1)) : ((equivCombinatorics n).symm η).height t = η.height t := rfl

@[simp] theorem heightBefore_equivCombinatorics_symm {n : ℕ}
    (η : Combinatorics.MotzkinPath n 0 0) (i : Fin n) :
    ((equivCombinatorics n).symm η).heightBefore i = η.height i.castSucc := rfl

@[simp] theorem step_equivCombinatorics_symm {n : ℕ} (η : Combinatorics.MotzkinPath n 0 0)
    (i : Fin n) :
    ((equivCombinatorics n).symm η).step i = MotzkinStep.equivCombinatorics.symm (η.step i) := by
  have h := (equivCombinatorics n).apply_symm_apply η
  have hs := congrArg (fun p : Combinatorics.MotzkinPath n 0 0 ↦ p.step i) h
  rw [step_equivCombinatorics] at hs
  exact MotzkinStep.equivCombinatorics.injective (by simpa using hs)

/-- Canonical equivalence between `MotzkinPath n` and `Combinatorics.MotzkinStepSeq n`. -/
@[expose]
def equivStepSeq (n : ℕ) : MotzkinPath n ≃ Combinatorics.MotzkinStepSeq n :=
  (equivCombinatorics n).trans (Combinatorics.motzkinPathEquivStepSeq n)

end MotzkinPath

/-- A Dyck path of semilength `n` (horizontal length `2 * n`). -/
@[ext]
structure DyckPath (n : ℕ) : Type where
  /-- Height at abscissa `i ∈ {0, ..., 2 * n}`. -/
  height : Fin (2 * n + 1) → ℕ
  /-- Initial height `h(0) = 0`. -/
  height_zero : height 0 = 0
  /-- Terminal height `h(2 * n) = 0`. -/
  height_last : height (Fin.last (2 * n)) = 0
  /-- Each step changes height by `+1` or `-1`. -/
  step_valid : ∀ i : Fin (2 * n),
    height i.succ = height i.castSucc + 1 ∨ height i.succ + 1 = height i.castSucc
  deriving DecidableEq

namespace DyckPath

/-- Height immediately before step `i` of a Dyck path. -/
@[expose]
def heightBefore {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) : ℕ := ω.height i.castSucc

/-- Definitional expansion of `DyckPath.heightBefore`. -/
theorem heightBefore_def {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    ω.heightBefore i = ω.height i.castSucc := rfl

/-- The `i`-th step of a Dyck path `ω`. -/
@[expose]
def step {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) : DyckStep :=
  if ω.height i.succ = ω.height i.castSucc + 1 then .rise else .fall

/-- Definitional expansion of `DyckPath.step`. -/
theorem step_def {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    ω.step i = if ω.height i.succ = ω.height i.castSucc + 1 then .rise else .fall := rfl

@[simp] theorem step_eq_rise_iff {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    ω.step i = .rise ↔ ω.height i.succ = ω.height i.castSucc + 1 := by
  rw [step_def]
  split_ifs with h <;> simp [h]

@[simp] theorem step_eq_fall_iff {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    ω.step i = .fall ↔ ω.height i.succ + 1 = ω.height i.castSucc := by
  rw [step_def]
  rcases ω.step_valid i with h | h
  · simp [h]
    omega
  · have hne : ω.height i.succ ≠ ω.height i.castSucc + 1 := by omega
    simp [h, hne]

/-- Height increment on a rise step of a Dyck path. -/
theorem height_succ_of_step_rise {n : ℕ} {ω : DyckPath n} {i : Fin (2 * n)}
    (h : ω.step i = .rise) : ω.height i.succ = ω.heightBefore i + 1 :=
  (ω.step_eq_rise_iff i).mp h

/-- Height decrement on a fall step of a Dyck path. -/
theorem height_succ_of_step_fall {n : ℕ} {ω : DyckPath n} {i : Fin (2 * n)}
    (h : ω.step i = .fall) : ω.height i.succ + 1 = ω.heightBefore i :=
  (ω.step_eq_fall_iff i).mp h

/-- Embedding of `DyckPath n` into `MotzkinPath (2 * n)` as level-free Motzkin paths. -/
@[expose]
def toMotzkinPath (n : ℕ) : DyckPath n ↪ MotzkinPath (2 * n) where
  toFun ω := ⟨ω.height, ω.height_zero, ω.height_last, fun i ↦ (ω.step_valid i).imp_right Or.inl⟩
  inj' ω₁ ω₂ h := by ext i; exact congrArg (fun p : MotzkinPath (2 * n) ↦ p.height i) h

@[simp] theorem height_toMotzkinPath {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n + 1)) :
    (toMotzkinPath n ω).height i = ω.height i := rfl

@[simp] theorem heightBefore_toMotzkinPath {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    (toMotzkinPath n ω).heightBefore i = ω.heightBefore i := rfl

@[simp] theorem step_toMotzkinPath {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    (toMotzkinPath n ω).step i = (ω.step i).toMotzkinStep := by
  cases h : ω.step i with
  | rise =>
    rw [DyckStep.toMotzkinStep_rise, MotzkinPath.step_eq_rise_iff]
    exact (ω.step_eq_rise_iff i).mp h
  | fall =>
    rw [DyckStep.toMotzkinStep_fall, MotzkinPath.step_eq_fall_iff]
    exact (ω.step_eq_fall_iff i).mp h

/-- Embedded Dyck paths contain no level steps. -/
theorem step_toMotzkinPath_ne_level {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    (toMotzkinPath n ω).step i ≠ .level := by
  rw [step_toMotzkinPath]
  cases ω.step i <;> decide

/-- Parity invariant for Dyck paths: `ω.height i % 2 = i.val % 2`. -/
theorem height_mod_two_eq {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n + 1)) :
    ω.height i % 2 = i.val % 2 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp [show (⟨0, hk⟩ : Fin (2 * n + 1)) = 0 from rfl, ω.height_zero]
  | succ k ih =>
    have hk' : k < 2 * n := Nat.lt_of_succ_lt_succ hk
    have hprev := ih (Nat.lt_succ_of_lt hk')
    have hsv := ω.step_valid ⟨k, hk'⟩
    have hc : ω.height (⟨k, hk'⟩ : Fin (2 * n)).castSucc =
        ω.height ⟨k, Nat.lt_succ_of_lt hk'⟩ := rfl
    have hs : ω.height (⟨k, hk'⟩ : Fin (2 * n)).succ = ω.height ⟨k + 1, hk⟩ := rfl
    rw [hc, hs] at hsv
    rcases hsv with h | h <;> dsimp only at hprev h ⊢ <;> omega

/-- Equivalence between `DyckPath n` and the subtype of level-free Motzkin paths of length
`2 * n`. -/
@[expose]
def motzkinSubtypeEquiv (n : ℕ) :
    DyckPath n ≃ { ω : MotzkinPath (2 * n) // ∀ i : Fin (2 * n), ω.step i ≠ .level } where
  toFun ω := ⟨toMotzkinPath n ω, step_toMotzkinPath_ne_level ω⟩
  invFun p :=
    ⟨p.val.height, p.val.height_zero, p.val.height_last, fun i ↦ by
      rcases p.val.step_valid i with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (p.property i ((p.val.step_eq_level_iff i).mpr h))⟩
  left_inv ω := by ext i; rfl
  right_inv p := by ext i; rfl

@[simp] theorem coe_motzkinSubtypeEquiv {n : ℕ} (ω : DyckPath n) :
    ((motzkinSubtypeEquiv n) ω).val = toMotzkinPath n ω := rfl

/-- `Fintype` instance for `DyckPath n`. -/
instance instFintype (n : ℕ) : Fintype (DyckPath n) :=
  Fintype.ofEquiv _ (motzkinSubtypeEquiv n).symm

/-- `Unique` instance for `DyckPath 0`. -/
instance instUniqueZero : Unique (DyckPath 0) where
  default := ⟨fun _ ↦ 0, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  uniq ω := by ext i; fin_cases i; exact ω.height_zero

/-- Canonical equivalence between `DyckPath n` and `Combinatorics.DyckPath (2 * n) 0 0`. -/
@[expose]
def equivCombinatorics (n : ℕ) : DyckPath n ≃ Combinatorics.DyckPath (2 * n) 0 0 :=
  (motzkinSubtypeEquiv n).trans
    (Equiv.subtypeEquiv (MotzkinPath.equivCombinatorics (2 * n)) fun ω ↦ by
      simp only [Combinatorics.MotzkinPath.isDyck_iff, MotzkinPath.step_equivCombinatorics]
      refine ⟨fun h i heq ↦ h i ?_, fun h i heq ↦ h i ?_⟩
      · exact MotzkinStep.equivCombinatorics.injective (by simpa using heq)
      · simp [heq])

@[simp] theorem val_equivCombinatorics {n : ℕ} (ω : DyckPath n) :
    (equivCombinatorics n ω).val =
      MotzkinPath.equivCombinatorics (2 * n) (toMotzkinPath n ω) := rfl

theorem height_equivCombinatorics {n : ℕ} (ω : DyckPath n) (t : Fin (2 * n + 1)) :
    (equivCombinatorics n ω).val.height t = ω.height t := by
  simp

theorem step_equivCombinatorics {n : ℕ} (ω : DyckPath n) (i : Fin (2 * n)) :
    (equivCombinatorics n ω).val.step i = (ω.step i).toMotzkinStep.equivCombinatorics := by
  simp

@[simp] theorem toMotzkinPath_equivCombinatorics_symm {n : ℕ}
    (η : Combinatorics.DyckPath (2 * n) 0 0) :
    toMotzkinPath n ((equivCombinatorics n).symm η) =
      (MotzkinPath.equivCombinatorics (2 * n)).symm η.val := by
  ext t
  rfl

@[simp] theorem height_equivCombinatorics_symm {n : ℕ}
    (η : Combinatorics.DyckPath (2 * n) 0 0) (t : Fin (2 * n + 1)) :
    ((equivCombinatorics n).symm η).height t = η.val.height t := rfl

@[simp] theorem heightBefore_equivCombinatorics_symm {n : ℕ}
    (η : Combinatorics.DyckPath (2 * n) 0 0) (i : Fin (2 * n)) :
    ((equivCombinatorics n).symm η).heightBefore i = η.val.height i.castSucc := rfl

@[simp] theorem toMotzkinStep_step_equivCombinatorics_symm {n : ℕ}
    (η : Combinatorics.DyckPath (2 * n) 0 0) (i : Fin (2 * n)) :
    (((equivCombinatorics n).symm η).step i).toMotzkinStep =
      MotzkinStep.equivCombinatorics.symm (η.val.step i) := by
  rw [← step_toMotzkinPath, toMotzkinPath_equivCombinatorics_symm,
    MotzkinPath.step_equivCombinatorics_symm]

/-- Canonical equivalence between `DyckPath n` and `Combinatorics.DyckStepSeq n`. -/
@[expose]
def equivStepSeq (n : ℕ) : DyckPath n ≃ Combinatorics.DyckStepSeq n :=
  (equivCombinatorics n).trans (Combinatorics.dyckPathEquivStepSeq n)

/-- Canonical equivalence between `DyckPath n` and Mathlib's `DyckWord` of semilength `n`. -/
@[expose]
def equivDyckWord (n : ℕ) : DyckPath n ≃ { p : _root_.DyckWord // p.semilength = n } :=
  (equivCombinatorics n).trans (Combinatorics.dyckPathEquivDyckWord n)

@[simp] theorem toList_equivDyckWord {n : ℕ} (ω : DyckPath n) :
    (equivDyckWord n ω).val.toList = List.ofFn (fun i : Fin (2 * n) ↦ (ω.step i).equivMathlib) := by
  change (Combinatorics.dyckPathToDyckWord (equivCombinatorics n ω)).val.toList = _
  rw [Combinatorics.toList_dyckPathToDyckWord]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_ofFn, step_equivCombinatorics]
  cases ω.step ⟨i, by simpa using hi⟩ <;> rfl

end DyckPath

/-- A Schröder path of horizontal length `2 * n`. -/
@[ext]
structure SchroderPath (n : ℕ) : Type where
  /-- Sequence of Schröder steps forming the path. -/
  steps : List SchroderStep
  /-- Total horizontal displacement equals `2 * n`. -/
  horizLen_eq : (steps.map SchroderStep.horizLen).sum = 2 * n
  /-- Partial heights start at `0`, remain nonnegative, and end at `0`. -/
  valid_height : SchroderStep.runSteps 0 steps = some 0
  deriving DecidableEq

namespace SchroderPath

/-- Horizontal abscissa immediately before step `j`. -/
@[expose]
def abscissaBefore {n : ℕ} (ω : SchroderPath n) (j : Fin ω.steps.length) : ℕ :=
  ((ω.steps.take j.val).map SchroderStep.horizLen).sum

theorem abscissaBefore_def {n : ℕ} (ω : SchroderPath n) (j : Fin ω.steps.length) :
    ω.abscissaBefore j = ((ω.steps.take j.val).map SchroderStep.horizLen).sum := rfl

/-- Totalized height reached after executing a list of Schröder steps from `h`. -/
@[expose]
def heightAfterFrom (h : ℕ) : List SchroderStep → ℕ
  | [] => h
  | s :: t => heightAfterFrom (s.nextHeight h) t

@[simp] theorem heightAfterFrom_nil (h : ℕ) : heightAfterFrom h [] = h := rfl

@[simp] theorem heightAfterFrom_cons (h : ℕ) (s : SchroderStep) (t : List SchroderStep) :
    heightAfterFrom h (s :: t) = heightAfterFrom (s.nextHeight h) t := rfl

private theorem runSteps_take_of_runSteps {h : ℕ} {p : List SchroderStep} {h' : ℕ}
    (hp : SchroderStep.runSteps h p = some h') (k : ℕ) :
    SchroderStep.runSteps h (p.take k) = some (heightAfterFrom h (p.take k)) := by
  induction p generalizing h k with
  | nil => simp
  | cons s t ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases s with
      | rise => exact ih hp k
      | fall => cases h with | zero => simp at hp | succ h => exact ih hp k
      | longLevel => exact ih hp k

/-- Height immediately before step `j` of a Schröder path. -/
@[expose]
def heightBefore {n : ℕ} (ω : SchroderPath n) (j : Fin ω.steps.length) : ℕ :=
  heightAfterFrom 0 (ω.steps.take j.val)

/-- Definitional expansion of `SchroderPath.heightBefore`. -/
theorem heightBefore_def {n : ℕ} (ω : SchroderPath n) (j : Fin ω.steps.length) :
    ω.heightBefore j = heightAfterFrom 0 (ω.steps.take j.val) := rfl

/-- Executing the first `j` steps of `ω` from height `0` reaches `ω.heightBefore j`. -/
theorem runSteps_take_eq_some_heightBefore {n : ℕ} (ω : SchroderPath n)
    (j : Fin ω.steps.length) :
    SchroderStep.runSteps 0 (ω.steps.take j.val) = some (ω.heightBefore j) :=
  runSteps_take_of_runSteps ω.valid_height j.val

@[simp] theorem heightBefore_zero {n : ℕ} (ω : SchroderPath n) (hpos : 0 < ω.steps.length) :
    ω.heightBefore ⟨0, hpos⟩ = 0 := by
  simp [heightBefore_def]

/-- If step `j` is a fall, then `heightBefore j ≥ 1`. -/
theorem one_le_heightBefore_of_fall {n : ℕ} (ω : SchroderPath n) (j : Fin ω.steps.length)
    (hfall : ω.steps[j] = .fall) : 1 ≤ ω.heightBefore j := by
  have htake : ω.steps.take (j.val + 1) = ω.steps.take j.val ++ [ω.steps[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some]
    rfl
  have hvalid := runSteps_take_of_runSteps ω.valid_height (j.val + 1)
  rw [htake, SchroderStep.runSteps_append, runSteps_take_eq_some_heightBefore] at hvalid
  simp only [Option.bind_some, hfall] at hvalid
  cases h : ω.heightBefore j with
  | zero => simp [h] at hvalid
  | succ _ => omega

private theorem length_le_sum_horizLen (l : List SchroderStep) :
    l.length ≤ (l.map SchroderStep.horizLen).sum := by
  induction l with
  | nil => simp
  | cons s t ih =>
    have := s.horizLen_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Finite candidate set of valid Schröder step lists of horizontal length `2 * n`. -/
@[expose]
def candidateLists (n : ℕ) : Finset (List SchroderStep) :=
  ((Finset.range (2 * n + 1)).biUnion fun m ↦
    (Finset.univ : Finset (Fin m → SchroderStep)).image List.ofFn).filter fun l ↦
      (l.map SchroderStep.horizLen).sum = 2 * n ∧ SchroderStep.runSteps 0 l = some 0

@[simp] theorem mem_candidateLists {n : ℕ} {l : List SchroderStep} :
    l ∈ candidateLists n ↔
      (l.map SchroderStep.horizLen).sum = 2 * n ∧ SchroderStep.runSteps 0 l = some 0 := by
  unfold candidateLists
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hlen, -⟩
  rw [Finset.mem_biUnion]
  refine ⟨l.length, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ?_⟩
  · have := length_le_sum_horizLen l
    omega
  · exact ⟨fun i ↦ l[i], Finset.mem_univ _, List.ofFn_getElem⟩

/-- Equivalence between `SchroderPath n` and the subtype of `candidateLists n`. -/
@[expose]
def subtypeEquiv (n : ℕ) :
    SchroderPath n ≃ { l : List SchroderStep // l ∈ candidateLists n } where
  toFun ω := ⟨ω.steps, mem_candidateLists.mpr ⟨ω.horizLen_eq, ω.valid_height⟩⟩
  invFun p := ⟨p.val, (mem_candidateLists.mp p.property).1, (mem_candidateLists.mp p.property).2⟩
  left_inv ω := by ext; rfl
  right_inv p := by ext; rfl

@[simp] theorem coe_subtypeEquiv {n : ℕ} (ω : SchroderPath n) :
    ((subtypeEquiv n) ω).val = ω.steps := rfl

@[simp] theorem steps_subtypeEquiv_symm {n : ℕ}
    (p : { l : List SchroderStep // l ∈ candidateLists n }) :
    ((subtypeEquiv n).symm p).steps = p.val := rfl

/-- `Fintype` instance for `SchroderPath n`. -/
instance instFintype (n : ℕ) : Fintype (SchroderPath n) :=
  Fintype.ofEquiv _ (subtypeEquiv n).symm

/-- `Unique` instance for `SchroderPath 0`. -/
instance instUniqueZero : Unique (SchroderPath 0) where
  default := ⟨[], rfl, rfl⟩
  uniq ω := by
    ext1
    have hlen : ω.steps.length ≤ 0 := by
      have := length_le_sum_horizLen ω.steps
      rw [ω.horizLen_eq] at this
      simpa using this
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)

@[simp] theorem steps_default_zero : (default : SchroderPath 0).steps = [] := rfl

/-! ### 3. Parity invariant and 0-Schröder paths -/

/-- Parity invariant: at every step index `j` of a Schröder
path `ω`, `ω.abscissaBefore j % 2 = ω.heightBefore j % 2`. -/
theorem abscissaBefore_mod_two_eq_heightBefore_mod_two {n : ℕ} (ω : SchroderPath n)
    (j : Fin ω.steps.length) : ω.abscissaBefore j % 2 = ω.heightBefore j % 2 := by
  simpa [abscissaBefore_def] using
    SchroderStep.horizLen_mod_two_eq_height_mod_two (ω.steps.take j.val)
      (runSteps_take_eq_some_heightBefore ω j)

/-- Equivalent parity formulation: the starting abscissa of step `j` is even iff its starting
height is even. -/
theorem even_abscissaBefore_iff_even_heightBefore {n : ℕ} (ω : SchroderPath n)
    (j : Fin ω.steps.length) : Even (ω.abscissaBefore j) ↔ Even (ω.heightBefore j) := by
  simp only [Nat.even_iff]
  rw [ω.abscissaBefore_mod_two_eq_heightBefore_mod_two j]

/-- Parity corollary for long level steps. -/
theorem even_abscissaBefore_iff_of_longLevel {n : ℕ} (ω : SchroderPath n)
    (j : Fin ω.steps.length) (_ : ω.steps[j] = .longLevel) :
    Even (ω.abscissaBefore j) ↔ Even (ω.heightBefore j) :=
  ω.even_abscissaBefore_iff_even_heightBefore j

/-- A Schröder path is a `0`-Schröder path if every long level step occurs at height `0`. -/
@[expose]
def IsZeroSchroder {n : ℕ} (ω : SchroderPath n) : Prop :=
  ∀ j : Fin ω.steps.length, ω.steps[j] = .longLevel → ω.heightBefore j = 0

theorem isZeroSchroder_iff {n : ℕ} (ω : SchroderPath n) :
    ω.IsZeroSchroder ↔
      ∀ j : Fin ω.steps.length, ω.steps[j] = .longLevel → ω.heightBefore j = 0 := Iff.rfl

/-- Decidability of `SchroderPath.IsZeroSchroder`. -/
instance instDecidablePredIsZeroSchroder (n : ℕ) : DecidablePred (IsZeroSchroder (n := n)) :=
  fun ω ↦ inferInstanceAs (Decidable (∀ j : Fin ω.steps.length,
    ω.steps[j] = .longLevel → ω.heightBefore j = 0))

/-- In every `0`-Schröder path, all long level steps start at even abscissas. -/
theorem even_abscissaBefore_of_isZeroSchroder {n : ℕ} {ω : SchroderPath n}
    (h0 : ω.IsZeroSchroder) {j : Fin ω.steps.length} (hj : ω.steps[j] = .longLevel) :
    Even (ω.abscissaBefore j) := by
  rw [ω.even_abscissaBefore_iff_even_heightBefore j, h0 j hj]
  exact Even.zero

end SchroderPath

/-- The finite subtype of `0`-Schröder paths of horizontal length `2 * n`. -/
abbrev ZeroSchroderPath (n : ℕ) : Type := {ω : SchroderPath n // ω.IsZeroSchroder}

/-- `Unique` instance for `ZeroSchroderPath 0`. -/
instance instUniqueZeroSchroderPathZero : Unique (ZeroSchroderPath 0) where
  default := ⟨default, fun j ↦
    Fin.elim0 (Fin.cast (congrArg List.length SchroderPath.steps_default_zero) j)⟩
  uniq ω := Subtype.ext (Subsingleton.elim ω.val default)

/-! ### 4. Labelled lattice paths -/

/-- Height-indexed label fiber for `MotzkinStep`. -/
@[expose]
def MotzkinStep.Label (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C : ℕ → Type u₃) (h : ℕ) :
    MotzkinStep → Type (max u₁ u₂ u₃)
  | .rise => ULift.{max u₂ u₃} (A h)
  | .fall => ULift.{max u₁ u₃} (B h)
  | .level => ULift.{max u₁ u₂} (C h)

/-- `Fintype` instance for `MotzkinStep.Label`. -/
instance instFintypeMotzkinStepLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] (h : ℕ) (s : MotzkinStep) :
    Fintype (MotzkinStep.Label A B C h s) := by
  cases s with
  | rise => exact ULift.fintype (A h)
  | fall => exact ULift.fintype (B h)
  | level => exact ULift.fintype (C h)

/-- `DecidableEq` instance for `MotzkinStep.Label`. -/
instance instDecidableEqMotzkinStepLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, DecidableEq (A h)] [∀ h, DecidableEq (B h)] [∀ h, DecidableEq (C h)]
    (h : ℕ) (s : MotzkinStep) : DecidableEq (MotzkinStep.Label A B C h s) := by
  cases s with
  | rise => exact inferInstanceAs (DecidableEq (ULift (A h)))
  | fall => exact inferInstanceAs (DecidableEq (ULift (B h)))
  | level => exact inferInstanceAs (DecidableEq (ULift (C h)))

/-- Height-indexed label fiber for `DyckStep`. -/
@[expose]
def DyckStep.Label (A : ℕ → Type u₁) (B : ℕ → Type u₂) (h : ℕ) :
    DyckStep → Type (max u₁ u₂)
  | .rise => ULift.{u₂} (A h)
  | .fall => ULift.{u₁} (B h)

/-- `Fintype` instance for `DyckStep.Label`. -/
instance instFintypeDyckStepLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] (h : ℕ) (s : DyckStep) :
    Fintype (DyckStep.Label A B h s) := by
  cases s with
  | rise => exact ULift.fintype (A h)
  | fall => exact ULift.fintype (B h)

/-- `DecidableEq` instance for `DyckStep.Label`. -/
instance instDecidableEqDyckStepLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    [∀ h, DecidableEq (A h)] [∀ h, DecidableEq (B h)] (h : ℕ) (s : DyckStep) :
    DecidableEq (DyckStep.Label A B h s) := by
  cases s with
  | rise => exact inferInstanceAs (DecidableEq (ULift (A h)))
  | fall => exact inferInstanceAs (DecidableEq (ULift (B h)))

/-- Height-indexed label fiber for `SchroderStep`. -/
@[expose]
def SchroderStep.Label (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C : ℕ → Type u₃) (h : ℕ) :
    SchroderStep → Type (max u₁ u₂ u₃)
  | .rise => ULift.{max u₂ u₃} (A h)
  | .fall => ULift.{max u₁ u₃} (B h)
  | .longLevel => ULift.{max u₁ u₂} (C h)

/-- `Fintype` instance for `SchroderStep.Label`. -/
instance instFintypeSchroderStepLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] (h : ℕ) (s : SchroderStep) :
    Fintype (SchroderStep.Label A B C h s) := by
  cases s with
  | rise => exact ULift.fintype (A h)
  | fall => exact ULift.fintype (B h)
  | longLevel => exact ULift.fintype (C h)

/-- `DecidableEq` instance for `SchroderStep.Label`. -/
instance instDecidableEqSchroderStepLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, DecidableEq (A h)] [∀ h, DecidableEq (B h)] [∀ h, DecidableEq (C h)]
    (h : ℕ) (s : SchroderStep) : DecidableEq (SchroderStep.Label A B C h s) := by
  cases s with
  | rise => exact inferInstanceAs (DecidableEq (ULift (A h)))
  | fall => exact inferInstanceAs (DecidableEq (ULift (B h)))
  | longLevel => exact inferInstanceAs (DecidableEq (ULift (C h)))

/-- An `(A, B, C)`-labelled Motzkin path of length `n`. -/
@[ext]
structure LabelledMotzkinPath (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C : ℕ → Type u₃)
    (n : ℕ) : Type (max u₁ u₂ u₃) where
  /-- Underlying Motzkin path. -/
  path : MotzkinPath n
  /-- Step label at each index `i : Fin n`. -/
  label : ∀ i : Fin n, MotzkinStep.Label A B C (path.heightBefore i) (path.step i)

namespace LabelledMotzkinPath

/-- Rise label at step `i`. -/
@[expose]
def riseLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (L : LabelledMotzkinPath A B C n) (i : Fin n) (h : L.path.step i = .rise) :
    A (L.path.heightBefore i) :=
  (cast (congrArg (MotzkinStep.Label A B C (L.path.heightBefore i)) h) (L.label i)).down

/-- Fall label at step `i`. -/
@[expose]
def fallLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (L : LabelledMotzkinPath A B C n) (i : Fin n) (h : L.path.step i = .fall) :
    B (L.path.heightBefore i) :=
  (cast (congrArg (MotzkinStep.Label A B C (L.path.heightBefore i)) h) (L.label i)).down

/-- Level label at step `i`. -/
@[expose]
def levelLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (L : LabelledMotzkinPath A B C n) (i : Fin n) (h : L.path.step i = .level) :
    C (L.path.heightBefore i) :=
  (cast (congrArg (MotzkinStep.Label A B C (L.path.heightBefore i)) h) (L.label i)).down

/-- Equivalence to the dependent sigma type over `MotzkinPath n`. -/
@[expose]
def sigmaEquiv (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C : ℕ → Type u₃) (n : ℕ) :
    LabelledMotzkinPath A B C n ≃
      Σ ω : MotzkinPath n, ∀ i : Fin n, MotzkinStep.Label A B C (ω.heightBefore i) (ω.step i) where
  toFun L := ⟨L.path, L.label⟩; invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem path_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (p : Σ ω : MotzkinPath n,
      ∀ i : Fin n, MotzkinStep.Label A B C (ω.heightBefore i) (ω.step i)) :
    ((sigmaEquiv A B C n).symm p).path = p.1 := rfl

@[simp] theorem label_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (p : Σ ω : MotzkinPath n,
      ∀ i : Fin n, MotzkinStep.Label A B C (ω.heightBefore i) (ω.step i)) :
    ((sigmaEquiv A B C n).symm p).label = p.2 := rfl

/-- `Fintype` instance for `LabelledMotzkinPath`. -/
instance instFintype {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] (n : ℕ) :
    Fintype (LabelledMotzkinPath A B C n) :=
  @Fintype.ofEquiv _ _ (@Sigma.instFintype (MotzkinPath n) _
    (fun ω ↦ @Pi.instFintype (Fin n) _ inferInstance inferInstance
      (fun i ↦ instFintypeMotzkinStepLabel (ω.heightBefore i) (ω.step i))) inferInstance)
    (sigmaEquiv A B C n).symm

/-- `DecidableEq` instance for `LabelledMotzkinPath`. -/
instance instDecidableEq {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, DecidableEq (A h)] [∀ h, DecidableEq (B h)] [∀ h, DecidableEq (C h)] (n : ℕ) :
    DecidableEq (LabelledMotzkinPath A B C n) :=
  @Equiv.decidableEq _ _ (sigmaEquiv A B C n) (@instDecidableEqSigma (MotzkinPath n) _ inferInstance
    (fun ω ↦ @Fintype.decidablePiFintype (Fin n) _
      (fun i ↦ instDecidableEqMotzkinStepLabel (ω.heightBefore i) (ω.step i)) inferInstance))

end LabelledMotzkinPath

/-- An `(A, B)`-labelled Dyck path of semilength `n`. -/
@[ext]
structure LabelledDyckPath (A : ℕ → Type u₁) (B : ℕ → Type u₂) (n : ℕ) : Type (max u₁ u₂) where
  /-- Underlying Dyck path. -/
  path : DyckPath n
  /-- Step label at each index `i : Fin (2 * n)`. -/
  label : ∀ i : Fin (2 * n), DyckStep.Label A B (path.heightBefore i) (path.step i)

namespace LabelledDyckPath

/-- Rise label at step `i`. -/
@[expose]
def riseLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {n : ℕ}
    (L : LabelledDyckPath A B n) (i : Fin (2 * n)) (h : L.path.step i = .rise) :
    A (L.path.heightBefore i) :=
  (cast (congrArg (DyckStep.Label A B (L.path.heightBefore i)) h) (L.label i)).down

/-- Fall label at step `i`. -/
@[expose]
def fallLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {n : ℕ}
    (L : LabelledDyckPath A B n) (i : Fin (2 * n)) (h : L.path.step i = .fall) :
    B (L.path.heightBefore i) :=
  (cast (congrArg (DyckStep.Label A B (L.path.heightBefore i)) h) (L.label i)).down

/-- Equivalence to the dependent sigma type over `DyckPath n`. -/
@[expose]
def sigmaEquiv (A : ℕ → Type u₁) (B : ℕ → Type u₂) (n : ℕ) :
    LabelledDyckPath A B n ≃
      Σ ω : DyckPath n, ∀ i : Fin (2 * n), DyckStep.Label A B (ω.heightBefore i) (ω.step i) where
  toFun L := ⟨L.path, L.label⟩; invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem path_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {n : ℕ}
    (p : Σ ω : DyckPath n,
      ∀ i : Fin (2 * n), DyckStep.Label A B (ω.heightBefore i) (ω.step i)) :
    ((sigmaEquiv A B n).symm p).path = p.1 := rfl

@[simp] theorem label_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {n : ℕ}
    (p : Σ ω : DyckPath n,
      ∀ i : Fin (2 * n), DyckStep.Label A B (ω.heightBefore i) (ω.step i)) :
    ((sigmaEquiv A B n).symm p).label = p.2 := rfl

/-- `Fintype` instance for `LabelledDyckPath`. -/
instance instFintype {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] (n : ℕ) : Fintype (LabelledDyckPath A B n) :=
  @Fintype.ofEquiv _ _ (@Sigma.instFintype (DyckPath n) _
    (fun ω ↦ @Pi.instFintype (Fin (2 * n)) _ inferInstance inferInstance
      (fun i ↦ instFintypeDyckStepLabel (ω.heightBefore i) (ω.step i))) inferInstance)
    (sigmaEquiv A B n).symm

/-- `DecidableEq` instance for `LabelledDyckPath`. -/
instance instDecidableEq {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    [∀ h, DecidableEq (A h)] [∀ h, DecidableEq (B h)] (n : ℕ) :
    DecidableEq (LabelledDyckPath A B n) :=
  @Equiv.decidableEq _ _ (sigmaEquiv A B n) (@instDecidableEqSigma (DyckPath n) _ inferInstance
    (fun ω ↦ @Fintype.decidablePiFintype (Fin (2 * n)) _
      (fun i ↦ instDecidableEqDyckStepLabel (ω.heightBefore i) (ω.step i)) inferInstance))

end LabelledDyckPath

/-- An `(A, B, C)`-labelled Schröder path of horizontal length `2 * n`. -/
@[ext]
structure LabelledSchroderPath (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C : ℕ → Type u₃)
    (n : ℕ) : Type (max u₁ u₂ u₃) where
  /-- Underlying Schröder path. -/
  path : SchroderPath n
  /-- Step label at each step index `j`. -/
  label : ∀ j : Fin path.steps.length, SchroderStep.Label A B C (path.heightBefore j) path.steps[j]

namespace LabelledSchroderPath

/-- Rise label at step `j`. -/
@[expose]
def riseLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (L : LabelledSchroderPath A B C n) (j : Fin L.path.steps.length)
    (h : L.path.steps[j] = .rise) : A (L.path.heightBefore j) :=
  (cast (congrArg (SchroderStep.Label A B C (L.path.heightBefore j)) h) (L.label j)).down

/-- Fall label at step `j`. -/
@[expose]
def fallLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (L : LabelledSchroderPath A B C n) (j : Fin L.path.steps.length)
    (h : L.path.steps[j] = .fall) : B (L.path.heightBefore j) :=
  (cast (congrArg (SchroderStep.Label A B C (L.path.heightBefore j)) h) (L.label j)).down

/-- Long-level label at step `j`. -/
@[expose]
def levelLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (L : LabelledSchroderPath A B C n) (j : Fin L.path.steps.length)
    (h : L.path.steps[j] = .longLevel) : C (L.path.heightBefore j) :=
  (cast (congrArg (SchroderStep.Label A B C (L.path.heightBefore j)) h) (L.label j)).down

/-- Equivalence to the dependent sigma type over `SchroderPath n`. -/
@[expose]
def sigmaEquiv (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C : ℕ → Type u₃) (n : ℕ) :
    LabelledSchroderPath A B C n ≃
      Σ ω : SchroderPath n,
        ∀ j : Fin ω.steps.length, SchroderStep.Label A B C (ω.heightBefore j) ω.steps[j] where
  toFun L := ⟨L.path, L.label⟩; invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem path_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (p : Σ ω : SchroderPath n,
      ∀ j : Fin ω.steps.length, SchroderStep.Label A B C (ω.heightBefore j) ω.steps[j]) :
    ((sigmaEquiv A B C n).symm p).path = p.1 := rfl

@[simp] theorem label_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (p : Σ ω : SchroderPath n,
      ∀ j : Fin ω.steps.length, SchroderStep.Label A B C (ω.heightBefore j) ω.steps[j]) :
    ((sigmaEquiv A B C n).symm p).label = p.2 := rfl

/-- `Fintype` instance for `LabelledSchroderPath`. -/
instance instFintype {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] (n : ℕ) :
    Fintype (LabelledSchroderPath A B C n) :=
  @Fintype.ofEquiv _ _ (@Sigma.instFintype (SchroderPath n) _
    (fun ω ↦ @Pi.instFintype (Fin ω.steps.length) _ inferInstance inferInstance
      (fun j ↦ instFintypeSchroderStepLabel (ω.heightBefore j) ω.steps[j])) inferInstance)
    (sigmaEquiv A B C n).symm

/-- `DecidableEq` instance for `LabelledSchroderPath`. -/
instance instDecidableEq {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, DecidableEq (A h)] [∀ h, DecidableEq (B h)] [∀ h, DecidableEq (C h)] (n : ℕ) :
    DecidableEq (LabelledSchroderPath A B C n) :=
  @Equiv.decidableEq _ _ (sigmaEquiv A B C n)
    (@instDecidableEqSigma (SchroderPath n) _ inferInstance
      (fun ω ↦ @Fintype.decidablePiFintype (Fin ω.steps.length) _
        (fun j ↦ instDecidableEqSchroderStepLabel (ω.heightBefore j) ω.steps[j]) inferInstance))

end LabelledSchroderPath

/-- An `(A, B; C0)`-labelled `0`-Schröder path of horizontal length `2 * n`. -/
@[ext]
structure LabelledZeroSchroderPath (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C0 : Type u₃)
    (n : ℕ) : Type (max u₁ u₂ u₃) where
  /-- Underlying `0`-Schröder path. -/
  path : ZeroSchroderPath n
  /-- Step label at each step index `j`. -/
  label : ∀ j : Fin path.val.steps.length,
    SchroderStep.Label A B (fun _ ↦ C0) (path.val.heightBefore j) path.val.steps[j]

namespace LabelledZeroSchroderPath

/-- Rise label at step `j`. -/
@[expose]
def riseLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃} {n : ℕ}
    (L : LabelledZeroSchroderPath A B C0 n) (j : Fin L.path.val.steps.length)
    (h : L.path.val.steps[j] = .rise) : A (L.path.val.heightBefore j) :=
  (cast (congrArg (SchroderStep.Label A B (fun _ ↦ C0) (L.path.val.heightBefore j)) h)
    (L.label j)).down

/-- Fall label at step `j`. -/
@[expose]
def fallLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃} {n : ℕ}
    (L : LabelledZeroSchroderPath A B C0 n) (j : Fin L.path.val.steps.length)
    (h : L.path.val.steps[j] = .fall) : B (L.path.val.heightBefore j) :=
  (cast (congrArg (SchroderStep.Label A B (fun _ ↦ C0) (L.path.val.heightBefore j)) h)
    (L.label j)).down

/-- Long-level label at step `j`. -/
@[expose]
def levelLabel {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃} {n : ℕ}
    (L : LabelledZeroSchroderPath A B C0 n) (j : Fin L.path.val.steps.length)
    (h : L.path.val.steps[j] = .longLevel) : C0 :=
  (cast (congrArg (SchroderStep.Label A B (fun _ ↦ C0) (L.path.val.heightBefore j)) h)
    (L.label j)).down

/-- Equivalence to the dependent sigma type over `ZeroSchroderPath n`. -/
@[expose]
def sigmaEquiv (A : ℕ → Type u₁) (B : ℕ → Type u₂) (C0 : Type u₃) (n : ℕ) :
    LabelledZeroSchroderPath A B C0 n ≃
      Σ ω : ZeroSchroderPath n,
        ∀ j : Fin ω.val.steps.length,
          SchroderStep.Label A B (fun _ ↦ C0) (ω.val.heightBefore j) ω.val.steps[j] where
  toFun L := ⟨L.path, L.label⟩; invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem path_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃} {n : ℕ}
    (p : Σ ω : ZeroSchroderPath n,
      ∀ j : Fin ω.val.steps.length,
        SchroderStep.Label A B (fun _ ↦ C0) (ω.val.heightBefore j) ω.val.steps[j]) :
    ((sigmaEquiv A B C0 n).symm p).path = p.1 := rfl

@[simp] theorem label_sigmaEquiv_symm {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃} {n : ℕ}
    (p : Σ ω : ZeroSchroderPath n,
      ∀ j : Fin ω.val.steps.length,
        SchroderStep.Label A B (fun _ ↦ C0) (ω.val.heightBefore j) ω.val.steps[j]) :
    ((sigmaEquiv A B C0 n).symm p).label = p.2 := rfl

/-- `Fintype` instance for `LabelledZeroSchroderPath`. -/
instance instFintype {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [Fintype C0] (n : ℕ) :
    Fintype (LabelledZeroSchroderPath A B C0 n) :=
  @Fintype.ofEquiv _ _ (@Sigma.instFintype (ZeroSchroderPath n) _
    (fun ω ↦ @Pi.instFintype (Fin ω.val.steps.length) _ inferInstance inferInstance
      (fun j ↦ instFintypeSchroderStepLabel (ω.val.heightBefore j) ω.val.steps[j])) inferInstance)
    (sigmaEquiv A B C0 n).symm

/-- `DecidableEq` instance for `LabelledZeroSchroderPath`. -/
instance instDecidableEq {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    [∀ h, DecidableEq (A h)] [∀ h, DecidableEq (B h)] [DecidableEq C0] (n : ℕ) :
    DecidableEq (LabelledZeroSchroderPath A B C0 n) :=
  @Equiv.decidableEq _ _ (sigmaEquiv A B C0 n)
    (@instDecidableEqSigma (ZeroSchroderPath n) _ inferInstance
      (fun ω ↦ @Fintype.decidablePiFintype (Fin ω.val.steps.length) _
        (fun j ↦ instDecidableEqSchroderStepLabel (ω.val.heightBefore j) ω.val.steps[j])
        inferInstance))

end LabelledZeroSchroderPath

end PaperLib.WeightedLatticePath

end
