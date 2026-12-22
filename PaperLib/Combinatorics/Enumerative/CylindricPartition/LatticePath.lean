module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.TakeDrop

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Tactic.Ring

/-!
# Weighted East--North Lattice Paths

Combinatorics of East--North lattice paths on $\mathbb{Z}^2$ weighted by the sum of the
$y$-coordinates of their East steps. A path from $A = (x_0, y_0)$ to $E = (x_1, y_1)$ is encoded
by a list of boolean steps (`false` = East $(+1, 0)$, `true` = North $(0, +1)$) whose endpoint from
$A$ equals $E$.

## Main declarations

- `PaperLib.CylindricPartition.stepDelta`, `PaperLib.CylindricPartition.endPoint`,
  `PaperLib.CylindricPartition.eastHeightSum`: step displacements, cumulative endpoint, and
  East-step height weight for step sequences `List Bool`.
- `PaperLib.CylindricPartition.LatticePath`: structure of East--North lattice paths from `A` to
  `E`, with `Fintype` instance, `vertex`, `vertices`, `head`, `tail`, `append`, `translate`.
- `PaperLib.CylindricPartition.eastHeights`, `PaperLib.CylindricPartition.stepsOfEastHeights`,
  `PaperLib.CylindricPartition.LatticePath.equivMonotone`: canonical bijection between
  `LatticePath A E` and weakly increasing sequences of East-step `y`-heights in `[A.2, E.2]`.
- `PaperLib.CylindricPartition.LatticePath.yMin`, `PaperLib.CylindricPartition.LatticePath.yMax`,
  `PaperLib.CylindricPartition.LatticePath.mem_vertices_iff`: vertical column intervals
  `[yMin P x, yMax P x]` characterizing vertices of a lattice path, together with the discrete
  intermediate value intersection criterion `exists_shared_vertex_of_cross`.
- `PaperLib.CylindricPartition.LatticePath.sum_zpow_eastHeightSum_eq_qBinom`: weighted path
  enumeration identity
  $\sum_{P : A \to E} q^{\mathrm{wt}(P)}
    = q^{(x_1 - x_0) y_0} \binom{x_1 - x_0 + y_1 - y_0}{x_1 - x_0}_q$.

## References

* Duc Tu Dao, Han Mao Kiah, Tuan Thanh Nguyen, *Average Redundancy of Variable-Length Balancing
  Schemes \`{a} la Knuth*, arXiv:2204.13831 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CylindricPartition

/-! ### Step Sequences, Endpoints, and East-Step Weights -/

section StepSeq

/-- Displacement vector of a single step: `false` is East `(1, 0)` and `true` is North `(0, 1)`. -/
@[expose] def stepDelta (b : Bool) : ℤ × ℤ := if b then (0, 1) else (1, 0)

theorem stepDelta_def (b : Bool) : stepDelta b = if b then (0, 1) else (1, 0) := rfl

@[simp, grind =] theorem stepDelta_false : stepDelta false = (1, 0) := rfl

@[simp, grind =] theorem stepDelta_true : stepDelta true = (0, 1) := rfl

/-- Endpoint reached from `A : ℤ × ℤ` by following the step list `s : List Bool`. -/
@[expose] def endPoint (A : ℤ × ℤ) (s : List Bool) : ℤ × ℤ :=
  (A.1 + (s.count false : ℤ), A.2 + (s.count true : ℤ))

theorem endPoint_def (A : ℤ × ℤ) (s : List Bool) :
    endPoint A s = (A.1 + (s.count false : ℤ), A.2 + (s.count true : ℤ)) := rfl

@[simp, grind =] theorem endPoint_nil (A : ℤ × ℤ) : endPoint A [] = A := by simp [endPoint_def]

@[simp, grind =] theorem endPoint_cons_false (A : ℤ × ℤ) (s : List Bool) :
    endPoint A (false :: s) = endPoint (A.1 + 1, A.2) s := by ext <;> simp [endPoint_def]; omega

@[simp, grind =] theorem endPoint_cons_true (A : ℤ × ℤ) (s : List Bool) :
    endPoint A (true :: s) = endPoint (A.1, A.2 + 1) s := by ext <;> simp [endPoint_def]; omega

/-- Stepping by `b :: s` from `A` equals stepping by `s` from `A + stepDelta b`. -/
theorem endPoint_cons (A : ℤ × ℤ) (b : Bool) (s : List Bool) :
    endPoint A (b :: s) = endPoint (A.1 + (stepDelta b).1, A.2 + (stepDelta b).2) s := by
  cases b <;> simp

@[simp, grind =] theorem endPoint_append (A : ℤ × ℤ) (s₁ s₂ : List Bool) :
    endPoint A (s₁ ++ s₂) = endPoint (endPoint A s₁) s₂ := by
  ext <;> simp [endPoint_def, List.count_append] <;> omega

/-- Translating the starting point by `v` translates `endPoint` by `v`. -/
theorem endPoint_translate (A v : ℤ × ℤ) (s : List Bool) :
    endPoint (A.1 + v.1, A.2 + v.2) s = ((endPoint A s).1 + v.1, (endPoint A s).2 + v.2) := by
  ext <;> simp [endPoint_def] <;> omega

/-- Total number of `false` and `true` entries in `s` equals `s.length`. -/
theorem count_false_add_count_true (s : List Bool) :
    s.count false + s.count true = s.length := by
  induction s with | nil => simp | cons b s ih => cases b <;> simp <;> omega

/-- Following East--North steps never decreases the first coordinate. -/
theorem endPoint_le_fst (A : ℤ × ℤ) (s : List Bool) : A.1 ≤ (endPoint A s).1 := by
  simp [endPoint_def]

/-- Following East--North steps never decreases the second coordinate. -/
theorem endPoint_le_snd (A : ℤ × ℤ) (s : List Bool) : A.2 ≤ (endPoint A s).2 := by
  simp [endPoint_def]

/-- Sum of the `y`-coordinates of all East (`false`) steps along the path starting at `A` with
step sequence `s`. -/
@[expose] def eastHeightSum : ℤ × ℤ → List Bool → ℤ
  | _, [] => 0
  | A, false :: s => A.2 + eastHeightSum (A.1 + 1, A.2) s
  | A, true :: s => eastHeightSum (A.1, A.2 + 1) s

theorem eastHeightSum_def (A : ℤ × ℤ) (s : List Bool) :
    eastHeightSum A s = match s with
      | [] => 0
      | false :: t => A.2 + eastHeightSum (A.1 + 1, A.2) t
      | true :: t => eastHeightSum (A.1, A.2 + 1) t := by
  cases s with | nil => rfl | cons b t => cases b <;> rfl

@[simp, grind =] theorem eastHeightSum_nil (A : ℤ × ℤ) : eastHeightSum A [] = 0 := rfl

@[simp, grind =] theorem eastHeightSum_cons_false (A : ℤ × ℤ) (s : List Bool) :
    eastHeightSum A (false :: s) = A.2 + eastHeightSum (A.1 + 1, A.2) s := rfl

@[simp, grind =] theorem eastHeightSum_cons_true (A : ℤ × ℤ) (s : List Bool) :
    eastHeightSum A (true :: s) = eastHeightSum (A.1, A.2 + 1) s := rfl

@[simp, grind =] theorem eastHeightSum_append (A : ℤ × ℤ) (s₁ s₂ : List Bool) :
    eastHeightSum A (s₁ ++ s₂) = eastHeightSum A s₁ + eastHeightSum (endPoint A s₁) s₂ := by
  induction s₁ generalizing A with
  | nil => simp
  | cons b s₁ ih => cases b <;> simp [ih, add_assoc]

/-- Translating `A` by `v` shifts `eastHeightSum A s` by `v.2 * s.count false`. -/
theorem eastHeightSum_translate (A v : ℤ × ℤ) (s : List Bool) :
    eastHeightSum (A.1 + v.1, A.2 + v.2) s = eastHeightSum A s + v.2 * (s.count false : ℤ) := by
  induction s generalizing A with
  | nil => simp
  | cons b s ih =>
    cases b
    · have h1 : (A.1 + v.1 + 1, A.2 + v.2) = ((A.1 + 1) + v.1, A.2 + v.2) := by ext <;> omega
      rw [eastHeightSum_cons_false, h1, ih (A.1 + 1, A.2), eastHeightSum_cons_false,
        List.count_cons_self]
      push_cast; ring
    · have h1 : (A.1 + v.1, A.2 + v.2 + 1) = (A.1 + v.1, (A.2 + 1) + v.2) := by ext <;> omega
      rw [eastHeightSum_cons_true, h1, ih (A.1, A.2 + 1), eastHeightSum_cons_true,
        List.count_cons_of_ne (by decide : true ≠ false)]

/-- `eastHeightSum A s` depends on `A` only through the initial height `A.2`. -/
theorem eastHeightSum_eq_of_snd_eq {A₁ A₂ : ℤ × ℤ} (h : A₁.2 = A₂.2) (s : List Bool) :
    eastHeightSum A₁ s = eastHeightSum A₂ s := by
  have ht := eastHeightSum_translate A₁ (A₂.1 - A₁.1, 0) s
  have hpt : (A₁.1 + (A₂.1 - A₁.1), A₁.2 + 0) = A₂ := by ext <;> omega
  rw [hpt, zero_mul, add_zero] at ht; exact ht.symm

private theorem eastHeightSum_replicate_true (A : ℤ × ℤ) (m : ℕ) :
    eastHeightSum A (List.replicate m true) = 0 := by
  induction m generalizing A with | zero => rfl | succ m ih => rw [List.replicate_succ]; exact ih _

private theorem eastHeightSum_replicate_false (A : ℤ × ℤ) (m : ℕ) :
    eastHeightSum A (List.replicate m false) = (m : ℤ) * A.2 := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, eastHeightSum_cons_false, ih (A.1 + 1, A.2)]; push_cast; ring

/-- List of `y`-coordinates of all East (`false`) steps starting from initial height `y₀`. -/
@[expose] def eastHeights : ℤ → List Bool → List ℤ
  | _, [] => []
  | y₀, false :: s => y₀ :: eastHeights y₀ s
  | y₀, true :: s => eastHeights (y₀ + 1) s

theorem eastHeights_def (y₀ : ℤ) (s : List Bool) :
    eastHeights y₀ s = match s with
      | [] => []
      | false :: t => y₀ :: eastHeights y₀ t
      | true :: t => eastHeights (y₀ + 1) t := by
  cases s with | nil => rfl | cons b t => cases b <;> rfl

@[simp, grind =] theorem eastHeights_nil (y₀ : ℤ) : eastHeights y₀ [] = [] := rfl

@[simp, grind =] theorem eastHeights_cons_false (y₀ : ℤ) (s : List Bool) :
    eastHeights y₀ (false :: s) = y₀ :: eastHeights y₀ s := rfl

@[simp, grind =] theorem eastHeights_cons_true (y₀ : ℤ) (s : List Bool) :
    eastHeights y₀ (true :: s) = eastHeights (y₀ + 1) s := rfl

@[simp, grind =] theorem eastHeights_length (y₀ : ℤ) (s : List Bool) :
    (eastHeights y₀ s).length = s.count false := by
  induction s generalizing y₀ with | nil => simp | cons b s ih => cases b <;> simp [ih]

/-- The sum of `eastHeights A.2 s` equals `eastHeightSum A s`. -/
theorem eastHeights_sum (A : ℤ × ℤ) (s : List Bool) :
    (eastHeights A.2 s).sum = eastHeightSum A s := by
  induction s generalizing A with
  | nil => simp
  | cons b s ih =>
    cases b <;> [exact congrArg (A.2 + ·) (ih (A.1 + 1, A.2)); exact ih (A.1, A.2 + 1)]

/-- Every entry of `eastHeights y₀ s` lies in `[y₀, y₀ + s.count true]`. -/
theorem eastHeights_bounds (y₀ : ℤ) (s : List Bool) :
    ∀ h ∈ eastHeights y₀ s, y₀ ≤ h ∧ h ≤ y₀ + (s.count true : ℤ) := by
  induction s generalizing y₀ with
  | nil => intro h hh; simp at hh
  | cons b s ih =>
    cases b
    · intro h hh; simp only [eastHeights_cons_false, List.mem_cons] at hh
      simp only [List.count_cons_of_ne (by decide : false ≠ true)]
      rcases hh with rfl | hh <;> [omega; exact ih y₀ h hh]
    · intro h hh; simp only [eastHeights_cons_true] at hh; simp only [List.count_cons_self]
      have ⟨h1, h2⟩ := ih (y₀ + 1) h hh; omega

/-- The list `eastHeights y₀ s` is weakly increasing. -/
theorem eastHeights_pairwise_le (y₀ : ℤ) (s : List Bool) :
    (eastHeights y₀ s).Pairwise (· ≤ ·) := by
  induction s generalizing y₀ with
  | nil => simp
  | cons b s ih =>
    cases b
    · simp only [eastHeights_cons_false, List.pairwise_cons]
      exact ⟨fun h hh ↦ (eastHeights_bounds y₀ s h hh).1, ih y₀⟩
    · exact ih (y₀ + 1)

/-- Reconstruct a step sequence from starting height `y₀`, ending height `y₁`, and a list `hs` of
weakly increasing East-step heights in `[y₀, y₁]`. -/
@[expose] def stepsOfEastHeights : ℤ → ℤ → List ℤ → List Bool
  | y₀, y₁, [] => List.replicate (y₁ - y₀).toNat true
  | y₀, y₁, h :: hs => List.replicate (h - y₀).toNat true ++ false :: stepsOfEastHeights h y₁ hs

theorem stepsOfEastHeights_nil (y₀ y₁ : ℤ) :
    stepsOfEastHeights y₀ y₁ [] = List.replicate (y₁ - y₀).toNat true := rfl

theorem stepsOfEastHeights_cons (y₀ y₁ h : ℤ) (hs : List ℤ) :
    stepsOfEastHeights y₀ y₁ (h :: hs) =
      List.replicate (h - y₀).toNat true ++ false :: stepsOfEastHeights h y₁ hs := rfl

private theorem eastHeights_replicate_true_append (y₀ : ℤ) (k : ℕ) (s : List Bool) :
    eastHeights y₀ (List.replicate k true ++ s) = eastHeights (y₀ + (k : ℤ)) s := by
  induction k generalizing y₀ with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, eastHeights_cons_true, ih]; congr 1; omega

/-- `eastHeights y₀` is a left inverse to `stepsOfEastHeights y₀ y₁` on monotone lists `≥ y₀`. -/
theorem eastHeights_stepsOfEastHeights {y₀ y₁ : ℤ} {hs : List ℤ}
    (hpair : hs.Pairwise (· ≤ ·)) (hlo : ∀ h ∈ hs, y₀ ≤ h) :
    eastHeights y₀ (stepsOfEastHeights y₀ y₁ hs) = hs := by
  induction hs generalizing y₀ with
  | nil =>
    rw [stepsOfEastHeights_nil]
    simpa using eastHeights_replicate_true_append y₀ (y₁ - y₀).toNat []
  | cons h hs ih =>
    rw [List.pairwise_cons] at hpair
    rw [stepsOfEastHeights_cons, eastHeights_replicate_true_append]
    have hyh : y₀ ≤ h := hlo h List.mem_cons_self
    rw [show y₀ + ((h - y₀).toNat : ℤ) = h by omega, eastHeights_cons_false]
    exact congrArg (h :: ·) (ih hpair.2 hpair.1)

/-- Number of East (`false`) steps in `stepsOfEastHeights y₀ y₁ hs` equals `hs.length`. -/
theorem count_false_stepsOfEastHeights (y₀ y₁ : ℤ) (hs : List ℤ) :
    (stepsOfEastHeights y₀ y₁ hs).count false = hs.length := by
  induction hs generalizing y₀ with
  | nil => simp [stepsOfEastHeights_nil, List.count_replicate]
  | cons h hs ih => simp [stepsOfEastHeights_cons, List.count_append, List.count_replicate, ih]

/-- Number of North (`true`) steps in `stepsOfEastHeights y₀ y₁ hs` equals `y₁ - y₀`. -/
theorem count_true_stepsOfEastHeights {y₀ y₁ : ℤ} {hs : List ℤ} (hy : y₀ ≤ y₁)
    (hpair : hs.Pairwise (· ≤ ·)) (hb : ∀ h ∈ hs, y₀ ≤ h ∧ h ≤ y₁) :
    ((stepsOfEastHeights y₀ y₁ hs).count true : ℤ) = y₁ - y₀ := by
  induction hs generalizing y₀ with
  | nil =>
    rw [stepsOfEastHeights_nil, List.count_replicate]; simp only [beq_self_eq_true, ↓reduceIte]
    omega
  | cons h hs ih =>
    rw [List.pairwise_cons] at hpair
    have hh := hb h List.mem_cons_self
    have hih := ih hh.2 hpair.2 (fun x hx ↦ ⟨hpair.1 x hx, (hb x (List.mem_cons_of_mem h hx)).2⟩)
    rw [stepsOfEastHeights_cons, List.count_append, List.count_replicate,
      List.count_cons_of_ne (by decide : false ≠ true)]
    simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_add]; omega

/-- Reconstructing steps from `eastHeights y₀ s` recovers `s`. -/
theorem stepsOfEastHeights_eastHeights (y₀ : ℤ) (s : List Bool) :
    stepsOfEastHeights y₀ (y₀ + (s.count true : ℤ)) (eastHeights y₀ s) = s := by
  induction s generalizing y₀ with
  | nil => simp [stepsOfEastHeights_nil]
  | cons b s ih =>
    cases b
    · simp only [eastHeights_cons_false, List.count_cons_of_ne (by decide : false ≠ true),
        stepsOfEastHeights_cons, sub_self, Int.toNat_zero, List.replicate_zero, List.nil_append]
      exact congrArg (false :: ·) (ih y₀)
    · simp only [eastHeights_cons_true, List.count_cons_self]
      have hih := ih (y₀ + 1)
      rw [show y₀ + 1 + (s.count true : ℤ) = y₀ + ((s.count true + 1 : ℕ) : ℤ) by omega] at hih
      cases hs : eastHeights (y₀ + 1) s with
      | nil =>
        rw [hs] at hih; simp only [stepsOfEastHeights_nil] at hih ⊢
        rw [show (y₀ + ((s.count true + 1 : ℕ) : ℤ) - y₀).toNat =
          (y₀ + ((s.count true + 1 : ℕ) : ℤ) - (y₀ + 1)).toNat + 1 by omega,
          List.replicate_succ, hih]
      | cons h t =>
        rw [hs] at hih
        have hh_ge : y₀ + 1 ≤ h :=
          (eastHeights_bounds (y₀ + 1) s h (by rw [hs]; exact List.mem_cons_self)).1
        simp only [stepsOfEastHeights_cons] at hih ⊢
        rw [show (h - y₀).toNat = (h - (y₀ + 1)).toNat + 1 by omega,
          List.replicate_succ, List.cons_append, hih]

end StepSeq

/-! ### East--North Lattice Paths -/

/-- An East--North lattice path on `ℤ × ℤ` from starting point `A` to ending point `E`,
represented by its sequence of boolean steps (`false` = East, `true` = North). -/
@[ext]
structure LatticePath (A E : ℤ × ℤ) where
  /-- Sequence of East (`false`) and North (`true`) steps. -/
  steps : List Bool
  /-- Following `steps` from `A` reaches `E`. -/
  endPoint_eq : endPoint A steps = E

namespace LatticePath

variable {A B E : ℤ × ℤ}

/-- Decidable equality on `LatticePath A E` inherited from `List Bool`. -/
instance : DecidableEq (LatticePath A E) := fun P Q ↦
  if h : P.steps = Q.steps then isTrue (LatticePath.ext h)
  else isFalse fun hPQ ↦ h (congrArg LatticePath.steps hPQ)

/-- If `LatticePath A E` is inhabited, then `A.1 ≤ E.1`. -/
theorem fst_le (P : LatticePath A E) : A.1 ≤ E.1 := by
  rw [← P.endPoint_eq]; exact endPoint_le_fst A _

/-- If `LatticePath A E` is inhabited, then `A.2 ≤ E.2`. -/
theorem snd_le (P : LatticePath A E) : A.2 ≤ E.2 := by
  rw [← P.endPoint_eq]; exact endPoint_le_snd A _

/-- Total number of East steps along `P` equals `E.1 - A.1`. -/
theorem count_false (P : LatticePath A E) : (P.steps.count false : ℤ) = E.1 - A.1 := by
  have h := congrArg Prod.fst P.endPoint_eq; simp only [endPoint_def] at h; omega

/-- Total number of North steps along `P` equals `E.2 - A.2`. -/
theorem count_true (P : LatticePath A E) : (P.steps.count true : ℤ) = E.2 - A.2 := by
  have h := congrArg Prod.snd P.endPoint_eq; simp only [endPoint_def] at h; omega

/-- Total step count of `P` equals `((E.1 - A.1) + (E.2 - A.2)).toNat`. -/
theorem length_eq (P : LatticePath A E) : P.steps.length = (E.1 - A.1 + (E.2 - A.2)).toNat := by
  have := P.count_false; have := P.count_true; have := count_false_add_count_true P.steps; omega

/-- The `k`-th vertex visited along `P` (`0 ≤ k ≤ P.steps.length`). -/
@[expose] def vertex (P : LatticePath A E) (k : ℕ) : ℤ × ℤ := endPoint A (P.steps.take k)

theorem vertex_def (P : LatticePath A E) (k : ℕ) : P.vertex k = endPoint A (P.steps.take k) := rfl

@[simp, grind =] theorem vertex_zero (P : LatticePath A E) : P.vertex 0 = A := by simp [vertex_def]

@[simp, grind =] theorem vertex_length (P : LatticePath A E) : P.vertex P.steps.length = E := by
  simp [vertex_def, P.endPoint_eq]

/-- Every vertex of `P` has first coordinate at least `A.1`. -/
theorem vertex_le_fst (P : LatticePath A E) (k : ℕ) : A.1 ≤ (P.vertex k).1 := endPoint_le_fst A _

/-- Every vertex of `P` has second coordinate at least `A.2`. -/
theorem vertex_le_snd (P : LatticePath A E) (k : ℕ) : A.2 ≤ (P.vertex k).2 := endPoint_le_snd A _

/-- Every vertex of `P` has first coordinate at most `E.1`. -/
theorem vertex_fst_le_end (P : LatticePath A E) (k : ℕ) : (P.vertex k).1 ≤ E.1 := by
  have hE : (endPoint (P.vertex k) (P.steps.drop k)).1 = E.1 := by
    rw [vertex_def, ← endPoint_append, List.take_append_drop, P.endPoint_eq]
  rw [← hE]; exact endPoint_le_fst _ _

/-- Every vertex of `P` has second coordinate at most `E.2`. -/
theorem vertex_snd_le_end (P : LatticePath A E) (k : ℕ) : (P.vertex k).2 ≤ E.2 := by
  have hE : (endPoint (P.vertex k) (P.steps.drop k)).2 = E.2 := by
    rw [vertex_def, ← endPoint_append, List.take_append_drop, P.endPoint_eq]
  rw [← hE]; exact endPoint_le_snd _ _

/-- Coordinate sum at the `k`-th vertex of `P` equals `A.1 + A.2 + k`. -/
theorem vertex_fst_add_snd (P : LatticePath A E) {k : ℕ} (hk : k ≤ P.steps.length) :
    (P.vertex k).1 + (P.vertex k).2 = A.1 + A.2 + (k : ℤ) := by
  have hlen := count_false_add_count_true (P.steps.take k)
  rw [List.length_take_of_le hk] at hlen; simp only [vertex_def, endPoint_def]; omega

/-- First coordinates are weakly increasing along `P`. -/
theorem vertex_mono_fst (P : LatticePath A E) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (P.vertex k₁).1 ≤ (P.vertex k₂).1 := by
  have htake : P.steps.take k₂ = P.steps.take k₁ ++ (P.steps.take k₂).drop k₁ := by
    rw [← show (P.steps.take k₂).take k₁ = P.steps.take k₁ by
      rw [List.take_take, Nat.min_eq_left h]]
    exact (List.take_append_drop k₁ (P.steps.take k₂)).symm
  rw [vertex_def, vertex_def, htake, endPoint_append]; exact endPoint_le_fst _ _

/-- Second coordinates are weakly increasing along `P`. -/
theorem vertex_mono_snd (P : LatticePath A E) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (P.vertex k₁).2 ≤ (P.vertex k₂).2 := by
  have htake : P.steps.take k₂ = P.steps.take k₁ ++ (P.steps.take k₂).drop k₁ := by
    rw [← show (P.steps.take k₂).take k₁ = P.steps.take k₁ by
      rw [List.take_take, Nat.min_eq_left h]]
    exact (List.take_append_drop k₁ (P.steps.take k₂)).symm
  rw [vertex_def, vertex_def, htake, endPoint_append]; exact endPoint_le_snd _ _

/-- Step relation between consecutive vertices `P.vertex k` and `P.vertex (k + 1)`. -/
theorem vertex_succ (P : LatticePath A E) {k : ℕ} (hk : k < P.steps.length) :
    P.vertex (k + 1) =
      ((P.vertex k).1 + (stepDelta (P.steps[k]'hk)).1,
       (P.vertex k).2 + (stepDelta (P.steps[k]'hk)).2) := by
  rw [vertex_def, vertex_def, List.take_succ_eq_append_getElem hk, endPoint_append]
  cases P.steps[k]'hk <;> simp

/-- `P.vertex` is injective on `[0, P.steps.length]`. -/
theorem vertex_injective_on_le (P : LatticePath A E) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ P.steps.length) (hk₂ : k₂ ≤ P.steps.length)
    (heq : P.vertex k₁ = P.vertex k₂) : k₁ = k₂ := by
  have h1 := P.vertex_fst_add_snd hk₁; have h2 := P.vertex_fst_add_snd hk₂; rw [heq] at h1; omega

/-- Strict monotonicity of any positively weighted linear potential `a * x + b * y` along `P`. -/
theorem potential_strictMono (P : LatticePath A E) {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ ≤ P.steps.length) :
    a * (P.vertex k₁).1 + b * (P.vertex k₁).2 < a * (P.vertex k₂).1 + b * (P.vertex k₂).2 := by
  have hf := P.vertex_mono_fst (le_of_lt h12); have hs := P.vertex_mono_snd (le_of_lt h12)
  have h1 := P.vertex_fst_add_snd (le_trans (le_of_lt h12) hk₂); have h2 := P.vertex_fst_add_snd hk₂
  have hst : (P.vertex k₁).1 < (P.vertex k₂).1 ∨ (P.vertex k₁).2 < (P.vertex k₂).2 := by omega
  rcases hst with _hlt | _hlt <;> nlinarith

/-- Finite set of all vertices visited by `P`. -/
@[expose] def vertices (P : LatticePath A E) : Finset (ℤ × ℤ) :=
  (Finset.range (P.steps.length + 1)).image P.vertex

theorem vertices_def (P : LatticePath A E) :
    P.vertices = (Finset.range (P.steps.length + 1)).image P.vertex := rfl

theorem mem_vertices (P : LatticePath A E) {p : ℤ × ℤ} :
    p ∈ P.vertices ↔ ∃ k ≤ P.steps.length, P.vertex k = p := by
  simp only [vertices_def, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

@[simp] theorem start_mem_vertices (P : LatticePath A E) : A ∈ P.vertices :=
  P.mem_vertices.mpr ⟨0, Nat.zero_le _, P.vertex_zero⟩

@[simp] theorem end_mem_vertices (P : LatticePath A E) : E ∈ P.vertices :=
  P.mem_vertices.mpr ⟨P.steps.length, le_rfl, P.vertex_length⟩

/-- Prefix of `P` up to its `k`-th vertex. -/
@[expose] def head (P : LatticePath A E) (k : ℕ) : LatticePath A (P.vertex k) :=
  ⟨P.steps.take k, rfl⟩

/-- Suffix of `P` starting from its `k`-th vertex. -/
@[expose] def tail (P : LatticePath A E) (k : ℕ) : LatticePath (P.vertex k) E :=
  ⟨P.steps.drop k, by rw [vertex_def, ← endPoint_append, List.take_append_drop, P.endPoint_eq]⟩

/-- Concatenation of two lattice paths `P : LatticePath A B` and `Q : LatticePath B E`. -/
@[expose] def append (P : LatticePath A B) (Q : LatticePath B E) : LatticePath A E :=
  ⟨P.steps ++ Q.steps, by rw [endPoint_append, P.endPoint_eq, Q.endPoint_eq]⟩

/-- Translation of a lattice path by vector `v : ℤ × ℤ`. -/
@[expose] def translate (P : LatticePath A E) (v : ℤ × ℤ) :
    LatticePath (A.1 + v.1, A.2 + v.2) (E.1 + v.1, E.2 + v.2) :=
  ⟨P.steps, by rw [endPoint_translate, P.endPoint_eq]⟩

/-- Translate `P` by `v` and reindex endpoints along `hA` and `hE`. -/
@[expose] def translateCast (P : LatticePath A E) (v : ℤ × ℤ) {A' E' : ℤ × ℤ}
    (hA : (A.1 + v.1, A.2 + v.2) = A') (hE : (E.1 + v.1, E.2 + v.2) = E') :
    LatticePath A' E' :=
  ⟨P.steps, by rw [← hA, ← hE, endPoint_translate, P.endPoint_eq]⟩

@[simp, grind =] theorem head_steps (P : LatticePath A E) (k : ℕ) :
    (P.head k).steps = P.steps.take k := rfl

@[simp, grind =] theorem tail_steps (P : LatticePath A E) (k : ℕ) :
    (P.tail k).steps = P.steps.drop k := rfl

@[simp, grind =] theorem append_steps (P : LatticePath A B) (Q : LatticePath B E) :
    (P.append Q).steps = P.steps ++ Q.steps := rfl

@[simp, grind =] theorem translate_steps (P : LatticePath A E) (v : ℤ × ℤ) :
    (P.translate v).steps = P.steps := rfl

@[simp, grind =] theorem translateCast_steps (P : LatticePath A E) (v : ℤ × ℤ) {A' E' : ℤ × ℤ}
    (hA : (A.1 + v.1, A.2 + v.2) = A') (hE : (E.1 + v.1, E.2 + v.2) = E') :
    (P.translateCast v hA hE).steps = P.steps := rfl

@[simp, grind =] theorem head_append_tail (P : LatticePath A E) (k : ℕ) :
    (P.head k).append (P.tail k) = P := LatticePath.ext (List.take_append_drop k P.steps)

/-- Length of `P.head k` for `k ≤ P.steps.length`. -/
theorem head_length (P : LatticePath A E) {k : ℕ} (hk : k ≤ P.steps.length) :
    (P.head k).steps.length = k := by simp [head_steps, List.length_take_of_le hk]

/-- Vertices of `P.head k` agree with those of `P` up to index `k`. -/
theorem vertex_head (P : LatticePath A E) {k m : ℕ} (hm : m ≤ k) :
    (P.head k).vertex m = P.vertex m := by
  rw [vertex_def, head_steps, List.take_take, Nat.min_eq_left hm, vertex_def]

/-- The `m`-th vertex of `P.tail k` is `P.vertex (k + m)`. -/
theorem vertex_tail (P : LatticePath A E) (k m : ℕ) :
    (P.tail k).vertex m = P.vertex (k + m) := by
  rw [vertex_def, tail_steps, vertex_def, ← endPoint_append, vertex_def, ← List.take_add]

/-- Vertices of `P.translate v` are translated by `v`. -/
theorem vertex_translate (P : LatticePath A E) (v : ℤ × ℤ) (k : ℕ) :
    (P.translate v).vertex k = ((P.vertex k).1 + v.1, (P.vertex k).2 + v.2) := by
  simp only [vertex_def, translate_steps, endPoint_translate]

/-- Membership in `(P.translate v).vertices` shifts coordinates by `-v`. -/
theorem mem_vertices_translate (P : LatticePath A E) (v : ℤ × ℤ) (p : ℤ × ℤ) :
    p ∈ (P.translate v).vertices ↔ (p.1 - v.1, p.2 - v.2) ∈ P.vertices := by
  simp only [mem_vertices, translate_steps, vertex_translate]
  exact ⟨fun ⟨k, hk, hEq⟩ ↦ ⟨k, hk, by
      ext <;> [have := congrArg Prod.fst hEq; have := congrArg Prod.snd hEq] <;> omega⟩,
    fun ⟨k, hk, hEq⟩ ↦ ⟨k, hk, by
      ext <;> [have := congrArg Prod.fst hEq; have := congrArg Prod.snd hEq] <;> omega⟩⟩

/-- Prefix vertices of `P.append Q` coincide with vertices of `P`. -/
theorem vertex_append_left (P : LatticePath A B) (Q : LatticePath B E) {k : ℕ}
    (hk : k ≤ P.steps.length) : (P.append Q).vertex k = P.vertex k := by
  simp only [vertex_def, append_steps, List.take_append_of_le_length hk]

/-- Suffix vertices of `P.append Q` coincide with vertices of `Q`. -/
theorem vertex_append_right (P : LatticePath A B) (Q : LatticePath B E) (k : ℕ) :
    (P.append Q).vertex (P.steps.length + k) = Q.vertex k := by
  rw [vertex_def, append_steps, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, endPoint_append, P.endPoint_eq, vertex_def]

/-- Vertices of `P.append Q` are the union of vertices of `P` and vertices of `Q`. -/
theorem mem_vertices_append (P : LatticePath A B) (Q : LatticePath B E) (p : ℤ × ℤ) :
    p ∈ (P.append Q).vertices ↔ p ∈ P.vertices ∨ p ∈ Q.vertices := by
  simp only [mem_vertices, append_steps, List.length_append]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hle : k ≤ P.steps.length
    · exact Or.inl ⟨k, hle, (vertex_append_left P Q hle).symm⟩
    · exact Or.inr ⟨k - P.steps.length, by omega, by
        rw [← vertex_append_right P Q (k - P.steps.length),
          show P.steps.length + (k - P.steps.length) = k by omega]⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, by omega, vertex_append_left P Q hk⟩
    · exact ⟨P.steps.length + k, by omega, vertex_append_right P Q k⟩

/-- Additivity of `eastHeightSum` under path concatenation `P.append Q`. -/
theorem eastHeightSum_append_path (P : LatticePath A B) (Q : LatticePath B E) :
    eastHeightSum A (P.append Q).steps = eastHeightSum A P.steps + eastHeightSum B Q.steps := by
  rw [append_steps, eastHeightSum_append, P.endPoint_eq]

/-- `Fintype` instance on `LatticePath A E` via injection into `List.Vector Bool n`. -/
noncomputable instance (A E : ℤ × ℤ) : Fintype (LatticePath A E) := by
  classical
  let n : ℕ := (E.1 - A.1 + (E.2 - A.2)).toNat
  let toVec : LatticePath A E → List.Vector Bool n := fun P ↦ ⟨P.steps, P.length_eq⟩
  exact Fintype.ofInjective toVec fun _ _ h ↦ LatticePath.ext (congrArg Subtype.val h)

/-- `LatticePath A E` is empty unless `A.1 ≤ E.1` and `A.2 ≤ E.2`. -/
theorem isEmpty_of_not_le {A E : ℤ × ℤ} (h : ¬ (A.1 ≤ E.1 ∧ A.2 ≤ E.2)) :
    IsEmpty (LatticePath A E) := ⟨fun P ↦ h ⟨P.fst_le, P.snd_le⟩⟩

/-- Unique empty path when `E = A`. -/
@[expose] def nilPath (A : ℤ × ℤ) : LatticePath A A := ⟨[], by simp⟩

@[simp, grind =] theorem nilPath_steps (A : ℤ × ℤ) : (nilPath A).steps = [] := rfl

/-- Every path from `A` to `A` equals `nilPath A`. -/
theorem eq_nilPath (P : LatticePath A A) : P = nilPath A := by
  apply LatticePath.ext
  have hlen := P.length_eq
  simp only [sub_self, add_zero, Int.toNat_zero, List.length_eq_zero_iff] at hlen; exact hlen

/-! ### East-Step Height Profile and Monotone Sequence Bijection -/

/-- The `t`-th East-step `y`-height (`0 ≤ t < (E.1 - A.1).toNat`) of `P`. -/
@[expose] def eastHeight (P : LatticePath A E) (t : Fin (E.1 - A.1).toNat) : ℤ :=
  (eastHeights A.2 P.steps)[t.val]'(by rw [eastHeights_length]; have := P.count_false; omega)

theorem eastHeight_def (P : LatticePath A E) (t : Fin (E.1 - A.1).toNat) :
    P.eastHeight t = (eastHeights A.2 P.steps)[t.val]'(by
      rw [eastHeights_length]; have := P.count_false; omega) := rfl

/-- The East-step height sequence `P.eastHeight` is weakly increasing. -/
theorem eastHeight_mono (P : LatticePath A E) : Monotone P.eastHeight := fun a b hab ↦ by
  simp only [eastHeight_def]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (eastHeights_pairwise_le A.2 P.steps) a.val b.val _ _ hlt

/-- Every East-step height `P.eastHeight t` lies in `[A.2, E.2]`. -/
theorem eastHeight_bounds (P : LatticePath A E) (t : Fin (E.1 - A.1).toNat) :
    A.2 ≤ P.eastHeight t ∧ P.eastHeight t ≤ E.2 := by
  have hmem : P.eastHeight t ∈ eastHeights A.2 P.steps := List.getElem_mem _
  have hb := eastHeights_bounds A.2 P.steps _ hmem
  have := P.count_true; omega

private theorem sum_fin_getElem (l : List ℤ) : ∑ t : Fin l.length, l[t.val] = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∑ t : Fin (a :: l).length, (a :: l)[t.val] =
        ∑ t : Fin (l.length + 1), (a :: l)[t.val]'(by simp [t.isLt]) :=
      Fintype.sum_equiv (finCongr (List.length_cons (a := a) (as := l))) _ _ (fun _ ↦ rfl)
    rw [h1, Fin.sum_univ_succ, List.sum_cons]; exact congrArg (a + ·) ih

/-- Sum of `P.eastHeight` over all East steps equals `eastHeightSum A P.steps`. -/
theorem sum_eastHeight_eq_eastHeightSum (P : LatticePath A E) :
    ∑ t : Fin (E.1 - A.1).toNat, P.eastHeight t = eastHeightSum A P.steps := by
  rw [← eastHeights_sum A P.steps]
  have hlen : (eastHeights A.2 P.steps).length = (E.1 - A.1).toNat := by
    rw [eastHeights_length]; have := P.count_false; omega
  exact (Fintype.sum_equiv (finCongr hlen.symm) _ _ fun _ ↦ rfl).trans (sum_fin_getElem _)

/-- Canonical bijection between `LatticePath A E` (for `A.1 ≤ E.1`, `A.2 ≤ E.2`) and weakly
increasing sequences `h : Fin (E.1 - A.1).toNat → ℤ` bounded in `[A.2, E.2]`. -/
@[expose] def equivMonotone {A E : ℤ × ℤ} (hx : A.1 ≤ E.1) (hy : A.2 ≤ E.2) :
    LatticePath A E ≃
      {h : Fin (E.1 - A.1).toNat → ℤ // Monotone h ∧ ∀ t, A.2 ≤ h t ∧ h t ≤ E.2} where
  toFun P := ⟨P.eastHeight, P.eastHeight_mono, P.eastHeight_bounds⟩
  invFun f :=
    ⟨stepsOfEastHeights A.2 E.2 (List.ofFn f.val), by
      have hpair : (List.ofFn f.val).Pairwise (· ≤ ·) :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
          simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
          exact f.property.1 (le_of_lt hij)
      have hb : ∀ x ∈ List.ofFn f.val, A.2 ≤ x ∧ x ≤ E.2 := fun x hx ↦ by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨t, rfl⟩; exact f.property.2 t
      ext
      · simp only [endPoint_def, count_false_stepsOfEastHeights, List.length_ofFn]; omega
      · simp only [endPoint_def, count_true_stepsOfEastHeights hy hpair hb]; omega⟩
  left_inv P := by
    apply LatticePath.ext; dsimp only
    have hct : A.2 + (P.steps.count true : ℤ) = E.2 := by have := P.count_true; omega
    have hofFn : List.ofFn P.eastHeight = eastHeights A.2 P.steps :=
      List.ext_getElem
        (by simp only [List.length_ofFn, eastHeights_length]; have := P.count_false; omega)
        (fun i h1 h2 ↦ by simp only [List.getElem_ofFn, eastHeight_def])
    rw [hofFn, ← hct, stepsOfEastHeights_eastHeights]
  right_inv f := by
    apply Subtype.ext; funext t
    have hpair : (List.ofFn f.val).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
        exact f.property.1 (le_of_lt hij)
    have hlo : ∀ x ∈ List.ofFn f.val, A.2 ≤ x := fun x hx ↦ by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨u, rfl⟩; exact (f.property.2 u).1
    simp only [eastHeight_def]
    simp [eastHeights_stepsOfEastHeights (y₁ := E.2) hpair hlo]

@[simp, grind =] theorem equivMonotone_apply {A E : ℤ × ℤ} (hx : A.1 ≤ E.1) (hy : A.2 ≤ E.2)
    (P : LatticePath A E) (t : Fin (E.1 - A.1).toNat) :
    (equivMonotone hx hy P).val t = P.eastHeight t := rfl

/-! ### Column Vertical Intervals and Crossing Criterion -/

/-- Minimum `y`-coordinate attained by `P` at column `x`. -/
@[expose] def yMin (P : LatticePath A E) (x : ℤ) : ℤ :=
  if h : A.1 < x ∧ x ≤ E.1 then P.eastHeight ⟨(x - A.1 - 1).toNat, by omega⟩
  else if x ≤ A.1 then A.2 else E.2

/-- Maximum `y`-coordinate attained by `P` at column `x`. -/
@[expose] def yMax (P : LatticePath A E) (x : ℤ) : ℤ :=
  if h : A.1 ≤ x ∧ x < E.1 then P.eastHeight ⟨(x - A.1).toNat, by omega⟩
  else if E.1 ≤ x then E.2 else A.2

theorem yMin_def (P : LatticePath A E) (x : ℤ) :
    P.yMin x = if h : A.1 < x ∧ x ≤ E.1 then P.eastHeight ⟨(x - A.1 - 1).toNat, by omega⟩
    else if x ≤ A.1 then A.2 else E.2 := rfl

theorem yMax_def (P : LatticePath A E) (x : ℤ) :
    P.yMax x = if h : A.1 ≤ x ∧ x < E.1 then P.eastHeight ⟨(x - A.1).toNat, by omega⟩
    else if E.1 ≤ x then E.2 else A.2 := rfl

/-- At the starting column `A.1`, `P.yMin A.1 = A.2`. -/
theorem yMin_start (P : LatticePath A E) : P.yMin A.1 = A.2 := by simp [yMin_def]

/-- At the ending column `E.1`, `P.yMax E.1 = E.2`. -/
theorem yMax_end (P : LatticePath A E) : P.yMax E.1 = E.2 := by simp [yMax_def]

/-- For every column `x`, `P.yMin x ≤ P.yMax x`. -/
theorem yMin_le_yMax (P : LatticePath A E) (x : ℤ) : P.yMin x ≤ P.yMax x := by
  have := P.fst_le; simp only [yMin_def, yMax_def]
  split_ifs with h1 h2 h3
  · exact P.eastHeight_mono (by simp only [Fin.mk_le_mk]; omega)
  · exact (P.eastHeight_bounds _).2
  · omega
  · exact (P.eastHeight_bounds _).1
  · exact P.snd_le
  · exact le_rfl
  · omega
  · exact le_rfl
  · omega

/-- Horizontal East-step continuity `P.yMin (x + 1) = P.yMax x` for `A.1 ≤ x < E.1`. -/
theorem yMin_succ_eq_yMax (P : LatticePath A E) {x : ℤ} (hx1 : A.1 ≤ x) (hx2 : x < E.1) :
    P.yMin (x + 1) = P.yMax x := by
  rw [yMin_def, yMax_def, dite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨hx1, hx2⟩]
  congr 1; apply Fin.ext; dsimp only; omega

/-- `P.yMin` is weakly increasing on `(-∞, E.1]`. -/
theorem yMin_mono (P : LatticePath A E) {x₁ x₂ : ℤ} (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ E.1) :
    P.yMin x₁ ≤ P.yMin x₂ := by
  have := P.fst_le; simp only [yMin_def]
  split_ifs <;> first | exact P.eastHeight_mono (by simp only [Fin.mk_le_mk]; omega) |
    exact (P.eastHeight_bounds _).1 | exact le_rfl | omega

/-- `P.yMax` is weakly increasing on `[A.1, E.1]`. -/
theorem yMax_mono (P : LatticePath A E) {x₁ x₂ : ℤ} (h1 : A.1 ≤ x₁) (h12 : x₁ ≤ x₂)
    (h2 : x₂ ≤ E.1) : P.yMax x₁ ≤ P.yMax x₂ := by
  simp only [yMax_def]
  split_ifs <;> first | exact P.eastHeight_mono (by simp only [Fin.mk_le_mk]; omega) |
    exact (P.eastHeight_bounds _).2 | exact le_rfl | omega

private theorem eastHeights_translate (y₀ d : ℤ) (s : List Bool) :
    eastHeights (y₀ + d) s = (eastHeights y₀ s).map (· + d) := by
  induction s generalizing y₀ with
  | nil => simp
  | cons b s ih =>
    cases b <;> [simp only [eastHeights_cons_false, List.map_cons, ih];
      simp only [eastHeights_cons_true, show y₀ + d + 1 = y₀ + 1 + d by omega, ih]]

/-- Translating `P` by `v` shifts every East-step height by `v.2`. -/
theorem eastHeight_translate (P : LatticePath A E) (v : ℤ × ℤ)
    (t : Fin ((E.1 + v.1) - (A.1 + v.1)).toNat) :
    (P.translate v).eastHeight t = P.eastHeight ⟨t.val, by have := t.isLt; omega⟩ + v.2 := by
  simp only [eastHeight_def, translate_steps, eastHeights_translate, List.getElem_map]

/-- Translation formula `(P.translate v).yMin (x + v.1) = P.yMin x + v.2`. -/
theorem yMin_translate (P : LatticePath A E) (v : ℤ × ℤ) (x : ℤ) :
    (P.translate v).yMin (x + v.1) = P.yMin x + v.2 := by
  simp only [yMin_def]; split_ifs <;> try omega
  rw [P.eastHeight_translate v ⟨(x + v.1 - (A.1 + v.1) - 1).toNat, by omega⟩]
  congr 2; apply Fin.ext; dsimp only; omega

/-- Translation formula `(P.translate v).yMax (x + v.1) = P.yMax x + v.2`. -/
theorem yMax_translate (P : LatticePath A E) (v : ℤ × ℤ) (x : ℤ) :
    (P.translate v).yMax (x + v.1) = P.yMax x + v.2 := by
  simp only [yMax_def]; split_ifs <;> try omega
  rw [P.eastHeight_translate v ⟨(x + v.1 - (A.1 + v.1)).toNat, by omega⟩]
  congr 2; apply Fin.ext; dsimp only; omega

private theorem eastHeights_append (y₀ : ℤ) (s₁ s₂ : List Bool) :
    eastHeights y₀ (s₁ ++ s₂) =
      eastHeights y₀ s₁ ++ eastHeights (y₀ + (s₁.count true : ℤ)) s₂ := by
  induction s₁ generalizing y₀ with
  | nil => simp
  | cons b s₁ ih =>
    cases b
    · simp only [List.cons_append, eastHeights_cons_false,
        List.count_cons_of_ne (by decide : false ≠ true), ih]
    · simp only [List.cons_append, eastHeights_cons_true, List.count_cons_self, ih]; congr 2; omega

/-- Every vertex `(x, y)` of `P` satisfies `A.1 ≤ x ≤ E.1` and `P.yMin x ≤ y ≤ P.yMax x`. -/
theorem mem_vertices_bounds (P : LatticePath A E) {p : ℤ × ℤ} (hp : p ∈ P.vertices) :
    A.1 ≤ p.1 ∧ p.1 ≤ E.1 ∧ P.yMin p.1 ≤ p.2 ∧ p.2 ≤ P.yMax p.1 := by
  rw [mem_vertices] at hp; rcases hp with ⟨k, _hk, rfl⟩
  have hfst1 : A.1 ≤ (P.vertex k).1 := P.vertex_le_fst k
  have hfst2 : (P.vertex k).1 ≤ E.1 := P.vertex_fst_le_end k
  set s₁ := P.steps.take k; set s₂ := P.steps.drop k
  have hs : P.steps = s₁ ++ s₂ := (List.take_append_drop k P.steps).symm
  have hsplit : eastHeights A.2 P.steps =
      eastHeights A.2 s₁ ++ eastHeights (A.2 + (s₁.count true : ℤ)) s₂ := by
    conv_lhs => rw [hs]; exact eastHeights_append A.2 s₁ s₂
  have hv1 : (P.vertex k).1 = A.1 + (s₁.count false : ℤ) := rfl
  have hv2 : (P.vertex k).2 = A.2 + (s₁.count true : ℤ) := rfl
  refine ⟨hfst1, hfst2, ?_, ?_⟩
  · simp only [yMin_def]; split_ifs with h1 h2
    · set idx : ℕ := ((P.vertex k).1 - A.1 - 1).toNat
      have hidx_lt : idx < (eastHeights A.2 s₁).length := by rw [eastHeights_length]; omega
      have hget : P.eastHeight ⟨idx, by omega⟩ = (eastHeights A.2 s₁)[idx]'hidx_lt := by
        simp only [eastHeight_def]
        have hlen_app : idx < (eastHeights A.2 s₁ ++
            eastHeights (A.2 + (s₁.count true : ℤ)) s₂).length := by rw [List.length_append]; omega
        simpa [hsplit] using List.getElem_append_left
          (bs := eastHeights (A.2 + (s₁.count true : ℤ)) s₂) hidx_lt (h' := hlen_app)
      rw [hget]; have := eastHeights_bounds A.2 s₁ _ (List.getElem_mem hidx_lt); omega
    · exact P.vertex_le_snd k
    · omega
  · simp only [yMax_def]; split_ifs with h1 h2
    · set idx : ℕ := ((P.vertex k).1 - A.1).toNat
      have hlen1 : (eastHeights A.2 s₁).length = idx := by rw [eastHeights_length]; omega
      have hlen2 : 0 < (eastHeights (A.2 + (s₁.count true : ℤ)) s₂).length := by
        rw [eastHeights_length]; have := P.count_false
        have hcf_app : P.steps.count false = s₁.count false + s₂.count false := by
          conv_lhs => rw [hs]; exact List.count_append
        omega
      have hget : P.eastHeight ⟨idx, by omega⟩ =
          (eastHeights (A.2 + (s₁.count true : ℤ)) s₂)[0]'hlen2 := by
        simp only [eastHeight_def]
        have hlen_app : idx < (eastHeights A.2 s₁ ++
            eastHeights (A.2 + (s₁.count true : ℤ)) s₂).length := by rw [List.length_append]; omega
        have hright := List.getElem_append_right (as := eastHeights A.2 s₁)
          (bs := eastHeights (A.2 + (s₁.count true : ℤ)) s₂) (i := idx) (by omega) (h₂ := hlen_app)
        simp only [hlen1, Nat.sub_self] at hright; simpa [hsplit] using hright
      rw [hget]
      have := eastHeights_bounds (A.2 + (s₁.count true : ℤ)) s₂ _ (List.getElem_mem hlen2); omega
    · exact P.vertex_snd_le_end k
    · omega

/-- Exact characterization of the vertex set of `P`: a grid point `(x, y)` lies on `P` if and only
if `A.1 ≤ x ≤ E.1` and `P.yMin x ≤ y ≤ P.yMax x`. -/
theorem mem_vertices_iff (P : LatticePath A E) (p : ℤ × ℤ) :
    p ∈ P.vertices ↔ A.1 ≤ p.1 ∧ p.1 ≤ E.1 ∧ P.yMin p.1 ≤ p.2 ∧ p.2 ≤ P.yMax p.1 := by
  refine ⟨P.mem_vertices_bounds, ?_⟩
  rintro ⟨hx1, hx2, hy1, hy2⟩
  have hex : ∃ k ≤ P.steps.length, p.1 ≤ (P.vertex k).1 := ⟨P.steps.length, le_rfl, by simp [hx2]⟩
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : k₀ ≤ P.steps.length ∧ p.1 ≤ (P.vertex k₀).1 := Nat.find_spec hex
  have hv_fst : (P.vertex k₀).1 = p.1 := by
    by_cases hk0 : k₀ = 0
    · rw [hk0, vertex_zero] at hk₀_spec ⊢; omega
    · have hprev_lt : (P.vertex (k₀ - 1)).1 < p.1 := by
        have hnot := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
        push Not at hnot; exact hnot (by omega)
      have hstep := P.vertex_succ (k := k₀ - 1) (by omega)
      rw [show k₀ - 1 + 1 = k₀ by omega] at hstep
      have : (P.vertex k₀).1 ≤ (P.vertex (k₀ - 1)).1 + 1 := by
        rw [hstep]; cases P.steps[k₀ - 1]'(by omega) <;> simp
      omega
  have hv_y_le : (P.vertex k₀).2 ≤ p.2 := by
    by_cases hk0 : k₀ = 0
    · have hA1 : p.1 = A.1 := by rw [← hv_fst, hk0, vertex_zero]
      rw [hk0, vertex_zero]; rw [hA1, yMin_start] at hy1; exact hy1
    · have hprev_lt : (P.vertex (k₀ - 1)).1 < p.1 := by
        have hnot := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
        push Not at hnot; exact hnot (by omega)
      have hstep := P.vertex_succ (k := k₀ - 1) (by omega)
      rw [show k₀ - 1 + 1 = k₀ by omega] at hstep
      have hfalse : P.steps[k₀ - 1]'(by omega) = false := by
        cases h : P.steps[k₀ - 1]'(by omega)
        · rfl
        · rw [h, stepDelta_true] at hstep
          have := congrArg Prod.fst hstep; dsimp only at this; omega
      rw [hfalse, stepDelta_false] at hstep
      have hprev_fst : (P.vertex (k₀ - 1)).1 = p.1 - 1 := by
        have := congrArg Prod.fst hstep; dsimp only at this; omega
      have hprev_snd : (P.vertex (k₀ - 1)).2 = (P.vertex k₀).2 := by
        have := congrArg Prod.snd hstep; dsimp only at this; omega
      have hbd_prev := P.mem_vertices_bounds (P.mem_vertices.mpr ⟨k₀ - 1, by omega, rfl⟩)
      rw [hprev_fst, hprev_snd] at hbd_prev
      have hstep_y : P.yMax (p.1 - 1) = P.yMin p.1 := by
        simpa [sub_add_cancel] using (P.yMin_succ_eq_yMax (x := p.1 - 1) (by omega) (by omega)).symm
      omega
  set d : ℕ := (p.2 - (P.vertex k₀).2).toNat
  have hkd_le : k₀ + d ≤ P.steps.length := by
    have := P.vertex_fst_add_snd hk₀_spec.1; have := P.length_eq
    have hbd := P.yMax_mono hx1 hx2 le_rfl; rw [yMax_end] at hbd; omega
  have hwalk : ∀ m ≤ d, P.vertex (k₀ + m) = (p.1, (P.vertex k₀).2 + (m : ℤ)) := by
    intro m hm
    induction m with
    | zero => ext <;> [exact hv_fst; simp]
    | succ m ihm =>
      have hlt : k₀ + m < P.steps.length := by omega
      have hstep := P.vertex_succ hlt; rw [ihm (by omega)] at hstep
      cases hb : P.steps[k₀ + m]'hlt
      · exfalso; rw [hb, stepDelta_false] at hstep
        have hbd_next := P.mem_vertices_bounds (P.mem_vertices.mpr ⟨k₀ + m + 1, by omega, rfl⟩)
        rw [hstep] at hbd_next; dsimp only at hbd_next
        have := P.yMin_succ_eq_yMax hx1 (show p.1 < E.1 by omega); omega
      · rw [hb, stepDelta_true] at hstep
        rw [show k₀ + (m + 1) = k₀ + m + 1 by omega, hstep]; ext <;> dsimp only <;> omega
  refine P.mem_vertices.mpr ⟨k₀ + d, hkd_le, ?_⟩
  rw [hwalk d le_rfl]; ext
  · rfl
  · dsimp only; omega

/-- Discrete intermediate value theorem for two East--North paths whose starting points and ending
points are strictly swapped in NW/SE order: if `A₁.1 < A₂.1`, `A₂.2 < A₁.2`, `E₂.1 < E₁.1`, and
`E₁.2 < E₂.2`, then `P₁` and `P₂` share at least one vertex. -/
theorem exists_shared_vertex_of_cross {A₁ E₁ A₂ E₂ : ℤ × ℤ}
    (P₁ : LatticePath A₁ E₁) (P₂ : LatticePath A₂ E₂)
    (hA1 : A₁.1 < A₂.1) (hA2 : A₂.2 < A₁.2)
    (hE1 : E₂.1 < E₁.1) (hE2 : E₁.2 < E₂.2) :
    ∃ p : ℤ × ℤ, p ∈ P₁.vertices ∧ p ∈ P₂.vertices := by
  have hA2_le_E2 : A₂.1 ≤ E₂.1 := P₂.fst_le
  have hstart : P₂.yMin A₂.1 < P₁.yMin A₂.1 := by
    have h1 := P₁.yMin_mono (le_of_lt hA1) (by omega); rw [P₁.yMin_start] at h1
    rw [P₂.yMin_start]; omega
  have hend : P₁.yMax E₂.1 < P₂.yMax E₂.1 := by
    have h1 := P₁.yMax_mono (by omega) (le_of_lt hE1) le_rfl; rw [P₁.yMax_end] at h1
    rw [P₂.yMax_end]; omega
  set span : ℕ := (E₂.1 - A₂.1).toNat
  have hex : ∃ m ≤ span, P₁.yMin (A₂.1 + (m : ℤ)) ≤ P₂.yMax (A₂.1 + (m : ℤ)) :=
    ⟨span, le_rfl, by
      rw [show A₂.1 + (span : ℤ) = E₂.1 by omega]
      exact le_trans (P₁.yMin_le_yMax _) (le_of_lt hend)⟩
  classical
  let m₀ : ℕ := Nat.find hex
  have hm₀ : m₀ ≤ span ∧ P₁.yMin (A₂.1 + (m₀ : ℤ)) ≤ P₂.yMax (A₂.1 + (m₀ : ℤ)) := Nat.find_spec hex
  set x₀ : ℤ := A₂.1 + (m₀ : ℤ)
  have hx₀_1 : A₁.1 ≤ x₀ ∧ x₀ ≤ E₁.1 := by omega
  have hx₀_2 : A₂.1 ≤ x₀ ∧ x₀ ≤ E₂.1 := by omega
  have hoverlap : P₂.yMin x₀ ≤ P₁.yMax x₀ := by
    by_cases hm0 : m₀ = 0
    · rw [show x₀ = A₂.1 by omega]; exact le_trans (le_of_lt hstart) (P₁.yMin_le_yMax _)
    · have hprev_not := Nat.find_min hex (show m₀ - 1 < m₀ by omega); push Not at hprev_not
      have hprev : P₂.yMax (x₀ - 1) < P₁.yMin (x₀ - 1) := by
        simpa [show A₂.1 + ((m₀ - 1 : ℕ) : ℤ) = x₀ - 1 by omega] using hprev_not (by omega)
      have h2 := P₂.yMin_succ_eq_yMax (x := x₀ - 1) (by omega) (by omega); rw [sub_add_cancel] at h2
      have := P₁.yMin_le_yMax (x₀ - 1)
      have := P₁.yMax_mono (x₁ := x₀ - 1) (x₂ := x₀) (by omega) (by omega) (by omega); omega
  refine ⟨(x₀, max (P₁.yMin x₀) (P₂.yMin x₀)), ?_, ?_⟩
  · rw [P₁.mem_vertices_iff]
    exact ⟨hx₀_1.1, hx₀_1.2, le_max_left _ _, max_le (P₁.yMin_le_yMax _) hoverlap⟩
  · rw [P₂.mem_vertices_iff]
    exact ⟨hx₀_2.1, hx₀_2.2, le_max_right _ _, max_le hm₀.2 (P₂.yMin_le_yMax _)⟩

/-! ### Weighted Enumeration and Gaussian $q$-Binomial Identity -/

private theorem sum_zpow_eastHeightSum_eq_qBinom_aux {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) :
    ∀ n : ℕ, ∀ {A E : ℤ × ℤ}, A.1 ≤ E.1 → A.2 ≤ E.2 →
      ((E.1 - A.1) + (E.2 - A.2)).toNat = n →
      ∑ P : LatticePath A E, q ^ (eastHeightSum A P.steps) =
        q ^ ((E.1 - A.1) * A.2) * QAnalogue.qBinom q n (E.1 - A.1).toNat := by
  intro n
  induction n with
  | zero =>
    intro A E hx hy hn
    have hEq : A = E := by ext <;> omega
    rcases hEq with rfl
    have huniq : (Finset.univ : Finset (LatticePath A A)) = {nilPath A} := by
      ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact eq_nilPath P
    rw [huniq, Finset.sum_singleton, nilPath_steps, eastHeightSum_nil, sub_self, zero_mul,
      zpow_zero, one_mul, Int.toNat_zero, QAnalogue.qBinom_zero_right]
  | succ n ih =>
    intro A E hx hy hn
    set dx : ℕ := (E.1 - A.1).toNat; set dy : ℕ := (E.2 - A.2).toNat
    have hdx_int : (dx : ℤ) = E.1 - A.1 := by omega
    have hdy_int : (dy : ℤ) = E.2 - A.2 := by omega
    have hdxdy : dx + dy = n + 1 := by omega
    rcases Nat.eq_zero_or_pos dx with hdx0 | hdxpos
    · have hE1 : E.1 = A.1 := by omega
      have huniq : ∀ P : LatticePath A E, P.steps = List.replicate dy true := fun P ↦ by
        have := P.count_false; have := P.length_eq
        refine List.eq_replicate_iff.mpr ⟨by omega, fun b hb ↦ ?_⟩
        cases b
        · exact False.elim (by have := List.count_pos_iff.mpr hb; omega)
        · rfl
      let P0 : LatticePath A E := ⟨List.replicate dy true, by
        ext <;> simp only [endPoint_def, List.count_replicate] <;> [simp [hE1]; (simp; omega)]⟩
      have huniv : (Finset.univ : Finset (LatticePath A E)) = {P0} := by
        ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact LatticePath.ext (huniq P)
      rw [huniv, Finset.sum_singleton, eastHeightSum_replicate_true, zpow_zero,
        ← hdx_int, hdx0, Nat.cast_zero, zero_mul, zpow_zero, one_mul, QAnalogue.qBinom_zero_right]
    rcases Nat.eq_zero_or_pos dy with hdy0 | hdypos
    · have hE2 : E.2 = A.2 := by omega
      have huniq : ∀ P : LatticePath A E, P.steps = List.replicate dx false := fun P ↦ by
        have := P.count_true; have := P.length_eq
        refine List.eq_replicate_iff.mpr ⟨by omega, fun b hb ↦ ?_⟩
        cases b
        · rfl
        · exact False.elim (by have := List.count_pos_iff.mpr hb; omega)
      let P0 : LatticePath A E := ⟨List.replicate dx false, by
        ext <;> simp only [endPoint_def, List.count_replicate] <;> [(simp; omega); simp [hE2]]⟩
      have huniv : (Finset.univ : Finset (LatticePath A E)) = {P0} := by
        ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact LatticePath.ext (huniq P)
      rw [huniv, Finset.sum_singleton, eastHeightSum_replicate_false, hdx_int,
        show n + 1 = dx by omega, QAnalogue.qBinom_self, mul_one]
    let A_E : ℤ × ℤ := (A.1 + 1, A.2); let A_N : ℤ × ℤ := (A.1, A.2 + 1)
    let splitEquiv : LatticePath A E ≃ LatticePath A_E E ⊕ LatticePath A_N E :=
      { toFun := fun P ↦ match hs : P.steps with
          | [] => False.elim (by have := P.length_eq; rw [hs] at this; simp at this; omega)
          | false :: t => Sum.inl ⟨t, by simpa [A_E, hs] using P.endPoint_eq⟩
          | true :: t => Sum.inr ⟨t, by simpa [A_N, hs] using P.endPoint_eq⟩
        invFun := fun s ↦ match s with
          | Sum.inl Q => ⟨false :: Q.steps, by simpa [A_E] using Q.endPoint_eq⟩
          | Sum.inr Q => ⟨true :: Q.steps, by simpa [A_N] using Q.endPoint_eq⟩
        left_inv := fun ⟨s, hs⟩ ↦ by
          cases s with
          | nil =>
            have := congrArg Prod.fst hs; have := congrArg Prod.snd hs
            simp only [endPoint_nil] at *; omega
          | cons b t => cases b <;> rfl
        right_inv := fun s ↦ by rcases s with Q | Q <;> rfl }
    have hsum_split :
        ∑ P : LatticePath A E, q ^ (eastHeightSum A P.steps) =
          (∑ Q : LatticePath A_E E, q ^ (A.2 + eastHeightSum A_E Q.steps)) +
          (∑ Q : LatticePath A_N E, q ^ (eastHeightSum A_N Q.steps)) := by
      have heq := Fintype.sum_equiv splitEquiv
        (fun P : LatticePath A E ↦ q ^ (eastHeightSum A P.steps))
        (fun s : LatticePath A_E E ⊕ LatticePath A_N E ↦ match s with
          | Sum.inl Q => q ^ (A.2 + eastHeightSum A_E Q.steps)
          | Sum.inr Q => q ^ (eastHeightSum A_N Q.steps))
        (fun ⟨s, hs⟩ ↦ by
          cases s with
          | nil =>
            have := congrArg Prod.fst hs; have := congrArg Prod.snd hs
            simp only [endPoint_nil] at *; omega
          | cons b t => cases b <;> rfl)
      rw [heq, Fintype.sum_sum_type]
    have hAE : ∑ Q : LatticePath A_E E, q ^ (A.2 + eastHeightSum A_E Q.steps) =
        q ^ ((E.1 - A.1) * A.2) * QAnalogue.qBinom q n (dx - 1) := by
      have hfactor : ∑ Q : LatticePath A_E E, q ^ (A.2 + eastHeightSum A_E Q.steps) =
          q ^ A.2 * ∑ Q : LatticePath A_E E, q ^ (eastHeightSum A_E Q.steps) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q _ ↦ zpow_add₀ hq0 A.2 _
      rw [hfactor, ih (A := A_E) (E := E) (by simp [A_E]; omega) (by simp [A_E]; omega)
        (by simp [A_E]; omega), show (E.1 - A_E.1).toNat = dx - 1 by simp [A_E]; omega,
        ← mul_assoc, ← zpow_add₀ hq0]
      congr 2; simp only [A_E]; ring
    have hAN : ∑ Q : LatticePath A_N E, q ^ (eastHeightSum A_N Q.steps) =
        q ^ ((E.1 - A.1) * A.2) * (q ^ dx * QAnalogue.qBinom q n dx) := by
      rw [ih (A := A_N) (E := E) (by simp [A_N]; omega) (by simp [A_N]; omega)
        (by simp [A_N]; omega), show (E.1 - A_N.1).toNat = dx by simp [A_N]; omega,
        ← mul_assoc, ← zpow_natCast q dx, ← zpow_add₀ hq0]
      congr 2; simp only [A_N, hdx_int]; ring
    rw [hsum_split, hAE, hAN, ← mul_add, add_comm]
    obtain ⟨dx', hdx'⟩ : ∃ dx', dx = dx' + 1 := ⟨dx - 1, by omega⟩
    rw [hdx', Nat.add_sub_cancel, QAnalogue.qBinom_succ_succ]

/-- Weighted enumeration of East--North lattice paths from `A` to `E` by `q ^ eastHeightSum`:
when `A.1 ≤ E.1` and `A.2 ≤ E.2`, the sum equals
`q ^ ((E.1 - A.1) * A.2) * QAnalogue.qBinom q ((E.1 - A.1 + (E.2 - A.2)).toNat) (E.1 - A.1).toNat`.
-/
theorem sum_zpow_eastHeightSum_eq_qBinom {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    {A E : ℤ × ℤ} (hx : A.1 ≤ E.1) (hy : A.2 ≤ E.2) :
    ∑ P : LatticePath A E, q ^ (eastHeightSum A P.steps) =
      q ^ ((E.1 - A.1) * A.2) *
        QAnalogue.qBinom q ((E.1 - A.1) + (E.2 - A.2)).toNat (E.1 - A.1).toNat :=
  sum_zpow_eastHeightSum_eq_qBinom_aux hq0 _ hx hy rfl

/-- When `A.1 > E.1` or `A.2 > E.2`, there are no East--North lattice paths from `A` to `E`, so
the weighted sum vanishes. -/
theorem sum_zpow_eastHeightSum_eq_zero_of_not_le {K : Type*} [Field K] (q : K)
    {A E : ℤ × ℤ} (h : ¬ (A.1 ≤ E.1 ∧ A.2 ≤ E.2)) :
    ∑ P : LatticePath A E, q ^ (eastHeightSum A P.steps) = 0 := by
  have : IsEmpty (LatticePath A E) := isEmpty_of_not_le h
  exact Fintype.sum_empty _

end LatticePath

end PaperLib.CylindricPartition
