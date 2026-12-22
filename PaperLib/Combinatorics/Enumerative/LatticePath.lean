module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearly Bounded Lattice Paths, Reversal Equivalences, and Run-Block Statistics

This module develops domain-agnostic enumerative and bijective infrastructure for lattice paths in
$\mathbb{Z}^2$ whose prefix vertices remain in a closed integer half-plane $a x + b y \ge c$:

- **Endpoint calculus and half-plane paths (`pathEnd`, `IsLinearBoundedLatticePath`,
  `IsNonnegLatticePath`, `latticePathSet`, `latticePathFinset`)**: recursive cumulative endpoints
  and sum characterization, subpath concatenation and axis-return closure for nonnegative-altitude
  paths, and unconditional `Set.Finite` / `Finset` packaging both for finite step sets admitting a
  strictly positive linear functional and for possibly infinite step sets satisfying
  $1 \le s_1$ and $-d \le s_2$.
- **Reversal-and-shear equivalences (`latticePathReversalEquiv`)**: general bijection transferring
  $\mathcal{L}(S; (0, 0), p_1; a, b, 0)$ to $\mathcal{L}(S'; (0, 0), p_1'; a', b', 0)$ via
  $P \mapsto \mathrm{reverse}(P.\mathrm{map}\, f)$ whenever $f, g$ invert between $S$ and $S'$, map
  endpoints consistently, and satisfy $a' f(s)_1 + b' f(s)_2 = -m (a s_1 + b s_2)$ with $m > 0$.
- **Contiguous run-block lengths (`runBlockLengths`)**: maximal nonempty contiguous true-block
  length sequences `List ℕ+` with concatenation splitting across false separators, maximal-prefix
  reduction, and sum conservation.

## Main declarations

- `Combinatorics.pathEnd`, `Combinatorics.pathEnd_eq_sum`, `Combinatorics.pathEnd_translate`,
  `Combinatorics.pathEnd_reverse`: path endpoint and coordinate sum calculus.
- `Combinatorics.IsLinearBoundedLatticePath`, `Combinatorics.IsNonnegLatticePath`,
  `Combinatorics.latticePathSet`, `Combinatorics.nonnegLatticePathSet`,
  `Combinatorics.latticePathFinset`, `Combinatorics.nonnegLatticePathFinset`: linearly bounded and
  nonnegative-altitude lattice path predicates, sets, and finsets.
- `Combinatorics.finite_latticePathSet_of_finite_steps`,
  `Combinatorics.step_mem_box_of_mem_latticePathSet_of_step_bounds`,
  `Combinatorics.finite_latticePathSet_of_step_bounds`,
  `Combinatorics.finite_nonnegLatticePathSet_of_finite_steps`,
  `Combinatorics.finite_nonnegLatticePathSet_of_step_bounds`: general finiteness criteria without
  decidability or finiteness typeclass assumptions on the ambient step set.
- `Combinatorics.isLinearBoundedLatticePath_reverse_map`, `Combinatorics.latticePathReversalEquiv`,
  `Combinatorics.pathEnd_map_eq_of_linear`, `Combinatorics.card_latticePathFinset_reversalEquiv`:
  unified reversal-plus-step-map equivalence and cardinality equality.
- `Combinatorics.runBlockLengths`, `Combinatorics.runBlockLengths_all_true`,
  `Combinatorics.runBlockLengths_append_cons_false`,
  `Combinatorics.runBlockLengths_all_true_append_cons_false`,
  `Combinatorics.sum_map_runBlockLengths_eq_countP`: maximal contiguous run-block lengths.
- `Combinatorics.exists_latticePath_dyck_and_reversal_witness`: positive, negative, and reversal
  witnesses.

## References

* Jun Yan, *Lattice paths enumerations weighted by ascent lengths*, arXiv:2501.01152 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Path endpoints and coordinate sum calculus -/

section PathEnd

/-- Cumulative endpoint reached in `ℤ × ℤ` starting from `start` and following steps `P`. -/
def pathEnd (start : ℤ × ℤ) : List (ℤ × ℤ) → ℤ × ℤ
  | [] => start
  | s :: ss => pathEnd (start.1 + s.1, start.2 + s.2) ss

/-- Definitional unfolding of `Combinatorics.pathEnd`. -/
theorem pathEnd_def (start : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    pathEnd start P = match P with
      | [] => start
      | s :: ss => pathEnd (start.1 + s.1, start.2 + s.2) ss := by
  cases P <;> rfl

/-- Endpoint of the empty step list from `start` is `start`. -/
@[simp, grind =]
theorem pathEnd_nil (start : ℤ × ℤ) : pathEnd start [] = start := rfl

/-- Prepending a step translates the starting vertex for the remaining steps. -/
@[simp, grind =]
theorem pathEnd_cons (start s : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    pathEnd start (s :: P) = pathEnd (start.1 + s.1, start.2 + s.2) P := rfl

@[simp, grind =]
theorem pathEnd_singleton (start s : ℤ × ℤ) :
    pathEnd start [s] = (start.1 + s.1, start.2 + s.2) := rfl

/-- Concatenating two step lists composes their endpoints sequentially. -/
@[simp, grind =]
theorem pathEnd_append (start : ℤ × ℤ) (P Q : List (ℤ × ℤ)) :
    pathEnd start (P ++ Q) = pathEnd (pathEnd start P) Q := by
  induction P generalizing start with
  | nil => simp
  | cons s ss ih => simp [ih]

/-- Coordinate sum formula for `Combinatorics.pathEnd`. -/
theorem pathEnd_eq_sum (start : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    pathEnd start P = (start.1 + (P.map Prod.fst).sum, start.2 + (P.map Prod.snd).sum) := by
  induction P generalizing start with
  | nil => simp
  | cons s ss ih =>
    simp only [pathEnd_cons, List.map_cons, List.sum_cons, ih]
    ext <;> dsimp only <;> ring

/-- Translating the starting vertex translates the endpoint identically. -/
theorem pathEnd_translate (start v : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    pathEnd (start.1 + v.1, start.2 + v.2) P =
      ((pathEnd start P).1 + v.1, (pathEnd start P).2 + v.2) := by
  simp only [pathEnd_eq_sum]
  ext <;> dsimp only <;> ring

/-- Reversing the step sequence preserves the total endpoint. -/
@[simp, grind =]
theorem pathEnd_reverse (start : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    pathEnd start P.reverse = pathEnd start P := by
  simp [pathEnd_eq_sum, List.map_reverse]

/-- Shifting the starting vertex to `(0, 0)` expresses `pathEnd start P` as
`start + pathEnd (0, 0) P`. -/
theorem pathEnd_eq_add_pathEnd_zero (start : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    pathEnd start P = (start.1 + (pathEnd (0, 0) P).1, start.2 + (pathEnd (0, 0) P).2) := by
  simp [pathEnd_eq_sum]

/-- If every step in `P` has `1 ≤ wx * s.1 + wy * s.2`, then `(P.length : ℤ)` is bounded above by
the linear weight of the net displacement. -/
theorem length_le_weight_of_forall_pos {S : Set (ℤ × ℤ)} (wx wy : ℤ)
    (hw : ∀ s ∈ S, 1 ≤ wx * s.1 + wy * s.2) {start : ℤ × ℤ} {P : List (ℤ × ℤ)}
    (hP : ∀ s ∈ P, s ∈ S) :
    (P.length : ℤ) ≤
      wx * ((pathEnd start P).1 - start.1) + wy * ((pathEnd start P).2 - start.2) := by
  induction P generalizing start with
  | nil => simp
  | cons s ss ih =>
    have hs := hw s (hP s (by simp))
    have hih := ih (start := (start.1 + s.1, start.2 + s.2)) fun t ht ↦ hP t (by simp [ht])
    simp only [pathEnd_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hdiff :
        wx * ((pathEnd (start.1 + s.1, start.2 + s.2) ss).1 - start.1) +
          wy * ((pathEnd (start.1 + s.1, start.2 + s.2) ss).2 - start.2) =
        (wx * ((pathEnd (start.1 + s.1, start.2 + s.2) ss).1 - (start.1 + s.1)) +
          wy * ((pathEnd (start.1 + s.1, start.2 + s.2) ss).2 - (start.2 + s.2))) +
          (wx * s.1 + wy * s.2) := by ring
    rw [hdiff]
    linarith

end PathEnd

/-! ### Linearly bounded and nonnegative-altitude lattice paths -/

section LatticePathDef

/-- Predicate asserting that `P : List (ℤ × ℤ)` is a lattice path from `start` to `target` using
steps from `S` whose prefix vertices `(x, y)` all satisfy `c ≤ a * x + b * y`. -/
def IsLinearBoundedLatticePath (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ)
    (a b c : ℤ) (P : List (ℤ × ℤ)) : Prop :=
  (∀ s ∈ P, s ∈ S) ∧
    pathEnd start P = target ∧
    ∀ Q, Q <+: P → c ≤ a * (pathEnd start Q).1 + b * (pathEnd start Q).2

/-- Definitional unfolding of `Combinatorics.IsLinearBoundedLatticePath`. -/
theorem IsLinearBoundedLatticePath_def (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ)
    (a b c : ℤ) (P : List (ℤ × ℤ)) :
    IsLinearBoundedLatticePath S start target a b c P =
      ((∀ s ∈ P, s ∈ S) ∧ pathEnd start P = target ∧
        ∀ Q, Q <+: P → c ≤ a * (pathEnd start Q).1 + b * (pathEnd start Q).2) := rfl

/-- Characterization of `Combinatorics.IsLinearBoundedLatticePath`. -/
theorem isLinearBoundedLatticePath_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {a b c : ℤ} {P : List (ℤ × ℤ)} :
    IsLinearBoundedLatticePath S start target a b c P ↔
      (∀ s ∈ P, s ∈ S) ∧ pathEnd start P = target ∧
        ∀ Q, Q <+: P → c ≤ a * (pathEnd start Q).1 + b * (pathEnd start Q).2 := Iff.rfl

/-- Every step appearing in a linearly bounded lattice path belongs to the allowed step set `S`. -/
theorem IsLinearBoundedLatticePath.step_mem {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {a b c : ℤ} {P : List (ℤ × ℤ)} (h : IsLinearBoundedLatticePath S start target a b c P)
    {s : ℤ × ℤ} (hs : s ∈ P) : s ∈ S := h.1 s hs

/-- A linearly bounded lattice path ends at its specified `target` vertex. -/
theorem IsLinearBoundedLatticePath.pathEnd_eq {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {a b c : ℤ} {P : List (ℤ × ℤ)} (h : IsLinearBoundedLatticePath S start target a b c P) :
    pathEnd start P = target := h.2.1

/-- Every prefix vertex of a linearly bounded lattice path satisfies `c ≤ a * x + b * y`. -/
theorem IsLinearBoundedLatticePath.prefix_bound {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {a b c : ℤ} {P : List (ℤ × ℤ)} (h : IsLinearBoundedLatticePath S start target a b c P)
    {Q : List (ℤ × ℤ)} (hQ : Q <+: P) :
    c ≤ a * (pathEnd start Q).1 + b * (pathEnd start Q).2 := h.2.2 Q hQ

@[simp, grind =]
theorem isLinearBoundedLatticePath_nil_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {a b c : ℤ} :
    IsLinearBoundedLatticePath S start target a b c [] ↔
      start = target ∧ c ≤ a * start.1 + b * start.2 := by
  simp only [isLinearBoundedLatticePath_iff, List.not_mem_nil, IsEmpty.forall_iff,
    forall_const, pathEnd_nil, List.prefix_nil, forall_eq, true_and]

/-- Specialization to nonnegative-altitude lattice paths (`0 ≤ y` at every prefix vertex). -/
def IsNonnegLatticePath (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ) (P : List (ℤ × ℤ)) : Prop :=
  IsLinearBoundedLatticePath S start target 0 1 0 P

/-- Definitional unfolding of `Combinatorics.IsNonnegLatticePath`. -/
theorem IsNonnegLatticePath_def (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    IsNonnegLatticePath S start target P = IsLinearBoundedLatticePath S start target 0 1 0 P := rfl

/-- Characterization of `Combinatorics.IsNonnegLatticePath`. -/
theorem isNonnegLatticePath_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} {P : List (ℤ × ℤ)} :
    IsNonnegLatticePath S start target P ↔
      (∀ s ∈ P, s ∈ S) ∧ pathEnd start P = target ∧ ∀ Q, Q <+: P → 0 ≤ (pathEnd start Q).2 := by
  simp [IsNonnegLatticePath_def, isLinearBoundedLatticePath_iff]

/-- Every step appearing in a nonnegative-altitude lattice path belongs to `S`. -/
theorem IsNonnegLatticePath.step_mem {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} {P : List (ℤ × ℤ)}
    (h : IsNonnegLatticePath S start target P) {s : ℤ × ℤ} (hs : s ∈ P) : s ∈ S :=
  (isNonnegLatticePath_iff.mp h).1 s hs

/-- A nonnegative-altitude lattice path ends at its specified `target` vertex. -/
theorem IsNonnegLatticePath.pathEnd_eq {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} {P : List (ℤ × ℤ)}
    (h : IsNonnegLatticePath S start target P) : pathEnd start P = target :=
  (isNonnegLatticePath_iff.mp h).2.1

/-- Every prefix vertex of a nonnegative-altitude lattice path has nonnegative vertical
coordinate. -/
theorem IsNonnegLatticePath.prefix_nonneg {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {P : List (ℤ × ℤ)} (h : IsNonnegLatticePath S start target P) {Q : List (ℤ × ℤ)}
    (hQ : Q <+: P) :
    0 ≤ (pathEnd start Q).2 :=
  (isNonnegLatticePath_iff.mp h).2.2 Q hQ

@[simp, grind =]
theorem isNonnegLatticePath_nil_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} :
    IsNonnegLatticePath S start target [] ↔ start = target ∧ 0 ≤ start.2 := by
  simp [IsNonnegLatticePath_def]

/-- Horizontal translation invariance of `Combinatorics.IsNonnegLatticePath`. -/
theorem isNonnegLatticePath_translate_fst {S : Set (ℤ × ℤ)} (start target : ℤ × ℤ) (dx : ℤ)
    (P : List (ℤ × ℤ)) :
    IsNonnegLatticePath S (start.1 + dx, start.2) (target.1 + dx, target.2) P ↔
      IsNonnegLatticePath S start target P := by
  have htr : ∀ R : List (ℤ × ℤ),
      pathEnd (start.1 + dx, start.2) R = ((pathEnd start R).1 + dx, (pathEnd start R).2) :=
    fun R ↦ by simpa using pathEnd_translate start (dx, 0) R
  simp only [isNonnegLatticePath_iff, htr, Prod.ext_iff, add_left_inj]

/-- Concatenating two nonnegative-altitude lattice paths yields a nonnegative-altitude path. -/
theorem IsNonnegLatticePath.append {S : Set (ℤ × ℤ)} {start mid target : ℤ × ℤ}
    {P Q : List (ℤ × ℤ)} (hP : IsNonnegLatticePath S start mid P)
    (hQ : IsNonnegLatticePath S mid target Q) :
    IsNonnegLatticePath S start target (P ++ Q) := by
  rw [isNonnegLatticePath_iff]
  refine ⟨fun s hs ↦ ?_, ?_, fun R hR ↦ ?_⟩
  · rcases List.mem_append.mp hs with hsP | hsQ
    · exact hP.step_mem hsP
    · exact hQ.step_mem hsQ
  · rw [pathEnd_append, hP.pathEnd_eq, hQ.pathEnd_eq]
  · obtain ⟨T, hT⟩ := hR
    rcases List.append_eq_append_iff.mp hT with ⟨c, h1, _⟩ | ⟨c, h1, h2⟩
    · exact hP.prefix_nonneg ⟨c, h1.symm⟩
    · rw [h1, pathEnd_append, hP.pathEnd_eq]
      exact hQ.prefix_nonneg ⟨T, h2.symm⟩

/-- A subpath `Q₂` embedded inside a nonnegative-altitude path `Q₁ ++ Q₂ ++ Q₃` starting and
ending at height `0` is itself a nonnegative-altitude path from `(0, 0)` to
`((pathEnd (0, 0) Q₂).1, 0)`. -/
theorem IsNonnegLatticePath.subpath_of_zero {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {Q₁ Q₂ Q₃ : List (ℤ × ℤ)}
    (h : IsNonnegLatticePath S start target (Q₁ ++ Q₂ ++ Q₃))
    (h1 : (pathEnd start Q₁).2 = 0) (h2 : (pathEnd start (Q₁ ++ Q₂)).2 = 0) :
    IsNonnegLatticePath S (0, 0) ((pathEnd (0, 0) Q₂).1, 0) Q₂ := by
  rw [isNonnegLatticePath_iff]
  refine ⟨fun s hs ↦ h.step_mem (by simp [hs]), ?_, fun R hR ↦ ?_⟩
  · have hend := h2
    rw [pathEnd_append, pathEnd_eq_add_pathEnd_zero (pathEnd start Q₁) Q₂, h1, zero_add] at hend
    rw [Prod.mk.injEq]
    exact ⟨rfl, hend⟩
  · obtain ⟨T, rfl⟩ := hR
    have hpref : Q₁ ++ R <+: Q₁ ++ (R ++ T) ++ Q₃ :=
      ⟨T ++ Q₃, by simp [List.append_assoc]⟩
    have hnonneg := h.prefix_nonneg hpref
    rw [pathEnd_append, pathEnd_eq_add_pathEnd_zero (pathEnd start Q₁) R, h1, zero_add] at hnonneg
    exact hnonneg

/-- Set of linearly bounded lattice paths in `S` from `start` to `target`. -/
def latticePathSet (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ) (a b c : ℤ) :
    Set (List (ℤ × ℤ)) :=
  {P | IsLinearBoundedLatticePath S start target a b c P}

/-- Definitional unfolding of `Combinatorics.latticePathSet`. -/
theorem latticePathSet_def (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ) (a b c : ℤ) :
    latticePathSet S start target a b c = {P | IsLinearBoundedLatticePath S start target a b c P} :=
  rfl

@[simp, grind =]
theorem mem_latticePathSet_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} {a b c : ℤ}
    {P : List (ℤ × ℤ)} :
    P ∈ latticePathSet S start target a b c ↔ IsLinearBoundedLatticePath S start target a b c P :=
  Iff.rfl

/-- Set of nonnegative-altitude lattice paths in `S` from `start` to `target`. -/
def nonnegLatticePathSet (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ) : Set (List (ℤ × ℤ)) :=
  latticePathSet S start target 0 1 0

/-- Definitional unfolding of `Combinatorics.nonnegLatticePathSet`. -/
theorem nonnegLatticePathSet_def (S : Set (ℤ × ℤ)) (start target : ℤ × ℤ) :
    nonnegLatticePathSet S start target = latticePathSet S start target 0 1 0 := rfl

@[simp, grind =]
theorem mem_nonnegLatticePathSet_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    {P : List (ℤ × ℤ)} :
    P ∈ nonnegLatticePathSet S start target ↔ IsNonnegLatticePath S start target P :=
  Iff.rfl

end LatticePathDef

/-! ### General finiteness criteria and finset packaging -/

section Finiteness

private theorem finite_list_length_le_of_finite {α : Type*} {F : Set α} (hF : F.Finite)
    (N : ℕ) :
    {L : List α | L.length ≤ N ∧ ∀ x ∈ L, x ∈ F}.Finite := by
  have hSub : Finite F := hF.to_subtype
  refine ((List.finite_length_le F N).image (List.map Subtype.val)).subset ?_
  intro L ⟨hle, hmem⟩
  have hex : ∃ M : List F, M.length ≤ N ∧ M.map Subtype.val = L := by
    clear hSub hF
    induction L generalizing N with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons x xs ih =>
      rcases N with _ | N
      · simp at hle
      · obtain ⟨M, hMlen, hMeq⟩ := ih N (by simpa using hle) fun y hy ↦ hmem y (by simp [hy])
        exact ⟨⟨x, hmem x (by simp)⟩ :: M, by simpa using hMlen, by simp [hMeq]⟩
  obtain ⟨M, hMlen, rfl⟩ := hex
  exact ⟨M, hMlen, rfl⟩

/-- If `S` is finite and admits a strictly positive linear weight on all steps, then
`latticePathSet S start target a b c` is finite. -/
theorem finite_latticePathSet_of_finite_steps {S : Set (ℤ × ℤ)} (hS : S.Finite)
    {wx wy : ℤ} (hw : ∀ s ∈ S, 1 ≤ wx * s.1 + wy * s.2)
    (start target : ℤ × ℤ) (a b c : ℤ) :
    (latticePathSet S start target a b c).Finite := by
  let N : ℕ := (wx * (target.1 - start.1) + wy * (target.2 - start.2)).toNat
  refine (finite_list_length_le_of_finite hS N).subset ?_
  intro P hP
  refine ⟨?_, fun s hs ↦ hP.step_mem hs⟩
  have hle := length_le_weight_of_forall_pos wx wy hw hP.1 (start := start)
  rw [hP.pathEnd_eq] at hle
  omega

/-- Specializing `finite_latticePathSet_of_finite_steps` to nonnegative-altitude paths. -/
theorem finite_nonnegLatticePathSet_of_finite_steps {S : Set (ℤ × ℤ)} (hS : S.Finite)
    {wx wy : ℤ} (hw : ∀ s ∈ S, 1 ≤ wx * s.1 + wy * s.2) (start target : ℤ × ℤ) :
    (nonnegLatticePathSet S start target).Finite :=
  finite_latticePathSet_of_finite_steps hS hw start target 0 1 0

private theorem sum_ge_of_forall_ge {P : List (ℤ × ℤ)} (f : ℤ × ℤ → ℤ) (l : ℤ)
    (hf : ∀ s ∈ P, l ≤ f s) :
    l * (P.length : ℤ) ≤ (P.map f).sum := by
  induction P with
  | nil => simp
  | cons s ss ih =>
    have hs := hf s (by simp)
    have hih := ih fun t ht ↦ hf t (by simp [ht])
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

/-- Even when `S` is infinite, if every step `s ∈ S` satisfies `1 ≤ s.1` and `-(d : ℤ) ≤ s.2`,
every step `s` appearing in any path `P ∈ latticePathSet S start target a b c` belongs to the
finite rectangle
`[1, target.1 - start.1] × [-d, (target.2 - start.2) + d * max (target.1 - start.1) 0]`. -/
theorem step_mem_box_of_mem_latticePathSet_of_step_bounds {S : Set (ℤ × ℤ)} (d : ℕ)
    (hS : ∀ s ∈ S, 1 ≤ s.1 ∧ -(d : ℤ) ≤ s.2)
    {start target : ℤ × ℤ} {a b c : ℤ} {P : List (ℤ × ℤ)}
    (hP : P ∈ latticePathSet S start target a b c) {s : ℤ × ℤ} (hs : s ∈ P) :
    1 ≤ s.1 ∧ s.1 ≤ target.1 - start.1 ∧
      -(d : ℤ) ≤ s.2 ∧ s.2 ≤ (target.2 - start.2) + (d : ℤ) * max (target.1 - start.1) 0 := by
  let N : ℕ := (target.1 - start.1).toNat
  have hN : (N : ℤ) = max (target.1 - start.1) 0 := by dsimp only [N]; omega
  have hlen : P.length ≤ N := by
    have hw := length_le_weight_of_forall_pos 1 0
      (fun t ht ↦ by simpa using (hS t ht).1) hP.1 (start := start)
    rw [hP.pathEnd_eq] at hw
    dsimp only [N]
    omega
  obtain ⟨Q₁, Q₂, hQ⟩ := List.append_of_mem hs
  have hs_bound := hS s (hP.step_mem hs)
  have hend := hP.pathEnd_eq
  rw [pathEnd_eq_sum] at hend
  have hfst : s.1 ≤ target.1 - start.1 := by
    have hQ₁ := sum_ge_of_forall_ge Prod.fst 1 fun t ht ↦
      (hS t (hP.step_mem (by rw [hQ]; exact List.mem_append_left _ ht))).1
    have hQ₂ := sum_ge_of_forall_ge Prod.fst 1 fun t ht ↦
      (hS t (hP.step_mem (by
        rw [hQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)))).1
    have hsum := congrArg Prod.fst hend
    rw [hQ, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum
    dsimp only at hsum
    nlinarith
  have hsnd : s.2 ≤ (target.2 - start.2) + (d : ℤ) * (N : ℤ) := by
    have hQ₁ := sum_ge_of_forall_ge Prod.snd (-(d : ℤ)) fun t ht ↦
      (hS t (hP.step_mem (by rw [hQ]; exact List.mem_append_left _ ht))).2
    have hQ₂ := sum_ge_of_forall_ge Prod.snd (-(d : ℤ)) fun t ht ↦
      (hS t (hP.step_mem (by
        rw [hQ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)))).2
    have hlen₁₂ : (Q₁.length : ℤ) + (Q₂.length : ℤ) ≤ (N : ℤ) := by
      have : Q₁.length + Q₂.length ≤ P.length := by rw [hQ]; simp
      omega
    have hdnonneg : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
    have hmul :
        (-(d : ℤ)) * (N : ℤ) ≤ (-(d : ℤ)) * ((Q₁.length : ℤ) + (Q₂.length : ℤ)) := by
      nlinarith
    have hsum := congrArg Prod.snd hend
    simp only [hQ, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum
    linarith
  rw [hN] at hsnd
  exact ⟨hs_bound.1, hfst, hs_bound.2, hsnd⟩

/-- Even when `S` is infinite, if every step `s ∈ S` satisfies `1 ≤ s.1` and `-(d : ℤ) ≤ s.2`,
every path in `latticePathSet S start target a b c` uses steps from a finite rectangle and thus
`latticePathSet S start target a b c` is finite. -/
theorem finite_latticePathSet_of_step_bounds {S : Set (ℤ × ℤ)} (d : ℕ)
    (hS : ∀ s ∈ S, 1 ≤ s.1 ∧ -(d : ℤ) ≤ s.2)
    (start target : ℤ × ℤ) (a b c : ℤ) :
    (latticePathSet S start target a b c).Finite := by
  let N : ℕ := (target.1 - start.1).toNat
  let box : Set (ℤ × ℤ) :=
    ⋃ x ∈ Set.Icc 1 (target.1 - start.1),
      (fun y ↦ (x, y)) ''
        Set.Icc (-(d : ℤ)) ((target.2 - start.2) + (d : ℤ) * max (target.1 - start.1) 0)
  have hbox : box.Finite := (Set.finite_Icc _ _).biUnion fun _ _ ↦ (Set.finite_Icc _ _).image _
  refine (finite_list_length_le_of_finite hbox N).subset ?_
  intro P hP
  have hlen : P.length ≤ N := by
    have hw := length_le_weight_of_forall_pos 1 0
      (fun s hs ↦ by simpa using (hS s hs).1) hP.1 (start := start)
    rw [hP.pathEnd_eq] at hw
    dsimp only [N]
    omega
  refine ⟨hlen, fun s hs ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := step_mem_box_of_mem_latticePathSet_of_step_bounds d hS hP hs
  exact Set.mem_biUnion ⟨h1, h2⟩ ⟨s.2, ⟨h3, h4⟩, rfl⟩

/-- Specializing `finite_latticePathSet_of_step_bounds` to nonnegative-altitude paths. -/
theorem finite_nonnegLatticePathSet_of_step_bounds {S : Set (ℤ × ℤ)} (d : ℕ)
    (hS : ∀ s ∈ S, 1 ≤ s.1 ∧ -(d : ℤ) ≤ s.2) (start target : ℤ × ℤ) :
    (nonnegLatticePathSet S start target).Finite :=
  finite_latticePathSet_of_step_bounds d hS start target 0 1 0

/-- Packaging a finite `latticePathSet` as a `Finset`. -/
noncomputable def latticePathFinset {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} {a b c : ℤ}
    (hfin : (latticePathSet S start target a b c).Finite) : Finset (List (ℤ × ℤ)) :=
  hfin.toFinset

/-- Definitional unfolding of `Combinatorics.latticePathFinset`. -/
theorem latticePathFinset_def {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} {a b c : ℤ}
    (hfin : (latticePathSet S start target a b c).Finite) :
    latticePathFinset hfin = hfin.toFinset := rfl

@[simp, grind =]
theorem mem_latticePathFinset_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ} {a b c : ℤ}
    (hfin : (latticePathSet S start target a b c).Finite) {P : List (ℤ × ℤ)} :
    P ∈ latticePathFinset hfin ↔ IsLinearBoundedLatticePath S start target a b c P :=
  hfin.mem_toFinset

/-- Packaging a finite `nonnegLatticePathSet` as a `Finset`. -/
noncomputable def nonnegLatticePathFinset {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    (hfin : (nonnegLatticePathSet S start target).Finite) : Finset (List (ℤ × ℤ)) :=
  hfin.toFinset

/-- Definitional unfolding of `Combinatorics.nonnegLatticePathFinset`. -/
theorem nonnegLatticePathFinset_def {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    (hfin : (nonnegLatticePathSet S start target).Finite) :
    nonnegLatticePathFinset hfin = hfin.toFinset := rfl

@[simp, grind =]
theorem mem_nonnegLatticePathFinset_iff {S : Set (ℤ × ℤ)} {start target : ℤ × ℤ}
    (hfin : (nonnegLatticePathSet S start target).Finite) {P : List (ℤ × ℤ)} :
    P ∈ nonnegLatticePathFinset hfin ↔ IsNonnegLatticePath S start target P :=
  hfin.mem_toFinset

end Finiteness

/-! ### Unified reversal-and-shear bijection -/

section ReversalEquiv

private theorem linear_pathEnd_map (a b : ℤ) (f : ℤ × ℤ → ℤ × ℤ) (P : List (ℤ × ℤ)) :
    a * (pathEnd (0, 0) (P.map f)).1 + b * (pathEnd (0, 0) (P.map f)).2 =
      (P.map fun s ↦ a * (f s).1 + b * (f s).2).sum := by
  induction P with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, pathEnd_eq_sum, List.sum_cons, zero_add] at ih ⊢
    rw [List.map_map] at ih ⊢
    dsimp only [Function.comp_def] at ih ⊢
    linarith

private theorem linear_pathEnd_append (a b : ℤ) (Q R : List (ℤ × ℤ)) :
    a * (pathEnd (0, 0) (Q ++ R)).1 + b * (pathEnd (0, 0) (Q ++ R)).2 =
      (a * (pathEnd (0, 0) Q).1 + b * (pathEnd (0, 0) Q).2) +
        (a * (pathEnd (0, 0) R).1 + b * (pathEnd (0, 0) R).2) := by
  simp only [pathEnd_eq_sum, zero_add, List.map_append, List.sum_append]
  ring

private theorem sum_neg_mul_map {R : List (ℤ × ℤ)} {m₁ m₂ : ℤ} {a b a' b' : ℤ} {f : ℤ × ℤ → ℤ × ℤ}
    (hlin : ∀ s ∈ R, m₁ * (a' * (f s).1 + b' * (f s).2) = -(m₂ * (a * s.1 + b * s.2))) :
    m₁ * (R.map fun s ↦ a' * (f s).1 + b' * (f s).2).sum =
      -(m₂ * (R.map fun s ↦ a * s.1 + b * s.2).sum) := by
  induction R with
  | nil => simp
  | cons s ss ih =>
    have hs := hlin s (by simp)
    have hih := ih fun t ht ↦ hlin t (by simp [ht])
    simp only [List.map_cons, List.sum_cons] at hih ⊢
    linarith

/-- Reversing `P` and applying `f` preserves linear-boundedness when `f` transfers the boundary
linear form up to a negated positive ratio `-(m₂ / m₁)`. -/
theorem isLinearBoundedLatticePath_reverse_map {S S' : Set (ℤ × ℤ)} {target target' : ℤ × ℤ}
    {a b a' b' m₁ m₂ : ℤ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : a * target.1 + b * target.2 = 0)
    (f : ℤ × ℤ → ℤ × ℤ) (hfS : ∀ s ∈ S, f s ∈ S')
    (hf_end : ∀ P, (∀ s ∈ P, s ∈ S) → pathEnd (0, 0) P = target →
      pathEnd (0, 0) (P.map f) = target')
    (hlin : ∀ s ∈ S, m₁ * (a' * (f s).1 + b' * (f s).2) = -(m₂ * (a * s.1 + b * s.2)))
    {P : List (ℤ × ℤ)} (hP : IsLinearBoundedLatticePath S (0, 0) target a b 0 P) :
    IsLinearBoundedLatticePath S' (0, 0) target' a' b' 0 (P.map f).reverse := by
  rw [isLinearBoundedLatticePath_iff]
  refine ⟨fun t ht' ↦ ?_, ?_, fun Q' hQ' ↦ ?_⟩
  · rw [List.mem_reverse, List.mem_map] at ht'
    obtain ⟨s, hs, rfl⟩ := ht'
    exact hfS s (hP.step_mem hs)
  · rw [pathEnd_reverse]
    exact hf_end P hP.1 hP.pathEnd_eq
  · obtain ⟨T', hT'⟩ := hQ'
    have hrev := congrArg List.reverse hT'
    rw [List.reverse_append, List.reverse_reverse] at hrev
    have hlenT : T'.reverse.length ≤ P.length := by
      have hlen := congrArg List.length hrev
      simp only [List.length_append, List.length_reverse, List.length_map] at hlen
      rw [List.length_reverse]
      omega
    let Q : List (ℤ × ℤ) := P.take T'.reverse.length
    let R : List (ℤ × ℤ) := P.drop T'.reverse.length
    have hQR : Q ++ R = P := List.take_append_drop T'.reverse.length P
    have hmap_eq : Q.map f ++ R.map f = T'.reverse ++ Q'.reverse := by
      rw [← List.map_append, hQR, hrev]
    have hlen_eq : (Q.map f).length = T'.reverse.length := by
      simp only [List.length_map, List.length_take, Q]
      rw [List.length_reverse] at hlenT ⊢
      exact Nat.min_eq_left hlenT
    have hRmap : R.map f = Q'.reverse := (List.append_inj hmap_eq hlen_eq).2
    have hQpref : Q <+: P := ⟨R, hQR⟩
    have hQnonneg := hP.prefix_bound hQpref
    have hsum0 : (a * (pathEnd (0, 0) Q).1 + b * (pathEnd (0, 0) Q).2) +
        (a * (pathEnd (0, 0) R).1 + b * (pathEnd (0, 0) R).2) = 0 := by
      rw [← linear_pathEnd_append, hQR, hP.pathEnd_eq, ht]
    have hRlin : ∀ s ∈ R, m₁ * (a' * (f s).1 + b' * (f s).2) = -(m₂ * (a * s.1 + b * s.2)) :=
      fun s hs ↦ hlin s (hP.step_mem (by rw [← hQR]; simp [hs]))
    have hQ'end :
        m₁ * (a' * (pathEnd (0, 0) Q').1 + b' * (pathEnd (0, 0) Q').2) =
          -(m₂ * (a * (pathEnd (0, 0) R).1 + b * (pathEnd (0, 0) R).2)) := by
      calc
        m₁ * (a' * (pathEnd (0, 0) Q').1 + b' * (pathEnd (0, 0) Q').2)
          = m₁ * (a' * (pathEnd (0, 0) Q'.reverse).1 + b' * (pathEnd (0, 0) Q'.reverse).2) := by
            rw [pathEnd_reverse]
        _ = m₁ * (a' * (pathEnd (0, 0) (R.map f)).1 + b' * (pathEnd (0, 0) (R.map f)).2) := by
            rw [hRmap]
        _ = m₁ * (R.map fun s ↦ a' * (f s).1 + b' * (f s).2).sum := by
            rw [linear_pathEnd_map]
        _ = -(m₂ * (R.map fun s ↦ a * (id s).1 + b * (id s).2).sum) := by
            simpa only [id_eq] using sum_neg_mul_map hRlin
        _ = -(m₂ * (a * (pathEnd (0, 0) R).1 + b * (pathEnd (0, 0) R).2)) := by
            rw [← linear_pathEnd_map a b id R, List.map_id]
    nlinarith

private theorem sum_linear_map_eq {S : Set (ℤ × ℤ)} {c α β : ℤ} {g : ℤ × ℤ → ℤ}
    (hg : ∀ s ∈ S, c * g s = α * s.1 + β * s.2)
    {P : List (ℤ × ℤ)} (hP : ∀ s ∈ P, s ∈ S) :
    c * (P.map g).sum = α * (P.map Prod.fst).sum + β * (P.map Prod.snd).sum := by
  induction P with
  | nil => simp
  | cons s ss ih =>
    have hs := hg s (hP s (by simp))
    have hih := ih fun t ht ↦ hP t (by simp [ht])
    simp only [List.map_cons, List.sum_cons] at hih ⊢
    linarith

/-- If `f` satisfies coordinate-wise scaled linear relations on all steps in `S` matching those
between `target` and `target'`, then `P.map f` maps `pathEnd (0, 0) P = target` to
`pathEnd (0, 0) (P.map f) = target'`. -/
theorem pathEnd_map_eq_of_linear {S : Set (ℤ × ℤ)} {target target' : ℤ × ℤ} (f : ℤ × ℤ → ℤ × ℤ)
    {c₁ c₂ α₁ β₁ α₂ β₂ : ℤ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h1 : ∀ s ∈ S, c₁ * (f s).1 = α₁ * s.1 + β₁ * s.2)
    (h2 : ∀ s ∈ S, c₂ * (f s).2 = α₂ * s.1 + β₂ * s.2)
    (ht1 : c₁ * target'.1 = α₁ * target.1 + β₁ * target.2)
    (ht2 : c₂ * target'.2 = α₂ * target.1 + β₂ * target.2)
    {P : List (ℤ × ℤ)} (hP : ∀ s ∈ P, s ∈ S) (hend : pathEnd (0, 0) P = target) :
    pathEnd (0, 0) (P.map f) = target' := by
  have hfst : (P.map Prod.fst).sum = target.1 := by
    simpa [pathEnd_eq_sum] using congrArg Prod.fst hend
  have hsnd : (P.map Prod.snd).sum = target.2 := by
    simpa [pathEnd_eq_sum] using congrArg Prod.snd hend
  have hc1_eq : c₁ * (pathEnd (0, 0) (P.map f)).1 = c₁ * target'.1 := by
    have hsum1 := sum_linear_map_eq h1 hP
    simpa [pathEnd_eq_sum, List.map_map, Function.comp_def, hfst, hsnd, ht1] using hsum1
  have hc2_eq : c₂ * (pathEnd (0, 0) (P.map f)).2 = c₂ * target'.2 := by
    have hsum2 := sum_linear_map_eq h2 hP
    simpa [pathEnd_eq_sum, List.map_map, Function.comp_def, hfst, hsnd, ht2] using hsum2
  exact Prod.ext (mul_left_cancel₀ hc₁ hc1_eq) (mul_left_cancel₀ hc₂ hc2_eq)

/-- General bijection between linearly bounded lattice path families induced by reversing step order
and applying inverse step maps `(f, g)` that negate-scale the linear boundary form. -/
def latticePathReversalEquiv {S S' : Set (ℤ × ℤ)} {target target' : ℤ × ℤ}
    {a b a' b' m : ℤ} (hm : 0 < m)
    (ht : a * target.1 + b * target.2 = 0)
    (ht' : a' * target'.1 + b' * target'.2 = 0)
    (f g : ℤ × ℤ → ℤ × ℤ)
    (hfS : ∀ s ∈ S, f s ∈ S' ∧ g (f s) = s)
    (hgS' : ∀ t ∈ S', g t ∈ S ∧ f (g t) = t)
    (hf_end : ∀ P, (∀ s ∈ P, s ∈ S) → pathEnd (0, 0) P = target →
      pathEnd (0, 0) (P.map f) = target')
    (hg_end : ∀ P', (∀ t ∈ P', t ∈ S') → pathEnd (0, 0) P' = target' →
      pathEnd (0, 0) (P'.map g) = target)
    (hlin : ∀ s ∈ S, a' * (f s).1 + b' * (f s).2 = -(m * (a * s.1 + b * s.2))) :
    {P // IsLinearBoundedLatticePath S (0, 0) target a b 0 P} ≃
      {P' // IsLinearBoundedLatticePath S' (0, 0) target' a' b' 0 P'} where
  toFun P :=
    ⟨(P.val.map f).reverse,
      isLinearBoundedLatticePath_reverse_map zero_lt_one hm ht f (fun s hs ↦ (hfS s hs).1)
        hf_end (fun s hs ↦ by simpa using hlin s hs) P.property⟩
  invFun P' :=
    ⟨(P'.val.map g).reverse,
      isLinearBoundedLatticePath_reverse_map hm zero_lt_one ht' g (fun t ht'' ↦ (hgS' t ht'').1)
        hg_end (fun t ht'' ↦ by
          obtain ⟨hgtS, hfgt⟩ := hgS' t ht''
          have hl := hlin (g t) hgtS
          rw [hfgt] at hl
          linarith)
        P'.property⟩
  left_inv P := by
    ext1
    simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]
    exact (List.map_congr_left fun s hs ↦
      (hfS s (P.property.step_mem hs)).2).trans (List.map_id P.val)
  right_inv P' := by
    ext1
    simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]
    exact (List.map_congr_left fun t ht'' ↦ (hgS' t (P'.property.step_mem ht'')).2).trans
      (List.map_id P'.val)

@[simp]
theorem latticePathReversalEquiv_apply {S S' : Set (ℤ × ℤ)} {target target' : ℤ × ℤ}
    {a b a' b' m : ℤ} (hm : 0 < m) (ht : a * target.1 + b * target.2 = 0)
    (ht' : a' * target'.1 + b' * target'.2 = 0) (f g : ℤ × ℤ → ℤ × ℤ)
    (hfS : ∀ s ∈ S, f s ∈ S' ∧ g (f s) = s) (hgS' : ∀ t ∈ S', g t ∈ S ∧ f (g t) = t)
    (hf_end : ∀ P, (∀ s ∈ P, s ∈ S) → pathEnd (0, 0) P = target →
      pathEnd (0, 0) (P.map f) = target')
    (hg_end : ∀ P', (∀ t ∈ P', t ∈ S') → pathEnd (0, 0) P' = target' →
      pathEnd (0, 0) (P'.map g) = target)
    (hlin : ∀ s ∈ S, a' * (f s).1 + b' * (f s).2 = -(m * (a * s.1 + b * s.2)))
    (P : {P // IsLinearBoundedLatticePath S (0, 0) target a b 0 P}) :
    (latticePathReversalEquiv hm ht ht' f g hfS hgS' hf_end hg_end hlin P).val =
      (P.val.map f).reverse := rfl

@[simp]
theorem latticePathReversalEquiv_symm_apply {S S' : Set (ℤ × ℤ)} {target target' : ℤ × ℤ}
    {a b a' b' m : ℤ} (hm : 0 < m) (ht : a * target.1 + b * target.2 = 0)
    (ht' : a' * target'.1 + b' * target'.2 = 0) (f g : ℤ × ℤ → ℤ × ℤ)
    (hfS : ∀ s ∈ S, f s ∈ S' ∧ g (f s) = s) (hgS' : ∀ t ∈ S', g t ∈ S ∧ f (g t) = t)
    (hf_end : ∀ P, (∀ s ∈ P, s ∈ S) → pathEnd (0, 0) P = target →
      pathEnd (0, 0) (P.map f) = target')
    (hg_end : ∀ P', (∀ t ∈ P', t ∈ S') → pathEnd (0, 0) P' = target' →
      pathEnd (0, 0) (P'.map g) = target)
    (hlin : ∀ s ∈ S, a' * (f s).1 + b' * (f s).2 = -(m * (a * s.1 + b * s.2)))
    (P' : {P' // IsLinearBoundedLatticePath S' (0, 0) target' a' b' 0 P'}) :
    ((latticePathReversalEquiv hm ht ht' f g hfS hgS' hf_end hg_end hlin).symm P').val =
      (P'.val.map g).reverse := rfl

/-- Cardinality equality between two finite `latticePathFinset` collections connected by
`Combinatorics.latticePathReversalEquiv`. -/
theorem card_latticePathFinset_reversalEquiv {S S' : Set (ℤ × ℤ)} {target target' : ℤ × ℤ}
    {a b a' b' m : ℤ} (hm : 0 < m) (ht : a * target.1 + b * target.2 = 0)
    (ht' : a' * target'.1 + b' * target'.2 = 0) (f g : ℤ × ℤ → ℤ × ℤ)
    (hfS : ∀ s ∈ S, f s ∈ S' ∧ g (f s) = s) (hgS' : ∀ t ∈ S', g t ∈ S ∧ f (g t) = t)
    (hf_end : ∀ P, (∀ s ∈ P, s ∈ S) → pathEnd (0, 0) P = target →
      pathEnd (0, 0) (P.map f) = target')
    (hg_end : ∀ P', (∀ t ∈ P', t ∈ S') → pathEnd (0, 0) P' = target' →
      pathEnd (0, 0) (P'.map g) = target)
    (hlin : ∀ s ∈ S, a' * (f s).1 + b' * (f s).2 = -(m * (a * s.1 + b * s.2)))
    (hfin : (latticePathSet S (0, 0) target a b 0).Finite)
    (hfin' : (latticePathSet S' (0, 0) target' a' b' 0).Finite) :
    (latticePathFinset hfin).card = (latticePathFinset hfin').card := by
  classical
  let e := latticePathReversalEquiv hm ht ht' f g hfS hgS' hf_end hg_end hlin
  refine Finset.card_bij (fun P _ ↦ (P.map f).reverse) ?_ ?_ ?_
  · intro P hP
    rw [mem_latticePathFinset_iff] at hP ⊢
    exact (e ⟨P, hP⟩).property
  · intro P₁ hP₁ P₂ hP₂ heq
    rw [mem_latticePathFinset_iff] at hP₁ hP₂
    have hcoe : e ⟨P₁, hP₁⟩ = e ⟨P₂, hP₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val (e.injective hcoe)
  · intro P' hP'
    rw [mem_latticePathFinset_iff] at hP'
    refine ⟨(e.symm ⟨P', hP'⟩).val, ?_, ?_⟩
    · rw [mem_latticePathFinset_iff]
      exact (e.symm ⟨P', hP'⟩).property
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨P', hP'⟩)

end ReversalEquiv

/-! ### Contiguous maximal run-block lengths -/

section RunBlocks

/-- Records in order the lengths of all maximal nonempty contiguous blocks of elements in `L`
satisfying the boolean predicate `p`. -/
def runBlockLengths {α : Type*} (p : α → Bool) : List α → List ℕ+
  | [] => []
  | x :: xs =>
    if p x then
      match xs with
      | [] => [1]
      | y :: ys =>
        if p y then
          match runBlockLengths p (y :: ys) with
          | [] => [1]
          | k :: ks => (k + (1 : ℕ+)) :: ks
        else 1 :: runBlockLengths p (y :: ys)
    else runBlockLengths p xs

/-- Pattern-matching unfolding of `Combinatorics.runBlockLengths`. -/
theorem runBlockLengths_def {α : Type*} (p : α → Bool) (L : List α) :
    runBlockLengths p L = match L with
      | [] => []
      | x :: xs =>
        if p x then
          match xs with
          | [] => [1]
          | y :: ys =>
            if p y then
              match runBlockLengths p (y :: ys) with
              | [] => [1]
              | k :: ks => (k + (1 : ℕ+)) :: ks
            else 1 :: runBlockLengths p (y :: ys)
        else runBlockLengths p xs := by
  cases L with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil =>
      by_cases hx : p x = true <;> simp [runBlockLengths, hx]
    | cons y ys =>
      by_cases hx : p x = true <;> by_cases hy : p y = true <;> simp [runBlockLengths, hx, hy]

/-- The empty list has no run blocks. -/
@[simp, grind =]
theorem runBlockLengths_nil {α : Type*} (p : α → Bool) : runBlockLengths p [] = [] := rfl

/-- A leading `p`-false element is skipped by `Combinatorics.runBlockLengths`. -/
@[simp, grind =]
theorem runBlockLengths_cons_false {α : Type*} (p : α → Bool) {x : α} (hx : p x = false)
    (xs : List α) :
    runBlockLengths p (x :: xs) = runBlockLengths p xs := by
  conv_lhs => rw [runBlockLengths_def]
  simp [hx]

/-- A singleton matching list produces a single run block of length `1`. -/
@[simp, grind =]
theorem runBlockLengths_singleton_true {α : Type*} (p : α → Bool) {x : α} (hx : p x = true) :
    runBlockLengths p [x] = [1] := by
  conv_lhs => rw [runBlockLengths_def]
  simp [hx]

/-- When a nonempty list starts with a `p`-true element, `runBlockLengths p` is nonempty. -/
theorem runBlockLengths_ne_nil_of_head {α : Type*} (p : α → Bool) {x : α} (hx : p x = true)
    (xs : List α) :
    runBlockLengths p (x :: xs) ≠ [] := by
  cases xs with
  | nil => simp [hx]
  | cons y ys =>
    rw [runBlockLengths_def]
    simp only [hx, ↓reduceIte]
    by_cases hy : p y = true
    · simp only [hy, ↓reduceIte]
      cases runBlockLengths p (y :: ys) <;> simp
    · simp only [hy, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Prepending a `p`-true element when the head of the tail is also `p`-true increments the leading
run-block length by `1`. -/
theorem runBlockLengths_cons_true_cons_true {α : Type*} (p : α → Bool) {x y : α}
    (hx : p x = true) (hy : p y = true) (ys : List α) :
    ∃ (k : ℕ+) (ks : List ℕ+),
      runBlockLengths p (y :: ys) = k :: ks ∧
        runBlockLengths p (x :: y :: ys) = (k + (1 : ℕ+)) :: ks := by
  have hne := runBlockLengths_ne_nil_of_head p hy ys
  obtain ⟨k, ks, hk⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨k, ks, hk, ?_⟩
  rw [runBlockLengths_def]
  simp only [hx, hy, ↓reduceIte, hk]

/-- Prepending a `p`-true element before a `p`-false element opens a new singleton block `[1]`. -/
@[simp, grind =]
theorem runBlockLengths_cons_true_cons_false {α : Type*} (p : α → Bool) {x y : α}
    (hx : p x = true) (hy : p y = false) (ys : List α) :
    runBlockLengths p (x :: y :: ys) = 1 :: runBlockLengths p ys := by
  rw [runBlockLengths_def]
  simp [hx, hy]

/-- A nonempty list whose elements all satisfy `p` produces a single block of length `L.length`. -/
theorem runBlockLengths_all_true {α : Type*} (p : α → Bool) {L : List α}
    (hL : ∀ x ∈ L, p x = true) (hne : L ≠ []) :
    runBlockLengths p L = [Nat.toPNat L.length (List.length_pos_of_ne_nil hne)] := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    have hx := hL x (by simp)
    cases xs with
    | nil =>
      rw [runBlockLengths_singleton_true p hx]
      rfl
    | cons y ys =>
      have hy := hL y (by simp)
      obtain ⟨k, ks, hk, hxy⟩ := runBlockLengths_cons_true_cons_true p hx hy ys
      have hsub := ih (fun z hz ↦ hL z (by simp [hz])) (List.cons_ne_nil y ys)
      rw [hk] at hsub
      injection hsub with hk_eq hks_eq
      subst hks_eq
      rw [hxy, hk_eq]
      congr 1

/-- Any `p`-false separator splits `runBlockLengths` across concatenation. -/
theorem runBlockLengths_append_cons_false {α : Type*} (p : α → Bool) (L₁ : List α) {b : α}
    (hb : p b = false) (L₂ : List α) :
    runBlockLengths p (L₁ ++ b :: L₂) = runBlockLengths p L₁ ++ runBlockLengths p L₂ := by
  induction L₁ with
  | nil => simp [hb]
  | cons x xs ih =>
    by_cases hx : p x = true
    · cases xs with
      | nil =>
        simp only [List.nil_append, List.cons_append]
        rw [runBlockLengths_cons_true_cons_false p hx hb L₂, runBlockLengths_singleton_true p hx,
          List.singleton_append]
      | cons y ys =>
        by_cases hy : p y = true
        · obtain ⟨k, ks, hk, hxy⟩ := runBlockLengths_cons_true_cons_true p hx hy ys
          obtain ⟨k', ks', hk', hxy'⟩ :=
            runBlockLengths_cons_true_cons_true p hx hy (ys ++ b :: L₂)
          have ih' := ih
          simp only [List.cons_append] at ih'
          rw [hk', hk] at ih'
          injection ih' with hk_eq hks_eq
          simp only [List.cons_append]
          rw [hxy', hxy, hk_eq, hks_eq]
          rfl
        · have hyf : p y = false := Bool.eq_false_iff.mpr hy
          simp only [List.cons_append]
          rw [runBlockLengths_cons_true_cons_false p hx hyf (ys ++ b :: L₂),
            runBlockLengths_cons_true_cons_false p hx hyf ys]
          have ih' := ih
          simp only [List.cons_append, runBlockLengths_cons_false p hyf] at ih'
          rw [ih', List.cons_append]
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp only [List.cons_append]
      rw [runBlockLengths_cons_false p hxf, runBlockLengths_cons_false p hxf]
      exact ih

/-- Specialized prefix splitting when the leading block consists solely of `p`-true elements
followed by a `p`-false separator `b`. -/
theorem runBlockLengths_all_true_append_cons_false {α : Type*} (p : α → Bool) {L₁ : List α}
    (hL₁ : ∀ x ∈ L₁, p x = true) (hne : L₁ ≠ []) {b : α} (hb : p b = false) (L₂ : List α) :
    runBlockLengths p (L₁ ++ b :: L₂) =
      Nat.toPNat L₁.length (List.length_pos_of_ne_nil hne) :: runBlockLengths p L₂ := by
  rw [runBlockLengths_append_cons_false p L₁ hb L₂, runBlockLengths_all_true p hL₁ hne,
    List.singleton_append]

/-- The sum of the maximal contiguous run-block lengths equals the number of matching elements. -/
theorem sum_map_runBlockLengths_eq_countP {α : Type*} (p : α → Bool) (L : List α) :
    ((runBlockLengths p L).map PNat.val).sum = L.countP p := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true
    · cases xs with
      | nil => simp [hx]
      | cons y ys =>
        by_cases hy : p y = true
        · obtain ⟨k, ks, hk, hxy⟩ := runBlockLengths_cons_true_cons_true p hx hy ys
          rw [hk] at ih
          have hc : (x :: y :: ys).countP p = (y :: ys).countP p + 1 := by simp [hx]
          rw [hxy, List.map_cons, List.sum_cons, PNat.add_coe, PNat.one_coe, hc]
          rw [List.map_cons, List.sum_cons] at ih
          omega
        · have hyf : p y = false := Bool.eq_false_iff.mpr hy
          have hc : (x :: y :: ys).countP p = ys.countP p + 1 := by simp [hx, hyf]
          rw [runBlockLengths_cons_true_cons_false p hx hyf ys, List.map_cons, List.sum_cons,
            PNat.one_coe, hc]
          have ih' : ((runBlockLengths p ys).map PNat.val).sum = ys.countP p := by
            simpa [hyf] using ih
          omega
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      have hc : (x :: xs).countP p = xs.countP p := by simp [hxf]
      rw [runBlockLengths_cons_false p hxf, ih, hc]

end RunBlocks

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete positive, negative, and reversal witnesses for `Combinatorics` lattice paths and
run-block statistics:
1. The Catalan path `[(1, 1), (1, 1), (1, -1), (1, -1)]` lies in `nonnegLatticePathSet`, has
   run-block lengths `[2]`, and its reversed East--North image is `[(0, 1), (0, 1), (1, 0), (1, 0)]`
   above `y ≥ x`;
2. `[(1, -1), (1, 1)]` ends at `(2, 0)` using the same steps yet violates `IsNonnegLatticePath`. -/
theorem exists_latticePath_dyck_and_reversal_witness :
    let S : Set (ℤ × ℤ) := {(1, 1), (1, -1)}
    let S' : Set (ℤ × ℤ) := {(1, 0), (0, 1)}
    let P : List (ℤ × ℤ) := [(1, 1), (1, 1), (1, -1), (1, -1)]
    let P_bad : List (ℤ × ℤ) := [(1, -1), (1, 1)]
    let f : ℤ × ℤ → ℤ × ℤ := fun s ↦ if s.2 = 1 then (1, 0) else (0, 1)
    let g : ℤ × ℤ → ℤ × ℤ := fun t ↦ if t = (1, 0) then (1, 1) else (1, -1)
    ∃ (hP : IsNonnegLatticePath S (0, 0) (4, 0) P),
      ¬ IsNonnegLatticePath S (0, 0) (2, 0) P_bad ∧
      runBlockLengths (fun s : ℤ × ℤ ↦ decide (s = (1, 1))) P = [2] ∧
      (latticePathReversalEquiv (S := S) (S' := S') (target := (4, 0)) (target' := (2, 2))
        (a := 0) (b := 1) (a' := -1) (b' := 1) (m := 1) (by decide) rfl rfl f g
        (by intro s hs; rcases hs with rfl | rfl <;> simp [S', f, g])
        (by intro t ht; rcases ht with rfl | rfl <;> simp [S, f, g])
        (fun P' hP' hend ↦ pathEnd_map_eq_of_linear (target := (4, 0)) (target' := (2, 2)) f
          (c₁ := 2) (c₂ := 2) (α₁ := 1) (β₁ := 1) (α₂ := 1) (β₂ := -1)
          (by decide) (by decide)
          (fun s hs ↦ by rcases hs with rfl | rfl <;> simp [f])
          (fun s hs ↦ by rcases hs with rfl | rfl <;> simp [f])
          (by decide) (by decide) hP' hend)
        (fun P'' hP'' hend ↦ pathEnd_map_eq_of_linear (target := (2, 2)) (target' := (4, 0)) g
          (c₁ := 1) (c₂ := 1) (α₁ := 1) (β₁ := 1) (α₂ := 1) (β₂ := -1)
          (by decide) (by decide)
          (fun t ht ↦ by rcases ht with rfl | rfl <;> simp [g])
          (fun t ht ↦ by rcases ht with rfl | rfl <;> simp [g])
          (by decide) (by decide) hP'' hend)
        (by intro s hs; rcases hs with rfl | rfl <;> simp [f])
        ⟨P, hP⟩).val = [(0, 1), (0, 1), (1, 0), (1, 0)] := by
  intro S S' P P_bad f g
  have hP : IsNonnegLatticePath S (0, 0) (4, 0) P := by
    dsimp only [S, P]
    rw [isNonnegLatticePath_iff]
    refine ⟨?_, by decide, fun Q hQ ↦ ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨T, hT⟩ := hQ
      have htake : Q = [(1, 1), (1, 1), (1, -1), (1, -1)].take Q.length := by
        rw [← hT, List.take_append_of_le_length le_rfl, List.take_length]
      have hlen : Q.length = 0 ∨ Q.length = 1 ∨ Q.length = 2 ∨ Q.length = 3 ∨ Q.length = 4 := by
        have := congrArg List.length hT
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      rcases hlen with h | h | h | h | h <;> rw [htake, h] <;> decide
  refine ⟨hP, fun hbad ↦ ?_, ?_, ?_⟩
  · have hpref := hbad.prefix_nonneg (Q := [(1, -1)]) ⟨[(1, 1)], rfl⟩
    simp at hpref
  · dsimp only [P]
    decide
  · rw [latticePathReversalEquiv_apply]
    dsimp only [P, f]
    decide

end Witnesses

end Combinatorics
