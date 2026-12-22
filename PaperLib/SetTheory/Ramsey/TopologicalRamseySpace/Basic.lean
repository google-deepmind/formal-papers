module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Baire.BaireMeasurable

import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Topological Ramsey Spaces: Axioms, Polish Structure, Ellentuck Topology, and Fusion Sequences

This module develops Todorčević's axiomatic theory of topological Ramsey spaces `(R, ≤, approx)`:

1. **Axiomatic framework (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace`)**:
   Todorčević's Axioms A.1–A.4 on a nonempty preordered topological space `(R, ≤)` equipped with
   finite-approximation maps `approx : ℕ → R → AR` into a preordered approximation set
   `(AR, ≤_fin)`, together with metric product topology compatibility from `ℕ → AR` (discrete `AR`)
   and closedness of `R` in `ℕ → AR`.
2. **Initial segments, basic sets, and depth**:
   unique approximation length `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.lengthAR`,
   initial-segment partial order `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsInitSegAR`,
   cones `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.cone`, basic Ellentuck sets
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.matSet` (`[a, B]`) and
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.approxSet` (`[n, B]`), and depth
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.depth` in `ℕ∞` together with its finite-depth
   nonemptiness and stability characterizations.
3. **Metric topology, Polish cones, and the Ellentuck topology**:
   clopenness of metric cylinders, Hausdorff and totally disconnected metric structure on `R`,
   closedness of `cone B`, `matSet a B`, and `approxSet n B`, automatic countability of
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.approxBelow B` yielding `PolishSpace` and
   `StandardBorelSpace` on every `cone B` and `matSet a B` without assuming `[Countable AR]` (and
   `PolishSpace R` when `[Countable AR]`), and the clopen basis
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.ellentuckBasis` generating
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.ellentuckTopology R` refining
   `‹TopologicalSpace R›`.
4. **Fusion sequences**:
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsFusionSeq`, existence and uniqueness of the
   fusion limit `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.fusionLim`, `fusionLim_le`, and
   the infinite-covering property on `cone (fusionLim hA)` at exact depths `depth (A n) s = n`.
5. **Concrete finite benchmark witness**:
   concrete realization
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.boolTopologicalRamseySpace` on `Bool` with
   discrete equality preorders on `Bool` and `Option (ℕ × Bool)` and disjoint cones
   `cone true ≠ cone false`.

## Main definitions

- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.lengthAR`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsInitSegAR`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.cone`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.matSet`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.approxSet`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.depth`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.approxBelow`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.ellentuckBasis`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.ellentuckTopology`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsFusionSeq`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.fusionLim`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.eqPreorder`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.boolApprox`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.boolTopologicalRamseySpace`

## Main results

- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instT2Space`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instTotallyDisconnectedSpace`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instPolishSpace`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instPolishSpaceCone`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instStandardBorelSpaceCone`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instPolishSpaceMatSet`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isTopologicalBasis_ellentuckBasis`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isOpen_ellentuckTopology_matSet`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isClopen_ellentuckTopology_matSet`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.ellentuckTopology_le_instTopologicalSpace`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.fusionLim_mem_approxSet`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.eq_fusionLim_of_forall_mem_approxSet`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.fusionLim_le`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.frequently_mem_matSet_of_mem_cone_fusionLim`,
  and `TopologicalRamseySpace.frequently_le_approx_mem_matSet_of_mem_cone_fusionLim`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.exists_nontrivial_topologicalRamseySpace`

## References

- Stevo Todorčević, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies 174,
  Princeton University Press, 2010 (`doi:10.1515/9781400835409`).
- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995 (`doi:10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`).
* Balázs Bursics, Zoltán Vidnyánszky, *Hyperfiniteness on Topological Ramsey Spaces*,
  arXiv:2412.01315 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SetTheory.Ramsey

universe u v

/-- A **topological Ramsey space** in the sense of Todorčević is a nonempty preordered topological
space `(R, ≤)` equipped with finite-approximation maps `approx : ℕ → R → AR` into a preordered
approximation space `(AR, ≤_fin)` satisfying Todorčević's Axioms A.1–A.4, compatibility with the
metric product topology inherited from `ℕ → AR` (with discrete `AR`), and closedness of `R` in
`ℕ → AR`. -/
class TopologicalRamseySpace (R : Type u) (AR : outParam (Type v))
    [Preorder R] [TopologicalSpace R] [Preorder AR] where
  /-- The underlying Ramsey space `R` is nonempty. -/
  nonempty_space : Nonempty R
  /-- The `n`-th finite-approximation map `approx n : R → AR`. -/
  approx : ℕ → R → AR
  /-- Every approximation `a : AR` arises as `approx n A` for some `n : ℕ` and `A : R`. -/
  surj_approx : ∀ a : AR, ∃ (n : ℕ) (A : R), approx n A = a
  /-- Axiom A.1(1): all elements of `R` share the same `0`-th approximation. -/
  approx_zero_eq : ∀ A B : R, approx 0 A = approx 0 B
  /-- Axiom A.1(2): elements of `R` with identical approximations at all levels are equal. -/
  eq_of_forall_approx_eq : ∀ {A B : R}, (∀ n : ℕ, approx n A = approx n B) → A = B
  /-- Axiom A.1(3): matching `n`-th and `m`-th approximations force `n = m` and agreement at all
  strictly smaller levels. -/
  approx_eq_imp : ∀ {n m : ℕ} {A B : R},
    approx n A = approx m B → n = m ∧ ∀ i < n, approx i A = approx i B
  /-- Axiom A.2(1): every `b : AR` has only finitely many `≤_fin`-predecessors. -/
  finite_le_fin : ∀ b : AR, {a : AR | a ≤ b}.Finite
  /-- Axiom A.2(2): `A ≤ B` holds iff every `approx n A` is bounded by some `approx m B`. -/
  le_iff_forall_exists_approx_le : ∀ {A B : R},
    A ≤ B ↔ ∀ n : ℕ, ∃ m : ℕ, approx n A ≤ approx m B
  /-- Axiom A.2(3): if `a` is an initial segment of `b` and `b ≤_fin c`, then some initial segment
  `d` of `c` satisfies `a ≤_fin d`. -/
  exists_initSeg_le_of_initSeg_of_le : ∀ {a b c : AR},
    (∃ (n m : ℕ) (B : R), n ≤ m ∧ approx n B = a ∧ approx m B = b) → b ≤ c →
    ∃ d : AR, (∃ (p q : ℕ) (C : R), p ≤ q ∧ approx p C = d ∧ approx q C = c) ∧ a ≤ d
  /-- Axiom A.3(1): if `depth B a = k` and `A ∈ [k, B]`, then `[a, A]` is nonempty. -/
  matSet_nonempty_of_depth : ∀ {B A : R} {a : AR} {k : ℕ},
    a ≤ approx k B → (∀ j < k, ¬ a ≤ approx j B) → A ≤ B → approx k A = approx k B →
    ∃ C : R, C ≤ A ∧ ∃ n : ℕ, approx n C = a
  /-- Axiom A.3(2): if `A ≤ B`, `[a, A]` is nonempty, and `depth B a = k`, then some `A' ∈ [k, B]`
  has nonempty `[a, A'] ⊆ [a, A]`. -/
  exists_matSet_subset_of_le : ∀ {A B : R} {a : AR} {k : ℕ},
    A ≤ B → (∃ C : R, C ≤ A ∧ ∃ n : ℕ, approx n C = a) →
    a ≤ approx k B → (∀ j < k, ¬ a ≤ approx j B) →
    ∃ A' : R, A' ≤ B ∧ approx k A' = approx k B ∧
      (∃ C : R, C ≤ A' ∧ ∃ n : ℕ, approx n C = a) ∧
      ∀ C : R, (C ≤ A' ∧ ∃ n : ℕ, approx n C = a) → (C ≤ A ∧ ∃ n : ℕ, approx n C = a)
  /-- Axiom A.4 (pigeonhole): if `approx l D = a`, `depth B a = k`, and `O : Set AR`, then some
  `A ∈ [k, B]` makes `{approx (l + 1) C | C ∈ [a, A]}` contained in or disjoint from `O`. -/
  pigeonhole_approx_succ : ∀ {B D : R} {a : AR} {k l : ℕ} (O : Set AR),
    approx l D = a → a ≤ approx k B → (∀ j < k, ¬ a ≤ approx j B) →
    ∃ A : R, A ≤ B ∧ approx k A = approx k B ∧
      ((∀ C : R, C ≤ A → approx l C = a → approx (l + 1) C ∈ O) ∨
       (∀ C : R, C ≤ A → approx l C = a → approx (l + 1) C ∉ O))
  /-- Compatibility of the topology on `R` with the product topology inherited from `ℕ → AR`
  (discrete `AR`). -/
  isOpen_iff_approx : ∀ U : Set R,
    IsOpen U ↔ ∀ A ∈ U, ∃ n : ℕ, {B : R | approx n B = approx n A} ⊆ U
  /-- Closedness of `R` inside `ℕ → AR`: every sequence whose finite prefixes are realized in `R`
  is realized by a single element of `R`. -/
  closed_in_baire : ∀ α : ℕ → AR,
    (∀ n : ℕ, ∃ A : R, ∀ i ≤ n, approx i A = α i) → ∃ A : R, ∀ n : ℕ, approx n A = α n

namespace TopologicalRamseySpace

section BasicAndInitialSegments

/-- Every topological Ramsey space is nonempty. -/
scoped instance (priority := 100) instNonempty (R : Type u) [Preorder R] [TopologicalSpace R]
    {AR : Type v} [Preorder AR] [TopologicalRamseySpace R AR] : Nonempty R :=
  nonempty_space

/-- The unique length `|a| : ℕ` of a finite approximation `a : AR`. -/
noncomputable def lengthAR (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] (a : AR) : ℕ :=
  Classical.choose (surj_approx (R := R) a)

lemma lengthAR_def (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] (a : AR) :
    lengthAR R a = Classical.choose (surj_approx (R := R) a) := by rfl

/-- Every `a : AR` is realized as `approx (lengthAR R a) A` for some `A : R`. -/
lemma exists_approx_lengthAR (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] (a : AR) :
    ∃ A : R, approx (lengthAR R a) A = a :=
  Classical.choose_spec (surj_approx (R := R) a)

/-- `IsInitSegAR R a b` (`a ⊑ b`) holds when `a` and `b` appear as `approx n B` and `approx m B`
for some `B : R` and `n ≤ m`. -/
def IsInitSegAR (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v} [Preorder AR]
    [TopologicalRamseySpace R AR] (a b : AR) : Prop :=
  ∃ (n m : ℕ) (B : R), n ≤ m ∧ approx n B = a ∧ approx m B = b

lemma isInitSegAR_def (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v} [Preorder AR]
    [TopologicalRamseySpace R AR] (a b : AR) :
    IsInitSegAR R a b =
      (∃ (n m : ℕ) (B : R), n ≤ m ∧ approx n B = a ∧ approx m B = b) := by rfl

/-- `IsInitSegAR R` is reflexive. -/
theorem isInitSegAR_refl (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] (a : AR) : IsInitSegAR R a a :=
  let ⟨B, hB⟩ := exists_approx_lengthAR R a
  ⟨lengthAR R a, lengthAR R a, B, le_rfl, hB, hB⟩

section ImplicitVars

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- Agreement of `n`-th approximations implies agreement at all levels `m ≤ n`. -/
lemma approx_eq_of_approx_eq_of_le {n m : ℕ} {A B : R}
    (h : approx n A = approx n B) (hm : m ≤ n) : approx m A = approx m B := by
  rcases hm.eq_or_lt with rfl | hlt
  · exact h
  · exact (approx_eq_imp h).2 m hlt

/-- Matching `n`-th and `m`-th approximations force `n = m` and agreement at all levels `i ≤ n`. -/
lemma approx_eq_iff_le {n m : ℕ} {A B : R} (h : approx n A = approx m B) :
    n = m ∧ ∀ i ≤ n, approx i A = approx i B := by
  obtain ⟨rfl, hlt⟩ := approx_eq_imp h
  refine ⟨rfl, fun i hi ↦ ?_⟩
  rcases hi.eq_or_lt with rfl | hil
  · exact h
  · exact hlt i hil

/-- The map `n ↦ approx n A` is injective for every `A : R`. -/
lemma approx_injective (A : R) : Function.Injective (fun n : ℕ ↦ approx n A) :=
  fun _ _ h ↦ (approx_eq_imp h).1

/-- The length of `approx n A` is `n`. -/
@[simp, grind =]
theorem lengthAR_approx (n : ℕ) (A : R) : lengthAR R (approx n A) = n := by
  obtain ⟨B, hB⟩ := exists_approx_lengthAR R (approx n A)
  exact (approx_eq_imp hB).1

lemma eq_lengthAR_of_approx_eq {n : ℕ} {A : R} {a : AR} (h : approx n A = a) :
    n = lengthAR R a := by
  subst h
  exact (lengthAR_approx n A).symm

lemma isInitSegAR_iff {a b : AR} :
    IsInitSegAR R a b ↔ ∃ (n m : ℕ) (B : R), n ≤ m ∧ approx n B = a ∧ approx m B = b :=
  Iff.rfl

/-- `IsInitSegAR R` implies `lengthAR R a ≤ lengthAR R b`. -/
theorem IsInitSegAR.lengthAR_le {a b : AR} (hab : IsInitSegAR R a b) :
    lengthAR R a ≤ lengthAR R b := by
  rcases hab with ⟨n, m, B, hnm, rfl, rfl⟩
  simpa using hnm

/-- `IsInitSegAR R` is transitive. -/
theorem IsInitSegAR.trans {a b c : AR} (hab : IsInitSegAR R a b) (hbc : IsInitSegAR R b c) :
    IsInitSegAR R a c := by
  rcases hab with ⟨n, m, B, hnm, rfl, hBm⟩
  rcases hbc with ⟨p, q, C, hpq, hCp, rfl⟩
  obtain ⟨rfl, hBC⟩ := approx_eq_iff_le (hBm.trans hCp.symm)
  exact ⟨n, q, C, hnm.trans hpq, (hBC n hnm).symm, rfl⟩

/-- `IsInitSegAR R` is antisymmetric. -/
theorem IsInitSegAR.antisymm {a b : AR} (hab : IsInitSegAR R a b) (hba : IsInitSegAR R b a) :
    a = b := by
  rcases hab with ⟨n, m, B, hnm, rfl, rfl⟩
  have hle : m ≤ n := by simpa using hba.lengthAR_le
  rw [Nat.le_antisymm hnm hle]

/-- Initial-segment characterization on explicit approximations `approx m A` and `approx n B`. -/
@[simp, grind =]
theorem isInitSegAR_approx_iff {m n : ℕ} {A B : R} :
    IsInitSegAR R (approx m A) (approx n B) ↔ m ≤ n ∧ approx m B = approx m A := by
  constructor
  · rintro ⟨p, q, C, hpq, hCp, hCq⟩
    obtain ⟨rfl, _⟩ := approx_eq_iff_le hCp
    obtain ⟨rfl, hCB⟩ := approx_eq_iff_le hCq
    exact ⟨hpq, (hCB p hpq).symm.trans hCp⟩
  · rintro ⟨hmn, hEq⟩
    exact ⟨m, n, B, hmn, hEq, rfl⟩

/-- For `m ≤ n`, `approx m A` is an initial segment of `approx n A`. -/
lemma isInitSegAR_approx {m n : ℕ} (hmn : m ≤ n) (A : R) :
    IsInitSegAR R (approx m A) (approx n A) :=
  isInitSegAR_approx_iff.mpr ⟨hmn, rfl⟩

/-- Any `approx 0 A` is an initial segment of every `b : AR`. -/
theorem isInitSegAR_approx_zero (A : R) (b : AR) : IsInitSegAR R (approx 0 A) b := by
  obtain ⟨B, hB⟩ := exists_approx_lengthAR R b
  exact ⟨0, lengthAR R b, B, Nat.zero_le _, approx_zero_eq B A, hB⟩

/-- `IsInitSegAR R a b` iff `lengthAR R a ≤ lengthAR R b` and every `B` realizing `b` realizes
`a` at level `lengthAR R a`. -/
theorem isInitSegAR_iff_forall {a b : AR} :
    IsInitSegAR R a b ↔
      lengthAR R a ≤ lengthAR R b ∧
        ∀ B : R, approx (lengthAR R b) B = b → approx (lengthAR R a) B = a := by
  constructor
  · rintro ⟨n, m, B, hnm, rfl, rfl⟩
    simp only [lengthAR_approx]
    refine ⟨hnm, fun C hC ↦ ?_⟩
    exact approx_eq_of_approx_eq_of_le hC hnm
  · rintro ⟨hle, hfor⟩
    obtain ⟨B, hB⟩ := exists_approx_lengthAR R b
    exact ⟨lengthAR R a, lengthAR R b, B, hle, hfor B hB, hB⟩

/-- Initial segments of the same approximation `c` compare by length. -/
theorem IsInitSegAR.mono_of_lengthAR_le {a b c : AR}
    (hac : IsInitSegAR R a c) (hbc : IsInitSegAR R b c)
    (hle : lengthAR R a ≤ lengthAR R b) : IsInitSegAR R a b := by
  rcases isInitSegAR_iff_forall.mp hac with ⟨_, ha⟩
  rcases isInitSegAR_iff_forall.mp hbc with ⟨_, hb⟩
  obtain ⟨C, hC⟩ := exists_approx_lengthAR R c
  exact ⟨lengthAR R a, lengthAR R b, C, hle, ha C hC, hb C hC⟩

/-- Two initial segments of the same approximation `c` are `IsInitSegAR`-comparable. -/
theorem IsInitSegAR.comparable_of_isInitSegAR {a b c : AR}
    (hac : IsInitSegAR R a c) (hbc : IsInitSegAR R b c) :
    IsInitSegAR R a b ∨ IsInitSegAR R b a := by
  rcases le_total (lengthAR R a) (lengthAR R b) with hle | hle
  · exact Or.inl (hac.mono_of_lengthAR_le hbc hle)
  · exact Or.inr (hbc.mono_of_lengthAR_le hac hle)

end ImplicitVars

end BasicAndInitialSegments

section Cone

variable {R : Type u} [Preorder R]

/-- The cone `[B] = {A : R | A ≤ B}` below `B : R`. -/
def cone (B : R) : Set R := {A : R | A ≤ B}

lemma cone_def (B : R) : cone B = {A : R | A ≤ B} := by rfl

@[simp, grind =]
lemma mem_cone_iff {A B : R} : A ∈ cone B ↔ A ≤ B := Iff.rfl

@[grind .]
lemma self_mem_cone (B : R) : B ∈ cone B := le_rfl

lemma cone_mono {A B : R} (h : A ≤ B) : cone A ⊆ cone B := fun _ hCA ↦ le_trans hCA h

lemma cone_nonempty (B : R) : (cone B).Nonempty := ⟨B, self_mem_cone B⟩

end Cone

section ConesMatSetsAndDepth

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- The Mathias/Ellentuck basic set `[a, B] = {A : R | A ≤ B ∧ ∃ n : ℕ, approx n A = a}`. -/
def matSet (a : AR) (B : R) : Set R :=
  {A : R | A ≤ B ∧ ∃ n : ℕ, approx n A = a}

lemma matSet_def (a : AR) (B : R) :
    matSet a B = {A : R | A ≤ B ∧ ∃ n : ℕ, approx n A = a} := by rfl

@[grind =]
lemma mem_matSet_iff {a : AR} {A B : R} :
    A ∈ matSet a B ↔ A ≤ B ∧ ∃ n : ℕ, approx n A = a := Iff.rfl

/-- Membership in `matSet a B` in terms of `lengthAR R a`. -/
theorem mem_matSet_iff_le_and_approx_lengthAR {a : AR} {A B : R} :
    A ∈ matSet a B ↔ A ≤ B ∧ approx (lengthAR R a) A = a := by
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨lengthAR R a, h⟩⟩
  rintro ⟨n, hn⟩
  rwa [← eq_lengthAR_of_approx_eq hn]

lemma matSet_subset_cone (a : AR) (B : R) : matSet a B ⊆ cone B := fun _ h ↦ h.1

lemma matSet_mono_right (a : AR) {A B : R} (h : A ≤ B) : matSet a A ⊆ matSet a B :=
  fun _ ⟨hCA, hn⟩ ↦ ⟨le_trans hCA h, hn⟩

lemma matSet_subset_matSet_of_isInitSegAR {a b : AR} {A B : R}
    (hab : IsInitSegAR R a b) (hAB : A ≤ B) : matSet b A ⊆ matSet a B := by
  intro C hC
  rw [mem_matSet_iff_le_and_approx_lengthAR] at hC ⊢
  refine ⟨le_trans hC.1 hAB, ?_⟩
  exact (isInitSegAR_iff_forall.mp hab).2 C hC.2

/-- The `n`-th approximation set `[n, B] = [approx n B, B]`. -/
def approxSet (n : ℕ) (B : R) : Set R := matSet (approx n B) B

lemma approxSet_def (n : ℕ) (B : R) : approxSet n B = matSet (approx n B) B := by rfl

@[simp, grind =]
theorem mem_approxSet_iff {n : ℕ} {A B : R} :
    A ∈ approxSet n B ↔ A ≤ B ∧ approx n A = approx n B := by
  rw [approxSet_def, mem_matSet_iff_le_and_approx_lengthAR, lengthAR_approx]

@[grind .]
lemma self_mem_approxSet (n : ℕ) (B : R) : B ∈ approxSet n B :=
  mem_approxSet_iff.mpr ⟨le_rfl, rfl⟩

lemma approxSet_nonempty (n : ℕ) (B : R) : (approxSet n B).Nonempty :=
  ⟨B, self_mem_approxSet n B⟩

@[simp, grind =]
theorem approxSet_zero (B : R) : approxSet 0 B = cone B := by
  ext A
  simp only [mem_approxSet_iff, mem_cone_iff, and_iff_left_iff_imp]
  intro _
  exact approx_zero_eq A B

lemma approxSet_subset_cone (n : ℕ) (B : R) : approxSet n B ⊆ cone B :=
  fun _ h ↦ (mem_approxSet_iff.mp h).1

/-- An element `A ∈ approxSet n B` agrees with `B` on all approximations `m ≤ n`. -/
lemma approx_eq_of_mem_approxSet_of_le {m n : ℕ} {A B : R}
    (hA : A ∈ approxSet n B) (hm : m ≤ n) : approx m A = approx m B :=
  approx_eq_of_approx_eq_of_le (mem_approxSet_iff.mp hA).2 hm

/-- `approxSet n B` shrinks as `n` increases. -/
lemma approxSet_anti_left {m n : ℕ} (hmn : m ≤ n) (B : R) : approxSet n B ⊆ approxSet m B :=
  fun _ hA ↦ mem_approxSet_iff.mpr
    ⟨(mem_approxSet_iff.mp hA).1, approx_eq_of_mem_approxSet_of_le hA hmn⟩

/-- Monotonicity of `approxSet`: if `m ≤ n` and `A ∈ approxSet n B`, then
`approxSet n A ⊆ approxSet m B`. -/
theorem approxSet_subset_approxSet {m n : ℕ} {A B : R}
    (hmn : m ≤ n) (hA : A ∈ approxSet n B) : approxSet n A ⊆ approxSet m B := by
  intro C hC
  rw [mem_approxSet_iff] at hA hC ⊢
  exact ⟨le_trans hC.1 hA.1, approx_eq_of_approx_eq_of_le (hC.2.trans hA.2) hmn⟩

lemma mem_approxSet_trans {n : ℕ} {A B C : R}
    (hAB : A ∈ approxSet n B) (hBC : B ∈ approxSet n C) : A ∈ approxSet n C :=
  approxSet_subset_approxSet le_rfl hBC hAB

/-- The depth `depth B a ∈ ℕ∞` of `a : AR` in `B : R`: the least `k : ℕ` with `a ≤ approx k B`,
or `⊤` if no such `k` exists. -/
noncomputable def depth (B : R) (a : AR) : ℕ∞ := by
  classical
  exact if h : ∃ k : ℕ, a ≤ approx k B then (Nat.find h : ℕ∞) else ⊤

lemma depth_def (B : R) (a : AR) :
    depth B a =
      (by classical exact if h : ∃ k : ℕ, a ≤ approx k B then (Nat.find h : ℕ∞) else ⊤) := by
  rfl

private lemma exists_depth_eq_natCast_of_lt_top {B : R} {a : AR} (hlt : depth B a < ⊤) :
    ∃ k : ℕ, depth B a = (k : ℕ∞) := by
  classical
  rw [depth_def] at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact ⟨Nat.find h, rfl⟩
  · exact False.elim (lt_irrefl (⊤ : ℕ∞) hlt)

/-- Characterization of finite depth `depth B a = (k : ℕ∞)`. -/
theorem depth_eq_coe_iff {B : R} {a : AR} {k : ℕ} :
    depth B a = (k : ℕ∞) ↔ a ≤ approx k B ∧ ∀ j < k, ¬ a ≤ approx j B := by
  classical
  rw [depth_def]
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
  · simp only [ENat.top_ne_natCast, false_iff, not_and]
    exact fun hk _ ↦ h ⟨k, hk⟩

/-- Characterization of infinite depth `depth B a = ⊤`. -/
@[grind =]
theorem depth_eq_top_iff {B : R} {a : AR} : depth B a = ⊤ ↔ ∀ k : ℕ, ¬ a ≤ approx k B := by
  classical
  rw [depth_def]
  split_ifs with h
  · simp only [ENat.natCast_ne_top, false_iff, not_forall, not_not]
    exact h
  · simp only [true_iff]
    exact not_exists.mp h

/-- Characterization of finite depth `depth B a < ⊤`. -/
theorem depth_lt_top_iff {B : R} {a : AR} : depth B a < ⊤ ↔ ∃ k : ℕ, a ≤ approx k B := by
  rw [lt_top_iff_ne_top, ne_eq, depth_eq_top_iff]
  push Not
  exact Iff.rfl

/-- If `a ≤ approx k B`, then `depth B a ≤ (k : ℕ∞)`. -/
theorem depth_le_of_le_approx {B : R} {a : AR} {k : ℕ} (h : a ≤ approx k B) :
    depth B a ≤ (k : ℕ∞) := by
  classical
  rw [depth_def]
  split_ifs with h'
  · exact Nat.cast_le.mpr (Nat.find_min' h' h)
  · exact False.elim (h' ⟨k, h⟩)

/-- `depth B a ≤ (k : ℕ∞)` iff `a ≤ approx j B` for some `j ≤ k`. -/
theorem depth_le_iff {B : R} {a : AR} {k : ℕ} :
    depth B a ≤ (k : ℕ∞) ↔ ∃ j ≤ k, a ≤ approx j B := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_depth_eq_natCast_of_lt_top (lt_of_le_of_lt h (ENat.natCast_lt_top k))
    have hdk : d ≤ k := Nat.cast_le.mp (hd ▸ h)
    exact ⟨d, hdk, (depth_eq_coe_iff.mp hd).1⟩
  · rintro ⟨j, hjk, hj⟩
    exact (depth_le_of_le_approx hj).trans (Nat.cast_le.mpr hjk)

lemma depth_approx_le (n : ℕ) (B : R) : depth B (approx n B) ≤ (n : ℕ∞) :=
  depth_le_of_le_approx le_rfl

/-- Basic Ellentuck nonemptiness characterization: `depth B a < ⊤ ↔ (matSet a B).Nonempty`. -/
theorem depth_lt_top_iff_matSet_nonempty {B : R} {a : AR} :
    depth B a < ⊤ ↔ (matSet a B).Nonempty := by
  constructor
  · intro hlt
    obtain ⟨k, hk⟩ := exists_depth_eq_natCast_of_lt_top hlt
    obtain ⟨hk_le, hk_min⟩ := depth_eq_coe_iff.mp hk
    exact matSet_nonempty_of_depth hk_le hk_min le_rfl rfl
  · rintro ⟨C, hCB, n, hn⟩
    obtain ⟨m, hm⟩ := le_iff_forall_exists_approx_le.mp hCB n
    exact depth_lt_top_iff.mpr ⟨m, hn ▸ hm⟩

/-- Emptiness characterization for basic Ellentuck sets in terms of `depth`. -/
theorem matSet_eq_empty_iff_depth_eq_top {B : R} {a : AR} : matSet a B = ∅ ↔ depth B a = ⊤ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← depth_lt_top_iff_matSet_nonempty, not_lt, top_le_iff]

/-- Depth is monotone with respect to `IsInitSegAR R` (via Axiom A.2(3)). -/
theorem depth_mono_initSeg {B : R} {a b : AR} (hab : IsInitSegAR R a b) :
    depth B a ≤ depth B b := by
  by_cases htop : depth B b = ⊤
  · exact htop ▸ le_top
  · obtain ⟨k, hk⟩ := exists_depth_eq_natCast_of_lt_top (lt_top_iff_ne_top.mpr htop)
    have hbk : b ≤ approx k B := (depth_eq_coe_iff.mp hk).1
    obtain ⟨d, ⟨p, q, C, hpq, rfl, hCq⟩, had⟩ :=
      exists_initSeg_le_of_initSeg_of_le (isInitSegAR_iff.mp hab) hbk
    obtain ⟨rfl, hCB⟩ := approx_eq_iff_le hCq
    have hpB : approx p C = approx p B := hCB p hpq
    have hap : a ≤ approx p B := hpB ▸ had
    exact (depth_le_of_le_approx hap).trans (hk ▸ Nat.cast_le.mpr hpq)

/-- If `depth B a ≤ k` and `A ∈ approxSet k B`, then `depth A a = depth B a`. -/
theorem depth_eq_of_mem_approxSet {B A : R} {a : AR} {k : ℕ}
    (hdepth : depth B a ≤ (k : ℕ∞)) (hA : A ∈ approxSet k B) : depth A a = depth B a := by
  obtain ⟨d', hd'⟩ := exists_depth_eq_natCast_of_lt_top
    (lt_of_le_of_lt hdepth (ENat.natCast_lt_top k))
  have hd'k : d' ≤ k := Nat.cast_le.mp (hd' ▸ hdepth)
  obtain ⟨h1, h2⟩ := depth_eq_coe_iff.mp hd'
  have hAd' : approx d' A = approx d' B := approx_eq_of_mem_approxSet_of_le hA hd'k
  have hAj : ∀ j < d', approx j A = approx j B :=
    fun j hj ↦ approx_eq_of_mem_approxSet_of_le hA (hj.le.trans hd'k)
  rw [hd', depth_eq_coe_iff]
  refine ⟨hAd' ▸ h1, fun j hj ↦ ?_⟩
  rw [hAj j hj]
  exact h2 j hj

/-- If `depth B a ≤ k` and `A ∈ approxSet k B`, then `matSet a A` is nonempty. -/
theorem matSet_nonempty_of_depth_le {B A : R} {a : AR} {k : ℕ}
    (hdepth : depth B a ≤ (k : ℕ∞)) (hA : A ∈ approxSet k B) : (matSet a A).Nonempty := by
  rw [← depth_lt_top_iff_matSet_nonempty, depth_eq_of_mem_approxSet hdepth hA]
  exact lt_of_le_of_lt hdepth (ENat.natCast_lt_top k)

/-- Axiom A.3(2) phrased in terms of `approxSet`, `matSet`, and `depth`. -/
theorem exists_mem_approxSet_matSet_subset {A B : R} {a : AR} {k : ℕ}
    (hAB : A ≤ B) (hne : (matSet a A).Nonempty) (hdepth : depth B a = (k : ℕ∞)) :
    ∃ A' ∈ approxSet k B, (matSet a A').Nonempty ∧ matSet a A' ⊆ matSet a A := by
  obtain ⟨hk1, hk2⟩ := depth_eq_coe_iff.mp hdepth
  obtain ⟨C, hCA, n, hn⟩ := hne
  obtain ⟨A', hA'B, hA'k, hne', hsub⟩ :=
    exists_matSet_subset_of_le hAB ⟨C, hCA, n, hn⟩ hk1 hk2
  exact ⟨A', mem_approxSet_iff.mpr ⟨hA'B, hA'k⟩, hne', fun D hD ↦ hsub D hD⟩

/-- Axiom A.4 phrased in terms of `approxSet`, `matSet`, `lengthAR`, and `depth`. -/
theorem exists_mem_approxSet_pigeonhole_approx_succ {B : R} {a : AR} {k : ℕ}
    (O : Set AR) (hdepth : depth B a = (k : ℕ∞)) :
    ∃ A ∈ approxSet k B,
      (∀ C ∈ matSet a A, approx (lengthAR R a + 1) C ∈ O) ∨
        (∀ C ∈ matSet a A, approx (lengthAR R a + 1) C ∉ O) := by
  obtain ⟨D, hD⟩ := exists_approx_lengthAR R a
  obtain ⟨hk1, hk2⟩ := depth_eq_coe_iff.mp hdepth
  obtain ⟨A, hAB, hAk, hor⟩ := pigeonhole_approx_succ O hD hk1 hk2
  refine ⟨A, mem_approxSet_iff.mpr ⟨hAB, hAk⟩, ?_⟩
  rcases hor with hIn | hOut
  · exact Or.inl fun C hC ↦
      hIn C (mem_matSet_iff_le_and_approx_lengthAR.mp hC).1
        (mem_matSet_iff_le_and_approx_lengthAR.mp hC).2
  · exact Or.inr fun C hC ↦
      hOut C (mem_matSet_iff_le_and_approx_lengthAR.mp hC).1
        (mem_matSet_iff_le_and_approx_lengthAR.mp hC).2

end ConesMatSetsAndDepth

section MetricAndPolish

open Topology

section Embedding

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- Every approximation cylinder `{B : R | approx n B = a}` is clopen in the metric topology. -/
theorem isClopen_cylinder (n : ℕ) (a : AR) : IsClopen {B : R | approx n B = a} := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [isOpen_iff_approx]
    intro A hA
    exact ⟨n, fun B hB hBa ↦ hA ((hB : approx n B = approx n A).symm.trans (hBa : approx n B = a))⟩
  · rw [isOpen_iff_approx]
    intro A hA
    exact ⟨n, fun B hB ↦ (hB : approx n B = approx n A).trans (hA : approx n A = a)⟩

private def toApproxSeq (A : R) : ℕ → AR := fun n ↦ approx n A

private lemma isClosedEmbedding_toApproxSeq :
    let _ : TopologicalSpace AR := ⊥
    IsClosedEmbedding (toApproxSeq : R → ℕ → AR) := by
  let _ : TopologicalSpace AR := ⊥
  have _ : DiscreteTopology AR := ⟨rfl⟩
  have hinj : Function.Injective (toApproxSeq : R → ℕ → AR) :=
    fun _ _ h ↦ eq_of_forall_approx_eq fun n ↦ congrFun h n
  have hind : IsInducing (toApproxSeq : R → ℕ → AR) := by
    refine ⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      have hex : ∀ A : U, ∃ n : ℕ, {B : R | approx n B = approx n A.val} ⊆ U :=
        fun A ↦ (isOpen_iff_approx U).mp hU A.val A.property
      choose n hn using hex
      refine ⟨⋃ A : U, {α : ℕ → AR | α (n A) = approx (n A) A.val}, ?_, ?_⟩
      · refine isOpen_iUnion fun A ↦ ?_
        exact (isOpen_discrete {approx (n A) A.val}).preimage
          (continuous_apply (A := fun _ : ℕ ↦ AR) (n A))
      · ext B
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, toApproxSeq]
        exact ⟨fun ⟨A, hAB⟩ ↦ hn A hAB, fun hBU ↦ ⟨⟨B, hBU⟩, rfl⟩⟩
    · rintro ⟨V, hV, rfl⟩
      rw [isOpen_iff_approx]
      intro A hA
      obtain ⟨I, u, hu, hIV⟩ := isOpen_pi_iff.mp hV (toApproxSeq A) hA
      refine ⟨I.sup id, fun B hB ↦ hIV fun i hi ↦ ?_⟩
      have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
      have hi_eq : approx i B = approx i A := approx_eq_of_approx_eq_of_le hB hle
      simpa [toApproxSeq, hi_eq] using (hu i hi).2
  have hclosed : IsClosed (Set.range (toApproxSeq : R → ℕ → AR)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro α hα
    have hnot : ¬ ∀ n : ℕ, ∃ A : R, ∀ i ≤ n, approx i A = α i :=
      fun h ↦ hα (let ⟨A, hA⟩ := closed_in_baire α h; ⟨A, funext hA⟩)
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    refine ⟨{β : ℕ → AR | ∀ i ∈ Finset.range (n + 1), β i = α i}, ?_, ?_, fun _ _ ↦ rfl⟩
    · rintro β hβ ⟨A, rfl⟩
      obtain ⟨i, hi, hne⟩ := hn A
      exact hne (hβ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    · have hEq : {β : ℕ → AR | ∀ i ∈ Finset.range (n + 1), β i = α i} =
          ⋂ i ∈ Finset.range (n + 1), (fun β : ℕ → AR ↦ β i) ⁻¹' {α i} := by
        ext β
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hEq]
      exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete {α i}).preimage (continuous_apply i)
  exact ⟨⟨hind, hinj⟩, hclosed⟩

end Embedding

/-- Every topological Ramsey space is Hausdorff (`T2Space`) in its metric topology. -/
scoped instance (priority := 100) instT2Space (R : Type u) [Preorder R] [TopologicalSpace R]
    {AR : Type v} [Preorder AR] [TopologicalRamseySpace R AR] : T2Space R := by
  let _ : TopologicalSpace AR := ⊥
  have _ : DiscreteTopology AR := ⟨rfl⟩
  exact isClosedEmbedding_toApproxSeq.isEmbedding.t2Space

/-- Every topological Ramsey space is totally disconnected in its metric topology. -/
scoped instance (priority := 100) instTotallyDisconnectedSpace (R : Type u) [Preorder R]
    [TopologicalSpace R] {AR : Type v} [Preorder AR] [TopologicalRamseySpace R AR] :
    TotallyDisconnectedSpace R := by
  let _ : TopologicalSpace AR := ⊥
  have _ : DiscreteTopology AR := ⟨rfl⟩
  exact isClosedEmbedding_toApproxSeq.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

section ConesAndPolish

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

include AR in
/-- Every cone `cone B` (`[B]`) is closed in the metric topology. -/
theorem isClosed_cone (B : R) : IsClosed (cone B) := by
  rw [← isOpen_compl_iff, isOpen_iff_approx]
  intro A hA
  change ¬ A ≤ B at hA
  rw [le_iff_forall_exists_approx_le] at hA
  push Not at hA
  obtain ⟨n, hn⟩ := hA
  refine ⟨n, fun C hC hCB ↦ ?_⟩
  obtain ⟨m, hm⟩ := le_iff_forall_exists_approx_le.mp hCB n
  exact hn m (hC ▸ hm)

/-- Every basic Ellentuck set `matSet a B` (`[a, B]`) is closed in the metric topology. -/
theorem isClosed_matSet (a : AR) (B : R) : IsClosed (matSet a B) := by
  have hEq : matSet a B = cone B ∩ {A : R | approx (lengthAR R a) A = a} := by
    ext A
    exact mem_matSet_iff_le_and_approx_lengthAR
  rw [hEq]
  exact (isClosed_cone B).inter (isClopen_cylinder (lengthAR R a) a).isClosed

/-- Every approximation set `approxSet n B` (`[n, B]`) is closed in the metric topology. -/
theorem isClosed_approxSet (n : ℕ) (B : R) : IsClosed (approxSet n B) :=
  isClosed_matSet (approx n B) B

/-- The set `approxBelow B = {a : AR | ∃ m : ℕ, a ≤ approx m B}` of approximations finitized by
`B : R`. -/
def approxBelow (B : R) : Set AR := {a : AR | ∃ m : ℕ, a ≤ approx m B}

lemma approxBelow_def (B : R) : approxBelow B = {a : AR | ∃ m : ℕ, a ≤ approx m B} := by rfl

@[grind =]
lemma mem_approxBelow_iff {B : R} {a : AR} : a ∈ approxBelow B ↔ ∃ m : ℕ, a ≤ approx m B :=
  Iff.rfl

/-- Without assuming `[Countable AR]`, the finitized approximation set `approxBelow B` is always
countable. -/
theorem countable_approxBelow (B : R) : (approxBelow B).Countable := by
  have hEq : approxBelow B = ⋃ m : ℕ, {a : AR | a ≤ approx m B} := by
    ext a
    simp only [mem_approxBelow_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hEq]
  exact Set.countable_iUnion fun m ↦ (finite_le_fin (R := R) (approx m B)).countable

lemma approx_mem_approxBelow_of_le {A B : R} (h : A ≤ B) (n : ℕ) :
    approx n A ∈ approxBelow B :=
  le_iff_forall_exists_approx_le.mp h n

include AR in
/-- Every cone `cone B` (`[B]`) is a Polish space, without assuming `[Countable AR]`. -/
instance instPolishSpaceCone (B : R) : PolishSpace (cone B) := by
  let _ : TopologicalSpace AR := ⊥
  have _ : DiscreteTopology AR := ⟨rfl⟩
  have _ : Countable (approxBelow B) := (countable_approxBelow B).to_subtype
  have _ : PolishSpace (ℕ → approxBelow B) := TauCeti.polishSpace_pi_of_discreteTopology
  let f : cone B → (ℕ → approxBelow B) :=
    fun A n ↦ ⟨approx n A.val, approx_mem_approxBelow_of_le A.property n⟩
  let g : (ℕ → approxBelow B) → (ℕ → AR) := fun α n ↦ (α n).val
  have hf_cont : Continuous f := by
    refine continuous_pi_iff.mpr fun n ↦ ?_
    refine continuous_discrete_rng.mpr fun a ↦ ?_
    have hpre : (fun A : cone B ↦ f A n) ⁻¹' {a} =
        (Subtype.val : cone B → R) ⁻¹' {C : R | approx n C = a.val} := by
      ext A
      simp [f, Subtype.ext_iff]
    rw [hpre]
    exact (isClopen_cylinder n a.val).isOpen.preimage continuous_subtypeVal
  have hg_cont : Continuous g :=
    continuous_pi fun n ↦ continuous_subtypeVal.comp (continuous_apply n)
  have hg_inj : Function.Injective g :=
    fun _ _ h ↦ funext fun n ↦ Subtype.ext (congrFun h n)
  have hgf : IsClosedEmbedding (g ∘ f) :=
    isClosedEmbedding_toApproxSeq.comp (isClosed_cone B).isClosedEmbedding_subtypeVal
  have hf_ind : IsInducing f := .of_comp hf_cont hg_cont hgf.isInducing
  have hf_inj : Function.Injective f := Function.Injective.of_comp hgf.injective
  have hf_range : Set.range f = g ⁻¹' Set.range (g ∘ f) := by
    ext α
    refine ⟨?_, ?_⟩
    · rintro ⟨A, rfl⟩
      exact ⟨A, rfl⟩
    · rintro ⟨A, hA⟩
      exact ⟨A, hg_inj hA⟩
  have hf_closed : IsClosed (Set.range f) := by
    rw [hf_range]
    exact hgf.isClosed_range.preimage hg_cont
  exact IsClosedEmbedding.polishSpace ⟨⟨hf_ind, hf_inj⟩, hf_closed⟩

/-- Every basic Ellentuck set `matSet a B` (`[a, B]`) is a Polish space, without assuming
`[Countable AR]`. -/
instance instPolishSpaceMatSet (a : AR) (B : R) : PolishSpace (matSet a B) := by
  let f : matSet a B → cone B := fun A ↦ ⟨A.val, A.property.1⟩
  have hf_cont : Continuous f :=
    continuous_subtypeVal.subtype_mk fun A ↦ A.property.1
  have hf_ind : IsInducing f :=
    .of_comp hf_cont continuous_subtypeVal IsInducing.subtypeVal
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : cone B ↦ z.val) h)
  have hf_range : Set.range f = (Subtype.val : cone B → R) ⁻¹' matSet a B := by
    ext A
    exact ⟨fun ⟨C, hC⟩ ↦ hC ▸ C.property, fun hA ↦ ⟨⟨A.val, hA⟩, rfl⟩⟩
  have hf_closed : IsClosed (Set.range f) := by
    rw [hf_range]
    exact (isClosed_matSet a B).preimage continuous_subtypeVal
  exact IsClosedEmbedding.polishSpace ⟨⟨hf_ind, hf_inj⟩, hf_closed⟩

/-- Every approximation set `approxSet n B` (`[n, B]`) is a Polish space. -/
instance instPolishSpaceApproxSet (n : ℕ) (B : R) : PolishSpace (approxSet n B) :=
  instPolishSpaceMatSet (approx n B) B

section Measurable

variable [MeasurableSpace R] [BorelSpace R]

/-- Every approximation cylinder `{B : R | approx n B = a}` is Borel measurable. -/
@[measurability]
theorem measurableSet_cylinder (n : ℕ) (a : AR) :
    MeasurableSet {B : R | approx n B = a} :=
  (isClopen_cylinder n a).isClosed.measurableSet

include AR in
/-- Every cone `cone B` is Borel measurable. -/
@[measurability]
theorem measurableSet_cone (B : R) : MeasurableSet (cone B) :=
  (isClosed_cone B).measurableSet

/-- Every basic Ellentuck set `matSet a B` is Borel measurable. -/
@[measurability]
theorem measurableSet_matSet (a : AR) (B : R) : MeasurableSet (matSet a B) :=
  (isClosed_matSet a B).measurableSet

/-- Every approximation set `approxSet n B` is Borel measurable. -/
@[measurability]
theorem measurableSet_approxSet (n : ℕ) (B : R) : MeasurableSet (approxSet n B) :=
  (isClosed_approxSet n B).measurableSet

include AR in
/-- Every cone `cone B` is a standard Borel space, without assuming `[Countable AR]`. -/
instance instStandardBorelSpaceCone (B : R) : StandardBorelSpace (cone B) := inferInstance

/-- Every basic Ellentuck set `matSet a B` is a standard Borel space, without assuming
`[Countable AR]`. -/
instance instStandardBorelSpaceMatSet (a : AR) (B : R) : StandardBorelSpace (matSet a B) :=
  inferInstance

/-- Every approximation set `approxSet n B` is a standard Borel space. -/
instance instStandardBorelSpaceApproxSet (n : ℕ) (B : R) :
    StandardBorelSpace (approxSet n B) :=
  inferInstance

end Measurable

end ConesAndPolish

section CountableAR

/-- When `AR` is countable, the entire topological Ramsey space `R` is Polish. -/
scoped instance (priority := 100) instPolishSpace (R : Type u) [Preorder R] [TopologicalSpace R]
    {AR : Type v} [Preorder AR] [TopologicalRamseySpace R AR] [Countable AR] : PolishSpace R := by
  let _ : TopologicalSpace AR := ⊥
  have _ : DiscreteTopology AR := ⟨rfl⟩
  have _ : PolishSpace (ℕ → AR) := TauCeti.polishSpace_pi_of_discreteTopology
  exact isClosedEmbedding_toApproxSeq.polishSpace

end CountableAR

end MetricAndPolish

section EllentuckTopology

open TopologicalSpace

/-- The basis `{matSet a B | (matSet a B).Nonempty}` of nonempty basic Ellentuck sets. -/
def ellentuckBasis (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v} [Preorder AR]
    [TopologicalRamseySpace R AR] : Set (Set R) :=
  {U : Set R | ∃ (a : AR) (B : R), (matSet a B).Nonempty ∧ U = matSet a B}

lemma ellentuckBasis_def (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v} [Preorder AR]
    [TopologicalRamseySpace R AR] :
    ellentuckBasis R =
      {U : Set R | ∃ (a : AR) (B : R), (matSet a B).Nonempty ∧ U = matSet a B} := by rfl

/-- The **Ellentuck topology** on `R`, generated by all basic sets `matSet a B`. -/
@[instance_reducible]
def ellentuckTopology (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v} [Preorder AR]
    [TopologicalRamseySpace R AR] : TopologicalSpace R :=
  TopologicalSpace.generateFrom (ellentuckBasis R)

lemma ellentuckTopology_def (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] :
    ellentuckTopology R = TopologicalSpace.generateFrom (ellentuckBasis R) := by rfl

section EllentuckLemmas

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

@[grind =]
lemma mem_ellentuckBasis_iff {U : Set R} :
    U ∈ ellentuckBasis R ↔ ∃ (a : AR) (B : R), (matSet a B).Nonempty ∧ U = matSet a B :=
  Iff.rfl

/-- `ellentuckBasis R` is a topological basis for `ellentuckTopology R`. -/
theorem isTopologicalBasis_ellentuckBasis :
    @IsTopologicalBasis R (ellentuckTopology R) (ellentuckBasis R) := by
  refine @IsTopologicalBasis.mk R (ellentuckTopology R) (ellentuckBasis R) ?_ ?_ rfl
  · rintro _ ⟨a₁, B₁, _, rfl⟩ _ ⟨a₂, B₂, _, rfl⟩ X ⟨hX₁, hX₂⟩
    rw [mem_matSet_iff_le_and_approx_lengthAR] at hX₁ hX₂
    let n : ℕ := max (lengthAR R a₁) (lengthAR R a₂)
    refine ⟨approxSet n X, ⟨approx n X, X, approxSet_nonempty n X, rfl⟩,
      self_mem_approxSet n X, Set.subset_inter ?_ ?_⟩
    · intro Y hY
      rw [mem_approxSet_iff] at hY
      rw [mem_matSet_iff_le_and_approx_lengthAR]
      exact ⟨le_trans hY.1 hX₁.1,
        (approx_eq_of_approx_eq_of_le hY.2 (le_max_left _ _)).trans hX₁.2⟩
    · intro Y hY
      rw [mem_approxSet_iff] at hY
      rw [mem_matSet_iff_le_and_approx_lengthAR]
      exact ⟨le_trans hY.1 hX₂.1,
        (approx_eq_of_approx_eq_of_le hY.2 (le_max_right _ _)).trans hX₂.2⟩
  · refine Set.eq_univ_of_forall fun A ↦ Set.mem_sUnion.mpr ⟨approxSet 0 A, ?_,
      self_mem_approxSet 0 A⟩
    exact ⟨approx 0 A, A, approxSet_nonempty 0 A, rfl⟩

/-- Every basic Ellentuck set `matSet a B` is open in `ellentuckTopology R`. -/
theorem isOpen_ellentuckTopology_matSet (a : AR) (B : R) :
    @IsOpen R (ellentuckTopology R) (matSet a B) := by
  by_cases hne : (matSet a B).Nonempty
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, B, hne, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact @isOpen_empty R (ellentuckTopology R)

/-- Every approximation set `approxSet n B` is open in `ellentuckTopology R`. -/
theorem isOpen_ellentuckTopology_approxSet (n : ℕ) (B : R) :
    @IsOpen R (ellentuckTopology R) (approxSet n B) :=
  isOpen_ellentuckTopology_matSet (approx n B) B

include AR in
/-- Every cone `cone B` is open in `ellentuckTopology R`. -/
theorem isOpen_ellentuckTopology_cone (B : R) :
    @IsOpen R (ellentuckTopology R) (cone B) := by
  rw [← approxSet_zero B]
  exact isOpen_ellentuckTopology_approxSet 0 B

/-- The Ellentuck topology `ellentuckTopology R` refines the metric topology on `R`. -/
theorem ellentuckTopology_le_instTopologicalSpace :
    ellentuckTopology R ≤ ‹TopologicalSpace R› := by
  intro U hU
  rw [@isOpen_iff_forall_mem_open R (ellentuckTopology R)]
  intro A hA
  obtain ⟨n, hn⟩ := (isOpen_iff_approx U).mp hU A hA
  refine ⟨approxSet n A, fun B hB ↦ hn (mem_approxSet_iff.mp hB).2,
    isOpen_ellentuckTopology_approxSet n A, self_mem_approxSet n A⟩

/-- Every basic Ellentuck set `matSet a B` is clopen in `ellentuckTopology R`. -/
theorem isClopen_ellentuckTopology_matSet (a : AR) (B : R) :
    @IsClopen R (ellentuckTopology R) (matSet a B) :=
  ⟨(isClosed_matSet a B).mono ellentuckTopology_le_instTopologicalSpace,
    isOpen_ellentuckTopology_matSet a B⟩

/-- Every approximation set `approxSet n B` is clopen in `ellentuckTopology R`. -/
theorem isClopen_ellentuckTopology_approxSet (n : ℕ) (B : R) :
    @IsClopen R (ellentuckTopology R) (approxSet n B) :=
  isClopen_ellentuckTopology_matSet (approx n B) B

include AR in
/-- Every cone `cone B` is clopen in `ellentuckTopology R`. -/
theorem isClopen_ellentuckTopology_cone (B : R) :
    @IsClopen R (ellentuckTopology R) (cone B) :=
  ⟨(isClosed_cone B).mono ellentuckTopology_le_instTopologicalSpace,
    isOpen_ellentuckTopology_cone B⟩

section MeasurableEllentuck

variable [MeasurableSpace R] [BorelSpace R]

/-- Every metric-Borel subset of `R` is Borel measurable in `ellentuckTopology R`. -/
theorem measurableSet_ellentuckTopology_of_measurableSet {S : Set R} (hS : MeasurableSet S) :
    @MeasurableSet R (@borel R (ellentuckTopology R)) S := by
  have hle : ‹MeasurableSpace R› ≤ @borel R (ellentuckTopology R) := by
    rw [BorelSpace.measurable_eq (α := R)]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have hU' : @IsOpen R (ellentuckTopology R) U :=
      ellentuckTopology_le_instTopologicalSpace U hU
    let _ : TopologicalSpace R := ellentuckTopology R
    let _ : MeasurableSpace R := borel R
    have _ : BorelSpace R := ⟨rfl⟩
    exact hU'.measurableSet
  exact hle S hS

/-- Every metric-Borel subset of `R` has the property of Baire in `ellentuckTopology R`. -/
theorem baireMeasurableSet_ellentuckTopology_of_measurableSet {S : Set R} (hS : MeasurableSet S) :
    @BaireMeasurableSet R (ellentuckTopology R) S := by
  have hS' : @MeasurableSet R (@borel R (ellentuckTopology R)) S :=
    measurableSet_ellentuckTopology_of_measurableSet hS
  let _ : TopologicalSpace R := ellentuckTopology R
  let _ : MeasurableSpace R := borel R
  have _ : BorelSpace R := ⟨rfl⟩
  exact hS'.baireMeasurableSet

end MeasurableEllentuck

end EllentuckLemmas

end EllentuckTopology

section FusionSequences

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- A **fusion sequence** is a sequence `A : ℕ → R` such that `A (n + 1) ∈ approxSet n (A n)`
for every `n : ℕ`. -/
def IsFusionSeq (A : ℕ → R) : Prop := ∀ n : ℕ, A (n + 1) ∈ approxSet n (A n)

lemma isFusionSeq_def (A : ℕ → R) :
    IsFusionSeq A = (∀ n : ℕ, A (n + 1) ∈ approxSet n (A n)) := by rfl

@[grind =]
lemma isFusionSeq_iff {A : ℕ → R} :
    IsFusionSeq A ↔ ∀ n : ℕ, A (n + 1) ∈ approxSet n (A n) := Iff.rfl

/-- Any constant sequence is a fusion sequence. -/
lemma isFusionSeq_const (B : R) : IsFusionSeq (fun _ : ℕ ↦ B) :=
  fun n ↦ self_mem_approxSet n B

lemma IsFusionSeq.le_succ {A : ℕ → R} (hA : IsFusionSeq A) (n : ℕ) : A (n + 1) ≤ A n :=
  (mem_approxSet_iff.mp (hA n)).1

lemma IsFusionSeq.approx_succ {A : ℕ → R} (hA : IsFusionSeq A) (n : ℕ) :
    approx n (A (n + 1)) = approx n (A n) :=
  (mem_approxSet_iff.mp (hA n)).2

/-- A fusion sequence is antitone: `m ≤ n → A n ≤ A m`. -/
lemma IsFusionSeq.antitone {A : ℕ → R} (hA : IsFusionSeq A) : Antitone A :=
  antitone_nat_of_succ_le hA.le_succ

/-- Along a fusion sequence, `approx m (A n) = approx m (A m)` for all `m ≤ n`. -/
lemma IsFusionSeq.approx_eq_of_le {A : ℕ → R} (hA : IsFusionSeq A) {m n : ℕ} (hmn : m ≤ n) :
    approx m (A n) = approx m (A m) := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hmn
    rfl
  | succ n ih =>
    rcases hmn.eq_or_lt with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      exact (approx_eq_of_approx_eq_of_le (hA.approx_succ n) hmn').trans (ih hmn')

lemma IsFusionSeq.mem_approxSet_of_le {A : ℕ → R} (hA : IsFusionSeq A) {m n : ℕ}
    (hmn : m ≤ n) : A n ∈ approxSet m (A m) :=
  mem_approxSet_iff.mpr ⟨hA.antitone hmn, hA.approx_eq_of_le hmn⟩

/-- The unique **fusion limit** `lim_n A_n` of a fusion sequence `A : ℕ → R`. -/
noncomputable def fusionLim {A : ℕ → R} (hA : IsFusionSeq A) : R :=
  Classical.choose (closed_in_baire (fun n ↦ approx n (A n))
    fun n ↦ ⟨A n, fun _ hi ↦ hA.approx_eq_of_le hi⟩)

/-- The `n`-th approximation of `fusionLim hA` equals `approx n (A n)`. -/
@[simp, grind =]
theorem approx_fusionLim {A : ℕ → R} (hA : IsFusionSeq A) (n : ℕ) :
    approx n (fusionLim hA) = approx n (A n) :=
  Classical.choose_spec (closed_in_baire (fun n ↦ approx n (A n))
    fun n ↦ ⟨A n, fun _ hi ↦ hA.approx_eq_of_le hi⟩) n

/-- The fusion limit satisfies `fusionLim hA ≤ A k` for every `k : ℕ`. -/
theorem fusionLim_le {A : ℕ → R} (hA : IsFusionSeq A) (k : ℕ) : fusionLim hA ≤ A k := by
  rw [le_iff_forall_exists_approx_le]
  intro n
  have hAk : A (max n k) ≤ A k := hA.antitone (le_max_right n k)
  obtain ⟨m, hm⟩ := le_iff_forall_exists_approx_le.mp hAk n
  refine ⟨m, ?_⟩
  rwa [approx_fusionLim hA n, ← hA.approx_eq_of_le (le_max_left n k)]

/-- The fusion limit belongs to `approxSet n (A n)` for every `n : ℕ`. -/
theorem fusionLim_mem_approxSet {A : ℕ → R} (hA : IsFusionSeq A) (n : ℕ) :
    fusionLim hA ∈ approxSet n (A n) :=
  mem_approxSet_iff.mpr ⟨fusionLim_le hA n, approx_fusionLim hA n⟩

/-- Uniqueness of the fusion limit: any `L ∈ ⋂ n, approxSet n (A n)` equals `fusionLim hA`. -/
theorem eq_fusionLim_of_forall_mem_approxSet {A : ℕ → R} (hA : IsFusionSeq A) {L : R}
    (hL : ∀ n : ℕ, L ∈ approxSet n (A n)) : L = fusionLim hA :=
  eq_of_forall_approx_eq fun n ↦ (mem_approxSet_iff.mp (hL n)).2.trans (approx_fusionLim hA n).symm

/-- The fusion limit of a constant fusion sequence `fun _ ↦ B` is `B`. -/
theorem fusionLim_const (B : R) : fusionLim (isFusionSeq_const B) = B :=
  (eq_fusionLim_of_forall_mem_approxSet (isFusionSeq_const B) fun n ↦
    self_mem_approxSet n B).symm

/-- **Fusion-cone covering theorem (exact depth)**: for any fusion sequence `A` and any
`C ∈ cone (fusionLim hA)`, there are infinitely many `n : ℕ` for which some `s : AR` satisfies
`depth (A n) s = (n : ℕ∞)` and `C ∈ matSet s (A n)`. -/
theorem frequently_mem_matSet_of_mem_cone_fusionLim {A : ℕ → R} (hA : IsFusionSeq A)
    {C : R} (hC : C ∈ cone (fusionLim hA)) :
    ∃ᶠ n in Filter.atTop, ∃ s : AR, depth (A n) s = (n : ℕ∞) ∧ C ∈ matSet s (A n) := by
  rw [Filter.frequently_atTop]
  intro N
  let L : R := fusionLim hA
  let S : Set AR := ⋃ j ∈ Finset.range N, {a : AR | a ≤ approx j L}
  have hS_fin : S.Finite :=
    (Finset.range N).finite_toSet.biUnion fun j _ ↦ finite_le_fin (R := R) _
  have hrange_inf : (Set.range (fun k : ℕ ↦ approx k C)).Infinite :=
    Set.infinite_range_of_injective (approx_injective C)
  obtain ⟨s, ⟨k, rfl⟩, hs_notMem⟩ := (hrange_inf.sdiff hS_fin).nonempty
  have hs_gt : ∀ j < N, ¬ approx k C ≤ approx j L := by
    intro j hj hle
    exact hs_notMem (Set.mem_biUnion (Finset.mem_range.mpr hj) hle)
  have hCL : C ≤ L := mem_cone_iff.mp hC
  obtain ⟨m, hm⟩ := le_iff_forall_exists_approx_le.mp hCL k
  obtain ⟨n, hn⟩ := exists_depth_eq_natCast_of_lt_top (depth_lt_top_iff.mpr ⟨m, hm⟩)
  obtain ⟨hn1, hn2⟩ := depth_eq_coe_iff.mp hn
  have hNn : N ≤ n := by
    by_contra hltN
    exact hs_gt n (lt_of_not_ge hltN) hn1
  have hLn : L ∈ approxSet n (A n) := fusionLim_mem_approxSet hA n
  have hdepth_An : depth (A n) (approx k C) = (n : ℕ∞) := by
    rw [depth_eq_coe_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rwa [← (mem_approxSet_iff.mp hLn).2]
    · rw [← approx_eq_of_mem_approxSet_of_le hLn hj.le]
      exact hn2 j hj
  refine ⟨n, hNn, approx k C, hdepth_An, ?_⟩
  exact mem_matSet_iff.mpr ⟨le_trans hCL (fusionLim_le hA n), k, rfl⟩

/-- **Fusion-cone covering theorem (`≤_fin` form)**: for any fusion sequence `A` and any
`C ∈ cone (fusionLim hA)`, there are infinitely many `n : ℕ` for which some `s : AR` satisfies
`s ≤ approx n (A n)` and `C ∈ matSet s (A n)`. -/
theorem frequently_le_approx_mem_matSet_of_mem_cone_fusionLim {A : ℕ → R} (hA : IsFusionSeq A)
    {C : R} (hC : C ∈ cone (fusionLim hA)) :
    ∃ᶠ n in Filter.atTop, ∃ s : AR, s ≤ approx n (A n) ∧ C ∈ matSet s (A n) :=
  (frequently_mem_matSet_of_mem_cone_fusionLim hA hC).mono fun _ ⟨s, hdepth, hmat⟩ ↦
    ⟨s, (depth_eq_coe_iff.mp hdepth).1, hmat⟩

end FusionSequences

section ConcreteWitness

/-- Discrete equality preorder `x ≤ y ↔ x = y` on any type `α`. -/
@[instance_reducible]
def eqPreorder (α : Type u) : Preorder α where
  le := (· = ·)
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

@[grind =]
lemma eqPreorder_le_iff {α : Type u} (x y : α) : (eqPreorder α).le x y ↔ x = y := Iff.rfl

/-- Finite approximation map `ℕ → Bool → Option (ℕ × Bool)` sending `0` to `none` and `k + 1` to
`some (k, b)`. -/
def boolApprox : ℕ → Bool → Option (ℕ × Bool)
  | 0, _ => none
  | k + 1, b => some (k, b)

@[simp, grind =]
lemma boolApprox_zero (b : Bool) : boolApprox 0 b = none := by rfl

@[simp, grind =]
lemma boolApprox_succ (k : ℕ) (b : Bool) : boolApprox (k + 1) b = some (k, b) := by rfl

/-- Concrete finite topological Ramsey space on `Bool` equipped with discrete topology,
equality preorder, `AR = Option (ℕ × Bool)` with equality preorder, and `boolApprox`. -/
@[instance_reducible]
def boolTopologicalRamseySpace :
    @TopologicalRamseySpace Bool (Option (ℕ × Bool)) (eqPreorder Bool) inferInstance
      (eqPreorder (Option (ℕ × Bool))) := by
  let _ : Preorder Bool := eqPreorder Bool
  let _ : Preorder (Option (ℕ × Bool)) := eqPreorder (Option (ℕ × Bool))
  refine
    { nonempty_space := ⟨true⟩
      approx := boolApprox
      surj_approx := ?_
      approx_zero_eq := fun _ _ ↦ rfl
      eq_of_forall_approx_eq := ?_
      approx_eq_imp := ?_
      finite_le_fin := fun b ↦ Set.finite_singleton b
      le_iff_forall_exists_approx_le := ?_
      exists_initSeg_le_of_initSeg_of_le := ?_
      matSet_nonempty_of_depth := ?_
      exists_matSet_subset_of_le := ?_
      pigeonhole_approx_succ := ?_
      isOpen_iff_approx := ?_
      closed_in_baire := ?_ }
  · rintro (_ | ⟨k, b⟩)
    · exact ⟨0, true, rfl⟩
    · exact ⟨k + 1, b, rfl⟩
  · intro A B h
    have h1 := h 1
    simp only [boolApprox_succ, Option.some.injEq, Prod.mk.injEq] at h1
    exact h1.2
  · intro n m A B h
    cases n with
    | zero =>
      cases m with
      | zero => exact ⟨rfl, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      | succ m => simp at h
    | succ n =>
      cases m with
      | zero => simp at h
      | succ m =>
        simp only [boolApprox_succ, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, fun _ _ ↦ rfl⟩
  · intro A B
    constructor
    · rintro rfl n
      exact ⟨n, rfl⟩
    · intro h
      obtain ⟨m, hm⟩ := h 1
      cases m with
      | zero =>
        have hm' : boolApprox 1 A = boolApprox 0 B := hm
        simp at hm'
      | succ m =>
        have hm' : boolApprox 1 A = boolApprox (m + 1) B := hm
        simp only [boolApprox_succ, Option.some.injEq, Prod.mk.injEq] at hm'
        exact hm'.2
  · rintro a b c ⟨n, m, B, hnm, rfl, rfl⟩ hbc
    have hEq : boolApprox m B = c := hbc
    exact ⟨boolApprox n B, ⟨n, m, B, hnm, rfl, hEq⟩, rfl⟩
  · rintro B A a k hak _ hAB hAk
    have hEqA : A = B := hAB
    subst hEqA
    have hEq : a = boolApprox k A := hak
    exact ⟨A, rfl, k, hEq.symm⟩
  · rintro A B a k hAB hne hak _
    have hEq : A = B := hAB
    subst hEq
    exact ⟨A, rfl, rfl, hne, fun _ h ↦ h⟩
  · rintro B D a k l O _ _ _
    refine ⟨B, rfl, rfl, ?_⟩
    by_cases hmem : boolApprox (l + 1) B ∈ O
    · exact Or.inl fun C hCB _ ↦ (show C = B from hCB) ▸ hmem
    · exact Or.inr fun C hCB _ ↦ (show C = B from hCB) ▸ hmem
  · intro U
    refine ⟨fun _ A hA ↦ ⟨1, fun B hB ↦ ?_⟩, fun _ ↦ isOpen_discrete U⟩
    simp only [boolApprox_succ, Option.some.injEq, Prod.mk.injEq] at hB
    exact hB.2 ▸ hA
  · intro α hα
    obtain ⟨A, hA⟩ := hα 1
    refine ⟨A, fun n ↦ ?_⟩
    cases n with
    | zero => exact hA 0 (Nat.zero_le 1)
    | succ n =>
      obtain ⟨B, hB⟩ := hα (n + 1)
      have h1 : boolApprox 1 B = boolApprox 1 A := (hB 1 (by omega)).trans (hA 1 le_rfl).symm
      simp only [boolApprox_succ, Option.some.injEq, Prod.mk.injEq] at h1
      exact h1.2 ▸ hB (n + 1) le_rfl

/-- In `boolTopologicalRamseySpace`, the cones `cone true` and `cone false` are disjoint and
distinct, witnessing a nontrivial topological Ramsey space under standard Lean axioms. -/
theorem exists_nontrivial_topologicalRamseySpace :
    ∃ (pR : Preorder Bool) (pAR : Preorder (Option (ℕ × Bool)))
      (_ : @TopologicalRamseySpace Bool (Option (ℕ × Bool)) pR inferInstance pAR),
      @cone Bool pR true ≠ @cone Bool pR false ∧
      Disjoint (@cone Bool pR true) (@cone Bool pR false) := by
  let pR : Preorder Bool := eqPreorder Bool
  let pAR : Preorder (Option (ℕ × Bool)) := eqPreorder (Option (ℕ × Bool))
  let inst : @TopologicalRamseySpace Bool (Option (ℕ × Bool)) pR inferInstance pAR :=
    boolTopologicalRamseySpace
  refine ⟨pR, pAR, inst, ?_, ?_⟩
  · intro hEq
    have ht : true ∈ @cone Bool pR true := @self_mem_cone Bool pR true
    rw [hEq] at ht
    have ht' : true = false := ht
    exact Bool.false_ne_true ht'.symm
  · rw [Set.disjoint_left]
    intro b h1 h2
    have h1' : b = true := h1
    have h2' : b = false := h2
    exact Bool.false_ne_true (h2'.symm.trans h1')

end ConcreteWitness

end TopologicalRamseySpace

end PaperLib.SetTheory.Ramsey
