module

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Difference-Constraint Systems and Directed-Incidence Total Unimodularity

This module develops optional single-coordinate row vectors (`Matrix.optionSingle`), unified
difference-or-unit rows (`Matrix.IsDifferenceOrUnitRow`), anchored option evaluation
(`Matrix.evalOption`), and difference-constraint polyhedra (`Matrix.differencePolyhedron`,
`Matrix.differenceBoxPolyhedron`), and proves the Poincaré–Heller–Tompkins total unimodularity
theorem together with Hoffman–Kruskal extreme-point integrality and integer-hull exactness:

- **Difference-or-unit rows**: `Matrix.IsDifferenceOrUnitRow r` expresses `r : n → R` as
  `optionSingle a 1 - optionSingle b 1` for `a b : Option n`, simultaneously unifying the zero row,
  positive unit rows `Pi.single a 1`, negative unit rows `-Pi.single b 1`, and directed difference
  rows `Pi.single a 1 - Pi.single b 1`.
- **Poincaré–Heller–Tompkins theorem**: over any commutative ring `R`, any matrix `A : Matrix m n R`
  every row of which satisfies `Matrix.IsDifferenceOrUnitRow` is `Matrix.IsTotallyUnimodular`
  (`Matrix.isTotallyUnimodular_of_differenceOrUnitRows`), proved by lifting to `ℤ` along
  `Int.castRingHom R` and inducting on minor dimension via Laplace cofactor expansion on rows with
  at most one nonzero entry and adjugate annihilation on zero-row-sum submatrices.
- **Difference-polyhedron integrality**: for `[Finite m] [Finite n]` and integer bound vectors
  `c : m → ℤ` and `ℓ u : n → ℤ`, every extreme point of `differencePolyhedron` (and
  `differenceBoxPolyhedron`) belongs to `intPoints n`, its `integerHull` equals the polyhedron
  itself, and every feasible real point lies in the convex hull of its integer points.
- **Positive and odd-cycle separation witnesses**: nontrivial positive witness on `Fin 2 → ℝ` for
  `x₀ - x₁ ≤ 0` on `[0, 1]²`, contrasted with the odd-cycle edge-sum polytope
  `x₀ + x₁ ≤ 1, x₁ + x₂ ≤ 1, x₀ + x₂ ≤ 1` on `[0, 1]³` (`det = 2`, fractional extreme point
  `(1/2, 1/2, 1/2) ∉ intPoints (Fin 3)`, and `integerHull Q ≠ Q`).

## Main declarations

- `Matrix.optionSingle`, `Matrix.IsDifferenceOrUnitRow`, `Matrix.evalOption`: optional coordinate
  basis vectors, unified difference-or-unit row predicate, and zero-anchored `Option` evaluation.
- `Matrix.IsTotallyUnimodular.map`, `Matrix.isTotallyUnimodular_of_differenceOrUnitRows`,
  `Matrix.isTotallyUnimodular_of_optionSingle_sub`,
  `Matrix.isTotallyUnimodular_of_single_sub_single`: ring-homomorphism transfer and
  Poincaré–Heller–Tompkins total unimodularity for difference-or-unit and directed-incidence
  matrices over any commutative ring.
- `Matrix.differencePolyhedron`, `Matrix.differenceBoxPolyhedron`,
  `Matrix.extremePoints_differencePolyhedron_subset_intPoints`,
  `Matrix.integerHull_differencePolyhedron_eq`,
  `Matrix.mem_convexHull_int_differencePolyhedron`,
  `Matrix.extremePoints_differenceBoxPolyhedron_subset_intPoints`,
  `Matrix.integerHull_differenceBoxPolyhedron_eq`,
  `Matrix.mem_convexHull_int_differenceBoxPolyhedron`: difference-constraint polyhedra,
  extreme-point integrality, and integer-hull exactness.
- `oddCycleSumMatrix`, `oddCycleSumPolytope`, `not_isTotallyUnimodular_oddCycleSumMatrix`,
  `half_mem_extremePoints_oddCycleSumPolytope`, `integerHull_oddCycleSumPolytope_ne`: odd-cycle
  edge-sum separation witnesses on `Fin 3 → ℝ`.

## References

* Christoph Buchheim, *Extended Formulations for Binary Optimal Control Problems*,
  arXiv:2401.03942 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Optional coordinate rows and the difference-or-unit row predicate -/

section DifferenceRows

/-- Optional coordinate vector in `n → R`: maps `none` to `0` and `some j` to `Pi.single j v`. -/
def optionSingle {n R : Type*} [DecidableEq n] [Zero R] (o : Option n) (v : R) : n → R :=
  match o with
  | none => 0
  | some j => Pi.single j v

/-- Definitional unfolding of `Matrix.optionSingle`. -/
lemma optionSingle_def {n R : Type*} [DecidableEq n] [Zero R] (o : Option n) (v : R) :
    optionSingle o v = match o with | none => 0 | some j => Pi.single j v :=
  rfl

@[simp, grind =]
lemma optionSingle_none {n R : Type*} [DecidableEq n] [Zero R] (v : R) :
    optionSingle (none : Option n) v = 0 :=
  rfl

@[simp, grind =]
lemma optionSingle_some {n R : Type*} [DecidableEq n] [Zero R] (j : n) (v : R) :
    optionSingle (some j) v = Pi.single j v :=
  rfl

@[simp, grind =]
lemma optionSingle_zero {n R : Type*} [DecidableEq n] [Zero R] (o : Option n) :
    optionSingle o (0 : R) = 0 := by
  cases o <;> simp

/-- A row `r : n → R` is a *difference-or-unit row* if `r = optionSingle a 1 - optionSingle b 1`
for some `a b : Option n`, unifying `0`, `Pi.single a 1`, `-Pi.single b 1`, and
`Pi.single a 1 - Pi.single b 1`. -/
def IsDifferenceOrUnitRow {n R : Type*} [DecidableEq n] [Zero R] [One R] [Sub R]
    (r : n → R) : Prop :=
  ∃ a b : Option n, r = optionSingle a 1 - optionSingle b 1

/-- Definitional unfolding of `Matrix.IsDifferenceOrUnitRow`. -/
lemma isDifferenceOrUnitRow_def {n R : Type*} [DecidableEq n] [Zero R] [One R] [Sub R]
    (r : n → R) :
    IsDifferenceOrUnitRow r = (∃ a b : Option n, r = optionSingle a 1 - optionSingle b 1) :=
  rfl

@[simp, grind =]
lemma isDifferenceOrUnitRow_iff {n R : Type*} [DecidableEq n] [Zero R] [One R] [Sub R]
    {r : n → R} :
    IsDifferenceOrUnitRow r ↔ ∃ a b : Option n, r = optionSingle a 1 - optionSingle b 1 :=
  Iff.rfl

/-- The zero row is a difference-or-unit row over any additive group with `1`. -/
theorem isDifferenceOrUnitRow_zero {n R : Type*} [DecidableEq n] [AddGroup R] [One R] :
    IsDifferenceOrUnitRow (0 : n → R) :=
  ⟨none, none, by simp⟩

/-- Every positive standard basis row `Pi.single j 1` is a difference-or-unit row. -/
theorem isDifferenceOrUnitRow_single_one {n R : Type*} [DecidableEq n] [AddGroup R] [One R]
    (j : n) :
    IsDifferenceOrUnitRow (Pi.single j (1 : R)) :=
  ⟨some j, none, by simp⟩

/-- Every negative standard basis row `-Pi.single j 1` is a difference-or-unit row. -/
theorem isDifferenceOrUnitRow_neg_single_one {n R : Type*} [DecidableEq n] [AddGroup R] [One R]
    (j : n) :
    IsDifferenceOrUnitRow (-Pi.single j (1 : R)) :=
  ⟨none, some j, by simp⟩

/-- Every directed coordinate-difference row `Pi.single i 1 - Pi.single j 1` is a
difference-or-unit row. -/
theorem isDifferenceOrUnitRow_single_sub_single {n R : Type*} [DecidableEq n] [Zero R] [One R]
    [Sub R] (i j : n) :
    IsDifferenceOrUnitRow (Pi.single i (1 : R) - Pi.single j (1 : R) : n → R) :=
  ⟨some i, some j, rfl⟩

/-- Negating a difference-or-unit row swaps its positive and negative optional coordinates. -/
theorem IsDifferenceOrUnitRow.neg {n R : Type*} [DecidableEq n] [AddCommGroup R] [One R]
    {r : n → R} (hr : IsDifferenceOrUnitRow r) :
    IsDifferenceOrUnitRow (-r) := by
  rcases hr with ⟨a, b, rfl⟩
  exact ⟨b, a, by simp⟩

end DifferenceRows

/-! ### Poincaré–Heller–Tompkins total unimodularity -/

section PoincareTotalUnimodularity

/-- Mapping a totally unimodular matrix along a ring homomorphism preserves total unimodularity. -/
theorem IsTotallyUnimodular.map {m n R S : Type*} [CommRing R] [CommRing S] {A : Matrix m n R}
    (hA : A.IsTotallyUnimodular) (φ : R →+* S) :
    (A.map φ).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  obtain ⟨s, hs⟩ := hA k f g
  refine ⟨s, ?_⟩
  have hsub : (A.map φ).submatrix f g = φ.mapMatrix (A.submatrix f g) := by
    ext p q
    rfl
  rw [hsub, ← φ.map_det, ← hs]
  cases s <;> simp

/-- Pulling back `optionSingle o 1` along an injective map `g : m → n` yields `optionSingle o' 1`
for a suitable `o' : Option m`. -/
private lemma optionSingle_comp_injective {m n R : Type*} [DecidableEq m] [DecidableEq n]
    [Zero R] [One R] {g : m → n} (hg : Function.Injective g) (o : Option n) :
    ∃ o' : Option m, (fun j ↦ optionSingle o (1 : R) (g j)) = optionSingle o' (1 : R) := by
  classical
  by_cases h : ∃ j₀ : m, o = some (g j₀)
  · rcases h with ⟨j₀, rfl⟩
    refine ⟨some j₀, funext fun j ↦ ?_⟩
    simp only [optionSingle_some, Pi.single_apply, hg.eq_iff]
  · refine ⟨none, funext fun j ↦ ?_⟩
    cases o with
    | none => simp
    | some c =>
      have hne : g j ≠ c := fun heq ↦ h ⟨j, congrArg some heq.symm⟩
      simp [Pi.single_eq_of_ne hne]

/-- Square integer matrices over `Fin k` whose rows have the form
`optionSingle (p i) 1 - optionSingle (q i) 1` have determinant in `{-1, 0, 1}`. -/
private lemma det_optionSingle_sub_mem_range_sign {k : ℕ} :
    ∀ (p q : Fin k → Option (Fin k)),
      (of fun i j : Fin k ↦ optionSingle (p i) (1 : ℤ) j - optionSingle (q i) (1 : ℤ) j).det ∈
        Set.range SignType.cast := by
  induction k with
  | zero =>
    intro p q
    exact ⟨1, by simp⟩
  | succ k ih =>
    intro p q
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
      of fun i j ↦ optionSingle (p i) (1 : ℤ) j - optionSingle (q i) (1 : ℤ) j
    by_cases hall : ∀ i : Fin (k + 1), (p i).isSome ∧ (q i).isSome
    · refine ⟨0, ?_⟩
      simp only [SignType.coe_zero]
      have hmul0 : M *ᵥ (fun _ : Fin (k + 1) ↦ (1 : ℤ)) = 0 := by
        ext i
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hall i).1
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall i).2
        simp [M, mulVec, dotProduct, ha, hb]
      have hadj := congrFun (congrArg (· *ᵥ fun _ : Fin (k + 1) ↦ (1 : ℤ)) (adjugate_mul M)) 0
      rw [← mulVec_mulVec, hmul0, mulVec_zero, Pi.zero_apply, smul_mulVec, one_mulVec,
        Pi.smul_apply, smul_eq_mul, mul_one] at hadj
      exact hadj
    · have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), p i₀ = none ∨ q i₀ = none := by
        by_contra! hc
        exact hall fun i ↦
          ⟨Option.ne_none_iff_isSome.mp (hc i).1, Option.ne_none_iff_isSome.mp (hc i).2⟩
      have hunit : ∃ (j₀ : Fin (k + 1)) (s : SignType),
          M i₀ = Pi.single (M := fun _ ↦ ℤ) j₀ (s : ℤ) := by
        rcases hi₀ with hp | hq
        · rcases hq : q i₀ with _ | b
          · exact ⟨0, 0, funext fun j ↦ by simp [M, hp, hq]⟩
          · exact ⟨b, -1, funext fun j ↦ by by_cases hjb : j = b <;> simp [M, hp, hq, hjb]⟩
        · rcases hp : p i₀ with _ | a
          · exact ⟨0, 0, funext fun j ↦ by simp [M, hp, hq]⟩
          · exact ⟨a, 1, funext fun j ↦ by simp [M, hp, hq]⟩
      obtain ⟨j₀, s, hrow⟩ := hunit
      have hexp := det_succ_row M i₀
      have hrow_apply : ∀ j : Fin (k + 1), M i₀ j = Pi.single (M := fun _ ↦ ℤ) j₀ (s : ℤ) j :=
        congrFun hrow
      simp_rw [hrow_apply] at hexp
      rw [Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [Pi.single_eq_of_ne hj]),
        Pi.single_eq_same] at hexp
      have hp' := fun r : Fin k ↦
        optionSingle_comp_injective (R := ℤ) (Fin.succAbove_right_injective (p := j₀))
          (p (i₀.succAbove r))
      have hq' := fun r : Fin k ↦
        optionSingle_comp_injective (R := ℤ) (Fin.succAbove_right_injective (p := j₀))
          (q (i₀.succAbove r))
      choose p' hp'_eq using hp'
      choose q' hq'_eq using hq'
      have hsub_eq : M.submatrix i₀.succAbove j₀.succAbove =
          of fun r c : Fin k ↦ optionSingle (p' r) (1 : ℤ) c - optionSingle (q' r) (1 : ℤ) c := by
        ext r c
        have hpr := congrFun (hp'_eq r) c
        have hqr := congrFun (hq'_eq r) c
        dsimp only [M, submatrix_apply, of_apply]
        rw [hpr, hqr]
      obtain ⟨t, ht⟩ := ih p' q'
      rw [hexp, hsub_eq, ← ht]
      rcases neg_one_pow_eq_or ℤ ((i₀ : ℕ) + (j₀ : ℕ)) with hp | hp
      · exact ⟨s * t, by rw [hp, one_mul, SignType.coe_mul]⟩
      · exact ⟨-(s * t), by rw [hp, neg_one_mul, SignType.coe_neg, SignType.coe_mul, neg_mul]⟩

/-- **Poincaré–Heller–Tompkins total unimodularity for optional coordinate differences.** Over any
commutative ring `R`, the matrix with `(i, j)`-entry
`optionSingle (pos i) 1 j - optionSingle (neg i) 1 j` is totally unimodular. -/
theorem isTotallyUnimodular_of_optionSingle_sub {m n R : Type*} [DecidableEq n] [CommRing R]
    (pos neg : m → Option n) :
    (of fun i j ↦
      optionSingle (pos i) (1 : R) j - optionSingle (neg i) (1 : R) j).IsTotallyUnimodular := by
  let A_ℤ : Matrix m n ℤ :=
    of fun i j ↦ optionSingle (pos i) (1 : ℤ) j - optionSingle (neg i) (1 : ℤ) j
  have hA_ℤ : A_ℤ.IsTotallyUnimodular := by
    intro k f g _ hg
    have hp := fun r : Fin k ↦ optionSingle_comp_injective (R := ℤ) hg (pos (f r))
    have hq := fun r : Fin k ↦ optionSingle_comp_injective (R := ℤ) hg (neg (f r))
    choose p' hp_eq using hp
    choose q' hq_eq using hq
    have hsub : A_ℤ.submatrix f g =
        of fun r c : Fin k ↦ optionSingle (p' r) (1 : ℤ) c - optionSingle (q' r) (1 : ℤ) c := by
      ext r c
      have hpr := congrFun (hp_eq r) c
      have hqr := congrFun (hq_eq r) c
      dsimp only [A_ℤ, submatrix_apply, of_apply]
      rw [hpr, hqr]
    rw [hsub]
    exact det_optionSingle_sub_mem_range_sign p' q'
  have hcast : ∀ (o : Option n) (j : n),
      ((optionSingle o (1 : ℤ) j : ℤ) : R) = optionSingle o (1 : R) j := by
    intro o j
    cases o with
    | none => simp
    | some c => by_cases hjc : j = c <;> simp [hjc]
  have hmap : A_ℤ.map (Int.castRingHom R) =
      of fun i j ↦ optionSingle (pos i) (1 : R) j - optionSingle (neg i) (1 : R) j := by
    ext i j
    simp [A_ℤ, hcast]
  rw [← hmap]
  exact hA_ℤ.map (Int.castRingHom R)

/-- **Poincaré–Heller–Tompkins total unimodularity theorem.** Over any commutative ring `R`, any
matrix `A : Matrix m n R` every row of which satisfies `IsDifferenceOrUnitRow` is totally
unimodular. -/
theorem isTotallyUnimodular_of_differenceOrUnitRows {m n R : Type*} [DecidableEq n] [CommRing R]
    {A : Matrix m n R} (hA : ∀ i, IsDifferenceOrUnitRow (A i)) :
    A.IsTotallyUnimodular := by
  choose pos neg hrow using hA
  have hA_eq :
      A = of fun i j ↦ optionSingle (pos i) (1 : R) j - optionSingle (neg i) (1 : R) j := by
    ext i j
    exact congrFun (hrow i) j
  rw [hA_eq]
  exact isTotallyUnimodular_of_optionSingle_sub pos neg

/-- Every directed arc-incidence matrix `A i j = Pi.single (src i) 1 j - Pi.single (dst i) 1 j`
over a commutative ring `R` is totally unimodular. -/
theorem isTotallyUnimodular_of_single_sub_single {m n R : Type*} [DecidableEq n] [CommRing R]
    (src dst : m → n) :
    (of fun i j ↦ Pi.single (M := fun _ ↦ R) (src i) 1 j -
      Pi.single (M := fun _ ↦ R) (dst i) 1 j).IsTotallyUnimodular :=
  isTotallyUnimodular_of_differenceOrUnitRows fun i ↦
    isDifferenceOrUnitRow_single_sub_single (src i) (dst i)

end PoincareTotalUnimodularity

/-! ### Difference-constraint polyhedra and Hoffman–Kruskal integrality -/

section DifferencePolyhedra

/-- Zero-anchored evaluation of `x : n → R` on `o : Option n` (`none ↦ 0`, `some j ↦ x j`). -/
def evalOption {n R : Type*} [Zero R] (x : n → R) : Option n → R
  | none => 0
  | some j => x j

/-- Definitional unfolding of `Matrix.evalOption`. -/
lemma evalOption_def {n R : Type*} [Zero R] (x : n → R) (o : Option n) :
    evalOption x o = match o with | none => 0 | some j => x j := by
  cases o <;> rfl

@[simp, grind =]
lemma evalOption_none {n R : Type*} [Zero R] (x : n → R) :
    evalOption x (none : Option n) = 0 :=
  rfl

@[simp, grind =]
lemma evalOption_some {n R : Type*} [Zero R] (x : n → R) (j : n) :
    evalOption x (some j) = x j :=
  rfl

/-- Pairing `optionSingle o 1` with `x : n → R` recovers `evalOption x o`. -/
@[simp]
lemma optionSingle_one_dotProduct {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (o : Option n) (x : n → R) :
    optionSingle o (1 : R) ⬝ᵥ x = evalOption x o := by
  cases o <;> simp

/-- Polyhedron in `n → ℝ` defined by coordinate box bounds `ℓ ≤ x ≤ u` and optional difference
constraints `evalOption x (pos i) - evalOption x (neg i) ≤ c i`. -/
def differencePolyhedron {m n : Type*} (pos neg : m → Option n) (c : m → ℝ) (ℓ u : n → ℝ) :
    Set (n → ℝ) :=
  {x | (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, evalOption x (pos i) - evalOption x (neg i) ≤ c i}

/-- Definitional unfolding of `Matrix.differencePolyhedron`. -/
lemma differencePolyhedron_def {m n : Type*} (pos neg : m → Option n) (c : m → ℝ) (ℓ u : n → ℝ) :
    differencePolyhedron pos neg c ℓ u =
      {x | (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧
        ∀ i, evalOption x (pos i) - evalOption x (neg i) ≤ c i} :=
  rfl

@[simp, grind =]
lemma mem_differencePolyhedron_iff {m n : Type*} {pos neg : m → Option n} {c : m → ℝ}
    {ℓ u x : n → ℝ} :
    x ∈ differencePolyhedron pos neg c ℓ u ↔
      (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, evalOption x (pos i) - evalOption x (neg i) ≤ c i :=
  Iff.rfl

/-- Every difference-constraint polyhedron is convex in `n → ℝ`. -/
theorem convex_differencePolyhedron {m n : Type*} (pos neg : m → Option n) (c : m → ℝ)
    (ℓ u : n → ℝ) :
    Convex ℝ (differencePolyhedron pos neg c ℓ u) := by
  rintro x ⟨hx_box, hx_diff⟩ y ⟨hy_box, hy_diff⟩ a b ha hb hab
  have heval : ∀ (w : n → ℝ) (s : ℝ) (o : Option n), evalOption (s • w) o = s * evalOption w o := by
    intro w s o
    cases o <;> simp
  have heval_add : ∀ (w₁ w₂ : n → ℝ) (o : Option n),
      evalOption (w₁ + w₂) o = evalOption w₁ o + evalOption w₂ o := by
    intro w₁ w₂ o
    cases o <;> simp
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc
        ℓ j = (a + b) * ℓ j := by rw [hab, one_mul]
        _ = a * ℓ j + b * ℓ j := add_mul a b (ℓ j)
        _ ≤ a * x j + b * y j :=
          add_le_add (mul_le_mul_of_nonneg_left (hx_box j).1 ha)
            (mul_le_mul_of_nonneg_left (hy_box j).1 hb)
    · calc
        a * x j + b * y j ≤ a * u j + b * u j :=
          add_le_add (mul_le_mul_of_nonneg_left (hx_box j).2 ha)
            (mul_le_mul_of_nonneg_left (hy_box j).2 hb)
        _ = (a + b) * u j := (add_mul a b (u j)).symm
        _ = u j := by rw [hab, one_mul]
  · rw [heval_add, heval_add, heval, heval, heval, heval]
    calc
      a * evalOption x (pos i) + b * evalOption y (pos i) -
          (a * evalOption x (neg i) + b * evalOption y (neg i)) =
          a * (evalOption x (pos i) - evalOption x (neg i)) +
            b * (evalOption y (pos i) - evalOption y (neg i)) := by ring
      _ ≤ a * c i + b * c i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx_diff i) ha)
          (mul_le_mul_of_nonneg_left (hy_diff i) hb)
      _ = (a + b) * c i := (add_mul a b (c i)).symm
      _ = c i := by rw [hab, one_mul]

/-- Directed-difference box polyhedron in `n → ℝ` cut out by `ℓ ≤ x ≤ u` and pure arc inequalities
`x (src i) - x (dst i) ≤ c i`. -/
def differenceBoxPolyhedron {m n : Type*} (src dst : m → n) (c : m → ℝ) (ℓ u : n → ℝ) :
    Set (n → ℝ) :=
  {x | (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, x (src i) - x (dst i) ≤ c i}

/-- Definitional unfolding of `Matrix.differenceBoxPolyhedron`. -/
lemma differenceBoxPolyhedron_def {m n : Type*} (src dst : m → n) (c : m → ℝ) (ℓ u : n → ℝ) :
    differenceBoxPolyhedron src dst c ℓ u =
      {x | (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, x (src i) - x (dst i) ≤ c i} :=
  rfl

@[simp, grind =]
lemma mem_differenceBoxPolyhedron_iff {m n : Type*} {src dst : m → n} {c : m → ℝ}
    {ℓ u x : n → ℝ} :
    x ∈ differenceBoxPolyhedron src dst c ℓ u ↔
      (∀ j, ℓ j ≤ x j ∧ x j ≤ u j) ∧ ∀ i, x (src i) - x (dst i) ≤ c i :=
  Iff.rfl

/-- `differenceBoxPolyhedron` is the specialization of `differencePolyhedron` to `some ∘ src` and
`some ∘ dst`. -/
theorem differenceBoxPolyhedron_eq_differencePolyhedron {m n : Type*} (src dst : m → n)
    (c : m → ℝ) (ℓ u : n → ℝ) :
    differenceBoxPolyhedron src dst c ℓ u =
      differencePolyhedron (fun i ↦ some (src i)) (fun i ↦ some (dst i)) c ℓ u :=
  rfl

/-- Identifies an integer-bounded `differencePolyhedron` with the two-sided box-and-row polyhedron
of its difference matrix `A_ℤ` using the redundant lower bound
`b₁ i = evalOption ℓ (pos i) - evalOption u (neg i)`. -/
private lemma differencePolyhedron_eq_box_inter {m n : Type*} [Fintype n] [DecidableEq n]
    (pos neg : m → Option n) (c : m → ℤ) (ℓ u : n → ℤ) :
    differencePolyhedron pos neg (fun i ↦ (c i : ℝ)) (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) =
      {x : n → ℝ | (fun j ↦ (ℓ j : ℝ)) ≤ x ∧ x ≤ (fun j ↦ (u j : ℝ)) ∧
        (fun i ↦ ((evalOption ℓ (pos i) - evalOption u (neg i) : ℤ) : ℝ)) ≤
          (of fun i j ↦
            optionSingle (pos i) (1 : ℤ) j - optionSingle (neg i) (1 : ℤ) j).map
              (Int.cast : ℤ → ℝ) *ᵥ x ∧
        (of fun i j ↦
          optionSingle (pos i) (1 : ℤ) j - optionSingle (neg i) (1 : ℤ) j).map
            (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (c i : ℝ))} := by
  have hcast : ∀ (o : Option n) (j : n),
      ((optionSingle o (1 : ℤ) j : ℤ) : ℝ) = optionSingle o (1 : ℝ) j := by
    intro o j
    cases o with
    | none => simp
    | some k => by_cases hjk : j = k <;> simp [hjk]
  have hmul : ∀ (x : n → ℝ) (i : m),
      ((of fun i j ↦ optionSingle (pos i) (1 : ℤ) j - optionSingle (neg i) (1 : ℤ) j).map
        (Int.cast : ℤ → ℝ) *ᵥ x) i = evalOption x (pos i) - evalOption x (neg i) := by
    intro x i
    have hrow :
        (of fun i j ↦ optionSingle (pos i) (1 : ℤ) j - optionSingle (neg i) (1 : ℤ) j).map
          (Int.cast : ℤ → ℝ) i =
        optionSingle (pos i) (1 : ℝ) - optionSingle (neg i) (1 : ℝ) := by
      ext j
      simp [hcast]
    change (of fun i j ↦ optionSingle (pos i) (1 : ℤ) j - optionSingle (neg i) (1 : ℤ) j).map
      (Int.cast : ℤ → ℝ) i ⬝ᵥ x = _
    rw [hrow, sub_dotProduct, optionSingle_one_dotProduct, optionSingle_one_dotProduct]
  ext x
  simp only [mem_differencePolyhedron_iff, Set.mem_ofPred_eq, Pi.le_def, hmul]
  constructor
  · rintro ⟨hbox, hdiff⟩
    refine ⟨fun j ↦ (hbox j).1, fun j ↦ (hbox j).2, fun i ↦ ?_, hdiff⟩
    have hlo : ((evalOption ℓ (pos i) : ℤ) : ℝ) ≤ evalOption x (pos i) := by
      cases hp : pos i with
      | none => simp
      | some j => exact (hbox j).1
    have hhi : evalOption x (neg i) ≤ ((evalOption u (neg i) : ℤ) : ℝ) := by
      cases hq : neg i with
      | none => simp
      | some j => exact (hbox j).2
    push_cast
    linarith
  · rintro ⟨hℓ, hu, -, hc⟩
    exact ⟨fun j ↦ ⟨hℓ j, hu j⟩, hc⟩

/-- **Extreme-point integrality for difference-constraint polyhedra.** For finite `m` and `n` and
integer bound vectors `c : m → ℤ` and `ℓ u : n → ℤ`, every extreme point of
`differencePolyhedron pos neg c ℓ u` lies in `intPoints n`. -/
theorem extremePoints_differencePolyhedron_subset_intPoints {m n : Type*} [Finite m] [Finite n]
    (pos neg : m → Option n) (c : m → ℤ) (ℓ u : n → ℤ) :
    Set.extremePoints ℝ
      (differencePolyhedron pos neg (fun i ↦ (c i : ℝ))
        (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) ⊆ intPoints n := by
  classical
  cases nonempty_fintype n
  rw [differencePolyhedron_eq_box_inter]
  exact (isTotallyUnimodular_of_optionSingle_sub pos neg).extremePoints_box_inter_subset_intPoints
    ℓ u (fun i ↦ evalOption ℓ (pos i) - evalOption u (neg i)) c

/-- **Integer-hull exactness for difference-constraint polyhedra.** For finite `m` and `n` and
integer bound vectors `c : m → ℤ` and `ℓ u : n → ℤ`, `differencePolyhedron pos neg c ℓ u` coincides
with its `integerHull`. -/
theorem integerHull_differencePolyhedron_eq {m n : Type*} [Finite m] [Finite n]
    (pos neg : m → Option n) (c : m → ℤ) (ℓ u : n → ℤ) :
    integerHull (differencePolyhedron pos neg (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) =
    differencePolyhedron pos neg (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) := by
  classical
  cases nonempty_fintype n
  rw [differencePolyhedron_eq_box_inter]
  exact (isTotallyUnimodular_of_optionSingle_sub pos neg).integerHull_box_inter_eq
    ℓ u (fun i ↦ evalOption ℓ (pos i) - evalOption u (neg i)) c

/-- Every point of an integer-bounded `differencePolyhedron` is a convex combination of integer
points belonging to the same `differencePolyhedron`. -/
theorem mem_convexHull_int_differencePolyhedron {m n : Type*} [Finite m] [Finite n]
    {pos neg : m → Option n} {c : m → ℤ} {ℓ u : n → ℤ} {x : n → ℝ}
    (hx : x ∈ differencePolyhedron pos neg (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) :
    x ∈ convexHull ℝ (differencePolyhedron pos neg (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) ∩ intPoints n) := by
  rw [← integerHull_def, integerHull_differencePolyhedron_eq]
  exact hx

/-- Extreme-point integrality for directed-difference box polyhedra `differenceBoxPolyhedron`. -/
theorem extremePoints_differenceBoxPolyhedron_subset_intPoints {m n : Type*} [Finite m] [Finite n]
    (src dst : m → n) (c : m → ℤ) (ℓ u : n → ℤ) :
    Set.extremePoints ℝ
      (differenceBoxPolyhedron src dst (fun i ↦ (c i : ℝ))
        (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) ⊆ intPoints n :=
  extremePoints_differencePolyhedron_subset_intPoints
    (fun i ↦ some (src i)) (fun i ↦ some (dst i)) c ℓ u

/-- Integer-hull exactness for directed-difference box polyhedra `differenceBoxPolyhedron`. -/
theorem integerHull_differenceBoxPolyhedron_eq {m n : Type*} [Finite m] [Finite n]
    (src dst : m → n) (c : m → ℤ) (ℓ u : n → ℤ) :
    integerHull (differenceBoxPolyhedron src dst (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) =
    differenceBoxPolyhedron src dst (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) :=
  integerHull_differencePolyhedron_eq (fun i ↦ some (src i)) (fun i ↦ some (dst i)) c ℓ u

/-- Convex-hull representation by integer solutions for `differenceBoxPolyhedron`. -/
theorem mem_convexHull_int_differenceBoxPolyhedron {m n : Type*} [Finite m] [Finite n]
    {src dst : m → n} {c : m → ℤ} {ℓ u : n → ℤ} {x : n → ℝ}
    (hx : x ∈ differenceBoxPolyhedron src dst (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ))) :
    x ∈ convexHull ℝ (differenceBoxPolyhedron src dst (fun i ↦ (c i : ℝ))
      (fun j ↦ (ℓ j : ℝ)) (fun j ↦ (u j : ℝ)) ∩ intPoints n) := by
  rw [differenceBoxPolyhedron_eq_differencePolyhedron] at hx ⊢
  exact mem_convexHull_int_differencePolyhedron hx

end DifferencePolyhedra

end Matrix

/-! ### Positive witness on `Fin 2` and odd-cycle sum-constraint sharpness on `Fin 3` -/

section Witnesses

/-- Positive witness on `Fin 2`: the `1 × 2` difference matrix `[1, -1]` is totally unimodular. -/
theorem isTotallyUnimodular_diffRow_fin_two :
    (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
      Pi.single (M := fun _ ↦ ℤ) (0 : Fin 2) 1 j -
        Pi.single (M := fun _ ↦ ℤ) (1 : Fin 2) 1 j).IsTotallyUnimodular :=
  Matrix.isTotallyUnimodular_of_single_sub_single (fun _ ↦ 0) (fun _ ↦ 1)

/-- Positive witness on `Fin 2 → ℝ`: the difference-constrained triangle
`{(x₀, x₁) ∈ [0, 1]² | x₀ - x₁ ≤ 0}` coincides with its integer hull and contains distinct integer
points `(0, 0)` and `(1, 1)`. -/
theorem integerHull_diffTri_fin_two_eq :
    let P := Matrix.differenceBoxPolyhedron (fun _ : Fin 1 ↦ (0 : Fin 2))
      (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    integerHull P = P ∧ (0 : Fin 2 → ℝ) ∈ P ∩ intPoints (Fin 2) ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ P ∩ intPoints (Fin 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using Matrix.integerHull_differenceBoxPolyhedron_eq
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
  · exact ⟨⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by norm_num⟩, zero_mem_intPoints⟩
  · exact ⟨⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ by norm_num⟩,
      by simpa using intCast_mem_intPoints (fun _ : Fin 2 ↦ (1 : ℤ))⟩

/-- The `3 × 3` undirected `3`-cycle edge-sum incidence matrix with rows `(1, 1, 0)`, `(0, 1, 1)`,
and `(1, 0, 1)`. -/
def oddCycleSumMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 0 | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `oddCycleSumMatrix`. -/
lemma oddCycleSumMatrix_def :
    oddCycleSumMatrix = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 0 | 2, 2 => 1
      | _, _ => 0 :=
  rfl

/-- `oddCycleSumMatrix` has determinant `2`. -/
theorem det_oddCycleSumMatrix : oddCycleSumMatrix.det = 2 := by
  rw [Matrix.det_fin_three]
  decide

/-- Negative witness on `Fin 3`: `oddCycleSumMatrix` is not totally unimodular. -/
theorem not_isTotallyUnimodular_oddCycleSumMatrix :
    ¬ oddCycleSumMatrix.IsTotallyUnimodular := by
  intro htu
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff_fintype oddCycleSumMatrix).mp htu (Fin 3) id id
  rw [Matrix.submatrix_id_id, det_oddCycleSumMatrix] at hs
  cases s <;> revert hs <;> decide

/-- Negative witness for `Matrix.IsDifferenceOrUnitRow`: the positive sum row `(1, 1, 0)` on
`Fin 3` cannot be written as `optionSingle a 1 - optionSingle b 1`. -/
theorem not_isDifferenceOrUnitRow_oddCycleRow :
    ¬ Matrix.IsDifferenceOrUnitRow (oddCycleSumMatrix 0) := by
  rintro ⟨a, b, hab⟩
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  rcases a with _ | i <;> rcases b with _ | j
  · simp [oddCycleSumMatrix] at h0
  · fin_cases j <;> simp [oddCycleSumMatrix] at h0 h1
  · fin_cases i <;> simp [oddCycleSumMatrix] at h0 h1
  · fin_cases i <;> fin_cases j <;> simp [oddCycleSumMatrix] at h0 h1

/-- Nontrivial positive and negative separation witness for `Matrix.IsDifferenceOrUnitRow` on
`Fin 3 → ℤ`. -/
theorem exists_nontrivial_differenceOrUnitRow_separation :
    ∃ r₁ r₂ : Fin 3 → ℤ,
      Matrix.IsDifferenceOrUnitRow r₁ ∧ ¬ Matrix.IsDifferenceOrUnitRow r₂ :=
  ⟨Pi.single 0 1 - Pi.single 1 1, oddCycleSumMatrix 0,
    Matrix.isDifferenceOrUnitRow_single_sub_single 0 1, not_isDifferenceOrUnitRow_oddCycleRow⟩

/-- The bounded odd-cycle sum polytope
`{x ∈ [0, 1]³ | x₀ + x₁ ≤ 1 ∧ x₁ + x₂ ≤ 1 ∧ x₀ + x₂ ≤ 1}`. -/
def oddCycleSumPolytope : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 ≤ 1 ∧ x 1 + x 2 ≤ 1 ∧ x 0 + x 2 ≤ 1}

/-- Definitional unfolding of `oddCycleSumPolytope`. -/
lemma oddCycleSumPolytope_def :
    oddCycleSumPolytope =
      {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 ≤ 1 ∧ x 1 + x 2 ≤ 1 ∧ x 0 + x 2 ≤ 1} :=
  rfl

@[simp, grind =]
lemma mem_oddCycleSumPolytope_iff {x : Fin 3 → ℝ} :
    x ∈ oddCycleSumPolytope ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 ≤ 1 ∧ x 1 + x 2 ≤ 1 ∧ x 0 + x 2 ≤ 1 :=
  Iff.rfl

/-- Sharpness witness on `Fin 3 → ℝ`: `(1/2, 1/2, 1/2)` is an extreme point of
`oddCycleSumPolytope` that does not belong to `intPoints (Fin 3)`. -/
theorem half_mem_extremePoints_oddCycleSumPolytope :
    (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ oddCycleSumPolytope \ intPoints (Fin 3) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mem_oddCycleSumPolytope_iff]
    exact ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro y hy z hz hseg
    rcases hy with ⟨-, hy01, hy12, hy02⟩
    rcases hz with ⟨-, hz01, hz12, hz02⟩
    rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have eq_one : ∀ u v : ℝ, u ≤ 1 → v ≤ 1 → a * u + b * v = 1 → u = 1 := by
      intro u v hu hv huv
      by_contra hne
      have hlt : u < 1 := lt_of_le_of_ne hu hne
      have ha_lt : a * u < a * 1 := mul_lt_mul_of_pos_left hlt ha
      have hb_le : b * v ≤ b * 1 := mul_le_mul_of_nonneg_left hv hb.le
      linarith
    have hy01_eq : y 0 + y 1 = 1 := eq_one _ _ hy01 hz01 (by linarith)
    have hy12_eq : y 1 + y 2 = 1 := eq_one _ _ hy12 hz12 (by linarith)
    have hy02_eq : y 0 + y 2 = 1 := eq_one _ _ hy02 hz02 (by linarith)
    have hy0 : y 0 = 1 / 2 := by linarith
    have hy1 : y 1 = 1 / 2 := by linarith
    have hy2 : y 2 = 1 / 2 := by linarith
    ext i
    fin_cases i <;> [exact hy0; exact hy1; exact hy2]
  · intro hint
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint 0
    have hfloor : (⌊(1 / 2 : ℝ)⌋ : ℝ) = 1 / 2 := by
      rw [← hz, Int.floor_intCast]
    have h0 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h0] at hfloor
    norm_num at hfloor

/-- Sharpness witness on `Fin 3 → ℝ`: replacing difference constraints `x_i - x_j ≤ c` by odd-cycle
sum constraints `x_i + x_j ≤ 1` breaks integer-hull exactness (`integerHull Q ≠ Q`). -/
theorem integerHull_oddCycleSumPolytope_ne :
    integerHull oddCycleSumPolytope ≠ oddCycleSumPolytope := by
  intro heq
  let H : Set (Fin 3 → ℝ) := {x | x 0 + x 1 + x 2 ≤ 1}
  have hH_conv : Convex ℝ H := by
    rintro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hint_sub : oddCycleSumPolytope ∩ intPoints (Fin 3) ⊆ H := by
    rintro x ⟨⟨-, h01, h12, h02⟩, hxZ⟩
    obtain ⟨z0, hz0⟩ := mem_intPoints_iff.mp hxZ 0
    obtain ⟨z1, hz1⟩ := mem_intPoints_iff.mp hxZ 1
    obtain ⟨z2, hz2⟩ := mem_intPoints_iff.mp hxZ 2
    rw [← hz0, ← hz1] at h01
    rw [← hz1, ← hz2] at h12
    rw [← hz0, ← hz2] at h02
    have h01' : z0 + z1 ≤ 1 := by exact_mod_cast h01
    have h12' : z1 + z2 ≤ 1 := by exact_mod_cast h12
    have h02' : z0 + z2 ≤ 1 := by exact_mod_cast h02
    have hsum : z0 + z1 + z2 ≤ 1 := by omega
    change x 0 + x 1 + x 2 ≤ 1
    rw [← hz0, ← hz1, ← hz2]
    exact_mod_cast hsum
  have hhull_sub : integerHull oddCycleSumPolytope ⊆ H := by
    rw [integerHull_def]
    exact convexHull_min hint_sub hH_conv
  have hhalf_mem : (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈ H := by
    apply hhull_sub
    rw [heq]
    exact extremePoints_subset half_mem_extremePoints_oddCycleSumPolytope.1
  change (1 / 2 : ℝ) + 1 / 2 + 1 / 2 ≤ 1 at hhalf_mem
  norm_num at hhalf_mem

/-- Combined separation witness contrasting integer-hull exactness of `differenceBoxPolyhedron` on
`Fin 2 → ℝ` with fractional extreme points and strict integer hull on `oddCycleSumPolytope` in
`Fin 3 → ℝ`. -/
theorem exists_nontrivial_difference_vs_oddCycle_separation :
    (∃ P : Set (Fin 2 → ℝ), (P ∩ intPoints (Fin 2)).Nontrivial ∧ integerHull P = P) ∧
      (∃ x ∈ Set.extremePoints ℝ oddCycleSumPolytope, x ∉ intPoints (Fin 3)) ∧
      integerHull oddCycleSumPolytope ≠ oddCycleSumPolytope := by
  obtain ⟨heq, h0, h1⟩ := integerHull_diffTri_fin_two_eq
  refine ⟨⟨_, ⟨0, h0, fun _ ↦ 1, h1, fun h ↦ zero_ne_one (congrFun h 0)⟩, heq⟩,
    ⟨fun _ ↦ 1 / 2, half_mem_extremePoints_oddCycleSumPolytope.1,
      half_mem_extremePoints_oddCycleSumPolytope.2⟩,
    integerHull_oddCycleSumPolytope_ne⟩

end Witnesses
