module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Convex.Cone.LatticePoints

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Half-Open Simplicial Cones and Fundamental Parallelepipeds

Core definitions and foundational properties for rational half-open simplicial cones in
$\mathbb{R}^d$, their fundamental parallelepipeds, integer lattice points, unimodularity, and
bridges to pointed cones (`PointedCone.hull` and `PointedCone.latticePoints`).

- **Half-open simplicial cones (`Convex.HalfOpenSimplicialCone`)**: an affine shifted cone
  $C = q + \sum_{j=1}^k I_j\, v_j$ with apex $q \in \mathbb{R}^d$, linearly independent integer
  generators $v_1, \dots, v_k \in \mathbb{Z}^d$, and per-ray openness flags
  (`isOpen : Fin k → Bool`) selecting $I_j = (0, \infty)$ when open and $I_j = [0, \infty)$ when
  closed.
- **Fundamental parallelepipeds (`fundamentalParallelepiped`)**: the bounded half-open
  parallelepiped $\Pi(C) = q + \sum_{j=1}^k J_j\, v_j$ with $J_j = (0, 1]$ when open and
  $J_j = [0, 1)$ when closed, together with its integer lattice points $\Pi(C) \cap \mathbb{Z}^d$
  (`parLatticePoints`).
- **Bridges to `PointedCone`**: for closed cones with apex $0$, `C.toSet` coincides with
  `PointedCone.hull ℝ (Set.range C.genReal)` and `C.latticePoints` coincides with
  `(PointedCone.hull ℝ (Set.range C.genReal)).latticePoints intToRealAddHom`.
- **Unimodularity (`IsUnimodular`)**: full-dimensional cones (`k = d`) whose generator matrix has
  $|\det V| = 1$ have singleton fundamental-parallelepiped lattice set
  $\Pi(C) \cap \mathbb{Z}^d = \{\sum_{j : \mathrm{open}} v_j\}$ when $q = 0$.

## Main declarations

- `Convex.intToReal`, `Convex.intToRealAddHom`, `Convex.HalfOpenSimplicialCone`,
  `Convex.HalfOpenSimplicialCone.genReal`, `Convex.HalfOpenSimplicialCone.toSet`,
  `Convex.HalfOpenSimplicialCone.fundamentalParallelepiped`,
  `Convex.HalfOpenSimplicialCone.latticePoints`, `Convex.HalfOpenSimplicialCone.parLatticePoints`.
- `Convex.HalfOpenSimplicialCone.fundamentalParallelepiped_subset_toSet`,
  `Convex.HalfOpenSimplicialCone.parLatticePoints_subset_latticePoints`,
  `Convex.HalfOpenSimplicialCone.coords_unique`.
- `Convex.HalfOpenSimplicialCone.toSet_eq_pointedCone_hull`,
  `Convex.HalfOpenSimplicialCone.latticePoints_eq_pointedCone_latticePoints`.
- `Convex.HalfOpenSimplicialCone.genMatrix`, `Convex.HalfOpenSimplicialCone.IsUnimodular`,
  `Convex.HalfOpenSimplicialCone.parLatticePoints_eq_singleton_of_isUnimodular`,
  `Convex.linearIndependent_of_det_ne_zero`.

## References

* Matthias Beck, Mitsuki Hanada, Max Hlavacek, John Lentfer, Andrés R. Vindas-Meléndez, et al.,
  *Polyhedral geometry of refined $q,t$-Catalan numbers*, arXiv:2407.21226 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Convex

/-! ### 1. Embedding `ℤ^d → ℝ^d` and linear independence helper -/

/-- Coordinatewise embedding of the integer lattice `Fin d → ℤ` into `Fin d → ℝ`. -/
def intToReal {d : ℕ} (m : Fin d → ℤ) : Fin d → ℝ :=
  fun i ↦ (m i : ℝ)

/-- Definitional unfolding of `intToReal`. -/
theorem intToReal_def {d : ℕ} (m : Fin d → ℤ) :
    intToReal m = fun i ↦ (m i : ℝ) := rfl

@[simp, grind =]
theorem intToReal_apply {d : ℕ} (m : Fin d → ℤ) (i : Fin d) :
    intToReal m i = (m i : ℝ) := rfl

@[simp, grind =]
theorem intToReal_zero {d : ℕ} : intToReal (0 : Fin d → ℤ) = 0 := by
  ext i; simp [intToReal]

@[simp, grind =]
theorem intToReal_add {d : ℕ} (m n : Fin d → ℤ) :
    intToReal (m + n) = intToReal m + intToReal n := by
  ext i; simp [intToReal]

@[simp, grind =]
theorem intToReal_sub {d : ℕ} (m n : Fin d → ℤ) :
    intToReal (m - n) = intToReal m - intToReal n := by
  ext i; simp [intToReal]

@[simp, grind =]
theorem intToReal_neg {d : ℕ} (m : Fin d → ℤ) :
    intToReal (-m) = -intToReal m := by
  ext i; simp [intToReal]

@[grind =]
theorem intToReal_smul_int {d : ℕ} (a : ℤ) (m : Fin d → ℤ) :
    intToReal (a • m) = (a : ℝ) • intToReal m := by
  ext i; simp [intToReal]

@[grind =]
theorem intToReal_smul_nat {d : ℕ} (a : ℕ) (m : Fin d → ℤ) :
    intToReal (a • m) = (a : ℝ) • intToReal m := by
  ext i; simp [intToReal]

@[simp, grind =]
theorem intToReal_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℤ) :
    intToReal (∑ j ∈ s, f j) = ∑ j ∈ s, intToReal (f j) := by
  ext i; simp [intToReal]

/-- The lattice embedding `intToReal` is injective. -/
theorem intToReal_injective {d : ℕ} : Function.Injective (@intToReal d) := by
  intro m n h
  ext i
  have hi : (m i : ℝ) = (n i : ℝ) := congrFun h i
  exact Int.cast_injective hi

@[simp, grind =]
theorem intToReal_inj {d : ℕ} {m n : Fin d → ℤ} :
    intToReal m = intToReal n ↔ m = n :=
  intToReal_injective.eq_iff

/-- The canonical additive monoid homomorphism `intToReal : (Fin d → ℤ) →+ (Fin d → ℝ)`. -/
def intToRealAddHom (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun := intToReal
  map_zero' := intToReal_zero
  map_add' := intToReal_add

@[simp, grind =]
theorem intToRealAddHom_apply {d : ℕ} (m : Fin d → ℤ) :
    intToRealAddHom d m = intToReal m := rfl

/-- If the square integer matrix with columns `gens 0, ..., gens (d - 1)` has nonzero determinant,
then the real images `fun j i ↦ (gens j i : ℝ)` are `ℝ`-linearly independent. -/
theorem linearIndependent_of_det_ne_zero {d : ℕ} (gens : Fin d → Fin d → ℤ)
    (hdet : (Matrix.of fun i j ↦ gens j i).det ≠ 0) :
    LinearIndependent ℝ (fun j : Fin d ↦ fun i : Fin d ↦ (gens j i : ℝ)) := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (gens j i : ℝ)
  have hMdet : M.det ≠ 0 := by
    have hmap : M = (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j ↦ gens j i) := by
      ext i j; simp [M]
    rw [hmap, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  exact Matrix.linearIndependent_cols_of_det_ne_zero hMdet

/-! ### 2. Half-open simplicial cones and fundamental parallelepipeds -/

/-- A **half-open simplicial cone** in `ℝ^d` with `k` linearly independent integer ray generators
`gens : Fin k → Fin d → ℤ`, real apex `apex : Fin d → ℝ`, and per-ray openness flags
`isOpen : Fin k → Bool` (`true` for strictly positive ray coefficient, `false` for nonnegative). -/
@[ext]
structure HalfOpenSimplicialCone (d k : ℕ) where
  /-- The apex (vertex) of the affine shifted cone in `ℝ^d`. -/
  apex : Fin d → ℝ
  /-- The `k` integer ray generators in `ℤ^d`. -/
  gens : Fin k → Fin d → ℤ
  /-- Openness flags: ray `j` has coefficient in `(0, ∞)` if `isOpen j = true` and `[0, ∞)` if
  `isOpen j = false`. -/
  isOpen : Fin k → Bool
  /-- Linear independence of the real embeddings of the `k` ray generators over `ℝ`. -/
  linIndep : LinearIndependent ℝ (fun j : Fin k ↦ fun i : Fin d ↦ (gens j i : ℝ))

namespace HalfOpenSimplicialCone

variable {d k : ℕ}

/-- The `j`-th ray generator of `C` embedded in `Fin d → ℝ`. -/
def genReal (C : HalfOpenSimplicialCone d k) (j : Fin k) : Fin d → ℝ :=
  fun i ↦ (C.gens j i : ℝ)

/-- Definitional unfolding of `genReal`. -/
theorem genReal_def (C : HalfOpenSimplicialCone d k) (j : Fin k) :
    C.genReal j = fun i ↦ (C.gens j i : ℝ) := rfl

@[simp, grind =]
theorem genReal_apply (C : HalfOpenSimplicialCone d k) (j : Fin k) (i : Fin d) :
    C.genReal j i = (C.gens j i : ℝ) := rfl

theorem genReal_eq_intToReal (C : HalfOpenSimplicialCone d k) (j : Fin k) :
    C.genReal j = intToReal (C.gens j) := rfl

/-- The family `C.genReal` is linearly independent over `ℝ`. -/
theorem linearIndependent_genReal (C : HalfOpenSimplicialCone d k) :
    LinearIndependent ℝ C.genReal :=
  C.linIndep

/-- Uniqueness of conic coordinates: if two real coefficient tuples produce the same point
`C.apex + ∑ j, lam j • C.genReal j`, they are equal. -/
theorem coords_unique (C : HalfOpenSimplicialCone d k) {lam₁ lam₂ : Fin k → ℝ}
    (h : C.apex + ∑ j, lam₁ j • C.genReal j = C.apex + ∑ j, lam₂ j • C.genReal j) :
    lam₁ = lam₂ := by
  have hsum : ∑ j, (lam₁ j - lam₂ j) • C.genReal j = 0 := by
    have h' : ∑ j, lam₁ j • C.genReal j = ∑ j, lam₂ j • C.genReal j := add_left_cancel h
    simp only [sub_smul, Finset.sum_sub_distrib, h', sub_self]
  have hzero := Fintype.linearIndependent_iff.mp C.linearIndependent_genReal
    (fun j ↦ lam₁ j - lam₂ j) hsum
  ext j
  exact sub_eq_zero.mp (hzero j)

/-- The underlying subset of `Fin d → ℝ` spanned by a half-open simplicial cone `C`:
`{x | ∃ lam, (∀ j, if C.isOpen j then 0 < lam j else 0 ≤ lam j) ∧ x = C.apex + ∑ j, lam j • v_j}`.
-/
def toSet (C : HalfOpenSimplicialCone d k) : Set (Fin d → ℝ) :=
  {x | ∃ lam : Fin k → ℝ,
    (∀ j, if C.isOpen j then 0 < lam j else 0 ≤ lam j) ∧
    x = C.apex + ∑ j, lam j • C.genReal j}

/-- Definitional unfolding of `toSet`. -/
theorem toSet_def (C : HalfOpenSimplicialCone d k) :
    C.toSet = {x | ∃ lam : Fin k → ℝ,
      (∀ j, if C.isOpen j then 0 < lam j else 0 ≤ lam j) ∧
      x = C.apex + ∑ j, lam j • C.genReal j} := rfl

@[simp, grind =]
theorem mem_toSet_iff (C : HalfOpenSimplicialCone d k) {x : Fin d → ℝ} :
    x ∈ C.toSet ↔ ∃ lam : Fin k → ℝ,
      (∀ j, if C.isOpen j then 0 < lam j else 0 ≤ lam j) ∧
      x = C.apex + ∑ j, lam j • C.genReal j := Iff.rfl

/-- The **fundamental parallelepiped** `Π(C)` of `C`:
`{x | ∃ lam, (∀ j, if C.isOpen j then 0 < lam j ∧ lam j ≤ 1 else 0 ≤ lam j ∧ lam j < 1) ∧ ...}`. -/
def fundamentalParallelepiped (C : HalfOpenSimplicialCone d k) : Set (Fin d → ℝ) :=
  {x | ∃ lam : Fin k → ℝ,
    (∀ j, if C.isOpen j then 0 < lam j ∧ lam j ≤ 1 else 0 ≤ lam j ∧ lam j < 1) ∧
    x = C.apex + ∑ j, lam j • C.genReal j}

/-- Definitional unfolding of `fundamentalParallelepiped`. -/
theorem fundamentalParallelepiped_def (C : HalfOpenSimplicialCone d k) :
    C.fundamentalParallelepiped = {x | ∃ lam : Fin k → ℝ,
      (∀ j, if C.isOpen j then 0 < lam j ∧ lam j ≤ 1 else 0 ≤ lam j ∧ lam j < 1) ∧
      x = C.apex + ∑ j, lam j • C.genReal j} := rfl

@[simp, grind =]
theorem mem_fundamentalParallelepiped_iff (C : HalfOpenSimplicialCone d k) {x : Fin d → ℝ} :
    x ∈ C.fundamentalParallelepiped ↔ ∃ lam : Fin k → ℝ,
      (∀ j, if C.isOpen j then 0 < lam j ∧ lam j ≤ 1 else 0 ≤ lam j ∧ lam j < 1) ∧
      x = C.apex + ∑ j, lam j • C.genReal j := Iff.rfl

/-- The set of integer lattice points `C ∩ ℤ^d` belonging to `C`. -/
def latticePoints (C : HalfOpenSimplicialCone d k) : Set (Fin d → ℤ) :=
  {m | intToReal m ∈ C.toSet}

/-- Definitional unfolding of `latticePoints`. -/
theorem latticePoints_def (C : HalfOpenSimplicialCone d k) :
    C.latticePoints = {m | intToReal m ∈ C.toSet} := rfl

@[simp, grind =]
theorem mem_latticePoints_iff (C : HalfOpenSimplicialCone d k) {m : Fin d → ℤ} :
    m ∈ C.latticePoints ↔ intToReal m ∈ C.toSet := Iff.rfl

/-- The set of integer lattice points `Π(C) ∩ ℤ^d` in the fundamental parallelepiped of `C`. -/
def parLatticePoints (C : HalfOpenSimplicialCone d k) : Set (Fin d → ℤ) :=
  {m | intToReal m ∈ C.fundamentalParallelepiped}

/-- Definitional unfolding of `parLatticePoints`. -/
theorem parLatticePoints_def (C : HalfOpenSimplicialCone d k) :
    C.parLatticePoints = {m | intToReal m ∈ C.fundamentalParallelepiped} := rfl

@[simp, grind =]
theorem mem_parLatticePoints_iff (C : HalfOpenSimplicialCone d k) {m : Fin d → ℤ} :
    m ∈ C.parLatticePoints ↔ intToReal m ∈ C.fundamentalParallelepiped := Iff.rfl

/-- The fundamental parallelepiped `Π(C)` is contained in `C.toSet`. -/
theorem fundamentalParallelepiped_subset_toSet (C : HalfOpenSimplicialCone d k) :
    C.fundamentalParallelepiped ⊆ C.toSet := by
  rintro x ⟨lam, hlam, rfl⟩
  refine ⟨lam, fun j ↦ ?_, rfl⟩
  have hj := hlam j
  split_ifs at hj ⊢
  · exact hj.1
  · exact hj.1

/-- The fundamental parallelepiped lattice points are a subset of the cone's lattice points. -/
theorem parLatticePoints_subset_latticePoints (C : HalfOpenSimplicialCone d k) :
    C.parLatticePoints ⊆ C.latticePoints :=
  fun _ hm ↦ C.fundamentalParallelepiped_subset_toSet hm

/-! ### 3. Bridge to `PointedCone.hull` and `PointedCone.latticePoints` -/

/-- A closed half-open simplicial cone with apex `0` coincides as a set with
`PointedCone.hull ℝ (Set.range C.genReal)`. -/
theorem toSet_eq_pointedCone_hull (C : HalfOpenSimplicialCone d k)
    (hapex : C.apex = 0) (hclosed : ∀ j, C.isOpen j = false) :
    C.toSet = (PointedCone.hull ℝ (Set.range C.genReal) : Set (Fin d → ℝ)) := by
  ext x
  simp only [mem_toSet_iff, hapex, zero_add, hclosed, Bool.false_eq_true, ↓reduceIte,
    SetLike.mem_coe, PointedCone.mem_hull_set]
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    let c : (Fin d → ℝ) →₀ ℝ := ∑ j : Fin k, Finsupp.single (C.genReal j) (lam j)
    have hc_apply : ∀ y, c y = ∑ j : Fin k, Finsupp.single (C.genReal j) (lam j) y := fun y ↦ by
      simp [c]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hy
      by_contra hnot
      apply hy
      rw [hc_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finsupp.single_eq_of_ne]
      exact fun heq ↦ hnot ⟨j, heq.symm⟩
    · intro y
      rw [hc_apply]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hj : y = C.genReal j
      · subst hj; simpa using hlam j
      · rw [Finsupp.single_eq_of_ne hj]
    · have hsum : ∀ s : Finset (Fin k),
          (∑ j ∈ s, Finsupp.single (C.genReal j) (lam j)).sum (fun m r ↦ r • m) =
            ∑ j ∈ s, lam j • C.genReal j := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons,
            Finsupp.sum_add_index' (h := fun (m : Fin d → ℝ) (r : ℝ) ↦ r • m)
              (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _),
            Finsupp.sum_single_index (zero_smul ℝ (C.genReal a)), ih]
      exact hsum Finset.univ
  · rintro ⟨c, hsupp, hnn, rfl⟩
    have hinj : Function.Injective C.genReal := C.linearIndependent_genReal.injective
    refine ⟨fun j ↦ c (C.genReal j), fun j ↦ hnn (C.genReal j), ?_⟩
    rw [Finsupp.sum]
    have hsub : c.support ⊆ Finset.univ.image C.genReal := by
      intro y hy
      obtain ⟨j, rfl⟩ := hsupp hy
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    · intro y _ hy
      rw [Finsupp.notMem_support_iff.mp hy, zero_smul]

/-- For a closed half-open simplicial cone with apex `0`, `C.latticePoints` coincides with
the underlying set of `(PointedCone.hull ℝ (Set.range C.genReal)).latticePoints (intToRealAddHom d)`
from `TauCeti.Geometry.Convex.Cone.LatticePoints`. -/
theorem latticePoints_eq_pointedCone_latticePoints (C : HalfOpenSimplicialCone d k)
    (hapex : C.apex = 0) (hclosed : ∀ j, C.isOpen j = false) :
    C.latticePoints =
      ((PointedCone.hull ℝ (Set.range C.genReal)).latticePoints (intToRealAddHom d) :
        Set (Fin d → ℤ)) := by
  ext m
  simp only [mem_latticePoints_iff, SetLike.mem_coe, PointedCone.mem_latticePoints,
    intToRealAddHom_apply, toSet_eq_pointedCone_hull C hapex hclosed]

/-! ### 4. Unimodular full-dimensional cones -/

/-- The `d × d` integer generator matrix whose `j`-th column is `C.gens j`. -/
def genMatrix (C : HalfOpenSimplicialCone d d) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j ↦ C.gens j i

/-- Definitional unfolding of `genMatrix`. -/
theorem genMatrix_def (C : HalfOpenSimplicialCone d d) :
    C.genMatrix = Matrix.of fun i j ↦ C.gens j i := rfl

@[simp, grind =]
theorem genMatrix_apply (C : HalfOpenSimplicialCone d d) (i j : Fin d) :
    C.genMatrix i j = C.gens j i := rfl

/-- A full-dimensional half-open simplicial cone `C : HalfOpenSimplicialCone d d` is **unimodular**
if its integer generator matrix has determinant `±1`. -/
def IsUnimodular (C : HalfOpenSimplicialCone d d) : Prop :=
  |(Matrix.of fun i j ↦ C.gens j i).det| = 1

/-- Definitional unfolding of `IsUnimodular`. -/
theorem isUnimodular_def (C : HalfOpenSimplicialCone d d) :
    C.IsUnimodular = (|(Matrix.of fun i j ↦ C.gens j i).det| = 1) := rfl

@[simp, grind =]
theorem isUnimodular_iff (C : HalfOpenSimplicialCone d d) :
    C.IsUnimodular ↔ |C.genMatrix.det| = 1 := Iff.rfl

/-- For a unimodular full-dimensional cone with apex `0`, the fundamental parallelepiped contains
exactly one lattice point, namely the sum of the open ray generators. -/
theorem parLatticePoints_eq_singleton_of_isUnimodular (C : HalfOpenSimplicialCone d d)
    (huni : C.IsUnimodular) (hapex : C.apex = 0) :
    C.parLatticePoints = {∑ j, if C.isOpen j then C.gens j else 0} := by
  ext m
  simp only [mem_parLatticePoints_iff, mem_fundamentalParallelepiped_iff, hapex, zero_add,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨lam, hlam, hm⟩
    let M : Matrix (Fin d) (Fin d) ℤ := C.genMatrix
    have hdet_eq : M.det = 1 ∨ M.det = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp huni
    let s : ℤ := M.det
    have hs_mul : s * s = 1 := by
      rcases hdet_eq with h1 | h1 <;> simp [s, h1]
    let n : Fin d → ℤ := fun j ↦ s * (M.adjugate.mulVec m j)
    have hMn : ∀ i : Fin d, (∑ j : Fin d, (n j : ℝ) * C.genReal j i) = (m i : ℝ) := by
      intro i
      have hMul : M.mulVec n = m := by
        have h1 : n = s • (M.adjugate.mulVec m) := rfl
        rw [h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hs_mul, one_smul]
      have h2 := congrFun hMul i
      simp only [Matrix.mulVec, dotProduct] at h2
      have h3 : (∑ j : Fin d, M i j * n j : ℤ) = m i := h2
      have h4 : ((∑ j : Fin d, M i j * n j : ℤ) : ℝ) = (m i : ℝ) := by exact_mod_cast h3
      simpa [M, genMatrix_apply, mul_comm] using h4
    have hsum_eq : C.apex + ∑ j, lam j • C.genReal j = C.apex + ∑ j, (n j : ℝ) • C.genReal j := by
      rw [hapex, zero_add, zero_add, ← hm]
      ext i
      simp only [intToReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (hMn i).symm
    have hlam_eq : lam = fun j ↦ (n j : ℝ) := C.coords_unique hsum_eq
    have hn_val : ∀ j : Fin d, n j = if C.isOpen j then 1 else 0 := by
      intro j
      have hj := hlam j
      rw [hlam_eq] at hj
      dsimp only at hj
      split_ifs at hj ⊢
      · have h0 : (0 : ℤ) < n j := by exact_mod_cast hj.1
        have h1 : n j ≤ 1 := by exact_mod_cast hj.2
        omega
      · have h0 : (0 : ℤ) ≤ n j := by exact_mod_cast hj.1
        have h1 : n j < 1 := by exact_mod_cast hj.2
        omega
    have hm_real : intToReal m = intToReal (∑ j, if C.isOpen j then C.gens j else 0) := by
      rw [hm, hlam_eq, intToReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [hn_val j]
      split_ifs <;> simp [genReal_eq_intToReal]
    exact intToReal_injective hm_real
  · rintro rfl
    refine ⟨fun j ↦ if C.isOpen j then 1 else 0, fun j ↦ ?_, ?_⟩
    · by_cases h : C.isOpen j <;> simp [h]
    · rw [intToReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : C.isOpen j <;> simp [h, genReal_eq_intToReal]

end HalfOpenSimplicialCone

end Convex
