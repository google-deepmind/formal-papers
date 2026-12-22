module

public import PaperLib.Combinatorics.PlanarDistance.Circle
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Finite-Field Euclidean Spaces, Spheres, Distance Counts, and Discrete Fourier Analysis

This module develops $d$-dimensional quadratic-form geometry, finite spheres, bipartite distance
counts, and normalized discrete Fourier analysis on `Fin d → F` over a finite commutative ring or
field `F`, generalizing `PaperLib.Combinatorics.PlanarDistance.Circle` and
`PaperLib.Combinatorics.PlanarDistance.Fourier` to arbitrary dimension `d : ℕ`.

## Main declarations

- **Quadratic norm `quadNormSq`** (`CommSemiring` / `CommRing`):
  - `PaperLib.FiniteFieldDistance.quadNormSq`, `PaperLib.FiniteFieldDistance.quadNormSq_def`,
    `PaperLib.FiniteFieldDistance.quadNormSq_zero`, `PaperLib.FiniteFieldDistance.quadNormSq_smul`,
    `PaperLib.FiniteFieldDistance.quadNormSq_fin_zero`,
    `PaperLib.FiniteFieldDistance.quadNormSq_eq_dotProduct`,
    `PaperLib.FiniteFieldDistance.quadNormSq_add`, `PaperLib.FiniteFieldDistance.quadNormSq_snoc`,
    `PaperLib.FiniteFieldDistance.quadNormSq_cons`, `PaperLib.FiniteFieldDistance.quadNormSq_succ`,
    `PaperLib.FiniteFieldDistance.quadNormSq_fin_two_eq_planarNormSq`: the standard quadratic norm
    `∑ i : Fin d, x i ^ 2` on `Fin d → F` with polarization, inductive coordinate splitting, and
    2D bridge to `PlanarDistance.planarNormSq`.
  - `PaperLib.FiniteFieldDistance.quadNormSq_neg`, `PaperLib.FiniteFieldDistance.quadNormSq_sub`,
    `PaperLib.FiniteFieldDistance.quadNormSq_sub_comm`,
    `PaperLib.FiniteFieldDistance.quadNormSq_mulVec_of_mem_orthogonalGroup`: sign invariance,
    subtraction polarization, and invariance under `Matrix.orthogonalGroup (Fin d) F`.
- **Spheres, indicators, and bipartite distance counts**:
  - `PaperLib.FiniteFieldDistance.sphere`, `PaperLib.FiniteFieldDistance.sphereIndicator`,
    `PaperLib.FiniteFieldDistance.complexIndicator`,
    `PaperLib.FiniteFieldDistance.finsetIndicator`, `PaperLib.FiniteFieldDistance.distPairs`,
    `PaperLib.FiniteFieldDistance.distCount`: origin-centered spheres of quadratic radius `t`,
    complex sphere and finite-subset indicators (on arbitrary types and specialized to `Fin d → F`),
    and bipartite distance-pair sets/counts with full membership, symmetry, monotonicity,
    total-sum, `L²`-norm, and `d = 2` bridge APIs (`distCount_fin_two_eq_planarDistCount`,
    `distCount_eq_planarDistCount_fin_two`).
- **Normalized discrete Fourier transform on `Fin d → F`**:
  - `PaperLib.FiniteFieldDistance.vecFourier`,
    `PaperLib.FiniteFieldDistance.sum_addChar_dotProduct_eq_ite`,
    `PaperLib.FiniteFieldDistance.vecFourier_inversion`,
    `PaperLib.FiniteFieldDistance.sum_vecFourier_mul_conj`,
    `PaperLib.FiniteFieldDistance.sum_norm_vecFourier_sq`,
    `PaperLib.FiniteFieldDistance.sum_norm_vecFourier_finsetIndicator_sq`: normalized
    `d`-dimensional discrete Fourier transform `(q ^ d)⁻¹ * ∑ x, f x * e (-(x ⬝ᵥ m))`,
    linearity, conjugation, character orthogonality, Fourier inversion, Plancherel, and Parseval
    identities.
- **Concrete witnesses over `ZMod 3` (`d = 3`)**:
  - `PaperLib.FiniteFieldDistance.card_sphere_three_zero_zmod_three`,
    `PaperLib.FiniteFieldDistance.card_sphere_three_one_zmod_three`,
    `PaperLib.FiniteFieldDistance.card_sphere_three_two_zmod_three`,
    `PaperLib.FiniteFieldDistance.distCount_three_one_sub_zmod_three`,
    `PaperLib.FiniteFieldDistance.distCount_three_one_univ_zmod_three`.

## References

* Will Burstein, *Group Action Approaches in Erdos Quotient Set Problem*, arXiv:2402.17141
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteFieldDistance

open scoped Matrix

/-! ### Quadratic norm on `Fin d → F` -/

section QuadNormSemiring

variable {F : Type*} [CommSemiring F] {d : ℕ}

/-- The standard quadratic norm `∑ i : Fin d, x i ^ 2` on `Fin d → F`. -/
@[expose]
def quadNormSq (x : Fin d → F) : F :=
  ∑ i : Fin d, x i ^ 2

theorem quadNormSq_def (x : Fin d → F) : quadNormSq x = ∑ i : Fin d, x i ^ 2 := rfl

@[simp]
theorem quadNormSq_zero : quadNormSq (0 : Fin d → F) = 0 := by
  simp [quadNormSq_def]

@[simp]
theorem quadNormSq_smul (c : F) (x : Fin d → F) :
    quadNormSq (c • x) = c ^ 2 * quadNormSq x := by
  simp [quadNormSq_def, mul_pow, Finset.mul_sum]

@[simp]
theorem quadNormSq_fin_zero (x : Fin 0 → F) : quadNormSq x = 0 := by
  simp [quadNormSq_def]

/-- The quadratic norm equals the dot product of a vector with itself. -/
theorem quadNormSq_eq_dotProduct (x : Fin d → F) : quadNormSq x = x ⬝ᵥ x := by
  simp only [quadNormSq_def, dotProduct, sq]

/-- Polarization expansion of `quadNormSq (x + y)` via the dot product. -/
theorem quadNormSq_add (x y : Fin d → F) :
    quadNormSq (x + y) = quadNormSq x + 2 * (x ⬝ᵥ y) + quadNormSq y := by
  simp only [quadNormSq_def, dotProduct, Pi.add_apply]
  have hterm (i : Fin d) : (x i + y i) ^ 2 = x i ^ 2 + 2 * (x i * y i) + y i ^ 2 := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Appending a coordinate via `Fin.snoc` adds its square to `quadNormSq`. -/
theorem quadNormSq_snoc (x : Fin d → F) (a : F) :
    quadNormSq (Fin.snoc x a) = quadNormSq x + a ^ 2 := by
  simp [quadNormSq_def, Fin.sum_univ_castSucc]

/-- Prepending a coordinate via `Fin.cons` adds its square to `quadNormSq`. -/
theorem quadNormSq_cons (a : F) (x : Fin d → F) :
    quadNormSq (Fin.cons a x) = a ^ 2 + quadNormSq x := by
  simp [quadNormSq_def, Fin.sum_univ_succ]

/-- Splitting `quadNormSq` on `Fin (d + 1) → F` at the zeroth coordinate and `Fin.tail`. -/
theorem quadNormSq_succ (x : Fin (d + 1) → F) :
    quadNormSq x = x 0 ^ 2 + quadNormSq (Fin.tail x) := by
  simp [quadNormSq_def, Fin.sum_univ_succ, Fin.tail]

/-- In dimension `d = 2`, `quadNormSq` agrees with `PlanarDistance.planarNormSq`. -/
theorem quadNormSq_fin_two_eq_planarNormSq (x : Fin 2 → F) :
    quadNormSq x = PlanarDistance.planarNormSq (x 0, x 1) := by
  simp [quadNormSq_def, Fin.sum_univ_two, PlanarDistance.planarNormSq_apply]

end QuadNormSemiring

section QuadNormRing

variable {F : Type*} [CommRing F] {d : ℕ}

@[simp]
theorem quadNormSq_neg (x : Fin d → F) : quadNormSq (-x) = quadNormSq x := by
  simp [quadNormSq_def]

/-- Subtraction polarization identity for `quadNormSq`. -/
theorem quadNormSq_sub (x y : Fin d → F) :
    quadNormSq (x - y) = quadNormSq x - 2 * (x ⬝ᵥ y) + quadNormSq y := by
  simp only [quadNormSq_def, dotProduct, Pi.sub_apply]
  have hterm (i : Fin d) : (x i - y i) ^ 2 = x i ^ 2 - 2 * (x i * y i) + y i ^ 2 := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Symmetry of the quadratic distance `quadNormSq (x - y)`. -/
theorem quadNormSq_sub_comm (x y : Fin d → F) :
    quadNormSq (x - y) = quadNormSq (y - x) := by
  rw [← quadNormSq_neg (x - y), neg_sub]

/-- Orthogonal matrices preserve `quadNormSq`. -/
theorem quadNormSq_mulVec_of_mem_orthogonalGroup {A : Matrix (Fin d) (Fin d) F}
    (hA : A ∈ Matrix.orthogonalGroup (Fin d) F) (x : Fin d → F) :
    quadNormSq (A *ᵥ x) = quadNormSq x := by
  rw [quadNormSq_eq_dotProduct, quadNormSq_eq_dotProduct,
    (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hA) x x]

end QuadNormRing

/-! ### Spheres, indicators, and bipartite distance counts -/

section SpheresSemiring

variable {F : Type*} [CommSemiring F]

/-- The origin-centered sphere of quadratic radius `t` in `Fin d → F`. -/
@[expose]
def sphere (d : ℕ) [Fintype F] [DecidableEq F] (t : F) : Finset (Fin d → F) :=
  Finset.univ.filter (fun x ↦ quadNormSq x = t)

/-- The complex-valued indicator function of the origin-centered sphere of quadratic radius `t`. -/
@[expose]
def sphereIndicator (d : ℕ) [DecidableEq F] (t : F) (x : Fin d → F) : ℂ :=
  if quadNormSq x = t then 1 else 0

theorem sphere_def (d : ℕ) [Fintype F] [DecidableEq F] (t : F) :
    sphere d t = Finset.univ.filter (fun x ↦ quadNormSq x = t) := rfl

@[simp, grind =]
theorem mem_sphere_iff {d : ℕ} [Fintype F] [DecidableEq F] {t : F} {x : Fin d → F} :
    x ∈ sphere d t ↔ quadNormSq x = t := by
  simp [sphere_def]

/-- The cardinalities of all origin-centered spheres in `Fin d → F` sum to `|F| ^ d`. -/
theorem sum_card_sphere_eq_pow (d : ℕ) [Fintype F] [DecidableEq F] :
    ∑ t : F, (sphere d t).card = Fintype.card F ^ d := by
  have h := Finset.card_eq_sum_card_fiberwise (f := quadNormSq (F := F) (d := d))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h.symm

theorem sphereIndicator_def (d : ℕ) [DecidableEq F] (t : F) :
    sphereIndicator d t = fun x ↦ if quadNormSq x = t then 1 else 0 := rfl

@[simp, grind =]
theorem sphereIndicator_eq_ite (d : ℕ) [DecidableEq F] (t : F) (x : Fin d → F) :
    sphereIndicator d t x = if quadNormSq x = t then 1 else 0 := rfl

/-- `sphereIndicator d t x = 1` if and only if `quadNormSq x = t`. -/
theorem sphereIndicator_eq_one_iff {d : ℕ} [DecidableEq F] {t : F} {x : Fin d → F} :
    sphereIndicator d t x = 1 ↔ quadNormSq x = t := by
  simp [sphereIndicator_eq_ite]

/-- `sphereIndicator d t x = 0` if and only if `quadNormSq x ≠ t`. -/
theorem sphereIndicator_eq_zero_iff {d : ℕ} [DecidableEq F] {t : F} {x : Fin d → F} :
    sphereIndicator d t x = 0 ↔ quadNormSq x ≠ t := by
  simp [sphereIndicator_eq_ite]

/-- Complex conjugation fixes the real-valued indicator `sphereIndicator d t x`. -/
theorem star_sphereIndicator (d : ℕ) [DecidableEq F] (t : F) (x : Fin d → F) :
    star (sphereIndicator d t x) = sphereIndicator d t x := by
  by_cases hx : quadNormSq x = t <;> simp [sphereIndicator_eq_ite, hx]

/-- Summing `sphereIndicator d t` over `Fin d → F` yields the cardinality of `sphere d t`. -/
theorem sum_sphereIndicator_eq_card (d : ℕ) [Fintype F] [DecidableEq F] (t : F) :
    ∑ x : Fin d → F, sphereIndicator d t x = ((sphere d t).card : ℂ) := by
  simp [sphereIndicator_eq_ite, sphere_def]

end SpheresSemiring

section ComplexIndicator

variable {α : Type*} [DecidableEq α]

/-- The complex-valued indicator function `1_A : α → ℂ` of a finite subset `A : Finset α`,
taking value `1` on `A` and `0` outside `A`. -/
@[expose]
def complexIndicator (A : Finset α) (x : α) : ℂ :=
  if x ∈ A then 1 else 0

theorem complexIndicator_def (A : Finset α) :
    complexIndicator A = fun x ↦ if x ∈ A then 1 else 0 := rfl

theorem complexIndicator_apply (A : Finset α) (x : α) :
    complexIndicator A x = if x ∈ A then 1 else 0 := rfl

/-- `complexIndicator A x = 1` if and only if `x ∈ A`. -/
theorem complexIndicator_eq_one_iff {A : Finset α} {x : α} :
    complexIndicator A x = 1 ↔ x ∈ A := by
  simp [complexIndicator_apply]

/-- `complexIndicator A x = 0` if and only if `x ∉ A`. -/
theorem complexIndicator_eq_zero_iff {A : Finset α} {x : α} :
    complexIndicator A x = 0 ↔ x ∉ A := by
  simp [complexIndicator_apply]

/-- `complexIndicator A x = 1` when `x ∈ A`. -/
theorem complexIndicator_of_mem {A : Finset α} {x : α} (hx : x ∈ A) :
    complexIndicator A x = 1 :=
  complexIndicator_eq_one_iff.mpr hx

/-- `complexIndicator A x = 0` when `x ∉ A`. -/
theorem complexIndicator_of_not_mem {A : Finset α} {x : α} (hx : x ∉ A) :
    complexIndicator A x = 0 :=
  complexIndicator_eq_zero_iff.mpr hx

/-- The indicator of the empty `Finset` vanishes identically. -/
theorem complexIndicator_empty (x : α) : complexIndicator (∅ : Finset α) x = 0 :=
  complexIndicator_of_not_mem (Finset.notMem_empty x)

/-- Complex conjugation fixes the real-valued indicator `complexIndicator A x`. -/
theorem star_complexIndicator (A : Finset α) (x : α) :
    star (complexIndicator A x) = complexIndicator A x := by
  by_cases hx : x ∈ A <;> simp [complexIndicator_apply, hx]

/-- The squared norm of `complexIndicator A x` is the real `0`/`1` indicator of `x ∈ A`. -/
theorem norm_complexIndicator_sq (A : Finset α) (x : α) :
    ‖complexIndicator A x‖ ^ 2 = if x ∈ A then 1 else 0 := by
  by_cases hx : x ∈ A <;> simp [complexIndicator_apply, hx]

/-- Summing `complexIndicator A` over a finite ambient type yields the cardinality of `A`. -/
theorem sum_complexIndicator_eq_card [Fintype α] (A : Finset α) :
    ∑ x : α, complexIndicator A x = (A.card : ℂ) := by
  simp [complexIndicator_apply]

/-- Summing `‖complexIndicator A x‖ ^ 2` over a finite ambient type yields the cardinality of
`A`. -/
theorem sum_norm_complexIndicator_sq_eq_card [Fintype α] (A : Finset α) :
    ∑ x : α, ‖complexIndicator A x‖ ^ 2 = (A.card : ℝ) := by
  simp_rw [norm_complexIndicator_sq]
  simp

end ComplexIndicator

section FinsetIndicator

variable {F : Type*} {d : ℕ} [DecidableEq F]

/-- The complex-valued indicator function of a finite subset `A : Finset (Fin d → F)`. -/
@[expose]
def finsetIndicator (A : Finset (Fin d → F)) (x : Fin d → F) : ℂ :=
  complexIndicator A x

theorem finsetIndicator_def (A : Finset (Fin d → F)) :
    finsetIndicator A = fun x ↦ if x ∈ A then 1 else 0 := rfl

@[simp, grind =]
theorem finsetIndicator_apply (A : Finset (Fin d → F)) (x : Fin d → F) :
    finsetIndicator A x = if x ∈ A then 1 else 0 := rfl

/-- `finsetIndicator A x = 1` if and only if `x ∈ A`. -/
theorem finsetIndicator_eq_one_iff {A : Finset (Fin d → F)} {x : Fin d → F} :
    finsetIndicator A x = 1 ↔ x ∈ A :=
  complexIndicator_eq_one_iff

/-- `finsetIndicator A x = 0` if and only if `x ∉ A`. -/
theorem finsetIndicator_eq_zero_iff {A : Finset (Fin d → F)} {x : Fin d → F} :
    finsetIndicator A x = 0 ↔ x ∉ A :=
  complexIndicator_eq_zero_iff

/-- Complex conjugation fixes the real-valued indicator `finsetIndicator A x`. -/
theorem star_finsetIndicator (A : Finset (Fin d → F)) (x : Fin d → F) :
    star (finsetIndicator A x) = finsetIndicator A x :=
  star_complexIndicator A x

/-- The squared norm of `finsetIndicator A x` is the real `0`/`1` indicator of `x ∈ A`. -/
theorem norm_finsetIndicator_sq (A : Finset (Fin d → F)) (x : Fin d → F) :
    ‖finsetIndicator A x‖ ^ 2 = if x ∈ A then 1 else 0 :=
  norm_complexIndicator_sq A x

/-- Summing `finsetIndicator A` over `Fin d → F` yields the cardinality of `A`. -/
theorem sum_finsetIndicator_eq_card [Fintype F] (A : Finset (Fin d → F)) :
    ∑ x : Fin d → F, finsetIndicator A x = (A.card : ℂ) :=
  sum_complexIndicator_eq_card A

/-- Summing `‖finsetIndicator A x‖ ^ 2` over `Fin d → F` yields the cardinality of `A`. -/
theorem sum_norm_finsetIndicator_sq_eq_card [Fintype F] (A : Finset (Fin d → F)) :
    ∑ x : Fin d → F, ‖finsetIndicator A x‖ ^ 2 = (A.card : ℝ) :=
  sum_norm_complexIndicator_sq_eq_card A

/-- The subset indicator of `sphere d t` coincides with `sphereIndicator d t`. -/
theorem finsetIndicator_sphere [CommSemiring F] [Fintype F] (t : F) :
    finsetIndicator (sphere d t) = sphereIndicator d t := by
  ext x
  simp [finsetIndicator_apply, mem_sphere_iff, sphereIndicator_eq_ite]

end FinsetIndicator

section DistCountsRing

variable {F : Type*} [CommRing F] {d : ℕ}

/-- Negation preserves membership in `sphere d t`. -/
theorem neg_mem_sphere_iff [Fintype F] [DecidableEq F] {t : F} {x : Fin d → F} :
    -x ∈ sphere d t ↔ x ∈ sphere d t := by
  simp

/-- The sphere indicator is even. -/
theorem sphereIndicator_neg [DecidableEq F] (t : F) (x : Fin d → F) :
    sphereIndicator d t (-x) = sphereIndicator d t x := by
  simp

/-- The finite set of ordered pairs `(u, v) ∈ U × V` at quadratic distance `t`. -/
@[expose]
def distPairs [DecidableEq F] (t : F) (U V : Finset (Fin d → F)) :
    Finset ((Fin d → F) × (Fin d → F)) :=
  (U ×ˢ V).filter (fun p ↦ quadNormSq (p.1 - p.2) = t)

/-- The number of ordered pairs `(u, v) ∈ U × V` at quadratic distance `t`. -/
@[expose]
def distCount [DecidableEq F] (t : F) (U V : Finset (Fin d → F)) : ℕ :=
  (distPairs t U V).card

theorem distPairs_def [DecidableEq F] (t : F) (U V : Finset (Fin d → F)) :
    distPairs t U V = (U ×ˢ V).filter (fun p ↦ quadNormSq (p.1 - p.2) = t) := rfl

theorem distCount_def [DecidableEq F] (t : F) (U V : Finset (Fin d → F)) :
    distCount t U V = (distPairs t U V).card := rfl

@[grind =]
theorem mem_distPairs_iff [DecidableEq F] {t : F} {U V : Finset (Fin d → F)}
    {p : (Fin d → F) × (Fin d → F)} :
    p ∈ distPairs t U V ↔ p.1 ∈ U ∧ p.2 ∈ V ∧ quadNormSq (p.1 - p.2) = t := by
  simp [distPairs_def, and_assoc]

/-- Symmetry of the bipartite quadratic-distance count `distCount`. -/
theorem distCount_comm [DecidableEq F] (t : F) (U V : Finset (Fin d → F)) :
    distCount t U V = distCount t V U := by
  refine Finset.card_equiv (Equiv.prodComm (Fin d → F) (Fin d → F)) fun p ↦ ?_
  simp only [mem_distPairs_iff, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    quadNormSq_sub_comm p.2 p.1]
  tauto

/-- Monotonicity of `distCount` in both finite point sets. -/
theorem distCount_mono [DecidableEq F] (t : F) {U₁ U₂ V₁ V₂ : Finset (Fin d → F)}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    distCount t U₁ V₁ ≤ distCount t U₂ V₂ := by
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_distPairs_iff] at hp ⊢
  exact ⟨hU hp.1, hV hp.2.1, hp.2.2⟩

@[simp]
theorem distCount_empty_left [DecidableEq F] (t : F) (V : Finset (Fin d → F)) :
    distCount t ∅ V = 0 := by
  simp [distCount_def, distPairs_def]

@[simp]
theorem distCount_empty_right [DecidableEq F] (t : F) (U : Finset (Fin d → F)) :
    distCount t U ∅ = 0 := by
  simp [distCount_def, distPairs_def]

/-- Fiberwise expansion of `distCount` over the first set `U`. -/
theorem distCount_eq_sum_card_filter [DecidableEq F] (t : F) (U V : Finset (Fin d → F)) :
    distCount t U V = ∑ x ∈ U, (V.filter (fun y ↦ quadNormSq (x - y) = t)).card := by
  rw [distCount_def, distPairs_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]

/-- Over the full space `Finset.univ`, `distCount t univ univ` equals `|F| ^ d * |sphere d t|`. -/
theorem distCount_univ [Fintype F] [DecidableEq F] (t : F) :
    distCount t (Finset.univ : Finset (Fin d → F)) Finset.univ =
      Fintype.card F ^ d * (sphere d t).card := by
  rw [distCount_eq_sum_card_filter]
  have hfiber (x : Fin d → F) :
      (Finset.univ.filter (fun y ↦ quadNormSq (x - y) = t)).card = (sphere d t).card := by
    refine Finset.card_equiv (Equiv.subLeft x) fun y ↦ ?_
    simp [mem_sphere_iff]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul]

/-- Summing `distCount t U V` over all quadratic distances `t : F` counts all pairs in `U × V`. -/
theorem sum_distCount_eq_mul [Fintype F] [DecidableEq F] (U V : Finset (Fin d → F)) :
    ∑ t : F, distCount t U V = U.card * V.card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : (Fin d → F) × (Fin d → F) ↦ quadNormSq (p.1 - p.2))
    (s := U ×ˢ V) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_product] at h
  exact h.symm

/-- Trivial upper bound `distCount t U V ≤ U.card * V.card`. -/
theorem distCount_le_mul [DecidableEq F] (t : F) (U V : Finset (Fin d → F)) :
    distCount t U V ≤ U.card * V.card := by
  rw [distCount_def, ← Finset.card_product]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Double sum of `sphereIndicator d t (x - y)` equals `distCount t U V`. -/
theorem sum_sphereIndicator_sub_eq_distCount [DecidableEq F] (t : F)
    (U V : Finset (Fin d → F)) :
    ∑ x ∈ U, ∑ y ∈ V, sphereIndicator d t (x - y) = (distCount t U V : ℂ) := by
  rw [distCount_eq_sum_card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [sphereIndicator_eq_ite]

/-- In dimension `d = 2`, embedding `U, V : Finset (F × F)` along `(finTwoArrowEquiv F).symm`
identifies `distCount` with `PlanarDistance.planarDistCount`. -/
theorem distCount_fin_two_eq_planarDistCount [DecidableEq F] (t : F) (U V : Finset (F × F)) :
    distCount t (U.map (finTwoArrowEquiv F).symm.toEmbedding)
        (V.map (finTwoArrowEquiv F).symm.toEmbedding) =
      PlanarDistance.planarDistCount t U V := by
  let e := ((finTwoArrowEquiv F).symm).prodCongr ((finTwoArrowEquiv F).symm)
  refine (Finset.card_equiv e fun p ↦ ?_).symm
  rw [PlanarDistance.mem_planarDistPairs_iff, mem_distPairs_iff]
  have hmemU : ((finTwoArrowEquiv F).symm p.1) ∈
      U.map (finTwoArrowEquiv F).symm.toEmbedding ↔ p.1 ∈ U := by
    simp
  have hmemV : ((finTwoArrowEquiv F).symm p.2) ∈
      V.map (finTwoArrowEquiv F).symm.toEmbedding ↔ p.2 ∈ V := by
    simp
  have hnorm : quadNormSq ((finTwoArrowEquiv F).symm p.1 - (finTwoArrowEquiv F).symm p.2) =
      PlanarDistance.planarNormSq (p.1 - p.2) := by
    rw [quadNormSq_fin_two_eq_planarNormSq]
    rfl
  dsimp only [e]
  change p.1 ∈ U ∧ p.2 ∈ V ∧ PlanarDistance.planarNormSq (p.1 - p.2) = t ↔
    (finTwoArrowEquiv F).symm p.1 ∈ U.map (finTwoArrowEquiv F).symm.toEmbedding ∧
      (finTwoArrowEquiv F).symm p.2 ∈ V.map (finTwoArrowEquiv F).symm.toEmbedding ∧
      quadNormSq ((finTwoArrowEquiv F).symm p.1 - (finTwoArrowEquiv F).symm p.2) = t
  rw [hmemU, hmemV, hnorm]

/-- In dimension `d = 2`, mapping `U, V : Finset (Fin 2 → F)` along `finTwoArrowEquiv F`
identifies `distCount` with `PlanarDistance.planarDistCount`. -/
theorem distCount_eq_planarDistCount_fin_two [DecidableEq F] (t : F)
    (U V : Finset (Fin 2 → F)) :
    distCount t U V =
      PlanarDistance.planarDistCount t (U.map (finTwoArrowEquiv F).toEmbedding)
        (V.map (finTwoArrowEquiv F).toEmbedding) := by
  have heta (x : Fin 2 → F) : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  have hU : (U.map (finTwoArrowEquiv F).toEmbedding).map (finTwoArrowEquiv F).symm.toEmbedding =
      U := by
    ext x
    simp [heta x]
  have hV : (V.map (finTwoArrowEquiv F).toEmbedding).map (finTwoArrowEquiv F).symm.toEmbedding =
      V := by
    ext x
    simp [heta x]
  rw [← distCount_fin_two_eq_planarDistCount, hU, hV]

end DistCountsRing

/-! ### Normalized discrete Fourier transform on `Fin d → F` -/

section VecFourier

variable {F : Type*} [CommRing F] [Fintype F] {d : ℕ}

/-- The normalized discrete Fourier transform of `f : (Fin d → F) → ℂ` with respect to an
additive character `e : AddChar F ℂ`, defined by
`vecFourier e f m = (|F| ^ d)⁻¹ * ∑ x : Fin d → F, f x * e (-(x ⬝ᵥ m))`. -/
@[expose]
noncomputable def vecFourier (e : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * e (-(x ⬝ᵥ m))

theorem vecFourier_def (e : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    vecFourier e f m =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * e (-(x ⬝ᵥ m)) := rfl

@[simp]
theorem vecFourier_zero (e : AddChar F ℂ) (m : Fin d → F) :
    vecFourier e 0 m = 0 := by
  simp [vecFourier_def]

/-- Additivity of the normalized discrete Fourier transform. -/
theorem vecFourier_add (e : AddChar F ℂ) (f g : (Fin d → F) → ℂ) (m : Fin d → F) :
    vecFourier e (f + g) m = vecFourier e f m + vecFourier e g m := by
  simp only [vecFourier_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Subtraction linearity of the normalized discrete Fourier transform. -/
theorem vecFourier_sub (e : AddChar F ℂ) (f g : (Fin d → F) → ℂ) (m : Fin d → F) :
    vecFourier e (f - g) m = vecFourier e f m - vecFourier e g m := by
  simp only [vecFourier_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of the normalized discrete Fourier transform. -/
theorem vecFourier_smul (e : AddChar F ℂ) (c : ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    vecFourier e (c • f) m = c * vecFourier e f m := by
  simp only [vecFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Evaluation of `vecFourier e f` at frequency `0`. -/
theorem vecFourier_apply_zero (e : AddChar F ℂ) (f : (Fin d → F) → ℂ) :
    vecFourier e f 0 = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x := by
  simp [vecFourier_def]

/-- At frequency `0`, `vecFourier e (finsetIndicator A) 0` equals `|A| / |F| ^ d`. -/
theorem vecFourier_finsetIndicator_zero [DecidableEq F] (e : AddChar F ℂ)
    (A : Finset (Fin d → F)) :
    vecFourier e (finsetIndicator A) 0 = (A.card : ℂ) / (Fintype.card F : ℂ) ^ d := by
  rw [vecFourier_apply_zero, sum_finsetIndicator_eq_card, div_eq_inv_mul]

/-- At frequency `0`, `vecFourier e (sphereIndicator d t) 0` equals `|sphere d t| / |F| ^ d`. -/
theorem vecFourier_sphereIndicator_zero [DecidableEq F] (e : AddChar F ℂ) (t : F) :
    vecFourier e (sphereIndicator d t) 0 =
      ((sphere d t).card : ℂ) / (Fintype.card F : ℂ) ^ d := by
  rw [vecFourier_apply_zero, sum_sphereIndicator_eq_card, div_eq_inv_mul]

/-- Translation in physical space modulates `vecFourier` by `e (-(a ⬝ᵥ m))`. -/
theorem vecFourier_translate (e : AddChar F ℂ) (f : (Fin d → F) → ℂ) (a m : Fin d → F) :
    vecFourier e (fun x ↦ f (x - a)) m = e (-(a ⬝ᵥ m)) * vecFourier e f m := by
  simp only [vecFourier_def]
  have hre : ∑ x : Fin d → F, f (x - a) * e (-(x ⬝ᵥ m)) =
      ∑ y : Fin d → F, f y * e (-((y + a) ⬝ᵥ m)) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun x ↦ ?_
    simp
  rw [hre]
  have hterm (y : Fin d → F) :
      f y * e (-((y + a) ⬝ᵥ m)) = e (-(a ⬝ᵥ m)) * (f y * e (-(y ⬝ᵥ m))) := by
    rw [add_dotProduct, neg_add, e.map_add_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Complex conjugation reflects frequency in `vecFourier`:
`star (vecFourier e f m) = vecFourier e (fun x ↦ star (f x)) (-m)`. -/
theorem star_vecFourier (e : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    star (vecFourier e f m) = vecFourier e (fun x ↦ star (f x)) (-m) := by
  simp only [vecFourier_def, star_mul, star_inv₀, star_pow, star_natCast, star_sum]
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hconj : star (e (-(x ⬝ᵥ m))) = e (-(x ⬝ᵥ (-m))) := by
    change starRingEnd ℂ (e (-(x ⬝ᵥ m))) = _
    rw [← AddChar.map_neg_eq_conj, neg_neg, dotProduct_neg, neg_neg]
  rw [mul_comm, hconj]

/-- For any finite subset `A`, `star (vecFourier e (finsetIndicator A) m)` equals
`vecFourier e (finsetIndicator A) (-m)`. -/
theorem star_vecFourier_finsetIndicator [DecidableEq F] (e : AddChar F ℂ)
    (A : Finset (Fin d → F)) (m : Fin d → F) :
    star (vecFourier e (finsetIndicator A) m) = vecFourier e (finsetIndicator A) (-m) := by
  rw [star_vecFourier]
  simp only [star_finsetIndicator]

/-- **Vector character orthogonality**: for a primitive additive character `e : AddChar F ℂ`,
`∑ x : Fin d → F, e (x ⬝ᵥ m) = |F| ^ d` when `m = 0` and `0` otherwise. -/
theorem sum_addChar_dotProduct_eq_ite [DecidableEq F] {e : AddChar F ℂ} (he : e.IsPrimitive) :
    ∀ {d : ℕ} (m : Fin d → F),
      ∑ x : Fin d → F, e (x ⬝ᵥ m) = if m = 0 then (Fintype.card F : ℂ) ^ d else 0
  | 0, m => by
    have hm : m = 0 := Subsingleton.elim m 0
    simp [hm]
  | d + 1, m => by
    have hfac : ∑ x : Fin (d + 1) → F, e (x ⬝ᵥ m) =
        (∑ a : F, e (a * m 0)) * (∑ y : Fin d → F, e (y ⬝ᵥ Fin.tail m)) := by
      rw [← (Fin.consEquiv (fun _ ↦ F)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hdot : (Fin.cons a y : Fin (d + 1) → F) ⬝ᵥ m = a * m 0 + y ⬝ᵥ Fin.tail m := by
        simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
      rw [Fin.consEquiv_apply, hdot, e.map_add_eq_mul]
    rw [hfac, AddChar.sum_mulShift (m 0) he, sum_addChar_dotProduct_eq_ite he (Fin.tail m)]
    by_cases h0 : m 0 = 0 <;> by_cases ht : Fin.tail m = 0
    · have hm : m = 0 := by
        ext i
        refine Fin.cases h0 (fun j ↦ ?_) i
        exact congrFun ht j
      simp only [h0, ht, ↓reduceIte]
      simp only [hm, ↓reduceIte, pow_succ']
    · have hm : m ≠ 0 := fun h ↦ ht (by rw [h]; rfl)
      simp [h0, ht, hm]
    · have hm : m ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
      simp [h0, ht, hm]
    · have hm : m ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
      simp [h0, ht, hm]

/-- **Discrete Fourier inversion on `Fin d → F`**: for a primitive additive character
`e : AddChar F ℂ`, every function `f : (Fin d → F) → ℂ` satisfies
`∑ m : Fin d → F, e (m ⬝ᵥ x) * vecFourier e f m = f x`. -/
theorem vecFourier_inversion {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : (Fin d → F) → ℂ) (x : Fin d → F) :
    ∑ m : Fin d → F, e (m ⬝ᵥ x) * vecFourier e f m = f x := by
  classical
  have hq : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [vecFourier_def]
  calc ∑ m : Fin d → F, e (m ⬝ᵥ x) *
          (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f y * e (-(y ⬝ᵥ m)))
      = ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ m : Fin d → F, ∑ y : Fin d → F, f y * e (m ⬝ᵥ (x - y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [dotProduct_sub, sub_eq_add_neg, e.map_add_eq_mul, dotProduct_comm y m]
        ring
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ y : Fin d → F, f y * ∑ m : Fin d → F, e (m ⬝ᵥ (x - y)) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ y : Fin d → F, f y * (if x - y = 0 then (Fintype.card F : ℂ) ^ d else 0) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_addChar_dotProduct_eq_ite he (x - y)]
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * (f x * (Fintype.card F : ℂ) ^ d) := by
        congr 1
        simp [sub_eq_zero]
    _ = f x := by
        rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- **Plancherel identity on `Fin d → F`**: for a primitive additive character `e : AddChar F ℂ` and
functions `f, g : (Fin d → F) → ℂ`,
`∑ m, vecFourier e f m * star (vecFourier e g m) = (|F| ^ d)⁻¹ * ∑ x, f x * star (g x)`. -/
theorem sum_vecFourier_mul_conj {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f g : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, vecFourier e f m * star (vecFourier e g m) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * star (g x) := by
  have hstar (m : Fin d → F) :
      star (vecFourier e g m) =
        ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, star (g x) * e (m ⬝ᵥ x) := by
    rw [star_vecFourier, vecFourier_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dotProduct_neg, neg_neg, dotProduct_comm]
  simp_rw [hstar]
  calc ∑ m : Fin d → F, vecFourier e f m *
          (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, star (g x) * e (m ⬝ᵥ x))
      = ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ m : Fin d → F, ∑ x : Fin d → F,
            star (g x) * (e (m ⬝ᵥ x) * vecFourier e f m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ x : Fin d → F, star (g x) * ∑ m : Fin d → F, e (m ⬝ᵥ x) * vecFourier e f m := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * star (g x) := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [vecFourier_inversion he f x, mul_comm]

/-- **Parseval identity on `Fin d → F`**: for a primitive additive character `e : AddChar F ℂ`,
`∑ m : Fin d → F, ‖vecFourier e f m‖ ^ 2 = (|F| ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ 2`. -/
theorem sum_norm_vecFourier_sq {e : AddChar F ℂ} (he : e.IsPrimitive) (f : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, ‖vecFourier e f m‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ 2 := by
  have hpl := sum_vecFourier_mul_conj he f f
  have hnorm (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, RCLike.mul_conj]
    simp
  simp_rw [hnorm] at hpl
  apply Complex.ofReal_injective
  push_cast
  exact hpl

/-- **Parseval identity for subset indicators on `Fin d → F`**: for a primitive additive character
`e : AddChar F ℂ` and finite subset `A : Finset (Fin d → F)`,
`∑ m : Fin d → F, ‖vecFourier e (finsetIndicator A) m‖ ^ 2 = |A| / |F| ^ d`. -/
theorem sum_norm_vecFourier_finsetIndicator_sq [DecidableEq F] {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator A) m‖ ^ 2 =
      (A.card : ℝ) / (Fintype.card F : ℝ) ^ d := by
  rw [sum_norm_vecFourier_sq he (finsetIndicator A), sum_norm_finsetIndicator_sq_eq_card,
    div_eq_inv_mul]

end VecFourier

/-! ### Concrete witnesses on `ZMod 3` (`d = 3`) -/

section Witnesses

/-- Over `ZMod 3` in dimension `3`, the zero-radius sphere has `9` points. -/
theorem card_sphere_three_zero_zmod_three : (sphere 3 (0 : ZMod 3)).card = 9 := by
  decide

/-- Over `ZMod 3` in dimension `3`, the unit sphere has `6` points. -/
theorem card_sphere_three_one_zmod_three : (sphere 3 (1 : ZMod 3)).card = 6 := by
  decide

/-- Over `ZMod 3` in dimension `3`, the sphere of quadratic radius `2` has `12` points. -/
theorem card_sphere_three_two_zmod_three : (sphere 3 (2 : ZMod 3)).card = 12 := by
  decide

/-- Witness of a small-subset unit quadratic distance count in `(ZMod 3)^3`. -/
theorem distCount_three_one_sub_zmod_three :
    let S : Finset (Fin 3 → ZMod 3) := {0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]}
    distCount (1 : ZMod 3) S S = 6 := by
  decide

/-- Over `ZMod 3` in dimension `3`, the full space `Finset.univ` has `27 * 6 = 162` ordered pairs
at unit quadratic distance. -/
theorem distCount_three_one_univ_zmod_three :
    distCount (1 : ZMod 3) (Finset.univ : Finset (Fin 3 → ZMod 3)) Finset.univ = 162 := by
  rw [distCount_univ, card_sphere_three_one_zmod_three, ZMod.card]
  norm_num

end Witnesses

end PaperLib.FiniteFieldDistance
