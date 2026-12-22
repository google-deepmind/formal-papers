module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Jacobson.DeltaRadical.Defs
public import TauCeti.RingTheory.Idempotents.Matrix

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Quotient

/-!
# Products, Corners, Matrix Rigidity, and Quasinilpotent Separation for $\Delta(R)$

This module establishes the behavior of the Leroy–Matczuk $\Delta$-radical
`PaperLib.Ring.deltaRadical`, the Jacobson radical `Ring.jacobson`, double commutants, and
algebraic quasinilpotence across ring equivalences, direct products (`R × S`, `∀ i, R i`),
idempotent corners (`he.Corner`), full matrix rings (`Matrix n n R`, transvection rigidity for
`[Nontrivial n]`), upper-triangular matrix subrings (`Matrix.upperTriangularSubring n R`),
quasinilpotent matrices over fields (Fitting kernel/range stabilization `A ^ Fintype.card n = 0`),
polynomial rings over `NoZeroDivisors` rings, and separating/sharpness witnesses over
`(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]` and `ℚ`.

## Main declarations

* `PaperLib.RingEquiv.mem_deltaRadical_iff`, `PaperLib.RingEquiv.mem_jacobson_iff`,
  `PaperLib.RingEquiv.mem_commutant_iff`, `PaperLib.RingEquiv.mem_doubleCommutant_iff`,
  `PaperLib.RingEquiv.isQuasinilpotent_iff`, `PaperLib.Ring.mem_deltaRadical_prod_iff`,
  `PaperLib.Ring.deltaRadical_prod`, `PaperLib.Ring.mem_deltaRadical_pi_iff`,
  `PaperLib.Ring.coe_deltaRadical_pi`.
* `PaperLib.Ring.mem_deltaRadical_corner_of_mem_deltaRadical`,
  `PaperLib.Ring.compress_mem_deltaRadical_corner`.
* `PaperLib.Ring.mem_jacobson_matrix_iff`, `PaperLib.Ring.mem_deltaRadical_matrix_iff`,
  `PaperLib.Ring.deltaRadical_matrix_eq_jacobson`, `PaperLib.Ring.mem_deltaRadical_matrix_fin_iff`,
  `PaperLib.Ring.deltaRadical_matrix_fin_eq_jacobson`.
* `PaperLib.Matrix.isUnit_upperTriangularSubring_iff_forall_diag`,
  `PaperLib.Ring.mem_deltaRadical_upperTriangularSubring_iff`,
  `PaperLib.Ring.mem_jacobson_upperTriangularSubring_iff_forall_diag`,
  `PaperLib.Ring.mem_jacobson_upperTriangularSubring_of_isStrictlyUpperTriangular`.
* `PaperLib.Matrix.pow_card_eq_zero_of_isQuasinilpotent`,
  `PaperLib.Matrix.isQuasinilpotent_iff_isNilpotent`,
  `PaperLib.Ring.quasinilpotentSet_matrix_eq_setOf_isNilpotent`.
* `PaperLib.Polynomial.mem_deltaRadical_iff`, `PaperLib.Polynomial.isQuasinilpotent_iff_eq_zero`,
  `PaperLib.Ring.quasinilpotentSet_polynomial_eq_singleton_zero`,
  `PaperLib.Ring.jacobson_polynomial_eq_bot`,
  `PaperLib.Polynomial.mem_deltaRadical_localizationAtPrime_two_iff`,
  `PaperLib.Ring.two_mem_deltaRadical_polynomial_localizationAtPrime_two`,
  `PaperLib.Ring.two_notMem_jacobson_polynomial_localizationAtPrime_two`,
  `PaperLib.Ring.not_isQuasinilpotent_two_polynomial_localizationAtPrime_two`,
  `PaperLib.Ring.deltaRadical_ne_jacobson_polynomial_localizationAtPrime_two`,
  `PaperLib.Matrix.isQuasinilpotent_and_notMem_deltaRadical_single_rat`,
  `PaperLib.Ring.compress_two_mem_deltaRadical_corner_matrix_fin_two`,
  `PaperLib.Ring.deltaRadical_corner_matrix_fin_two_ne_bot`,
  `PaperLib.Ring.deltaRadical_matrix_fin_one_ne_jacobson_polynomial_localizationAtPrime_two`.

## References

* Tugce Pekacar Calci, Serhat Emirhan Soycan, *Rings with $Δ$-quasipolarity Property*,
  arXiv:2509.13885 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped Polynomial

/-! ### 1. Ring-equivalence transfer and direct/binary products -/

namespace RingEquiv

section RadicalTransfer

variable {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)

/-- A ring equivalence `e : R ≃+* S` preserves and reflects membership in `Ring.deltaRadical`. -/
@[grind =]
theorem mem_deltaRadical_iff {x : R} : e x ∈ Ring.deltaRadical S ↔ x ∈ Ring.deltaRadical R := by
  rw [Ring.mem_deltaRadical_iff, Ring.mem_deltaRadical_iff]
  refine ⟨fun hx u hu ↦ ?_, fun hx v hv ↦ ?_⟩
  · have h := (hx (e u) (hu.map e)).map e.symm
    rwa [map_add, e.symm_apply_apply, e.symm_apply_apply] at h
  · have h := (hx (e.symm v) (hv.map e.symm)).map e
    rwa [map_add, e.apply_symm_apply] at h

/-- Mapping `Ring.deltaRadical R` along `e : R ≃+* S` yields `Ring.deltaRadical S`. -/
@[simp]
theorem map_deltaRadical : (Ring.deltaRadical R).map (e : R →ₙ+* S) = Ring.deltaRadical S := by
  ext y; rw [NonUnitalSubring.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (RingEquiv.mem_deltaRadical_iff e).mpr hx,
    fun hy ↦ ⟨e.symm y, (RingEquiv.mem_deltaRadical_iff e.symm).mpr hy, e.apply_symm_apply y⟩⟩

/-- A ring equivalence `e : R ≃+* S` preserves and reflects membership in `Ring.jacobson`. -/
theorem mem_jacobson_iff {x : R} : e x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R :=
  e.apply_mem_jacobson_iff

/-- A ring equivalence `e : R ≃+* S` preserves and reflects membership in `Ring.commutant`. -/
@[grind =]
theorem mem_commutant_iff {a x : R} : e x ∈ Ring.commutant (e a) ↔ x ∈ Ring.commutant a := by
  rw [Ring.mem_commutant_iff, Ring.mem_commutant_iff, ← map_mul, ← map_mul, e.injective.eq_iff]

/-- Mapping `Ring.commutant a` along `e : R ≃+* S` yields `Ring.commutant (e a)`. -/
@[simp]
theorem map_commutant (a : R) : (Ring.commutant a).map (e : R →+* S) = Ring.commutant (e a) := by
  ext y; rw [Subring.mem_map]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (RingEquiv.mem_commutant_iff e).mpr hx,
    fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  rwa [← RingEquiv.mem_commutant_iff e, e.apply_symm_apply]

/-- A ring equivalence `e : R ≃+* S` preserves and reflects membership in `Ring.doubleCommutant`. -/
@[grind =]
theorem mem_doubleCommutant_iff {a y : R} :
    e y ∈ Ring.doubleCommutant (e a) ↔ y ∈ Ring.doubleCommutant a := by
  rw [Ring.mem_doubleCommutant_iff, Ring.mem_doubleCommutant_iff]
  refine ⟨fun hy x hx ↦ e.injective ?_, fun hy z hz ↦ ?_⟩
  · rw [map_mul, map_mul]; exact hy (e x) ((RingEquiv.mem_commutant_iff e).mpr hx)
  · obtain ⟨x, rfl⟩ := e.surjective z
    rw [← map_mul, ← map_mul, hy x ((RingEquiv.mem_commutant_iff e).mp hz)]

/-- Mapping `Ring.doubleCommutant a` along `e : R ≃+* S` yields `Ring.doubleCommutant (e a)`. -/
@[simp]
theorem map_doubleCommutant (a : R) :
    (Ring.doubleCommutant a).map (e : R →+* S) = Ring.doubleCommutant (e a) := by
  ext z; rw [Subring.mem_map]
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ (RingEquiv.mem_doubleCommutant_iff e).mpr hy,
    fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
  rwa [← RingEquiv.mem_doubleCommutant_iff e, e.apply_symm_apply]

/-- A ring equivalence `e : R ≃+* S` preserves and reflects `Ring.IsQuasinilpotent`. -/
@[grind =]
theorem isQuasinilpotent_iff {a : R} : Ring.IsQuasinilpotent (e a) ↔ Ring.IsQuasinilpotent a := by
  rw [Ring.isQuasinilpotent_iff, Ring.isQuasinilpotent_iff]
  refine ⟨fun ha x hx ↦ ?_, fun ha z hz ↦ ?_⟩
  · have h := (ha (e x) ((RingEquiv.mem_commutant_iff e).mpr hx)).map e.symm
    rwa [map_add, map_one, map_mul, e.symm_apply_apply, e.symm_apply_apply] at h
  · obtain ⟨x, rfl⟩ := e.surjective z
    have h := (ha x ((RingEquiv.mem_commutant_iff e).mp hz)).map e
    rwa [map_add, map_one, map_mul] at h

end RadicalTransfer

end RingEquiv

namespace Ring

section Products

/-- Coordinatewise characterization of `Ring.deltaRadical` on a binary product `R × S`. -/
@[grind =]
theorem mem_deltaRadical_prod_iff {R S : Type*} [Ring R] [Ring S] {x : R × S} :
    x ∈ deltaRadical (R × S) ↔ x.1 ∈ deltaRadical R ∧ x.2 ∈ deltaRadical S := by
  rw [mem_deltaRadical_iff, mem_deltaRadical_iff, mem_deltaRadical_iff]
  refine ⟨fun hx ↦ ⟨fun u₁ hu₁ ↦ ?_, fun u₂ hu₂ ↦ ?_⟩, fun ⟨hx₁, hx₂⟩ u hu ↦ ?_⟩
  · exact (Prod.isUnit_iff.mp (hx (u₁, 1) (Prod.isUnit_iff.mpr ⟨hu₁, isUnit_one⟩))).1
  · exact (Prod.isUnit_iff.mp (hx (1, u₂) (Prod.isUnit_iff.mpr ⟨isUnit_one, hu₂⟩))).2
  · obtain ⟨hu₁, hu₂⟩ := Prod.isUnit_iff.mp hu
    exact Prod.isUnit_iff.mpr ⟨hx₁ u.1 hu₁, hx₂ u.2 hu₂⟩

/-- The $\Delta$-radical of a binary product `R × S` is the product of the $\Delta$-radicals. -/
@[simp]
theorem deltaRadical_prod (R S : Type*) [Ring R] [Ring S] :
    deltaRadical (R × S) = (deltaRadical R).prod (deltaRadical S) :=
  NonUnitalSubring.ext fun _ ↦ mem_deltaRadical_prod_iff

/-- Coordinatewise characterization of `Ring.deltaRadical` on an arbitrary indexed product
`∀ i, R i`. -/
@[grind =]
theorem mem_deltaRadical_pi_iff {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {f : ∀ i, R i} :
    f ∈ deltaRadical (∀ i, R i) ↔ ∀ i, f i ∈ deltaRadical (R i) := by
  classical
  simp only [mem_deltaRadical_iff]
  refine ⟨fun hf i v hv ↦ ?_, fun hf u hu ↦ ?_⟩
  · let u : ∀ j, R j := Function.update 1 i v
    have hu : IsUnit u := Pi.isUnit_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [u] using hv
      · simp [u, hji, isUnit_one]
    simpa [u] using Pi.isUnit_iff.mp (hf u hu) i
  · exact Pi.isUnit_iff.mpr fun i ↦ hf i (u i) (Pi.isUnit_iff.mp hu i)

/-- The underlying set of `Ring.deltaRadical (∀ i, R i)` is the Cartesian product
`Set.univ.pi fun i ↦ (deltaRadical (R i) : Set (R i))`. -/
@[simp]
theorem coe_deltaRadical_pi {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] :
    (deltaRadical (∀ i, R i) : Set (∀ i, R i)) =
      Set.univ.pi fun i ↦ (deltaRadical (R i) : Set (R i)) := by
  ext f; rw [SetLike.mem_coe, mem_deltaRadical_pi_iff, Set.mem_univ_pi]; rfl

end Products

/-! ### 2. Idempotent corners -/

section Corners

variable {R : Type*} [Ring R]

/-- **Corner inclusion for `Ring.deltaRadical`**: for any idempotent `e : R` and any element
`x : he.Corner` whose underlying element `x.1 : R` lies in `deltaRadical R`, one has
`x ∈ deltaRadical he.Corner`. -/
theorem mem_deltaRadical_corner_of_mem_deltaRadical {e : R} (he : IsIdempotentElem e)
    {x : he.Corner} (hx : x.val ∈ deltaRadical R) :
    x ∈ deltaRadical he.Corner := by
  refine mem_deltaRadical_iff.mpr fun u hu ↦ ?_
  obtain ⟨u₀, rfl⟩ := hu
  let v : he.Corner := ↑u₀⁻¹
  let U : R := (u₀ : he.Corner).val + (1 - e)
  let V : R := v.val + (1 - e)
  have hprod (a b : he.Corner) (hab : a * b = 1) : (a.val + (1 - e)) * (b.val + (1 - e)) = 1 := by
    have hab' : a.val * b.val = e := by
      rw [← IsIdempotentElem.Corner.val_mul, hab, IsIdempotentElem.Corner.val_one]
    have key : (a.val + (1 - e)) * (b.val + (1 - e)) =
        a.val * b.val + (a.val - a.val * e) + (b.val - e * b.val) + (1 - e - (e - e * e)) := by
            noncomm_ring
    rw [key, hab', he.corner_val_mul a, he.mul_corner_val b, he.eq]; abel
  have hU_unit : IsUnit U :=
    isUnit_iff_exists.mpr ⟨V, hprod ↑u₀ v u₀.mul_inv, hprod v ↑u₀ u₀.inv_mul⟩
  obtain ⟨W, hW_right, hW_left⟩ := isUnit_iff_exists.mp (hx U hU_unit)
  have he_left : e * (x.val + U) = x.val + (u₀ : he.Corner).val := by
    have key : e * (x.val + ((u₀ : he.Corner).val + (1 - e))) =
        e * x.val + e * (u₀ : he.Corner).val + (e - e * e) := by noncomm_ring
    dsimp [U]; rw [key, he.mul_corner_val x, he.mul_corner_val ↑u₀, he.eq, sub_self, add_zero]
  have he_right : (x.val + U) * e = x.val + (u₀ : he.Corner).val := by
    have key : (x.val + ((u₀ : he.Corner).val + (1 - e))) * e =
        x.val * e + (u₀ : he.Corner).val * e + (e - e * e) := by noncomm_ring
    dsimp [U]; rw [key, he.corner_val_mul x, he.corner_val_mul ↑u₀, he.eq, sub_self, add_zero]
  refine isUnit_iff_exists.mpr ⟨he.compress W, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_add,
      IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one]
    calc (x.val + (u₀ : he.Corner).val) * (e * W * e)
      _ = ((x.val + (u₀ : he.Corner).val) * e) * W * e := by noncomm_ring
      _ = (e * (x.val + U)) * W * e := by
          rw [add_mul, he.corner_val_mul x, he.corner_val_mul ↑u₀, he_left]
      _ = e * ((x.val + U) * W) * e := by noncomm_ring
      _ = e := by rw [hW_right, mul_one, he.eq]
  · rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_add,
      IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one]
    calc (e * W * e) * (x.val + (u₀ : he.Corner).val)
      _ = e * W * (e * (x.val + (u₀ : he.Corner).val)) := by noncomm_ring
      _ = e * W * ((x.val + U) * e) := by
          rw [mul_add, he.mul_corner_val x, he.mul_corner_val ↑u₀, he_right]
      _ = e * (W * (x.val + U)) * e := by noncomm_ring
      _ = e := by rw [hW_left, mul_one, he.eq]

/-- **Corner compression closure for `Ring.deltaRadical`**: for any idempotent `e : R` and
`r ∈ deltaRadical R`, the compressed element `he.compress r` belongs to `deltaRadical he.Corner`. -/
theorem compress_mem_deltaRadical_corner {e : R} (he : IsIdempotentElem e) {r : R}
    (hr : r ∈ deltaRadical R) :
    he.compress r ∈ deltaRadical he.Corner :=
  mem_deltaRadical_corner_of_mem_deltaRadical he <| by
    rw [IsIdempotentElem.val_compress]
    exact mul_mem_deltaRadical_of_isIdempotentElem_right
      (mul_mem_deltaRadical_of_isIdempotentElem_left he hr) he

end Corners

/-! ### 3. Matrix rings -/

section MatrixRings

private lemma isUnit_one_add_of_isUnit_one_add_single {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] {p : n} {x : R} (h : IsUnit (1 + Matrix.single p p x)) : IsUnit (1 + x) := by
  obtain ⟨B, hMB, hBM⟩ := isUnit_iff_exists.mp h
  refine isUnit_iff_exists.mpr ⟨B p p, ?_, ?_⟩
  · have hpp := congrFun (congrFun hMB p) p
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single p] at hpp
    · simpa [Matrix.add_apply] using hpp
    · intro k _ hkp; simp [Matrix.add_apply, Matrix.one_apply_ne (Ne.symm hkp),
        Matrix.single_apply_of_col_ne p p (Ne.symm hkp)]
    · exact fun hp ↦ False.elim (hp (Finset.mem_univ p))
  · have hpp := congrFun (congrFun hBM p) p
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single p] at hpp
    · simpa [Matrix.add_apply] using hpp
    · intro k _ hkp; simp [Matrix.add_apply, Matrix.one_apply_ne hkp,
        Matrix.single_apply_of_row_ne (Ne.symm hkp) p p]
    · exact fun hp ↦ False.elim (hp (Finset.mem_univ p))

/-- Entrywise characterization of the Jacobson radical of a matrix ring `Matrix n n R` over any
finite index type `n`: `A ∈ Ring.jacobson (Matrix n n R) ↔ ∀ i j, A i j ∈ Ring.jacobson R`. -/
theorem mem_jacobson_matrix_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {A : Matrix n n R} :
    A ∈ Ring.jacobson (Matrix n n R) ↔ ∀ i j, A i j ∈ Ring.jacobson R := by
  have hM : A ∈ Ring.jacobson (Matrix n n R) ↔
      A ∈ (⊥ : TwoSidedIdeal (Matrix n n R)).jacobson := by
    rw [← TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.asIdeal_jacobson,
      TwoSidedIdeal.asIdeal_eq_bot.mpr rfl, Ideal.jacobson_bot]
  have hR (a : R) : a ∈ Ring.jacobson R ↔ a ∈ (⊥ : TwoSidedIdeal R).jacobson := by
    rw [← TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.asIdeal_jacobson,
      TwoSidedIdeal.asIdeal_eq_bot.mpr rfl, Ideal.jacobson_bot]
  rw [hM, ← TwoSidedIdeal.matrix_jacobson_bot, TwoSidedIdeal.mem_matrix]
  simp only [hR]

private lemma isNilpotent_single_of_ne {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    {p q : n} (hpq : p ≠ q) (s : R) :
    IsNilpotent (Matrix.single p q s) :=
  ⟨2, by rw [sq]; simp [hpq.symm]⟩

/-- **Matrix rigidity of `Ring.deltaRadical`**: for any finite index type `n` with at least two
elements (`[Nontrivial n]`) and any ring `R`, a matrix `A : Matrix n n R` belongs to
`deltaRadical (Matrix n n R)` if and only if every entry `A i j` belongs to `Ring.jacobson R`. -/
@[grind =]
theorem mem_deltaRadical_matrix_iff {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] {A : Matrix n n R} :
    A ∈ deltaRadical (Matrix n n R) ↔ ∀ i j, A i j ∈ Ring.jacobson R := by
  refine ⟨fun hA i j ↦ ?_,
    fun hA ↦ mem_deltaRadical_of_mem_jacobson (mem_jacobson_matrix_iff.mpr hA)⟩
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun r ↦ ?_
  obtain ⟨p, hp⟩ := exists_ne i
  obtain ⟨v, hv⟩ := exists_ne j
  have h1 : Matrix.single p i (1 : R) * A * Matrix.single j v r ∈ deltaRadical (Matrix n n R) :=
    mul_mem_deltaRadical_of_isNilpotent_right
      (mul_mem_deltaRadical_of_isNilpotent_left (isNilpotent_single_of_ne hp 1) hA)
      (isNilpotent_single_of_ne hv.symm r)
  rw [Matrix.single_mul_mul_single, one_mul] at h1
  have hpp : Matrix.single p p (A i j * r) ∈ deltaRadical (Matrix n n R) := by
    by_cases hpv : p = v
    · exact hpv ▸ h1
    · have h2 := mul_mem_deltaRadical_of_isNilpotent_right h1
        (isNilpotent_single_of_ne (Ne.symm hpv) (1 : R))
      rwa [Matrix.single_mul_single_same, mul_one] at h2
  exact isUnit_one_add_of_isUnit_one_add_single (isUnit_one_add_of_mem_deltaRadical hpp)

/-- For any finite index type `n` with at least two elements (`[Nontrivial n]`) and any ring `R`,
`deltaRadical (Matrix n n R)` coincides with `Ring.jacobson (Matrix n n R)`. -/
theorem deltaRadical_matrix_eq_jacobson (n R : Type*) [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] :
    deltaRadical (Matrix n n R) = Ideal.asNonUnitalSubring (Ring.jacobson (Matrix n n R)) := by
  ext A; rw [mem_deltaRadical_matrix_iff, Ideal.mem_asNonUnitalSubring, mem_jacobson_matrix_iff]

/-- Entrywise characterization of `deltaRadical (Matrix (Fin m) (Fin m) R)` for `2 ≤ m`. -/
theorem mem_deltaRadical_matrix_fin_iff {m : ℕ} {R : Type*} [Ring R] (hm : 2 ≤ m)
    {A : Matrix (Fin m) (Fin m) R} :
    A ∈ deltaRadical (Matrix (Fin m) (Fin m) R) ↔ ∀ i j, A i j ∈ Ring.jacobson R := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact mem_deltaRadical_matrix_iff

/-- Coincidence `deltaRadical (Matrix (Fin m) (Fin m) R) = Ring.jacobson (Matrix (Fin m) (Fin m) R)`
for `2 ≤ m`. -/
theorem deltaRadical_matrix_fin_eq_jacobson {m : ℕ} (R : Type*) [Ring R] (hm : 2 ≤ m) :
    deltaRadical (Matrix (Fin m) (Fin m) R) =
      Ideal.asNonUnitalSubring (Ring.jacobson (Matrix (Fin m) (Fin m) R)) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact deltaRadical_matrix_eq_jacobson (Fin m) R

end MatrixRings

end Ring

/-! ### 4. Upper-triangular matrix subrings -/

namespace Matrix

section UpperTriangularUnits

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]

/-- Over an arbitrary associative unital ring `R`, an element `A` of
`Matrix.upperTriangularSubring n R` is a unit if and only if every diagonal entry
`(A : Matrix n n R) i i` is a unit in `R`. -/
@[simp, grind =]
theorem isUnit_upperTriangularSubring_iff_forall_diag
    {A : _root_.Matrix.upperTriangularSubring n R} :
    IsUnit A ↔ ∀ i : n, IsUnit ((A : _root_.Matrix n n R) i i) := by
  have hAtri : (A : _root_.Matrix n n R).IsUpperTriangular :=
    _root_.Matrix.mem_upperTriangularSubring.mp A.property
  rw [isUnit_iff_exists, ← hAtri.exists_blockTriangular_inv_iff_forall_diag]
  exact ⟨fun ⟨B, hAB, hBA⟩ ↦
      ⟨B.val, _root_.Matrix.mem_upperTriangularSubring.mp B.property,
        congrArg Subtype.val hAB, congrArg Subtype.val hBA⟩,
    fun ⟨V, hV, hAV, hVA⟩ ↦
      ⟨⟨V, _root_.Matrix.mem_upperTriangularSubring.mpr hV⟩,
        Subtype.ext hAV, Subtype.ext hVA⟩⟩

end UpperTriangularUnits

end Matrix

namespace Ring

section UpperTriangularRadicals

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R]

/-- Diagonal characterization of `Ring.deltaRadical` on `Matrix.upperTriangularSubring n R`: an
upper-triangular matrix lies in `deltaRadical (Matrix.upperTriangularSubring n R)` if and only if
each diagonal entry lies in `deltaRadical R`. -/
@[grind =]
theorem mem_deltaRadical_upperTriangularSubring_iff {A : Matrix.upperTriangularSubring n R} :
    A ∈ deltaRadical (Matrix.upperTriangularSubring n R) ↔
      ∀ i : n, (A : Matrix n n R) i i ∈ deltaRadical R := by
  simp only [mem_deltaRadical_iff, Matrix.isUnit_upperTriangularSubring_iff_forall_diag]
  refine ⟨fun hA i u hu ↦ ?_, fun hA U hU i ↦ hA i ((U : Matrix n n R) i i) (hU i)⟩
  let U : Matrix.upperTriangularSubring n R :=
    ⟨Matrix.diagonal (Function.update 1 i u),
      Matrix.mem_upperTriangularSubring.mpr (Matrix.blockTriangular_diagonal _)⟩
  have hU : ∀ j : n, IsUnit ((U : Matrix n n R) j j) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [U] using hu
    · simp [U, hji, isUnit_one]
  simpa [U] using hA U hU i

/-- Diagonal characterization of `Ring.jacobson` on `Matrix.upperTriangularSubring n R`: an
upper-triangular matrix lies in `Ring.jacobson (Matrix.upperTriangularSubring n R)` if and only if
each diagonal entry lies in `Ring.jacobson R`. -/
@[grind =]
theorem mem_jacobson_upperTriangularSubring_iff_forall_diag
    {A : Matrix.upperTriangularSubring n R} :
    A ∈ Ring.jacobson (Matrix.upperTriangularSubring n R) ↔
      ∀ i : n, (A : Matrix n n R) i i ∈ Ring.jacobson R := by
  have hAtri : (A : Matrix n n R).IsUpperTriangular :=
      Matrix.mem_upperTriangularSubring.mp A.property
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  simp only [Matrix.isUnit_upperTriangularSubring_iff_forall_diag,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  refine ⟨fun hA i r ↦ ?_, fun hA B i ↦ ?_⟩
  · let B : Matrix.upperTriangularSubring n R :=
      ⟨Matrix.single i i r, Matrix.single_mem_upperTriangularSubring le_rfl r⟩
    have hBtri : (B : Matrix n n R).IsUpperTriangular :=
        Matrix.mem_upperTriangularSubring.mp B.property
    have hdiag := hA B i
    change IsUnit
      ((1 : Matrix n n R) i i + ((A : Matrix n n R) * (B : Matrix n n R)) i i) at hdiag
    rw [Matrix.one_apply_eq, Matrix.mul_apply_diag_of_isUpperTriangular hAtri hBtri i] at hdiag
    dsimp [B] at hdiag; rwa [Matrix.single_apply_same] at hdiag
  · have hBtri : (B : Matrix n n R).IsUpperTriangular :=
      Matrix.mem_upperTriangularSubring.mp B.property
    change IsUnit ((1 : Matrix n n R) i i + ((A : Matrix n n R) * (B : Matrix n n R)) i i)
    rw [Matrix.one_apply_eq, Matrix.mul_apply_diag_of_isUpperTriangular hAtri hBtri i]
    exact hA i ((B : Matrix n n R) i i)

/-- Every strictly upper-triangular matrix in `Matrix.upperTriangularSubring n R` belongs to the
Jacobson radical `Ring.jacobson (Matrix.upperTriangularSubring n R)`. -/
theorem mem_jacobson_upperTriangularSubring_of_isStrictlyUpperTriangular
    {A : Matrix.upperTriangularSubring n R}
    (hA : (A : Matrix n n R).IsStrictlyUpperTriangular) :
    A ∈ Ring.jacobson (Matrix.upperTriangularSubring n R) :=
  mem_jacobson_upperTriangularSubring_iff_forall_diag.mpr fun i ↦ by
    rw [hA le_rfl]; exact (Ring.jacobson R).zero_mem

end UpperTriangularRadicals

end Ring

/-! ### 5. Quasinilpotence in matrix rings over a field -/

namespace Matrix

section QuasinilpotentField

variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma range_pow_succ_eq_map {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (k : ℕ) :
    LinearMap.range (f ^ (k + 1)) = (LinearMap.range (f ^ k)).map f := by
  ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨(f ^ k) v, ⟨v, rfl⟩, ?_⟩, fun ⟨z, ⟨v, hv⟩, hy⟩ ↦ ⟨v, ?_⟩⟩
  · rwa [pow_succ', mul_apply_eq_comp] at hv
  · rwa [pow_succ', mul_apply_eq_comp, hv]

private lemma range_pow_eq_of_stabilize {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) {k : ℕ} (hk : LinearMap.range (f ^ k) = LinearMap.range (f ^ (k + 1)))
    {m : ℕ} (hm : k ≤ m) :
    LinearMap.range (f ^ m) = LinearMap.range (f ^ k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, range_pow_succ_eq_map, ih (Nat.le_add_right k t), ← range_pow_succ_eq_map, hk]

private lemma exists_range_pow_stabilize_le_finrank {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    ∃ k ≤ Module.finrank K V, LinearMap.range (f ^ k) = LinearMap.range (f ^ (k + 1)) := by
  by_contra! hne
  have hlt (k : ℕ) (hk : k ≤ Module.finrank K V) :
      Module.finrank K ↥(LinearMap.range (f ^ (k + 1))) <
        Module.finrank K ↥(LinearMap.range (f ^ k)) := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ (hne k hk).symm)
    rw [range_pow_succ_eq_map]
    rintro _ ⟨z, ⟨v, rfl⟩, rfl⟩
    exact ⟨f v, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
  have hdec (j : ℕ) (hj : j ≤ Module.finrank K V + 1) :
      Module.finrank K ↥(LinearMap.range (f ^ j)) + j ≤ Module.finrank K V := by
    induction j with
    | zero => simpa only [add_zero] using Submodule.finrank_le (LinearMap.range (f ^ 0))
    | succ j ih => have := ih (by omega); have := hlt j (by omega); omega
  have := hdec (Module.finrank K V + 1) le_rfl
  omega

/-- **Fitting nilpotency of quasinilpotent matrices over a field**: if `A : Matrix n n K` over a
field `K` satisfies `Ring.IsQuasinilpotent A`, then `A ^ Fintype.card n = 0`. -/
theorem pow_card_eq_zero_of_isQuasinilpotent {A : Matrix n n K} (hA : Ring.IsQuasinilpotent A) :
    A ^ Fintype.card n = 0 := by
  let d : ℕ := Fintype.card n
  by_cases hd : d = 0
  · have hemp : IsEmpty n := Fintype.card_eq_zero_iff.mp hd
    ext i; exact hemp.elim i
  · have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    let ψ : Matrix n n K ≃+* Module.End K (n → K) :=
      (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] Module.End K (n → K)).toRingEquiv
    let f : Module.End K (n → K) := ψ A
    obtain ⟨k₀, hk₀, hstab⟩ := exists_range_pow_stabilize_le_finrank f
    rw [Module.finrank_pi K] at hk₀
    have hrd_succ : LinearMap.range (f ^ d) = LinearMap.range (f ^ (d + 1)) :=
      (range_pow_eq_of_stabilize f hstab hk₀).trans
        (range_pow_eq_of_stabilize f hstab (by omega)).symm
    have hrd_two : LinearMap.range (f ^ d) = LinearMap.range (f ^ (2 * d)) :=
      (range_pow_eq_of_stabilize f hstab hk₀).trans
        (range_pow_eq_of_stabilize f hstab (by omega)).symm
    have hker_le : LinearMap.ker (f ^ d) ≤ LinearMap.ker (f ^ (2 * d)) := fun x hx ↦ by
      rw [LinearMap.mem_ker, two_mul, pow_add, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
    have hker_eq : LinearMap.ker (f ^ d) = LinearMap.ker (f ^ (2 * d)) := by
      apply Submodule.eq_of_le_of_finrank_eq hker_le
      have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ d)
      have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ (2 * d))
      rw [hrd_two] at h1; omega
    let K₀ : Submodule K (n → K) := LinearMap.ker (f ^ d)
    let W : Submodule K (n → K) := LinearMap.range (f ^ d)
    have hdisj : Disjoint K₀ W := by
      rw [Submodule.disjoint_def]; rintro z hz ⟨u, rfl⟩
      have hu2 : u ∈ LinearMap.ker (f ^ (2 * d)) := by
        rw [LinearMap.mem_ker, two_mul, pow_add, mul_apply_eq_comp]; exact LinearMap.mem_ker.mp hz
      rw [← hker_eq] at hu2; exact LinearMap.mem_ker.mp hu2
    have hcodisj : Codisjoint K₀ W := by
      rw [codisjoint_iff, eq_top_iff]; intro v _
      obtain ⟨w, hw⟩ : (f ^ d) v ∈ LinearMap.range (f ^ (2 * d)) :=
        hrd_two ▸ LinearMap.mem_range_self (f ^ d) v
      have hsub_mem : v - (f ^ d) w ∈ K₀ := by
        rw [LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp, ← pow_add, ← two_mul, hw, sub_self]
      exact (sub_add_cancel v ((f ^ d) w)).symm ▸
        Submodule.add_mem_sup hsub_mem (LinearMap.mem_range_self (f ^ d) w)
    have hcompl : IsCompl K₀ W := ⟨hdisj, hcodisj⟩
    have hK₀_inv : ∀ x ∈ K₀, f x ∈ K₀ := fun x hx ↦ by
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp,
        LinearMap.mem_ker.mp hx, map_zero]
    have hW_inv : ∀ x ∈ W, f x ∈ W := by
      rintro _ ⟨u, rfl⟩
      exact ⟨f u, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
    let fW : W →ₗ[K] W := f.restrict hW_inv
    have hfW_inj : Function.Injective fW := fun w₁ w₂ hw ↦ by
      have hsub : f (w₁ - w₂).val = 0 := by
        have hval : f w₁.val = f w₂.val := congrArg Subtype.val hw
        rw [Submodule.coe_sub, map_sub, hval, sub_self]
      have hmemK : (w₁ - w₂).val ∈ K₀ := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd_pos
        rw [LinearMap.mem_ker, hm, pow_succ, mul_apply_eq_comp, hsub, map_zero]
      exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp hdisj _ hmemK (w₁ -
          w₂).property))
    have hfW_surj : Function.Surjective fW := fun w ↦ by
      obtain ⟨u, hu⟩ : w.val ∈ LinearMap.range (f ^ (d + 1)) := hrd_succ ▸ w.property
      refine ⟨⟨(f ^ d) u, LinearMap.mem_range_self (f ^ d) u⟩, Subtype.ext ?_⟩
      change f ((f ^ d) u) = w.val; rwa [← mul_apply_eq_comp, ← pow_succ']
    let eW : W ≃ₗ[K] W := LinearEquiv.ofBijective fW ⟨hfW_inj, hfW_surj⟩
    let g : Module.End K (n → K) :=
      LinearMap.ofIsCompl hcompl 0 (-(W.subtype ∘ₗ eW.symm.toLinearMap))
    have hg_ker (u : K₀) : g u.val = 0 := LinearMap.ofIsCompl_apply_left hcompl u
    have hg_W (w : W) : g w.val = -(eW.symm w).val := LinearMap.ofIsCompl_apply_right hcompl w
    have hfg_comm : f * g = g * f := LinearMap.ext fun v ↦ by
      obtain ⟨u, w, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hcompl v
      simp only [mul_apply_eq_comp, map_add]
      have h1 : f (g u.val) = 0 := by rw [hg_ker u, map_zero]
      have h2 : g (f u.val) = 0 := hg_ker ⟨f u.val, hK₀_inv u.val u.property⟩
      have h3 : f (g w.val) = -w.val := by
        rw [hg_W w, map_neg, neg_inj]; exact congrArg Subtype.val (eW.apply_symm_apply w)
      have h4 : g (f w.val) = -w.val := by
        change g (eW w).val = -w.val; rw [hg_W (eW w), eW.symm_apply_apply]
      rw [h1, h2, h3, h4]
    let B : Matrix n n K := ψ.symm g
    have hψB : ψ B = g := ψ.apply_symm_apply g
    have hAB_comm : B ∈ Ring.commutant A := Ring.mem_commutant_iff.mpr <|
      ψ.injective (by rw [map_mul, map_mul, hψB]; exact hfg_comm)
    have hunit_end : IsUnit (1 + f * g) := by
      have hm := (Ring.isQuasinilpotent_iff.mp hA B hAB_comm).map ψ
      rwa [map_add, map_one, map_mul, hψB] at hm
    obtain ⟨U, hU⟩ := hunit_end
    let Uinv : Module.End K (n → K) := ↑U⁻¹
    have hW_bot : ∀ w : W, w.val = 0 := fun w ↦ by
      have happ : (1 + f * g) w.val = 0 := by
        rw [LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp, hg_W w, map_neg,
          show f (eW.symm w).val = w.val from congrArg Subtype.val (eW.apply_symm_apply w),
          add_neg_cancel]
      calc w.val = (Uinv * (U : Module.End K (n → K))) w.val := by rw [U.inv_mul, one_apply_eq_self]
        _ = Uinv ((1 + f * g) w.val) := by rw [hU, mul_apply_eq_comp]
        _ = 0 := by rw [happ, map_zero]
    exact ψ.injective (by
      rw [map_pow, map_zero]
      exact LinearMap.ext fun v ↦ hW_bot ⟨(f ^ d) v, LinearMap.mem_range_self (f ^ d) v⟩)

/-- Over a field `K`, a square matrix `A : Matrix n n K` is quasinilpotent if and only if it is
nilpotent. -/
@[grind =]
theorem isQuasinilpotent_iff_isNilpotent {A : Matrix n n K} :
    Ring.IsQuasinilpotent A ↔ IsNilpotent A :=
  ⟨fun hA ↦ ⟨Fintype.card n, pow_card_eq_zero_of_isQuasinilpotent hA⟩,
   Ring.isQuasinilpotent_of_isNilpotent⟩

end QuasinilpotentField

end Matrix

namespace Ring

/-- Over a field `K`, the quasinilpotent locus `Ring.quasinilpotentSet (Matrix n n K)` equals the
set of nilpotent matrices. -/
@[simp]
theorem quasinilpotentSet_matrix_eq_setOf_isNilpotent (n K : Type*) [Field K] [Fintype n]
    [DecidableEq n] :
    quasinilpotentSet (Matrix n n K) = {A : Matrix n n K | IsNilpotent A} :=
  Set.ext fun _ ↦ Matrix.isQuasinilpotent_iff_isNilpotent

end Ring

/-! ### 6. Polynomials over domains and separating/sharpness witnesses -/

namespace Polynomial

section NoZeroDivisors

variable {R : Type*} [Ring R] [NoZeroDivisors R]

/-- Over any unital ring `R` without zero divisors, a polynomial `f : R[X]` belongs to
`Ring.deltaRadical R[X]` if and only if `f` is a constant polynomial `Polynomial.C r` with
`r ∈ Ring.deltaRadical R`. -/
@[grind =]
theorem mem_deltaRadical_iff {f : R[X]} :
    f ∈ Ring.deltaRadical R[X] ↔ ∃ r ∈ Ring.deltaRadical R, Polynomial.C r = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨r, hr, hrf⟩ ↦ ?_⟩
  · obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp (Ring.isUnit_add_one_of_mem_deltaRadical hf)
    have hfc : Polynomial.C (u - 1) = f := by rw [map_sub, map_one, hu, add_sub_cancel_right]
    refine ⟨u - 1, Ring.mem_deltaRadical_iff.mpr fun v hv ↦ ?_, hfc⟩
    exact Polynomial.isUnit_C.mp
      (by rw [map_add, hfc]; exact hf (Polynomial.C v) (Polynomial.isUnit_C.mpr hv))
  · subst hrf
    refine Ring.mem_deltaRadical_iff.mpr fun g hg ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Polynomial.isUnit_iff.mp hg
    rw [← map_add]; exact Polynomial.isUnit_C.mpr (hr v hv)

/-- Over any unital ring `R` without zero divisors, the only quasinilpotent polynomial in `R[X]`
is `0`. -/
@[grind =]
theorem isQuasinilpotent_iff_eq_zero {f : R[X]} :
    Ring.IsQuasinilpotent f ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ Ring.isQuasinilpotent_of_isNilpotent IsNilpotent.zero⟩
  have hX : (Polynomial.X : R[X]) ∈ Ring.commutant f :=
    Ring.mem_commutant_iff.mpr (Polynomial.X_mul (p := f)).symm
  obtain ⟨u, _, hu⟩ := Polynomial.isUnit_iff.mp (Ring.isQuasinilpotent_iff.mp hf Polynomial.X hX)
  ext k
  simpa [Polynomial.coeff_one, Polynomial.coeff_mul_X] using
    (congrArg (fun p : R[X] ↦ p.coeff (k + 1)) hu).symm

end NoZeroDivisors

end Polynomial

namespace Ring

section PolynomialNoZeroDivisors

variable (R : Type*) [Ring R] [NoZeroDivisors R]

/-- Over any ring `R` without zero divisors, `Ring.quasinilpotentSet R[X] = {0}`. -/
@[simp]
theorem quasinilpotentSet_polynomial_eq_singleton_zero :
    quasinilpotentSet R[X] = {0} :=
  Set.ext fun _ ↦ Polynomial.isQuasinilpotent_iff_eq_zero

/-- Over any ring `R` without zero divisors, `Ring.jacobson R[X] = ⊥`. -/
@[simp]
theorem jacobson_polynomial_eq_bot :
    Ring.jacobson R[X] = ⊥ :=
  eq_bot_iff.mpr fun _ hf ↦ Ideal.mem_bot.mpr
    (Polynomial.isQuasinilpotent_iff_eq_zero.mp (isQuasinilpotent_of_mem_jacobson hf))

end PolynomialNoZeroDivisors

end Ring

section SeparatingWitnesses

local instance instIsPrimeSpanTwoIntMatrix : (Ideal.span {(2 : ℤ)}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hab
    obtain ⟨q, r, hqr, hr⟩ : ∃ q r : ℤ, a = 2 * q + r ∧ (r = 0 ∨ r = 1) :=
      ⟨a / 2, a % 2, by omega, by omega⟩
    rcases hr with rfl | rfl
    · exact Or.inl (Ideal.mem_span_singleton.mpr ⟨q, by omega⟩)
    · refine Or.inr (Ideal.mem_span_singleton.mpr ⟨c - q * b, ?_⟩)
      rw [hqr] at hc; linarith

private lemma isDomain_localizationAtPrime_two :
    IsDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  IsLocalization.isDomain_of_local_atPrime instIsPrimeSpanTwoIntMatrix

private lemma two_mem_maximalIdeal_localizationAtPrime_two :
    (2 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  simpa using (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Localization.AtPrime (Ideal.span {(2 : ℤ)})) (Ideal.span {(2 : ℤ)}) (2 : ℤ)).mpr
    (Ideal.mem_span_singleton_self 2)

private lemma two_ne_zero_localizationAtPrime_two :
    (2 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) ≠ 0 := fun h0 ↦ by
  have hinj := IsLocalization.injective (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
    (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  have : (2 : ℤ) = 0 := hinj (by simpa using h0)
  omega

namespace Polynomial

/-- Explicit characterization of `Ring.deltaRadical` for the polynomial ring over
`Localization.AtPrime (Ideal.span {(2 : ℤ)})`: `f` belongs to the $\Delta$-radical if and only if
`f` is a constant polynomial with constant term in the maximal ideal of
`Localization.AtPrime (Ideal.span {(2 : ℤ)})`. -/
theorem mem_deltaRadical_localizationAtPrime_two_iff
    {f : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]} :
    f ∈ Ring.deltaRadical (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] ↔
      ∃ r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})),
        Polynomial.C r = f := by
  have : IsDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := isDomain_localizationAtPrime_two
  rw [Polynomial.mem_deltaRadical_iff,
    Ring.deltaRadical_eq_jacobson_of_isLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})),
    ← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  rfl

end Polynomial

namespace Ring

/-- In `(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]`, the constant element `2` belongs to
`Ring.deltaRadical`. -/
theorem two_mem_deltaRadical_polynomial_localizationAtPrime_two :
    (2 : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) ∈
      deltaRadical (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] :=
  Polynomial.mem_deltaRadical_localizationAtPrime_two_iff.mpr
    ⟨2, two_mem_maximalIdeal_localizationAtPrime_two, map_ofNat Polynomial.C 2⟩

/-- The Jacobson radical of `(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]` is `⊥`. -/
theorem jacobson_polynomial_localizationAtPrime_two_eq_bot :
    Ring.jacobson (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] = ⊥ :=
  have : IsDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := isDomain_localizationAtPrime_two
  jacobson_polynomial_eq_bot _

/-- The quasinilpotent locus of `(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]` is `{0}`. -/
theorem quasinilpotentSet_polynomial_localizationAtPrime_two_eq_singleton_zero :
    quasinilpotentSet (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] = {0} :=
  have : IsDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := isDomain_localizationAtPrime_two
  quasinilpotentSet_polynomial_eq_singleton_zero _

private lemma two_ne_zero_poly_localizationAtPrime_two :
    (2 : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] ↦ p.coeff 0) h0
  rw [← map_ofNat Polynomial.C 2, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
  exact two_ne_zero_localizationAtPrime_two hc

/-- In `(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]`, the element `2` does not belong to the
Jacobson radical. -/
theorem two_notMem_jacobson_polynomial_localizationAtPrime_two :
    (2 : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) ∉
      Ring.jacobson (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] := by
  rw [jacobson_polynomial_localizationAtPrime_two_eq_bot, Ideal.mem_bot]
  exact two_ne_zero_poly_localizationAtPrime_two

/-- In `(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]`, the element `2` is not quasinilpotent,
separating `Ring.deltaRadical` from `Ring.quasinilpotentSet`. -/
theorem not_isQuasinilpotent_two_polynomial_localizationAtPrime_two :
    ¬ IsQuasinilpotent (2 : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) := by
  rw [← mem_quasinilpotentSet_iff,
    quasinilpotentSet_polynomial_localizationAtPrime_two_eq_singleton_zero, Set.mem_singleton_iff]
  exact two_ne_zero_poly_localizationAtPrime_two

/-- In `(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]`, `Ring.deltaRadical` is strictly larger
than `Ring.jacobson`. -/
theorem deltaRadical_ne_jacobson_polynomial_localizationAtPrime_two :
    deltaRadical (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] ≠
      Ideal.asNonUnitalSubring
        (Ring.jacobson (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) :=
  fun heq ↦ two_notMem_jacobson_polynomial_localizationAtPrime_two
    (Ideal.mem_asNonUnitalSubring.mp
      (heq ▸ two_mem_deltaRadical_polynomial_localizationAtPrime_two))

/-- Over any division ring `K` and finite index type `n` with `[Nontrivial n]`,
`deltaRadical (Matrix n n K) = ⊥`. -/
@[simp]
theorem deltaRadical_matrix_eq_bot_of_divisionRing (n K : Type*) [Fintype n] [DecidableEq n]
    [Nontrivial n] [DivisionRing K] : deltaRadical (Matrix n n K) = ⊥ := by
  ext A; simp only [mem_deltaRadical_matrix_iff, IsSemisimpleRing.jacobson_eq_bot K, Ideal.mem_bot,
    NonUnitalSubring.mem_bot, ← Matrix.ext_iff, Matrix.zero_apply]

/-- For every `2 ≤ n`, `deltaRadical (Matrix (Fin n) (Fin n) ℚ) = ⊥`. -/
theorem deltaRadical_matrix_fin_rat_eq_bot {n : ℕ} (hn : 2 ≤ n) :
    deltaRadical (Matrix (Fin n) (Fin n) ℚ) = ⊥ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact deltaRadical_matrix_eq_bot_of_divisionRing (Fin n) ℚ

end Ring

namespace Matrix

/-- **Matrix witness separating `Ring.quasinilpotentSet` from `Ring.deltaRadical`**: for every
`2 ≤ n`, the elementary matrix `Matrix.single ⟨0, _⟩ ⟨1, _⟩ (1 : ℚ)` in `Matrix (Fin n) (Fin n) ℚ`
is nilpotent and hence quasinilpotent, whereas it does not belong to
`Ring.deltaRadical (Matrix (Fin n) (Fin n) ℚ)`. -/
theorem isQuasinilpotent_and_notMem_deltaRadical_single_rat (n : ℕ) (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    IsNilpotent (Matrix.single i₀ i₁ (1 : ℚ)) ∧
      Ring.IsQuasinilpotent (Matrix.single i₀ i₁ (1 : ℚ)) ∧
      Matrix.single i₀ i₁ (1 : ℚ) ∉ Ring.deltaRadical (Matrix (Fin n) (Fin n) ℚ) := by
  intro i₀ i₁
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  have hnil : IsNilpotent (Matrix.single i₀ i₁ (1 : ℚ)) := ⟨2, by rw [sq]; simp [hne]⟩
  refine ⟨hnil, Ring.isQuasinilpotent_of_isNilpotent hnil, ?_⟩
  rw [Ring.deltaRadical_matrix_fin_rat_eq_bot hn, NonUnitalSubring.mem_bot]
  intro h0; have h01 := congrFun (congrFun h0 i₀) i₁; simp at h01

end Matrix

namespace Ring

/-- For `R₁ := (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]`, the `2 × 2` matrix ring
`Matrix (Fin 2) (Fin 2) R₁` has trivial $\Delta$-radical `⊥`. -/
theorem deltaRadical_matrix_fin_two_polynomial_localizationAtPrime_two_eq_bot :
    deltaRadical (Matrix (Fin 2) (Fin 2)
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) = ⊥ := by
  ext A; simp only [mem_deltaRadical_matrix_fin_iff (by decide : 2 ≤ 2),
    jacobson_polynomial_localizationAtPrime_two_eq_bot, Ideal.mem_bot,
    NonUnitalSubring.mem_bot, ← Matrix.ext_iff, Matrix.zero_apply]

/-- **Strictness of idempotent corner inclusion for `Ring.deltaRadical`**: in
`M₂ := Matrix (Fin 2) (Fin 2) (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]` with corner
idempotent `e = Matrix.single 0 0 1`, the compressed element
`x = he.compress (Matrix.single 0 0 2)` is nonzero and belongs to `deltaRadical he.Corner`,
whereas `x.1` does not belong to `deltaRadical M₂`. -/
theorem compress_two_mem_deltaRadical_corner_matrix_fin_two :
    let he := Matrix.isIdempotentElem_single_one
      (α := (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) (0 : Fin 2)
    let x : he.Corner := he.compress (Matrix.single 0 0 2)
    x ∈ deltaRadical he.Corner ∧ x ≠ 0 ∧
      x.val ∉ deltaRadical (Matrix (Fin 2) (Fin 2)
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) := by
  intro he x
  let φ := Matrix.cornerSingleOneEquiv
    (α := (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) (0 : Fin 2)
  have hφx : φ x = 2 := by
    rw [Matrix.cornerSingleOneEquiv_apply]; dsimp [x]; rw [IsIdempotentElem.val_compress]; simp
  have hx_mem : x ∈ deltaRadical he.Corner := by
    rw [← RingEquiv.mem_deltaRadical_iff φ, hφx]
    exact two_mem_deltaRadical_polynomial_localizationAtPrime_two
  have hx_ne : x ≠ 0 := fun h0 ↦
    two_ne_zero_poly_localizationAtPrime_two (by rw [← hφx, h0, map_zero])
  refine ⟨hx_mem, hx_ne, fun hx_in ↦ hx_ne (Subtype.ext ?_)⟩
  rwa [deltaRadical_matrix_fin_two_polynomial_localizationAtPrime_two_eq_bot,
    NonUnitalSubring.mem_bot] at hx_in

/-- The corner ring `he.Corner` of `e = Matrix.single (0 : Fin 2) 0 1` in
`Matrix (Fin 2) (Fin 2) (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]` has nonzero
$\Delta$-radical, even though the ambient matrix ring has $\Delta$-radical `⊥`. -/
theorem deltaRadical_corner_matrix_fin_two_ne_bot :
    deltaRadical (Matrix.isIdempotentElem_single_one
      (α := (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) (0 : Fin 2)).Corner ≠ ⊥ := by
  obtain ⟨hx_mem, hx_ne, -⟩ := compress_two_mem_deltaRadical_corner_matrix_fin_two
  exact fun hbot ↦ hx_ne (NonUnitalSubring.mem_bot.mp (hbot ▸ hx_mem))

/-- **Sharpness of `2 ≤ n` in matrix $\Delta$-radical rigidity**: on `Fin 1`, the `1 × 1` matrix
ring over `(Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]` satisfies
`deltaRadical ≠ Ring.jacobson`. -/
theorem deltaRadical_matrix_fin_one_ne_jacobson_polynomial_localizationAtPrime_two :
    deltaRadical (Matrix (Fin 1) (Fin 1)
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X]) ≠
      Ideal.asNonUnitalSubring (Ring.jacobson (Matrix (Fin 1) (Fin 1)
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X])) := by
  intro heq
  let e : Matrix (Fin 1) (Fin 1) (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] ≃+*
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X] := Matrix.uniqueRingEquiv
  have hmem : e.symm 2 ∈ deltaRadical _ :=
    (RingEquiv.mem_deltaRadical_iff e).mp
      ((e.apply_symm_apply 2).symm ▸ two_mem_deltaRadical_polynomial_localizationAtPrime_two)
  have hjac : e.symm 2 ∈ Ring.jacobson _ := Ideal.mem_asNonUnitalSubring.mp (heq ▸ hmem)
  rw [← e.apply_mem_jacobson_iff, e.apply_symm_apply] at hjac
  exact two_notMem_jacobson_polynomial_localizationAtPrime_two hjac

end Ring

end SeparatingWitnesses

end PaperLib
