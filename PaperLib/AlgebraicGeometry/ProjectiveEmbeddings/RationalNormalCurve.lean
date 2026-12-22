module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.LinearProjection
public import PaperLib.LinearAlgebra.LinearIndependent.GeneralPosition
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.LinearAlgebra.Projectivization.Independence
public import TauCeti.LinearAlgebra.Projectivization.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.Veronese

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Rational Normal Curves, Projective General Position, and Hankel Determinantal Quadrics

This module develops the degree-`d` rational normal curve
`Projectivization.rationalNormalCurve K d : ℙ K (Fin 2 → K) → ℙ K (Fin (d + 1) → K)`
over any field `K`, projective general position (`Projectivization.InCoordGeneralPosition`) in
`ℙ K (Fin n → K)`, homogeneous Vandermonde general position, projective nondegeneracy,
proper-subspace and hyperplane intersection bounds, secant disjointness and injective linear
projection for `3 ≤ d`, and the `2 × d` Hankel quadric zero-locus theorem (including the twisted
cubic at `d = 3`).

## Main declarations

- `Projectivization.rationalNormalMonomials`, `Projectivization.rationalNormalCurve`,
  `Projectivization.veroneseTwoEquiv`, `Projectivization.veroneseDim_two`,
  `Projectivization.map_veronese_eq_rationalNormalCurve`: homogeneous binary monomials, rational
  normal curve map, chart formulas, injectivity, and binary Veronese coordinate-permutation bridge.
- `Projectivization.InCoordGeneralPosition`, `Projectivization.inGeneralPosition_iff_rep`,
  `Projectivization.inGeneralPosition_map_iff`,
  `Projectivization.independent_rationalNormalCurve_iff`,
  `Projectivization.inGeneralPosition_rationalNormalCurve_comp`,
  `Projectivization.inGeneralPosition_rationalNormalCurve_comp_iff`,
  `Projectivization.linearIndependent_rep_of_injOn_range_rationalNormalCurve`: projective general
  position, representative equivalence, automorphism invariance, and Vandermonde general position.
- `Projectivization.span_range_rationalNormalCurve_eq_top`,
  `Projectivization.finite_inter_range_rationalNormalCurve`,
  `Projectivization.ncard_inter_range_rationalNormalCurve_le_finrank`,
  `Projectivization.ncard_inter_range_rationalNormalCurve_le`,
  `Projectivization.disjoint_joinLine_of_mem_range_rationalNormalCurve`,
  `Projectivization.disjoint_joinLine_rationalNormalCurve`,
  `Projectivization.injOn_linearProjection_range_rationalNormalCurve`: nondegeneracy, proper
  subspace / hyperplane degree bounds, secant disjointness (`3 ≤ d`), and injective projection.
- `Projectivization.exists_inGeneralPosition_rat`,
  `Projectivization.exists_not_inGeneralPosition_rat`: concrete non-vacuity and separation
  witnesses in `ℙ ℚ (Fin 3 → ℚ)`.
- `MvPolynomial.hankelQuadric`, `MvPolynomial.eval_hankelQuadric`,
  `MvPolynomial.isHomogeneous_hankelQuadric`,
  `Projectivization.range_rationalNormalCurve_eq_zeroLocus_hankelQuadric`,
  `Projectivization.range_twistedCubic_eq_zeroLocus`: `2 × d` Hankel quadratic binomials,
  exact zero-locus characterization of `C_d` over every field `K` (`1 ≤ d`), and the three-quadric
  equations of the twisted cubic (`d = 3`).

## References

* Miguel Rodríguez Peña, *The Poincar\'e Problem for foliations on Compact Toric Orbifolds*,
  arXiv:1904.12229 (2019) (source licensed under CC BY 4.0).
-/

public section

open Function MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Part 1: Homogeneous parameterization, moment chart, and binary Veronese equivalence -/

section Monomials

variable {R : Type*} [CommSemiring R]

/-- The homogeneous binary monomial map `m_d : (Fin 2 → R) → (Fin (d + 1) → R)` of degree `d`,
sending `v = (v 0, v 1)` to `j ↦ v 0 ^ (d - j) * v 1 ^ j` (`0 ≤ j ≤ d`). -/
def rationalNormalMonomials (d : ℕ) (v : Fin 2 → R) : Fin (d + 1) → R :=
  fun j ↦ v 0 ^ (d - j.val) * v 1 ^ j.val

/-- Unfolding equation for `Projectivization.rationalNormalMonomials`. -/
theorem rationalNormalMonomials_def (d : ℕ) (v : Fin 2 → R) :
    rationalNormalMonomials d v = fun j : Fin (d + 1) ↦ v 0 ^ (d - j.val) * v 1 ^ j.val := by rfl

/-- Coordinate evaluation of `Projectivization.rationalNormalMonomials`. -/
@[simp, grind =]
theorem rationalNormalMonomials_apply (d : ℕ) (v : Fin 2 → R) (j : Fin (d + 1)) :
    rationalNormalMonomials d v j = v 0 ^ (d - j.val) * v 1 ^ j.val := by rfl

/-- `Projectivization.rationalNormalMonomials d` is homogeneous of degree `d` under scalar
multiplication. -/
theorem rationalNormalMonomials_smul (d : ℕ) (c : R) (v : Fin 2 → R) :
    rationalNormalMonomials d (c • v) = c ^ d • rationalNormalMonomials d v := by
  ext j
  simp only [rationalNormalMonomials_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  calc
    c ^ (d - j.val) * v 0 ^ (d - j.val) * (c ^ j.val * v 1 ^ j.val)
      = (c ^ (d - j.val) * c ^ j.val) * (v 0 ^ (d - j.val) * v 1 ^ j.val) := by ring
    _ = c ^ d * (v 0 ^ (d - j.val) * v 1 ^ j.val) := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]

/-- Over a nontrivial commutative semiring without zero divisors, `rationalNormalMonomials d v` is
nonzero whenever `v ≠ 0`. -/
theorem rationalNormalMonomials_ne_zero [Nontrivial R] [NoZeroDivisors R] (d : ℕ) {v : Fin 2 → R}
    (hv : v ≠ 0) : rationalNormalMonomials d v ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  fin_cases k
  · exact Function.ne_iff.mpr ⟨0, by simpa using pow_ne_zero d hk⟩
  · exact Function.ne_iff.mpr ⟨Fin.last d, by simpa using pow_ne_zero d hk⟩

/-- On the affine chart vector `![1, t]`, `rationalNormalMonomials d ![1, t]` coincides with the
Vandermonde moment vector `TauCeti.vandermondeVec (d + 1) t = (1, t, …, t ^ d)`. -/
@[simp]
theorem rationalNormalMonomials_one_left (d : ℕ) (t : R) :
    rationalNormalMonomials d ![1, t] = TauCeti.vandermondeVec (d + 1) t := by ext j; simp

/-- Evaluating `rationalNormalMonomials d` at `![0, c]` yields `Pi.single (Fin.last d) (c ^ d)`. -/
@[simp]
theorem rationalNormalMonomials_zero_left (d : ℕ) (c : R) :
    rationalNormalMonomials d ![0, c] = Pi.single (Fin.last d) (c ^ d) := by
  ext j
  rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
  · simp
  · have hj_lt : j.val < d := by simpa only [Fin.lt_def, Fin.val_last] using hlt
    rw [rationalNormalMonomials_apply, Matrix.cons_val_zero,
      zero_pow (Nat.sub_ne_zero_of_lt hj_lt), zero_mul, Pi.single_eq_of_ne hlt.ne]

/-- Naturality of `rationalNormalMonomials` under a semiring homomorphism. -/
theorem map_comp_rationalNormalMonomials {S : Type*} [CommSemiring S] (σ : R →+* S) (d : ℕ)
    (v : Fin 2 → R) :
    σ ∘ rationalNormalMonomials d v = rationalNormalMonomials d (σ ∘ v) := by ext j; simp

end Monomials

section RationalNormalCurveMap

variable (K : Type*) [Field K]

/-- The degree-`d` **rational normal curve map**
`ν_d : ℙ K (Fin 2 → K) → ℙ K (Fin (d + 1) → K)`, sending `[x₀ : x₁]` to
`[x₀ ^ d : x₀ ^ (d - 1) * x₁ : … : x₁ ^ d]`. -/
def rationalNormalCurve (d : ℕ) : ℙ K (Fin 2 → K) → ℙ K (Fin (d + 1) → K) :=
  Projectivization.lift
    (fun v ↦ mk K (rationalNormalMonomials d v.val) (rationalNormalMonomials_ne_zero d v.property))
    (by
      rintro ⟨-, ha⟩ ⟨w, hw⟩ t rfl
      exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨t ^ d, (rationalNormalMonomials_smul d t w).symm⟩)

/-- Unfolding equation for `Projectivization.rationalNormalCurve`. -/
theorem rationalNormalCurve_def (d : ℕ) :
    rationalNormalCurve K d = Projectivization.lift
      (fun v ↦ mk K (rationalNormalMonomials d v.val)
        (rationalNormalMonomials_ne_zero d v.property))
      (by
        rintro ⟨-, ha⟩ ⟨w, hw⟩ t rfl
        exact (mk_eq_mk_iff' K _ _ _ _).mpr
          ⟨t ^ d, (rationalNormalMonomials_smul d t w).symm⟩) := by rfl

/-- Evaluation of `Projectivization.rationalNormalCurve` in homogeneous coordinates. -/
@[simp, grind =]
theorem rationalNormalCurve_mk (d : ℕ) (v : Fin 2 → K) (hv : v ≠ 0) :
    rationalNormalCurve K d (mk K v hv) =
      mk K (rationalNormalMonomials d v) (rationalNormalMonomials_ne_zero d hv) := by rfl

variable {K}

/-- On the standard affine chart point `[1 : t]` (`t : K`), `rationalNormalCurve K d` evaluates to
the projective class of the Vandermonde moment vector `TauCeti.vandermondeVec (d + 1) t`. -/
theorem rationalNormalCurve_mk_one (d : ℕ) (t : K) :
    rationalNormalCurve K d (mk K ![1, t] (by intro h; simpa using congrFun h 0)) =
      mk K (TauCeti.vandermondeVec (d + 1) t) (by intro h; simpa using congrFun h 0) := by
  rw [rationalNormalCurve_mk]; congr 1; exact rationalNormalMonomials_one_left d t

/-- `rationalNormalCurve K d` sends the point at infinity `[0 : 1]` to
`[0 : … : 0 : 1] = [Pi.single (Fin.last d) 1]`. -/
theorem rationalNormalCurve_mk_zero_one (d : ℕ) :
    rationalNormalCurve K d (mk K ![0, 1] (by intro h; simpa using congrFun h 1)) =
      mk K (Pi.single (Fin.last d) (1 : K)) (by simp) := by
  rw [rationalNormalCurve_mk]; congr 1; simp

/-- Compatibility of `Projectivization.rationalNormalCurve` with field extensions
`RingHom.mapProjective`. -/
theorem mapProjective_rationalNormalCurve {L : Type*} [Field L] (σ : K →+* L) (d : ℕ)
    (p : ℙ K (Fin 2 → K)) :
    σ.mapProjective (rationalNormalCurve K d p) = rationalNormalCurve L d (σ.mapProjective p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [rationalNormalCurve_mk, σ.mapProjective_mk, σ.mapProjective_mk, rationalNormalCurve_mk]
    congr 1; exact map_comp_rationalNormalMonomials σ d v

/-- For `1 ≤ d`, the rational normal curve map `rationalNormalCurve K d` is injective. -/
theorem rationalNormalCurve_injective {d : ℕ} (hd : 1 ≤ d) :
    Injective (rationalNormalCurve K d) := by
  intro p q hpq
  induction p using Projectivization.ind with | h v hv =>
  induction q using Projectivization.ind with | h w hw =>
  rw [rationalNormalCurve_mk, rationalNormalCurve_mk, mk_eq_mk_iff'] at hpq
  obtain ⟨a, ha⟩ := hpq
  have ha0 : a * w 0 ^ d = v 0 ^ d := by simpa using congrFun ha 0
  have ha_last : a * w 1 ^ d = v 1 ^ d := by simpa using congrFun ha (Fin.last d)
  have hd_ne : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd
  rcases ne_or_eq (v 0) 0 with hv0 | hv0
  · have hw0 : w 0 ≠ 0 := fun hw0 ↦
      pow_ne_zero d hv0 (by rw [← ha0, hw0, zero_pow hd_ne, mul_zero])
    have ha1 : a * (w 0 ^ (d - 1) * w 1) = v 0 ^ (d - 1) * v 1 := by
      simpa using congrFun ha ⟨1, by omega⟩
    refine (mk_eq_mk_iff' K v w hv hw).mpr ⟨v 0 / w 0, funext fun k ↦ ?_⟩
    fin_cases k
    · simp [div_mul_cancel₀ _ hw0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ (pow_ne_zero (d - 1) hv0)
      have hv0_pow : v 0 ^ (d - 1) * v 0 = a * (w 0 ^ (d - 1) * w 0) := by
        rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel hd, ha0]
      rw [← ha1]; field_simp; linear_combination w 1 * hv0_pow
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (funext fun k ↦ by fin_cases k <;> assumption)
    have ha_ne : a ≠ 0 := by rintro rfl; exact pow_ne_zero d hv1 (by simpa using ha_last.symm)
    have hw0 : w 0 = 0 :=
      (pow_eq_zero_iff'.mp <| mul_left_cancel₀ ha_ne <| by
        rw [ha0, hv0, zero_pow hd_ne, mul_zero]).1
    have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw (funext fun k ↦ by fin_cases k <;> assumption)
    refine (mk_eq_mk_iff' K v w hv hw).mpr ⟨v 1 / w 1, funext fun k ↦ ?_⟩
    fin_cases k
    · simp [hv0, hw0]
    · simp [div_mul_cancel₀ _ hw1]

end RationalNormalCurveMap

section BinaryVeroneseBridge

private def binaryDegreeExponentEquiv (d : ℕ) : {α : Fin 2 → ℕ // ∑ i, α i = d} ≃ Fin (d + 1) where
  toFun α :=
    ⟨α.val 1, Nat.lt_succ_of_le (by have h := α.property; rw [Fin.sum_univ_two] at h; omega)⟩
  invFun j := ⟨![d - j.val, j.val], by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)⟩
  left_inv α := by
    ext k; have h := α.property; rw [Fin.sum_univ_two] at h
    fin_cases k
    · simp; omega
    · simp
  right_inv j := by simp

/-- Canonical coordinate equivalence `Fin (TauCeti.veroneseDim 2 d) ≃ Fin (d + 1)` identifying
the binary degree-`d` multi-indices `α : Fin 2 → ℕ` (`α 0 + α 1 = d`) with `j = α 1 ∈ Fin (d + 1)`
via `j ↦ (d - j, j)`. -/
noncomputable def veroneseTwoEquiv (d : ℕ) : Fin (TauCeti.veroneseDim 2 d) ≃ Fin (d + 1) :=
  (TauCeti.veroneseExponentEquiv 2 d).trans (binaryDegreeExponentEquiv d)

/-- Forward evaluation of `Projectivization.veroneseTwoEquiv` extracts the second exponent. -/
@[simp, grind =]
theorem coe_veroneseTwoEquiv_apply (d : ℕ) (k : Fin (TauCeti.veroneseDim 2 d)) :
    ((veroneseTwoEquiv d k : Fin (d + 1)) : ℕ) = TauCeti.veroneseExponent 2 d k 1 := by
  simp [veroneseTwoEquiv, binaryDegreeExponentEquiv]

/-- Inverse evaluation of `Projectivization.veroneseTwoEquiv` sends `j` to `![d - j, j]`. -/
@[simp, grind =]
theorem veroneseExponent_veroneseTwoEquiv_symm (d : ℕ) (j : Fin (d + 1)) :
    TauCeti.veroneseExponent 2 d ((veroneseTwoEquiv d).symm j) = ![d - j.val, j.val] := by
  simp [veroneseTwoEquiv, binaryDegreeExponentEquiv]

/-- The number of degree-`d` monomials in `2` variables is `d + 1`. -/
@[simp]
theorem veroneseDim_two (d : ℕ) : TauCeti.veroneseDim 2 d = d + 1 := by
  simpa using Fintype.card_congr (veroneseTwoEquiv d)

/-- Reindexing the binary Veronese monomial vector along `(veroneseTwoEquiv d).symm` recovers
`rationalNormalMonomials d v`. -/
@[simp]
theorem veroneseMonomials_comp_veroneseTwoEquiv_symm {R : Type*} [CommSemiring R] (d : ℕ)
    (v : Fin 2 → R) :
    TauCeti.veroneseMonomials d v ∘ (veroneseTwoEquiv d).symm = rationalNormalMonomials d v := by
  ext j; simp [Fin.prod_univ_two]

/-- The binary Veronese map `Projectivization.veronese K d` on `ℙ K (Fin 2 → K)` differs from
`Projectivization.rationalNormalCurve K d` by the canonical coordinate permutation
`veroneseTwoEquiv d`. -/
theorem map_veronese_eq_rationalNormalCurve (K : Type*) [Field K] (d : ℕ)
    (p : ℙ K (Fin 2 → K)) :
    Projectivization.map
        (LinearEquiv.funCongrLeft K K (veroneseTwoEquiv d).symm).toLinearMap
        (LinearEquiv.funCongrLeft K K (veroneseTwoEquiv d).symm).injective
        (Projectivization.veronese K d p) =
      rationalNormalCurve K d p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [veronese_mk, map_mk, rationalNormalCurve_mk]
    congr 1; exact veroneseMonomials_comp_veroneseTwoEquiv_symm d v

end BinaryVeroneseBridge

/-! ### Part 2: Projective general position and homogeneous Vandermonde criterion -/

section GeneralPosition

variable {K ι : Type*} [Field K] {n : ℕ}

/-- A family of points `p : ι → ℙ K (Fin n → K)` is in **projective general position** if every
injective `n`-tuple `p ∘ e` (`e : Fin n → ι` injective) is projectively independent in
`ℙ K (Fin n → K)`. -/
def InCoordGeneralPosition (p : ι → ℙ K (Fin n → K)) : Prop :=
  ∀ e : Fin n → ι, Injective e → Independent (p ∘ e)

/-- Unfolding equation for `Projectivization.InCoordGeneralPosition`. -/
theorem inCoordGeneralPosition_def (p : ι → ℙ K (Fin n → K)) :
    InCoordGeneralPosition p = ∀ e : Fin n → ι, Injective e → Independent (p ∘ e) := by rfl

/-- A point family `p : ι → ℙ K (Fin n → K)` is in projective general position if and only if its
representative family `i ↦ (p i).rep` is in vector-space general position
(`TauCeti.InGeneralPosition`). -/
@[simp, grind =]
theorem inGeneralPosition_iff_rep {p : ι → ℙ K (Fin n → K)} :
    InCoordGeneralPosition p ↔ TauCeti.InGeneralPosition (fun i ↦ (p i).rep) := by
  rw [inCoordGeneralPosition_def, TauCeti.inGeneralPosition_def]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ independent_iff

/-- Every point family in `ℙ K (Fin 0 → K)` is in projective general position. -/
@[simp high]
theorem inCoordGeneralPosition_zero (p : ι → ℙ K (Fin 0 → K)) : InCoordGeneralPosition p := by
  rw [inGeneralPosition_iff_rep]; exact TauCeti.inGeneralPosition_zero _

/-- Precomposing a family in projective general position with an injective index map preserves
projective general position. -/
theorem InCoordGeneralPosition.comp_injective {κ : Type*} {p : ι → ℙ K (Fin n → K)}
    (hp : InCoordGeneralPosition p) {f : κ → ι} (hf : Injective f) :
    InCoordGeneralPosition (p ∘ f) := by
  rw [inGeneralPosition_iff_rep] at hp ⊢; exact hp.comp_injective f hf

/-- Projective general position is invariant under projective linear automorphisms induced by
`φ : (Fin n → K) ≃ₗ[K] (Fin n → K)`. -/
theorem inGeneralPosition_map_iff (φ : (Fin n → K) ≃ₗ[K] (Fin n → K))
    {p : ι → ℙ K (Fin n → K)} :
    InCoordGeneralPosition (fun i ↦ map φ.toLinearMap φ.injective (p i)) ↔
      InCoordGeneralPosition p := by
  have hsub : ∀ i, ∃ u : Kˣ,
      (u : K) • φ ((p i).rep) = (map φ.toLinearMap φ.injective (p i)).rep := fun i ↦ by
    have hmk : map φ.toLinearMap φ.injective (p i) =
        mk K (φ ((p i).rep)) (φ.map_ne_zero_iff.mpr (p i).rep_ne_zero) := by
      conv_lhs => rw [← (p i).mk_rep, map_mk]
      rfl
    simpa [hmk, Units.smul_def] using
      exists_smul_eq_mk_rep K (φ ((p i).rep)) (φ.map_ne_zero_iff.mpr (p i).rep_ne_zero)
  choose u hu using hsub
  rw [inGeneralPosition_iff_rep, inGeneralPosition_iff_rep]
  have hrep : (fun i ↦ (map φ.toLinearMap φ.injective (p i)).rep) =
      fun i ↦ (u i : K) • φ ((p i).rep) := funext fun i ↦ (hu i).symm
  rw [hrep, TauCeti.inGeneralPosition_smul_iff (fun i ↦ Units.ne_zero (u i)),
    TauCeti.InGeneralPosition.comp_linearEquiv φ]

end GeneralPosition

section VandermondeGeneralPosition

/-- Two nonzero binary vectors `u, w : Fin 2 → K` define the same point in `ℙ K (Fin 2 → K)` if
and only if their `2 × 2` determinant `u 1 * w 0 - w 1 * u 0` vanishes. -/
private lemma mk_eq_mk_fin_two_iff_sub_eq_zero {K : Type*} [Field K] {u w : Fin 2 → K}
    (hu : u ≠ 0) (hw : w ≠ 0) :
    mk K u hu = mk K w hw ↔ u 1 * w 0 - w 1 * u 0 = 0 := by
  rw [mk_eq_mk_iff']
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rintro ⟨a, rfl⟩; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have heq : u 1 * w 0 = w 1 * u 0 := sub_eq_zero.mp hsub
    rcases ne_or_eq (w 0) 0 with hw0 | hw0
    · refine ⟨u 0 / w 0, funext fun k ↦ ?_⟩
      fin_cases k
      · simp [div_mul_cancel₀ _ hw0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, mul_comm (u 0) (w 1), ← heq, mul_div_cancel_right₀ _ hw0]
    · have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw (funext fun k ↦ by fin_cases k <;> assumption)
      have hu0 : u 0 = 0 :=
        (mul_eq_zero.mp (by rw [← heq, hw0, mul_zero] : w 1 * u 0 = 0)).resolve_left hw1
      refine ⟨u 1 / w 1, funext fun k ↦ ?_⟩
      fin_cases k
      · simp [hw0, hu0]
      · simp [div_mul_cancel₀ _ hw1]

/-- Assembling `d + 1` rows of `rationalNormalMonomials d (u i)` yields the homogeneous
Vandermonde matrix `Matrix.projVandermonde (fun i ↦ u i 1) (fun i ↦ u i 0)`. -/
theorem matrix_of_rationalNormalMonomials {R : Type*} [CommRing R] (d : ℕ)
    (u : Fin (d + 1) → Fin 2 → R) :
    Matrix.of (fun i j ↦ rationalNormalMonomials d (u i) j) =
      Matrix.projVandermonde (fun i ↦ u i 1) (fun i ↦ u i 0) := by
  ext i j
  rw [Matrix.of_apply, rationalNormalMonomials_apply, Matrix.projVandermonde_apply, Fin.val_rev,
    Nat.succ_sub_succ_eq_sub, mul_comm]

/-- Homogeneous Vandermonde determinant identity for `rationalNormalMonomials`:
`det (u i 0 ^ (d - j) * u i 1 ^ j) = ∏_{i < j} (u j 1 * u i 0 - u i 1 * u j 0)`. -/
theorem det_matrix_of_rationalNormalMonomials {R : Type*} [CommRing R] (d : ℕ)
    (u : Fin (d + 1) → Fin 2 → R) :
    (Matrix.of fun i j ↦ rationalNormalMonomials d (u i) j).det =
      ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (u j 1 * u i 0 - u i 1 * u j 0) := by
  rw [matrix_of_rationalNormalMonomials, Matrix.det_projVandermonde]

variable {K ι : Type*} [Field K]

/-- Any `d + 1` pairwise distinct points on `ℙ K (Fin 2 → K)` map under
`rationalNormalCurve K d` to a projectively independent `(d + 1)`-tuple in
`ℙ K (Fin (d + 1) → K)`. -/
theorem independent_rationalNormalCurve_of_injective (d : ℕ)
    {q : Fin (d + 1) → ℙ K (Fin 2 → K)} (hq : Injective q) :
    Independent (rationalNormalCurve K d ∘ q) := by
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
    Matrix.of fun i j ↦ rationalNormalMonomials d (q i).rep j
  have hli : LinearIndependent K (fun i ↦ rationalNormalMonomials d (q i).rep) := by
    change LinearIndependent K A.row
    rw [Matrix.linearIndependent_row_iff, Matrix.nonsingular_iff_det_ne_zero,
      show A.det = _ from det_matrix_of_rationalNormalMonomials d (fun i ↦ (q i).rep)]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    intro hzero
    apply hq.ne (Finset.mem_Ioi.mp hj).ne
    rw [← (q i).mk_rep, ← (q j).mk_rep]
    exact ((mk_eq_mk_fin_two_iff_sub_eq_zero (q j).rep_ne_zero (q i).rep_ne_zero).mpr hzero).symm
  have heq : (rationalNormalCurve K d ∘ q) =
      fun i ↦ mk K (rationalNormalMonomials d (q i).rep)
        (rationalNormalMonomials_ne_zero d (q i).rep_ne_zero) := by
    ext i; simp only [Function.comp_apply]; conv_lhs => rw [← (q i).mk_rep, rationalNormalCurve_mk]
  rw [heq]; exact Independent.mk _ _ hli

/-- Unconditionally for all `d : ℕ`, a `(d + 1)`-tuple `q : Fin (d + 1) → ℙ K (Fin 2 → K)` maps to
a projectively independent tuple on `rationalNormalCurve K d` if and only if `q` is injective. -/
@[simp]
theorem independent_rationalNormalCurve_iff (d : ℕ) {q : Fin (d + 1) → ℙ K (Fin 2 → K)} :
    Independent (rationalNormalCurve K d ∘ q) ↔ Injective q :=
  ⟨fun hind ↦ (independent_iff.mp hind).injective.of_comp.of_comp,
    independent_rationalNormalCurve_of_injective d⟩

/-- **Homogeneous Vandermonde General Position**: for any degree `d : ℕ` and any injective point
family `q : ι → ℙ K (Fin 2 → K)`, the composite family `rationalNormalCurve K d ∘ q` is in
projective general position in `ℙ K (Fin (d + 1) → K)`. -/
theorem inGeneralPosition_rationalNormalCurve_comp (d : ℕ) {q : ι → ℙ K (Fin 2 → K)}
    (hq : Injective q) :
    InCoordGeneralPosition (rationalNormalCurve K d ∘ q) :=
  fun _ he ↦ independent_rationalNormalCurve_of_injective d (hq.comp he)

/-- When `1 ≤ d` and `ι` has at least `d + 1` elements (`Nonempty (Fin (d + 1) ↪ ι)`), the
composite family `rationalNormalCurve K d ∘ q` is in projective general position if and only if
`q` is injective. -/
theorem inGeneralPosition_rationalNormalCurve_comp_iff {d : ℕ} (hd : 1 ≤ d)
    (hι : Nonempty (Fin (d + 1) ↪ ι)) {q : ι → ℙ K (Fin 2 → K)} :
    InCoordGeneralPosition (rationalNormalCurve K d ∘ q) ↔ Injective q := by
  refine ⟨fun hgp ↦ ?_, inGeneralPosition_rationalNormalCurve_comp d⟩
  obtain ⟨e⟩ := hι
  have hinj_rep : Injective (fun i ↦ ((rationalNormalCurve K d ∘ q) i).rep) :=
    (inGeneralPosition_iff_rep.mp hgp).injective (by omega) ⟨e, e.injective⟩
  exact Injective.of_comp (f := rationalNormalCurve K d)
    (fun _ _ hij ↦ hinj_rep (congrArg Projectivization.rep hij))

/-- Finite-index specialization of `inGeneralPosition_rationalNormalCurve_comp_iff` when `1 ≤ d`
and `d + 1 ≤ Fintype.card ι`. -/
theorem inGeneralPosition_rationalNormalCurve_comp_iff_of_card_le [Fintype ι] {d : ℕ}
    (hd : 1 ≤ d) (hcard : d + 1 ≤ Fintype.card ι) {q : ι → ℙ K (Fin 2 → K)} :
    InCoordGeneralPosition (rationalNormalCurve K d ∘ q) ↔ Injective q :=
  inGeneralPosition_rationalNormalCurve_comp_iff hd
    ⟨(Fin.castLEEmb hcard).trans (Fintype.equivFin ι).symm.toEmbedding⟩

end VandermondeGeneralPosition

/-! ### Part 3: Nondegeneracy, subspace intersection bounds, and secant disjointness -/

section GeometricConsequences

private lemma exists_fin_embedding_ext_of_infinite {β : Type*} [Infinite β] {m n : ℕ}
    (hmn : m ≤ n) (f : Fin m ↪ β) :
    ∃ g : Fin n ↪ β, ∀ i : Fin m, g (Fin.castLE hmn i) = f i := by
  classical
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    exact ⟨f, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · obtain ⟨g₀, hg₀⟩ := ih hle
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (Finset.univ.map g₀)
      refine ⟨⟨Fin.snoc (α := fun _ ↦ β) g₀ x, ?_⟩, fun i ↦ ?_⟩
      · intro a b hab
        induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        · rfl
        · exact absurd (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hab.symm⟩) hx
        · exact absurd (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hab⟩) hx
        · exact congrArg Fin.castSucc (g₀.injective hab)
      · exact (Fin.snoc_castSucc (α := fun _ ↦ β) x (⇑g₀) (Fin.castLE hle i)).trans (hg₀ i)
    · exact ⟨f, fun _ ↦ rfl⟩

variable {K : Type*} [Field K]

private lemma infinite_projectivization_fin_two (F : Type*) [Field F] [Infinite F] :
    Infinite (ℙ F (Fin 2 → F)) := by
  let chart : F → ℙ F (Fin 2 → F) :=
    fun t ↦ mk F ![1, t] (by intro h; simpa using congrFun h 0)
  refine Infinite.of_injective chart fun t₁ t₂ ht ↦ ?_
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F ![1, t₁] ![1, t₂] _ _).mp ht
  have ha0 : a = 1 := by simpa using congrFun ha 0
  simpa [ha0] using (congrFun ha 1).symm

/-- Over an arbitrary field `K` (finite or infinite), any `m ≤ d + 1` pairwise distinct points on
`Set.range (rationalNormalCurve K d)` have `K`-linearly independent representatives in
`Fin (d + 1) → K`. -/
theorem linearIndependent_rep_of_injOn_range_rationalNormalCurve {d m : ℕ} (hm : m ≤ d + 1)
    {p : Fin m → ℙ K (Fin (d + 1) → K)}
    (hp_mem : ∀ s, p s ∈ Set.range (rationalNormalCurve K d)) (hp_inj : Injective p) :
    LinearIndependent K (fun s ↦ (p s).rep) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · exact linearIndependent_empty_type
    · exact linearIndependent_unique_iff.mpr (p default).rep_ne_zero
  · choose q hq using hp_mem
    have hq_inj : Injective q := fun s t hst ↦ hp_inj (by rw [← hq s, ← hq t, hst])
    let σ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    have : Infinite (ℙ (AlgebraicClosure K) (Fin 2 → AlgebraicClosure K)) :=
      infinite_projectivization_fin_two (AlgebraicClosure K)
    let f₀ : Fin m ↪ ℙ (AlgebraicClosure K) (Fin 2 → AlgebraicClosure K) :=
      ⟨σ.mapProjective ∘ q, σ.mapProjective_injective.comp hq_inj⟩
    obtain ⟨g, hg⟩ := exists_fin_embedding_ext_of_infinite hm f₀
    have hind_F : Independent (rationalNormalCurve (AlgebraicClosure K) d ∘ g) :=
      independent_rationalNormalCurve_of_injective d g.injective
    have hind_sub : Independent
        (fun s : Fin m ↦ rationalNormalCurve (AlgebraicClosure K) d (f₀ s)) := by
      rw [independent_iff] at hind_F ⊢
      convert hind_F.comp (Fin.castLE hm) (Fin.castLE_injective hm) using 1
      ext s; simp [Function.comp_apply, hg s]
    have hli_F : LinearIndependent (AlgebraicClosure K)
        (fun s : Fin m ↦ fun j : Fin (d + 1) ↦ σ ((p s).rep j)) := by
      rw [independent_iff] at hind_sub
      have hunit : ∀ s : Fin m, ∃ u : (AlgebraicClosure K)ˣ,
          (u : AlgebraicClosure K) • (fun j ↦ σ ((p s).rep j)) =
            (rationalNormalCurve (AlgebraicClosure K) d (f₀ s)).rep := fun s ↦ by
        have hne_s : (σ ∘ (p s).rep) ≠ 0 := fun h ↦
          (p s).rep_ne_zero (funext fun j ↦ σ.injective (by simpa using congrFun h j))
        have hp_eq : rationalNormalCurve (AlgebraicClosure K) d (f₀ s) =
            σ.mapProjective (p s) := by
          simp only [f₀, Function.Embedding.coeFn_mk, Function.comp_apply,
            ← mapProjective_rationalNormalCurve, hq s]
        have hmk : σ.mapProjective (p s) = mk (AlgebraicClosure K) (σ ∘ (p s).rep) hne_s := by
          conv_lhs => rw [← (p s).mk_rep, σ.mapProjective_mk]
        simpa [hp_eq, hmk, Units.smul_def, Function.comp_def] using
          exists_smul_eq_mk_rep (AlgebraicClosure K) (σ ∘ (p s).rep) hne_s
      choose u hu using hunit
      convert hind_sub.units_smul u⁻¹ using 1
      ext s j; simp [← hu s, Units.smul_def]
    let φ : (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1) → AlgebraicClosure K) :=
      LinearMap.pi fun j ↦ (Algebra.linearMap K (AlgebraicClosure K)).comp (LinearMap.proj j)
    exact (hli_F.restrict_scalars' K).of_comp φ

/-- **Projective Nondegeneracy**: whenever `ℙ K (Fin 2 → K)` contains at least `d + 1` points
(`Nonempty (Fin (d + 1) ↪ ℙ K (Fin 2 → K))`), the rational normal curve
`Set.range (rationalNormalCurve K d)` spans the ambient projective space `ℙ K (Fin (d + 1) → K)`. -/
theorem span_range_rationalNormalCurve_eq_top {d : ℕ}
    (hcard : Nonempty (Fin (d + 1) ↪ ℙ K (Fin 2 → K))) :
    Subspace.span (Set.range (rationalNormalCurve K d)) = ⊤ := by
  obtain ⟨e⟩ := hcard
  have hgp : TauCeti.InGeneralPosition (fun p ↦ (rationalNormalCurve K d p).rep) :=
    inGeneralPosition_iff_rep.mp (inGeneralPosition_rationalNormalCurve_comp d injective_id)
  have hspan_top :
      Submodule.span K (Set.range fun j : Fin (d + 1) ↦ (rationalNormalCurve K d (e j)).rep) = ⊤ :=
    hgp.span_range_comp_eq_top e.injective
  apply Subspace.submodule.injective
  rw [Subspace.submodule.map_top, Subspace.submodule_span, eq_top_iff, ← hspan_top,
    Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hmem : rationalNormalCurve K d (e j) ∈ Set.range (rationalNormalCurve K d) := ⟨e j, rfl⟩
  refine le_biSup Projectivization.submodule hmem ?_
  rw [(rationalNormalCurve K d (e j)).submodule_eq]
  exact Submodule.mem_span_singleton_self _

/-- Over any infinite field `K`, the rational normal curve `Set.range (rationalNormalCurve K d)`
spans `ℙ K (Fin (d + 1) → K)` for every `d : ℕ`. -/
theorem span_range_rationalNormalCurve_eq_top_of_infinite [Infinite K] (d : ℕ) :
    Subspace.span (Set.range (rationalNormalCurve K d)) = ⊤ := by
  have : Infinite (ℙ K (Fin 2 → K)) := infinite_projectivization_fin_two K
  exact span_range_rationalNormalCurve_eq_top
    ⟨⟨Infinite.natEmbedding (ℙ K (Fin 2 → K)) ∘ Fin.val,
      (Infinite.natEmbedding _).injective.comp Fin.val_injective⟩⟩

/-- Over a finite field `K` with `d ≤ Fintype.card K`, `Set.range (rationalNormalCurve K d)` spans
`ℙ K (Fin (d + 1) → K)`. -/
theorem span_range_rationalNormalCurve_eq_top_of_le_card [Fintype K] {d : ℕ}
    (hd : d ≤ Fintype.card K) :
    Subspace.span (Set.range (rationalNormalCurve K d)) = ⊤ := by
  classical
  have : Fintype (ℙ K (Fin 2 → K)) := Fintype.ofFinite (ℙ K (Fin 2 → K))
  have hP1 : Fintype.card (ℙ K (Fin 2 → K)) = Fintype.card K + 1 := by
    simpa [Nat.card_eq_fintype_card] using
      card_of_finrank_two K (Fin 2 → K) (Module.finrank_fin_fun K)
  exact span_range_rationalNormalCurve_eq_top
    ⟨(Fin.castLEEmb (by omega : d + 1 ≤ Fintype.card (ℙ K (Fin 2 → K)))).trans
      (Fintype.equivFin (ℙ K (Fin 2 → K))).symm.toEmbedding⟩

/-- Over any field `K`, for any proper projective subspace
`Λ : Subspace K (Fin (d + 1) → K)` (`Λ ≠ ⊤`), the extended cardinality of the intersection
`Set.range (rationalNormalCurve K d) ∩ Λ` is at most `Module.finrank K Λ.submodule`. -/
theorem encard_inter_range_rationalNormalCurve_le_finrank (d : ℕ)
    {Λ : Subspace K (Fin (d + 1) → K)} (hΛ : Λ ≠ ⊤) :
    (Set.range (rationalNormalCurve K d) ∩ (Λ : Set (ℙ K (Fin (d + 1) → K)))).encard ≤
      (Module.finrank K Λ.submodule : ℕ∞) := by
  set r := Module.finrank K Λ.submodule
  have hΛ_sub : Λ.submodule ≠ ⊤ := fun htop ↦
    hΛ (Subspace.submodule.injective (by simpa using htop))
  have hr_lt : r < d + 1 := by simpa [r, Module.finrank_fin_fun] using Submodule.finrank_lt hΛ_sub
  by_contra! hgt
  have hge : ((r + 1 : ℕ) : ℕ∞) ≤
      (Set.range (rationalNormalCurve K d) ∩ (Λ : Set (ℙ K (Fin (d + 1) → K)))).encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hgt
  obtain ⟨f, hf_mem, hf_inj⟩ := (Set.le_encard_iff_exists_fin_injective _ (r + 1)).mp hge
  have hli : LinearIndependent K (fun s : Fin (r + 1) ↦ (f s).rep) :=
    linearIndependent_rep_of_injOn_range_rationalNormalCurve (Nat.succ_le_of_lt hr_lt)
      (fun s ↦ (hf_mem s).1) hf_inj
  have hrep_mem : ∀ s : Fin (r + 1), (f s).rep ∈ Λ.submodule := fun s ↦ by
    have hfΛ : f s ∈ Λ := (hf_mem s).2
    rw [← (f s).mk_rep] at hfΛ
    exact (Subspace.mem_submodule_iff Λ (f s).rep_ne_zero).mpr hfΛ
  have hv_li :
      LinearIndependent K (fun s : Fin (r + 1) ↦ (⟨(f s).rep, hrep_mem s⟩ : Λ.submodule)) :=
    hli.of_comp Λ.submodule.subtype
  have hcard_le := hv_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard_le; omega

/-- Over any field `K`, every proper projective subspace `Λ ≠ ⊤` of `ℙ K (Fin (d + 1) → K)` meets
`Set.range (rationalNormalCurve K d)` in a finite set. -/
theorem finite_inter_range_rationalNormalCurve (d : ℕ)
    {Λ : Subspace K (Fin (d + 1) → K)} (hΛ : Λ ≠ ⊤) :
    (Set.range (rationalNormalCurve K d) ∩ (Λ : Set (ℙ K (Fin (d + 1) → K)))).Finite :=
  Set.finite_of_encard_le_coe (encard_inter_range_rationalNormalCurve_le_finrank d hΛ)

/-- **Proper-Subspace Intersection Bound**: over any field `K`, every proper projective subspace
`Λ ≠ ⊤` of `ℙ K (Fin (d + 1) → K)` meets `Set.range (rationalNormalCurve K d)` in at most
`Module.finrank K Λ.submodule` points (`Λ.submodule` is finite free over `K`, and the intersection
is finite by `finite_inter_range_rationalNormalCurve`). -/
theorem ncard_inter_range_rationalNormalCurve_le_finrank (d : ℕ)
    {Λ : Subspace K (Fin (d + 1) → K)} (hΛ : Λ ≠ ⊤) :
    (Set.range (rationalNormalCurve K d) ∩ (Λ : Set (ℙ K (Fin (d + 1) → K)))).ncard ≤
      Module.finrank K Λ.submodule :=
  (Set.encard_le_coe_iff_finite_ncard_le.mp
    (encard_inter_range_rationalNormalCurve_le_finrank d hΛ)).2

/-- **Hyperplane / Proper-Subspace Degree Bound**: over any field `K`, every proper projective
subspace `Λ ≠ ⊤` (in particular every hyperplane) meets `Set.range (rationalNormalCurve K d)` in at
most `d` points. -/
theorem ncard_inter_range_rationalNormalCurve_le (d : ℕ)
    {Λ : Subspace K (Fin (d + 1) → K)} (hΛ : Λ ≠ ⊤) :
    (Set.range (rationalNormalCurve K d) ∩ (Λ : Set (ℙ K (Fin (d + 1) → K)))).ncard ≤ d := by
  have hΛ_sub : Λ.submodule ≠ ⊤ := fun htop ↦
    hΛ (Subspace.submodule.injective (by simpa using htop))
  have hlt : Module.finrank K Λ.submodule < d + 1 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hΛ_sub
  exact (ncard_inter_range_rationalNormalCurve_le_finrank d hΛ).trans (Nat.le_of_lt_succ hlt)

/-- **Secant-Chord Disjointness on `C_d`**: for `3 ≤ d` and any four pairwise distinct points
`p₁, p₂, p₃, p₄ ∈ Set.range (rationalNormalCurve K d)`, the secant lines `joinLine p₁ p₂` and
`joinLine p₃ p₄` are disjoint. -/
theorem disjoint_joinLine_of_mem_range_rationalNormalCurve {d : ℕ} (hd : 3 ≤ d)
    {p₁ p₂ p₃ p₄ : ℙ K (Fin (d + 1) → K)}
    (hp₁ : p₁ ∈ Set.range (rationalNormalCurve K d))
    (hp₂ : p₂ ∈ Set.range (rationalNormalCurve K d))
    (hp₃ : p₃ ∈ Set.range (rationalNormalCurve K d))
    (hp₄ : p₄ ∈ Set.range (rationalNormalCurve K d))
    (hdist :
      Pairwise ((· ≠ ·) on (![p₁, p₂, p₃, p₄] : Fin 4 → ℙ K (Fin (d + 1) → K)))) :
    Disjoint (joinLine p₁ p₂ : Set (ℙ K (Fin (d + 1) → K)))
      (joinLine p₃ p₄ : Set (ℙ K (Fin (d + 1) → K))) := by
  let p : Fin 4 → ℙ K (Fin (d + 1) → K) := ![p₁, p₂, p₃, p₄]
  have hp_mem : ∀ s : Fin 4, p s ∈ Set.range (rationalNormalCurve K d) := fun s ↦ by
    fin_cases s <;> assumption
  have hp_inj : Injective p := fun i j hij ↦ by_contra fun hne ↦ hdist hne hij
  have hli : LinearIndependent K (fun s : Fin 4 ↦ (p s).rep) :=
    linearIndependent_rep_of_injOn_range_rationalNormalCurve (by omega) hp_mem hp_inj
  rw [Set.disjoint_left]
  intro r hr12 hr34
  rw [SetLike.mem_coe, mem_joinLine_iff_exists_smul_add] at hr12 hr34
  obtain ⟨a₁, a₂, ha12⟩ := hr12
  obtain ⟨a₃, a₄, ha34⟩ := hr34
  have hsum : ∑ s : Fin 4, (![a₁, a₂, -a₃, -a₄] s) • (p s).rep = 0 := by
    rw [Fin.sum_univ_four]
    change a₁ • p₁.rep + a₂ • p₂.rep + (-a₃) • p₃.rep + (-a₄) • p₄.rep = 0
    rw [ha12, neg_smul, neg_smul, add_assoc r.rep, ← neg_add, ha34, add_neg_cancel]
  have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![a₁, a₂, -a₃, -a₄] hsum
  have ha₁0 : a₁ = 0 := hcoeff 0
  have ha₂0 : a₂ = 0 := hcoeff 1
  rw [ha₁0, ha₂0, zero_smul, zero_smul, add_zero] at ha12
  exact r.rep_ne_zero ha12.symm

/-- Parameterized form of `disjoint_joinLine_of_mem_range_rationalNormalCurve`: for `3 ≤ d` and
four pairwise distinct parameter points `q₁, q₂, q₃, q₄ ∈ ℙ K (Fin 2 → K)`, the secant lines
`joinLine (rationalNormalCurve K d q₁) (rationalNormalCurve K d q₂)` and
`joinLine (rationalNormalCurve K d q₃) (rationalNormalCurve K d q₄)` are disjoint. -/
theorem disjoint_joinLine_rationalNormalCurve {d : ℕ} (hd : 3 ≤ d)
    {q₁ q₂ q₃ q₄ : ℙ K (Fin 2 → K)}
    (hq : Pairwise ((· ≠ ·) on (![q₁, q₂, q₃, q₄] : Fin 4 → ℙ K (Fin 2 → K)))) :
    Disjoint
      (joinLine (rationalNormalCurve K d q₁) (rationalNormalCurve K d q₂) :
        Set (ℙ K (Fin (d + 1) → K)))
      (joinLine (rationalNormalCurve K d q₃) (rationalNormalCurve K d q₄) :
        Set (ℙ K (Fin (d + 1) → K))) := by
  have hinj : Injective (rationalNormalCurve K d) := rationalNormalCurve_injective (by omega)
  have hdist : Pairwise ((· ≠ ·) on
      (![rationalNormalCurve K d q₁, rationalNormalCurve K d q₂,
        rationalNormalCurve K d q₃, rationalNormalCurve K d q₄] :
        Fin 4 → ℙ K (Fin (d + 1) → K))) := by
    intro i j hij
    have hne_q := hq hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, hinj.ne_iff]
  exact disjoint_joinLine_of_mem_range_rationalNormalCurve hd
    ⟨q₁, rfl⟩ ⟨q₂, rfl⟩ ⟨q₃, rfl⟩ ⟨q₄, rfl⟩ hdist

/-- **Injective Linear Projection of the Rational Normal Curve**: for any `K`-linear map
`G : (Fin (d + 1) → K) →ₗ[K] W` (`[Nonempty (ℙ K W)]`) whose projective center
`(LinearMap.ker G).projectivization` is disjoint from
`secantSet (Set.range (rationalNormalCurve K d))`, `linearProjection G` maps
`Set.range (rationalNormalCurve K d)` into `linearProjectionDomain G` and restricts injectively to
`Set.range (rationalNormalCurve K d)`. -/
theorem injOn_linearProjection_range_rationalNormalCurve {W : Type*} [AddCommGroup W]
    [Module K W] [Nonempty (ℙ K W)] {d : ℕ} (G : (Fin (d + 1) → K) →ₗ[K] W)
    (hdisj : Disjoint (secantSet (Set.range (rationalNormalCurve K d)))
      ((LinearMap.ker G).projectivization : Set (ℙ K (Fin (d + 1) → K)))) :
    Set.InjOn (linearProjection G) (Set.range (rationalNormalCurve K d)) := by
  have hsub : Set.range (rationalNormalCurve K d) ⊆ linearProjectionDomain G := fun p hp ↦ by
    have hp_not_ker : p ∉ ((LinearMap.ker G).projectivization : Set (ℙ K (Fin (d + 1) → K))) :=
      Set.disjoint_left.mp hdisj (subset_secantSet _ hp)
    rw [mem_linearProjectionDomain_iff]
    intro hG0
    apply hp_not_ker
    rw [SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le, p.submodule_eq,
      Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact hG0
  exact (injOn_linearProjection_iff_disjoint_secantSet hsub).mpr hdisj

end GeometricConsequences

/-! ### Part 4: Concrete non-vacuity and separation witnesses in `ℙ ℚ (Fin 3 → ℚ)` -/

section RationalWitnesses

/-- Concrete positive witness in `ℙ ℚ (Fin 3 → ℚ)`: five distinct points along the rational normal
conic `rationalNormalCurve ℚ 2` form an injective `5`-point family in projective general position.
-/
theorem exists_inGeneralPosition_rat :
    ∃ p : Fin 5 → ℙ ℚ (Fin 3 → ℚ), Injective p ∧ InCoordGeneralPosition p := by
  let q : Fin 5 → ℙ ℚ (Fin 2 → ℚ) :=
    fun i ↦ mk ℚ ![1, (i : ℚ)] (by intro h; simpa using congrFun h 0)
  have hq : Injective q := fun i j hij ↦ by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℚ ![1, (i : ℚ)] ![1, (j : ℚ)] _ _).mp hij
    have ha0 : a = 1 := by simpa using congrFun ha 0
    exact Fin.ext (Nat.cast_injective (by simpa [ha0] using (congrFun ha 1).symm : (i : ℚ) = j))
  exact ⟨rationalNormalCurve ℚ 2 ∘ q, (rationalNormalCurve_injective (by decide)).comp hq,
    inGeneralPosition_rationalNormalCurve_comp 2 hq⟩

/-- Concrete negative witness in `ℙ ℚ (Fin 3 → ℚ)`: the four distinct points
`[1 : 0 : 0]`, `[0 : 1 : 0]`, `[1 : 1 : 0]`, `[0 : 0 : 1]` span `ℙ ℚ (Fin 3 → ℚ)`, yet fail to be
in projective general position because the first three are collinear in `z = 0`. -/
theorem exists_not_inGeneralPosition_rat :
    ∃ p : Fin 4 → ℙ ℚ (Fin 3 → ℚ),
      Injective p ∧ Subspace.span (Set.range p) = ⊤ ∧ ¬ InCoordGeneralPosition p := by
  let u : Fin 4 → Fin 3 → ℚ := fun i ↦
    match i with | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![1, 1, 0] | 3 => ![0, 0, 1]
  have hu : ∀ i, u i ≠ 0 := fun i h ↦ by
    fin_cases i
    · simpa [u] using congrFun h 0
    · simpa [u] using congrFun h 1
    · simpa [u] using congrFun h 0
    · simpa [u] using congrFun h 2
  let p : Fin 4 → ℙ ℚ (Fin 3 → ℚ) := fun i ↦ mk ℚ (u i) (hu i)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℚ (u i) (u j) (hu i) (hu j)).mp hij
    have h0 := congrFun ha 0; have h1 := congrFun ha 1; have h2 := congrFun ha 2
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp only [u, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one] at h0 h1 h2
      linarith
  · apply Subspace.submodule.injective
    rw [Subspace.submodule.map_top, Subspace.submodule_span, eq_top_iff]
    intro v _
    have hv_eq : v = v 0 • u 0 + v 1 • u 1 + v 2 • u 3 := by ext k; fin_cases k <;> simp [u]
    rw [hv_eq]
    have hmem (i : Fin 4) (c : ℚ) : c • u i ∈ ⨆ q ∈ Set.range p, q.submodule := by
      have hi : p i ∈ Set.range p := ⟨i, rfl⟩
      refine le_biSup Projectivization.submodule hi ?_
      rw [show p i = mk ℚ (u i) (hu i) from rfl, submodule_mk]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (u i))
    exact add_mem (add_mem (hmem 0 (v 0)) (hmem 1 (v 1))) (hmem 3 (v 2))
  · intro hgp
    have hind := independent_iff.mp (hgp Fin.castSucc (Fin.castSucc_injective 3))
    let W := LinearMap.ker (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
    have hmem : ∀ j : Fin 3, ((p ∘ Fin.castSucc) j).rep ∈ W := fun j ↦ by
      obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℚ (u j.castSucc) (hu j.castSucc)
      change (mk ℚ (u j.castSucc) (hu j.castSucc)).rep 2 = 0
      rw [← hc]
      fin_cases j <;> simp [u]
    have hW_ne : W ≠ ⊤ := by
      rw [Ne, LinearMap.ker_eq_top]
      intro h0; have := DFunLike.congr_fun h0 ![0, 0, 1]; norm_num at this
    have hW_lt : Module.finrank ℚ W < 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hW_ne
    have hw_li : LinearIndependent ℚ
        (fun j : Fin 3 ↦ (⟨((p ∘ Fin.castSucc) j).rep, hmem j⟩ : W)) :=
      hind.of_comp W.subtype
    have hle := hw_li.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega

end RationalWitnesses

end Projectivization

/-! ### Part 5: `2 × d` Hankel determinantal quadrics and the twisted cubic -/

namespace MvPolynomial

/-- The `(i, j)`-th `2 × 2` minor `X_i X_{j+1} - X_{i+1} X_j` (`i, j : Fin d`) of the `2 × d`
Hankel (catalecticant) matrix
`((X_0, X_1, …, X_{d-1}), (X_1, X_2, …, X_d))` in `MvPolynomial (Fin (d + 1)) R`. -/
noncomputable def hankelQuadric (R : Type*) [CommRing R] (d : ℕ) (i j : Fin d) :
    MvPolynomial (Fin (d + 1)) R :=
  X i.castSucc * X j.succ - X i.succ * X j.castSucc

/-- Unfolding equation for `MvPolynomial.hankelQuadric`. -/
theorem hankelQuadric_def (R : Type*) [CommRing R] (d : ℕ) (i j : Fin d) :
    hankelQuadric R d i j = X i.castSucc * X j.succ - X i.succ * X j.castSucc := by rfl

/-- Evaluating `hankelQuadric R d i j` at `z : Fin (d + 1) → R` computes the `2 × 2` Hankel minor
`z i * z (j + 1) - z (i + 1) * z j`. -/
@[simp, grind =]
theorem eval_hankelQuadric {R : Type*} [CommRing R] {d : ℕ} (i j : Fin d)
    (z : Fin (d + 1) → R) :
    eval z (hankelQuadric R d i j) = z i.castSucc * z j.succ - z i.succ * z j.castSucc := by
  simp [hankelQuadric]

/-- Every Hankel quadratic binomial `hankelQuadric R d i j` is homogeneous of degree `2`. -/
theorem isHomogeneous_hankelQuadric (R : Type*) [CommRing R] (d : ℕ) (i j : Fin d) :
    (hankelQuadric R d i j).IsHomogeneous 2 :=
  ((isHomogeneous_X R i.castSucc).mul (isHomogeneous_X R j.succ)).sub
    ((isHomogeneous_X R i.succ).mul (isHomogeneous_X R j.castSucc))

/-- Swapping `i` and `j` negates `hankelQuadric R d i j`. -/
theorem hankelQuadric_swap (R : Type*) [CommRing R] (d : ℕ) (i j : Fin d) :
    hankelQuadric R d j i = -hankelQuadric R d i j := by
  rw [hankelQuadric_def, hankelQuadric_def]; ring

/-- Diagonal Hankel minors `hankelQuadric R d i i` vanish identically. -/
@[simp]
theorem hankelQuadric_self (R : Type*) [CommRing R] (d : ℕ) (i : Fin d) :
    hankelQuadric R d i i = 0 := by rw [hankelQuadric_def]; ring

end MvPolynomial

namespace Projectivization

/-- Every Hankel quadric vanishes on `rationalNormalMonomials d v`. -/
@[simp high]
theorem eval_rationalNormalMonomials_hankelQuadric {R : Type*} [CommRing R] {d : ℕ}
    (i j : Fin d) (v : Fin 2 → R) :
    eval (rationalNormalMonomials d v) (hankelQuadric R d i j) = 0 := by
  simp only [eval_hankelQuadric, rationalNormalMonomials_apply, Fin.val_castSucc, Fin.val_succ]
  have hexp0 : (d - i.val) + (d - (j.val + 1)) = (d - (i.val + 1)) + (d - j.val) := by omega
  have hexp1 : i.val + (j.val + 1) = (i.val + 1) + j.val := by omega
  calc
    v 0 ^ (d - i.val) * v 1 ^ i.val * (v 0 ^ (d - (j.val + 1)) * v 1 ^ (j.val + 1)) -
        v 0 ^ (d - (i.val + 1)) * v 1 ^ (i.val + 1) * (v 0 ^ (d - j.val) * v 1 ^ j.val)
      = v 0 ^ ((d - i.val) + (d - (j.val + 1))) * v 1 ^ (i.val + (j.val + 1)) -
          v 0 ^ ((d - (i.val + 1)) + (d - j.val)) * v 1 ^ ((i.val + 1) + j.val) := by
        simp only [pow_add]; ring
    _ = 0 := by rw [hexp0, hexp1, sub_self]

/-- **Hankel Determinantal Quadric Characterization of the Rational Normal Curve**: over any field
`K` and every degree `d ≥ 1`, the rational normal curve `Set.range (rationalNormalCurve K d)` in
`ℙ K (Fin (d + 1) → K)` equals the projective zero locus of the `2 × 2` minors
`hankelQuadric K d p.1 p.2` (`p : Fin d × Fin d`) of the `2 × d` Hankel matrix. -/
theorem range_rationalNormalCurve_eq_zeroLocus_hankelQuadric (K : Type*) [Field K] {d : ℕ}
    (hd : 1 ≤ d) :
    Set.range (rationalNormalCurve K d) =
      zeroLocus (fun p : Fin d × Fin d ↦ hankelQuadric K d p.1 p.2) := by
  have hhom : ∀ p : Fin d × Fin d, (hankelQuadric K d p.1 p.2).IsHomogeneous 2 :=
    fun p ↦ isHomogeneous_hankelQuadric K d p.1 p.2
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    induction q using Projectivization.ind with
    | h v hv =>
      rw [rationalNormalCurve_mk, mk_mem_zeroLocus_iff hhom]
      exact fun p ↦ eval_rationalNormalMonomials_hankelQuadric p.1 p.2 v
  · intro L hL
    induction L using Projectivization.ind with
    | h z hz =>
      rw [mk_mem_zeroLocus_iff hhom] at hL
      have hminor : ∀ i j : Fin d, z i.castSucc * z j.succ - z i.succ * z j.castSucc = 0 :=
        fun i j ↦ by simpa only [eval_hankelQuadric] using hL (i, j)
      rcases ne_or_eq (z 0) 0 with hz0 | hz0
      · set t : K := z ⟨1, by omega⟩ / z 0
        have hgeom : ∀ r : ℕ, (hr : r ≤ d) → z ⟨r, Nat.lt_succ_of_le hr⟩ = z 0 * t ^ r := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hr
            have hstep : z 0 * z ⟨r + 1, Nat.lt_succ_of_le hr⟩ =
                z ⟨1, by omega⟩ * z ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ :=
              sub_eq_zero.mp (hminor ⟨0, by omega⟩ ⟨r, hr⟩)
            rw [ih (Nat.le_of_lt hr), (mul_div_cancel₀ _ hz0 : z 0 * t = z ⟨1, by omega⟩).symm]
              at hstep
            exact mul_left_cancel₀ hz0 (by rw [hstep, pow_succ]; ring)
        refine ⟨mk K ![1, t] (by intro h; simpa using congrFun h 0), ?_⟩
        rw [rationalNormalCurve_mk_one]
        refine (mk_eq_mk_iff' K _ z _ hz).mpr ⟨(z 0)⁻¹, funext fun j ↦ ?_⟩
        have hj := hgeom j.val (Nat.le_of_lt_succ j.isLt)
        simp only [Pi.smul_apply, smul_eq_mul, Fin.eta, TauCeti.vandermondeVec_apply] at hj ⊢
        rw [hj, inv_mul_cancel_left₀ hz0]
      · have hzero_lt : ∀ r : ℕ, (hr : r < d) → z ⟨r, Nat.lt_succ_of_le hr.le⟩ = 0 := by
          intro r
          induction r with
          | zero => intro _; exact hz0
          | succ s ih =>
            intro hs
            have hs_prev : s < d := Nat.lt_of_succ_lt hs
            have hrel := sub_eq_zero.mp (hminor ⟨s, hs_prev⟩ ⟨s + 1, hs⟩)
            simp only [Fin.castSucc_mk, Fin.succ_mk, ih hs_prev, zero_mul] at hrel
            exact (pow_eq_zero_iff'.mp (by linear_combination -hrel :
              z ⟨s + 1, Nat.lt_succ_of_le hs.le⟩ ^ 2 = 0)).1
        have hzd : z (Fin.last d) ≠ 0 := fun hzd0 ↦
          hz <| funext fun j ↦ (eq_or_lt_of_le (Fin.le_last j)).elim
            (fun h ↦ h ▸ hzd0) (fun hlt ↦ hzero_lt j.val hlt)
        refine ⟨mk K ![0, 1] (by intro h; simpa using congrFun h 1), ?_⟩
        rw [rationalNormalCurve_mk_zero_one]
        refine (mk_eq_mk_iff' K _ z _ hz).mpr ⟨(z (Fin.last d))⁻¹, funext fun j ↦ ?_⟩
        rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
        · simp [inv_mul_cancel₀ hzd]
        · simp [Pi.single_eq_of_ne hlt.ne, hzero_lt j.val hlt]

/-- **Twisted Cubic Quadric Equations (`d = 3`)**: over every field `K`, the twisted cubic
`Set.range (rationalNormalCurve K 3)` in `ℙ K (Fin 4 → K)` is cut out by the three quadratic
minors `X 0 * X 2 - X 1 ^ 2`, `X 0 * X 3 - X 1 * X 2`, and `X 1 * X 3 - X 2 ^ 2`. -/
theorem range_twistedCubic_eq_zeroLocus (K : Type*) [Field K] :
    Set.range (rationalNormalCurve K 3) =
      zeroLocus (![X 0 * X 2 - X 1 ^ 2, X 0 * X 3 - X 1 * X 2, X 1 * X 3 - X 2 ^ 2] :
        Fin 3 → MvPolynomial (Fin 4) K) := by
  let q : Fin 3 → MvPolynomial (Fin 4) K :=
    ![X 0 * X 2 - X 1 ^ 2, X 0 * X 3 - X 1 * X 2, X 1 * X 3 - X 2 ^ 2]
  have h01 : hankelQuadric K 3 0 1 = q 0 := by
    change X (0 : Fin 4) * X 2 - X 1 * X 1 = X 0 * X 2 - X 1 ^ 2; ring
  have h02 : hankelQuadric K 3 0 2 = q 1 := by
    change X (0 : Fin 4) * X 3 - X 1 * X 2 = X 0 * X 3 - X 1 * X 2; ring
  have h12 : hankelQuadric K 3 1 2 = q 2 := by
    change X (1 : Fin 4) * X 3 - X 2 * X 2 = X 1 * X 3 - X 2 ^ 2; ring
  have hq_mem (k : Fin 3) : q k ∈ Ideal.span (Set.range q) := Ideal.subset_span ⟨k, rfl⟩
  rw [range_rationalNormalCurve_eq_zeroLocus_hankelQuadric K (d := 3) (by decide)]
  apply zeroLocus_eq_of_span_eq
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    change hankelQuadric K 3 i j ∈ Ideal.span (Set.range q)
    fin_cases i <;> fin_cases j <;> first
      | (rw [hankelQuadric_self]; exact zero_mem _)
      | exact h01 ▸ hq_mem 0
      | exact h02 ▸ hq_mem 1
      | exact h12 ▸ hq_mem 2
      | (rw [hankelQuadric_swap]; first
          | exact h01 ▸ neg_mem (hq_mem 0)
          | exact h02 ▸ neg_mem (hq_mem 1)
          | exact h12 ▸ neg_mem (hq_mem 2))
  · rintro _ ⟨k, rfl⟩
    change q k ∈ Ideal.span _
    fin_cases k
    · exact h01 ▸ Ideal.subset_span ⟨(0, 1), rfl⟩
    · exact h02 ▸ Ideal.subset_span ⟨(0, 2), rfl⟩
    · exact h12 ▸ Ideal.subset_span ⟨(1, 2), rfl⟩

end Projectivization
