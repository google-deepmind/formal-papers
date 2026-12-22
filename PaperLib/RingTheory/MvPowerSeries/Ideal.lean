module

public import TauCeti.RingTheory.MvPowerSeries.Dvd
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Jacobson Radical, Extended Ideals, Nilradicals, and Flatness for Multivariate Power Series

For an index type `σ` and a coefficient semiring or ring `R`, this module establishes the
ideal-theoretic and homological foundations of `MvPowerSeries σ R`:

* **Noncommutative ring structure and Jacobson radical**: canonical opposite-ring and matrix-ring
  isomorphisms (`MvPowerSeries.mulOppositeRingEquiv`, `MvPowerSeries.matrixRingEquiv`),
  coefficientwise centers (`MvPowerSeries.mem_subsemiringCenter_iff`,
  `MvPowerSeries.mem_subringCenter_iff`), and the exact preimage formula
  `Ring.jacobson (MvPowerSeries σ R) = (Ring.jacobson R).comap constantCoeff` over arbitrary rings.
* **Extended ideals, quotients, and prime elements**: Cauchy ideal-product bounds, contraction
  `(I.map C).comap C = I`, the explicit `R`-algebra isomorphism
  `(MvPowerSeries σ R ⧸ I.map C) ≃ₐ[R] MvPowerSeries σ (R ⧸ I)` for finitely generated `I`, and
  prime extension `MvPowerSeries.isPrime_map_C_of_fg` (with `MvPowerSeries.prime_C_iff` imported
  from `TauCeti.RingTheory.MvPowerSeries.Dvd`).
* **Fields' nilradical theorem and Nagata's counterexample**: nilpotence of coefficients, Fields'
  characterization over Noetherian rings (`nilradical (MvPowerSeries σ R) = (nilradical R).map C`),
  and Nagata's non-nilpotent series `MvPowerSeries.nagataNilSeries` with square-zero coefficients.
* **Flatness, faithful flatness, and infinite variables**: flatness over `MvPolynomial σ R`,
  faithful flatness over Noetherian `R` (without locality), failure of faithful flatness over
  `MvPolynomial σ R`, and non-finite generation of `ker constantCoeff` when `σ` is infinite.

## Main declarations

* `MvPowerSeries.mulOppositeRingEquiv`, `MvPowerSeries.matrixRingEquiv`,
  `MvPowerSeries.mem_subsemiringCenter_iff`, `MvPowerSeries.mem_subringCenter_iff`
* `MvPowerSeries.mem_jacobson_iff_constantCoeff`, `MvPowerSeries.jacobson_eq_comap_constantCoeff`,
  `MvPowerSeries.jacobson_eq_ker_constantCoeff_iff`
* `MvPowerSeries.coeff_mul_mem_ideal_mul_ideal_of_le`,
  `MvPowerSeries.coeff_mul_mem_ideal_mul_ideal`, `MvPowerSeries.coeff_pow_mem_ideal_pow`,
  `MvPowerSeries.comap_C_map_C`, `MvPowerSeries.quotientMapCAlgEquiv`,
  `MvPowerSeries.isPrime_map_C_of_fg`
* `MvPowerSeries.coeff_isNilpotent_of_isNilpotent`,
  `MvPowerSeries.isNilpotent_of_fg_le_nilradical`,
  `MvPowerSeries.isNilpotent_iff_forall_coeff_isNilpotent`,
  `MvPowerSeries.mem_nilradical_iff_forall_coeff`, `MvPowerSeries.nilradical_eq_map_C`
* `MvPowerSeries.nagataNilIdeal`, `MvPowerSeries.NagataNilRing`, `MvPowerSeries.nagataNilSeries`,
  `MvPowerSeries.coeff_nagataNilSeries_sq`, `MvPowerSeries.nagataNilSeries_pow_ne_zero`,
  `MvPowerSeries.not_isNilpotent_nagataNilSeries`
* `MvPowerSeries.flat_mvPolynomial`, `MvPowerSeries.flat_of_isNoetherianRing`,
  `MvPowerSeries.faithfullyFlat_of_isNoetherianRing`,
  `MvPowerSeries.not_faithfullyFlat_mvPolynomial`
* `MvPowerSeries.not_fg_ker_constantCoeff_of_infinite`,
  `MvPowerSeries.not_isNoetherianRing_of_infinite`

## References

* Andrea Taccani, *Integral trace duality and the Witt filtration on Lubin--Tate space*,
  arXiv:2610.18246 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

/-! ### Opposite rings, matrix rings, centers, and the Jacobson radical -/

section MulOppositeAndCenterSemiring

variable {σ R : Type*} [Semiring R]

variable (σ R) in
/-- Over any semiring `R` and index type `σ`, reversing multiplication coefficientwise defines a
canonical semiring isomorphism `(MvPowerSeries σ R)ᵐᵒᵖ ≃+* MvPowerSeries σ Rᵐᵒᵖ`. -/
def mulOppositeRingEquiv : (MvPowerSeries σ R)ᵐᵒᵖ ≃+* MvPowerSeries σ Rᵐᵒᵖ where
  toFun x d := MulOpposite.op (coeff d x.unop)
  invFun g := MulOpposite.op fun d ↦ (coeff d g).unop
  left_inv x := MulOpposite.unop_injective (ext fun _ ↦ rfl)
  right_inv g := ext fun _ ↦ MulOpposite.unop_injective rfl
  map_mul' x y := by
    classical
    refine ext fun d ↦ ?_
    let f₁ : MvPowerSeries σ Rᵐᵒᵖ := fun e ↦ MulOpposite.op (coeff e x.unop)
    let f₂ : MvPowerSeries σ Rᵐᵒᵖ := fun e ↦ MulOpposite.op (coeff e y.unop)
    change MulOpposite.op (coeff d (y.unop * x.unop)) = coeff d (f₁ * f₂)
    rw [coeff_mul, coeff_mul, ← MulOpposite.opAddEquiv_apply, map_sum]
    simp only [MulOpposite.opAddEquiv_apply, MulOpposite.op_mul, f₁, f₂, coeff_apply]
    exact Finsupp.sum_antidiagonal_swap d
      fun u v ↦ MulOpposite.op (x.unop v) * MulOpposite.op (y.unop u)
  map_add' x y := ext fun d ↦ by
    change MulOpposite.op (coeff d (x.unop + y.unop)) =
      MulOpposite.op (coeff d x.unop) + MulOpposite.op (coeff d y.unop)
    rw [map_add, MulOpposite.op_add]

/-- Explicit coefficientwise formula for `MvPowerSeries.mulOppositeRingEquiv`. -/
theorem mulOppositeRingEquiv_def (x : (MvPowerSeries σ R)ᵐᵒᵖ) :
    mulOppositeRingEquiv σ R x = fun d ↦ MulOpposite.op (coeff d x.unop) := by rfl

/-- The `d`-th coefficient of `MvPowerSeries.mulOppositeRingEquiv σ R x` is the opposite of the
`d`-th coefficient of `x.unop`. -/
@[simp, grind =]
theorem coeff_mulOppositeRingEquiv (d : σ →₀ ℕ) (x : (MvPowerSeries σ R)ᵐᵒᵖ) :
    coeff d (mulOppositeRingEquiv σ R x) = MulOpposite.op (coeff d x.unop) := by rfl

/-- Unwrapping `(MvPowerSeries.mulOppositeRingEquiv σ R).symm g` and taking the `d`-th coefficient
recovers `(coeff d g).unop`. -/
@[simp, grind =]
theorem coeff_unop_mulOppositeRingEquiv_symm (d : σ →₀ ℕ) (g : MvPowerSeries σ Rᵐᵒᵖ) :
    coeff d ((mulOppositeRingEquiv σ R).symm g).unop = (coeff d g).unop := by rfl

/-- Explicit formula for the inverse of `MvPowerSeries.mulOppositeRingEquiv`. -/
theorem mulOppositeRingEquiv_symm_apply (g : MvPowerSeries σ Rᵐᵒᵖ) :
    (mulOppositeRingEquiv σ R).symm g = MulOpposite.op fun d ↦ (coeff d g).unop := by rfl

/-- `MvPowerSeries.mulOppositeRingEquiv` sends the opposite of a constant series `C r` to
`C (MulOpposite.op r)`. -/
@[simp]
theorem mulOppositeRingEquiv_op_C (r : R) :
    mulOppositeRingEquiv σ R (MulOpposite.op (C r)) = C (MulOpposite.op r) := by
  classical
  ext d
  simp [coeff_C, apply_ite MulOpposite.op]

/-- `MvPowerSeries.mulOppositeRingEquiv` fixes every coordinate indeterminate `X s`. -/
@[simp]
theorem mulOppositeRingEquiv_op_X (s : σ) :
    mulOppositeRingEquiv σ R (MulOpposite.op (X s)) = X s := by
  classical
  ext d
  simp [coeff_X, apply_ite MulOpposite.op]

/-- Over any semiring `R` and index type `σ`, a formal power series `f` belongs to the subsemiring
center `Subsemiring.center (MvPowerSeries σ R)` if and only if every coefficient `coeff d f`
belongs to `Subsemiring.center R`. -/
theorem mem_subsemiringCenter_iff {f : MvPowerSeries σ R} :
    f ∈ Subsemiring.center (MvPowerSeries σ R) ↔
      ∀ d : σ →₀ ℕ, coeff d f ∈ Subsemiring.center R := by
  simp only [Subsemiring.mem_center_iff]
  refine ⟨fun hf d r ↦ ?_, fun hf g ↦ ?_⟩
  · simpa only [coeff_C_mul, coeff_mul_C] using congrArg (coeff d) (hf (C r))
  · classical
    ext d
    simp only [coeff_mul]
    calc
      ∑ p ∈ Finset.antidiagonal d, coeff p.1 g * coeff p.2 f
        = ∑ p ∈ Finset.antidiagonal d, coeff p.2 f * coeff p.1 g :=
          Finset.sum_congr rfl fun p _ ↦ hf p.2 (coeff p.1 g)
      _ = ∑ p ∈ Finset.antidiagonal d, coeff p.1 f * coeff p.2 g :=
          Finsupp.sum_antidiagonal_swap d fun u v ↦ coeff v f * coeff u g

end MulOppositeAndCenterSemiring

section MatrixSemiring

variable {m σ R : Type*} [Fintype m] [DecidableEq m] [Semiring R]

variable (m σ R) in
/-- Over any semiring `R`, finite index type `m`, and variable index type `σ`, transposing matrix
entries and power series coefficients defines a canonical semiring isomorphism
`Matrix m m (MvPowerSeries σ R) ≃+* MvPowerSeries σ (Matrix m m R)`. -/
def matrixRingEquiv :
    Matrix m m (MvPowerSeries σ R) ≃+* MvPowerSeries σ (Matrix m m R) where
  toFun A d := Matrix.of fun i j ↦ coeff d (A i j)
  invFun F := Matrix.of fun i j d ↦ coeff d F i j
  left_inv _ := Matrix.ext fun _ _ ↦ ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  map_mul' A B := by
    classical
    refine ext fun d ↦ Matrix.ext fun i j ↦ ?_
    let F₁ : MvPowerSeries σ (Matrix m m R) := fun e ↦ Matrix.of fun p q ↦ coeff e (A p q)
    let F₂ : MvPowerSeries σ (Matrix m m R) := fun e ↦ Matrix.of fun p q ↦ coeff e (B p q)
    change coeff d ((A * B) i j) = coeff d (F₁ * F₂) i j
    rw [Matrix.mul_apply, map_sum, coeff_mul, Matrix.sum_apply]
    simp_rw [coeff_mul, Matrix.mul_apply]
    exact Finset.sum_comm
  map_add' A B := ext fun d ↦ Matrix.ext fun i j ↦ by
    change coeff d (A i j + B i j) = coeff d (A i j) + coeff d (B i j)
    exact map_add (coeff d) (A i j) (B i j)

/-- Explicit formula for `MvPowerSeries.matrixRingEquiv`. -/
theorem matrixRingEquiv_def (A : Matrix m m (MvPowerSeries σ R)) :
    matrixRingEquiv m σ R A = fun d ↦ Matrix.of fun i j ↦ coeff d (A i j) := by rfl

/-- The `(i, j)`-entry of the `d`-th coefficient of `MvPowerSeries.matrixRingEquiv m σ R A` is the
`d`-th coefficient of `A i j`. -/
@[simp, grind =]
theorem coeff_matrixRingEquiv_apply (A : Matrix m m (MvPowerSeries σ R)) (d : σ →₀ ℕ) (i j : m) :
    coeff d (matrixRingEquiv m σ R A) i j = coeff d (A i j) := by rfl

/-- The `d`-th coefficient of the `(i, j)`-entry of `(MvPowerSeries.matrixRingEquiv m σ R).symm F`
is the `(i, j)`-entry of `coeff d F`. -/
@[simp, grind =]
theorem coeff_matrixRingEquiv_symm_apply (F : MvPowerSeries σ (Matrix m m R)) (i j : m)
    (d : σ →₀ ℕ) :
    coeff d ((matrixRingEquiv m σ R).symm F i j) = coeff d F i j := by rfl

/-- Explicit entrywise formula for `(MvPowerSeries.matrixRingEquiv m σ R).symm`. -/
theorem matrixRingEquiv_symm_apply (F : MvPowerSeries σ (Matrix m m R)) (i j : m) :
    (matrixRingEquiv m σ R).symm F i j = fun d ↦ coeff d F i j := by rfl

end MatrixSemiring

section CenterAndJacobsonRing

variable {σ R : Type*} [Ring R]

/-- Over any ring `R` and index type `σ`, a formal power series `f` belongs to the subring center
`Subring.center (MvPowerSeries σ R)` if and only if every coefficient `coeff d f` belongs to
`Subring.center R`. -/
theorem mem_subringCenter_iff {f : MvPowerSeries σ R} :
    f ∈ Subring.center (MvPowerSeries σ R) ↔ ∀ d : σ →₀ ℕ, coeff d f ∈ Subring.center R := by
  simp only [← Subring.mem_toSubsemiring, Subring.center_toSubsemiring]
  exact mem_subsemiringCenter_iff

/-- Over any (not necessarily commutative) ring `R` and variable index type `σ`, a formal power
series `f : MvPowerSeries σ R` lies in the Jacobson radical `Ring.jacobson (MvPowerSeries σ R)` if
and only if its constant coefficient lies in `Ring.jacobson R`. -/
theorem mem_jacobson_iff_constantCoeff {f : MvPowerSeries σ R} :
    f ∈ Ring.jacobson (MvPowerSeries σ R) ↔ constantCoeff f ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  refine ⟨fun hf r ↦ ?_, fun hf g ↦ ?_⟩
  · have hu : IsUnit (1 + f * C r) := hf (C r)
    rwa [isUnit_iff_constantCoeff, map_add, map_one, map_mul, constantCoeff_C] at hu
  · rw [isUnit_iff_constantCoeff, map_add, map_one, map_mul]
    exact hf (constantCoeff g)

/-- Over any (not necessarily commutative) ring `R` and variable index type `σ`, the Jacobson
radical of `MvPowerSeries σ R` is the preimage of `Ring.jacobson R` under
`MvPowerSeries.constantCoeff`. -/
theorem jacobson_eq_comap_constantCoeff :
    Ring.jacobson (MvPowerSeries σ R) =
      (Ring.jacobson R).comap (constantCoeff (σ := σ) (R := R)) :=
  Ideal.ext fun _ ↦ mem_jacobson_iff_constantCoeff

/-- Over any (not necessarily commutative) ring `R` and variable index type `σ`, the Jacobson
radical of `MvPowerSeries σ R` equals `RingHom.ker MvPowerSeries.constantCoeff` if and only if
`Ring.jacobson R = ⊥`. -/
theorem jacobson_eq_ker_constantCoeff_iff :
    Ring.jacobson (MvPowerSeries σ R) = RingHom.ker (constantCoeff (σ := σ) (R := R)) ↔
      Ring.jacobson R = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun r hr ↦ ?_, fun h ↦ ?_⟩
  · have hCr : (C r : MvPowerSeries σ R) ∈ Ring.jacobson (MvPowerSeries σ R) :=
      mem_jacobson_iff_constantCoeff.mpr (by simpa only [constantCoeff_C] using hr)
    rw [h, RingHom.mem_ker, constantCoeff_C] at hCr
    exact Ideal.mem_bot.mpr hCr
  · rw [jacobson_eq_comap_constantCoeff, h, RingHom.ker_eq_comap_bot]

end CenterAndJacobsonRing

/-! ### Coefficient-ideal multiplication, extended ideals, quotients, and primes -/

section ExtendedIdealCommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, if `coeff u f ∈ I` and `coeff u g ∈ J` for every multi-index
`u ≤ d`, then `coeff u (f * g) ∈ I * J` for every `u ≤ d`. -/
theorem coeff_mul_mem_ideal_mul_ideal_of_le {I J : Ideal R} {f g : MvPowerSeries σ R}
    {d : σ →₀ ℕ} (hf : ∀ u ≤ d, coeff u f ∈ I) (hg : ∀ u ≤ d, coeff u g ∈ J) :
    ∀ u ≤ d, coeff u (f * g) ∈ I * J := by
  classical
  intro u hud
  rw [coeff_mul]
  refine Submodule.sum_mem (I * J) fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  exact Ideal.mul_mem_mul (hf pq.1 ((le_self_add.trans hpq.le).trans hud))
    (hg pq.2 ((le_add_self.trans hpq.le).trans hud))

/-- Over a commutative semiring `R`, if all coefficients of `f` lie in `I` and all coefficients of
`g` lie in `J`, then every coefficient of `f * g` lies in `I * J`. -/
theorem coeff_mul_mem_ideal_mul_ideal {I J : Ideal R} {f g : MvPowerSeries σ R}
    (hf : ∀ d : σ →₀ ℕ, coeff d f ∈ I) (hg : ∀ d : σ →₀ ℕ, coeff d g ∈ J) (d : σ →₀ ℕ) :
    coeff d (f * g) ∈ I * J :=
  coeff_mul_mem_ideal_mul_ideal_of_le (fun u _ ↦ hf u) (fun u _ ↦ hg u) d le_rfl

/-- Over a commutative semiring `R`, if all coefficients of `f` lie in an ideal `I`, then for every
`k : ℕ` all coefficients of `f ^ k` lie in `I ^ k`. -/
theorem coeff_pow_mem_ideal_pow {I : Ideal R} {f : MvPowerSeries σ R}
    (hf : ∀ d : σ →₀ ℕ, coeff d f ∈ I) (k : ℕ) :
    ∀ d : σ →₀ ℕ, coeff d (f ^ k) ∈ I ^ k := by
  induction k with
  | zero =>
    intro d
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    intro d
    rw [pow_succ, pow_succ]
    exact coeff_mul_mem_ideal_mul_ideal ih hf d

/-- Contracting the extended ideal `I.map MvPowerSeries.C` along `MvPowerSeries.C` recovers `I`
for every ideal `I` of a commutative semiring `R`. -/
@[simp]
theorem comap_C_map_C (I : Ideal R) :
    (I.map (C (σ := σ) (R := R))).comap C = I := by
  refine le_antisymm (fun r hr ↦ ?_) Ideal.le_comap_map
  have hmem : ∀ f ∈ I.map (C (σ := σ) (R := R)), constantCoeff f ∈ I := fun f hf ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, ha, rfl⟩
      simpa only [constantCoeff_C] using SetLike.mem_coe.mp ha
    · simp only [map_zero, Submodule.zero_mem]
    · intro x y _ _ hx hy
      exact map_add constantCoeff x y ▸ I.add_mem hx hy
    · intro g x _ hx
      rw [smul_eq_mul, map_mul]
      exact I.mul_mem_left (constantCoeff g) hx
  simpa only [constantCoeff_C] using hmem (C r) (Ideal.mem_comap.mp hr)

end ExtendedIdealCommSemiring

section QuotientAndPrimeCommRing

variable {σ R : Type*} [CommRing R]

private noncomputable def liftQuotientCoeff {I : Ideal R}
    (g : MvPowerSeries σ (R ⧸ I)) : MvPowerSeries σ R :=
  fun d ↦ Quotient.out (coeff d g : R ⧸ I)

private lemma mk_coeff_liftQuotientCoeff {I : Ideal R} (g : MvPowerSeries σ (R ⧸ I))
    (d : σ →₀ ℕ) :
    Ideal.Quotient.mk I (coeff d (liftQuotientCoeff g)) = coeff d g :=
  Ideal.Quotient.mk_out (coeff d g : R ⧸ I)

variable (σ) in
/-- For a finitely generated ideal `I` of a commutative ring `R`, coefficientwise reduction modulo
`I` induces a canonical `R`-algebra isomorphism
`(MvPowerSeries σ R ⧸ I.map C) ≃ₐ[R] MvPowerSeries σ (R ⧸ I)`, whose inverse lifts each coefficient
via `Quotient.out`. -/
noncomputable def quotientMapCAlgEquiv {I : Ideal R} (hI : I.FG) :
    (MvPowerSeries σ R ⧸ I.map (C (σ := σ) (R := R))) ≃ₐ[R] MvPowerSeries σ (R ⧸ I) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (I.map (C (σ := σ) (R := R)))
      (mapAlgHom (Ideal.Quotient.mkₐ R I)) fun f hf ↦ ext fun d ↦ by
        change Ideal.Quotient.mk I (coeff d f) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (coeff_mem_of_mem_map_C hf d))
    { toFun := fun g ↦ Ideal.Quotient.mk (I.map C) (liftQuotientCoeff g)
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk (I.map (C (σ := σ) (R := R)))), Ideal.Quotient.eq,
          mem_map_C_iff_of_fg hI]
        intro d
        classical
        rw [map_sub, ← Ideal.Quotient.eq, mk_coeff_liftQuotientCoeff, coeff_one, coeff_one]
        split_ifs <;> simp
      map_mul' := fun g₁ g₂ ↦ by
        rw [← map_mul, Ideal.Quotient.eq, mem_map_C_iff_of_fg hI]
        intro d
        classical
        rw [map_sub, ← Ideal.Quotient.eq, mk_coeff_liftQuotientCoeff, coeff_mul, coeff_mul,
          map_sum]
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        rw [map_mul, mk_coeff_liftQuotientCoeff, mk_coeff_liftQuotientCoeff]
      map_zero' := by
        rw [← map_zero (Ideal.Quotient.mk (I.map (C (σ := σ) (R := R)))), Ideal.Quotient.eq,
          mem_map_C_iff_of_fg hI]
        intro d
        rw [map_sub, coeff_zero, sub_zero, ← Ideal.Quotient.eq_zero_iff_mem,
          mk_coeff_liftQuotientCoeff, coeff_zero]
      map_add' := fun g₁ g₂ ↦ by
        rw [← map_add, Ideal.Quotient.eq, mem_map_C_iff_of_fg hI]
        intro d
        rw [map_sub, ← Ideal.Quotient.eq, mk_coeff_liftQuotientCoeff, map_add, map_add, map_add,
          mk_coeff_liftQuotientCoeff, mk_coeff_liftQuotientCoeff]
      commutes' := fun r ↦ by
        change Ideal.Quotient.mk (I.map C) (liftQuotientCoeff (algebraMap R _ r)) =
          Ideal.Quotient.mk (I.map C) (C r)
        rw [Ideal.Quotient.eq, mem_map_C_iff_of_fg hI]
        intro d
        classical
        rw [map_sub, ← Ideal.Quotient.eq, mk_coeff_liftQuotientCoeff, algebraMap_apply,
          Ideal.Quotient.algebraMap_eq, coeff_C, coeff_C]
        split_ifs <;> simp }
    (AlgHom.ext fun g ↦ ext fun d ↦ mk_coeff_liftQuotientCoeff g d)
    (AlgHom.ext fun x ↦ Quotient.inductionOn x fun f ↦ by
      change Ideal.Quotient.mk (I.map C) (liftQuotientCoeff (map (Ideal.Quotient.mk I) f)) =
        Ideal.Quotient.mk (I.map C) f
      rw [Ideal.Quotient.eq, mem_map_C_iff_of_fg hI]
      intro d
      rw [map_sub, ← Ideal.Quotient.eq, mk_coeff_liftQuotientCoeff, coeff_map])

/-- Explicit formula for `MvPowerSeries.quotientMapCAlgEquiv` on quotient elements. -/
theorem quotientMapCAlgEquiv_def {I : Ideal R} (hI : I.FG)
    (x : MvPowerSeries σ R ⧸ I.map (C (σ := σ) (R := R))) :
    quotientMapCAlgEquiv σ hI x =
      Ideal.Quotient.liftₐ (I.map (C (σ := σ) (R := R)))
        (mapAlgHom (Ideal.Quotient.mkₐ R I))
        (fun f hf ↦ ext fun d ↦ by
          change Ideal.Quotient.mk I (coeff d f) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (coeff_mem_of_mem_map_C hf d)) x := by rfl

/-- `MvPowerSeries.quotientMapCAlgEquiv` maps the coset of `f` modulo `I.map C` to
`MvPowerSeries.map (Ideal.Quotient.mk I) f`. -/
@[simp, grind =]
theorem quotientMapCAlgEquiv_mk {I : Ideal R} (hI : I.FG) (f : MvPowerSeries σ R) :
    quotientMapCAlgEquiv σ hI (Ideal.Quotient.mk (I.map C) f) = map (Ideal.Quotient.mk I) f := by
  rfl

/-- The inverse of `MvPowerSeries.quotientMapCAlgEquiv` sends `g : MvPowerSeries σ (R ⧸ I)` to the
coset modulo `I.map C` of the series obtained by lifting each coefficient via `Quotient.out`. -/
theorem quotientMapCAlgEquiv_symm_apply {I : Ideal R} (hI : I.FG) (g : MvPowerSeries σ (R ⧸ I)) :
    (quotientMapCAlgEquiv σ hI).symm g =
      Ideal.Quotient.mk (I.map C) fun d ↦ Quotient.out (coeff d g : R ⧸ I) := by rfl

/-- Lifting `(MvPowerSeries.quotientMapCAlgEquiv σ hI).symm g` via `Quotient.out` and reducing the
`d`-th coefficient modulo `I` recovers `coeff d g`. -/
@[simp, grind =]
theorem coeff_quotientMapCAlgEquiv_symm {I : Ideal R} (hI : I.FG) (g : MvPowerSeries σ (R ⧸ I))
    (d : σ →₀ ℕ) :
    Ideal.Quotient.mk I (coeff d (Quotient.out ((quotientMapCAlgEquiv σ hI).symm g))) =
      coeff d g := by
  have hmk : Ideal.Quotient.mk (I.map C) (Quotient.out ((quotientMapCAlgEquiv σ hI).symm g)) =
      (quotientMapCAlgEquiv σ hI).symm g := Ideal.Quotient.mk_out _
  have hmap := congrArg (fun x ↦ coeff d (quotientMapCAlgEquiv σ hI x)) hmk
  simpa only [quotientMapCAlgEquiv_mk, coeff_map, AlgEquiv.apply_symm_apply] using hmap

/-- The inverse of `MvPowerSeries.quotientMapCAlgEquiv` sends `map (Ideal.Quotient.mk I) f` back to
the coset `Ideal.Quotient.mk (I.map C) f`. -/
@[simp, grind =]
theorem quotientMapCAlgEquiv_symm_map {I : Ideal R} (hI : I.FG) (f : MvPowerSeries σ R) :
    (quotientMapCAlgEquiv σ hI).symm (map (Ideal.Quotient.mk I) f) =
      Ideal.Quotient.mk (I.map C) f :=
  (quotientMapCAlgEquiv σ hI).symm_apply_eq.mpr (quotientMapCAlgEquiv_mk hI f).symm

/-- If `p` is a finitely generated prime ideal of a commutative ring `R`, then its extension
`p.map MvPowerSeries.C` is a prime ideal of `MvPowerSeries σ R`. -/
theorem isPrime_map_C_of_fg {p : Ideal R} [p.IsPrime] (hp : p.FG) :
    (p.map (C (σ := σ) (R := R))).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact (quotientMapCAlgEquiv σ hp).toRingEquiv.isDomain (MvPowerSeries σ (R ⧸ p))

end QuotientAndPrimeCommRing

/-! ### Fields' nilradical theorem -/

section NilradicalCommRing

variable {σ R : Type*} [CommRing R]

/-- Over any commutative ring `R` and variable index type `σ`, if a formal power series
`f : MvPowerSeries σ R` is nilpotent, then every coefficient `coeff d f` is nilpotent in `R`. -/
theorem coeff_isNilpotent_of_isNilpotent {f : MvPowerSeries σ R} (hf : IsNilpotent f)
    (d : σ →₀ ℕ) : IsNilpotent (coeff d f) := by
  rw [← mem_nilradical, nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨_, hp⟩
  have hzero : map (Ideal.Quotient.mk p) f = 0 :=
    (hf.map (map (σ := σ) (Ideal.Quotient.mk p))).eq_zero
  have hd : Ideal.Quotient.mk p (coeff d f) = 0 := by
    simpa only [coeff_map, coeff_zero] using congrArg (coeff d) hzero
  exact Ideal.Quotient.eq_zero_iff_mem.mp hd

/-- Over any commutative ring `R` and variable index type `σ`, if all coefficients of
`f : MvPowerSeries σ R` lie in a finitely generated ideal `N ≤ nilradical R`, then `f` is nilpotent
in `MvPowerSeries σ R`. -/
theorem isNilpotent_of_fg_le_nilradical {N : Ideal R} (hN : N.FG) (hN_nil : N ≤ nilradical R)
    {f : MvPowerSeries σ R} (hf : ∀ d : σ →₀ ℕ, coeff d f ∈ N) :
    IsNilpotent f := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hN_nil hN
  exact ⟨k, ext fun d ↦ Ideal.mem_bot.mp (hk (coeff_pow_mem_ideal_pow hf k d))⟩

end NilradicalCommRing

section NilradicalNoetherian

variable {σ R : Type*} [CommRing R] [IsNoetherianRing R]

/-- **Fields' nilpotent power series theorem**: over a Noetherian commutative ring `R` and any
index type `σ`, a formal power series `f : MvPowerSeries σ R` is nilpotent if and only if every
coefficient `coeff d f` is nilpotent in `R`. -/
theorem isNilpotent_iff_forall_coeff_isNilpotent {f : MvPowerSeries σ R} :
    IsNilpotent f ↔ ∀ d : σ →₀ ℕ, IsNilpotent (coeff d f) :=
  ⟨coeff_isNilpotent_of_isNilpotent, fun hf ↦
    isNilpotent_of_fg_le_nilradical (IsNoetherian.noetherian (nilradical R)) le_rfl
      fun d ↦ mem_nilradical.mpr (hf d)⟩

/-- Over a Noetherian commutative ring `R` and any index type `σ`, a formal power series `f` lies
in `nilradical (MvPowerSeries σ R)` if and only if every coefficient `coeff d f` lies in
`nilradical R`. -/
theorem mem_nilradical_iff_forall_coeff {f : MvPowerSeries σ R} :
    f ∈ nilradical (MvPowerSeries σ R) ↔ ∀ d : σ →₀ ℕ, coeff d f ∈ nilradical R := by
  simp only [mem_nilradical, isNilpotent_iff_forall_coeff_isNilpotent]

/-- Over a Noetherian commutative ring `R` and any index type `σ`, the nilradical of
`MvPowerSeries σ R` equals the extended ideal `(nilradical R).map MvPowerSeries.C`. -/
theorem nilradical_eq_map_C :
    nilradical (MvPowerSeries σ R) = (nilradical R).map (C (σ := σ) (R := R)) := by
  ext f
  rw [mem_nilradical_iff_forall_coeff, mem_map_C_iff_of_fg (IsNoetherian.noetherian (nilradical R))]

end NilradicalNoetherian

/-! ### Nagata's non-Noetherian counterexample -/

section NagataCounterexample

/-- The square-monomial ideal `(X_n ^ 2 : n ∈ ℕ)` of `MvPolynomial ℕ ℚ` underlying Nagata's
non-Noetherian formal power series counterexample. -/
noncomputable def nagataNilIdeal : Ideal (MvPolynomial ℕ ℚ) :=
  Ideal.span {p : MvPolynomial ℕ ℚ | ∃ n : ℕ, (MvPolynomial.X n) ^ 2 = p}

/-- Explicit span formula for `MvPowerSeries.nagataNilIdeal`. -/
theorem nagataNilIdeal_def :
    nagataNilIdeal = Ideal.span {p : MvPolynomial ℕ ℚ | ∃ n : ℕ, (MvPolynomial.X n) ^ 2 = p} := by
  rfl

/-- Nagata's commutative `ℚ`-algebra `ℚ[t_0, t_1, ...] ⧸ (t_0^2, t_1^2, ...)`, in which every
generator residue class has square zero. -/
abbrev NagataNilRing : Type := MvPolynomial ℕ ℚ ⧸ nagataNilIdeal

private lemma coeff_eq_zero_of_mem_nagataNilIdeal {p : MvPolynomial ℕ ℚ}
    (hp : p ∈ nagataNilIdeal) :
    ∀ {w : ℕ →₀ ℕ}, (∀ n : ℕ, w n ≤ 1) → p.coeff w = 0 := by
  refine Submodule.span_induction (p := fun p _ ↦ ∀ {w : ℕ →₀ ℕ},
    (∀ n : ℕ, w n ≤ 1) → p.coeff w = 0) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨n, rfl⟩ w hw
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have hwn := hw n
      rw [h, Finsupp.single_eq_same] at hwn
      omega
    · rfl
  · intro _ _
    simp
  · intro x y _ _ ihx ihy w hw
    simp [ihx hw, ihy hw]
  · intro q x _ ihx w hw
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [ihx fun n ↦ ?_, mul_zero]
    have hwn := hw n
    rw [← huv, add_apply] at hwn
    omega

/-- `MvPowerSeries.NagataNilRing` is a nontrivial commutative ring since `1 ∉ nagataNilIdeal`. -/
scoped instance instNontrivialNagataNilRing : Nontrivial NagataNilRing := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have h1 : (1 : MvPolynomial ℕ ℚ) ∈ nagataNilIdeal := htop ▸ Submodule.mem_top
  have h0 := coeff_eq_zero_of_mem_nagataNilIdeal (w := 0) h1 fun _ ↦ Nat.zero_le 1
  simp at h0

/-- Nagata's univariate formal power series `∑_{n=0}^∞ t̄_n X^{2^n}` over
`MvPowerSeries.NagataNilRing`, supported on powers of `2`. -/
noncomputable def nagataNilSeries : PowerSeries NagataNilRing :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range m,
      if 2 ^ n = m then Ideal.Quotient.mk nagataNilIdeal (MvPolynomial.X n) else 0

/-- Explicit coefficient constructor formula for `MvPowerSeries.nagataNilSeries`. -/
theorem nagataNilSeries_def :
    nagataNilSeries = PowerSeries.mk fun m ↦
      ∑ n ∈ Finset.range m,
        if 2 ^ n = m then Ideal.Quotient.mk nagataNilIdeal (MvPolynomial.X n) else 0 := by rfl

/-- At degree `2 ^ n`, the coefficient of `MvPowerSeries.nagataNilSeries` is the residue class of
`MvPolynomial.X n`. -/
@[simp, grind =]
theorem coeff_two_pow_nagataNilSeries (n : ℕ) :
    PowerSeries.coeff (2 ^ n) nagataNilSeries =
      Ideal.Quotient.mk nagataNilIdeal (MvPolynomial.X n) := by
  rw [nagataNilSeries, PowerSeries.coeff_mk, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    exact ite_eq_right fun hpow ↦ hkn (Nat.pow_right_injective (by omega : 2 ≤ 2) hpow)
  · exact fun hmem ↦ (hmem (Finset.mem_range.mpr n.lt_two_pow_self)).elim

/-- At any degree `m` that is not a power of `2`, the coefficient of
`MvPowerSeries.nagataNilSeries` vanishes. -/
theorem coeff_nagataNilSeries_of_forall_ne_two_pow {m : ℕ} (hm : ∀ n : ℕ, 2 ^ n ≠ m) :
    PowerSeries.coeff m nagataNilSeries = 0 := by
  rw [nagataNilSeries, PowerSeries.coeff_mk]
  exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right (hm n)

/-- Every coefficient of `MvPowerSeries.nagataNilSeries` has square equal to `0` in
`MvPowerSeries.NagataNilRing`. -/
@[simp, grind =]
theorem coeff_nagataNilSeries_sq (m : ℕ) :
    PowerSeries.coeff m nagataNilSeries ^ 2 = 0 := by
  by_cases h : ∃ n : ℕ, 2 ^ n = m
  · obtain ⟨n, rfl⟩ := h
    rw [coeff_two_pow_nagataNilSeries, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨n, rfl⟩
  · push Not at h
    rw [coeff_nagataNilSeries_of_forall_ne_two_pow h, zero_pow (by omega)]

/-- Every coefficient of `MvPowerSeries.nagataNilSeries` is nilpotent in
`MvPowerSeries.NagataNilRing`. -/
theorem isNilpotent_coeff_nagataNilSeries (m : ℕ) :
    IsNilpotent (PowerSeries.coeff m nagataNilSeries) :=
  ⟨2, coeff_nagataNilSeries_sq m⟩

private lemma coeff_pow_eq_of_forall_lt {A : Type*} [CommSemiring A]
    {f g : PowerSeries A} {N : ℕ} (hfg : ∀ m < N, PowerSeries.coeff m f = PowerSeries.coeff m g)
    (k : ℕ) : ∀ m < N, PowerSeries.coeff m (f ^ k) = PowerSeries.coeff m (g ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [ih uv.1 (by omega), hfg uv.2 (by omega)]

private lemma prod_nagataGenerator_eq_zero_of_not_injective {k : ℕ} {σ : Fin k → Fin k}
    (hσ : ¬ Function.Injective σ) :
    (∏ j : Fin k, Ideal.Quotient.mk nagataNilIdeal (MvPolynomial.X (σ j).val)) = 0 := by
  rw [Function.Injective] at hσ
  push Not at hσ
  obtain ⟨p, q, hpq_eq, hpq_ne⟩ := hσ
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  have hq_mem : q ∈ Finset.univ.erase p :=
    Finset.mem_erase.mpr ⟨hpq_ne.symm, Finset.mem_univ q⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase p) _ hq_mem, hpq_eq, ← mul_assoc, ← sq]
  have hsq : Ideal.Quotient.mk nagataNilIdeal (MvPolynomial.X (σ q).val) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨(σ q).val, rfl⟩
  rw [hsq, zero_mul]

private lemma coeff_two_pow_sub_one_nagataNilSeries_pow (k : ℕ) :
    PowerSeries.coeff (2 ^ k - 1) (nagataNilSeries ^ k) =
      Ideal.Quotient.mk nagataNilIdeal
        ((k.factorial : MvPolynomial ℕ ℚ) * ∏ i ∈ Finset.range k, MvPolynomial.X i) := by
  let t : ℕ → NagataNilRing := fun n ↦ Ideal.Quotient.mk nagataNilIdeal (MvPolynomial.X n)
  let P : PowerSeries NagataNilRing := ∑ i : Fin k, PowerSeries.monomial (2 ^ i.val) (t i.val)
  have hagree : ∀ m < 2 ^ k, PowerSeries.coeff m nagataNilSeries = PowerSeries.coeff m P := by
    intro m hm
    simp only [P, map_sum, PowerSeries.coeff_monomial]
    by_cases hex : ∃ n : ℕ, 2 ^ n = m
    · obtain ⟨n, rfl⟩ := hex
      have hnk : n < k := by
        by_contra hge
        have hle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
        omega
      rw [coeff_two_pow_nagataNilSeries, Finset.sum_eq_single ⟨n, hnk⟩]
      · simp [t]
      · exact fun b _ hb ↦ ite_eq_right fun hpow ↦
          hb (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) hpow.symm))
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · push Not at hex
      rw [coeff_nagataNilSeries_of_forall_ne_two_pow hex]
      exact (Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun hpow ↦ (hex b.val hpow.symm).elim).symm
  have hlt : 2 ^ k - 1 < 2 ^ k := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  rw [coeff_pow_eq_of_forall_lt hagree k (2 ^ k - 1) hlt]
  have hPpow : P ^ k = (∏ _ : Fin k, ∑ i : Fin k, PowerSeries.monomial (2 ^ i.val) (t i.val)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hPpow, Fintype.prod_sum]
  simp_rw [PowerSeries.prod_monomial, map_sum]
  classical
  have hterm (σ : Fin k → Fin k) :
      PowerSeries.coeff (2 ^ k - 1)
          (PowerSeries.monomial (∑ j : Fin k, 2 ^ (σ j).val) (∏ j : Fin k, t (σ j).val)) =
        if Function.Injective σ then ∏ i ∈ Finset.range k, t i else 0 := by
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin k) := Equiv.ofBijective σ ⟨hσ, Finite.surjective_of_injective hσ⟩
      have hsum : (∑ j : Fin k, 2 ^ (σ j).val) = 2 ^ k - 1 := by
        calc
          (∑ j : Fin k, 2 ^ (e j).val) = ∑ j : Fin k, 2 ^ j.val :=
            Equiv.sum_comp e fun j : Fin k ↦ 2 ^ j.val
          _ = ∑ i ∈ Finset.range k, 2 ^ i := Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) k
          _ = 2 ^ k - 1 := by simpa using Nat.geomSum_eq le_rfl k
      have hprod : (∏ j : Fin k, t (σ j).val) = ∏ i ∈ Finset.range k, t i := by
        calc
          (∏ j : Fin k, t (e j).val) = ∏ j : Fin k, t j.val :=
            Equiv.prod_comp e fun j : Fin k ↦ t j.val
          _ = ∏ i ∈ Finset.range k, t i := Fin.prod_univ_eq_prod_range t k
      rw [ite_eq_left hσ, hsum, hprod, PowerSeries.coeff_monomial_same]
    · rw [ite_eq_right hσ, prod_nagataGenerator_eq_zero_of_not_injective hσ, map_zero, map_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hcard : (Finset.univ.filter fun σ : Fin k → Fin k ↦ Function.Injective σ).card =
      k.factorial := by
    calc
      (Finset.univ.filter fun σ : Fin k → Fin k ↦ Function.Injective σ).card
        = (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
          symm
          refine Finset.card_bij (fun (e : Equiv.Perm (Fin k)) _ ↦ (e : Fin k → Fin k))
            (fun e _ ↦ by simp [e.injective])
            (fun e₁ _ e₂ _ h ↦ DFunLike.coe_injective h)
            fun σ hσ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          exact ⟨Equiv.ofBijective σ ⟨hσ, Finite.surjective_of_injective hσ⟩,
            Finset.mem_univ _, rfl⟩
      _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, map_mul, map_natCast, map_prod]

/-- Every power `nagataNilSeries ^ k` (`k : ℕ`, and in particular every `k ≥ 1`) is nonzero in
`PowerSeries NagataNilRing`. -/
theorem nagataNilSeries_pow_ne_zero (k : ℕ) : nagataNilSeries ^ k ≠ 0 := by
  intro hk
  have hc : PowerSeries.coeff (2 ^ k - 1) (nagataNilSeries ^ k) = 0 := by rw [hk, map_zero]
  rw [coeff_two_pow_sub_one_nagataNilSeries_pow, Ideal.Quotient.eq_zero_iff_mem] at hc
  have hw : ∀ n : ℕ, (Finsupp.indicator (Finset.range k) fun _ _ ↦ (1 : ℕ)) n ≤ 1 := fun n ↦ by
    by_cases hn : n ∈ Finset.range k <;> simp [Finsupp.indicator_apply, hn]
  have hzero := coeff_eq_zero_of_mem_nagataNilIdeal hc hw
  have hprod : (∏ i ∈ Finset.range k, (MvPolynomial.X i : MvPolynomial ℕ ℚ)) =
      MvPolynomial.monomial (Finsupp.indicator (Finset.range k) fun _ _ ↦ (1 : ℕ)) 1 := by
    simpa using MvPolynomial.prod_X_pow (R := ℚ) (fun _ ↦ 1) (Finset.range k)
  rw [hprod, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, ite_eq_left rfl] at hzero
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) hzero

/-- `MvPowerSeries.nagataNilSeries` is not nilpotent in `PowerSeries NagataNilRing`, despite
having square-zero coefficients in every degree. -/
theorem not_isNilpotent_nagataNilSeries : ¬ IsNilpotent nagataNilSeries := by
  rintro ⟨k, hk⟩
  exact nagataNilSeries_pow_ne_zero k hk

/-- `MvPowerSeries.NagataNilRing` is not a Noetherian ring. -/
theorem not_isNoetherianRing_nagataNilRing : ¬ IsNoetherianRing NagataNilRing := fun _ ↦ by
  apply not_isNilpotent_nagataNilSeries
  rw [isNilpotent_iff_forall_coeff_isNilpotent]
  intro d
  rw [Finsupp.unique_single d]
  exact isNilpotent_coeff_nagataNilSeries (d ())

end NagataCounterexample

/-! ### Flatness over polynomial rings and faithful flatness over Noetherian base rings -/

section FlatAndFaithfullyFlat

/-- Over any Noetherian commutative ring `R` and finite variable index type `σ`,
`MvPowerSeries σ R` is flat as an `MvPolynomial σ R`-module. -/
instance flat_mvPolynomial (σ R : Type*) [Finite σ] [CommRing R] [IsNoetherianRing R] :
    Module.Flat (MvPolynomial σ R) (MvPowerSeries σ R) :=
  Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv σ R).toLinearEquiv

/-- Over any Noetherian commutative ring `R` and finite variable index type `σ`,
`MvPowerSeries σ R` is flat as an `R`-module. -/
instance flat_of_isNoetherianRing (σ R : Type*) [Finite σ] [CommRing R] [IsNoetherianRing R] :
    Module.Flat R (MvPowerSeries σ R) :=
  let _ : IsScalarTower R (MvPolynomial σ R) (MvPowerSeries σ R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [← c_eq_algebraMap, MvPolynomial.algebraMap_eq, algebraMap_apply' R, MvPolynomial.coe_C,
        map_C, Algebra.algebraMap_self, RingHom.id_apply]
  Module.Flat.trans R (MvPolynomial σ R) (MvPowerSeries σ R)

/-- Over any Noetherian commutative ring `R` (not assumed local) and finite variable index type
`σ`, `MvPowerSeries σ R` is faithfully flat as an `R`-module. -/
instance faithfullyFlat_of_isNoetherianRing (σ R : Type*) [Finite σ] [CommRing R]
    [IsNoetherianRing R] :
    Module.FaithfullyFlat R (MvPowerSeries σ R) where
  submodule_ne_top m hm htop := hm.ne_top <| by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff, ← c_eq_algebraMap] at htop
    rw [← comap_C_map_C (σ := σ) m, htop, Ideal.comap_top]

/-- Whenever `R` is a nontrivial commutative ring and `σ` is nonempty, `MvPowerSeries σ R` is not
faithfully flat as an `MvPolynomial σ R`-module. -/
theorem not_faithfullyFlat_mvPolynomial (σ R : Type*) [Nonempty σ] [CommRing R] [Nontrivial R] :
    ¬ Module.FaithfullyFlat (MvPolynomial σ R) (MvPowerSeries σ R) := fun _ ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let p : MvPolynomial σ R := 1 - MvPolynomial.X i₀
  let J : Ideal (MvPolynomial σ R) := Ideal.span {p}
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
    have hmem : (1 : MvPolynomial σ R) ∈ J := htop ▸ Submodule.mem_top
    have hu : IsUnit p := isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hmem)
    have heval : IsUnit (MvPolynomial.eval (fun _ : σ ↦ (1 : R)) p) :=
      hu.map (MvPolynomial.eval fun _ : σ ↦ (1 : R))
    simp [p] at heval
  have hmap_top : J.map (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R)) = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl : p ∈ J)) ?_
    rw [isUnit_iff_constantCoeff, algebraMap_apply' R, Algebra.algebraMap_self, map_id,
      RingHom.id_apply, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, map_sub, map_one,
      constantCoeff_X, sub_zero]
    exact isUnit_one
  have hcomap : (J.map (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R))).comap
      (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R)) = J :=
    Ideal.comap_map_eq_self_of_faithfullyFlat J
  rw [hmap_top, Ideal.comap_top] at hcomap
  exact hJ_ne_top hcomap.symm

end FlatAndFaithfullyFlat

/-! ### Infinite-variable non-Noetherianity -/

section InfiniteNonNoetherian

private lemma eq_zero_of_le_single_one_of_apply_eq_zero {σ : Type*} {d : σ →₀ ℕ} {s : σ}
    (hle : d ≤ Finsupp.single s 1) (hds : d s = 0) : d = 0 := by
  classical
  ext t
  by_cases hts : t = s
  · simpa [hts] using hds
  · exact Nat.eq_zero_of_le_zero (by simpa [Finsupp.single_eq_of_ne hts] using hle t)

private lemma coeff_single_one_mul_of_constantCoeff_eq_zero {σ R : Type*} [Semiring R]
    {h g : MvPowerSeries σ R} (hg : constantCoeff g = 0) (s : σ) :
    coeff (Finsupp.single s 1) (h * g) = constantCoeff h * coeff (Finsupp.single s 1) g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, Finsupp.single s 1)]
  · rw [coeff_zero_eq_constantCoeff]
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    have hus : u s + v s = 1 := by
      simpa only [add_apply, Finsupp.single_eq_same] using congrArg (fun d ↦ d s) huv
    rcases Nat.eq_zero_or_pos (v s) with hvs | hvs
    · rw [eq_zero_of_le_single_one_of_apply_eq_zero (le_add_self.trans huv.le) hvs,
        coeff_zero_eq_constantCoeff, hg, mul_zero]
    · have hus0 : u s = 0 := by omega
      have hu0 := eq_zero_of_le_single_one_of_apply_eq_zero (le_self_add.trans huv.le) hus0
      rw [hu0, zero_add] at huv
      exact (hne (Prod.ext hu0 huv)).elim
  · exact fun hmem ↦ (hmem (Finset.mem_antidiagonal.mpr (zero_add _))).elim

variable {σ R : Type*} [CommRing R] [Nontrivial R] [Infinite σ]

/-- Over any nontrivial commutative ring `R` and infinite variable index type `σ`, the augmentation
ideal `RingHom.ker MvPowerSeries.constantCoeff` of `MvPowerSeries σ R` is not finitely generated. -/
theorem not_fg_ker_constantCoeff_of_infinite :
    ¬ (RingHom.ker (constantCoeff (σ := σ) (R := R))).FG := by
  rintro ⟨G, hG⟩
  classical
  let Λ : MvPowerSeries σ R →ₗ[R] (σ → R) :=
    { toFun := fun f s ↦ coeff (Finsupp.single s 1) f
      map_add' := fun f₁ f₂ ↦ funext fun s ↦ map_add (coeff (Finsupp.single s 1)) f₁ f₂
      map_smul' := fun r f ↦ funext fun s ↦ by simp }
  have hmem_span : ∀ f ∈ Ideal.span (G : Set (MvPowerSeries σ R)),
      Λ f ∈ Submodule.span R (Λ '' (G : Set (MvPowerSeries σ R))) := fun f hf ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · exact fun g hg ↦ Submodule.subset_span ⟨g, hg, rfl⟩
    · simp only [map_zero, Submodule.zero_mem]
    · exact fun x y _ _ ihx ihy ↦ map_add Λ x y ▸ Submodule.add_mem _ ihx ihy
    · intro h x hx ihx
      have hx0 : constantCoeff x = 0 := RingHom.mem_ker.mp (hG ▸ hx)
      have hmul : Λ (h • x) = constantCoeff h • Λ x :=
        funext fun s ↦ coeff_single_one_mul_of_constantCoeff_eq_zero hx0 s
      exact hmul ▸ Submodule.smul_mem _ _ ihx
  have htop : (⊤ : Submodule R (σ → R)) ≤ Submodule.span R (G.image Λ : Set (σ → R)) := by
    intro c _
    rw [Finset.coe_image]
    let fc : MvPowerSeries σ R := fun d ↦
      if h : ∃ s : σ, d = Finsupp.single s 1 then c h.choose else 0
    have hfc_ker : fc ∈ Ideal.span (G : Set (MvPowerSeries σ R)) := by
      rw [hG, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff, coeff_apply]
      change (if h : ∃ s : σ, (0 : σ →₀ ℕ) = Finsupp.single s 1 then c h.choose else 0) = 0
      exact dite_eq_right fun ⟨_, hs⟩ ↦ one_ne_zero (Finsupp.single_eq_zero.mp hs.symm)
    have hΛfc : Λ fc = c := funext fun s ↦ by
      have hex : ∃ t : σ, Finsupp.single s 1 = Finsupp.single t 1 := ⟨s, rfl⟩
      change (if h : ∃ t : σ, Finsupp.single s 1 = Finsupp.single t 1 then c h.choose else 0) = c s
      rw [dite_eq_left hex]
      have hchoose : hex.choose = s :=
        (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp hex.choose_spec.symm
      rw [hchoose]
    exact hΛfc ▸ hmem_span fc hfc_ker
  have hfin_mod : Module.Finite R (σ → R) := ⟨⟨G.image Λ, le_antisymm le_top htop⟩⟩
  have : Finite σ := (Pi.linearIndependent_single_one σ R).finite
  exact not_finite σ

/-- Over any nontrivial commutative ring `R` and infinite variable index type `σ`, the formal power
series ring `MvPowerSeries σ R` is not Noetherian. -/
theorem not_isNoetherianRing_of_infinite :
    ¬ IsNoetherianRing (MvPowerSeries σ R) := fun _ ↦
  not_fg_ker_constantCoeff_of_infinite (σ := σ) (R := R) (IsNoetherian.noetherian _)

end InfiniteNonNoetherian

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Over the noncommutative matrix ring `Matrix (Fin 2) (Fin 2) ℤ`, `MvPowerSeries` admits both
central and non-central formal power series. -/
theorem exists_mem_and_notMem_subringCenter_matrix_int :
    (∃ f : MvPowerSeries (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      f ∈ Subring.center (MvPowerSeries (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) ∧ f ≠ 0) ∧
    (∃ g : MvPowerSeries (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      g ∉ Subring.center (MvPowerSeries (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))) := by
  refine ⟨⟨X 0, ?_, ?_⟩, ⟨C (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0), ?_⟩⟩
  · rw [mem_subringCenter_iff]
    intro d
    rw [coeff_X]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · intro h0
    have h1 := congrArg (fun p : MvPowerSeries (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) ↦
      coeff (Finsupp.single (0 : Fin 2) 1) p 0 0) h0
    simp at h1
  · rw [mem_subringCenter_iff]
    intro hc
    have h0 := Subring.mem_center_iff.mp (hc 0)
      (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0)
    rw [coeff_zero_C] at h0
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h0
    simp [Matrix.mul_apply] at hentry

/-- Over `ℤ`, the constant series `C 2` is prime in `MvPowerSeries (Fin 2) ℤ` while `C 4` is not. -/
theorem prime_C_two_and_not_prime_C_four_int :
    Prime (C (2 : ℤ) : MvPowerSeries (Fin 2) ℤ) ∧
      ¬ Prime (C (4 : ℤ) : MvPowerSeries (Fin 2) ℤ) := by
  rw [prime_C_iff, prime_C_iff]
  refine ⟨Int.prime_two, fun h4 ↦ ?_⟩
  rcases h4.dvd_or_dvd (show (4 : ℤ) ∣ 2 * 2 by norm_num) with h | h <;> omega

/-- Over `ℤ` in two variables, `MvPowerSeries (Fin 2) ℤ` is faithfully flat over `ℤ` yet fails to
be faithfully flat over `MvPolynomial (Fin 2) ℤ`. -/
theorem faithfullyFlat_int_and_not_mvPolynomial_fin_two :
    Module.FaithfullyFlat ℤ (MvPowerSeries (Fin 2) ℤ) ∧
      ¬ Module.FaithfullyFlat (MvPolynomial (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
  ⟨faithfullyFlat_of_isNoetherianRing (Fin 2) ℤ, not_faithfullyFlat_mvPolynomial (Fin 2) ℤ⟩

end Witnesses

end MvPowerSeries
