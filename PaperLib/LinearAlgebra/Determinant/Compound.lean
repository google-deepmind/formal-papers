module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import PaperLib.LinearAlgebra.Matrix.Adjugate

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.Determinant.TensorProduct

/-!
# The Sylvester–Franke Theorem, Adjugate Powers, and Tensor-Product Determinants

This file establishes the universal Sylvester–Franke determinant law for compound matrices
(`Matrix.compound` from `TauCeti.LinearAlgebra.Matrix.Compound`) and exterior-power endomorphisms
over arbitrary commutative rings, together with boundary-degree compound determinant formulas,
iterated adjugate determinant formulas, and the determinant and unit characterizations of
tensor-product endomorphisms on finitely generated free modules.

## Main declarations

* `Matrix.det_compound_zero`, `Matrix.det_compound_of_gt`, `Matrix.det_compound_card`,
  `Matrix.det_compound_self`, `Matrix.det_compound_one`: boundary-degree compound matrix
  determinant formulas (`k = 0`, `Fintype.card ι < k`, `k = Fintype.card ι`, `k = m` on `Fin m`,
  and `k = 1`).
* `Matrix.det_compound`, `Matrix.det_compound_transvection`, `Matrix.isUnit_compound_iff`: the
  universal Sylvester–Franke theorem `(A.compound r).det = A.det ^ (Fintype.card ι - 1).choose
  (r - 1)` for `0 < r` (matching the signature of
  `TauCeti.LinearAlgebra.ExteriorPower.Determinant.Matrix.det_compound`), transvection compound
  determinants, and compound matrix unit equivalence when `1 ≤ k ≤ Fintype.card ι`.
* `Module.Basis.det_exteriorPower_map_of_zero`, `Module.Basis.det_exteriorPower_map_of_gt`,
  `Module.Basis.det_exteriorPower_map_self`, `Module.Basis.det_exteriorPower_map_one`,
  `Module.Basis.det_exteriorPower_map`, `Module.Basis.isUnit_exteriorPower_map_iff`,
  `LinearMap.det_exteriorPower_map_of_zero`, `LinearMap.det_exteriorPower_map_of_gt`,
  `LinearMap.isUnit_exteriorPower_map_iff`: coordinate-free and basis-free exterior-power
  determinant formulas and unit characterizations.
* `Matrix.det_adjugate_of_isEmpty`, `Matrix.det_adjugate_iterate`: empty-index adjugate
  determinant and `r`-fold iterated adjugate determinant
  `(adjugate^[r] A).det = A.det ^ ((Fintype.card I - 1) ^ r)` (complementing `Matrix.det_adjugate`
  and `Matrix.adjugate_adjugate` from `Mathlib.LinearAlgebra.Matrix.Adjugate`).
* `Module.Basis.det_tensorProduct_map`, `Module.Basis.isUnit_tensorProduct_map_iff`,
  `LinearMap.isUnit_tensorProduct_map_iff`: basis-indexed determinant and unit characterizations of
  `TensorProduct.map f g` on finite free `R`-modules (complementing `LinearMap.det_tensorProductMap`
  from `TauCeti.LinearAlgebra.Determinant.TensorProduct`).
* `Matrix.det_compound_two_diagonal_int_witness`, `Matrix.det_adjugate_iterate_int_witness`,
  `LinearMap.det_exteriorPower_two_int_witness`, `LinearMap.tensorProduct_map_int_witnesses`:
  concrete non-vacuity witnesses over `ℤ`.

## References

* Hisaaki Endo, Kazunori Iwaki, Andrei Pajitnov, *Cappell-Shaneson polynomials*,
  arXiv:2507.10885 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### The Sylvester–Franke theorem and boundary degrees for compound matrices -/

section SylvesterFranke

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] [Fintype ι]

private noncomputable def detCompoundHom (R : Type*) [CommRing R] (r : ℕ) :
    Matrix ι ι R →* R where
  toFun A := (A.compound r).det
  map_one' := by simp
  map_mul' A B := by simp [compound_mul]

private theorem detCompoundHom_apply (r : ℕ) (A : Matrix ι ι R) :
    detCompoundHom R r A = (A.compound r).det :=
  rfl

private theorem det_compound_transvection_of_isUnit_two (h2 : IsUnit (2 : R))
    {i j : ι} (hij : i ≠ j) (c : R) (r : ℕ) :
    ((transvection i j c).compound r).det = 1 := by
  rw [← detCompoundHom_apply]
  set f := detCompoundHom (ι := ι) R r
  have hsq : f (transvection i j (2 * c)) = f (transvection i j c) ^ 2 := by
    rw [sq, ← map_mul, transvection_mul_transvection_same _ _ hij, two_mul]
  have hinv : f (transvection i j c) * f (transvection i j (-c)) = 1 := by
    rw [← map_mul, transvection_mul_transvection_same _ _ hij, add_neg_cancel,
      transvection_zero, map_one]
  let D : Matrix ι ι R := 1 + single i i 1
  let a : R := ↑h2.unit⁻¹
  have hDD' : D * (1 + single i i (-a)) = 1 := by
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, single_mul_single_same, one_mul]
    rw [add_assoc, ← single_add, ← single_add,
      show (1 + (-a + -a) : R) = 0 by rw [← h2.mul_val_inv]; ring, single_zero, add_zero]
  have hD : f D * f (1 + single i i (-a)) = 1 := by rw [← map_mul, hDD', map_one]
  have hconj : D * transvection i j c = transvection i j (2 * c) * D := by
    have h0 : single i j (2 * c) * single i i (1 : R) = 0 :=
      single_mul_single_of_ne _ _ _ _ hij.symm _
    rw [transvection, transvection]
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h0, single_mul_single_same,
      one_mul, add_zero]
    rw [two_mul, single_add]
    abel
  have hcomm : f (transvection i j c) = f (transvection i j (2 * c)) := by
    have h := congrArg f hconj
    rw [map_mul, map_mul, mul_comm (f _) (f D)] at h
    exact (IsUnit.of_mul_eq_one _ hD).mul_left_cancel h
  have hu : IsUnit (f (transvection i j c)) := IsUnit.of_mul_eq_one _ hinv
  rw [hsq, sq] at hcomm
  exact hu.mul_left_cancel (hcomm.symm.trans (mul_one _).symm)

private theorem det_compound_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix ι ι K) {r : ℕ} (hr : 0 < r) :
    (A.compound r).det = A.det ^ (Fintype.card ι - 1).choose (r - 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hcomp (L : List (TransvectionStruct ι K)) :
      detCompoundHom K r (L.map TransvectionStruct.toMatrix).prod = 1 := by
    rw [map_list_prod, List.map_map]
    exact List.prod_eq_one fun x hx ↦ by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      exact det_compound_transvection_of_isUnit_two (Ne.isUnit h2) t.hij t.c r
  have h := hcomp L
  have h' := hcomp L'
  rw [detCompoundHom_apply] at h h'
  rw [compound_mul, compound_mul, det_mul, det_mul, h, h', det_mul, det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    compound_diagonal, det_diagonal, det_diagonal, Set.powersetCard.prod_prod hr]
  simp only [one_mul, mul_one]

/-- **Sylvester–Franke theorem for compound matrices.** Over any commutative ring `R`, for any
finite linearly ordered index type `ι`, any `r : ℕ` with `0 < r`, and any `A : Matrix ι ι R`,
`(A.compound r).det = A.det ^ (Fintype.card ι - 1).choose (r - 1)`. -/
theorem det_compound (A : Matrix ι ι R) {r : ℕ} (hr : 0 < r) :
    (A.compound r).det = A.det ^ (Fintype.card ι - 1).choose (r - 1) := by
  let P := MvPolynomial (ι × ι) ℤ
  let X := mvPolynomialX ι ι ℤ
  have hX : (X.compound r).det = X.det ^ (Fintype.card ι - 1).choose (r - 1) := by
    have h2 : (2 : FractionRing P) ≠ 0 := by
      have h := (IsFractionRing.injective P (FractionRing P)).ne (two_ne_zero : (2 : P) ≠ 0)
      rwa [map_ofNat, map_zero] at h
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_pow, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, ← compound_map]
    exact det_compound_of_two_ne_zero h2 _ hr
  let ψ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : ι × ι ↦ A p.1 p.2
  have hA : X.map ψ = A := mvPolynomialX_map_eval₂ _ A
  have h := congrArg ψ hX
  rwa [map_pow, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, ← compound_map, hA] at h

/-- In degree `0`, the compound matrix `A.compound 0` of any square matrix `A` has determinant
`1`. -/
theorem det_compound_zero (A : Matrix ι ι R) :
    (A.compound 0).det = 1 := by
  rw [compound_zero_right, det_one]

/-- When the exterior degree `k` strictly exceeds `Fintype.card ι`, the index type
`Set.powersetCard ι k` is empty and `(A.compound k).det = 1`. -/
theorem det_compound_of_gt {k : ℕ} (h : Fintype.card ι < k) (A : Matrix ι ι R) :
    (A.compound k).det = 1 := by
  have : IsEmpty (Set.powersetCard ι k) := ⟨fun T ↦ h.not_ge (Set.powersetCard.le_card T)⟩
  exact det_isEmpty

/-- In the top degree `Fintype.card ι`, the compound matrix `A.compound (Fintype.card ι)` of
`A : Matrix ι ι R` has determinant `A.det`. -/
theorem det_compound_card (A : Matrix ι ι R) :
    (A.compound (Fintype.card ι)).det = A.det := by
  rw [compound_card, det_smul, det_one, mul_one]
  have hcard : Fintype.card (Set.powersetCard ι (Fintype.card ι)) = 1 := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Nat.choose_self]
  rw [hcard, pow_one]

/-- In the top degree `m`, the compound matrix `A.compound m` of `A : Matrix (Fin m) (Fin m) R`
has determinant `A.det`. -/
theorem det_compound_self {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (A.compound m).det = A.det := by
  rw [compound_self_fin, det_smul, det_one, mul_one]
  have hcard : Fintype.card (Set.powersetCard (Fin m) m) = 1 := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.choose_self]
  rw [hcard, pow_one]

/-- In degree `1`, the compound matrix `A.compound 1` of `A : Matrix ι ι R` has determinant
`A.det` for every finite linearly ordered index type `ι` (including empty `ι`). -/
@[simp]
theorem det_compound_one (A : Matrix ι ι R) :
    (A.compound 1).det = A.det := by
  rw [det_compound A Nat.one_pos, Nat.sub_self, Nat.choose_zero_right, pow_one]

/-- For any elementary transvection `transvection i j c` with `i ≠ j` over a commutative ring and
any `k : ℕ`, the compound matrix `(transvection i j c).compound k` has determinant `1`. -/
theorem det_compound_transvection (k : ℕ) {i j : ι} (hij : i ≠ j) (c : R) :
    ((transvection i j c).compound k).det = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact det_compound_zero _
  · rw [det_compound _ hk, det_transvection_of_ne i j hij, one_pow]

/-- When `1 ≤ k` and `k ≤ Fintype.card ι`, the order-`k` compound matrix `A.compound k` of
`A : Matrix ι ι R` is an invertible matrix unit if and only if `A` is an invertible matrix unit. -/
theorem isUnit_compound_iff {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Fintype.card ι) (A : Matrix ι ι R) :
    IsUnit (A.compound k) ↔ IsUnit A := by
  have hchoose_pos : 0 < (Fintype.card ι - 1).choose (k - 1) := Nat.choose_pos (by omega)
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_compound A hk,
    isUnit_pow_iff hchoose_pos.ne']

end SylvesterFranke

/-! ### Iterated adjugate and double-adjugate determinant laws -/

section AdjugatePowers

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- On an empty index type `I`, the adjugate of `A : Matrix I I R` has determinant `1`. -/
@[simp]
theorem det_adjugate_of_isEmpty [IsEmpty I] (A : Matrix I I R) :
    A.adjugate.det = 1 :=
  det_isEmpty

/-- **Iterated adjugate determinant law.** Over any commutative ring `R` and any finite index type
`I` (satisfying `(Fintype.card I - 1) ^ r` for `1 ≤ Fintype.card I`, and `0 ^ r` when `I` is empty
with `A.det = 1`), the `r`-fold iterated adjugate of `A : Matrix I I R` satisfies
`(adjugate^[r] A).det = A.det ^ ((Fintype.card I - 1) ^ r)`. -/
theorem det_adjugate_iterate (r : ℕ) (A : Matrix I I R) :
    (adjugate^[r] A).det = A.det ^ ((Fintype.card I - 1) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', det_adjugate, ih, ← pow_mul, pow_succ]

end AdjugatePowers

end Matrix

/-! ### Coordinate-free and basis-free exterior-power determinants -/

namespace Module.Basis

section ExteriorPower

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I]

omit [Fintype I] in
/-- Given a finite `R`-basis `b : Basis I R M`, the degree-`0` exterior power
`exteriorPower.map 0 f` of any endomorphism `f : Module.End R M` has determinant `1`. -/
theorem det_exteriorPower_map_of_zero [Finite I] (b : Basis I R M) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map 0 f) = 1 := by
  cases nonempty_fintype I
  let b₀ : Basis (Fin (Fintype.card I)) R M := b.reindex (Fintype.equivFin I)
  rw [← LinearMap.det_toMatrix (b₀.exteriorPower 0),
    b₀.toMatrix_exteriorPower_map_eq_compound, Matrix.det_compound_zero]

/-- **Coordinate-free Sylvester–Franke theorem (basis-indexed).** Given a finite `R`-basis
`b : Basis I R M` over any commutative ring `R`, an endomorphism `f : Module.End R M`, and
`1 ≤ k`, `LinearMap.det (exteriorPower.map k f) =
LinearMap.det f ^ (Fintype.card I - 1).choose (k - 1)`. -/
theorem det_exteriorPower_map (b : Basis I R M) {k : ℕ} (hk : 1 ≤ k) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map k f) =
      LinearMap.det f ^ (Fintype.card I - 1).choose (k - 1) := by
  let b₀ : Basis (Fin (Fintype.card I)) R M := b.reindex (Fintype.equivFin I)
  rw [← LinearMap.det_toMatrix (b₀.exteriorPower k),
    b₀.toMatrix_exteriorPower_map_eq_compound, Matrix.det_compound _ hk,
    Fintype.card_fin, LinearMap.det_toMatrix b₀]

/-- Given a finite `R`-basis `b : Basis I R M` and `Fintype.card I < k`, the exterior-power
endomorphism `exteriorPower.map k f` has determinant `1`. -/
theorem det_exteriorPower_map_of_gt (b : Basis I R M) {k : ℕ} (hk : Fintype.card I < k)
    (f : Module.End R M) :
    LinearMap.det (exteriorPower.map k f) = 1 := by
  let b₀ : Basis (Fin (Fintype.card I)) R M := b.reindex (Fintype.equivFin I)
  rw [← LinearMap.det_toMatrix (b₀.exteriorPower k),
    b₀.toMatrix_exteriorPower_map_eq_compound, Matrix.det_compound_of_gt (by simpa using hk)]

/-- Given a finite `R`-basis `b : Basis I R M`, the top-degree exterior-power endomorphism
`exteriorPower.map (Fintype.card I) f` has determinant `LinearMap.det f`. -/
theorem det_exteriorPower_map_self (b : Basis I R M) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map (Fintype.card I) f) = LinearMap.det f := by
  let b₀ : Basis (Fin (Fintype.card I)) R M := b.reindex (Fintype.equivFin I)
  rw [← LinearMap.det_toMatrix (b₀.exteriorPower (Fintype.card I)),
    b₀.toMatrix_exteriorPower_map_eq_compound, Matrix.det_compound_self,
    LinearMap.det_toMatrix b₀]

omit [Fintype I] in
/-- Given a finite `R`-basis `b : Basis I R M`, the degree-`1` exterior-power endomorphism
`exteriorPower.map 1 f` has determinant `LinearMap.det f`. -/
theorem det_exteriorPower_map_one [Finite I] (b : Basis I R M) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map 1 f) = LinearMap.det f := by
  cases nonempty_fintype I
  rw [b.det_exteriorPower_map le_rfl f, Nat.sub_self, Nat.choose_zero_right, pow_one]

/-- Given a finite `R`-basis `b : Basis I R M` and `1 ≤ k ≤ Fintype.card I`, the exterior-power
endomorphism `exteriorPower.map k f` is a unit in `Module.End R (⋀[R]^k M)` if and only if `f` is
a unit in `Module.End R M`. -/
theorem isUnit_exteriorPower_map_iff (b : Basis I R M) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card I) (f : Module.End R M) :
    IsUnit (exteriorPower.map k f) ↔ IsUnit f := by
  classical
  let b₀ : Basis (Fin (Fintype.card I)) R M := b.reindex (Fintype.equivFin I)
  have hFreeM : Module.Free R M := Module.Free.of_basis b₀
  have hFinM : Module.Finite R M := Module.Finite.of_basis b₀
  have hFreeExt : Module.Free R (⋀[R]^k M) := Module.Free.of_basis (b₀.exteriorPower k)
  have hFinExt : Module.Finite R (⋀[R]^k M) := Module.Finite.of_basis (b₀.exteriorPower k)
  have hchoose_pos : 0 < (Fintype.card I - 1).choose (k - 1) := Nat.choose_pos (by omega)
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_isUnit_det,
    b.det_exteriorPower_map hk f, isUnit_pow_iff hchoose_pos.ne']

end ExteriorPower

/-! ### Coordinate-free tensor-product endomorphism determinants (basis-indexed) -/

section TensorProduct

variable {R M N I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Fintype I] [Fintype J]

/-- **Determinant of a tensor-product endomorphism (basis-indexed).** Given finite `R`-bases
`bM : Basis I R M` and `bN : Basis J R N` over any commutative ring `R`, for any endomorphisms
`f : Module.End R M` and `g : Module.End R N`,
`LinearMap.det (TensorProduct.map f g) =
  LinearMap.det f ^ Fintype.card J * LinearMap.det g ^ Fintype.card I`. -/
theorem det_tensorProduct_map (bM : Basis I R M) (bN : Basis J R N)
    (f : Module.End R M) (g : Module.End R N) :
    LinearMap.det (TensorProduct.map f g) =
      LinearMap.det f ^ Fintype.card J * LinearMap.det g ^ Fintype.card I := by
  classical
  rw [← LinearMap.det_toMatrix (bM.tensorProduct bN), TensorProduct.toMatrix_map,
    Matrix.det_kronecker, LinearMap.det_toMatrix bM, LinearMap.det_toMatrix bN]

omit [Fintype I] [Fintype J] in
/-- **Invertibility of a tensor-product endomorphism (basis-indexed).** Given finite nonempty
`R`-bases `bM : Basis I R M` and `bN : Basis J R N` over any commutative ring `R`, the
tensor-product endomorphism `TensorProduct.map f g` is a unit if and only if both `f` and `g` are
units. -/
theorem isUnit_tensorProduct_map_iff [Finite I] [Finite J] [Nonempty I] [Nonempty J]
    (bM : Basis I R M) (bN : Basis J R N)
    (f : Module.End R M) (g : Module.End R N) :
    IsUnit (TensorProduct.map f g) ↔ IsUnit f ∧ IsUnit g := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  have hFreeM : Module.Free R M := Module.Free.of_basis bM
  have hFinM : Module.Finite R M := Module.Finite.of_basis bM
  have hFreeN : Module.Free R N := Module.Free.of_basis bN
  have hFinN : Module.Finite R N := Module.Finite.of_basis bN
  have hFreeMN : Module.Free R (TensorProduct R M N) :=
    Module.Free.of_basis (bM.tensorProduct bN)
  have hFinMN : Module.Finite R (TensorProduct R M N) :=
    Module.Finite.of_basis (bM.tensorProduct bN)
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_isUnit_det, det_tensorProduct_map bM bN f g, IsUnit.mul_iff,
    isUnit_pow_iff Fintype.card_ne_zero, isUnit_pow_iff Fintype.card_ne_zero]

end TensorProduct

end Module.Basis

/-! ### Basis-free exterior-power and tensor-product endomorphism determinants -/

namespace LinearMap

section ExteriorPowerFree

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On any finitely generated free `R`-module `M`, the degree-`0` exterior-power endomorphism
`exteriorPower.map 0 f` has determinant `1`. -/
@[simp]
theorem det_exteriorPower_map_of_zero [Module.Free R M] [Module.Finite R M]
    (f : Module.End R M) :
    LinearMap.det (exteriorPower.map 0 f) = 1 := by
  classical
  exact (Module.Free.chooseBasis R M).det_exteriorPower_map_of_zero f

/-- On a finitely generated free `R`-module `M`, if `Module.finrank R M < k`, then
`LinearMap.det (exteriorPower.map k f) = 1`. -/
theorem det_exteriorPower_map_of_gt [Module.Free R M] [Module.Finite R M] {k : ℕ}
    (hk : Module.finrank R M < k) (f : Module.End R M) :
    LinearMap.det (exteriorPower.map k f) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have hk' : Fintype.card (Fin (Module.finrank R M)) < k := by simpa using hk
    exact (Module.finBasis R M).det_exteriorPower_map_of_gt hk' f

/-- On a finitely generated free `R`-module `M` with `1 ≤ k ≤ Module.finrank R M`, the
exterior-power endomorphism `exteriorPower.map k f` is a unit if and only if `f` is a unit. -/
theorem isUnit_exteriorPower_map_iff [Module.Free R M] [Module.Finite R M]
    {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ Module.finrank R M) (f : Module.End R M) :
    IsUnit (exteriorPower.map k f) ↔ IsUnit f := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton (⋀[R]^k M) := Module.subsingleton R (⋀[R]^k M)
    exact ⟨fun _ ↦ isUnit_of_subsingleton _, fun _ ↦ isUnit_of_subsingleton _⟩
  · have hkm' : k ≤ Fintype.card (Fin (Module.finrank R M)) := by simpa using hkm
    exact (Module.finBasis R M).isUnit_exteriorPower_map_iff hk hkm' f

end ExteriorPowerFree

section TensorProductFree

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- **Basis-free invertibility of tensor-product endomorphisms.** On finitely generated free
`R`-modules `M` and `N` of positive finite ranks (`1 ≤ Module.finrank R M` and
`1 ≤ Module.finrank R N`), `TensorProduct.map f g` is a unit if and only if both `f` and `g` are
units. -/
theorem isUnit_tensorProduct_map_iff [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    (hM : 1 ≤ Module.finrank R M) (hN : 1 ≤ Module.finrank R N)
    (f : Module.End R M) (g : Module.End R N) :
    IsUnit (TensorProduct.map f g) ↔ IsUnit f ∧ IsUnit g := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton N := Module.subsingleton R N
    have : Subsingleton (TensorProduct R M N) := Module.subsingleton R (TensorProduct R M N)
    exact ⟨fun _ ↦ ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩,
      fun _ ↦ isUnit_of_subsingleton _⟩
  · let bM := Module.finBasis R M
    let bN := Module.finBasis R N
    have : Nonempty (Fin (Module.finrank R M)) := ⟨⟨0, hM⟩⟩
    have : Nonempty (Fin (Module.finrank R N)) := ⟨⟨0, hN⟩⟩
    exact bM.isUnit_tensorProduct_map_iff bN f g

end TensorProductFree

end LinearMap

/-! ### Concrete non-vacuity witnesses over `ℤ` -/

section Witnesses

namespace Matrix

/-- Concrete `3 × 3` Sylvester–Franke witness over `ℤ`: `diagonal ![2, 3, 5]` has determinant
`30` and order-`2` compound determinant `30 ^ 2 = 900`, and is not a matrix unit over `ℤ`. -/
theorem det_compound_two_diagonal_int_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![2, 3, 5]
    A.det = 30 ∧ (A.compound 2).det = 900 ∧ ¬ IsUnit (A.compound 2) := by
  intro A
  have hdet : A.det = 30 := by
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num [A]
  have hcomp : (A.compound 2).det = 900 := by
    rw [det_compound A (by decide : 0 < 2), hdet, Fintype.card_fin]
    norm_num
  have hnot : ¬ IsUnit (A.compound 2) := by
    rw [isUnit_iff_isUnit_det, hcomp, Int.isUnit_iff]
    omega
  exact ⟨hdet, hcomp, hnot⟩

/-- Concrete `3 × 3` iterated-adjugate witness over `ℤ`: `diagonal ![2, 1, 1]` has determinant
`2`, double adjugate `2 • diagonal ![2, 1, 1]`, and `3`-fold iterated adjugate determinant
`2 ^ 8 = 256`. -/
theorem det_adjugate_iterate_int_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := diagonal ![2, 1, 1]
    A.det = 2 ∧ adjugate (adjugate A) = (2 : ℤ) • A ∧ (adjugate^[3] A).det = 256 := by
  intro A
  have hdet : A.det = 2 := by
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num [A]
  have hadj2 : adjugate (adjugate A) = (2 : ℤ) • A := by
    rw [adjugate_adjugate A (by simp), hdet, Fintype.card_fin]
    simp
  have hiter : (adjugate^[3] A).det = 256 := by
    rw [det_adjugate_iterate 3 A, hdet, Fintype.card_fin]
    norm_num
  exact ⟨hdet, hadj2, hiter⟩

end Matrix

namespace LinearMap

/-- Concrete exterior-square witness on `Fin 4 → ℤ`: scaling by `2` has determinant `16` and
acts on `⋀[ℤ]^2 (Fin 4 → ℤ)` with determinant `16 ^ 3 = 4096`. -/
theorem det_exteriorPower_two_int_witness :
    let f : Module.End ℤ (Fin 4 → ℤ) := (2 : ℤ) • 1
    LinearMap.det f = 16 ∧ LinearMap.det (exteriorPower.map 2 f) = 4096 ∧
      ¬ IsUnit (exteriorPower.map 2 f) := by
  intro f
  have hdet : LinearMap.det f = 16 := by
    change LinearMap.det ((2 : ℤ) • (LinearMap.id : Module.End ℤ (Fin 4 → ℤ))) = 16
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
    norm_num
  have hext : LinearMap.det (exteriorPower.map 2 f) = 4096 := by
    rw [(Pi.basisFun ℤ (Fin 4)).det_exteriorPower_map (by decide : 1 ≤ 2) f, hdet,
      Fintype.card_fin]
    norm_num
  have hnot : ¬ IsUnit (exteriorPower.map 2 f) := by
    rw [isUnit_exteriorPower_map_iff (by decide : 1 ≤ 2) (by simp) f, isUnit_iff_isUnit_det,
      hdet, Int.isUnit_iff]
    omega
  exact ⟨hdet, hext, hnot⟩

/-- Concrete positive and negative tensor-product endomorphism witnesses on
`(Fin 2 → ℤ) ⊗[ℤ] (Fin 3 → ℤ)`: exhibiting an invertible pair `(1, -1)` whose tensor
product is a unit of determinant `1` and a non-invertible pair `(2 • 1, 1)` whose tensor
product is a non-unit of determinant `64`. -/
theorem tensorProduct_map_int_witnesses :
    (∃ (f : Module.End ℤ (Fin 2 → ℤ)) (g : Module.End ℤ (Fin 3 → ℤ)),
      IsUnit (TensorProduct.map f g) ∧ LinearMap.det (TensorProduct.map f g) = 1) ∧
    (∃ (f : Module.End ℤ (Fin 2 → ℤ)) (g : Module.End ℤ (Fin 3 → ℤ)),
      ¬ IsUnit (TensorProduct.map f g) ∧ LinearMap.det (TensorProduct.map f g) = 64) := by
  let id₂ : Module.End ℤ (Fin 2 → ℤ) := 1
  let neg₃ : Module.End ℤ (Fin 3 → ℤ) := (-1 : ℤ) • 1
  let dbl₂ : Module.End ℤ (Fin 2 → ℤ) := (2 : ℤ) • 1
  let id₃ : Module.End ℤ (Fin 3 → ℤ) := 1
  refine ⟨⟨id₂, neg₃, ?_⟩, ⟨dbl₂, id₃, ?_⟩⟩
  · have hdet1 : LinearMap.det id₂ = 1 := LinearMap.det_id
    have hdet2 : LinearMap.det neg₃ = -1 := by
      change LinearMap.det ((-1 : ℤ) • (LinearMap.id : Module.End ℤ (Fin 3 → ℤ))) = -1
      rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
      norm_num
    have hdet_tp : LinearMap.det (TensorProduct.map id₂ neg₃) = 1 := by
      rw [det_tensorProductMap, hdet1, hdet2, Module.finrank_fin_fun, Module.finrank_fin_fun]
      norm_num
    have hneg : neg₃ = -1 := by simp [neg₃]
    have hunit : IsUnit (TensorProduct.map id₂ neg₃) := by
      rw [isUnit_tensorProduct_map_iff (by simp) (by simp), hneg]
      exact ⟨isUnit_one, IsUnit.neg isUnit_one⟩
    exact ⟨hunit, hdet_tp⟩
  · have hdet1 : LinearMap.det dbl₂ = 4 := by
      change LinearMap.det ((2 : ℤ) • (LinearMap.id : Module.End ℤ (Fin 2 → ℤ))) = 4
      rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
      norm_num
    have hdet2 : LinearMap.det id₃ = 1 := LinearMap.det_id
    have hdet_tp : LinearMap.det (TensorProduct.map dbl₂ id₃) = 64 := by
      rw [det_tensorProductMap, hdet1, hdet2, Module.finrank_fin_fun, Module.finrank_fin_fun]
      norm_num
    have hnot : ¬ IsUnit (TensorProduct.map dbl₂ id₃) := by
      rw [isUnit_tensorProduct_map_iff (by simp) (by simp), not_and_or]
      left
      rw [isUnit_iff_isUnit_det, hdet1, Int.isUnit_iff]
      omega
    exact ⟨hnot, hdet_tp⟩

end LinearMap

end Witnesses
