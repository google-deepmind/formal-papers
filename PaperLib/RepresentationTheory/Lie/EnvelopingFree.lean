module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Algebra.Lie.UniversalEnveloping.Subalgebra

import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Enveloping Power Commutation and Rank-One Enveloping-Free Lie Modules

Reusable algebra and representation-theory infrastructure for straightening powers of canonical
Lie generators in universal enveloping algebras and characterizing Lie modules that are free of
rank one over the universal enveloping algebra `U(H)` of an abelian Lie subalgebra `H ≤ L`:

1. **Enveloping-algebra non-triviality and power commutation calculus**
   (`UniversalEnvelopingAlgebra`): `instNontrivial` over nontrivial commutative rings, commuting
   powers (`ι_mul_ι_pow_of_lie_eq_zero`), `R`-scalar and `ℤ`-scalar weight-shift power commutation
   (`ι_mul_ι_pow_of_lie_eq_smul`, `ι_mul_ι_pow_of_lie_left_eq_smul`,
   `ι_pow_mul_ι_of_lie_left_eq_smul`, `ι_mul_ι_pow_of_lie_eq_zsmul`,
   `ι_mul_ι_pow_of_lie_left_eq_zsmul`, `ι_pow_mul_ι_of_lie_left_eq_zsmul`), and characteristic-free
   first- and second-order nilpotent derivation straightening (`ι_mul_ι_pow_of_lie_commute`,
   `ι_mul_ι_pow_of_lie_two_step`).
2. **Subalgebra enveloping action and rank-one `U(H)`-free Lie modules** (`LieModule`):
   compatibility of `TauCeti.UniversalEnvelopingAlgebra.asModule R H M` with
   `TauCeti.UniversalEnvelopingAlgebra.map R H.incl` and `envelopingSubalgebra R H`, monomial
   action evaluation, `U(H)`-linear isomorphism and freeness constructors, and the four-way
   rank-one equivalence.
3. **First-order partial-derivative decompositions and morphism rigidity** (`LieModule`):
   `MvPolynomial.pderiv` commutator decomposition and multiplicative rigidity of `L`-module
   homomorphisms and equivalences.
4. **Affine-line shift module benchmarks** (`LieModule`): rank-one positive and rank-two negative
   `U(H)`-free Lie module witnesses over `TauCeti.LieAlgebra.AffineLine ℚ`.

## Main declarations

* `UniversalEnvelopingAlgebra.instNontrivial`, `ι_mul_ι_pow_of_lie_eq_zero`,
  `ι_mul_ι_pow_of_lie_eq_smul`, `ι_mul_ι_pow_of_lie_left_eq_smul`,
  `ι_pow_mul_ι_of_lie_left_eq_smul`, `ι_mul_ι_pow_of_lie_eq_zsmul`,
  `ι_mul_ι_pow_of_lie_left_eq_zsmul`, `ι_pow_mul_ι_of_lie_left_eq_zsmul`,
  `ι_mul_ι_pow_of_lie_commute`, `ι_mul_ι_pow_of_lie_two_step`.
* `LieModule.representation_subalgebra_eq_comp_map`, `asModule_subalgebra_smul_eq`,
  `mem_span_singleton_asModule_subalgebra_iff`, `apply_eq_mvPolynomialEquiv_smul_apply_one`,
  `apply_monomial_eq_finsuppProd_smul_apply_one`, `linearEquivOfMvPolynomialEquiv`,
  `free_of_mvPolynomial_equiv`, `finrank_eq_one_of_mvPolynomial_equiv`,
  `free_and_finrank_eq_one_of_mvPolynomial_equiv`,
  `free_and_finrank_eq_one_iff_nonempty_basis_unit`,
  `free_and_finrank_eq_one_iff_nonempty_linearEquiv`,
  `free_and_finrank_eq_one_iff_exists_mvPolynomial_equiv`.
* `LieModule.mvPolynomial_apply_eq_mul_add_sum_pderiv`, `apply_lie_eq_mul_add_sum_pderiv`,
  `apply_eq_mul_apply_one_of_lieModuleHom`, `isUnit_apply_one_of_lieModuleEquiv`,
  `exists_units_eq_smul_of_lieModuleEquiv`.
* `LieModule.affineLineDilationSubalgebra`, `affineLineDilationBasis`, `AffineLineShiftModule`,
  `free_affineLineShiftModule_rat`, `finrank_affineLineShiftModule_rat`,
  `not_isTrivial_affineLineShiftModule_rat`, `free_prod_affineLineShiftModule_rat`,
  `finrank_prod_affineLineShiftModule_rat`, `finrank_prod_affineLineShiftModule_rat_ne_one`.

## References

* Jiajia Wen, Zhongyin Xu, Yanyong Hong, *Non-weight modules over a Schr{\"o}dinger-Virasoro
  type algebra*, arXiv:2208.02636 (2022) (source licensed under CC0 1.0).
-/

public section

universe u v w w₁ w₂

/-! ### 1. Enveloping-algebra non-triviality and power commutation calculus -/

namespace UniversalEnvelopingAlgebra

section CommRing

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over a nontrivial commutative ring `R`, the universal enveloping algebra `U(L)` of any Lie
algebra `L` is nontrivial, witnessed by lifting `0 : L →ₗ⁅R⁆ R` to `U(L) →ₐ[R] R`. -/
scoped instance instNontrivial [Nontrivial R] : Nontrivial (UniversalEnvelopingAlgebra R L) :=
  RingHom.domain_nontrivial (lift R (0 : L →ₗ⁅R⁆ R)).toRingHom

/-- Binary commutator straightening in `U(L)`: `ι R x * ι R y = ι R y * ι R x + ι R ⁅x, y⁆`. -/
private theorem ι_mul_ι_eq_add_lie (x y : L) :
    ι R x * ι R y = ι R y * ι R x + ι R ⁅x, y⁆ := by
  have h := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
    (AlgHom.id R (UniversalEnvelopingAlgebra R L)) x y
  simp only [AlgHom.id_apply] at h
  rw [← h]; abel

/-- If `⁅x, y⁆ = 0` in `L`, then `ι R x` commutes with every power `ι R y ^ i` in `U(L)`. -/
theorem ι_mul_ι_pow_of_lie_eq_zero {x y : L} (hxy : ⁅x, y⁆ = 0) (i : ℕ) :
    ι R x * ι R y ^ i = ι R y ^ i * ι R x :=
  ((TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero
    (AlgHom.id R (UniversalEnvelopingAlgebra R L)) hxy).pow_right i).eq

/-- Semisimple weight power commutation in `U(L)`: if `⁅x, h⁆ = c • x` for `c : R`, then moving
`ι R x` past `ι R h ^ i` shifts `ι R h` by `algebraMap R _ c`. -/
theorem ι_mul_ι_pow_of_lie_eq_smul {x h : L} {c : R} (hx : ⁅x, h⁆ = c • x) (i : ℕ) :
    ι R x * ι R h ^ i =
      (ι R h + algebraMap R (UniversalEnvelopingAlgebra R L) c) ^ i * ι R x := by
  have hstep : ι R x * ι R h =
      (ι R h + algebraMap R (UniversalEnvelopingAlgebra R L) c) * ι R x := by
    rw [ι_mul_ι_eq_add_lie, hx, map_smul, Algebra.smul_def, add_mul]
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hstep, ← mul_assoc, ← pow_succ]

/-- Left-bracket semisimple weight power commutation in `U(L)`: if `⁅h, x⁆ = c • x` for `c : R`,
then `ι R x * ι R h ^ i = (ι R h - algebraMap R _ c) ^ i * ι R x`. -/
theorem ι_mul_ι_pow_of_lie_left_eq_smul {x h : L} {c : R} (hx : ⁅h, x⁆ = c • x) (i : ℕ) :
    ι R x * ι R h ^ i =
      (ι R h - algebraMap R (UniversalEnvelopingAlgebra R L) c) ^ i * ι R x := by
  have hx' : ⁅x, h⁆ = (-c) • x := by rw [← lie_skew, hx, neg_smul]
  simpa [map_neg, sub_eq_add_neg] using ι_mul_ι_pow_of_lie_eq_smul hx' i

/-- Right-moving semisimple weight power commutation in `U(L)`: if `⁅h, x⁆ = c • x` for `c : R`,
then `ι R h ^ i * ι R x = ι R x * (ι R h + algebraMap R _ c) ^ i`. -/
theorem ι_pow_mul_ι_of_lie_left_eq_smul {x h : L} {c : R} (hx : ⁅h, x⁆ = c • x) (i : ℕ) :
    ι R h ^ i * ι R x =
      ι R x * (ι R h + algebraMap R (UniversalEnvelopingAlgebra R L) c) ^ i := by
  have hstep : ι R h * ι R x =
      ι R x * (ι R h + algebraMap R (UniversalEnvelopingAlgebra R L) c) := by
    rw [ι_mul_ι_eq_add_lie, hx, map_smul, mul_add, Algebra.smul_def, ← Algebra.commutes]
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hstep, mul_assoc, ← pow_succ']

/-- Integral weight power commutation in `U(L)`: if `⁅x, h⁆ = c • x` for `c : ℤ`, then
`ι R x * ι R h ^ i = (ι R h + c) ^ i * ι R x`. -/
theorem ι_mul_ι_pow_of_lie_eq_zsmul {x h : L} {c : ℤ} (hx : ⁅x, h⁆ = c • x) (i : ℕ) :
    ι R x * ι R h ^ i = (ι R h + (c : UniversalEnvelopingAlgebra R L)) ^ i * ι R x := by
  have hx' : ⁅x, h⁆ = (c : R) • x := by rwa [Int.cast_smul_eq_zsmul]
  simpa using ι_mul_ι_pow_of_lie_eq_smul hx' i

/-- Left-bracket integral weight power commutation in `U(L)`: if `⁅h, x⁆ = c • x` for `c : ℤ`,
then `ι R x * ι R h ^ i = (ι R h - c) ^ i * ι R x`. -/
theorem ι_mul_ι_pow_of_lie_left_eq_zsmul {x h : L} {c : ℤ} (hx : ⁅h, x⁆ = c • x) (i : ℕ) :
    ι R x * ι R h ^ i = (ι R h - (c : UniversalEnvelopingAlgebra R L)) ^ i * ι R x := by
  have hx' : ⁅h, x⁆ = (c : R) • x := by rwa [Int.cast_smul_eq_zsmul]
  simpa using ι_mul_ι_pow_of_lie_left_eq_smul hx' i

/-- Right-moving integral weight power commutation in `U(L)`: if `⁅h, x⁆ = c • x` for `c : ℤ`,
then `ι R h ^ i * ι R x = ι R x * (ι R h + c) ^ i`. -/
theorem ι_pow_mul_ι_of_lie_left_eq_zsmul {x h : L} {c : ℤ} (hx : ⁅h, x⁆ = c • x) (i : ℕ) :
    ι R h ^ i * ι R x = ι R x * (ι R h + (c : UniversalEnvelopingAlgebra R L)) ^ i := by
  have hx' : ⁅h, x⁆ = (c : R) • x := by rwa [Int.cast_smul_eq_zsmul]
  simpa using ι_pow_mul_ι_of_lie_left_eq_smul hx' i

/-- One-step nilpotent derivation formula in `U(L)`: if `⁅x, y⁆ = u` and `⁅y, u⁆ = 0`, then
`ι R x * ι R y ^ i = ι R y ^ i * ι R x + i • (ι R y ^ (i - 1) * ι R u)` for all `i : ℕ`. -/
theorem ι_mul_ι_pow_of_lie_commute {x y u : L} (hxy : ⁅x, y⁆ = u) (hyu : ⁅y, u⁆ = 0) (i : ℕ) :
    ι R x * ι R y ^ i = ι R y ^ i * ι R x + i • (ι R y ^ (i - 1) * ι R u) := by
  have hxy' : ι R x * ι R y = ι R y * ι R x + ι R u := by rw [ι_mul_ι_eq_add_lie, hxy]
  have huy : ι R u * ι R y = ι R y * ι R u := by
    have h0 : ⁅u, y⁆ = 0 := by rw [← lie_skew, hyu, neg_zero]
    exact (TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero
      (AlgHom.id R (UniversalEnvelopingAlgebra R L)) h0).eq
  induction i with
  | zero => simp
  | succ i ih =>
    cases i with
    | zero => simpa using hxy'
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc
        ι R x * ι R y ^ (m + 2)
            = (ι R x * ι R y ^ (m + 1)) * ι R y := by rw [pow_succ, ← mul_assoc]
        _ = (ι R y ^ (m + 1) * ι R x + (m + 1) • (ι R y ^ m * ι R u)) * ι R y := by rw [ih]
        _ = ι R y ^ (m + 1) * (ι R x * ι R y) +
              (m + 1) • (ι R y ^ m * (ι R u * ι R y)) := by
              rw [add_mul, mul_assoc, smul_mul_assoc, mul_assoc]
        _ = ι R y ^ (m + 1) * (ι R y * ι R x + ι R u) +
              (m + 1) • (ι R y ^ m * (ι R y * ι R u)) := by rw [hxy', huy]
        _ = ι R y ^ (m + 2) * ι R x +
              (ι R y ^ (m + 1) * ι R u + (m + 1) • (ι R y ^ (m + 1) * ι R u)) := by
              rw [mul_add, ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ, add_assoc]
        _ = ι R y ^ (m + 2) * ι R x + (m + 2) • (ι R y ^ (m + 1) * ι R u) := by
              rw [← succ_nsmul']

/-- Two-step nilpotent derivation formula in `U(L)`: if `⁅x, y⁆ = u`, `⁅u, y⁆ = w`, and
`⁅y, w⁆ = 0`, then
`ι R x * ι R y ^ i = ι R y ^ i * ι R x + i • (ι R y ^ (i - 1) * ι R u) +
  Nat.choose i 2 • (ι R y ^ (i - 2) * ι R w)` for all `i : ℕ`. -/
theorem ι_mul_ι_pow_of_lie_two_step {x y u w : L} (hxy : ⁅x, y⁆ = u) (huy : ⁅u, y⁆ = w)
    (hyw : ⁅y, w⁆ = 0) (i : ℕ) :
    ι R x * ι R y ^ i =
      ι R y ^ i * ι R x + i • (ι R y ^ (i - 1) * ι R u) +
        Nat.choose i 2 • (ι R y ^ (i - 2) * ι R w) := by
  have hxy' : ι R x * ι R y = ι R y * ι R x + ι R u := by rw [ι_mul_ι_eq_add_lie, hxy]
  have huy' : ι R u * ι R y = ι R y * ι R u + ι R w := by rw [ι_mul_ι_eq_add_lie, huy]
  have hwy : ι R w * ι R y = ι R y * ι R w := by
    have h0 : ⁅w, y⁆ = 0 := by rw [← lie_skew, hyw, neg_zero]
    exact (TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero
      (AlgHom.id R (UniversalEnvelopingAlgebra R L)) h0).eq
  induction i with
  | zero => simp
  | succ i ih =>
    cases i with
    | zero => simpa using hxy'
    | succ m =>
      cases m with
      | zero =>
        change ι R x * ι R y ^ 2 = ι R y ^ 2 * ι R x + 2 • (ι R y ^ 1 * ι R u) +
          1 • (ι R y ^ 0 * ι R w)
        rw [pow_one, pow_zero, one_mul, one_smul]
        calc
          ι R x * ι R y ^ 2
              = (ι R x * ι R y) * ι R y := by rw [sq, ← mul_assoc]
          _ = (ι R y * ι R x + ι R u) * ι R y := by rw [hxy']
          _ = ι R y * (ι R y * ι R x + ι R u) + (ι R y * ι R u + ι R w) := by
                rw [add_mul, mul_assoc, hxy', huy']
          _ = ι R y ^ 2 * ι R x + (ι R y * ι R u + ι R y * ι R u) + ι R w := by
                rw [mul_add, ← mul_assoc, ← sq]; abel
          _ = ι R y ^ 2 * ι R x + 2 • (ι R y * ι R u) + ι R w := by rw [← two_nsmul]
      | succ k =>
        change ι R x * ι R y ^ (k + 2) = ι R y ^ (k + 2) * ι R x +
          (k + 2) • (ι R y ^ (k + 1) * ι R u) +
          Nat.choose (k + 2) 2 • (ι R y ^ k * ι R w) at ih
        change ι R x * ι R y ^ (k + 3) = ι R y ^ (k + 3) * ι R x +
          (k + 3) • (ι R y ^ (k + 2) * ι R u) +
          Nat.choose (k + 3) 2 • (ι R y ^ (k + 1) * ι R w)
        have hchoose : Nat.choose (k + 3) 2 = (k + 2) + Nat.choose (k + 2) 2 := by
          simpa [Nat.choose_one_right] using Nat.choose_succ_succ (k + 2) 1
        calc
          ι R x * ι R y ^ (k + 3)
              = (ι R x * ι R y ^ (k + 2)) * ι R y := by rw [pow_succ, ← mul_assoc]
          _ = (ι R y ^ (k + 2) * ι R x + (k + 2) • (ι R y ^ (k + 1) * ι R u) +
                Nat.choose (k + 2) 2 • (ι R y ^ k * ι R w)) * ι R y := by rw [ih]
          _ = ι R y ^ (k + 2) * (ι R x * ι R y) +
                (k + 2) • (ι R y ^ (k + 1) * (ι R u * ι R y)) +
                Nat.choose (k + 2) 2 • (ι R y ^ k * (ι R w * ι R y)) := by
                simp only [add_mul, mul_assoc, smul_mul_assoc]
          _ = ι R y ^ (k + 2) * (ι R y * ι R x + ι R u) +
                (k + 2) • (ι R y ^ (k + 1) * (ι R y * ι R u + ι R w)) +
                Nat.choose (k + 2) 2 • (ι R y ^ k * (ι R y * ι R w)) := by
                rw [hxy', huy', hwy]
          _ = ι R y ^ (k + 3) * ι R x +
                (ι R y ^ (k + 2) * ι R u + (k + 2) • (ι R y ^ (k + 2) * ι R u)) +
                ((k + 2) • (ι R y ^ (k + 1) * ι R w) +
                  Nat.choose (k + 2) 2 • (ι R y ^ (k + 1) * ι R w)) := by
                simp only [mul_add, smul_add, ← mul_assoc, ← pow_succ]; abel
          _ = ι R y ^ (k + 3) * ι R x + (k + 3) • (ι R y ^ (k + 2) * ι R u) +
                Nat.choose (k + 3) 2 • (ι R y ^ (k + 1) * ι R w) := by
                rw [← succ_nsmul', ← add_nsmul, ← hchoose]

end CommRing

end UniversalEnvelopingAlgebra

/-! ### 2. Abelian subalgebra polynomial action and rank-one `U(H)`-free Lie modules -/

namespace LieModule

open TauCeti.UniversalEnvelopingAlgebra (representation representation_ι_apply map_representation
  asModule asModule_smul_def asModule_ι_smul isScalarTower_asModule induction_ι
  envelopingSubalgebra mem_envelopingSubalgebra_iff mvPolynomialEquiv mvPolynomialEquiv_X
  mvPolynomialEquiv_symm_ι)

section SubalgebraCompatibility

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] asModule isScalarTower_asModule

/-- For any Lie subalgebra `H ≤ L`, the enveloping representation of `U(H)` on `M` factors
through `TauCeti.UniversalEnvelopingAlgebra.map R H.incl : U(H) →ₐ[R] U(L)`. -/
theorem representation_subalgebra_eq_comp_map (H : LieSubalgebra R L) :
    representation R H M =
      (representation R L M).comp (TauCeti.UniversalEnvelopingAlgebra.map R H.incl) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext h m
  simp only [AlgHom.coe_toLieHom, LieHom.comp_apply, AlgHom.comp_apply,
    TauCeti.UniversalEnvelopingAlgebra.map_ι, representation_ι_apply,
    LieSubalgebra.coe_incl, LieSubalgebra.coe_bracket_of_module]

/-- Compatibility of `TauCeti.UniversalEnvelopingAlgebra.asModule R H M` with
`TauCeti.UniversalEnvelopingAlgebra.map R H.incl`: an element `u : U(H)` acts on `m : M` via the
ambient `U(L)`-representation evaluated at `map R H.incl u`. -/
theorem asModule_subalgebra_smul_eq {H : LieSubalgebra R L}
    (u : UniversalEnvelopingAlgebra R H) (m : M) :
    u • m = representation R L M (TauCeti.UniversalEnvelopingAlgebra.map R H.incl u) m := by
  rw [asModule_smul_def, representation_subalgebra_eq_comp_map H, AlgHom.comp_apply]

/-- A vector `x : M` lies in the cyclic `U(H)`-submodule generated by `m : M` if and only if `x`
lies in the orbit of `m` under `envelopingSubalgebra R H ⊆ U(L)`. -/
theorem mem_span_singleton_asModule_subalgebra_iff (H : LieSubalgebra R L) (m x : M) :
    x ∈ Submodule.span (UniversalEnvelopingAlgebra R H) {m} ↔
      ∃ w ∈ envelopingSubalgebra R H, representation R L M w m = x := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨TauCeti.UniversalEnvelopingAlgebra.map R H.incl u,
      (mem_envelopingSubalgebra_iff R).mpr ⟨u, rfl⟩, (asModule_subalgebra_smul_eq u m).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_envelopingSubalgebra_iff R).mp hw
    exact ⟨u, asModule_subalgebra_smul_eq u m⟩

end SubalgebraCompatibility

section AbelianRankOne

open scoped UniversalEnvelopingAlgebra

variable {R : Type u} {L : Type v} {M : Type w} {κ : Type w₁}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable {H : LieSubalgebra R L} [IsLieAbelian H]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

attribute [local instance] asModule isScalarTower_asModule

/-- Any `R`-linear map `f : MvPolynomial κ R →ₗ[R] M` intertwining multiplication by `X k` with
the Lie action of `b k` agrees with the `U(H)`-action of `mvPolynomialEquiv R H b` on `f 1`. -/
theorem apply_eq_mvPolynomialEquiv_smul_apply_one (b : Module.Basis κ R H)
    (f : MvPolynomial κ R →ₗ[R] M)
    (hf : ∀ (k : κ) (p : MvPolynomial κ R), f (MvPolynomial.X k * p) = ⁅(b k : L), f p⁆)
    (p : MvPolynomial κ R) :
    f p = (mvPolynomialEquiv R H b p) • f 1 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (MvPolynomial.C c : MvPolynomial κ R) = c • 1 := by
      rw [MvPolynomial.smul_eq_C_mul, mul_one]
    rw [hc, map_smul, map_smul, map_one (mvPolynomialEquiv R H b), smul_one_smul]
  | add p q hp hq =>
    rw [map_add, map_add, add_smul, hp, hq]
  | mul_X p k ih =>
    rw [mul_comm p (MvPolynomial.X k), hf k p, ih, ← LieSubalgebra.coe_bracket_of_module,
      ← asModule_ι_smul R H M (b k), ← mul_smul, ← mvPolynomialEquiv_X R H b k, ← map_mul]

/-- Explicit monomial evaluation for any `R`-linear map `f : MvPolynomial κ R →ₗ[R] M`
intertwining multiplication by `X k` with the Lie action of `b k`. -/
theorem apply_monomial_eq_finsuppProd_smul_apply_one (b : Module.Basis κ R H)
    (f : MvPolynomial κ R →ₗ[R] M)
    (hf : ∀ (k : κ) (p : MvPolynomial κ R), f (MvPolynomial.X k * p) = ⁅(b k : L), f p⁆)
    (s : κ →₀ ℕ) (c : R) :
    f (MvPolynomial.monomial s c) =
      c • (s.prod fun k n ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ n) • f 1 := by
  rw [apply_eq_mvPolynomialEquiv_smul_apply_one b f hf, MvPolynomial.monomial_eq,
    ← MvPolynomial.smul_eq_C_mul, map_smul, smul_assoc, map_finsuppProd]
  simp only [map_pow, mvPolynomialEquiv_X]

/-- Given an `R`-linear isomorphism `e : M ≃ₗ[R] MvPolynomial κ R` under which `b k` acts as
multiplication by `X k`, transport along `mvPolynomialEquiv R H b` produces a canonical
`U(H)`-linear isomorphism `U(H) ≃ₗ[U(H)] M`. -/
noncomputable def linearEquivOfMvPolynomialEquiv (b : Module.Basis κ R H)
    (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅(b k : L), x⁆ = MvPolynomial.X k * e x) :
    UniversalEnvelopingAlgebra R H ≃ₗ[UniversalEnvelopingAlgebra R H] M :=
  let ψ : UniversalEnvelopingAlgebra R H ≃ₗ[R] M :=
    (mvPolynomialEquiv R H b).symm.toLinearEquiv.trans e.symm
  have hsymm : ∀ (k : κ) (p : MvPolynomial κ R),
      e.symm (MvPolynomial.X k * p) = ⁅(b k : L), e.symm p⁆ := fun k p ↦ by
    apply e.injective; rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hmul : ∀ (u v : UniversalEnvelopingAlgebra R H), ψ (u * v) = u • ψ v := by
    intro u
    induction u using induction_ι R H with
    | ι h =>
      intro v
      let lhs : H →ₗ[R] M :=
        { toFun := fun y ↦ ψ (UniversalEnvelopingAlgebra.ι R y * v)
          map_add' := fun y₁ y₂ ↦ by rw [map_add, add_mul, map_add]
          map_smul' := fun r y ↦ by rw [map_smul, smul_mul_assoc, map_smul]; rfl }
      let rhs : H →ₗ[R] M :=
        { toFun := fun y ↦ (UniversalEnvelopingAlgebra.ι R y :
              UniversalEnvelopingAlgebra R H) • ψ v
          map_add' := fun y₁ y₂ ↦ by rw [map_add, add_smul]
          map_smul' := fun r y ↦ by rw [map_smul, smul_assoc]; rfl }
      have hlr : lhs = rhs := b.ext fun k ↦ by
        simp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk, ψ, LinearEquiv.trans_apply,
          AlgEquiv.toLinearEquiv_apply, map_mul, mvPolynomialEquiv_symm_ι, hsymm,
          asModule_ι_smul R H M, LieSubalgebra.coe_bracket_of_module]
      exact DFunLike.congr_fun hlr h
    | algebraMap r =>
      intro v
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_one_smul]
    | add u₁ u₂ ih₁ ih₂ => intro v; rw [add_mul, map_add, ih₁, ih₂, add_smul]
    | mul u₁ u₂ ih₁ ih₂ => intro v; rw [mul_assoc, ih₁, ih₂, mul_smul]
  { ψ with map_smul' := fun u v ↦ hmul u v }

/-- Explicit unfolding of `LieModule.linearEquivOfMvPolynomialEquiv`. -/
theorem linearEquivOfMvPolynomialEquiv_def (b : Module.Basis κ R H)
    (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅(b k : L), x⁆ = MvPolynomial.X k * e x)
    (u : UniversalEnvelopingAlgebra R H) :
    linearEquivOfMvPolynomialEquiv b e he u = e.symm ((mvPolynomialEquiv R H b).symm u) := by
  rfl

@[simp]
theorem linearEquivOfMvPolynomialEquiv_apply (b : Module.Basis κ R H)
    (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅(b k : L), x⁆ = MvPolynomial.X k * e x)
    (u : UniversalEnvelopingAlgebra R H) :
    linearEquivOfMvPolynomialEquiv b e he u = e.symm ((mvPolynomialEquiv R H b).symm u) := by
  rfl

@[simp]
theorem linearEquivOfMvPolynomialEquiv_symm_apply (b : Module.Basis κ R H)
    (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅(b k : L), x⁆ = MvPolynomial.X k * e x)
    (m : M) :
    (linearEquivOfMvPolynomialEquiv b e he).symm m = mvPolynomialEquiv R H b (e m) := by
  rfl

/-- Standard `H`-action constructor for `U(H)`-freeness: if `e : M ≃ₗ[R] MvPolynomial κ R`
intertwines the Lie action of `b k` with multiplication by `X k`, then `M` is free over `U(H)`. -/
theorem free_of_mvPolynomial_equiv (b : Module.Basis κ R H)
    (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅(b k : L), x⁆ = MvPolynomial.X k * e x) :
    Module.Free (UniversalEnvelopingAlgebra R H) M :=
  Module.Free.of_equiv (linearEquivOfMvPolynomialEquiv b e he)

/-- Standard `H`-action constructor for rank one: over a nontrivial commutative ring `R`, if
`e : M ≃ₗ[R] MvPolynomial κ R` intertwines the Lie action of `b k` with multiplication by `X k`,
then `M` has `U(H)`-rank equal to `1`. -/
theorem finrank_eq_one_of_mvPolynomial_equiv [Nontrivial R] (b : Module.Basis κ R H)
    (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅(b k : L), x⁆ = MvPolynomial.X k * e x) :
    Module.finrank (UniversalEnvelopingAlgebra R H) M = 1 := by
  have : Module.Free (UniversalEnvelopingAlgebra R H) M := free_of_mvPolynomial_equiv b e he
  exact Module.nonempty_linearEquiv_iff_finrank_eq_one.mp
    ⟨linearEquivOfMvPolynomialEquiv b e he⟩

/-- Combined `U(H)`-freeness and rank-one constructor from polynomial coordinates `M ≃ₗ[R] R[X]`. -/
theorem free_and_finrank_eq_one_of_mvPolynomial_equiv [Nontrivial R] (b : Module.Basis κ R H)
    (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅(b k : L), x⁆ = MvPolynomial.X k * e x) :
    Module.Free (UniversalEnvelopingAlgebra R H) M ∧
      Module.finrank (UniversalEnvelopingAlgebra R H) M = 1 :=
  ⟨free_of_mvPolynomial_equiv b e he, finrank_eq_one_of_mvPolynomial_equiv b e he⟩

/-- Over a nontrivial commutative ring `R`, a Lie module `M` is free of finite rank `1` over
`U(H)` if and only if `M` admits a `Unit`-indexed `U(H)`-basis. -/
theorem free_and_finrank_eq_one_iff_nonempty_basis_unit [Nontrivial R] :
    Module.Free (UniversalEnvelopingAlgebra R H) M ∧
      Module.finrank (UniversalEnvelopingAlgebra R H) M = 1 ↔
      Nonempty (Module.Basis Unit (UniversalEnvelopingAlgebra R H) M) := by
  constructor
  · rintro ⟨hFree, hFin⟩; exact ⟨Module.basisUnique Unit hFin⟩
  · rintro ⟨b₀⟩
    refine ⟨Module.Free.of_basis b₀, ?_⟩
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_unit]

/-- Over a nontrivial commutative ring `R`, a Lie module `M` is free of finite rank `1` over
`U(H)` if and only if `M` is `U(H)`-linearly isomorphic to `U(H)`. -/
theorem free_and_finrank_eq_one_iff_nonempty_linearEquiv [Nontrivial R] :
    Module.Free (UniversalEnvelopingAlgebra R H) M ∧
      Module.finrank (UniversalEnvelopingAlgebra R H) M = 1 ↔
      Nonempty (UniversalEnvelopingAlgebra R H ≃ₗ[UniversalEnvelopingAlgebra R H] M) := by
  constructor
  · rintro ⟨hFree, hFin⟩; exact Module.nonempty_linearEquiv_of_finrank_eq_one hFin
  · rintro ⟨e⟩
    have : Module.Free (UniversalEnvelopingAlgebra R H) M := Module.Free.of_equiv e
    exact ⟨this, Module.nonempty_linearEquiv_iff_finrank_eq_one.mp ⟨e⟩⟩

/-- Over a nontrivial commutative ring `R`, a Lie module `M` is free of finite rank `1` over
`U(H)` (for an abelian Lie subalgebra `H ≤ L` with `R`-basis `b`) if and only if there exists an
`R`-linear equivalence `e : MvPolynomial κ R ≃ₗ[R] M` sending multiplication by `X k` to the Lie
bracket with `b k`. -/
theorem free_and_finrank_eq_one_iff_exists_mvPolynomial_equiv [Nontrivial R]
    (b : Module.Basis κ R H) :
    Module.Free (UniversalEnvelopingAlgebra R H) M ∧
      Module.finrank (UniversalEnvelopingAlgebra R H) M = 1 ↔
      ∃ e : MvPolynomial κ R ≃ₗ[R] M,
        ∀ (k : κ) (p : MvPolynomial κ R), e (MvPolynomial.X k * p) = ⁅(b k : L), e p⁆ := by
  rw [free_and_finrank_eq_one_iff_nonempty_linearEquiv]
  constructor
  · rintro ⟨ψ⟩
    let e : MvPolynomial κ R ≃ₗ[R] M :=
      (mvPolynomialEquiv R H b).toLinearEquiv.trans (ψ.restrictScalars R)
    refine ⟨e, fun k p ↦ ?_⟩
    have hmul : mvPolynomialEquiv R H b (MvPolynomial.X k * p) =
        UniversalEnvelopingAlgebra.ι R (b k) * mvPolynomialEquiv R H b p := by
      rw [map_mul, mvPolynomialEquiv_X]
    calc
      e (MvPolynomial.X k * p)
          = ψ (mvPolynomialEquiv R H b (MvPolynomial.X k * p)) := rfl
      _ = ψ (UniversalEnvelopingAlgebra.ι R (b k) • mvPolynomialEquiv R H b p) := by
            rw [hmul, smul_eq_mul]
      _ = UniversalEnvelopingAlgebra.ι R (b k) • ψ (mvPolynomialEquiv R H b p) :=
            ψ.map_smul _ _
      _ = ⁅(b k : L), ψ (mvPolynomialEquiv R H b p)⁆ := by
            rw [asModule_ι_smul R H M, LieSubalgebra.coe_bracket_of_module]
      _ = ⁅(b k : L), e p⁆ := rfl
  · rintro ⟨e, he⟩
    refine ⟨linearEquivOfMvPolynomialEquiv b e.symm fun k x ↦ ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]

end AbelianRankOne

/-! ### 3. First-order partial-derivative decompositions and morphism rigidity -/

section PDerivDecomposition

variable {R : Type u} {L : Type v} {κ : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]

omit [LieRing L] [LieAlgebra R L] in
/-- Any `R`-linear endomorphism `D` of `MvPolynomial κ R` (`κ` finite) whose commutator with
multiplication by `X k` is scalar multiplication by `c k` decomposes uniquely as multiplication by
`D 1` plus the constant-coefficient derivation `∑ k, c k • MvPolynomial.pderiv k`. -/
theorem mvPolynomial_apply_eq_mul_add_sum_pderiv [Fintype κ]
    (D : MvPolynomial κ R →ₗ[R] MvPolynomial κ R) (c : κ → R)
    (hD : ∀ (k : κ) (p : MvPolynomial κ R),
      D (MvPolynomial.X k * p) - MvPolynomial.X k * D p = c k • p)
    (p : MvPolynomial κ R) :
    D p = p * D 1 + ∑ k : κ, c k • MvPolynomial.pderiv k p := by
  classical
  let dc : MvPolynomial κ R →ₗ[R] MvPolynomial κ R :=
    ∑ k : κ, c k • (MvPolynomial.pderiv k).toLinearMap
  let Δ : MvPolynomial κ R →ₗ[R] MvPolynomial κ R := D - dc
  have hdc1 : dc 1 = 0 := by simp [dc]
  have hdccomm : ∀ (k : κ) (q : MvPolynomial κ R),
      dc (MvPolynomial.X k * q) - MvPolynomial.X k * dc q = c k • q := by
    intro k q
    simp only [dc, LinearMap.sum_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
      MvPolynomial.pderiv_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_add, mul_smul_comm,
      add_sub_cancel_right, MvPolynomial.pderiv_X, Pi.single_apply, ite_mul, one_mul, zero_mul,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hΔcomm : ∀ (k : κ) (q : MvPolynomial κ R),
      Δ (MvPolynomial.X k * q) = MvPolynomial.X k * Δ q := by
    intro k q
    have hsub : (D (MvPolynomial.X k * q) - MvPolynomial.X k * D q) -
        (dc (MvPolynomial.X k * q) - MvPolynomial.X k * dc q) = 0 := by
      rw [hD k q, hdccomm k q, sub_self]
    simp only [Δ, LinearMap.sub_apply, mul_sub]
    linear_combination hsub
  have hΔ : ∀ q : MvPolynomial κ R, Δ q = q * Δ 1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      have hr : (MvPolynomial.C r : MvPolynomial κ R) = r • 1 := by
        rw [MvPolynomial.smul_eq_C_mul, mul_one]
      rw [hr, map_smul, smul_mul_assoc, one_mul]
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_mul]
    | mul_X q k ih =>
      rw [mul_comm q (MvPolynomial.X k), hΔcomm k q, ih, ← mul_assoc,
        mul_comm (MvPolynomial.X k) q]
  have hΔp := hΔ p
  simp only [Δ, LinearMap.sub_apply, hdc1, sub_zero] at hΔp
  have hsum : dc p = ∑ k : κ, c k • MvPolynomial.pderiv k p := by simp [dc]
  rw [← hsum]
  exact eq_add_of_sub_eq hΔp

/-- On a Lie module `M` equipped with `e : M ≃ₗ[R] MvPolynomial κ R` (`κ` finite) sending `b k` to
multiplication by `X k`, any `y : L` whose brackets `⁅y, b k⁆` act on `M` by scalars `c k` acts in
polynomial coordinates as multiplication by `e ⁅y, e.symm 1⁆` plus `∑ k, c k • pderiv k`. -/
theorem apply_lie_eq_mul_add_sum_pderiv [Fintype κ]
    {M : Type w₁} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {b : κ → L} (e : M ≃ₗ[R] MvPolynomial κ R)
    (he : ∀ (k : κ) (x : M), e ⁅b k, x⁆ = MvPolynomial.X k * e x)
    (y : L) (c : κ → R) (hy : ∀ (k : κ) (x : M), ⁅⁅y, b k⁆, x⁆ = c k • x)
    (p : MvPolynomial κ R) :
    e ⁅y, e.symm p⁆ = p * e ⁅y, e.symm 1⁆ + ∑ k : κ, c k • MvPolynomial.pderiv k p := by
  let D : MvPolynomial κ R →ₗ[R] MvPolynomial κ R :=
    { toFun := fun q ↦ e ⁅y, e.symm q⁆
      map_add' := fun q₁ q₂ ↦ by rw [map_add, lie_add, map_add]
      map_smul' := fun r q ↦ by simp [lie_smul] }
  refine mvPolynomial_apply_eq_mul_add_sum_pderiv D c (fun k q ↦ ?_) p
  have hsymm : e.symm (MvPolynomial.X k * q) = ⁅b k, e.symm q⁆ := by
    apply e.injective; rw [e.apply_symm_apply, he, e.apply_symm_apply]
  calc
    D (MvPolynomial.X k * q) - MvPolynomial.X k * D q
        = e ⁅y, ⁅b k, e.symm q⁆⁆ - MvPolynomial.X k * e ⁅y, e.symm q⁆ := by
          simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hsymm]
    _ = e ⁅y, ⁅b k, e.symm q⁆⁆ - e ⁅b k, ⁅y, e.symm q⁆⁆ := by rw [← he]
    _ = e (⁅y, ⁅b k, e.symm q⁆⁆ - ⁅b k, ⁅y, e.symm q⁆⁆) := (map_sub e _ _).symm
    _ = e ⁅⁅y, b k⁆, e.symm q⁆ := by rw [leibniz_lie y (b k) (e.symm q), add_sub_cancel_right]
    _ = c k • q := by rw [hy, map_smul, e.apply_symm_apply]

end PDerivDecomposition

section HomRigidity

variable {R : Type u} {L : Type v} {κ : Type w} {M₁ : Type w₁} {M₂ : Type w₂}
variable [CommRing R] [LieRing L]
variable [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁]
variable [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂]

/-- Multiplicative rigidity of `L`-module homomorphisms between polynomial models: if `e₁` and
`e₂` identify `M₁` and `M₂` with `MvPolynomial κ R` so that `b k` acts as multiplication by `X k`,
then any `φ : M₁ →ₗ⁅R,L⁆ M₂` acts in coordinates as multiplication by `e₂ (φ (e₁.symm 1))`. -/
theorem apply_eq_mul_apply_one_of_lieModuleHom
    {b : κ → L} {e₁ : M₁ ≃ₗ[R] MvPolynomial κ R} {e₂ : M₂ ≃ₗ[R] MvPolynomial κ R}
    (he₁ : ∀ (k : κ) (x : M₁), e₁ ⁅b k, x⁆ = MvPolynomial.X k * e₁ x)
    (he₂ : ∀ (k : κ) (x : M₂), e₂ ⁅b k, x⁆ = MvPolynomial.X k * e₂ x)
    (φ : M₁ →ₗ⁅R,L⁆ M₂) (p : MvPolynomial κ R) :
    e₂ (φ (e₁.symm p)) = p * e₂ (φ (e₁.symm 1)) := by
  have hsymm : ∀ (k : κ) (q : MvPolynomial κ R),
      e₁.symm (MvPolynomial.X k * q) = ⁅b k, e₁.symm q⁆ := fun k q ↦ by
    apply e₁.injective; rw [e₁.apply_symm_apply, he₁, e₁.apply_symm_apply]
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hr : (MvPolynomial.C r : MvPolynomial κ R) = r • 1 := by
      rw [MvPolynomial.smul_eq_C_mul, mul_one]
    rw [hr, map_smul, map_smul, map_smul, smul_mul_assoc, one_mul]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, add_mul]
  | mul_X p k ih =>
    rw [mul_comm p (MvPolynomial.X k), hsymm, φ.map_lie, he₂, ih, ← mul_assoc,
      mul_comm (MvPolynomial.X k) p]

/-- Unit rigidity of `L`-module equivalences between polynomial models: for any equivalence
`φ : M₁ ≃ₗ⁅R,L⁆ M₂`, the polynomial `e₂ (φ (e₁.symm 1))` is a unit in `MvPolynomial κ R`. -/
theorem isUnit_apply_one_of_lieModuleEquiv
    {b : κ → L} {e₁ : M₁ ≃ₗ[R] MvPolynomial κ R} {e₂ : M₂ ≃ₗ[R] MvPolynomial κ R}
    (he₁ : ∀ (k : κ) (x : M₁), e₁ ⁅b k, x⁆ = MvPolynomial.X k * e₁ x)
    (he₂ : ∀ (k : κ) (x : M₂), e₂ ⁅b k, x⁆ = MvPolynomial.X k * e₂ x)
    (φ : M₁ ≃ₗ⁅R,L⁆ M₂) :
    IsUnit (e₂ (φ (e₁.symm 1))) := by
  let v : MvPolynomial κ R := e₁ (φ.symm (e₂.symm 1))
  have hmul : v * e₂ (φ (e₁.symm 1)) = 1 := by
    have h := apply_eq_mul_apply_one_of_lieModuleHom he₁ he₂ φ.toLieModuleHom v
    simpa [v] using h.symm
  exact IsUnit.of_mul_eq_one v (by rwa [mul_comm])

/-- Constant-unit rigidity over an integral domain `R`: any `L`-module equivalence
`φ : M₁ ≃ₗ⁅R,L⁆ M₂` between polynomial models acts in coordinates as scalar multiplication by a
unit `c : Rˣ`. -/
theorem exists_units_eq_smul_of_lieModuleEquiv [IsDomain R]
    {b : κ → L} {e₁ : M₁ ≃ₗ[R] MvPolynomial κ R} {e₂ : M₂ ≃ₗ[R] MvPolynomial κ R}
    (he₁ : ∀ (k : κ) (x : M₁), e₁ ⁅b k, x⁆ = MvPolynomial.X k * e₁ x)
    (he₂ : ∀ (k : κ) (x : M₂), e₂ ⁅b k, x⁆ = MvPolynomial.X k * e₂ x)
    (φ : M₁ ≃ₗ⁅R,L⁆ M₂) :
    ∃ c : Rˣ, e₂ (φ (e₁.symm 1)) = MvPolynomial.C (c : R) ∧
      ∀ p : MvPolynomial κ R, e₂ (φ (e₁.symm p)) = (c : R) • p := by
  have hu := isUnit_apply_one_of_lieModuleEquiv he₁ he₂ φ
  obtain ⟨r, hr, heq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  refine ⟨hr.unit, heq, fun p ↦ ?_⟩
  have h := apply_eq_mul_apply_one_of_lieModuleHom he₁ he₂ φ.toLieModuleHom p
  simp only [LieModuleEquiv.coe_toLieModuleHom] at h
  rw [h, heq, mul_comm, MvPolynomial.C_mul']
  rfl

end HomRigidity

/-! ### 4. Affine-line shift module benchmarks in rank one and rank two -/

section AffineLineBenchmarks

open TauCeti.LieAlgebra (AffineLine)
open TauCeti.LieAlgebra.AffineLine (dilation translation)

section GeneralRing

variable (K : Type u) [CommRing K]

/-- The one-dimensional abelian Cartan/dilation Lie subalgebra `{u | u.2 = 0}` of
`TauCeti.LieAlgebra.AffineLine K`, spanned by `dilation K = (1, 0)`. -/
def affineLineDilationSubalgebra : LieSubalgebra K (AffineLine K) where
  carrier := {u | u.2 = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [Prod.snd_add, hu, hv, add_zero]
  zero_mem' := Prod.snd_zero
  smul_mem' c u hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [Prod.smul_snd, smul_eq_mul, hu, mul_zero]
  lie_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    simp [hu, hv]

/-- Membership criterion for `LieModule.affineLineDilationSubalgebra`. -/
@[simp]
theorem mem_affineLineDilationSubalgebra {u : AffineLine K} :
    u ∈ affineLineDilationSubalgebra K ↔ u.2 = 0 := by
  rfl

/-- `dilation K` belongs to `affineLineDilationSubalgebra K`. -/
theorem dilation_mem_affineLineDilationSubalgebra :
    dilation K ∈ affineLineDilationSubalgebra K := by
  rw [mem_affineLineDilationSubalgebra, TauCeti.LieAlgebra.AffineLine.snd_dilation]

/-- `affineLineDilationSubalgebra K` is an abelian Lie subalgebra of `AffineLine K`. -/
instance instIsLieAbelianAffineLineDilationSubalgebra :
    IsLieAbelian (affineLineDilationSubalgebra K) where
  trivial x y := Subtype.ext <| by
    have hx : (x : AffineLine K).2 = 0 := mem_affineLineDilationSubalgebra K |>.mp x.property
    have hy : (y : AffineLine K).2 = 0 := mem_affineLineDilationSubalgebra K |>.mp y.property
    ext <;> simp [hx, hy]

/-- The singleton `Unit`-indexed `K`-basis `{dilation K}` of `affineLineDilationSubalgebra K`. -/
noncomputable def affineLineDilationBasis :
    Module.Basis Unit K (affineLineDilationSubalgebra K) :=
  Module.Basis.ofEquivFun
    { toFun := fun u _ ↦ u.val.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨(f (), 0), rfl⟩
      left_inv := fun u ↦ Subtype.ext <| by
        have hu : (u : AffineLine K).2 = 0 := mem_affineLineDilationSubalgebra K |>.mp u.property
        ext; exacts [rfl, hu.symm]
      right_inv := fun _ ↦ funext fun _ ↦ rfl }

/-- Explicit unfolding of `affineLineDilationBasis` at `()`. -/
theorem affineLineDilationBasis_def :
    affineLineDilationBasis K () = ⟨dilation K, dilation_mem_affineLineDilationSubalgebra K⟩ := by
  ext <;> simp [affineLineDilationBasis, Module.Basis.coe_ofEquivFun]

@[simp]
theorem coe_affineLineDilationBasis_unit :
    ((affineLineDilationBasis K () : affineLineDilationSubalgebra K) : AffineLine K) =
      dilation K := by
  rw [affineLineDilationBasis_def]

/-- Polynomial shift module `K[X]` over `TauCeti.LieAlgebra.AffineLine K`, in which `dilation K`
acts as multiplication by `Polynomial.X` and `translation K` acts by the unit shift
`p(X) ↦ p(X - 1)`. -/
@[ext]
structure AffineLineShiftModule : Type u where
  /-- Underlying univariate polynomial in `K[X]`. -/
  toPolynomial : Polynomial K

/-- Zero element of `AffineLineShiftModule K`. -/
noncomputable instance instZeroAffineLineShiftModule : Zero (AffineLineShiftModule K) := ⟨⟨0⟩⟩

/-- Addition on `AffineLineShiftModule K`. -/
noncomputable instance instAddAffineLineShiftModule : Add (AffineLineShiftModule K) :=
  ⟨fun x y ↦ ⟨x.toPolynomial + y.toPolynomial⟩⟩

/-- Negation on `AffineLineShiftModule K`. -/
noncomputable instance instNegAffineLineShiftModule : Neg (AffineLineShiftModule K) :=
  ⟨fun x ↦ ⟨-x.toPolynomial⟩⟩

/-- Subtraction on `AffineLineShiftModule K`. -/
noncomputable instance instSubAffineLineShiftModule : Sub (AffineLineShiftModule K) :=
  ⟨fun x y ↦ ⟨x.toPolynomial - y.toPolynomial⟩⟩

/-- Scalar multiplication on `AffineLineShiftModule K`. -/
instance instSMulAffineLineShiftModule {R₀ : Type*} [SMul R₀ (Polynomial K)] :
    SMul R₀ (AffineLineShiftModule K) := ⟨fun r x ↦ ⟨r • x.toPolynomial⟩⟩

/-- Additive group structure on `AffineLineShiftModule K`. -/
noncomputable instance instAddCommGroupAffineLineShiftModule :
    AddCommGroup (AffineLineShiftModule K) where
  add_assoc a b c :=
    AffineLineShiftModule.ext <| add_assoc a.toPolynomial b.toPolynomial c.toPolynomial
  zero_add a := AffineLineShiftModule.ext <| zero_add a.toPolynomial
  add_zero a := AffineLineShiftModule.ext <| add_zero a.toPolynomial
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := AffineLineShiftModule.ext <| neg_add_cancel a.toPolynomial
  sub_eq_add_neg a b := AffineLineShiftModule.ext <| sub_eq_add_neg a.toPolynomial b.toPolynomial
  add_comm a b := AffineLineShiftModule.ext <| add_comm a.toPolynomial b.toPolynomial

/-- `K`-module structure on `AffineLineShiftModule K`. -/
noncomputable instance instModuleAffineLineShiftModule : Module K (AffineLineShiftModule K) where
  one_smul a := AffineLineShiftModule.ext <| one_smul K a.toPolynomial
  mul_smul r s a := AffineLineShiftModule.ext <| mul_smul r s a.toPolynomial
  smul_zero r := AffineLineShiftModule.ext <| smul_zero r
  smul_add r a b := AffineLineShiftModule.ext <| smul_add r a.toPolynomial b.toPolynomial
  add_smul r s a := AffineLineShiftModule.ext <| add_smul r s a.toPolynomial
  zero_smul a := AffineLineShiftModule.ext <| zero_smul K a.toPolynomial

/-- Canonical `K`-linear equivalence `AffineLineShiftModule K ≃ₗ[K] Polynomial K`. -/
noncomputable def affineLineShiftModuleEquivPolynomial :
    AffineLineShiftModule K ≃ₗ[K] Polynomial K where
  toFun x := x.toPolynomial; invFun p := ⟨p⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Explicit unfolding of `affineLineShiftModuleEquivPolynomial`. -/
theorem affineLineShiftModuleEquivPolynomial_def (x : AffineLineShiftModule K) :
    affineLineShiftModuleEquivPolynomial K x = x.toPolynomial := by rfl

@[simp] theorem affineLineShiftModuleEquivPolynomial_apply (x : AffineLineShiftModule K) :
    affineLineShiftModuleEquivPolynomial K x = x.toPolynomial := by rfl

@[simp] theorem affineLineShiftModuleEquivPolynomial_symm_apply (p : Polynomial K) :
    (affineLineShiftModuleEquivPolynomial K).symm p = ⟨p⟩ := by rfl

/-- Lie ring module structure of `AffineLine K` on `AffineLineShiftModule K`:
`⁅u, x⁆.toPolynomial = u.1 • (X * x.toPolynomial) + u.2 • x.toPolynomial.comp (X - 1)`. -/
noncomputable instance instLieRingModuleAffineLineShiftModule :
    LieRingModule (AffineLine K) (AffineLineShiftModule K) where
  bracket u x :=
    ⟨u.1 • (Polynomial.X * x.toPolynomial) + u.2 • x.toPolynomial.comp (Polynomial.X - 1)⟩
  add_lie u v x := AffineLineShiftModule.ext <| by
    change (u.1 + v.1) • (Polynomial.X * x.toPolynomial) +
        (u.2 + v.2) • x.toPolynomial.comp (Polynomial.X - 1) =
      (u.1 • (Polynomial.X * x.toPolynomial) + u.2 • x.toPolynomial.comp (Polynomial.X - 1)) +
        (v.1 • (Polynomial.X * x.toPolynomial) + v.2 • x.toPolynomial.comp (Polynomial.X - 1))
    simp only [add_smul]; abel
  lie_add u x y := AffineLineShiftModule.ext <| by
    change u.1 • (Polynomial.X * (x.toPolynomial + y.toPolynomial)) +
        u.2 • (x.toPolynomial + y.toPolynomial).comp (Polynomial.X - 1) =
      (u.1 • (Polynomial.X * x.toPolynomial) + u.2 • x.toPolynomial.comp (Polynomial.X - 1)) +
        (u.1 • (Polynomial.X * y.toPolynomial) + u.2 • y.toPolynomial.comp (Polynomial.X - 1))
    simp only [mul_add, Polynomial.add_comp, smul_add]; abel
  leibniz_lie u v x := AffineLineShiftModule.ext <| by
    let p := x.toPolynomial
    let s : Polynomial K := Polynomial.X - 1
    change u.1 • (Polynomial.X * (v.1 • (Polynomial.X * p) + v.2 • p.comp s)) +
        u.2 • (v.1 • (Polynomial.X * p) + v.2 • p.comp s).comp s =
      ((0 : K) • (Polynomial.X * p) + (u.1 * v.2 - u.2 * v.1) • p.comp s) +
        (v.1 • (Polynomial.X * (u.1 • (Polynomial.X * p) + u.2 • p.comp s)) +
          v.2 • (u.1 • (Polynomial.X * p) + u.2 • p.comp s).comp s)
    simp only [s, Polynomial.smul_eq_C_mul, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, map_zero, map_sub, map_mul]
    ring

/-- `K`-linear Lie module structure of `AffineLine K` on `AffineLineShiftModule K`. -/
instance instLieModuleAffineLineShiftModule :
    LieModule K (AffineLine K) (AffineLineShiftModule K) where
  smul_lie c u x := AffineLineShiftModule.ext <| by
    change (c * u.1) • (Polynomial.X * x.toPolynomial) +
        (c * u.2) • x.toPolynomial.comp (Polynomial.X - 1) =
      c • (u.1 • (Polynomial.X * x.toPolynomial) + u.2 • x.toPolynomial.comp (Polynomial.X - 1))
    simp only [smul_add, mul_smul]
  lie_smul c u x := AffineLineShiftModule.ext <| by
    change u.1 • (Polynomial.X * (c • x.toPolynomial)) +
        u.2 • (c • x.toPolynomial).comp (Polynomial.X - 1) =
      c • (u.1 • (Polynomial.X * x.toPolynomial) + u.2 • x.toPolynomial.comp (Polynomial.X - 1))
    simp only [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp]
    ring

@[simp]
theorem affineLineShiftModule_toPolynomial_lie (u : AffineLine K) (x : AffineLineShiftModule K) :
    (⁅u, x⁆ : AffineLineShiftModule K).toPolynomial =
      u.1 • (Polynomial.X * x.toPolynomial) + u.2 • x.toPolynomial.comp (Polynomial.X - 1) := by
  rfl

/-- Canonical `K`-linear equivalence `AffineLineShiftModule K ≃ₗ[K] MvPolynomial Unit K`. -/
noncomputable def affineLineShiftModuleEquivMvPolynomial :
    AffineLineShiftModule K ≃ₗ[K] MvPolynomial Unit K :=
  (affineLineShiftModuleEquivPolynomial K).trans
    (MvPolynomial.uniqueAlgEquiv K Unit).symm.toLinearEquiv

/-- Explicit unfolding of `affineLineShiftModuleEquivMvPolynomial`. -/
theorem affineLineShiftModuleEquivMvPolynomial_def (x : AffineLineShiftModule K) :
    affineLineShiftModuleEquivMvPolynomial K x =
      (MvPolynomial.uniqueAlgEquiv K Unit).symm x.toPolynomial := by
  rfl

/-- Under `affineLineShiftModuleEquivMvPolynomial`, `dilation K` acts on `AffineLineShiftModule K`
as multiplication by `MvPolynomial.X ()`. -/
@[simp]
theorem affineLineShiftModuleEquivMvPolynomial_lie_dilation (k : Unit)
    (x : AffineLineShiftModule K) :
    affineLineShiftModuleEquivMvPolynomial K
        ⁅((affineLineDilationBasis K k : affineLineDilationSubalgebra K) : AffineLine K), x⁆ =
      MvPolynomial.X k * affineLineShiftModuleEquivMvPolynomial K x := by
  cases k
  have hX : (MvPolynomial.uniqueAlgEquiv K Unit).symm Polynomial.X = MvPolynomial.X () := by
    apply (MvPolynomial.uniqueAlgEquiv K Unit).injective; simp
  rw [coe_affineLineDilationBasis_unit, affineLineShiftModuleEquivMvPolynomial_def,
    affineLineShiftModuleEquivMvPolynomial_def, affineLineShiftModule_toPolynomial_lie]
  simp only [TauCeti.LieAlgebra.AffineLine.fst_dilation,
    TauCeti.LieAlgebra.AffineLine.snd_dilation, one_smul, zero_smul, add_zero, map_mul, hX]

/-- Over any commutative ring `K`, `AffineLineShiftModule K` is a free module over
`U(affineLineDilationSubalgebra K)`. -/
theorem free_affineLineShiftModule :
    let _ : Module (UniversalEnvelopingAlgebra K (affineLineDilationSubalgebra K))
        (AffineLineShiftModule K) :=
      asModule K (affineLineDilationSubalgebra K) (AffineLineShiftModule K)
    Module.Free (UniversalEnvelopingAlgebra K (affineLineDilationSubalgebra K))
      (AffineLineShiftModule K) :=
  free_of_mvPolynomial_equiv (affineLineDilationBasis K)
    (affineLineShiftModuleEquivMvPolynomial K)
    (affineLineShiftModuleEquivMvPolynomial_lie_dilation K)

/-- Over any nontrivial commutative ring `K`, `AffineLineShiftModule K` has `U(H)`-rank equal to
`1` over `affineLineDilationSubalgebra K`. -/
theorem finrank_affineLineShiftModule [Nontrivial K] :
    let _ : Module (UniversalEnvelopingAlgebra K (affineLineDilationSubalgebra K))
        (AffineLineShiftModule K) :=
      asModule K (affineLineDilationSubalgebra K) (AffineLineShiftModule K)
    Module.finrank (UniversalEnvelopingAlgebra K (affineLineDilationSubalgebra K))
      (AffineLineShiftModule K) = 1 :=
  finrank_eq_one_of_mvPolynomial_equiv (affineLineDilationBasis K)
    (affineLineShiftModuleEquivMvPolynomial K)
    (affineLineShiftModuleEquivMvPolynomial_lie_dilation K)

end GeneralRing

section RationalBenchmarks

open scoped UniversalEnvelopingAlgebra

local notation "Hℚ" => affineLineDilationSubalgebra ℚ
local notation "Uℚ" => UniversalEnvelopingAlgebra ℚ (affineLineDilationSubalgebra ℚ)
local notation "Mℚ" => AffineLineShiftModule ℚ

/-- Positive benchmark over `ℚ`: `AffineLineShiftModule ℚ` is a free module over
`U(affineLineDilationSubalgebra ℚ)`. -/
theorem free_affineLineShiftModule_rat :
    let _ : Module Uℚ Mℚ := asModule ℚ Hℚ Mℚ
    Module.Free Uℚ Mℚ :=
  free_affineLineShiftModule ℚ

/-- Positive benchmark over `ℚ`: `AffineLineShiftModule ℚ` has `U(H)`-rank equal to `1` over
`affineLineDilationSubalgebra ℚ`. -/
theorem finrank_affineLineShiftModule_rat :
    let _ : Module Uℚ Mℚ := asModule ℚ Hℚ Mℚ
    Module.finrank Uℚ Mℚ = 1 :=
  finrank_affineLineShiftModule ℚ

/-- Non-degeneracy check over `ℚ`: the `AffineLine ℚ`-action on `AffineLineShiftModule ℚ` is
non-trivial (`⁅translation ℚ, X⁆ = X - 1 ≠ 0`). -/
theorem not_isTrivial_affineLineShiftModule_rat :
    ¬ IsTrivial (AffineLine ℚ) Mℚ := by
  intro htriv
  have hzero := @trivial_lie_zero _ _ _ _ htriv (translation ℚ) ⟨Polynomial.X⟩
  have hpol := congrArg (fun x : Mℚ ↦ x.toPolynomial.eval 0) hzero
  have h0 : ((0 : Mℚ).toPolynomial).eval 0 = 0 := Polynomial.eval_zero
  rw [affineLineShiftModule_toPolynomial_lie, h0] at hpol
  simp at hpol

/-- Canonical `U(H)`-linear equivalence between `U(H) × U(H)` and the product Lie module
`AffineLineShiftModule ℚ × AffineLineShiftModule ℚ` equipped with `asModule`. -/
private noncomputable def prodAffineLineShiftModuleEquiv :
    let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
    (Uℚ × Uℚ) ≃ₗ[Uℚ] (Mℚ × Mℚ) := by
  let _ : Module Uℚ Mℚ := asModule ℚ Hℚ Mℚ
  let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
  let ψ : Uℚ ≃ₗ[Uℚ] Mℚ :=
    linearEquivOfMvPolynomialEquiv (affineLineDilationBasis ℚ)
      (affineLineShiftModuleEquivMvPolynomial ℚ)
      (affineLineShiftModuleEquivMvPolynomial_lie_dilation ℚ)
  exact
    { toFun := fun p ↦ (ψ p.1, ψ p.2)
      invFun := fun q ↦ (ψ.symm q.1, ψ.symm q.2)
      left_inv := fun p ↦ Prod.ext (ψ.symm_apply_apply p.1) (ψ.symm_apply_apply p.2)
      right_inv := fun q ↦ Prod.ext (ψ.apply_symm_apply q.1) (ψ.apply_symm_apply q.2)
      map_add' := fun p₁ p₂ ↦ Prod.ext (ψ.map_add p₁.1 p₂.1) (ψ.map_add p₁.2 p₂.2)
      map_smul' := fun u p ↦ by
        simp only [RingHom.id_apply, asModule_smul_def]
        have hfst := map_representation ℚ Hℚ (Mℚ × Mℚ) Mℚ
          (TauCeti.LieModuleHom.fst ℚ Hℚ Mℚ Mℚ) u (ψ p.1, ψ p.2)
        have hsnd := map_representation ℚ Hℚ (Mℚ × Mℚ) Mℚ
          (TauCeti.LieModuleHom.snd ℚ Hℚ Mℚ Mℚ) u (ψ p.1, ψ p.2)
        rw [TauCeti.LieModuleHom.fst_apply, TauCeti.LieModuleHom.fst_apply] at hfst
        rw [TauCeti.LieModuleHom.snd_apply, TauCeti.LieModuleHom.snd_apply] at hsnd
        have h1 : ψ (u * p.1) = representation ℚ Hℚ Mℚ u (ψ p.1) :=
          (ψ.map_smul u p.1).trans (asModule_smul_def ℚ Hℚ Mℚ u (ψ p.1))
        have h2 : ψ (u * p.2) = representation ℚ Hℚ Mℚ u (ψ p.2) :=
          (ψ.map_smul u p.2).trans (asModule_smul_def ℚ Hℚ Mℚ u (ψ p.2))
        exact Prod.ext (h1.trans hfst.symm) (h2.trans hsnd.symm) }

/-- Negative/rank-two benchmark over `ℚ`: the direct sum
`AffineLineShiftModule ℚ × AffineLineShiftModule ℚ` is still free over
`U(affineLineDilationSubalgebra ℚ)`. -/
theorem free_prod_affineLineShiftModule_rat :
    let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
    Module.Free Uℚ (Mℚ × Mℚ) := by
  let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
  exact Module.Free.of_equiv prodAffineLineShiftModuleEquiv

/-- Negative/rank-two benchmark over `ℚ`: the direct sum
`AffineLineShiftModule ℚ × AffineLineShiftModule ℚ` has `U(H)`-rank equal to `2`. -/
theorem finrank_prod_affineLineShiftModule_rat :
    let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
    Module.finrank Uℚ (Mℚ × Mℚ) = 2 := by
  let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
  calc
    Module.finrank Uℚ (Mℚ × Mℚ)
        = Module.finrank Uℚ (Uℚ × Uℚ) := LinearEquiv.finrank_eq prodAffineLineShiftModuleEquiv.symm
    _ = Module.finrank Uℚ Uℚ + Module.finrank Uℚ Uℚ := Module.finrank_prod
    _ = 2 := by rw [Module.finrank_self]

/-- Negative benchmark separation over `ℚ`: the direct sum
`AffineLineShiftModule ℚ × AffineLineShiftModule ℚ` is `U(H)`-free of `finrank = 2 ≠ 1`. -/
theorem finrank_prod_affineLineShiftModule_rat_ne_one :
    let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
    Module.finrank Uℚ (Mℚ × Mℚ) ≠ 1 := by
  have h : (let _ : Module Uℚ (Mℚ × Mℚ) := asModule ℚ Hℚ (Mℚ × Mℚ)
      Module.finrank Uℚ (Mℚ × Mℚ)) = 2 := finrank_prod_affineLineShiftModule_rat
  dsimp only at h ⊢
  rw [h]
  decide

end RationalBenchmarks
end AffineLineBenchmarks
end LieModule
end
