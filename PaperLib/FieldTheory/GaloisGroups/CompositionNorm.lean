module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.RingTheory.Norm.NonZeroDivisors
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Composition Irreducibility and Polynomial Extension Norms

For a finite field extension `K / F`, lifting an `F`-basis of `K` coefficientwise equips `K[X]`
with a finite free `F[X]`-algebra structure. This module defines the polynomial extension norm
`Polynomial.algNorm F u : F[X]` of `u : K[X]` as the `F[X]`-algebra norm on `K[X]`, establishes its
multiplicativity, constant/scalar specializations, leading-coefficient and monicity preservation,
exact degree formula `[K : F] * u.natDegree`, and Cayley--Hamilton divisibility, and proves the
Schinzel--Capelli composition irreducibility criterion together with Schinzel's norm identity and
canonical factorization transfer for `f.comp g`, illustrated on the rational quartic witnesses
`X ^ 4 + 1 = (X ^ 2 + 1).comp (X ^ 2)` and
`X ^ 4 + 4 = (X ^ 2 + 4).comp (X ^ 2) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)`.

## Main declarations

- `Polynomial.algNorm`, `Polynomial.algNormMonoidHom`: polynomial extension norm `K[X] → F[X]` for
  a finite field extension `K / F`.
- `Polynomial.algNorm_C`, `Polynomial.algNorm_map_algebraMap`, `Polynomial.leadingCoeff_algNorm`,
  `Polynomial.Monic.algNorm`, `Polynomial.natDegree_algNorm`, `Polynomial.dvd_map_algNorm`:
  scalar/base-polynomial specializations, leading coefficient, monicity preservation, degree
  multiplication, and Cayley--Hamilton divisibility.
- `Polynomial.irreducible_comp_iff_irreducible_map_sub_C`,
  `Polynomial.irreducible_comp_iff_irreducible_map_sub_root`: Schinzel--Capelli composition
  irreducibility over an arbitrary field `F`.
- `Polynomial.algNorm_map_sub_C_eq`, `Polynomial.irreducible_algNorm_of_dvd_map_sub_C`,
  `Polynomial.algNorm_eq_iff_of_monic_irreducible_dvd_map_sub_C`,
  `Polynomial.comp_eq_C_mul_prod_algNorm_pow`: Schinzel--Capelli norm identity and canonical
  factorization theorem.
- `Polynomial.irreducible_X_sq_sub_C_root_X_sq_add_one_rat`,
  `Polynomial.irreducible_X_sq_add_one_comp_X_sq_rat`,
  `Polynomial.exists_splittingField_algNorm_factorization_X_pow_four_add_four_rat`,
  `Polynomial.irreducible_X_sq_sub_two_mul_X_add_two_rat`,
  `Polynomial.irreducible_X_sq_add_two_mul_X_add_two_rat`,
  `Polynomial.X_pow_four_add_four_eq_comp_and_mul_rat`: concrete rational witnesses over `ℚ`.

## References

* Malcolm Hoong Wai Chen, *Elementary characterization of the Galois groups of $x^{12}+ax^6+b$*,
  arXiv:2410.00870 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IntermediateField

namespace Polynomial

/-! ### 1. Polynomial extension norm -/

section PolyBasis

attribute [local instance] Polynomial.algebra

/-- Coefficientwise projection of `u : K[X]` onto the `i`-th vector of an `F`-basis `b` of `K`. -/
private noncomputable def coordPoly {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (b : Module.Basis ι F K) (i : ι) (u : K[X]) : F[X] :=
  u.sum fun n x ↦ monomial n (b.repr x i)

@[simp]
private lemma coeff_coordPoly {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (b : Module.Basis ι F K) (i : ι) (u : K[X]) (n : ℕ) :
    (coordPoly b i u).coeff n = b.repr (u.coeff n) i := by
  rw [coordPoly, coeff_sum, sum_def]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero, zero_apply]

private lemma equivFunOnFinite_symm_apply_coe {α M : Type*} [Zero M] [Finite α]
    (g : α → M) (i : α) : Finsupp.equivFunOnFinite.symm g i = g i := rfl

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (g : α → β →₀ M) (i : β) : (∑ x ∈ s, g x) i = ∑ x ∈ s, g x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Lift an `F`-basis `b` of `K` indexed by a finite type `ι` to an `F[X]`-basis `i ↦ C (b i)` of
`K[X]`. -/
private noncomputable def liftPolyBasis {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (b : Module.Basis ι F K) : Module.Basis ι F[X] K[X] :=
  Module.Basis.ofRepr
    { toFun u := Finsupp.equivFunOnFinite.symm fun i ↦ coordPoly b i u
      invFun f := ∑ i, f i • C (b i)
      map_add' u v := by
        ext i n
        rw [FunLike.coe_add, Pi.add_apply, equivFunOnFinite_symm_apply_coe,
          equivFunOnFinite_symm_apply_coe, equivFunOnFinite_symm_apply_coe, coeff_add,
          coeff_coordPoly, coeff_coordPoly, coeff_coordPoly, coeff_add, map_add,
          FunLike.coe_add, Pi.add_apply]
      map_smul' p u := by
        ext i n
        rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          equivFunOnFinite_symm_apply_coe, equivFunOnFinite_symm_apply_coe, coeff_coordPoly,
          Algebra.smul_def, Polynomial.algebraMap_def, coe_mapRingHom, coeff_mul, coeff_mul,
          map_sum, finsupp_finset_sum_apply]
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        rw [coeff_map, ← Algebra.smul_def, LinearEquiv.map_smul, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, coeff_coordPoly]
      left_inv u := by
        ext n; rw [finsetSum_coeff]
        have hterm (x : ι) :
            ((Finsupp.equivFunOnFinite.symm fun i ↦ coordPoly b i u) x • C (b x)).coeff n =
              b.repr (u.coeff n) x • b x := by
          rw [Algebra.smul_def, Polynomial.algebraMap_def, coe_mapRingHom, coeff_mul_C, coeff_map,
            equivFunOnFinite_symm_apply_coe, coeff_coordPoly, Algebra.smul_def]
        simp_rw [hterm]; exact b.sum_repr (u.coeff n)
      right_inv f := by
        classical
        ext i n; rw [equivFunOnFinite_symm_apply_coe, coeff_coordPoly, finsetSum_coeff]
        have hterm (x : ι) : ((f x • C (b x)).coeff n) = (f x).coeff n • b x := by
          rw [Algebra.smul_def, Polynomial.algebraMap_def, coe_mapRingHom, coeff_mul_C, coeff_map,
            Algebra.smul_def]
        simp_rw [hterm]; rw [map_sum, finsupp_finset_sum_apply]
        have hcoord (x : ι) : b.repr ((f x).coeff n • b x) i =
            if i = x then (f x).coeff n else 0 := by
          rw [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
            mul_one, Finsupp.single_apply]
        simp_rw [hcoord]; simp }

@[simp] private lemma liftPolyBasis_apply {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (b : Module.Basis ι F K) (i : ι) : liftPolyBasis b i = C (b i) := by
  classical
  simp [liftPolyBasis, Module.Basis.coe_ofRepr, Finsupp.equivFunOnFinite, Finsupp.single_apply]

@[simp] private lemma coeff_liftPolyBasis_repr {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (b : Module.Basis ι F K) (u : K[X]) (i : ι) (n : ℕ) :
    ((liftPolyBasis b).repr u i).coeff n = b.repr (u.coeff n) i := by
  change ((Finsupp.equivFunOnFinite.symm fun j ↦ coordPoly b j u) i).coeff n = _
  rw [equivFunOnFinite_symm_apply_coe, coeff_coordPoly]

private instance instModuleFreePoly (F K : Type*) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] : Module.Free F[X] K[X] :=
  Module.Free.of_basis (liftPolyBasis (Module.finBasis F K))

private instance instModuleFinitePoly (F K : Type*) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] : Module.Finite F[X] K[X] :=
  Module.Finite.of_basis (liftPolyBasis (Module.finBasis F K))

/-- For a field extension `K / F`, `Polynomial.algNorm F u : F[X]` is the `F[X]`-algebra norm of
`u : K[X]` (`Algebra.norm F[X] u`), which for `[FiniteDimensional F K]` equals the determinant of
left multiplication by `u` on the finite free `F[X]`-module `K[X]` (and `1` otherwise). -/
noncomputable def algNorm (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (u : K[X]) : F[X] := Algebra.norm F[X] u

/-- `Polynomial.algNorm F u` unfolds to `Algebra.norm F[X] u` with respect to
`Polynomial.algebra`. -/
theorem algNorm_def (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K] (u : K[X]) :
    algNorm F u = @Algebra.norm F[X] K[X] _ _ (Polynomial.algebra F K) u := rfl

/-- `Polynomial.algNorm F` bundled as a multiplicative monoid homomorphism `K[X] →* F[X]`. -/
noncomputable def algNormMonoidHom (F K : Type*) [Field F] [Field K] [Algebra F K] :
    K[X] →* F[X] :=
  @Algebra.norm F[X] K[X] _ _ (Polynomial.algebra F K)

/-- `Polynomial.algNormMonoidHom F K` unfolds to `Algebra.norm F[X]` under `Polynomial.algebra`. -/
theorem algNormMonoidHom_def (F K : Type*) [Field F] [Field K] [Algebra F K] :
    algNormMonoidHom F K = @Algebra.norm F[X] K[X] _ _ (Polynomial.algebra F K) := rfl

@[simp, grind =]
theorem algNormMonoidHom_apply (F K : Type*) [Field F] [Field K] [Algebra F K] (u : K[X]) :
    algNormMonoidHom F K u = algNorm F u := rfl

section BasicAPI

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]

@[simp, grind =] theorem algNorm_one : algNorm F (1 : K[X]) = 1 := map_one (Algebra.norm F[X])

@[simp, grind =] theorem algNorm_mul (u v : K[X]) : algNorm F (u * v) = algNorm F u * algNorm F v :=
  map_mul (Algebra.norm F[X]) u v

@[simp, grind =] theorem algNorm_pow (u : K[X]) (n : ℕ) : algNorm F (u ^ n) = algNorm F u ^ n :=
  map_pow (Algebra.norm F[X]) u n

@[simp, grind =] theorem algNorm_prod {ι : Type*} (s : Finset ι) (f : ι → K[X]) :
    algNorm F (∏ i ∈ s, f i) = ∏ i ∈ s, algNorm F (f i) :=
  map_prod (Algebra.norm F[X]) f s

/-- `Polynomial.algNorm F` is invariant under coefficientwise `F`-algebra isomorphisms
`e : K ≃ₐ[F] L`. -/
theorem algNorm_eq_of_algEquiv {L : Type*} [Field L] [Algebra F L]
    (e : K ≃ₐ[F] L) (u : K[X]) :
    algNorm F (u.map e.toRingHom) = algNorm F u := by
  let ePoly : K[X] ≃ₐ[F[X]] L[X] :=
    AlgEquiv.ofCommutes (Polynomial.mapEquiv e.toRingEquiv) fun p ↦ by
      simp only [mapEquiv_apply, Polynomial.algebraMap_def, coe_mapRingHom, Polynomial.map_map]
      congr 1
      ext x
      exact e.commutes x
  exact Algebra.norm_eq_of_algEquiv ePoly u

variable [FiniteDimensional F K]

@[simp, grind =] theorem algNorm_zero : algNorm F (0 : K[X]) = 0 := Algebra.norm_zero

variable {F} in
@[simp, grind =] theorem algNorm_eq_zero_iff {u : K[X]} : algNorm F u = 0 ↔ u = 0 :=
  Algebra.norm_eq_zero_iff

variable {F} in
/-- A nonzero polynomial `u : K[X]` over a finite extension `K / F` has nonzero extension norm. -/
theorem algNorm_ne_zero {u : K[X]} (hu : u ≠ 0) : algNorm F u ≠ 0 :=
  algNorm_eq_zero_iff.not.mpr hu

variable {F} in
@[simp, grind =] theorem isUnit_algNorm_iff {u : K[X]} : IsUnit (algNorm F u) ↔ IsUnit u :=
  Algebra.isUnit_norm_iff

/-- On constant polynomials `C x : K[X]`, `algNorm F` specializes to `C (Algebra.norm F x)`. -/
@[simp, grind =]
theorem algNorm_C (x : K) : algNorm F (C x) = C (Algebra.norm F x) := by
  let b := Module.finBasis F K
  rw [algNorm_def, Algebra.norm_eq_matrix_det (liftPolyBasis b), Algebra.norm_eq_matrix_det b,
    RingHom.map_det C (Algebra.leftMulMatrix b x)]
  congr 1; ext i j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply,
    LinearMap.toMatrix_apply, liftPolyBasis_apply, coeff_liftPolyBasis_repr]
  rcases k with _ | k
  · simp [coeff_C]
  · simp

/-- On base-changed polynomials `p.map (algebraMap F K)`, `algNorm F` equals `p ^ [K : F]`. -/
@[simp, grind =]
theorem algNorm_map_algebraMap (p : F[X]) :
    algNorm F (p.map (algebraMap F K)) = p ^ Module.finrank F K := by
  let b := Module.finBasis F K
  have hmap : p.map (algebraMap F K) = algebraMap F[X] K[X] p := rfl
  rw [algNorm_def, hmap, Algebra.norm_algebraMap_of_basis (liftPolyBasis b), Fintype.card_fin]

/-- Determinant degree and monicity for `X ^ m • 1 + R` when every entry of `R` has degree `< m`.
-/
private lemma monic_and_natDegree_det_X_pow_smul_one_add {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) F[X]) (hR : ∀ i j, (R i j).degree < (m : WithBot ℕ)) :
    (Matrix.det ((X ^ m : F[X]) • (1 : Matrix (Fin d) (Fin d) F[X]) + R)).Monic ∧
      (Matrix.det ((X ^ m : F[X]) • (1 : Matrix (Fin d) (Fin d) F[X]) + R)).natDegree =
        d * m := by
  set M : Matrix (Fin d) (Fin d) F[X] := (X ^ m : F[X]) • 1 + R
  have hMii (i : Fin d) : M i i = X ^ m + R i i := by simp [M]
  have hdiag_mon (i : Fin d) : (M i i).Monic := by
    rw [hMii]; exact (monic_X_pow m).add_of_left ((hR i i).trans_eq (degree_X_pow m).symm)
  have hdiag_deg (i : Fin d) : (M i i).natDegree = m := by
    rw [hMii, natDegree_add_eq_left_of_degree_lt ((hR i i).trans_eq (degree_X_pow m).symm),
      natDegree_X_pow]
  have hoff_deg {i j : Fin d} (hij : i ≠ j) : (M i j).degree < (m : WithBot ℕ) := by
    simpa [M, Matrix.one_apply_ne hij] using hR i j
  have hle_deg (i j : Fin d) : (M i j).degree ≤ (m : WithBot ℕ) := by
    by_cases hij : i = j
    · subst hij; rw [degree_eq_natDegree (hdiag_mon i).ne_zero, hdiag_deg]
    · exact (hoff_deg hij).le
  rw [Matrix.det_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
  set P₁ : F[X] := ∏ i : Fin d, M i i
  have hP₁_mon : P₁.Monic := monic_prod_of_monic _ _ fun i _ ↦ hdiag_mon i
  have hP₁_deg : P₁.natDegree = d * m := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ hdiag_mon i]; simp [hdiag_deg]
  have hrest_lt :
      (∑ x ∈ Finset.univ.erase 1, Equiv.Perm.sign x • ∏ i : Fin d, M (x i) i).degree <
        P₁.degree := by
    rw [degree_eq_natDegree hP₁_mon.ne_zero, hP₁_deg]
    have hsum_lt (s : Finset (Equiv.Perm (Fin d)))
        (hs : ∀ σ ∈ s, (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i).degree <
          ((d * m : ℕ) : WithBot ℕ)) :
        (∑ x ∈ s, Equiv.Perm.sign x • ∏ i : Fin d, M (x i) i).degree <
          ((d * m : ℕ) : WithBot ℕ) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, degree_zero]; exact WithBot.bot_lt_coe (d * m)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (degree_add_le _ _).trans_lt (max_lt (hs a (Finset.mem_insert_self a s))
          (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)))
    refine hsum_lt _ fun σ hσ ↦ ?_
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, σ i₀ ≠ i₀ := by
      by_contra h_all; push Not at h_all; exact hσ1 (Equiv.ext h_all)
    have hd_pos : 1 ≤ d := by have := i₀.isLt; omega
    have hunit_deg (u : ℤˣ) (q : F[X]) : (u • q).degree ≤ q.degree := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    refine (hunit_deg _ _).trans_lt ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M (σ i) i) (Finset.mem_univ i₀)]
    have h1 : (M (σ i₀) i₀).degree < (m : WithBot ℕ) := hoff_deg hi₀
    have h2 : (∏ i ∈ Finset.univ.erase i₀, M (σ i) i).degree ≤
        (((d - 1) * m : ℕ) : WithBot ℕ) :=
      (degree_prod_le _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hle_deg (σ i) i).trans_eq
          (by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)])
    have hdm : m + (d - 1) * m = d * m := by
      calc m + (d - 1) * m = (1 + (d - 1)) * m := by ring
        _ = d * m := by rw [Nat.add_sub_of_le hd_pos]
    refine (degree_mul_le _ _).trans_lt ?_
    cases ha : (M (σ i₀) i₀).degree with
    | bot => exact lt_of_eq_of_lt (by simp) (WithBot.bot_lt_coe (d * m))
    | coe a =>
      cases hb : (∏ i ∈ Finset.univ.erase i₀, M (σ i) i).degree with
      | bot => exact lt_of_eq_of_lt (by simp) (WithBot.bot_lt_coe (d * m))
      | coe b =>
        rw [ha] at h1; rw [hb] at h2
        rw [← WithBot.coe_add, ← hdm]
        exact WithBot.coe_lt_coe.mpr
          (Nat.add_lt_add_of_lt_of_le (WithBot.coe_lt_coe.mp h1) (WithBot.coe_le_coe.mp h2))
  exact ⟨hP₁_mon.add_of_left hrest_lt,
    (natDegree_add_eq_left_of_degree_lt hrest_lt).trans hP₁_deg⟩

/-- Monicity and exact degree of `algNorm F u` when `u : K[X]` is monic. -/
private lemma monic_and_natDegree_algNorm_of_monic {u : K[X]} (hu : u.Monic) :
    (algNorm F u).Monic ∧ (algNorm F u).natDegree = Module.finrank F K * u.natDegree := by
  let b := Module.finBasis F K
  set m := u.natDegree
  set r := u.eraseLead
  have hu_decomp : u = algebraMap F[X] K[X] (X ^ m) + r := by
    have hX : algebraMap F[X] K[X] (X ^ m) = C u.leadingCoeff * X ^ m := by
      simp [Polynomial.algebraMap_def, hu.leadingCoeff]
    rw [hX, add_comm, eraseLead_add_C_mul_X_pow]
  have hr_deg : r.degree < (m : WithBot ℕ) :=
    (degree_eraseLead_lt hu.ne_zero).trans_eq (degree_eq_natDegree hu.ne_zero)
  have hmat : Algebra.leftMulMatrix (liftPolyBasis b) (algebraMap F[X] K[X] (X ^ m)) =
      (X ^ m : F[X]) •
        (1 : Matrix (Fin (Module.finrank F K)) (Fin (Module.finrank F K)) F[X]) := by
    ext i j n
    simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, liftPolyBasis_apply,
      coeff_liftPolyBasis_repr, Polynomial.algebraMap_def, coe_mapRingHom, Polynomial.map_pow,
      map_X, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    change b.repr ((X ^ m * C (b j)).coeff n) i = _
    rw [mul_comm (X ^ m), C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases hij : i = j
    · subst hij
      by_cases hmn : m = n
      · subst hmn; simp [b.repr_self]
      · simp [Ne.symm hmn]
    · by_cases hmn : m = n
      · subst hmn; simp [hij, b.repr_self]
      · simp [hij, hmn]
  rw [algNorm_def, Algebra.norm_eq_matrix_det (liftPolyBasis b), hu_decomp, map_add, hmat]
  refine monic_and_natDegree_det_X_pow_smul_one_add F
    (Algebra.leftMulMatrix (liftPolyBasis b) r) fun i j ↦ ?_
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, liftPolyBasis_apply,
    coeff_liftPolyBasis_repr]
  have hrk : r.coeff k = 0 :=
    coeff_eq_zero_of_degree_lt (hr_deg.trans_le (WithBot.coe_le_coe.mpr hk))
  change b.repr ((r * C (b j)).coeff k) i = 0
  rw [coeff_mul_C, hrk, zero_mul, map_zero, zero_apply]

variable {F} in
/-- If `u : K[X]` is monic, then its polynomial extension norm `algNorm F u : F[X]` is monic. -/
theorem Monic.algNorm {u : K[X]} (hu : u.Monic) : (algNorm F u).Monic :=
  (monic_and_natDegree_algNorm_of_monic F hu).1

/-- For every `u : K[X]`, the leading coefficient of `algNorm F u` equals the field norm
`Algebra.norm F u.leadingCoeff`. -/
@[simp, grind =]
theorem leadingCoeff_algNorm (u : K[X]) :
    (algNorm F u).leadingCoeff = Algebra.norm F u.leadingCoeff := by
  by_cases hu : u = 0
  · subst hu; simp
  · set c := u.leadingCoeff
    have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hu
    set v := C c⁻¹ * u
    have hv_mon : v.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
    have hu_eq : u = C c * v := by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    calc
      (algNorm F u).leadingCoeff = (algNorm F (C c * v)).leadingCoeff := by rw [hu_eq]
      _ = Algebra.norm F c := by
        rw [algNorm_mul, algNorm_C, leadingCoeff_mul, leadingCoeff_C,
          hv_mon.algNorm.leadingCoeff, mul_one]

variable {F} in
/-- For every nonzero `u : K[X]`, `(algNorm F u).natDegree = Module.finrank F K * u.natDegree`. -/
theorem natDegree_algNorm {u : K[X]} (hu : u ≠ 0) :
    (algNorm F u).natDegree = Module.finrank F K * u.natDegree := by
  set c := u.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hu
  set v := C c⁻¹ * u
  have hv_mon : v.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc]
  have hv_deg : v.natDegree = u.natDegree := natDegree_C_mul (inv_ne_zero hc)
  have hu_eq : u = C c * v := by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  rw [hu_eq, algNorm_mul, algNorm_C, natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr hc),
    (monic_and_natDegree_algNorm_of_monic F hv_mon).2, hv_deg, natDegree_C_mul hc, hv_deg]

/-- Cayley--Hamilton divisibility: every `u : K[X]` divides `(algNorm F u).map (algebraMap F K)` in
`K[X]`. -/
theorem dvd_map_algNorm (u : K[X]) : u ∣ (algNorm F u).map (algebraMap F K) := by
  simpa [algNorm_def, Polynomial.algebraMap_def] using
    (Algebra.dvd_algebraMap_norm (R := F[X]) u)

end BasicAPI

end PolyBasis

/-! ### 2. Schinzel--Capelli composition irreducibility -/

section CompIrreducible

variable {F : Type*} [Field F]

/-- Canonical `F`-algebra isomorphism `AdjoinRoot f ≃ₐ[F] K` when `f : F[X]` is irreducible and
`α : K` satisfies `aeval α f = 0` and `F⟮α⟯ = ⊤`. -/
private noncomputable def adjoinRootAlgEquivOfAdjoinEqTop {K : Type*} [Field K] [Algebra F K]
    {f : F[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0)
    (hadj : IntermediateField.adjoin F {α} = ⊤) :
    AdjoinRoot f ≃ₐ[F] K := by
  have hFact : Fact (Irreducible f) := ⟨hf⟩
  let φ : AdjoinRoot f →ₐ[F] K := AdjoinRoot.liftAlgHom f (Algebra.ofId F K) α hα
  refine AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, fun y ↦ ?_⟩
  have hle : IntermediateField.adjoin F {α} ≤ φ.fieldRange := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root f (Algebra.ofId F K) α hα⟩
  exact hle (hadj ▸ IntermediateField.mem_top)

@[simp] private lemma adjoinRootAlgEquivOfAdjoinEqTop_root {K : Type*} [Field K] [Algebra F K]
    {f : F[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0)
    (hadj : IntermediateField.adjoin F {α} = ⊤) :
    adjoinRootAlgEquivOfAdjoinEqTop hf hα hadj (AdjoinRoot.root f) = α :=
  AdjoinRoot.liftAlgHom_root f (Algebra.ofId F K) α hα

@[simp] private lemma adjoinRootAlgEquivOfAdjoinEqTop_of {K : Type*} [Field K] [Algebra F K]
    {f : F[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0)
    (hadj : IntermediateField.adjoin F {α} = ⊤) (x : F) :
    adjoinRootAlgEquivOfAdjoinEqTop hf hα hadj (AdjoinRoot.of f x) = algebraMap F K x :=
  (adjoinRootAlgEquivOfAdjoinEqTop hf hα hadj).commutes x

/-- **Schinzel--Capelli composition irreducibility criterion (`AdjoinRoot` form)**: for an
irreducible polynomial `f : F[X]` over a field `F` and any `g : F[X]`, `f.comp g` is irreducible in
`F[X]` if and only if `g.map (AdjoinRoot.of f) - C (AdjoinRoot.root f)` is irreducible in
`(AdjoinRoot f)[X]`. -/
theorem irreducible_comp_iff_irreducible_map_sub_root {f g : F[X]} (hf : Irreducible f) :
    Irreducible (f.comp g) ↔ Irreducible (g.map (AdjoinRoot.of f) - C (AdjoinRoot.root f)) := by
  rw [Polynomial.irreducible_comp_iff, and_iff_right hf]

/-- **Schinzel--Capelli composition irreducibility theorem**: let `F` be a field, `f : F[X]` an
irreducible polynomial, `K / F` a field extension generated over `F` by a root `α : K` of `f`
(`aeval α f = 0` and `F⟮α⟯ = ⊤`), and `g : F[X]` any polynomial. Then `f.comp g` is irreducible in
`F[X]` if and only if `g.map (algebraMap F K) - C α` is irreducible in `K[X]`. -/
theorem irreducible_comp_iff_irreducible_map_sub_C {K : Type*} [Field K] [Algebra F K]
    {f g : F[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0)
    (hadj : IntermediateField.adjoin F {α} = ⊤) :
    Irreducible (f.comp g) ↔ Irreducible (g.map (algebraMap F K) - C α) := by
  rw [irreducible_comp_iff_irreducible_map_sub_root hf]
  let ePoly : (AdjoinRoot f)[X] ≃+* K[X] :=
    Polynomial.mapEquiv (adjoinRootAlgEquivOfAdjoinEqTop hf hα hadj).toRingEquiv
  have himg : ePoly (g.map (AdjoinRoot.of f) - C (AdjoinRoot.root f)) =
      g.map (algebraMap F K) - C α := by
    simp only [ePoly, mapEquiv_apply, Polynomial.map_sub, Polynomial.map_map, map_C]
    congr 2
    · ext x; exact adjoinRootAlgEquivOfAdjoinEqTop_of hf hα hadj x
    · exact adjoinRootAlgEquivOfAdjoinEqTop_root hf hα hadj
  rw [← himg]; exact (MulEquiv.irreducible_iff ePoly.toMulEquiv).symm

end CompIrreducible

/-! ### 3. Schinzel--Capelli norm identity and canonical factorization -/

section NormFactorization

attribute [local instance] Polynomial.algebra

variable {F : Type*} [Field F]

/-- Two `F`-algebra homomorphisms out of a finite simple extension `K = F⟮α⟯` agreeing on `α`
coincide. -/
private lemma algHom_ext_of_adjoin_eq_top {K A : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] [Semiring A] [Algebra F A] {α : K}
    (hadj : IntermediateField.adjoin F {α} = ⊤) {φ₁ φ₂ : K →ₐ[F] A} (hα : φ₁ α = φ₂ α) :
    φ₁ = φ₂ := by
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  let e : AdjoinRoot (minpoly F α) ≃ₐ[F] K :=
    adjoinRootAlgEquivOfAdjoinEqTop (minpoly.irreducible hα_int) (minpoly.aeval F α) hadj
  have heq : φ₁.comp e.toAlgHom = φ₂.comp e.toAlgHom := AdjoinRoot.algHom_ext (by simp [e, hα])
  ext x; rw [← e.apply_symm_apply x]; exact AlgHom.congr_fun heq (e.symm x)

/-- Forward `F[X]`-algebra homomorphism `AdjoinRoot ((minpoly F α).map C) →ₐ[F[X]] K[X]` sending
`AdjoinRoot.root ((minpoly F α).map C)` to `C α`. -/
private noncomputable def adjoinRootMapCPolyHom {K : Type*} [Field K] [Algebra F K] (α : K) :
    AdjoinRoot ((minpoly F α).map (C : F →+* F[X])) →ₐ[F[X]] K[X] :=
  AdjoinRoot.liftAlgHom ((minpoly F α).map (C : F →+* F[X])) (Algebra.ofId F[X] K[X]) (C α) <| by
    have heval₂_C (q : K[X]) : eval₂ C (C α) q = C (eval α q) := by
      induction q using Polynomial.induction_on' with
      | add p r hp hr => simp [hp, hr]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial]
    have hcomp :
        ((Algebra.ofId F[X] K[X] : F[X] →ₐ[F[X]] K[X]) : F[X] →+* K[X]).comp (C : F →+* F[X]) =
          C.comp (algebraMap F K) := by ext r; simp [Polynomial.algebraMap_def]
    rw [eval₂_map, hcomp, ← eval₂_map, heval₂_C, eval_map, ← aeval_def, minpoly.aeval F α, C_0]

/-- For a finite simple extension `K = F⟮α⟯` with minimal polynomial `m := minpoly F α`, `K[X]` is
isomorphic as an `F[X]`-algebra to `AdjoinRoot (m.map C)`, sending `AdjoinRoot.root (m.map C)` to
`C α`. -/
private noncomputable def adjoinRootMapCPolyAlgEquiv {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] {α : K} (hadj : IntermediateField.adjoin F {α} = ⊤) :
    AdjoinRoot ((minpoly F α).map (C : F →+* F[X])) ≃ₐ[F[X]] K[X] :=
  let m := minpoly F α
  let φ := adjoinRootMapCPolyHom (F := F) α
  let baseToAdj : F →+* AdjoinRoot (m.map (C : F →+* F[X])) :=
    (AdjoinRoot.of (m.map (C : F →+* F[X]))).comp C
  let baseAlgHom : F →ₐ[F] AdjoinRoot (m.map (C : F →+* F[X])) :=
    { baseToAdj with commutes' _ := rfl }
  have hroot_m : eval₂ baseToAdj (AdjoinRoot.root (m.map (C : F →+* F[X]))) m = 0 := by
    simpa [baseToAdj, eval₂_map] using AdjoinRoot.eval₂_root (m.map (C : F →+* F[X]))
  let κ₀ : AdjoinRoot m →ₐ[F] AdjoinRoot (m.map (C : F →+* F[X])) :=
    AdjoinRoot.liftAlgHom m baseAlgHom (AdjoinRoot.root (m.map (C : F →+* F[X]))) hroot_m
  let eK : AdjoinRoot m ≃ₐ[F] K :=
    adjoinRootAlgEquivOfAdjoinEqTop (minpoly.irreducible (Algebra.IsIntegral.isIntegral α))
      (minpoly.aeval F α) hadj
  let κ : K →ₐ[F] AdjoinRoot (m.map (C : F →+* F[X])) := κ₀.comp eK.symm.toAlgHom
  have hκα : κ α = AdjoinRoot.root (m.map (C : F →+* F[X])) := by
    have heK_symm : eK.symm α = AdjoinRoot.root m := eK.injective (by simp [eK])
    change κ₀ (eK.symm α) = _
    rw [heK_symm]; exact AdjoinRoot.liftAlgHom_root m baseAlgHom _ hroot_m
  let θRing : K[X] →+* AdjoinRoot (m.map (C : F →+* F[X])) :=
    eval₂RingHom κ.toRingHom (AdjoinRoot.of (m.map (C : F →+* F[X])) X)
  let θ : K[X] →ₐ[F[X]] AdjoinRoot (m.map (C : F →+* F[X])) :=
    { θRing with
      commutes' p := by
        change eval₂ κ.toRingHom (AdjoinRoot.of (m.map (C : F →+* F[X])) X)
          (p.map (algebraMap F K)) = AdjoinRoot.of (m.map (C : F →+* F[X])) p
        have hcomp : κ.toRingHom.comp (algebraMap F K) = baseToAdj := by ext r; exact κ.commutes r
        rw [eval₂_map, hcomp]
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [hp, hq]
        | monomial n a => simp [baseToAdj, ← C_mul_X_pow_eq_monomial] }
  AlgEquiv.ofAlgHom φ θ
    (by
      apply AlgHom.restrictScalars_injective F
      refine Polynomial.algHom_ext' (algHom_ext_of_adjoin_eq_top hadj ?_) ?_
      · change φ (θ (C α)) = C α
        have hθC : θ (C α) = κ α := by change eval₂ κ.toRingHom _ (C α) = κ α; simp
        rw [hθC, hκα]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
      · change φ (θ X) = X
        have hθX : θ X = AdjoinRoot.of (m.map (C : F →+* F[X])) X := by
          change eval₂ κ.toRingHom _ X = _; simp
        rw [hθX]; simpa [Polynomial.algebraMap_def] using φ.commutes X)
    (AdjoinRoot.algHom_ext <| by
      change θ (φ (AdjoinRoot.root (m.map (C : F →+* F[X])))) = _
      have hφr : φ (AdjoinRoot.root (m.map (C : F →+* F[X]))) = C α :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [hφr]; change eval₂ κ.toRingHom _ (C α) = _; simpa using hκα)

@[simp]
private lemma adjoinRootMapCPolyAlgEquiv_root {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] {α : K} (hadj : IntermediateField.adjoin F {α} = ⊤) :
    adjoinRootMapCPolyAlgEquiv hadj
      (AdjoinRoot.root ((minpoly F α).map (C : F →+* F[X]))) = C α := by
  rw [adjoinRootMapCPolyAlgEquiv, AlgEquiv.ofAlgHom_apply, adjoinRootMapCPolyHom,
    AdjoinRoot.liftAlgHom_root]

/-- **Schinzel--Capelli norm identity**: if `f : F[X]` is irreducible, `K / F` is a finite field
extension generated over `F` by a root `α : K` of `f` (`aeval α f = 0` and `F⟮α⟯ = ⊤`), and
`g : F[X]` is any polynomial, then
`algNorm F (g.map (algebraMap F K) - C α) = C f.leadingCoeff⁻¹ * f.comp g`. -/
theorem algNorm_map_sub_C_eq {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
    {f : F[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0)
    (hadj : IntermediateField.adjoin F {α} = ⊤) (g : F[X]) :
    algNorm F (g.map (algebraMap F K) - C α) = C f.leadingCoeff⁻¹ * f.comp g := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  have hmon : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hirr : Irreducible (C f.leadingCoeff⁻¹ * f) :=
    (Associated.irreducible
      ⟨Units.map C.toMonoidHom (Units.mk0 f.leadingCoeff⁻¹ (inv_ne_zero hlc)),
        by simp [mul_comm]⟩) hf
  have hmin : minpoly F α = C f.leadingCoeff⁻¹ * f :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [map_mul, hα]) hmon).symm
  let ψ := adjoinRootMapCPolyAlgEquiv hadj
  have hM_mon : ((minpoly F α).map (C : F →+* F[X])).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map C
  have hψ_arg :
      ψ (AdjoinRoot.of ((minpoly F α).map (C : F →+* F[X])) g -
          AdjoinRoot.root ((minpoly F α).map (C : F →+* F[X]))) =
        g.map (algebraMap F K) - C α := by
    have h1 : ψ (AdjoinRoot.of ((minpoly F α).map (C : F →+* F[X])) g) =
        g.map (algebraMap F K) := ψ.commutes g
    rw [map_sub, h1, adjoinRootMapCPolyAlgEquiv_root hadj]
  rw [← hψ_arg, algNorm_def, Algebra.norm_eq_of_algEquiv ψ,
    AdjoinRoot.norm_algebraMap_sub_root hM_mon g]
  have heval : ((minpoly F α).map (C : F →+* F[X])).eval g = (minpoly F α).comp g := by
    rw [eval_map, comp_eq_aeval]; rfl
  rw [heval, hmin, mul_comp, C_comp]

/-- Tower-degree and minimal-polynomial identification for a monic irreducible divisor `u : K[X]`
of `g.map (algebraMap F K) - C α` over `K = F⟮α⟯`: in `L := AdjoinRoot u` with canonical root `β`,
we have `algebraMap K L α = aeval β g`, `F⟮β⟯ = ⊤`, and `algNorm F u = minpoly F β`. -/
private lemma algNorm_eq_minpoly_root_of_dvd_map_sub_C {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] {α : K} (hadj : IntermediateField.adjoin F {α} = ⊤) {g : F[X]}
    {u : K[X]} [Fact (Irreducible u)] (hu_mon : u.Monic) (hu_irr : Irreducible u)
    (hdvd : u ∣ g.map (algebraMap F K) - C α) :
    algebraMap K (AdjoinRoot u) α = aeval (AdjoinRoot.root u) g ∧
      IntermediateField.adjoin F {AdjoinRoot.root u} =
        (⊤ : IntermediateField F (AdjoinRoot u)) ∧
      algNorm F u = minpoly F (AdjoinRoot.root u) := by
  set L := AdjoinRoot u
  set β : L := AdjoinRoot.root u
  have pbK : Module.Finite K L := (AdjoinRoot.powerBasis hu_irr.ne_zero).finite
  have hfinFL : FiniteDimensional F L := Module.Finite.trans K L
  have hβ_u : eval₂ (algebraMap K L) β u = 0 := AdjoinRoot.eval₂_root u
  have hβ_sub : eval₂ (algebraMap K L) β (g.map (algebraMap F K) - C α) = 0 :=
    eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap K L) β hdvd hβ_u
  have hα_eq : algebraMap K L α = aeval β g := by
    rw [eval₂_sub, eval₂_map, ← IsScalarTower.algebraMap_eq F K L, ← aeval_def, eval₂_C,
      sub_eq_zero] at hβ_sub
    exact hβ_sub.symm
  have htop : IntermediateField.adjoin F {β} = (⊤ : IntermediateField F L) := by
    have hβ_mem : β ∈ IntermediateField.adjoin F {β} := IntermediateField.mem_adjoin_simple_self F β
    have hg_mem (p : F[X]) : aeval β p ∈ IntermediateField.adjoin F {β} := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
        exact mul_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hβ_mem n)
    have hα_mem : algebraMap K L α ∈ IntermediateField.adjoin F {β} := hα_eq ▸ hg_mem g
    have hK_le : IntermediateField.adjoin F {α} ≤
        (IntermediateField.adjoin F {β}).comap (IsScalarTower.toAlgHom F K L) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hα_mem
    have hK_mem (y : K) : algebraMap K L y ∈ IntermediateField.adjoin F {β} :=
      hK_le (hadj ▸ IntermediateField.mem_top)
    have hmk_mem (p : K[X]) : AdjoinRoot.mk u p ∈ IntermediateField.adjoin F {β} := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
        exact mul_mem (hK_mem c) (pow_mem hβ_mem n)
    rw [eq_top_iff]; rintro z -; obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z; exact hmk_mem p
  have hβ_int : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  have hdeg_min : (minpoly F β).natDegree = Module.finrank F K * u.natDegree := by
    have h1 := IntermediateField.adjoin.finrank hβ_int
    have h2 : Module.finrank F (IntermediateField.adjoin F {β}) = Module.finrank F L := by
      rw [htop]; exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    have h3 : Module.finrank K L = u.natDegree := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis hu_irr.ne_zero), AdjoinRoot.powerBasis_dim]
    rw [← h1, h2, ← Module.finrank_mul_finrank F K L, h3]
  have haeval_norm : aeval β (algNorm F u) = 0 := by
    rw [aeval_def, IsScalarTower.algebraMap_eq F K L, ← eval₂_map]
    exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap K L) β (dvd_map_algNorm F u) hβ_u
  obtain ⟨q, hq⟩ := minpoly.dvd F β haeval_norm
  have hmin_mon : (minpoly F β).Monic := minpoly.monic hβ_int
  have hq_mon : q.Monic := hmin_mon.of_mul_monic_left (hq ▸ hu_mon.algNorm)
  have hdeg_eq : (algNorm F u).natDegree = (minpoly F β).natDegree + q.natDegree := by
    rw [hq, hmin_mon.natDegree_mul hq_mon]
  rw [natDegree_algNorm hu_mon.ne_zero, hdeg_min] at hdeg_eq
  have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_mon (by omega)
  exact ⟨hα_eq, htop, by rw [hq, hq1, mul_one]⟩

/-- **Schinzel--Capelli norm irreducibility**: for a finite simple field extension `K / F`
generated by `α : K` (`F⟮α⟯ = ⊤`) and any `g : F[X]`, every monic irreducible divisor `u : K[X]` of
`g.map (algebraMap F K) - C α` has monic and irreducible extension norm `algNorm F u` in `F[X]`. -/
theorem irreducible_algNorm_of_dvd_map_sub_C {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] {α : K} (hadj : IntermediateField.adjoin F {α} = ⊤) {g : F[X]}
    {u : K[X]} (hu_mon : u.Monic) (hu_irr : Irreducible u)
    (hdvd : u ∣ g.map (algebraMap F K) - C α) :
    (algNorm F u).Monic ∧ Irreducible (algNorm F u) := by
  have hFact : Fact (Irreducible u) := ⟨hu_irr⟩
  have pbK : Module.Finite K (AdjoinRoot u) := (AdjoinRoot.powerBasis hu_irr.ne_zero).finite
  have hfinFL : FiniteDimensional F (AdjoinRoot u) := Module.Finite.trans K (AdjoinRoot u)
  obtain ⟨-, -, hmin⟩ := algNorm_eq_minpoly_root_of_dvd_map_sub_C hadj hu_mon hu_irr hdvd
  exact ⟨hu_mon.algNorm, hmin ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral _)⟩

/-- **Schinzel--Capelli norm injectivity**: for a finite simple field extension `K / F` generated
by `α : K` (`F⟮α⟯ = ⊤`) and any `g : F[X]`, two monic irreducible divisors `u₁, u₂ : K[X]` of
`g.map (algebraMap F K) - C α` have equal extension norms `algNorm F u₁ = algNorm F u₂` if and only
if `u₁ = u₂`. -/
theorem algNorm_eq_iff_of_monic_irreducible_dvd_map_sub_C {K : Type*} [Field K] [Algebra F K]
    [FiniteDimensional F K] {α : K} (hadj : IntermediateField.adjoin F {α} = ⊤) {g : F[X]}
    {u₁ u₂ : K[X]} (hu₁_mon : u₁.Monic) (hu₁_irr : Irreducible u₁)
    (hdvd₁ : u₁ ∣ g.map (algebraMap F K) - C α) (hu₂_mon : u₂.Monic) (hu₂_irr : Irreducible u₂)
    (hdvd₂ : u₂ ∣ g.map (algebraMap F K) - C α) :
    algNorm F u₁ = algNorm F u₂ ↔ u₁ = u₂ := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hFact₁ : Fact (Irreducible u₁) := ⟨hu₁_irr⟩
  have hFact₂ : Fact (Irreducible u₂) := ⟨hu₂_irr⟩
  set L₁ := AdjoinRoot u₁; set β₁ : L₁ := AdjoinRoot.root u₁
  set L₂ := AdjoinRoot u₂; set β₂ : L₂ := AdjoinRoot.root u₂
  have pbK₁ : Module.Finite K L₁ := (AdjoinRoot.powerBasis hu₁_irr.ne_zero).finite
  have hfinFL₁ : FiniteDimensional F L₁ := Module.Finite.trans K L₁
  have pbK₂ : Module.Finite K L₂ := (AdjoinRoot.powerBasis hu₂_irr.ne_zero).finite
  have hfinFL₂ : FiniteDimensional F L₂ := Module.Finite.trans K L₂
  obtain ⟨hα₁, htop₁, hmin₁⟩ := algNorm_eq_minpoly_root_of_dvd_map_sub_C hadj hu₁_mon hu₁_irr hdvd₁
  obtain ⟨hα₂, -, hmin₂⟩ := algNorm_eq_minpoly_root_of_dvd_map_sub_C hadj hu₂_mon hu₂_irr hdvd₂
  have hmin_eq : minpoly F β₁ = minpoly F β₂ := hmin₁.symm.trans (hnorm.trans hmin₂)
  have hm_irr : Irreducible (minpoly F β₁) := minpoly.irreducible (Algebra.IsIntegral.isIntegral β₁)
  let e₁ : AdjoinRoot (minpoly F β₁) ≃ₐ[F] L₁ :=
    adjoinRootAlgEquivOfAdjoinEqTop hm_irr (minpoly.aeval F β₁) htop₁
  let φ₂ : AdjoinRoot (minpoly F β₁) →ₐ[F] L₂ :=
    AdjoinRoot.liftAlgHom (minpoly F β₁) (Algebra.ofId F L₂) β₂ (hmin_eq ▸ minpoly.aeval F β₂)
  let τ : L₁ →ₐ[F] L₂ := φ₂.comp e₁.symm.toAlgHom
  have hτ_β₁ : τ β₁ = β₂ := by
    have he₁ : e₁.symm β₁ = AdjoinRoot.root (minpoly F β₁) := e₁.injective (by simp [e₁])
    change φ₂ (e₁.symm β₁) = β₂; rw [he₁]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hτK : τ.comp (IsScalarTower.toAlgHom F K L₁) = IsScalarTower.toAlgHom F K L₂ := by
    refine algHom_ext_of_adjoin_eq_top hadj ?_
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    change τ (algebraMap K L₁ α) = algebraMap K L₂ α
    rw [hα₁, ← aeval_algHom_apply τ β₁ g, hτ_β₁, ← hα₂]
  have hu₁_β₁ : eval₂ (algebraMap K L₁) β₁ u₁ = 0 := AdjoinRoot.eval₂_root u₁
  have hu₁_β₂ : eval₂ (algebraMap K L₂) β₂ u₁ = 0 := by
    have hmap := congrArg τ hu₁_β₁
    have hτ_alg (x : K) : τ (algebraMap K L₁ x) = algebraMap K L₂ x := AlgHom.congr_fun hτK x
    rw [map_zero, eval₂_eq_sum] at hmap
    rw [eval₂_eq_sum, ← hτ_β₁]
    simpa [sum_def, map_sum, map_mul, map_pow, hτ_alg] using hmap
  have hmk : AdjoinRoot.mk u₂ u₁ = 0 := by
    have hev : AdjoinRoot.mk u₂ u₁ = eval₂ (algebraMap K L₂) β₂ u₁ := by
      rw [← AdjoinRoot.aeval_eq, aeval_def]
    rw [hev, hu₁_β₂]
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_zero.mp hmk
  have hr_unit : IsUnit r :=
    (hu₁_irr.isUnit_or_isUnit hr).resolve_left hu₂_irr.not_isUnit
  have hr_mon : r.Monic := hu₂_mon.of_mul_monic_left (hr ▸ hu₁_mon)
  have hr1 : r = 1 := eq_one_of_monic_natDegree_zero hr_mon (natDegree_eq_zero_of_isUnit hr_unit)
  rw [hr, hr1, mul_one]

/-- **Schinzel--Capelli canonical factorization transfer**: let `f : F[X]` be irreducible, let
`K / F` be a finite field extension generated over `F` by a root `α : K` of `f` (`aeval α f = 0`
and `F⟮α⟯ = ⊤`), and suppose `g.map (algebraMap F K) - C α = C c₁ * ∏ i : Fin k, u i ^ e i` in
`K[X]` where `u : Fin k → K[X]` is injective, each `u i` is monic and irreducible, and `0 < e i`
for all `i`. Then each `algNorm F (u i)` is monic and irreducible in `F[X]`, the map
`i ↦ algNorm F (u i)` is injective, and
`f.comp g = C (f.leadingCoeff * Algebra.norm F c₁) * ∏ i : Fin k, algNorm F (u i) ^ e i`. -/
theorem comp_eq_C_mul_prod_algNorm_pow {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
    {f g : F[X]} (hf : Irreducible f) {α : K} (hα : aeval α f = 0)
    (hadj : IntermediateField.adjoin F {α} = ⊤) {k : ℕ} {c₁ : K} {u : Fin k → K[X]}
    {e : Fin k → ℕ} (hfac : g.map (algebraMap F K) - C α = C c₁ * ∏ i : Fin k, u i ^ e i)
    (hinj : Function.Injective u) (hu : ∀ i, (u i).Monic ∧ Irreducible (u i))
    (he : ∀ i, 0 < e i) :
    (∀ i, (algNorm F (u i)).Monic ∧ Irreducible (algNorm F (u i))) ∧
      Function.Injective (fun i ↦ algNorm F (u i)) ∧
      f.comp g = C (f.leadingCoeff * Algebra.norm F c₁) * ∏ i : Fin k, algNorm F (u i) ^ e i := by
  have hdvd (i : Fin k) : u i ∣ g.map (algebraMap F K) - C α := by
    rw [hfac]
    exact (dvd_pow_self (u i) (he i).ne').trans
      ((Finset.dvd_prod_of_mem (fun j ↦ u j ^ e j) (Finset.mem_univ i)).trans (dvd_mul_left _ _))
  refine ⟨fun i ↦ irreducible_algNorm_of_dvd_map_sub_C hadj (hu i).1 (hu i).2 (hdvd i),
    fun i j hij ↦ hinj <|
      (algNorm_eq_iff_of_monic_irreducible_dvd_map_sub_C hadj (hu i).1 (hu i).2 (hdvd i)
        (hu j).1 (hu j).2 (hdvd j)).mp hij, ?_⟩
  have hnorm := congrArg (algNorm F) hfac
  rw [algNorm_map_sub_C_eq hf hα hadj g, algNorm_mul, algNorm_C, algNorm_prod] at hnorm
  simp only [algNorm_pow] at hnorm
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  calc
    f.comp g = C f.leadingCoeff * (C f.leadingCoeff⁻¹ * f.comp g) := by
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
    _ = C f.leadingCoeff * (C (Algebra.norm F c₁) * ∏ i : Fin k, algNorm F (u i) ^ e i) := by
      rw [hnorm]
    _ = C (f.leadingCoeff * Algebra.norm F c₁) * ∏ i : Fin k, algNorm F (u i) ^ e i := by
      rw [← mul_assoc, ← C_mul]

end NormFactorization

/-! ### 4. Concrete rational quartic witnesses -/

section RationalWitnesses

private lemma irreducible_X_sq_add_pos_rat {c : ℚ} (hc : 0 < c) :
    Irreducible (X ^ 2 + C c : ℚ[X]) := by
  have hdeg : (X ^ 2 + C c : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hroot : eval r (X ^ 2 + C c : ℚ[X]) = 0 :=
    (mem_roots (by intro h0; rw [h0] at hdeg; norm_num at hdeg)).mp hr
  simp only [eval_add, eval_pow, eval_X, eval_C] at hroot
  nlinarith [sq_nonneg r]

private lemma irreducible_X_sq_add_one_rat : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  simpa using irreducible_X_sq_add_pos_rat (c := 1) one_pos

private lemma irreducible_X_sq_add_four_rat : Irreducible (X ^ 2 + 4 : ℚ[X]) := by
  rw [← map_ofNat C 4]
  exact irreducible_X_sq_add_pos_rat (by norm_num)

/-- Over `ℚ(i) = AdjoinRoot (X ^ 2 + 1)`, the quadratic polynomial `X ^ 2 - C i` is irreducible. -/
theorem irreducible_X_sq_sub_C_root_X_sq_add_one_rat :
    Irreducible (X ^ 2 - C (AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])) :
      (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))[X]) := by
  set f₁ : ℚ[X] := X ^ 2 + 1
  have hf₁_irr : Irreducible f₁ := irreducible_X_sq_add_one_rat
  have hFact : Fact (Irreducible f₁) := ⟨hf₁_irr⟩
  have hdeg_f₁ : f₁.natDegree = 2 := by dsimp [f₁]; compute_degree!
  let pb := AdjoinRoot.powerBasis hf₁_irr.ne_zero
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hdeg_f₁]
  have hι_sq : (AdjoinRoot.root f₁) ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left (by simpa [f₁] using AdjoinRoot.eval₂_root f₁)
  set q : (AdjoinRoot f₁)[X] := X ^ 2 - C (AdjoinRoot.root f₁)
  have hq_mon : q.Monic := by dsimp [q]; exact (monic_X_pow 2).sub_of_left (by compute_degree!)
  have hq_deg : q.natDegree = 2 := by dsimp [q]; compute_degree!
  rw [hq_mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro z hz
  have hz_eval : z ^ 2 = AdjoinRoot.root f₁ := by
    simpa [q, sub_eq_zero] using (mem_roots hq_mon.ne_zero).mp hz
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set a : ℚ := pb.basis.repr z i0
  set b : ℚ := pb.basis.repr z i1
  have hb0 : pb.basis i0 = 1 := by simp [i0, PowerBasis.coe_basis]
  have hb1 : pb.basis i1 = AdjoinRoot.root f₁ := by
    simp [i1, PowerBasis.coe_basis, pb, AdjoinRoot.powerBasis_gen]
  have hz_decomp : z = algebraMap ℚ (AdjoinRoot f₁) a +
      algebraMap ℚ (AdjoinRoot f₁) b * AdjoinRoot.root f₁ := by
    have hsum := (pb.basis.sum_repr z).symm
    have hfin : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, i0, i1, Fin.ext_iff,
        true_iff]; omega
    rwa [hfin, Finset.sum_pair hi01, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
  have hsq : z ^ 2 = algebraMap ℚ (AdjoinRoot f₁) (a ^ 2 - b ^ 2) +
      algebraMap ℚ (AdjoinRoot f₁) (2 * a * b) * AdjoinRoot.root f₁ := by
    rw [hz_decomp]
    calc
      (algebraMap ℚ (AdjoinRoot f₁) a + algebraMap ℚ (AdjoinRoot f₁) b * AdjoinRoot.root f₁) ^ 2
        = algebraMap ℚ (AdjoinRoot f₁) (a ^ 2) +
            algebraMap ℚ (AdjoinRoot f₁) (2 * a * b) * AdjoinRoot.root f₁ +
            algebraMap ℚ (AdjoinRoot f₁) (b ^ 2) * (AdjoinRoot.root f₁) ^ 2 := by
          simp only [map_pow, map_mul, map_ofNat]; ring
      _ = algebraMap ℚ (AdjoinRoot f₁) (a ^ 2 - b ^ 2) +
            algebraMap ℚ (AdjoinRoot f₁) (2 * a * b) * AdjoinRoot.root f₁ := by
          rw [hι_sq, map_sub, map_pow, map_pow]; ring
  have hlin : (a ^ 2 - b ^ 2) • pb.basis i0 + (2 * a * b - 1) • pb.basis i1 = 0 := by
    rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one,
      RingHom.map_sub (algebraMap ℚ (AdjoinRoot f₁)) (2 * a * b) 1, map_one, sub_mul, one_mul,
      ← add_sub_assoc, ← hsq, hz_eval, sub_self]
  have hc0 : a ^ 2 - b ^ 2 = 0 := by
    have h := congrArg (fun x ↦ pb.basis.repr x i0) hlin
    rw [map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, pb.basis.repr_self,
      pb.basis.repr_self, add_apply, smul_apply, smul_apply] at h
    simpa [Finsupp.single_apply, hi01.symm] using h
  have hc1 : 2 * a * b - 1 = 0 := by
    have h := congrArg (fun x ↦ pb.basis.repr x i1) hlin
    rw [map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, pb.basis.repr_self,
      pb.basis.repr_self, add_apply, smul_apply, smul_apply] at h
    simpa [Finsupp.single_apply, hi01] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hc0) with hab | hab
  · rw [hab] at hc1
    exact (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨2 * b, by nlinarith⟩
  · rw [hab] at hc1; nlinarith [sq_nonneg b]

/-- Concrete Schinzel--Capelli irreducibility witness over `ℚ`: `(X ^ 2 + 1).comp (X ^ 2) =
X ^ 4 + 1` is irreducible in `ℚ[X]`. -/
theorem irreducible_X_sq_add_one_comp_X_sq_rat :
    Irreducible ((X ^ 2 + 1 : ℚ[X]).comp (X ^ 2)) ∧
      ((X ^ 2 + 1 : ℚ[X]).comp (X ^ 2) = X ^ 4 + 1) := by
  refine ⟨?_, by simp only [add_comp, pow_comp, X_comp, one_comp]; ring⟩
  rw [irreducible_comp_iff_irreducible_map_sub_root irreducible_X_sq_add_one_rat]
  simpa using irreducible_X_sq_sub_C_root_X_sq_add_one_rat

/-- Existence of a Gaussian root `ι` in `(X ^ 2 + 1 : ℚ[X]).SplittingField` generating `⊤` over `ℚ`
along with `-ι` and `2 * ι`. -/
private lemma exists_splittingField_root_X_sq_add_one_rat :
    ∃ ι : (X ^ 2 + 1 : ℚ[X]).SplittingField,
      aeval ι (X ^ 2 + 1 : ℚ[X]) = 0 ∧ ι ^ 2 + 1 = 0 ∧
      IntermediateField.adjoin ℚ {ι} = ⊤ ∧ IntermediateField.adjoin ℚ {-ι} = ⊤ ∧
      IntermediateField.adjoin ℚ {2 * ι} = ⊤ := by
  set p : ℚ[X] := X ^ 2 + 1
  set K := p.SplittingField
  have hp_irr : Irreducible p := irreducible_X_sq_add_one_rat
  have hp_deg : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hsplits : (p.map (algebraMap ℚ K)).Splits := SplittingField.splits p
  have hdeg_pos : (p.map (algebraMap ℚ K)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap ℚ K).injective,
      degree_eq_natDegree hp_irr.ne_zero, hp_deg]; decide
  let ι : K := rootOfSplits hsplits hdeg_pos
  have hι_eval : aeval ι p = 0 := by
    rw [aeval_def, ← eval_map]; exact eval_rootOfSplits hsplits hdeg_pos
  have hι_sq : ι ^ 2 + 1 = 0 := by simpa [p] using hι_eval
  have hadj_ι : IntermediateField.adjoin ℚ {ι} = ⊤ := by
    have htop_alg : Algebra.adjoin ℚ (p.rootSet K) = ⊤ := SplittingField.adjoin_rootSet p
    rw [eq_top_iff]; rintro x -
    have hsub : p.rootSet K ⊆ (IntermediateField.adjoin ℚ {ι} : Set K) := fun r hr ↦ by
      have hr_sq : r ^ 2 + 1 = 0 := by simpa [p] using aeval_eq_zero_of_mem_rootSet hr
      have heq_sq : r ^ 2 = ι ^ 2 := by
        rw [eq_neg_of_add_eq_zero_left hr_sq, eq_neg_of_add_eq_zero_left hι_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq_sq with rfl | rfl
      · exact IntermediateField.mem_adjoin_simple_self ℚ ι
      · exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ ι)
    have halg_le : Algebra.adjoin ℚ (p.rootSet K) ≤
        (IntermediateField.adjoin ℚ {ι}).toSubalgebra := Algebra.adjoin_le hsub
    exact halg_le (htop_alg ▸ Algebra.mem_top)
  have hadj_neg_ι : IntermediateField.adjoin ℚ {-ι} = ⊤ := by
    rw [← hadj_ι, le_antisymm_iff]
    refine ⟨?_, ?_⟩ <;> rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    · exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ ι)
    · simpa using neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-ι))
  have hadj_2ι : IntermediateField.adjoin ℚ {2 * ι} = ⊤ := by
    rw [← hadj_ι, le_antisymm_iff]
    refine ⟨?_, ?_⟩ <;> rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    · exact mul_mem (IntermediateField.algebraMap_mem _ 2)
        (IntermediateField.mem_adjoin_simple_self ℚ ι)
    · have hmem : (algebraMap ℚ K (2⁻¹) : K) * (2 * ι) ∈ IntermediateField.adjoin ℚ {2 * ι} :=
        mul_mem (IntermediateField.algebraMap_mem _ (2⁻¹))
          (IntermediateField.mem_adjoin_simple_self ℚ (2 * ι))
      have hhalf : (algebraMap ℚ K (2⁻¹) : K) * (2 * ι) = ι := by
        simp only [map_inv₀, map_ofNat]
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_mul]
      rwa [hhalf] at hmem
  exact ⟨ι, hι_eval, hι_sq, hadj_ι, hadj_neg_ι, hadj_2ι⟩

/-- Concrete Schinzel--Capelli norm factorization witness over `ℚ`: in the Gaussian rational
extension `K := (X ^ 2 + 1 : ℚ[X]).SplittingField`, there exists `ι : K` with `ι ^ 2 + 1 = 0` and
`ℚ⟮2 * ι⟯ = ⊤` such that `X ^ 2 - C (2 * ι) = (X - C (1 + ι)) * (X + C (1 + ι))`, the extension
norms of `X - C (1 + ι)` and `X + C (1 + ι)` are the distinct monic irreducible quadratics
`X ^ 2 - 2 * X + 2` and `X ^ 2 + 2 * X + 2`, and `X ^ 4 + 4` equals their product. -/
theorem exists_splittingField_algNorm_factorization_X_pow_four_add_four_rat :
    ∃ ι : (X ^ 2 + 1 : ℚ[X]).SplittingField,
      ι ^ 2 + 1 = 0 ∧ IntermediateField.adjoin ℚ {2 * ι} = ⊤ ∧
      algNorm ℚ (X - C (1 + ι)) = X ^ 2 - 2 * X + 2 ∧
      algNorm ℚ (X + C (1 + ι)) = X ^ 2 + 2 * X + 2 ∧
      Irreducible (X ^ 2 - 2 * X + 2 : ℚ[X]) ∧ Irreducible (X ^ 2 + 2 * X + 2 : ℚ[X]) ∧
      (X ^ 4 + 4 : ℚ[X]) = algNorm ℚ (X - C (1 + ι)) * algNorm ℚ (X + C (1 + ι)) ∧
      (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) := by
  let p : ℚ[X] := X ^ 2 + 1
  let K := p.SplittingField
  obtain ⟨ι, hι_eval, hι_sq, hadj_ι, hadj_neg_ι, hadj_2ι⟩ :=
    exists_splittingField_root_X_sq_add_one_rat
  have hp_irr : Irreducible p := irreducible_X_sq_add_one_rat
  have hp_lc : p.leadingCoeff = 1 :=
    ((monic_X_pow 2).add_of_left
      (by compute_degree! : (1 : ℚ[X]).degree < (X ^ 2).degree)).leadingCoeff
  have hnorm₁ : algNorm ℚ (X - C (1 + ι)) = X ^ 2 - 2 * X + 2 := by
    have hrw : (X - C (1 + ι) : K[X]) = (X - 1 : ℚ[X]).map (algebraMap ℚ K) - C ι := by
      simp [map_add, sub_sub]
    rw [hrw, algNorm_map_sub_C_eq hp_irr hι_eval hadj_ι (X - 1), hp_lc, inv_one, C_1, one_mul]
    dsimp [p]; simp only [add_comp, pow_comp, X_comp, one_comp]; ring
  have hneg_ι_eval : aeval (-ι) p = 0 := by
    have hsq : (-ι) ^ 2 + 1 = 0 := by simpa using hι_sq
    simpa [p] using hsq
  have hnorm₂ : algNorm ℚ (X + C (1 + ι)) = X ^ 2 + 2 * X + 2 := by
    have hrw : (X + C (1 + ι) : K[X]) = (X + 1 : ℚ[X]).map (algebraMap ℚ K) - C (-ι) := by
      simp [map_neg, map_add, sub_neg_eq_add, add_assoc]
    rw [hrw, algNorm_map_sub_C_eq hp_irr hneg_ι_eval hadj_neg_ι (X + 1), hp_lc, inv_one, C_1,
      one_mul]
    dsimp [p]; simp only [add_comp, pow_comp, X_comp, one_comp]; ring
  set f₂ : ℚ[X] := X ^ 2 + 4
  have hf₂_irr : Irreducible f₂ := irreducible_X_sq_add_four_rat
  have hf₂_mon : f₂.Monic := by
    dsimp [f₂]; rw [← map_ofNat C 4]; exact (monic_X_pow 2).add_of_left (by compute_degree!)
  have hsq : ι ^ 2 = -1 := eq_neg_of_add_eq_zero_left hι_sq
  have h2ι_eval : aeval (2 * ι) f₂ = 0 := by
    dsimp [f₂]; rw [map_add, map_pow, aeval_X, map_ofNat]
    calc (2 * ι) ^ 2 + 4 = 4 * ι ^ 2 + 4 := by ring
      _ = 0 := by rw [hsq]; ring
  let u : Fin 2 → K[X] := ![X - C (1 + ι), X + C (1 + ι)]
  let e : Fin 2 → ℕ := ![1, 1]
  have hfac : (X ^ 2 : ℚ[X]).map (algebraMap ℚ K) - C (2 * ι) =
      C (1 : K) * ∏ j : Fin 2, u j ^ e j := by
    have h1i : (1 + ι) ^ 2 = 2 * ι := by
      calc (1 + ι) ^ 2 = 1 + 2 * ι + ι ^ 2 := by ring
        _ = 2 * ι := by rw [hsq]; ring
    rw [Fin.prod_univ_two]
    simp only [u, e, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, C_1, one_mul,
      Polynomial.map_pow, map_X]
    rw [← h1i, C_pow]; ring
  have hinj : Function.Injective u := by
    have hne : X - C (1 + ι) ≠ X + C (1 + ι) := fun hab ↦ by
      have hc0 := congrArg (fun q ↦ q.coeff 0) hab
      simp only [coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero, zero_sub, zero_add] at hc0
      have hsum : (2 : K) * (1 + ι) = 0 := by
        rw [two_mul]; exact (congrArg (· + (1 + ι)) hc0.symm).trans (neg_add_cancel _)
      have hιm1 : ι = -1 :=
        eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hsum).resolve_left (by norm_num))
      rw [hιm1] at hι_sq; norm_num at hι_sq
    intro a b hab; fin_cases a <;> fin_cases b
    · rfl
    · exact (hne hab).elim
    · exact (hne hab.symm).elim
    · rfl
  have hu_mon_irr : ∀ j : Fin 2, (u j).Monic ∧ Irreducible (u j) := by
    have h1 : (X + C (1 + ι)).Monic ∧ Irreducible (X + C (1 + ι)) := by
      have hrew : X + C (1 + ι) = X - C (-(1 + ι)) := by rw [map_neg, sub_neg_eq_add]
      rw [hrew]; exact ⟨monic_X_sub_C _, irreducible_X_sub_C _⟩
    intro j; fin_cases j
    · exact ⟨monic_X_sub_C _, irreducible_X_sub_C _⟩
    · exact h1
  have he_pos : ∀ j : Fin 2, 0 < e j := fun j ↦ by fin_cases j <;> decide
  obtain ⟨hnorm_irr, -, hcomp_eq⟩ :=
    comp_eq_C_mul_prod_algNorm_pow hf₂_irr h2ι_eval hadj_2ι hfac hinj hu_mon_irr he_pos
  have hirr₁ : Irreducible (X ^ 2 - 2 * X + 2 : ℚ[X]) := by
    have h0 : Irreducible (algNorm ℚ (X - C (1 + ι))) := (hnorm_irr 0).2; rwa [hnorm₁] at h0
  have hirr₂ : Irreducible (X ^ 2 + 2 * X + 2 : ℚ[X]) := by
    have h1 : Irreducible (algNorm ℚ (X + C (1 + ι))) := (hnorm_irr 1).2; rwa [hnorm₂] at h1
  have hX4 : (X ^ 4 + 4 : ℚ[X]) = f₂.comp (X ^ 2) := by
    dsimp [f₂]; simp only [add_comp, pow_comp, X_comp, ofNat_comp]; ring
  have hprod_norm : (X ^ 4 + 4 : ℚ[X]) =
      algNorm ℚ (X - C (1 + ι)) * algNorm ℚ (X + C (1 + ι)) := by
    rw [hX4, hcomp_eq, hf₂_mon.leadingCoeff, map_one, mul_one, C_1, one_mul, Fin.prod_univ_two]
    simp [u, e]
  exact ⟨ι, hι_sq, hadj_2ι, hnorm₁, hnorm₂, hirr₁, hirr₂, hprod_norm, by
    rw [hprod_norm, hnorm₁, hnorm₂]⟩

/-- `X ^ 2 - 2 * X + 2` is irreducible in `ℚ[X]` as the extension norm of `X - (1 + i)` from
`ℚ(i)[X]`. -/
theorem irreducible_X_sq_sub_two_mul_X_add_two_rat : Irreducible (X ^ 2 - 2 * X + 2 : ℚ[X]) :=
  exists_splittingField_algNorm_factorization_X_pow_four_add_four_rat.choose_spec.2.2.2.2.1

/-- `X ^ 2 + 2 * X + 2` is irreducible in `ℚ[X]` as the extension norm of `X + (1 + i)` from
`ℚ(i)[X]`. -/
theorem irreducible_X_sq_add_two_mul_X_add_two_rat : Irreducible (X ^ 2 + 2 * X + 2 : ℚ[X]) :=
  exists_splittingField_algNorm_factorization_X_pow_four_add_four_rat.choose_spec.2.2.2.2.2.1

/-- Over `ℚ`, `X ^ 4 + 4 = (X ^ 2 + 4).comp (X ^ 2)` factors into the product of the two distinct
monic irreducible quadratics `X ^ 2 - 2 * X + 2` and `X ^ 2 + 2 * X + 2`. -/
theorem X_pow_four_add_four_eq_comp_and_mul_rat :
    (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 + 4 : ℚ[X]).comp (X ^ 2) ∧
      (X ^ 4 + 4 : ℚ[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) :=
  ⟨by simp only [add_comp, pow_comp, X_comp, ofNat_comp]; ring,
    exists_splittingField_algNorm_factorization_X_pow_four_add_four_rat.choose_spec.2.2.2.2.2.2.2⟩

end RationalWitnesses

end Polynomial
