module

public import PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.RingTheory.Polynomial.Resultant.Normalization

/-!
# Modular Root Density for Non-Monic Integral Polynomials and Zero-Density Squeeze

This module extends the modular root-density theorems of
`PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity` from monic polynomials to
arbitrary integral polynomials $f \in \mathbb{Z}[X]$ of positive degree whose image over
$\mathbb{Q}$ is separable, and records natural-density zero squeeze criteria for prime sets in
arbitrary number fields.

Given $f(X) = \sum_{i=0}^d a_i X^i \in R[X]$ with leading coefficient $c = a_d$, its *monic
rescaling* $f^{\mathrm{mon}}(X) := X^d + \sum_{i=0}^{d-1} a_i c^{d - 1 - i} X^i$ is monic of
degree $d$ (equal to $1$ when $d = 0$), agrees with `Polynomial.integralNormalization` on nonzero
polynomials, satisfies $f^{\mathrm{mon}}(c x) = c^{d - 1} f(x)$ for $d \ge 1$, shares the same
splitting field and Galois action on roots up to equivariant rescaling $\alpha \mapsto c \alpha$
over any field, and agrees with $f$ on `modRootPrimeSet` away from the finitely many primes
dividing $c$. Applying Frobenius's polynomial density theorem to $f^{\mathrm{mon}}$ yields the
exact natural and Dirichlet densities of `f.modRootPrimeSet` unconditionally.

## Main declarations

- `Polynomial.monicRescale`, `Polynomial.monicRescale_def`, `Polynomial.monicRescale_monic`,
  `Polynomial.natDegree_monicRescale`, `Polynomial.monicRescale_eq_integralNormalization`,
  `Polynomial.C_leadingCoeff_mul_monicRescale`, `Polynomial.monicRescale_of_monic`,
  `Polynomial.map_monicRescale`, `Polynomial.eval₂_monicRescale_mul`,
  `Polynomial.eval_monicRescale_mul`, `Polynomial.aeval_monicRescale_mul`,
  `Polynomial.discr_monicRescale`, `Polynomial.separable_monicRescale_iff`,
  `Polynomial.separable_monicRescale_map_rat`,
  `Polynomial.discr_monicRescale_ne_zero_of_separable`: monic rescaling API.
- `Polynomial.rootSetMonicRescaleEquiv`, `Polynomial.splittingFieldMonicRescaleAlgEquiv`,
  `Polynomial.galMonicRescaleMulEquiv`, `Polynomial.rootSetSplittingFieldMonicRescaleEquiv`,
  `Polynomial.fullCycleType_toPermHom_galMonicRescaleMulEquiv`,
  `Polynomial.fullCycleType_galActionHom_galMonicRescaleMulEquiv`: splitting-field isomorphism and
  Galois-equivariant root bijection preserving full cycle types and fixed-point existence.
- `Polynomial.mem_modRootPrimeSet_iff_monicRescale`,
  `Polynomial.finite_symmDiff_modRootPrimeSet_monicRescale`,
  `Polynomial.hasNaturalDensity_modRootPrimeSet_of_splits_of_separable`,
  `Polynomial.hasNaturalDensity_modRootPrimeSet_of_separable`,
  `Polynomial.hasDirichletDensity_modRootPrimeSet_of_separable`,
  `Polynomial.hasNaturalDensity_modRootPrimeSet_splittingField_of_separable`,
  `Polynomial.hasDirichletDensity_modRootPrimeSet_splittingField_of_separable`: unconditional
  natural and Dirichlet modular root-density theorems for separable integral polynomials.
- `Polynomial.monicRescale_two_mul_X_sq_add_one`, `Polynomial.not_monic_two_mul_X_sq_add_one`,
  `Polynomial.modRootPrimeSet_two_mul_X_sq_add_one_ne_monicRescale`,
  `Polynomial.hasNaturalDensity_modRootPrimeSet_two_mul_X_sq_add_one`,
  `Polynomial.hasDirichletDensity_modRootPrimeSet_two_mul_X_sq_add_one`: concrete non-monic
  witness of exact density $1 / 2$.
- `NumberField.Set.hasNaturalDensity_zero_of_subset_union_finite`,
  `NumberField.Set.hasNaturalDensity_zero_of_subset_union_finite_tendsto`: zero-density squeeze
  theorems for prime-ideal sets in arbitrary number fields.
-/

public section

open scoped NumberField symmDiff Topology
open IsDedekindDomain (HeightOneSpectrum)

namespace Polynomial

/-! ### Monic rescaling of polynomials -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The canonical *monic rescaling* of `f : R[X]` of degree `d = f.natDegree` and leading
coefficient `c = f.leadingCoeff`:
`X ^ d + ∑ i ∈ Finset.range d, monomial i (f.coeff i * c ^ (d - 1 - i))` (equal to `1` when
`d = 0`). -/
noncomputable def monicRescale (f : R[X]) : R[X] :=
  X ^ f.natDegree +
    ∑ i ∈ Finset.range f.natDegree,
      monomial i (f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i))

/-- Definitional unfolding of `Polynomial.monicRescale`. -/
theorem monicRescale_def (f : R[X]) :
    f.monicRescale =
      X ^ f.natDegree +
        ∑ i ∈ Finset.range f.natDegree,
          monomial i (f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i)) := by
  rw [monicRescale]

/-- The `i`-th coefficient of `f.monicRescale` for `i < f.natDegree`. -/
theorem coeff_monicRescale_of_lt (f : R[X]) {i : ℕ} (hi : i < f.natDegree) :
    f.monicRescale.coeff i = f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i) := by
  rw [monicRescale_def, coeff_add, coeff_X_pow, ite_eq_right hi.ne, zero_add,
    ← lcoeff_apply, map_sum, Finset.sum_eq_single i]
  · simp [lcoeff_apply]
  · intro j _ hji; simp [lcoeff_apply, coeff_monomial, hji]
  · intro hnotmem; exact (hnotmem (Finset.mem_range.mpr hi)).elim

/-- The coefficient of `f.monicRescale` in degree `f.natDegree` is `1`. -/
@[simp, grind =]
theorem coeff_monicRescale_natDegree (f : R[X]) : f.monicRescale.coeff f.natDegree = 1 := by
  rw [monicRescale_def, coeff_add, coeff_X_pow, ite_eq_left rfl, ← lcoeff_apply, map_sum,
    Finset.sum_eq_zero fun i hi ↦ by
      simp [lcoeff_apply, coeff_monomial, (Finset.mem_range.mp hi).ne], add_zero]

/-- All coefficients of `f.monicRescale` above `f.natDegree` vanish. -/
theorem coeff_monicRescale_of_gt (f : R[X]) {i : ℕ} (hi : f.natDegree < i) :
    f.monicRescale.coeff i = 0 := by
  rw [monicRescale_def, coeff_add, coeff_X_pow, ite_eq_right hi.ne', zero_add,
    ← lcoeff_apply, map_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by
    simp [lcoeff_apply, coeff_monomial, ((Finset.mem_range.mp hj).trans hi).ne]

@[simp] theorem monicRescale_zero : (0 : R[X]).monicRescale = 1 := by simp [monicRescale_def]

@[simp] theorem monicRescale_one : (1 : R[X]).monicRescale = 1 := by simp [monicRescale_def]

@[simp] theorem monicRescale_C (a : R) : (C a).monicRescale = 1 := by simp [monicRescale_def]

/-- `f.monicRescale` has the same natural degree as `f`. -/
@[simp, grind =]
theorem natDegree_monicRescale (f : R[X]) : f.monicRescale.natDegree = f.natDegree := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact congrArg Polynomial.natDegree (Subsingleton.elim _ _)
  · refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ coeff_monicRescale_of_gt f hi) ?_
    rw [coeff_monicRescale_natDegree]; exact one_ne_zero

/-- `f.monicRescale` is monic for every polynomial `f`. -/
theorem monicRescale_monic (f : R[X]) : f.monicRescale.Monic := by
  rw [Monic, leadingCoeff, natDegree_monicRescale, coeff_monicRescale_natDegree]

/-- On every nonzero polynomial, `Polynomial.monicRescale` coincides with
`Polynomial.integralNormalization`. -/
theorem monicRescale_eq_integralNormalization {f : R[X]} (hf : f ≠ 0) :
    f.monicRescale = f.integralNormalization := by
  ext i
  rcases lt_trichotomy i f.natDegree with hi | rfl | hi
  · rw [coeff_monicRescale_of_lt f hi, integralNormalization_coeff_ne_natDegree hi.ne]
  · rw [coeff_monicRescale_natDegree, integralNormalization_coeff_natDegree hf]
  · rw [coeff_monicRescale_of_gt f hi, integralNormalization_coeff_ne_natDegree hi.ne',
      coeff_eq_zero_of_natDegree_lt hi, zero_mul]

/-- Mapping `f.monicRescale` along a ring homomorphism not annihilating `f.leadingCoeff` commutes
with `monicRescale`. -/
theorem map_monicRescale {S : Type*} [Semiring S] (φ : R →+* S) {f : R[X]}
    (hlc : φ f.leadingCoeff ≠ 0) :
    f.monicRescale.map φ = (f.map φ).monicRescale := by
  have hf : f ≠ 0 := fun h ↦ hlc (by simp [h])
  have hmf : f.map φ ≠ 0 := leadingCoeff_ne_zero.mp <| by
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc]
  rw [monicRescale_eq_integralNormalization hf, monicRescale_eq_integralNormalization hmf,
    integralNormalization_map φ f hlc]

/-- Mapping `f.monicRescale` along an injective ring homomorphism always commutes with
`monicRescale`. -/
theorem map_monicRescale_of_injective {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) (f : R[X]) :
    f.monicRescale.map φ = (f.map φ).monicRescale := by
  by_cases hf : f = 0
  · subst hf; simp
  · exact map_monicRescale φ ((map_ne_zero_iff φ hφ).mpr (leadingCoeff_ne_zero.mpr hf))

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Multiplying `f.monicRescale` by `C f.leadingCoeff` recovers `f.scaleRoots f.leadingCoeff`. -/
theorem C_leadingCoeff_mul_monicRescale (f : R[X]) :
    C f.leadingCoeff * f.monicRescale = f.scaleRoots f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [monicRescale_eq_integralNormalization hf, mul_comm,
      integralNormalization_mul_C_leadingCoeff]

/-- A monic polynomial is unchanged by `monicRescale`. -/
theorem monicRescale_of_monic {f : R[X]} (hf : f.Monic) : f.monicRescale = f := by
  have h := C_leadingCoeff_mul_monicRescale f
  rwa [hf.leadingCoeff, map_one, one_mul, scaleRoots_one] at h

/-- Evaluation formula for `f.monicRescale` under any ring homomorphism into a commutative
semiring, valid for every polynomial of positive degree. -/
theorem eval₂_monicRescale_mul {S : Type*} [CommSemiring S] (φ : R →+* S) {f : R[X]}
    (hdeg : 1 ≤ f.natDegree) (x : S) :
    f.monicRescale.eval₂ φ (φ f.leadingCoeff * x) =
      φ f.leadingCoeff ^ (f.natDegree - 1) * f.eval₂ φ x := by
  rw [monicRescale_eq_integralNormalization (fun h ↦ by simp [h] at hdeg)]
  exact integralNormalization_eval₂_leadingCoeff_mul hdeg φ x

/-- Evaluation formula for `f.monicRescale` over the base ring `R`. -/
theorem eval_monicRescale_mul {f : R[X]} (hdeg : 1 ≤ f.natDegree) (x : R) :
    f.monicRescale.eval (f.leadingCoeff * x) =
      f.leadingCoeff ^ (f.natDegree - 1) * f.eval x := by
  simpa only [eval₂_id, RingHom.id_apply] using eval₂_monicRescale_mul (RingHom.id R) hdeg x

/-- Evaluation formula for `f.monicRescale` in any commutative `R`-algebra `A`. -/
theorem aeval_monicRescale_mul {A : Type*} [CommSemiring A] [Algebra R A] {f : R[X]}
    (hdeg : 1 ≤ f.natDegree) (x : A) :
    aeval (algebraMap R A f.leadingCoeff * x) f.monicRescale =
      algebraMap R A f.leadingCoeff ^ (f.natDegree - 1) * aeval x f := by
  simpa only [aeval_def] using eval₂_monicRescale_mul (algebraMap R A) hdeg x

end CommSemiring

section RingAndField

/-- Over any commutative ring, the discriminant of `f.monicRescale` for `f ≠ 0` equals
`f.leadingCoeff ^ ((f.natDegree - 1) * (f.natDegree - 2)) * f.discr`. -/
theorem discr_monicRescale {R : Type*} [CommRing R] {f : R[X]} (hf : f ≠ 0) :
    f.monicRescale.discr =
      f.leadingCoeff ^ ((f.natDegree - 1) * (f.natDegree - 2)) * f.discr := by
  rw [monicRescale_eq_integralNormalization hf, discr_integralNormalization]

/-- Over a field, `g.monicRescale = C g.leadingCoeff⁻¹ * g.scaleRoots g.leadingCoeff` for every
nonzero polynomial `g`. -/
theorem monicRescale_eq_C_inv_mul_scaleRoots {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0) :
    g.monicRescale = C g.leadingCoeff⁻¹ * g.scaleRoots g.leadingCoeff := by
  rw [← C_leadingCoeff_mul_monicRescale g, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg), map_one, one_mul]

/-- Over a field, a nonzero polynomial is separable iff its monic rescaling is separable. -/
theorem separable_monicRescale_iff {K : Type*} [Field K] {g : K[X]} (hg : g ≠ 0) :
    g.monicRescale.Separable ↔ g.Separable := by
  rw [← discr_ne_zero_iff (monicRescale_monic g).ne_zero, ← discr_ne_zero_iff hg,
    discr_monicRescale hg, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg), h⟩⟩

/-- If an integral polynomial `f` of positive degree is separable over `ℚ`, then so is its monic
rescaling. -/
theorem separable_monicRescale_map_rat {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.monicRescale.map (Int.castRingHom ℚ)).Separable := by
  have hmap_ne : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr
      (fun h ↦ by simp [h] at hdeg)
  rw [map_monicRescale_of_injective Int.cast_injective f]
  exact (separable_monicRescale_iff hmap_ne).mpr hsep

/-- If an integral polynomial `f` of positive degree is separable over `ℚ`, then its monic
rescaling has nonzero integer discriminant. -/
theorem discr_monicRescale_ne_zero_of_separable {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) : f.monicRescale.discr ≠ 0 := by
  rw [(monicRescale_monic f).discr_ne_zero_iff_separable_map ℚ,
    show algebraMap ℤ ℚ = Int.castRingHom ℚ from Subsingleton.elim _ _]
  exact separable_monicRescale_map_rat hdeg hsep

end RingAndField

/-! ### Splitting field isomorphism and Galois-equivariant root bijection -/

section SplittingFieldEquiv

private theorem one_mem_fullCycleType_iff_exists_apply_eq' {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : 1 ∈ π.fullCycleType ↔ ∃ x : α, π x = x := by
  rw [← Multiset.count_pos, Equiv.Perm.count_one_fullCycleType_eq_card_filter,
    Finset.card_pos, Finset.filter_nonempty_iff]
  simp

private theorem galActionHom_eq_permCongr_toPermHom' {F : Type*} [Field F] (p : F[X])
    (L : Type*) [Field L] [Algebra F L] [Fact ((p.map (algebraMap F L)).Splits)] (σ : p.Gal) :
    Gal.galActionHom p L σ = (Gal.rootsEquivRootsAux p L).permCongr
      (MulAction.toPermHom p.Gal (p.rootSet p.SplittingField) σ) := by ext; rfl

section Extension

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Over a field, `g` and `g.monicRescale` split in exactly the same extensions `E / K`. -/
theorem splits_map_monicRescale_iff {g : K[X]} (hg : g ≠ 0) :
    (g.monicRescale.map (algebraMap K E)).Splits ↔ (g.map (algebraMap K E)).Splits := by
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have hlcE : algebraMap K E g.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective (algebraMap K E))).mpr hlc
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hmul : C (algebraMap K E g.leadingCoeff) *
        (g.monicRescale.map (algebraMap K E)).scaleRoots (algebraMap K E g.leadingCoeff⁻¹) =
        g.map (algebraMap K E) := by
      rw [← scaleRoots_C (algebraMap K E g.leadingCoeff⁻¹) (algebraMap K E g.leadingCoeff),
        ← mul_scaleRoots_of_noZeroDivisors, ← Polynomial.map_C, ← Polynomial.map_mul,
        C_leadingCoeff_mul_monicRescale, map_scaleRoots g g.leadingCoeff (algebraMap K E) hlcE,
        ← scaleRoots_mul, ← map_mul, mul_inv_cancel₀ hlc, map_one, scaleRoots_one]
    rw [← hmul]; exact Splits.mul (Splits.C _) (hs.scaleRoots _)
  · rw [monicRescale_eq_C_inv_mul_scaleRoots hg, Polynomial.map_mul, Polynomial.map_C,
      map_scaleRoots g g.leadingCoeff (algebraMap K E) hlcE]
    exact Splits.mul (Splits.C _) (hs.scaleRoots _)

/-- Over any extension `E / K`, the roots of `g.monicRescale` are those of `g` scaled by
`algebraMap K E g.leadingCoeff`. -/
theorem roots_map_monicRescale {g : K[X]} (hg : g ≠ 0) :
    (g.monicRescale.map (algebraMap K E)).roots =
      (g.map (algebraMap K E)).roots.map (algebraMap K E g.leadingCoeff * ·) := by
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have hlcE : algebraMap K E g.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective (algebraMap K E))).mpr hlc
  have hinvE : algebraMap K E g.leadingCoeff⁻¹ ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective (algebraMap K E))).mpr (inv_ne_zero hlc)
  rw [monicRescale_eq_C_inv_mul_scaleRoots hg, Polynomial.map_mul, Polynomial.map_C,
    roots_C_mul _ hinvE, map_scaleRoots g g.leadingCoeff (algebraMap K E) hlcE,
    roots_scaleRoots _ hlcE.isUnit]

/-- Multiplication by `algebraMap K E g.leadingCoeff` identifies `g.rootSet E` with
`g.monicRescale.rootSet E`. -/
theorem mem_rootSet_monicRescale_iff {g : K[X]} (hg : g ≠ 0) {x : E} :
    algebraMap K E g.leadingCoeff * x ∈ g.monicRescale.rootSet E ↔ x ∈ g.rootSet E := by
  classical
  have hlcE : algebraMap K E g.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective (algebraMap K E))).mpr (leadingCoeff_ne_zero.mpr hg)
  simp only [rootSet, Finset.mem_coe, Multiset.mem_toFinset, roots_map_monicRescale hg,
    Multiset.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ mul_left_cancel₀ hlcE hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Explicit bijection `α ↦ algebraMap K E g.leadingCoeff * α` between `g.rootSet E` and
`g.monicRescale.rootSet E`. -/
noncomputable def rootSetMonicRescaleEquiv {g : K[X]} (hg : g ≠ 0) :
    g.rootSet E ≃ g.monicRescale.rootSet E where
  toFun α := ⟨algebraMap K E g.leadingCoeff * α.val,
      (mem_rootSet_monicRescale_iff hg).mpr α.property⟩
  invFun β := ⟨algebraMap K E g.leadingCoeff⁻¹ * β.val,
    (mem_rootSet_monicRescale_iff hg).mp <| by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg), map_one, one_mul]
      exact β.property⟩
  left_inv α := Subtype.ext <| by
    dsimp only
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg), map_one, one_mul]
  right_inv β := Subtype.ext <| by
    dsimp only
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg), map_one, one_mul]

@[simp, grind =]
theorem rootSetMonicRescaleEquiv_apply {g : K[X]} (hg : g ≠ 0) (α : g.rootSet E) :
    (rootSetMonicRescaleEquiv (E := E) hg α : E) = algebraMap K E g.leadingCoeff * α := by
  rw [rootSetMonicRescaleEquiv]; rfl

@[simp, grind =]
theorem rootSetMonicRescaleEquiv_symm_apply {g : K[X]} (hg : g ≠ 0)
    (β : g.monicRescale.rootSet E) :
    ((rootSetMonicRescaleEquiv (E := E) hg).symm β : E) =
      algebraMap K E g.leadingCoeff⁻¹ * β := by
  rw [rootSetMonicRescaleEquiv]; rfl

/-- The root-rescaling bijection commutes with every `K`-algebra automorphism of `E`. -/
theorem rootSetMonicRescaleEquiv_algEquiv {g : K[X]} (hg : g ≠ 0) (τ : E ≃ₐ[K] E)
    (α : g.rootSet E) :
    τ (rootSetMonicRescaleEquiv (E := E) hg α : E) =
      algebraMap K E g.leadingCoeff * τ α := by
  rw [rootSetMonicRescaleEquiv_apply, map_mul, τ.commutes]

/-- Inside any extension `E / K`, the roots of `g` and `g.monicRescale` generate the same
`K`-subalgebra. -/
theorem adjoin_rootSet_monicRescale {g : K[X]} (hg : g ≠ 0) :
    Algebra.adjoin K (g.monicRescale.rootSet E) = Algebra.adjoin K (g.rootSet E) := by
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  refine le_antisymm (Algebra.adjoin_le fun β hβ ↦ ?_) (Algebra.adjoin_le fun α hα ↦ ?_)
  · rw [← show algebraMap K E g.leadingCoeff * (algebraMap K E g.leadingCoeff⁻¹ * β) = β by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ((rootSetMonicRescaleEquiv (E := E) hg).symm ⟨β, hβ⟩).property)
  · rw [← show algebraMap K E g.leadingCoeff⁻¹ * (algebraMap K E g.leadingCoeff * α) = α by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ((mem_rootSet_monicRescale_iff hg).mpr hα))

/-- An extension `E / K` is a splitting field for `g.monicRescale` iff it is one for `g`. -/
theorem isSplittingField_monicRescale_iff {g : K[X]} (hg : g ≠ 0) :
    g.monicRescale.IsSplittingField K E ↔ g.IsSplittingField K E :=
  ⟨fun h ↦ ⟨(splits_map_monicRescale_iff hg).mp h.splits,
      (adjoin_rootSet_monicRescale hg).symm.trans h.adjoin_rootSet⟩,
    fun h ↦ ⟨(splits_map_monicRescale_iff hg).mpr h.splits,
      (adjoin_rootSet_monicRescale hg).trans h.adjoin_rootSet⟩⟩

end Extension

section BaseField

variable {K : Type*} [Field K]

/-- Canonical `K`-algebra isomorphism `g.SplittingField ≃ₐ[K] g.monicRescale.SplittingField`. -/
noncomputable def splittingFieldMonicRescaleAlgEquiv {g : K[X]} (hg : g ≠ 0) :
    g.SplittingField ≃ₐ[K] g.monicRescale.SplittingField :=
  have : g.monicRescale.IsSplittingField K g.SplittingField :=
    (isSplittingField_monicRescale_iff hg).mpr (inferInstance : g.IsSplittingField K _)
  IsSplittingField.algEquiv g.SplittingField g.monicRescale

/-- Group isomorphism `g.Gal ≃* g.monicRescale.Gal` induced by conjugation along
`Polynomial.splittingFieldMonicRescaleAlgEquiv`. -/
noncomputable def galMonicRescaleMulEquiv {g : K[X]} (hg : g ≠ 0) :
    g.Gal ≃* g.monicRescale.Gal where
  toFun σ := (splittingFieldMonicRescaleAlgEquiv hg).symm.trans
    (σ.trans (splittingFieldMonicRescaleAlgEquiv hg))
  invFun τ := (splittingFieldMonicRescaleAlgEquiv hg).trans
    (τ.trans (splittingFieldMonicRescaleAlgEquiv hg).symm)
  left_inv σ := AlgEquiv.ext fun x ↦ by
    change (splittingFieldMonicRescaleAlgEquiv hg).symm
      ((splittingFieldMonicRescaleAlgEquiv hg)
        (σ ((splittingFieldMonicRescaleAlgEquiv hg).symm
          ((splittingFieldMonicRescaleAlgEquiv hg) x)))) = σ x
    simp
  right_inv τ := AlgEquiv.ext fun x ↦ by
    change (splittingFieldMonicRescaleAlgEquiv hg)
      ((splittingFieldMonicRescaleAlgEquiv hg).symm
        (τ ((splittingFieldMonicRescaleAlgEquiv hg)
          ((splittingFieldMonicRescaleAlgEquiv hg).symm x)))) = τ x
    simp
  map_mul' σ₁ σ₂ := AlgEquiv.ext fun x ↦ by
    change (splittingFieldMonicRescaleAlgEquiv hg)
        (σ₁ (σ₂ ((splittingFieldMonicRescaleAlgEquiv hg).symm x))) =
      (splittingFieldMonicRescaleAlgEquiv hg)
        (σ₁ ((splittingFieldMonicRescaleAlgEquiv hg).symm
          ((splittingFieldMonicRescaleAlgEquiv hg)
            (σ₂ ((splittingFieldMonicRescaleAlgEquiv hg).symm x)))))
    simp

@[simp]
theorem galMonicRescaleMulEquiv_apply {g : K[X]} (hg : g ≠ 0) (σ : g.Gal)
    (x : g.monicRescale.SplittingField) :
    galMonicRescaleMulEquiv hg σ x =
      splittingFieldMonicRescaleAlgEquiv hg
        (σ ((splittingFieldMonicRescaleAlgEquiv hg).symm x)) := by
  rw [galMonicRescaleMulEquiv]; rfl

/-- Bijection between splitting-field root sets of `g` and `g.monicRescale` induced by
`α ↦ g.leadingCoeff * α` and `Polynomial.splittingFieldMonicRescaleAlgEquiv`. -/
noncomputable def rootSetSplittingFieldMonicRescaleEquiv {g : K[X]} (hg : g ≠ 0) :
    g.rootSet g.SplittingField ≃ g.monicRescale.rootSet g.monicRescale.SplittingField :=
  (rootSetMonicRescaleEquiv (E := g.SplittingField) hg).trans
    { toFun := fun β ↦ ⟨splittingFieldMonicRescaleAlgEquiv hg β.val,
        rootSet_mapsTo (splittingFieldMonicRescaleAlgEquiv hg).toAlgHom β.property⟩
      invFun := fun γ ↦ ⟨(splittingFieldMonicRescaleAlgEquiv hg).symm γ.val,
        rootSet_mapsTo (splittingFieldMonicRescaleAlgEquiv hg).symm.toAlgHom γ.property⟩
      left_inv := fun _ ↦ Subtype.ext (AlgEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (AlgEquiv.apply_symm_apply _ _) }

@[simp]
theorem rootSetSplittingFieldMonicRescaleEquiv_apply {g : K[X]} (hg : g ≠ 0)
    (α : g.rootSet g.SplittingField) :
    (rootSetSplittingFieldMonicRescaleEquiv hg α : g.monicRescale.SplittingField) =
      algebraMap K g.monicRescale.SplittingField g.leadingCoeff *
        splittingFieldMonicRescaleAlgEquiv hg α := by
  rw [rootSetSplittingFieldMonicRescaleEquiv]
  change splittingFieldMonicRescaleAlgEquiv hg
      (rootSetMonicRescaleEquiv (E := g.SplittingField) hg α : g.SplittingField) = _
  rw [rootSetMonicRescaleEquiv_apply, map_mul, AlgEquiv.commutes]

/-- `Polynomial.rootSetSplittingFieldMonicRescaleEquiv` is equivariant with respect to
`Polynomial.galMonicRescaleMulEquiv`. -/
theorem galMonicRescaleMulEquiv_rootSet_apply {g : K[X]} (hg : g ≠ 0) (σ : g.Gal)
    (α : g.rootSet g.SplittingField) :
    galMonicRescaleMulEquiv hg σ (rootSetSplittingFieldMonicRescaleEquiv hg α : _) =
      rootSetSplittingFieldMonicRescaleEquiv hg (σ • α) := by
  rw [galMonicRescaleMulEquiv_apply, rootSetSplittingFieldMonicRescaleEquiv_apply,
    rootSetSplittingFieldMonicRescaleEquiv_apply, map_mul, AlgEquiv.commutes,
    AlgEquiv.symm_apply_apply, map_mul, AlgHomClass.commutes, map_mul, AlgEquiv.commutes]
  rfl

/-- The permutation actions of `g.Gal` and `g.monicRescale.Gal` on splitting-field root sets are
conjugate via `Polynomial.rootSetSplittingFieldMonicRescaleEquiv`. -/
theorem toPermHom_galMonicRescaleMulEquiv {g : K[X]} (hg : g ≠ 0) (σ : g.Gal) :
    MulAction.toPermHom g.monicRescale.Gal
        (g.monicRescale.rootSet g.monicRescale.SplittingField) (galMonicRescaleMulEquiv hg σ) =
      (rootSetSplittingFieldMonicRescaleEquiv hg).permCongr
        (MulAction.toPermHom g.Gal (g.rootSet g.SplittingField) σ) := by
  ext γ
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.permCongr_apply]
  have h := galMonicRescaleMulEquiv_rootSet_apply hg σ
    ((rootSetSplittingFieldMonicRescaleEquiv hg).symm γ)
  rwa [Equiv.apply_symm_apply] at h

/-- `Polynomial.galMonicRescaleMulEquiv` preserves full cycle types on splitting-field roots. -/
theorem fullCycleType_toPermHom_galMonicRescaleMulEquiv {g : K[X]} (hg : g ≠ 0)
    [DecidableEq g.SplittingField] [DecidableEq g.monicRescale.SplittingField] (σ : g.Gal) :
    (MulAction.toPermHom g.monicRescale.Gal
        (g.monicRescale.rootSet g.monicRescale.SplittingField)
        (galMonicRescaleMulEquiv hg σ)).fullCycleType =
      (MulAction.toPermHom g.Gal (g.rootSet g.SplittingField) σ).fullCycleType := by
  rw [toPermHom_galMonicRescaleMulEquiv hg σ, Equiv.Perm.fullCycleType_permCongr]

/-- `Polynomial.galMonicRescaleMulEquiv` preserves fixed-root existence in the splitting field. -/
theorem exists_fix_splittingField_galMonicRescaleMulEquiv_iff {g : K[X]} (hg : g ≠ 0)
    (σ : g.Gal) :
    (∃ β : g.monicRescale.rootSet g.monicRescale.SplittingField,
        galMonicRescaleMulEquiv hg σ (β : _) = β) ↔
      ∃ α : g.rootSet g.SplittingField, σ (α : _) = α := by
  refine (rootSetSplittingFieldMonicRescaleEquiv hg).symm.exists_congr_left.trans <|
    exists_congr fun α ↦ ?_
  simp only [Equiv.symm_symm]
  rw [galMonicRescaleMulEquiv_rootSet_apply hg σ α, ← Subtype.ext_iff, Equiv.apply_eq_iff_eq,
    Subtype.ext_iff]
  rfl

end BaseField

section ExtensionCycleType

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- `Polynomial.galMonicRescaleMulEquiv` preserves full cycle types on the roots in any common
splitting extension `E / K`. -/
theorem fullCycleType_galActionHom_galMonicRescaleMulEquiv {g : K[X]} (hg : g ≠ 0)
    [DecidableEq E]
    [Fact ((g.map (algebraMap K E)).Splits)]
    [Fact ((g.monicRescale.map (algebraMap K E)).Splits)] (σ : g.Gal) :
    (Gal.galActionHom g.monicRescale E (galMonicRescaleMulEquiv hg σ)).fullCycleType =
      (Gal.galActionHom g E σ).fullCycleType := by
  classical
  rw [galActionHom_eq_permCongr_toPermHom' g.monicRescale E, Equiv.Perm.fullCycleType_permCongr,
    galActionHom_eq_permCongr_toPermHom' g E, Equiv.Perm.fullCycleType_permCongr,
    fullCycleType_toPermHom_galMonicRescaleMulEquiv hg σ]

/-- `Polynomial.galMonicRescaleMulEquiv` preserves fixed-root existence in any common splitting
extension `E / K`. -/
theorem exists_fix_galActionHom_galMonicRescaleMulEquiv_iff {g : K[X]} (hg : g ≠ 0)
    [Fact ((g.map (algebraMap K E)).Splits)]
    [Fact ((g.monicRescale.map (algebraMap K E)).Splits)] (σ : g.Gal) :
    (∃ β : g.monicRescale.rootSet E,
        Gal.galActionHom g.monicRescale E (galMonicRescaleMulEquiv hg σ) β = β) ↔
      ∃ α : g.rootSet E, Gal.galActionHom g E σ α = α := by
  classical
  rw [← one_mem_fullCycleType_iff_exists_apply_eq', ← one_mem_fullCycleType_iff_exists_apply_eq',
    fullCycleType_galActionHom_galMonicRescaleMulEquiv hg σ]

end ExtensionCycleType

end SplittingFieldEquiv

/-! ### Finite symmetric difference and non-monic modular root density -/

section NonMonicDensity

attribute [local instance] Gal.splits_ℚ_ℂ

/-- Away from the primes dividing `f.leadingCoeff`, `f` has a root modulo `p = N(𝔭)` if and only
if `f.monicRescale` does. -/
theorem mem_modRootPrimeSet_iff_monicRescale {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)}
    (hlc : ¬ (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.leadingCoeff) :
    𝔭 ∈ f.modRootPrimeSet ↔ 𝔭 ∈ f.monicRescale.modRootPrimeSet := by
  set φ := Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))
  have hc : φ f.leadingCoeff ≠ 0 := by simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc
  rw [mem_modRootPrimeSet_iff_eval₂_eq_zero, mem_modRootPrimeSet_iff_eval₂_eq_zero]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨φ f.leadingCoeff * x, by rw [eval₂_monicRescale_mul φ hdeg x, hx,
    mul_zero]⟩, fun ⟨y, hy⟩ ↦ ⟨(φ f.leadingCoeff)⁻¹ * y, ?_⟩⟩
  have h0 := eval₂_monicRescale_mul φ hdeg ((φ f.leadingCoeff)⁻¹ * y)
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, hy] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ hc)

/-- For any integral polynomial `f` of positive degree, `f.modRootPrimeSet` and
`f.monicRescale.modRootPrimeSet` have finite symmetric difference. -/
theorem finite_symmDiff_modRootPrimeSet_monicRescale {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree) :
    (f.modRootPrimeSet ∆ f.monicRescale.modRootPrimeSet).Finite := by
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hdeg)
  have hbad : {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
      (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.leadingCoeff}.Finite := by
    refine Set.Finite.of_finite_image ((f.leadingCoeff.natAbs.divisors.finite_toSet).subset ?_)
      (fun 𝔭₁ _ 𝔭₂ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
    rintro _ ⟨𝔭, h𝔭, rfl⟩
    have hdvd : (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ f.leadingCoeff := h𝔭
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hdvd
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr
      ⟨Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hlc_ne⟩)
  refine hbad.subset fun 𝔭 h𝔭 ↦ ?_
  by_contra hndvd
  have hiff := mem_modRootPrimeSet_iff_monicRescale hdeg hndvd
  rw [Set.mem_symmDiff] at h𝔭
  tauto

private theorem card_fix_galActionHom_eq_of_eq {q₁ q₂ : ℚ[X]} (h : q₁ = q₂)
    (E : Type*) [Field E] [Algebra ℚ E]
    [Fact ((q₁.map (algebraMap ℚ E)).Splits)] [Fact ((q₂.map (algebraMap ℚ E)).Splits)] :
    (Nat.card {σ : q₁.Gal // ∃ α : q₁.rootSet E, Gal.galActionHom q₁ E σ α = α} : ℝ) /
        (Nat.card q₁.Gal : ℝ) =
      (Nat.card {σ : q₂.Gal // ∃ α : q₂.rootSet E, Gal.galActionHom q₂ E σ α = α} : ℝ) /
        (Nat.card q₂.Gal : ℝ) := by subst h; rfl

/-- **Non-monic modular root density (natural density, general splitting extension).** -/
theorem hasNaturalDensity_modRootPrimeSet_of_splits_of_separable {f : ℤ[X]}
    (hdeg : 1 ≤ f.natDegree) (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (E : Type*) [Field E] [Algebra ℚ E]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)] :
    NumberField.Set.HasNaturalDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet E,
            Gal.galActionHom (f.map (Int.castRingHom ℚ)) E σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  set g := f.map (Int.castRingHom ℚ)
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr
    (fun h ↦ by simp [h] at hdeg)
  have hmap : f.monicRescale.map (Int.castRingHom ℚ) = g.monicRescale :=
    map_monicRescale_of_injective Int.cast_injective f
  have : Fact ((g.monicRescale.map (algebraMap ℚ E)).Splits) :=
    ⟨(splits_map_monicRescale_iff hg).mpr Fact.out⟩
  have : Fact (((f.monicRescale.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits) :=
    ⟨hmap.symm ▸ Fact.out⟩
  have hmon_dens :=
    (hasNaturalDensity_modRootPrimeSet_of_splits (monicRescale_monic f)
      (discr_monicRescale_ne_zero_of_separable hdeg hsep) E).of_finite_symmDiff
      (finite_symmDiff_modRootPrimeSet_monicRescale hdeg)
  rw [card_fix_galActionHom_eq_of_eq hmap E,
    ← Nat.card_congr (galMonicRescaleMulEquiv hg).toEquiv,
    ← Nat.card_congr ((galMonicRescaleMulEquiv hg).toEquiv.subtypeEquiv
      fun σ ↦ (exists_fix_galActionHom_galMonicRescaleMulEquiv_iff hg σ).symm)] at hmon_dens
  exact hmon_dens

/-- **Non-monic modular root density (natural density, complex roots).** -/
theorem hasNaturalDensity_modRootPrimeSet_of_separable {f : ℤ[X]}
    (hdeg : 1 ≤ f.natDegree) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    NumberField.Set.HasNaturalDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
            Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  hasNaturalDensity_modRootPrimeSet_of_splits_of_separable hdeg hsep ℂ

/-- **Non-monic modular root density (Dirichlet density, complex roots).** -/
theorem hasDirichletDensity_modRootPrimeSet_of_separable {f : ℤ[X]}
    (hdeg : 1 ≤ f.natDegree) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    NumberField.Set.HasDirichletDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
            Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ α = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_modRootPrimeSet_of_separable hdeg hsep)

private theorem card_fix_splittingField_eq_of_eq {q₁ q₂ : ℚ[X]} (h : q₁ = q₂) :
    (Nat.card {σ : q₁.Gal // ∃ α : q₁.rootSet q₁.SplittingField, σ (α : _) = α} : ℝ) /
        (Nat.card q₁.Gal : ℝ) =
      (Nat.card {σ : q₂.Gal // ∃ α : q₂.rootSet q₂.SplittingField, σ (α : _) = α} : ℝ) /
        (Nat.card q₂.Gal : ℝ) := by subst h; rfl

/-- **Non-monic modular root density (natural density, splitting-field roots).** -/
theorem hasNaturalDensity_modRootPrimeSet_splittingField_of_separable {f : ℤ[X]}
    (hdeg : 1 ≤ f.natDegree) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    NumberField.Set.HasNaturalDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField, σ (α : _) = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) := by
  set g := f.map (Int.castRingHom ℚ)
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ) Int.cast_injective).mpr
    (fun h ↦ by simp [h] at hdeg)
  have hmap : f.monicRescale.map (Int.castRingHom ℚ) = g.monicRescale :=
    map_monicRescale_of_injective Int.cast_injective f
  have hmon_dens :=
    (hasNaturalDensity_modRootPrimeSet_splittingField (monicRescale_monic f)
      (discr_monicRescale_ne_zero_of_separable hdeg hsep)).of_finite_symmDiff
      (finite_symmDiff_modRootPrimeSet_monicRescale hdeg)
  rw [card_fix_splittingField_eq_of_eq hmap,
    ← Nat.card_congr (galMonicRescaleMulEquiv hg).toEquiv,
    ← Nat.card_congr ((galMonicRescaleMulEquiv hg).toEquiv.subtypeEquiv
      fun σ ↦ (exists_fix_splittingField_galMonicRescaleMulEquiv_iff hg σ).symm)] at hmon_dens
  exact hmon_dens

/-- **Non-monic modular root density (Dirichlet density, splitting-field roots).** -/
theorem hasDirichletDensity_modRootPrimeSet_splittingField_of_separable {f : ℤ[X]}
    (hdeg : 1 ≤ f.natDegree) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    NumberField.Set.HasDirichletDensity f.modRootPrimeSet
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          ∃ α : (f.map (Int.castRingHom ℚ)).rootSet
            (f.map (Int.castRingHom ℚ)).SplittingField, σ (α : _) = α} : ℝ) /
        (Nat.card (f.map (Int.castRingHom ℚ)).Gal : ℝ)) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    (hasNaturalDensity_modRootPrimeSet_splittingField_of_separable hdeg hsep)

end NonMonicDensity

/-! ### Concrete non-monic witness: `2 * X ^ 2 + 1` -/

section NonMonicWitness

attribute [local instance] Gal.splits_ℚ_ℂ

private theorem natDegree_two_mul_X_sq_add_one : (2 * X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
  compute_degree!

private theorem leadingCoeff_two_mul_X_sq_add_one : (2 * X ^ 2 + 1 : ℤ[X]).leadingCoeff = 2 := by
  rw [leadingCoeff, natDegree_two_mul_X_sq_add_one]; simp [coeff_X_pow, coeff_one]

/-- The monic rescaling of `2 * X ^ 2 + 1 : ℤ[X]` is `X ^ 2 + 2`. -/
theorem monicRescale_two_mul_X_sq_add_one :
    (2 * X ^ 2 + 1 : ℤ[X]).monicRescale = X ^ 2 + 2 := by
  rw [monicRescale_def, natDegree_two_mul_X_sq_add_one, leadingCoeff_two_mul_X_sq_add_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  ext n; rcases n with _ | _ | _ | n <;> simp [coeff_X_pow, coeff_one]

/-- `2 * X ^ 2 + 1 : ℤ[X]` is genuinely non-monic. -/
theorem not_monic_two_mul_X_sq_add_one : ¬ (2 * X ^ 2 + 1 : ℤ[X]).Monic := by
  rw [Monic, leadingCoeff_two_mul_X_sq_add_one]; norm_num

private theorem exists_isRoot_map_zmod_congr' {f : ℤ[X]} {p q : ℕ} (h : p = q) :
    (∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x) ↔
      ∃ x : ZMod q, (f.map (Int.castRingHom (ZMod q))).IsRoot x := by subst h; rfl

/-- The modular root prime sets of `2 * X ^ 2 + 1` and its monic rescaling `X ^ 2 + 2` differ at
the prime above `2`. -/
theorem modRootPrimeSet_two_mul_X_sq_add_one_ne_monicRescale :
    (2 * X ^ 2 + 1 : ℤ[X]).modRootPrimeSet ≠
      (2 * X ^ 2 + 1 : ℤ[X]).monicRescale.modRootPrimeSet := by
  rw [monicRescale_two_mul_X_sq_add_one]
  obtain ⟨𝔭₂, h₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  intro heq
  have hmem : 𝔭₂ ∈ (X ^ 2 + 2 : ℤ[X]).modRootPrimeSet := by
    rw [mem_modRootPrimeSet_iff, exists_isRoot_map_zmod_congr' h₂]
    exact ⟨0, by simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat, eval_add, eval_pow, eval_X, eval_ofNat]; decide⟩
  have hnotmem : 𝔭₂ ∉ (2 * X ^ 2 + 1 : ℤ[X]).modRootPrimeSet := by
    rw [mem_modRootPrimeSet_iff, exists_isRoot_map_zmod_congr' h₂]
    rintro ⟨x, hx⟩
    simp only [IsRoot.def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_ofNat, Polynomial.map_one, eval_add, eval_mul, eval_pow, eval_X,
      eval_ofNat, eval_one] at hx
    revert x hx; decide
  exact hnotmem (heq ▸ hmem)

/-- Concrete non-monic witness: `(2 * X ^ 2 + 1 : ℤ[X]).modRootPrimeSet` has exact natural
density `1 / 2`. -/
theorem hasNaturalDensity_modRootPrimeSet_two_mul_X_sq_add_one :
    NumberField.Set.HasNaturalDensity (2 * X ^ 2 + 1 : ℤ[X]).modRootPrimeSet (1 / 2) := by
  classical
  set f : ℤ[X] := 2 * X ^ 2 + 1
  set g : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hg_eq : g = 2 * X ^ 2 + 1 := by simp [g, f]
  have hdeg_f : 1 ≤ f.natDegree := by rw [natDegree_two_mul_X_sq_add_one]; norm_num
  have hdeg_g : g.natDegree = 2 := by rw [hg_eq]; compute_degree!
  have hirr : Irreducible g :=
    irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg_g]) fun x hx ↦ by
      rw [IsRoot.def, hg_eq] at hx
      simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] at hx
      nlinarith [sq_nonneg x]
  have hsep : g.Separable := hirr.separable
  have hcard_roots : Fintype.card (g.rootSet ℂ) = 2 := by
    rw [card_rootSet_eq_natDegree hsep Fact.out, hdeg_g]
  have hbij : Function.Bijective (Gal.galActionHom g ℂ) := by
    have hinj := Gal.galActionHom_injective g ℂ
    have hcard_le : Fintype.card g.Gal ≤ 2 := by
      simpa [Fintype.card_perm, hcard_roots] using Fintype.card_le_of_injective _ hinj
    have hcard_ge : 2 ≤ Fintype.card g.Gal := by
      have : MulAction.IsPretransitive g.Gal (g.rootSet ℂ) :=
        Gal.galAction_isPretransitive g ℂ hirr
      obtain ⟨α, β, hne⟩ :=
        Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (g.rootSet ℂ))
      obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq g.Gal α β
      have h1 : 1 < Fintype.card g.Gal :=
        Fintype.one_lt_card_iff.mpr ⟨σ, 1, fun h ↦ hne (by simpa [h] using hσ)⟩
      omega
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    rw [Fintype.card_perm, hcard_roots, Nat.factorial_two]; omega
  have hcard_gal : Nat.card g.Gal = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective hbij, Fintype.card_perm, hcard_roots]
    rfl
  have hfix_iff : ∀ σ : g.Gal, (∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ σ α = α) ↔ σ = 1 :=
    fun σ ↦ by
      refine ⟨fun ⟨α, hα⟩ ↦ Gal.galActionHom_injective g ℂ (by
        rw [map_one]; refine Equiv.Perm.ext fun β ↦ ?_
        by_cases hβα : β = α
        · subst hβα; exact hα
        · have hne : Gal.galActionHom g ℂ σ β ≠ α := fun h ↦
            hβα ((Gal.galActionHom g ℂ σ).injective (h.trans hα.symm))
          by_contra hβne
          simp only [Equiv.Perm.one_apply] at hβne
          have h3 : ({Gal.galActionHom g ℂ σ β, α, β} : Finset (g.rootSet ℂ)).card ≤
              Fintype.card (g.rootSet ℂ) := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [hne, hβne]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hβα]), Finset.card_singleton] at h3
          omega), fun h ↦ ?_⟩
      subst h
      obtain ⟨α⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (g.rootSet ℂ))
      exact ⟨α, by simp⟩
  have : Unique {σ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ σ α = α} :=
    ⟨⟨1, (hfix_iff 1).mpr rfl⟩, fun ⟨σ, hσ⟩ ↦ Subtype.ext ((hfix_iff σ).mp hσ)⟩
  have hdens := hasNaturalDensity_modRootPrimeSet_of_separable hdeg_f hsep
  change NumberField.Set.HasNaturalDensity f.modRootPrimeSet
    ((Nat.card {σ : g.Gal // ∃ α : g.rootSet ℂ, Gal.galActionHom g ℂ σ α = α} : ℝ) /
      (Nat.card g.Gal : ℝ)) at hdens
  simpa only [Nat.card_unique, Nat.cast_one, hcard_gal, Nat.cast_ofNat] using hdens

/-- Concrete non-monic witness (Dirichlet density): `(2 * X ^ 2 + 1 : ℤ[X]).modRootPrimeSet` has
exact Dirichlet density `1 / 2`. -/
theorem hasDirichletDensity_modRootPrimeSet_two_mul_X_sq_add_one :
    NumberField.Set.HasDirichletDensity (2 * X ^ 2 + 1 : ℤ[X]).modRootPrimeSet (1 / 2) :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity
    hasNaturalDensity_modRootPrimeSet_two_mul_X_sq_add_one

end NonMonicWitness

end Polynomial

namespace NumberField.Set

/-! ### Zero-density squeeze theorems -/

section ZeroDensitySqueeze

variable {K : Type*} [Field K] [NumberField K]

/-- **Zero-density squeeze theorem (ε-approximation form).** If for every `ε > 0`, `S` is covered
up to a finite set `F` by a prime set `T` of natural density `δ < ε`, then `S` has natural density
`0`. -/
theorem hasNaturalDensity_zero_of_subset_union_finite {S : Set (HeightOneSpectrum (𝓞 K))}
    (h : ∀ ε > 0, ∃ (T : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ)
      (F : Set (HeightOneSpectrum (𝓞 K))),
      HasNaturalDensity T δ ∧ δ < ε ∧ F.Finite ∧ S ⊆ T ∪ F) :
    HasNaturalDensity S 0 := by
  rw [hasNaturalDensity_def, tendsto_order]
  refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun x ↦
    ha.trans_le (div_nonneg (TauCeti.primeCount_nonneg S x)
      (TauCeti.primeCount_nonneg Set.univ x)), fun b hb ↦ ?_⟩
  obtain ⟨T, δ, F, hT, hδ, hF, hsub⟩ := h b hb
  have hsymm : (symmDiff (T ∪ F) T).Finite :=
    hF.subset fun 𝔭 h𝔭 ↦ by
      rw [_root_.Set.mem_symmDiff] at h𝔭
      rcases h𝔭 with ⟨h1 | h2, hnt⟩ | ⟨ht, hnt⟩
      · exact (hnt h1).elim
      · exact h2
      · exact (hnt (Or.inl ht)).elim
  have hTF : HasNaturalDensity (T ∪ F) δ := hT.of_finite_symmDiff hsymm
  filter_upwards [(tendsto_order.mp (hasNaturalDensity_def.mp hTF)).2 b hδ] with x hx
  exact (div_le_div_of_nonneg_right (TauCeti.primeCount_mono_set hsub x)
    (TauCeti.primeCount_nonneg Set.univ x)).trans_lt hx

/-- **Zero-density squeeze theorem (sequence form).** If `S` is covered up to a finite set `Fₙ` by
a sequence of prime sets `T n` whose natural densities `δ n` tend to `0`, then `S` has natural
density `0`. -/
theorem hasNaturalDensity_zero_of_subset_union_finite_tendsto
    {S : Set (HeightOneSpectrum (𝓞 K))}
    {T : ℕ → Set (HeightOneSpectrum (𝓞 K))} {δ : ℕ → ℝ}
    (hsub : ∀ n, ∃ F : Set (HeightOneSpectrum (𝓞 K)), F.Finite ∧ S ⊆ T n ∪ F)
    (hT : ∀ n, HasNaturalDensity (T n) (δ n))
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    HasNaturalDensity S 0 := by
  refine hasNaturalDensity_zero_of_subset_union_finite fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hδ).2 ε hε).exists
  obtain ⟨F, hF, hS⟩ := hsub n
  exact ⟨T n, δ n, F, hT n, hn, hF, hS⟩

end ZeroDensitySqueeze

end NumberField.Set
