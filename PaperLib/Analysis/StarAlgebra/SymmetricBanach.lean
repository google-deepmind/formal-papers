/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.EnvelopingGNS
public import PaperLib.Analysis.StarAlgebra.FordSqrt

import Mathlib.Algebra.Algebra.Spectrum.Pi

/-!
# Hermitian and Symmetric Banach `⋆`-Algebras and Raikov–Pták Theory

Hermitian and symmetric unital complex `⋆`-algebras, the swap-involution counterexample on `ℂ × ℂ`,
Pták's fundamental spectral radius inequality `r(a) ≤ ρ_*(a)` on Hermitian Banach `⋆`-algebras with
continuous involution, the nonnegative-spectrum cone, Raikov's theorem `envelopingSeminorm = ρ_*`
on symmetric Banach `⋆`-algebras, and the Raikov–Pták `TFAE` characterization of `C⋆`-algebras.

## Main declarations

* `StarAlgebra.IsHermitianStarAlgebra`, `StarAlgebra.IsSymmetricStarAlgebra`,
  `StarAlgebra.isSymmetricStarAlgebra_iff_forall_isUnit_one_add_star_mul_self`,
  `StarAlgebra.IsSymmetricStarAlgebra.toIsHermitianStarAlgebra`,
  `StarAlgebra.im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self`,
  `StarAlgebra.instIsSymmetricStarAlgebraOfCStarAlgebra`: Hermitian and symmetric `⋆`-algebras.
* `StarAlgebra.SwapComplexProd`, `StarAlgebra.SwapComplexProd.swapSkewElem`,
  `StarAlgebra.SwapComplexProd.not_isHermitianStarAlgebra`,
  `StarAlgebra.SwapComplexProd.not_isSymmetricStarAlgebra`,
  `StarAlgebra.SwapComplexProd.envelopingSeminorm_apply`: swap-involution separation witness.
* `StarAlgebra.norm_le_ptakRadius_of_mem_spectrum`,
  `StarAlgebra.norm_le_ptakRadius_of_mem_quasispectrum`,
  `StarAlgebra.sSup_norm_quasispectrum_le_ptakRadius`,
  `StarAlgebra.spectralRadius_le_ofReal_ptakRadius`: Pták's fundamental inequality.
* `StarAlgebra.spectralNonnegCone`, `StarAlgebra.add_mem_spectralNonnegCone`,
  `StarAlgebra.ptakRadius_add_le_of_isSelfAdjoint`, `StarAlgebra.ptakRadius_mul_le`,
  `StarAlgebra.ptakRadius_add_le`, `StarAlgebra.ptakCStarSeminorm`,
  `StarAlgebra.envelopingSeminorm_eq_ptakCStarSeminorm`,
  `StarAlgebra.envelopingSeminorm_apply_eq_ptakRadius`: Raikov's enveloping `C⋆`-seminorm formula.
* `StarAlgebra.raikov_ptak_cstar_tfae`, `StarAlgebra.cstar_identity_iff_norm_le_ptakRadius`,
  `StarAlgebra.cstar_identity_iff_isSymmetric_and_norm_eq_envelopingSeminorm`,
  `StarAlgebra.cstar_identity_iff_isometry_toEnveloping`: Raikov–Pták characterization.

## References

* Lukas Köhldorfer, Peter Balazs, *On the inverse-closedness of operator-valued matrices with
  polynomial off-diagonal decay*, arXiv:2501.09603 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped ENNReal NNReal

namespace StarAlgebra

/-! ### Hermitian and symmetric unital `⋆`-algebras -/

/-- A unital complex `⋆`-algebra `A` is *Hermitian* if every self-adjoint element `h : A` has
purely real complex spectrum (`∀ z ∈ spectrum ℂ h, z.im = 0`). -/
class IsHermitianStarAlgebra (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Prop where
  /-- Every spectral value of a self-adjoint element has zero imaginary part. -/
  im_eq_zero_of_isSelfAdjoint : ∀ {h : A}, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0

/-- A unital complex `⋆`-algebra `A` is *symmetric* (in Raikov's sense) if `-1 ∉ spectrum ℂ (a^* a)`
for every `a : A`, equivalently `1 + star a * a` is a unit in `A` for every `a : A`. -/
class IsSymmetricStarAlgebra (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Prop where
  /-- `-1` never belongs to the complex spectrum of an algebraic square `star a * a`. -/
  neg_one_notMem_spectrum_star_mul_self : ∀ a : A, (-1 : ℂ) ∉ spectrum ℂ (star a * a)
section AlgebraicDefs
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
/-- Characterization of `IsHermitianStarAlgebra A` by real spectra of self-adjoint elements. -/
@[simp, grind =] theorem isHermitianStarAlgebra_iff :
    IsHermitianStarAlgebra A ↔ ∀ {h : A}, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0 :=
  ⟨fun H ↦ H.im_eq_zero_of_isSelfAdjoint, fun H ↦ ⟨H⟩⟩

/-- In a Hermitian unital `⋆`-algebra, every element of `spectrum ℂ h` for self-adjoint `h` has
vanishing imaginary part. -/
theorem IsSelfAdjoint.im_eq_zero_of_mem_spectrum [IsHermitianStarAlgebra A] {h : A}
    (hh : IsSelfAdjoint h) {z : ℂ} (hz : z ∈ spectrum ℂ h) : z.im = 0 :=
  IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh z hz

/-- In a Hermitian unital `⋆`-algebra, every spectral value `z ∈ spectrum ℂ h` of a self-adjoint
element `h` equals `(z.re : ℂ)`. -/
theorem mem_spectrum_eq_re_of_isSelfAdjoint [IsHermitianStarAlgebra A] {h : A}
    (hh : IsSelfAdjoint h) {z : ℂ} (hz : z ∈ spectrum ℂ h) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simpa using IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh z hz)

/-- Characterization of `IsSymmetricStarAlgebra A` via `-1 ∉ spectrum ℂ (star a * a)`. -/
@[simp, grind =] theorem isSymmetricStarAlgebra_iff :
    IsSymmetricStarAlgebra A ↔ ∀ a : A, (-1 : ℂ) ∉ spectrum ℂ (star a * a) :=
  ⟨fun H ↦ H.neg_one_notMem_spectrum_star_mul_self, fun H ↦ ⟨H⟩⟩

/-- In a symmetric unital `⋆`-algebra, `1 + star a * a` is a two-sided unit for every `a : A`. -/
theorem isUnit_one_add_star_mul_self [IsSymmetricStarAlgebra A] (a : A) :
    IsUnit (1 + star a * a) := by
  have h := IsSymmetricStarAlgebra.neg_one_notMem_spectrum_star_mul_self (A := A) a
  rw [spectrum.mem_iff, not_not, map_neg, map_one] at h
  have heq : 1 + star a * a = -(-(1 : A) - star a * a) := by abel
  exact heq ▸ h.neg

/-- In a symmetric unital `⋆`-algebra, `1 + a * star a` is a two-sided unit for every `a : A`. -/
theorem isUnit_one_add_mul_star_self [IsSymmetricStarAlgebra A] (a : A) :
    IsUnit (1 + a * star a) := by
  simpa only [star_star] using isUnit_one_add_star_mul_self (star a)

/-- Characterization of symmetry by invertibility of `1 + star a * a` for all `a : A`. -/
theorem isSymmetricStarAlgebra_iff_forall_isUnit_one_add_star_mul_self :
    IsSymmetricStarAlgebra A ↔ ∀ a : A, IsUnit (1 + star a * a) := by
  refine ⟨fun H ↦ @isUnit_one_add_star_mul_self A _ _ _ H, fun H ↦ ⟨fun a hm ↦ ?_⟩⟩
  rw [spectrum.mem_iff, map_neg, map_one] at hm
  have heq : -(1 : A) - star a * a = -(1 + star a * a) := by abel
  exact hm (heq ▸ (H a).neg)

/-- Every subsingleton unital `⋆`-algebra is symmetric. -/
instance instIsSymmetricStarAlgebraOfSubsingleton [Subsingleton A] :
    IsSymmetricStarAlgebra A := by
  rw [isSymmetricStarAlgebra_iff_forall_isUnit_one_add_star_mul_self]
  intro a; rw [Subsingleton.elim (1 + star a * a) 1]; exact isUnit_one

/-- Every subsingleton unital `⋆`-algebra is Hermitian. -/
instance instIsHermitianStarAlgebraOfSubsingleton [Subsingleton A] :
    IsHermitianStarAlgebra A where
  im_eq_zero_of_isSelfAdjoint {_} _ _ hz := by
    rw [spectrum.of_subsingleton, Set.mem_empty_iff_false] at hz; exact hz.elim
end AlgebraicDefs
section AlgebraicImplications
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
namespace IsSymmetricStarAlgebra
/-- **Symmetric implies Hermitian**: every symmetric unital complex `⋆`-algebra is Hermitian, proved
purely algebraically via `(z • 1 - h) * (star z • 1 - h) = (t^2 : ℂ) • (1 + star b * b)`. -/
instance toIsHermitianStarAlgebra [IsSymmetricStarAlgebra A] :
    IsHermitianStarAlgebra A where
  im_eq_zero_of_isSelfAdjoint {h} hh z hz := by
    by_contra ht
    set s : ℝ := z.re; set t : ℝ := z.im
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    set b : A := (t : ℂ)⁻¹ • (h - (s : ℂ) • 1)
    have hb_sa : IsSelfAdjoint b := by
      rw [IsSelfAdjoint, star_smul, star_sub, hh.star_eq, star_smul, star_one,
        Complex.star_def, Complex.conj_inv, Complex.conj_ofReal, Complex.conj_ofReal]
    have htb : (t : ℂ) • b = h - (s : ℂ) • 1 := smul_inv_smul₀ ht_ne _
    have hz_decomp : z = (s : ℂ) + (t : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hcz_decomp : star z = (s : ℂ) - (t : ℂ) * Complex.I := by
      rw [hz_decomp, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]; ring
    have h1 : algebraMap ℂ A z - h = (t : ℂ) • (Complex.I • (1 : A) - b) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, htb, hz_decomp, add_smul, mul_smul]; abel
    have h2 : algebraMap ℂ A (star z) - h = (t : ℂ) • (-(Complex.I • (1 : A)) - b) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, htb, hcz_decomp, sub_smul, mul_smul, smul_neg]
      abel
    have h3 : (Complex.I • (1 : A) - b) * (-(Complex.I • (1 : A)) - b) = 1 + star b * b := by
      rw [hb_sa.star_eq]
      have hII : (Complex.I • (1 : A)) * (Complex.I • (1 : A)) = -1 := by
        rw [smul_mul_smul_comm, one_mul, Complex.I_mul_I, neg_one_smul]
      have hIb : (Complex.I • (1 : A)) * b = Complex.I • b := by rw [smul_mul_assoc, one_mul]
      have hbI : b * (Complex.I • (1 : A)) = Complex.I • b := by rw [mul_smul_comm, mul_one]
      rw [sub_mul, mul_sub, mul_sub, mul_neg, mul_neg, hII, hIb, hbI]; abel
    have hprod : (algebraMap ℂ A z - h) * (algebraMap ℂ A (star z) - h) =
        ((t : ℂ) ^ 2) • (1 + star b * b) := by rw [h1, h2, smul_mul_smul_comm, ← sq, h3]
    have hunit_prod : IsUnit ((algebraMap ℂ A z - h) * (algebraMap ℂ A (star z) - h)) :=
      hprod ▸ (isUnit_one_add_star_mul_self b).smul (Units.mk0 _ (pow_ne_zero 2 ht_ne))
    have hcomm : Commute (algebraMap ℂ A z - h) (algebraMap ℂ A (star z) - h) :=
      (Algebra.commute_algebraMap_left z _).sub_left
        ((Algebra.commute_algebraMap_right (star z) h).sub_right (Commute.refl h))
    exact hz (hcomm.isUnit_mul_iff.mp hunit_prod).1
end IsSymmetricStarAlgebra
/-- In a symmetric unital complex `⋆`-algebra, every spectral value `z ∈ spectrum ℂ (star a * a)` is
real and nonnegative (`z.im = 0 ∧ 0 ≤ z.re`). -/
theorem im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self [IsSymmetricStarAlgebra A]
    (a : A) {z : ℂ} (hz : z ∈ spectrum ℂ (star a * a)) : z.im = 0 ∧ 0 ≤ z.re := by
  have him := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint (.star_mul_self a) z hz
  refine ⟨him, ?_⟩
  by_contra hre; push Not at hre
  set r : ℝ := -z.re
  have hr_pos : 0 < r := neg_pos.mpr hre
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  set x : A := ((√r : ℝ) : ℂ)⁻¹ • a
  have hxx : star x * x = (r : ℂ)⁻¹ • (star a * a) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le]
  have hz_eq : z = -(r : ℂ) := by apply Complex.ext <;> simp [r, him]
  have hmem : (-1 : ℂ) ∈ spectrum ℂ (star x * x) := by
    have h := (spectrum.smul_mem_smul_iff (a := star a * a)
      (r := Units.mk0 (r : ℂ)⁻¹ (inv_ne_zero hr_ne)) (s := z)).mpr hz
    simpa only [hxx, hz_eq, Units.smul_def, Units.val_mk0, smul_eq_mul, mul_neg,
      inv_mul_cancel₀ hr_ne] using h
  exact IsSymmetricStarAlgebra.neg_one_notMem_spectrum_star_mul_self x hmem
end AlgebraicImplications

/-! ### Canonical `C⋆`-instances and permanence under products and `⋆`-isomorphisms -/

section Permanence
/-- Every unital `C⋆`-algebra is symmetric (and hence automatically Hermitian). -/
instance instIsSymmetricStarAlgebraOfCStarAlgebra (A : Type*) [CStarAlgebra A] :
    IsSymmetricStarAlgebra A where
  neg_one_notMem_spectrum_star_mul_self a hm := by
    have h1 : algebraMap ℝ ℂ (-1 : ℝ) ∈ spectrum ℂ (star a * a) := by simpa using hm
    linarith [spectrum_star_mul_self_nonneg (-1) (spectrum.of_algebraMap_mem ℂ h1)]

/-- Direct products of Hermitian unital `⋆`-algebras are Hermitian. -/
instance instIsHermitianStarAlgebraProd (A B : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [IsHermitianStarAlgebra A] [IsHermitianStarAlgebra B] :
    IsHermitianStarAlgebra (A × B) where
  im_eq_zero_of_isSelfAdjoint {_} hh z hz := by
    rw [Prod.spectrum_eq, Set.mem_union] at hz
    exact hz.elim
      (IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint (congrArg Prod.fst hh.star_eq) z)
      (IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint (congrArg Prod.snd hh.star_eq) z)

/-- Direct products of symmetric unital `⋆`-algebras are symmetric. -/
instance instIsSymmetricStarAlgebraProd (A B : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [IsSymmetricStarAlgebra A] [IsSymmetricStarAlgebra B] :
    IsSymmetricStarAlgebra (A × B) where
  neg_one_notMem_spectrum_star_mul_self x hx := by
    change (-1 : ℂ) ∈ spectrum ℂ (star x.1 * x.1, star x.2 * x.2) at hx
    rw [Prod.spectrum_eq, Set.mem_union] at hx
    exact hx.elim (IsSymmetricStarAlgebra.neg_one_notMem_spectrum_star_mul_self x.1)
      (IsSymmetricStarAlgebra.neg_one_notMem_spectrum_star_mul_self x.2)

/-- Indexed direct products of Hermitian unital `⋆`-algebras are Hermitian. -/
instance instIsHermitianStarAlgebraPi {ι : Type*} (A : ι → Type*) [∀ i, Ring (A i)]
    [∀ i, StarRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, IsHermitianStarAlgebra (A i)] :
    IsHermitianStarAlgebra (∀ i, A i) where
  im_eq_zero_of_isSelfAdjoint {_} hh z hz := by
    rw [Pi.spectrum_eq, Set.mem_iUnion] at hz
    rcases hz with ⟨i, hi⟩
    exact IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint (congrFun hh.star_eq i) z hi

/-- Indexed direct products of symmetric unital `⋆`-algebras are symmetric. -/
instance instIsSymmetricStarAlgebraPi {ι : Type*} (A : ι → Type*) [∀ i, Ring (A i)]
    [∀ i, StarRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, IsSymmetricStarAlgebra (A i)] :
    IsSymmetricStarAlgebra (∀ i, A i) where
  neg_one_notMem_spectrum_star_mul_self x hx := by
    rw [Pi.spectrum_eq, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    exact IsSymmetricStarAlgebra.neg_one_notMem_spectrum_star_mul_self (x i) hi

/-- Transfer of `IsHermitianStarAlgebra` along a unital `⋆`-algebra equivalence `e : A ≃⋆ₐ[ℂ] B`. -/
theorem IsHermitianStarAlgebra.of_starAlgEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [IsHermitianStarAlgebra A] (e : A ≃⋆ₐ[ℂ] B) :
    IsHermitianStarAlgebra B where
  im_eq_zero_of_isSelfAdjoint {h} hh z hz := by
    have hpre : IsSelfAdjoint (e.symm h) := by rw [IsSelfAdjoint, ← map_star, hh.star_eq]
    exact IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hpre z
      ((AlgEquiv.spectrum_eq e.symm h).symm ▸ hz)

/-- Equivalence invariance of `IsHermitianStarAlgebra` across `A ≃⋆ₐ[ℂ] B`. -/
theorem isHermitianStarAlgebra_congr {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) :
    IsHermitianStarAlgebra A ↔ IsHermitianStarAlgebra B :=
  ⟨fun H ↦ @IsHermitianStarAlgebra.of_starAlgEquiv A B _ _ _ _ _ _ H e,
    fun H ↦ @IsHermitianStarAlgebra.of_starAlgEquiv B A _ _ _ _ _ _ H e.symm⟩

/-- Transfer of `IsSymmetricStarAlgebra` along a unital `⋆`-algebra equivalence `e : A ≃⋆ₐ[ℂ] B`. -/
theorem IsSymmetricStarAlgebra.of_starAlgEquiv {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [IsSymmetricStarAlgebra A] (e : A ≃⋆ₐ[ℂ] B) :
    IsSymmetricStarAlgebra B where
  neg_one_notMem_spectrum_star_mul_self b hb := by
    have hmap : e.symm (star b * b) = star (e.symm b) * e.symm b := by rw [map_mul, map_star]
    exact IsSymmetricStarAlgebra.neg_one_notMem_spectrum_star_mul_self (e.symm b)
      (hmap ▸ (AlgEquiv.spectrum_eq e.symm (star b * b)).symm ▸ hb)

/-- Equivalence invariance of `IsSymmetricStarAlgebra` across `A ≃⋆ₐ[ℂ] B`. -/
theorem isSymmetricStarAlgebra_congr {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) :
    IsSymmetricStarAlgebra A ↔ IsSymmetricStarAlgebra B :=
  ⟨fun H ↦ @IsSymmetricStarAlgebra.of_starAlgEquiv A B _ _ _ _ _ _ H e,
    fun H ↦ @IsSymmetricStarAlgebra.of_starAlgEquiv B A _ _ _ _ _ _ H e.symm⟩
end Permanence

/-! ### Swap-involution counterexample on `ℂ × ℂ` -/

/-- The unital commutative Banach `⋆`-algebra `ℂ × ℂ` equipped with pointwise ring/algebra
operations, `ℓ^∞` product norm `max ‖z‖ ‖w‖`, and the coordinate-swapping conjugate-linear
involution `star (z, w) = (star w, star z)`. -/
def SwapComplexProd : Type := ℂ × ℂ

namespace SwapComplexProd
/-- Extract the underlying pair in `ℂ × ℂ` from `SwapComplexProd`. -/
def toProd : SwapComplexProd ≃ ℂ × ℂ := Equiv.refl (ℂ × ℂ)

/-- Extensionality for `SwapComplexProd` by comparing underlying coordinates in `ℂ × ℂ`. -/
@[ext] theorem ext {x y : SwapComplexProd} (h1 : (toProd x).1 = (toProd y).1)
    (h2 : (toProd x).2 = (toProd y).2) : x = y := Prod.ext h1 h2

/-- Unital commutative Banach ring structure on `SwapComplexProd` inherited from `ℂ × ℂ`. -/
noncomputable instance instNormedCommRing : NormedCommRing SwapComplexProd :=
  inferInstanceAs (NormedCommRing (ℂ × ℂ))

/-- Normed `ℂ`-algebra structure on `SwapComplexProd` inherited from `ℂ × ℂ`. -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℂ SwapComplexProd :=
  inferInstanceAs (NormedAlgebra ℂ (ℂ × ℂ))

/-- Completeness of `SwapComplexProd`. -/
instance instCompleteSpace : CompleteSpace SwapComplexProd :=
  inferInstanceAs (CompleteSpace (ℂ × ℂ))

/-- Nontriviality of `SwapComplexProd`. -/
instance instNontrivial : Nontrivial SwapComplexProd :=
  inferInstanceAs (Nontrivial (ℂ × ℂ))

/-- `toProd` sends `0` to `(0, 0)`. -/
@[simp, grind =] theorem toProd_zero : SwapComplexProd.toProd 0 = 0 := rfl

/-- `toProd` sends `1` to `(1, 1)`. -/
@[simp, grind =] theorem toProd_one : SwapComplexProd.toProd 1 = 1 := rfl

/-- `toProd` preserves addition. -/
@[simp, grind =] theorem toProd_add (x y : SwapComplexProd) :
    toProd (x + y) = toProd x + toProd y := rfl

/-- `toProd` preserves negation. -/
@[simp, grind =] theorem toProd_neg (x : SwapComplexProd) : toProd (-x) = -toProd x := rfl

/-- `toProd` preserves pointwise multiplication. -/
@[simp, grind =] theorem toProd_mul (x y : SwapComplexProd) :
    toProd (x * y) = toProd x * toProd y := rfl

/-- `toProd` preserves complex scalar multiplication. -/
@[simp, grind =] theorem toProd_smul (c : ℂ) (x : SwapComplexProd) :
    toProd (c • x) = c • toProd x := rfl

/-- The supremum norm of `toProd.symm (z, w)` equals `max ‖z‖ ‖w‖`. -/
@[simp, grind =] theorem norm_toProd_symm (z w : ℂ) :
    ‖toProd.symm (z, w)‖ = max ‖z‖ ‖w‖ := rfl

/-- Underlying `ℂ`-algebra equivalence `SwapComplexProd ≃ₐ[ℂ] ℂ × ℂ` (forgetting `star`). -/
def toProdAlgEquiv : SwapComplexProd ≃ₐ[ℂ] ℂ × ℂ :=
  { toProd with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Underlying function of `toProdAlgEquiv`. -/
@[simp, grind =] theorem toProdAlgEquiv_apply (x : SwapComplexProd) :
    toProdAlgEquiv x = toProd x := rfl

/-- Inverse function of `toProdAlgEquiv`. -/
@[simp, grind =] theorem toProdAlgEquiv_symm_apply (p : ℂ × ℂ) :
    toProdAlgEquiv.symm p = toProd.symm p := rfl

/-- The coordinate-swapping conjugate-linear involution `(z, w) ↦ (star w, star z)`. -/
instance instStar : Star SwapComplexProd where
  star x := toProd.symm (star (toProd x).2, star (toProd x).1)

/-- Definitional formula for the swap involution on `SwapComplexProd`. -/
theorem star_def (x : SwapComplexProd) :
    star x = toProd.symm (star (toProd x).2, star (toProd x).1) := rfl

/-- Coordinate action of `star` on `SwapComplexProd`. -/
@[simp, grind =] theorem toProd_star (x : SwapComplexProd) :
    toProd (star x) = (star (toProd x).2, star (toProd x).1) := rfl

/-- Action of `star` on `toProd.symm (z, w)`. -/
@[simp, grind =] theorem star_toProd_symm (z w : ℂ) :
    star (toProd.symm (z, w)) = toProd.symm (star w, star z) := rfl

/-- Involutivity of the swap involution on `SwapComplexProd`. -/
instance instInvolutiveStar : InvolutiveStar SwapComplexProd where
  star_involutive x := ext (star_star (toProd x).1) (star_star (toProd x).2)

/-- `StarRing` instance on `SwapComplexProd` (using commutativity of `ℂ` for `star_mul`). -/
instance instStarRing : StarRing SwapComplexProd where
  star_add x y := ext (star_add (toProd x).2 (toProd y).2) (star_add (toProd x).1 (toProd y).1)
  star_mul x y := ext
    (by simp only [toProd_star, toProd_mul, Prod.snd_mul, Prod.fst_mul, star_mul, mul_comm])
    (by simp only [toProd_star, toProd_mul, Prod.fst_mul, Prod.snd_mul, star_mul, mul_comm])

/-- Conjugate-linear `StarModule ℂ` structure on `SwapComplexProd`. -/
instance instStarModule : StarModule ℂ SwapComplexProd where
  star_smul c x := ext (star_smul c (toProd x).2) (star_smul c (toProd x).1)

/-- The swap involution is isometric on `SwapComplexProd` (`‖star x‖ = ‖x‖`). -/
instance instNormedStarGroup : NormedStarGroup SwapComplexProd where
  norm_star_le x := by
    change max ‖star (toProd x).2‖ ‖star (toProd x).1‖ ≤ max ‖(toProd x).1‖ ‖(toProd x).2‖
    rw [norm_star, norm_star, max_comm]

/-- Spectrum identification `spectrum ℂ x = {(toProd x).1, (toProd x).2}` on `SwapComplexProd`. -/
theorem spectrum_eq (x : SwapComplexProd) :
    spectrum ℂ x = {(toProd x).1, (toProd x).2} := by
  have hscalar (w : ℂ) : spectrum ℂ w = {w} := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using spectrum.scalar_eq (A := ℂ) w
  rw [← AlgEquiv.spectrum_eq toProdAlgEquiv x, toProdAlgEquiv_apply, Prod.spectrum_eq,
    hscalar (toProd x).1, hscalar (toProd x).2]; rfl

/-- The self-adjoint swap counterexample element `h = (I, -I) : SwapComplexProd`. -/
def swapSkewElem : SwapComplexProd := toProd.symm (Complex.I, -Complex.I)

/-- Definitional equality for `swapSkewElem`. -/
theorem swapSkewElem_def : swapSkewElem = toProd.symm (Complex.I, -Complex.I) := rfl

/-- Underlying pair `(I, -I)` of `swapSkewElem`. -/
@[simp, grind =] theorem toProd_swapSkewElem :
    toProd swapSkewElem = (Complex.I, -Complex.I) := rfl

/-- `swapSkewElem = (I, -I)` is self-adjoint under the swap involution. -/
theorem isSelfAdjoint_swapSkewElem : IsSelfAdjoint swapSkewElem := by
  rw [IsSelfAdjoint, swapSkewElem_def, star_toProd_symm, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg]

/-- `Complex.I` belongs to `spectrum ℂ swapSkewElem`. -/
theorem I_mem_spectrum_swapSkewElem : Complex.I ∈ spectrum ℂ swapSkewElem := by
  rw [spectrum_eq, toProd_swapSkewElem]; exact Set.mem_insert Complex.I _

/-- `1 + star swapSkewElem * swapSkewElem = 0` in `SwapComplexProd`. -/
@[simp, grind =] theorem one_add_star_mul_self_swapSkewElem :
    1 + star swapSkewElem * swapSkewElem = 0 := by ext <;> simp [swapSkewElem_def]

/-- **Non-tautology witness**: `SwapComplexProd` is a nontrivial unital commutative Banach
`⋆`-algebra with isometric involution that is *not* Hermitian. -/
theorem not_isHermitianStarAlgebra : ¬ IsHermitianStarAlgebra SwapComplexProd := fun H ↦ by
  have him := H.im_eq_zero_of_isSelfAdjoint isSelfAdjoint_swapSkewElem
    Complex.I I_mem_spectrum_swapSkewElem
  simp at him

/-- **Non-tautology witness**: `SwapComplexProd` is *not* symmetric. -/
theorem not_isSymmetricStarAlgebra : ¬ IsSymmetricStarAlgebra SwapComplexProd := fun H ↦ by
  have hu := @isUnit_one_add_star_mul_self SwapComplexProd _ _ _ H swapSkewElem
  rw [one_add_star_mul_self_swapSkewElem] at hu
  exact not_isUnit_zero hu

/-- Every `C⋆`-seminorm on `SwapComplexProd` vanishes identically. -/
@[simp, grind =] theorem cstarSeminorm_apply (p : CStarSeminorm SwapComplexProd)
    (x : SwapComplexProd) : p x = 0 := by
  let e1 : SwapComplexProd := toProd.symm (1, 0)
  let e2 : SwapComplexProd := toProd.symm (0, 1)
  have he1_sq : star e1 * e1 = 0 := by ext <;> simp [e1]
  have he2_sq : star e2 * e2 = 0 := by ext <;> simp [e2]
  have hp1 : p e1 = 0 := mul_self_eq_zero.mp <| by
    rw [← p.map_star_mul_self e1, he1_sq, p.map_zero]
  have hp2 : p e2 = 0 := mul_self_eq_zero.mp <| by
    rw [← p.map_star_mul_self e2, he2_sq, p.map_zero]
  have hx_decomp : x = (toProd x).1 • e1 + (toProd x).2 • e2 := by ext <;> simp [e1, e2]
  refine le_antisymm ?_ (p.apply_nonneg x)
  rw [hx_decomp]
  calc p ((toProd x).1 • e1 + (toProd x).2 • e2)
      ≤ p ((toProd x).1 • e1) + p ((toProd x).2 • e2) := p.map_add_le_add _ _
    _ = ‖(toProd x).1‖ * p e1 + ‖(toProd x).2‖ * p e2 := by
        rw [p.map_smul_eq_mul, p.map_smul_eq_mul]
    _ = 0 := by rw [hp1, hp2, mul_zero, mul_zero, add_zero]

/-- On `SwapComplexProd`, `envelopingSeminorm` vanishes identically (`rad_*(S) = S`). -/
@[simp, grind =] theorem envelopingSeminorm_eq_zero : envelopingSeminorm SwapComplexProd = 0 :=
  CStarSeminorm.ext fun x ↦ le_antisymm
    (envelopingSeminorm_le_iff.mpr fun p ↦ (cstarSeminorm_apply p x).le)
    ((envelopingSeminorm SwapComplexProd).apply_nonneg x)

/-- Pointwise evaluation `envelopingSeminorm SwapComplexProd x = 0` for all `x`. -/
theorem envelopingSeminorm_apply (x : SwapComplexProd) :
    envelopingSeminorm SwapComplexProd x = 0 := by
  rw [envelopingSeminorm_eq_zero, CStarSeminorm.zero_apply]

/-- On `SwapComplexProd`, the Gelfand–Raikov `⋆`-radical is the entire algebra (`rad_*(S) = S`). -/
@[simp, grind =] theorem starRadical_eq_top : starRadical SwapComplexProd = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_starRadical_iff_envelopingSeminorm_eq_zero, envelopingSeminorm_apply]

/-- **Non-tautology witness**: `SwapComplexProd` is a nontrivial unital Banach `⋆`-algebra with
isometric involution that is *not* `⋆`-semisimple. -/
theorem not_isStarSemisimple : ¬ IsStarSemisimple SwapComplexProd := by
  rw [isStarSemisimple_iff, starRadical_eq_top]
  exact top_ne_bot
end SwapComplexProd

/-! ### Pták's fundamental spectral radius inequality -/

private lemma isUnit_one_add_conj_skew {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] [IsHermitianStarAlgebra B] (w : Bˣ) (hw : IsSelfAdjoint (w : B)) (x : B) :
    IsUnit (1 + (↑w⁻¹ : B) * (star x - x) * (↑w⁻¹ : B)) := by
  set wi : B := (↑w⁻¹ : B)
  have hwi : IsSelfAdjoint wi := by simpa only [Ring.inverse_unit] using hw.ringInverse
  set y : B := wi * (star x - x) * wi
  have hy_skew : star y = -y := by
    simp only [y, star_mul, star_sub, star_star, hwi.star_eq]; noncomm_ring
  set s : B := Complex.I • y
  have hs_sa : IsSelfAdjoint s := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_I, hy_skew, smul_neg, neg_smul,
      neg_neg]
  have hnegI_not_mem : (-Complex.I) ∉ spectrum ℂ s := fun hi ↦ by
    have him := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hs_sa (-Complex.I) hi
    simp at him
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnegI_not_mem
  have hrel : 1 + y = Complex.I • ((-Complex.I) • (1 : B) - s) := by
    change 1 + y = Complex.I • ((-Complex.I) • (1 : B) - Complex.I • y)
    rw [smul_sub, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
      neg_one_smul, sub_neg_eq_add]
  exact hrel ▸ hnegI_not_mem.smul (Units.mk0 Complex.I Complex.I_ne_zero)
section PtakInequality
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [ContinuousStar A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
/-- **Pták's Fundamental Spectral Radius Inequality (spectrum form)**: in a unital Hermitian
Banach `⋆`-algebra `A` with continuous involution, every spectral value `z ∈ spectrum ℂ a`
satisfies `‖z‖ ≤ ptakRadius a`. -/
theorem norm_le_ptakRadius_of_mem_spectrum (a : A) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    ‖z‖ ≤ ptakRadius a := by
  by_contra hlt; push Not at hlt
  have hz_pos : 0 < ‖z‖ := (ptakRadius_nonneg a).trans_lt hlt
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  set x : A := z⁻¹ • a
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ x := by
    have hmem := (spectrum.smul_mem_smul_iff (a := a)
      (r := Units.mk0 z⁻¹ (inv_ne_zero hz_ne)) (s := z)).mpr hz
    simpa [x, Units.smul_def, inv_mul_cancel₀ hz_ne] using hmem
  have hpx : ptakRadius x < 1 := by
    rw [ptakRadius_smul, norm_inv]; exact (inv_mul_lt_one₀ hz_pos).mpr hlt
  have hr1 : spectralRadius ℂ (star x * x) < 1 := ptakRadius_lt_one_iff.mp hpx
  have hr2 : spectralRadius ℂ (x * star x) < 1 := by
    simpa only [star_star] using ptakRadius_lt_one_iff.mp ((ptakRadius_star x).trans_lt hpx)
  obtain ⟨u, hu⟩ := isUnit_fordSqrt hr1
  obtain ⟨v, hv⟩ := isUnit_fordSqrt hr2
  have hu_sa : IsSelfAdjoint (u : A) := hu.symm ▸ isSelfAdjoint_fordSqrt (.star_mul_self x)
  have hv_sa : IsSelfAdjoint (v : A) := hv.symm ▸ isSelfAdjoint_fordSqrt (.mul_star_self x)
  have hu_sq : (u : A) * (u : A) = 1 - star x * x := by rw [hu, fordSqrt_mul_self hr1]
  have hv_sq : (v : A) * (v : A) = 1 - x * star x := by rw [hv, fordSqrt_mul_self hr2]
  have hconj (w : Aˣ) :
      (w : A) * (1 + (↑w⁻¹ : A) * (star x - x) * (↑w⁻¹ : A)) * (w : A) =
        (w : A) * (w : A) + (star x - x) := by
    rw [mul_add, mul_one, add_mul]; congr 1
    calc (w : A) * ((↑w⁻¹ : A) * (star x - x) * (↑w⁻¹ : A)) * (w : A)
        = ((w : A) * (↑w⁻¹ : A)) * (star x - x) * ((↑w⁻¹ : A) * (w : A)) := by
            simp only [mul_assoc]
      _ = star x - x := by rw [Units.mul_inv, Units.inv_mul, one_mul, mul_one]
  have hu_prod : IsUnit ((1 + star x) * (1 - x)) := by
    have hleft_eq : (1 + star x) * (1 - x) =
        (u : A) * (1 + (↑u⁻¹ : A) * (star x - x) * (↑u⁻¹ : A)) * (u : A) := by
      rw [hconj u, hu_sq]; noncomm_ring
    exact hleft_eq ▸ (u.isUnit.mul (isUnit_one_add_conj_skew u hu_sa x)).mul u.isUnit
  have hv_prod : IsUnit ((1 - x) * (1 + star x)) := by
    have hright_eq : (1 - x) * (1 + star x) =
        (v : A) * (1 + (↑v⁻¹ : A) * (star x - x) * (↑v⁻¹ : A)) * (v : A) := by
      rw [hconj v, hv_sq]; noncomm_ring
    exact hright_eq ▸ (v.isUnit.mul (isUnit_one_add_conj_skew v hv_sa x)).mul v.isUnit
  obtain ⟨ul, hul⟩ := hu_prod
  obtain ⟨vr, hvr⟩ := hv_prod
  have hl_inv : ((↑ul⁻¹ : A) * (1 + star x)) * (1 - x) = 1 := by
    rw [mul_assoc, ← hul, Units.inv_mul]
  have hr_inv : (1 - x) * ((1 + star x) * (↑vr⁻¹ : A)) = 1 := by
    rw [← mul_assoc, ← hvr, Units.mul_inv]
  rw [spectrum.mem_iff, map_one] at h1_mem
  exact h1_mem (isUnit_iff_exists_and_exists.mpr ⟨⟨_, hr_inv⟩, ⟨_, hl_inv⟩⟩)

/-- **Pták's Fundamental Spectral Radius Inequality (quasispectrum form)**: in a unital Hermitian
Banach `⋆`-algebra `A` with continuous involution, every `z ∈ quasispectrum ℂ a` satisfies
`‖z‖ ≤ ptakRadius a`. -/
theorem norm_le_ptakRadius_of_mem_quasispectrum (a : A) {z : ℂ} (hz : z ∈ quasispectrum ℂ a) :
    ‖z‖ ≤ ptakRadius a := by
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hz
  exact hz.elim (norm_le_ptakRadius_of_mem_spectrum a)
    fun h0 ↦ h0 ▸ norm_zero.trans_le (ptakRadius_nonneg a)

/-- Real supremum form of Pták's fundamental inequality:
`sSup ((‖·‖) '' quasispectrum ℂ a) ≤ ptakRadius a`. -/
theorem sSup_norm_quasispectrum_le_ptakRadius (a : A) :
    sSup ((‖·‖) '' quasispectrum ℂ a) ≤ ptakRadius a := by
  refine csSup_le ⟨0, ⟨0, quasispectrum.zero_mem ℂ a, norm_zero⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩; exact norm_le_ptakRadius_of_mem_quasispectrum a hz

/-- `ℝ≥0∞` spectral radius form of Pták's fundamental inequality:
`spectralRadius ℂ a ≤ ENNReal.ofReal (ptakRadius a)`. -/
theorem spectralRadius_le_ofReal_ptakRadius (a : A) :
    spectralRadius ℂ a ≤ ENNReal.ofReal (ptakRadius a) := by
  refine iSup₂_le fun z hz ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_ptakRadius_of_mem_quasispectrum a hz)
end PtakInequality

/-! ### Nonnegative-spectrum cone and Raikov's enveloping `C⋆`-seminorm theorem -/

/-- The subset `A_{≥ 0}^{\mathrm{sp}}` of self-adjoint elements of a unital complex `⋆`-algebra `A`
whose complex spectrum is real and nonnegative (`z.im = 0 ∧ 0 ≤ z.re`). -/
def spectralNonnegCone (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Set A :=
  {h : A | IsSelfAdjoint h ∧ ∀ z ∈ spectrum ℂ h, z.im = 0 ∧ 0 ≤ z.re}
section SpectralNonnegConeAlgebraic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
/-- Definitional equality unfolding `spectralNonnegCone A`. -/
theorem spectralNonnegCone_def :
    spectralNonnegCone A = {h : A | IsSelfAdjoint h ∧ ∀ z ∈ spectrum ℂ h, z.im = 0 ∧ 0 ≤ z.re} :=
  rfl

/-- Membership characterization of `spectralNonnegCone A`. -/
@[simp, grind =] theorem mem_spectralNonnegCone_iff {h : A} :
    h ∈ spectralNonnegCone A ↔ IsSelfAdjoint h ∧ ∀ z ∈ spectrum ℂ h, z.im = 0 ∧ 0 ≤ z.re :=
  Iff.rfl

/-- `0` belongs to `spectralNonnegCone A`. -/
theorem zero_mem_spectralNonnegCone : (0 : A) ∈ spectralNonnegCone A := by
  refine ⟨.zero A, fun z hz ↦ ?_⟩
  by_cases hnt : Nontrivial A
  · rw [spectrum.zero_eq, Set.mem_singleton_iff] at hz; subst hz; simp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [spectrum.of_subsingleton, Set.mem_empty_iff_false] at hz; exact hz.elim

/-- `1` belongs to `spectralNonnegCone A`. -/
theorem one_mem_spectralNonnegCone : (1 : A) ∈ spectralNonnegCone A := by
  refine ⟨.one A, fun z hz ↦ ?_⟩
  by_cases hnt : Nontrivial A
  · rw [spectrum.one_eq, Set.mem_singleton_iff] at hz; subst hz; simp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [spectrum.of_subsingleton, Set.mem_empty_iff_false] at hz; exact hz.elim
variable [StarModule ℂ A]
/-- In a symmetric unital complex `⋆`-algebra, every algebraic square `star a * a` belongs to
`spectralNonnegCone A`. -/
theorem star_mul_self_mem_spectralNonnegCone [IsSymmetricStarAlgebra A] (a : A) :
    star a * a ∈ spectralNonnegCone A :=
  ⟨.star_mul_self a, fun _ hz ↦ im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self a hz⟩

/-- `spectralNonnegCone A` is closed under nonnegative real scalar multiplication. -/
theorem smul_mem_spectralNonnegCone {c : ℝ} (hc : 0 ≤ c) {h : A}
    (hh : h ∈ spectralNonnegCone A) : c • h ∈ spectralNonnegCone A := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa only [zero_smul] using zero_mem_spectralNonnegCone
  · refine ⟨IsSelfAdjoint.smul (star_trivial c) hh.1, fun z hz ↦ ?_⟩
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hmem : (c : ℂ)⁻¹ * z ∈ spectrum ℂ h :=
      (spectrum.smul_mem_smul_iff (a := h) (r := Units.mk0 (c : ℂ) hc_ne)
        (s := (c : ℂ)⁻¹ * z)).mp <| by
        simpa only [Units.smul_def, Units.val_mk0, smul_eq_mul, mul_inv_cancel_left₀ hc_ne,
          Complex.coe_smul] using hz
    obtain ⟨hw_im, hw_re⟩ := hh.2 _ hmem
    have hinv_eq :
        (c : ℂ)⁻¹ * z = ((c⁻¹ * z.re : ℝ) : ℂ) + ((c⁻¹ * z.im : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.ofReal_inv]; nth_rw 1 [(Complex.re_add_im z).symm]; push_cast; ring
    have him_eq : ((c : ℂ)⁻¹ * z).im = c⁻¹ * z.im := by simp [hinv_eq]
    have hre_eq : ((c : ℂ)⁻¹ * z).re = c⁻¹ * z.re := by simp [hinv_eq]
    exact ⟨(mul_eq_zero.mp (him_eq ▸ hw_im)).resolve_left (inv_ne_zero hc_pos.ne'),
      nonneg_of_mul_nonneg_right (hre_eq ▸ hw_re) (inv_pos.mpr hc_pos)⟩
end SpectralNonnegConeAlgebraic
section ConeBoundsNoContStar
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarModule ℂ A] [IsSymmetricStarAlgebra A]
private lemma ptakRadius_le_of_sub_and_add_mem_cone {h : A} (hh : IsSelfAdjoint h) {M : ℝ}
    (hM : 0 ≤ M) (hsub : M • (1 : A) - h ∈ spectralNonnegCone A)
    (hadd : M • (1 : A) + h ∈ spectralNonnegCone A) : ptakRadius h ≤ M := by
  rw [ptakRadius_eq_of_isSelfAdjoint hh]
  refine csSup_le ⟨0, ⟨0, quasispectrum.zero_mem ℂ h, norm_zero⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hz
  rcases hz with hz | rfl
  · have him := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh z hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    have h1 := (hsub.2 ((M : ℂ) - z) <| by
      rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq]
      exact Set.sub_mem_sub rfl hz).2
    have h2 := (hadd.2 ((M : ℂ) + z) <| by
      simpa only [Algebra.algebraMap_eq_smul_one, Complex.coe_smul, add_comm z] using
        (spectrum.add_mem_add_iff (a := h) (r := z) (s := (M : ℂ))).mpr hz).2
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h1 h2
    dsimp only; rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa only [norm_zero] using hM

private lemma sq_ptakRadius_le_of_sub_star_mul_self_mem (a : A) {M : ℝ} (hM : 0 ≤ M)
    (hsub : M • (1 : A) - star a * a ∈ spectralNonnegCone A) : ptakRadius a ^ 2 ≤ M := by
  rw [sq_ptakRadius]
  refine csSup_le ⟨0, ⟨0, quasispectrum.zero_mem ℂ (star a * a), norm_zero⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hz
  rcases hz with hz | rfl
  · obtain ⟨him, hre_nonneg⟩ := im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self a hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    have h_upper := (hsub.2 ((M : ℂ) - z) <| by
      rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq]
      exact Set.sub_mem_sub rfl hz).2
    simp only [Complex.sub_re, Complex.ofReal_re] at h_upper
    dsimp only; rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_nonneg]
    linarith
  · simpa only [norm_zero] using hM
end ConeBoundsNoContStar
section RaikovSeminorm
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [ContinuousStar A] [StarModule ℂ A] [IsSymmetricStarAlgebra A]
/-- **Convex cone additivity**: in a unital symmetric Banach `⋆`-algebra `A` with continuous
involution, `spectralNonnegCone A` is closed under addition, proved via Ford's positive-spectrum
square-root theorem and the symmetric unit identity `u * (1 + star (v * u⁻¹) * (v * u⁻¹)) * u`. -/
theorem add_mem_spectralNonnegCone {h k : A} (hh : h ∈ spectralNonnegCone A)
    (hk : k ∈ spectralNonnegCone A) : h + k ∈ spectralNonnegCone A := by
  have hsum_sa : IsSelfAdjoint (h + k) := hh.1.add hk.1
  refine ⟨hsum_sa, fun z hz ↦ ?_⟩
  have him : z.im = 0 := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hsum_sa z hz
  refine ⟨him, ?_⟩
  by_contra hre; push Not at hre
  set r : ℝ := -z.re
  have hr_pos : 0 < r := neg_pos.mpr hre
  have hshift_pos {x : A} (hx : x ∈ spectralNonnegCone A) :
      IsSelfAdjoint ((r / 2) • (1 : A) + x) ∧
        ∀ μ ∈ spectrum ℂ ((r / 2) • (1 : A) + x), μ.im = 0 ∧ 0 < μ.re := by
    refine ⟨(IsSelfAdjoint.smul (star_trivial (r / 2)) (.one A)).add hx.1, fun μ hμ ↦ ?_⟩
    obtain ⟨hw_im, hw_re⟩ := hx.2 (μ - ((r / 2 : ℝ) : ℂ)) <|
      (spectrum.add_mem_add_iff (a := x) (r := μ - ((r / 2 : ℝ) : ℂ))
        (s := ((r / 2 : ℝ) : ℂ))).mp <| by
        simpa only [sub_add_cancel, Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using hμ
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.sub_re, Complex.ofReal_re] at hw_im hw_re
    exact ⟨hw_im, by linarith⟩
  obtain ⟨u, hu_sa, ⟨uu, huu⟩, hu_sq, -, -⟩ :=
    exists_isUnit_isSelfAdjoint_sq_eq_of_spectrum_pos (hshift_pos hh).1 (hshift_pos hh).2
  obtain ⟨v, hv_sa, -, hv_sq, -, -⟩ :=
    exists_isUnit_isSelfAdjoint_sq_eq_of_spectrum_pos (hshift_pos hk).1 (hshift_pos hk).2
  have huu_inv_sa : IsSelfAdjoint (↑uu⁻¹ : A) := by
    rw [← Ring.inverse_unit]; exact (huu.symm ▸ hu_sa).ringInverse
  have hfac : r • (1 : A) + (h + k) =
      (uu : A) * (1 + star (v * (↑uu⁻¹ : A)) * (v * (↑uu⁻¹ : A))) * (uu : A) := by
    have hr_split : r • (1 : A) + (h + k) =
        ((r / 2) • (1 : A) + h) + ((r / 2) • (1 : A) + k) := by
      have hr2 : (r / 2 + r / 2) • (1 : A) = r • (1 : A) := by ring_nf
      rw [← hr2, add_smul]; abel
    rw [hr_split, ← hu_sq, ← hv_sq, ← huu, mul_add, mul_one, add_mul]; congr 1
    rw [star_mul, hv_sa.star_eq, huu_inv_sa.star_eq]
    calc v * v = ((uu : A) * (↑uu⁻¹ : A)) * (v * v) * ((↑uu⁻¹ : A) * (uu : A)) := by
          rw [Units.mul_inv, Units.inv_mul, one_mul, mul_one]
      _ = (uu : A) * ((↑uu⁻¹ : A) * v * (v * (↑uu⁻¹ : A))) * (uu : A) := by simp only [mul_assoc]
  have hunit_sum : IsUnit (r • (1 : A) + (h + k)) :=
    hfac ▸ (uu.isUnit.mul (isUnit_one_add_star_mul_self _)).mul uu.isUnit
  have hz_eq : z = -((r : ℝ) : ℂ) := by apply Complex.ext <;> simp [r, him]
  rw [spectrum.mem_iff, hz_eq, map_neg, Algebra.algebraMap_eq_smul_one, Complex.coe_smul] at hz
  have hneg : -(r • (1 : A)) - (h + k) = -(r • (1 : A) + (h + k)) := by abel
  exact hz (hneg ▸ hunit_sum.neg)

private lemma ptakRadius_sub_mem_spectralNonnegCone {h : A} (hh : IsSelfAdjoint h) :
    ptakRadius h • (1 : A) - h ∈ spectralNonnegCone A := by
  refine ⟨(IsSelfAdjoint.smul (star_trivial _) (.one A)).sub hh, fun μ hμ ↦ ?_⟩
  rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hμ
  obtain ⟨_, rfl, z, hmem, rfl⟩ := hμ
  have him := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh z hmem
  have hnorm_le := norm_le_ptakRadius_of_mem_spectrum h hmem
  have heq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hnorm_le
  exact ⟨by simp only [Complex.sub_im, Complex.ofReal_im, him, sub_zero],
    by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [(abs_le.mp hnorm_le).2]⟩

private lemma ptakRadius_add_mem_spectralNonnegCone {h : A} (hh : IsSelfAdjoint h) :
    ptakRadius h • (1 : A) + h ∈ spectralNonnegCone A := by
  simpa only [ptakRadius_neg, sub_neg_eq_add] using ptakRadius_sub_mem_spectralNonnegCone hh.neg

private lemma sq_ptakRadius_sub_star_mul_self_mem (a : A) :
    (ptakRadius a ^ 2) • (1 : A) - star a * a ∈ spectralNonnegCone A := by
  have h := ptakRadius_sub_mem_spectralNonnegCone (.star_mul_self a)
  rwa [ptakRadius_eq_of_isSelfAdjoint (.star_mul_self a), ← sq_ptakRadius] at h

/-- **Subadditivity of `ptakRadius` on self-adjoint elements**: in a unital symmetric Banach
`⋆`-algebra `A` with continuous involution, `ptakRadius (h + k) ≤ ptakRadius h + ptakRadius k` for
all self-adjoint `h, k : A`. -/
theorem ptakRadius_add_le_of_isSelfAdjoint {h k : A} (hh : IsSelfAdjoint h)
    (hk : IsSelfAdjoint k) : ptakRadius (h + k) ≤ ptakRadius h + ptakRadius k := by
  refine ptakRadius_le_of_sub_and_add_mem_cone (hh.add hk)
    (add_nonneg (ptakRadius_nonneg h) (ptakRadius_nonneg k)) ?_ ?_
  · have heq : (ptakRadius h + ptakRadius k) • (1 : A) - (h + k) =
        (ptakRadius h • (1 : A) - h) + (ptakRadius k • (1 : A) - k) := by rw [add_smul]; abel
    exact heq ▸ add_mem_spectralNonnegCone (ptakRadius_sub_mem_spectralNonnegCone hh)
      (ptakRadius_sub_mem_spectralNonnegCone hk)
  · have heq : (ptakRadius h + ptakRadius k) • (1 : A) + (h + k) =
        (ptakRadius h • (1 : A) + h) + (ptakRadius k • (1 : A) + k) := by rw [add_smul]; abel
    exact heq ▸ add_mem_spectralNonnegCone (ptakRadius_add_mem_spectralNonnegCone hh)
      (ptakRadius_add_mem_spectralNonnegCone hk)

/-- **Submultiplicativity of `ptakRadius`**: in a unital symmetric Banach `⋆`-algebra `A` with
continuous involution, `ptakRadius (a * b) ≤ ptakRadius a * ptakRadius b` for all `a, b : A`. -/
theorem ptakRadius_mul_le (a b : A) :
    ptakRadius (a * b) ≤ ptakRadius a * ptakRadius b := by
  have hbound (R : ℝ) (hR : ptakRadius a < R) : ptakRadius (a * b) ≤ R * ptakRadius b := by
    have hR_pos : 0 < R := (ptakRadius_nonneg a).trans_lt hR
    have hH_sa : IsSelfAdjoint ((R ^ 2) • (1 : A) - star a * a) :=
      (IsSelfAdjoint.smul (star_trivial (R ^ 2)) (.one A)).sub (.star_mul_self a)
    have hH_pos : ∀ μ ∈ spectrum ℂ ((R ^ 2) • (1 : A) - star a * a), μ.im = 0 ∧ 0 < μ.re := by
      intro μ hμ
      rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hμ
      obtain ⟨_, rfl, z, hmem, rfl⟩ := hμ
      obtain ⟨him, hre⟩ := im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self a hmem
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      have hnorm_le : ‖z‖ ≤ ptakRadius a ^ 2 := by
        rw [sq_ptakRadius]
        exact le_csSup (bddAbove_norm_image_quasispectrum (star a * a))
          ⟨_, spectrum_subset_quasispectrum ℂ (star a * a) hmem, rfl⟩
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre] at hnorm_le
      have hsq_lt := (sq_lt_sq₀ (ptakRadius_nonneg a) hR_pos.le).mpr hR
      exact ⟨by simp only [Complex.sub_im, Complex.ofReal_im, him, sub_zero],
        by simp only [Complex.sub_re, Complex.ofReal_re]; linarith⟩
    obtain ⟨w, -, -, -, hw_star_sq, -⟩ :=
      exists_isUnit_isSelfAdjoint_sq_eq_of_spectrum_pos hH_sa hH_pos
    have hwb_cone : (R ^ 2) • (star b * b) - star (a * b) * (a * b) ∈ spectralNonnegCone A := by
      have hid : (R ^ 2) • (star b * b) - star (a * b) * (a * b) = star (w * b) * (w * b) := by
        calc (R ^ 2) • (star b * b) - star (a * b) * (a * b)
            = star b * (((R ^ 2) • (1 : A) - star a * a) * b) := by
                rw [sub_mul, Algebra.smul_mul_assoc, one_mul, mul_sub, Algebra.mul_smul_comm,
                  star_mul, mul_assoc, mul_assoc]
          _ = star b * ((star w * w) * b) := by rw [hw_star_sq]
          _ = star (w * b) * (w * b) := by simp only [star_mul, mul_assoc]
      exact hid ▸ star_mul_self_mem_spectralNonnegCone (w * b)
    have hb_cone := smul_mem_spectralNonnegCone (sq_nonneg R)
      (sq_ptakRadius_sub_star_mul_self_mem b)
    have hsum_cone : ((R * ptakRadius b) ^ 2) • (1 : A) - star (a * b) * (a * b) ∈
        spectralNonnegCone A := by
      have hid2 : ((R * ptakRadius b) ^ 2) • (1 : A) - star (a * b) * (a * b) =
          ((R ^ 2) • (star b * b) - star (a * b) * (a * b)) +
            (R ^ 2) • ((ptakRadius b ^ 2) • (1 : A) - star b * b) := by
        rw [smul_sub, smul_smul, mul_pow]; abel
      exact hid2 ▸ add_mem_spectralNonnegCone hwb_cone hb_cone
    exact (sq_le_sq₀ (ptakRadius_nonneg (a * b))
      (mul_nonneg hR_pos.le (ptakRadius_nonneg b))).mp
      (sq_ptakRadius_le_of_sub_star_mul_self_mem (a * b) (sq_nonneg _) hsum_cone)
  by_contra hlt; push Not at hlt
  rcases eq_or_lt_of_le (ptakRadius_nonneg b) with hb0 | hb_pos
  · have h0 := hbound (ptakRadius a + 1) (lt_add_one _)
    rw [← hb0, mul_zero] at hlt h0; linarith
  · set ε : ℝ := (ptakRadius (a * b) - ptakRadius a * ptakRadius b) / (2 * ptakRadius b)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (mul_pos zero_lt_two hb_pos)
    have hle := hbound (ptakRadius a + ε) (by linarith)
    have hcalc : (ptakRadius a + ε) * ptakRadius b =
        (ptakRadius (a * b) + ptakRadius a * ptakRadius b) / 2 := by
      simp only [ε]; field_simp [hb_pos.ne']; ring
    linarith

/-- **Triangle inequality for `ptakRadius`**: in a unital symmetric Banach `⋆`-algebra `A` with
continuous involution, `ptakRadius (a + b) ≤ ptakRadius a + ptakRadius b` for all `a, b : A`. -/
theorem ptakRadius_add_le (a b : A) :
    ptakRadius (a + b) ≤ ptakRadius a + ptakRadius b := by
  have hparam (t : ℝ) (ht : 0 < t) :
      ptakRadius (a + b) ^ 2 ≤ (1 + t ^ 2) * ptakRadius a ^ 2 +
        (1 + t⁻¹ ^ 2) * ptakRadius b ^ 2 := by
    have hdiff_cone : (1 + t ^ 2) • (star a * a) + (1 + t⁻¹ ^ 2) • (star b * b) -
        star (a + b) * (a + b) ∈ spectralNonnegCone A := by
      have hid : (1 + t ^ 2) • (star a * a) + (1 + t⁻¹ ^ 2) • (star b * b) -
          star (a + b) * (a + b) = star (t • a - t⁻¹ • b) * (t • a - t⁻¹ • b) := by
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        simp_rw [← Complex.coe_smul]
        rw [star_sub, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_ofReal, sub_mul, mul_sub, mul_sub, star_add, add_mul, mul_add, mul_add,
          smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
        push_cast
        rw [mul_inv_cancel₀ ht_ne, inv_mul_cancel₀ ht_ne, one_smul, one_smul,
          add_smul, add_smul, one_smul, one_smul, ← sq, ← sq]; abel
      exact hid ▸ star_mul_self_mem_spectralNonnegCone (t • a - t⁻¹ • b)
    have ha_cone := smul_mem_spectralNonnegCone (c := 1 + t ^ 2) (by positivity)
      (sq_ptakRadius_sub_star_mul_self_mem a)
    have hb_cone := smul_mem_spectralNonnegCone (c := 1 + t⁻¹ ^ 2) (by positivity)
      (sq_ptakRadius_sub_star_mul_self_mem b)
    have htot_cone : ((1 + t ^ 2) * ptakRadius a ^ 2 + (1 + t⁻¹ ^ 2) * ptakRadius b ^ 2) •
        (1 : A) - star (a + b) * (a + b) ∈ spectralNonnegCone A := by
      have hid2 : ((1 + t ^ 2) * ptakRadius a ^ 2 + (1 + t⁻¹ ^ 2) * ptakRadius b ^ 2) •
          (1 : A) - star (a + b) * (a + b) =
          ((1 + t ^ 2) • (star a * a) + (1 + t⁻¹ ^ 2) • (star b * b) -
            star (a + b) * (a + b)) +
          ((1 + t ^ 2) • ((ptakRadius a ^ 2) • (1 : A) - star a * a) +
            (1 + t⁻¹ ^ 2) • ((ptakRadius b ^ 2) • (1 : A) - star b * b)) := by
        rw [add_smul, smul_sub, smul_sub, smul_smul, smul_smul]; abel
      exact hid2 ▸ add_mem_spectralNonnegCone hdiff_cone
        (add_mem_spectralNonnegCone ha_cone hb_cone)
    exact sq_ptakRadius_le_of_sub_star_mul_self_mem (a + b) (by positivity) htot_cone
  have hsq_le : ptakRadius (a + b) ^ 2 ≤ (ptakRadius a + ptakRadius b) ^ 2 := by
    rcases eq_or_lt_of_le (ptakRadius_nonneg a) with ha0 | ha_pos
    · rw [← ha0, zero_add]; by_contra hlt; push Not at hlt
      rcases eq_or_lt_of_le (ptakRadius_nonneg b) with hb0 | hb_pos
      · have h1 := hparam 1 zero_lt_one
        rw [← ha0, ← hb0] at h1; rw [← hb0] at hlt; linarith
      · set δ : ℝ := ptakRadius (a + b) ^ 2 - ptakRadius b ^ 2
        have hδ_pos : 0 < δ := sub_pos.mpr hlt
        have h1 := hparam √(2 * ptakRadius b ^ 2 / δ) (Real.sqrt_pos.mpr (by positivity))
        rw [← ha0, inv_pow, Real.sq_sqrt (by positivity)] at h1
        have hcalc : (1 + (2 * ptakRadius b ^ 2 / δ)⁻¹) * ptakRadius b ^ 2 =
            ptakRadius b ^ 2 + δ / 2 := by field_simp [hb_pos.ne', hδ_pos.ne']
        linarith
    · rcases eq_or_lt_of_le (ptakRadius_nonneg b) with hb0 | hb_pos
      · rw [← hb0, add_zero]; by_contra hlt; push Not at hlt
        set δ : ℝ := ptakRadius (a + b) ^ 2 - ptakRadius a ^ 2
        have hδ_pos : 0 < δ := sub_pos.mpr hlt
        have h1 := hparam √(δ / (2 * ptakRadius a ^ 2)) (Real.sqrt_pos.mpr (by positivity))
        rw [← hb0, Real.sq_sqrt (by positivity)] at h1
        have hcalc : (1 + δ / (2 * ptakRadius a ^ 2)) * ptakRadius a ^ 2 =
            ptakRadius a ^ 2 + δ / 2 := by field_simp [ha_pos.ne']
        linarith
      · have h1 := hparam √(ptakRadius b / ptakRadius a)
          (Real.sqrt_pos.mpr (div_pos hb_pos ha_pos))
        rw [inv_pow, Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le)] at h1
        have hcalc : (1 + ptakRadius b / ptakRadius a) * ptakRadius a ^ 2 +
            (1 + (ptakRadius b / ptakRadius a)⁻¹) * ptakRadius b ^ 2 =
            (ptakRadius a + ptakRadius b) ^ 2 := by field_simp [ha_pos.ne', hb_pos.ne']; ring
        linarith
  exact (sq_le_sq₀ (ptakRadius_nonneg (a + b))
    (add_nonneg (ptakRadius_nonneg a) (ptakRadius_nonneg b))).mp hsq_le

variable (A) in
/-- Pták's spectral auxiliary function `ptakRadius` bundled as a `CStarSeminorm A` on a unital
symmetric Banach `⋆`-algebra `A` with continuous involution. -/
noncomputable def ptakCStarSeminorm : CStarSeminorm A where
  toSeminorm := Seminorm.ofSMulLE ptakRadius ptakRadius_zero ptakRadius_add_le
    fun c a ↦ (ptakRadius_smul c a).le
  mul_le' := ptakRadius_mul_le
  cstar_eq' a := by
    change ptakRadius (star a * a) = ptakRadius a * ptakRadius a
    rw [ptakRadius_eq_of_isSelfAdjoint (.star_mul_self a), ← sq_ptakRadius, sq]

/-- Definitional equality for the underlying function of `ptakCStarSeminorm A`. -/
theorem ptakCStarSeminorm_def : (ptakCStarSeminorm A : A → ℝ) = ptakRadius := rfl

/-- Pointwise evaluation `ptakCStarSeminorm A a = ptakRadius a`. -/
@[simp, grind =] theorem ptakCStarSeminorm_apply (a : A) :
    ptakCStarSeminorm A a = ptakRadius a := rfl

/-- **Raikov's Enveloping `C⋆`-Seminorm Theorem**: on every unital symmetric Banach `⋆`-algebra `A`
with continuous involution, `envelopingSeminorm A` coincides identically with
`ptakCStarSeminorm A`. -/
theorem envelopingSeminorm_eq_ptakCStarSeminorm :
    envelopingSeminorm A = ptakCStarSeminorm A := by
  refine CStarSeminorm.ext fun a ↦ le_antisymm ?_ (le_envelopingSeminorm (ptakCStarSeminorm A) a)
  refine envelopingSeminorm_le_iff.mpr fun p ↦ ?_
  simpa only [CStarSeminorm.norm_toCompletion, ptakCStarSeminorm_apply] using
    norm_map_le_ptakRadius p.toCompletion a

/-- Pointwise form of Raikov's theorem: `envelopingSeminorm A a = ptakRadius a` for every
`a : A`. -/
theorem envelopingSeminorm_apply_eq_ptakRadius (a : A) :
    envelopingSeminorm A a = ptakRadius a := by
  rw [envelopingSeminorm_eq_ptakCStarSeminorm, ptakCStarSeminorm_apply]

/-- In a unital symmetric Banach `⋆`-algebra `A` with continuous involution, the canonical
enveloping `⋆`-homomorphism `toEnveloping A` kills `a` if and only if `ptakRadius a = 0`. -/
theorem toEnveloping_eq_zero_iff_ptakRadius_eq_zero {a : A} :
    toEnveloping A a = 0 ↔ ptakRadius a = 0 := by
  rw [toEnveloping_eq_zero_iff, envelopingSeminorm_apply_eq_ptakRadius]

/-- In a unital symmetric Banach `⋆`-algebra `A` with continuous involution, `toEnveloping A` is
injective if and only if `ptakRadius a = 0 → a = 0` for all `a : A`. -/
theorem toEnveloping_injective_iff_ptakRadius_eq_zero :
    Function.Injective (toEnveloping A) ↔ ∀ a : A, ptakRadius a = 0 → a = 0 := by
  rw [toEnveloping_injective_iff]
  exact forall_congr' fun a ↦ by rw [envelopingSeminorm_apply_eq_ptakRadius]
end RaikovSeminorm

/-! ### Raikov–Pták characterization of unital `C⋆`-algebras -/

section RaikovPtakIsometricNoStarModule
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedStarGroup A]
/-- Equivalence `(i) ↔ (iv)` of the Raikov–Pták characterization (without assuming
`StarModule ℂ A`): on a unital Banach `⋆`-algebra with isometric involution,
`∀ a, ‖star a * a‖ = ‖a‖ ^ 2` holds if and only if `toEnveloping A` is an isometry. -/
theorem cstar_identity_iff_isometry_toEnveloping :
    (∀ a : A, ‖star a * a‖ = ‖a‖ ^ 2) ↔ Isometry (toEnveloping A) := by
  refine ⟨fun hcstar ↦ ?_, fun hiso a ↦ ?_⟩
  · let p : CStarSeminorm A :=
      { toSeminorm := normSeminorm ℂ A, mul_le' := norm_mul_le,
        cstar_eq' a := by simp [hcstar a, sq] }
    refine AddMonoidHomClass.isometry_of_norm (toEnveloping A) fun a ↦ ?_
    rw [norm_toEnveloping]
    exact le_antisymm (envelopingSeminorm_le_norm a) (le_envelopingSeminorm p a)
  · have hn (x : A) : ‖x‖ = envelopingSeminorm A x := by
      rw [← norm_toEnveloping (A := A) x]
      exact (hiso.norm_map_of_map_zero (map_zero (toEnveloping A)) x).symm
    rw [hn (star a * a), hn a, CStarSeminorm.map_star_mul_self, sq]

/-- Equivalence `(i) ↔ (ii)` of the Raikov–Pták characterization (without assuming
`StarModule ℂ A`): on a unital Banach `⋆`-algebra with isometric involution,
`∀ a, ‖star a * a‖ = ‖a‖ ^ 2` holds if and only if `∀ a, ‖a‖ ≤ ptakRadius a`. -/
theorem cstar_identity_iff_norm_le_ptakRadius :
    (∀ a : A, ‖star a * a‖ = ‖a‖ ^ 2) ↔ ∀ a : A, ‖a‖ ≤ ptakRadius a := by
  refine ⟨fun hcstar a ↦ ?_, fun hle a ↦ ?_⟩
  · let p : CStarSeminorm A :=
      { toSeminorm := normSeminorm ℂ A, mul_le' := norm_mul_le,
        cstar_eq' x := by simp [hcstar x, sq] }
    have hpa : p a = ‖a‖ := rfl
    have h1 : ENNReal.ofReal (‖a‖ ^ 2) ≤ ENNReal.ofReal (ptakRadius a ^ 2) := by
      rw [← hpa, ennreal_ofReal_sq_ptakRadius]
      exact p.ofReal_sq_le_spectralRadius_star_mul_self a
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg (ptakRadius a))] at h1
    exact (sq_le_sq₀ (norm_nonneg a) (ptakRadius_nonneg a)).mp h1
  · refine le_antisymm ?_ ?_
    · calc ‖star a * a‖ ≤ ‖star a‖ * ‖a‖ := norm_mul_le (star a) a
        _ = ‖a‖ ^ 2 := by rw [norm_star, sq]
    · calc ‖a‖ ^ 2 ≤ ptakRadius a ^ 2 := pow_le_pow_left₀ (norm_nonneg a) (hle a) 2
        _ ≤ ‖star a * a‖ := sq_ptakRadius_le_norm_star_mul_self a

/-- Bundled `Nonempty (CStarRing A)` reformulation of `cstar_identity_iff_norm_le_ptakRadius`. -/
theorem nonempty_cstarRing_iff_norm_le_ptakRadius :
    Nonempty (CStarRing A) ↔ ∀ a : A, ‖a‖ ≤ ptakRadius a := by
  rw [← cstar_identity_iff_norm_le_ptakRadius]
  refine ⟨fun ⟨hcr⟩ a ↦ ?_, fun h ↦ ⟨{ norm_mul_self_le x := by rw [← sq, ← h x] }⟩⟩
  rw [CStarRing.norm_star_mul_self, sq]

/-- Bundled `Nonempty (CStarRing A)` reformulation of `cstar_identity_iff_isometry_toEnveloping`. -/
theorem nonempty_cstarRing_iff_isometry_toEnveloping :
    Nonempty (CStarRing A) ↔ Isometry (toEnveloping A) :=
  nonempty_cstarRing_iff_norm_le_ptakRadius.trans
    (cstar_identity_iff_norm_le_ptakRadius.symm.trans cstar_identity_iff_isometry_toEnveloping)
end RaikovPtakIsometricNoStarModule
section RaikovPtakTFAE
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedStarGroup A] [StarModule ℂ A]
/-- Equivalence `(i) ↔ (iii)` of the Raikov–Pták characterization: on a unital complex Banach
`⋆`-algebra with isometric involution, `∀ a, ‖star a * a‖ = ‖a‖ ^ 2` holds if and only if `A` is
symmetric and `∀ a, ‖a‖ = envelopingSeminorm A a`. -/
theorem cstar_identity_iff_isSymmetric_and_norm_eq_envelopingSeminorm :
    (∀ a : A, ‖star a * a‖ = ‖a‖ ^ 2) ↔
      IsSymmetricStarAlgebra A ∧ ∀ a : A, ‖a‖ = envelopingSeminorm A a := by
  refine ⟨fun hcstar ↦ ?_, fun ⟨hsym, hnorm⟩ ↦ ?_⟩
  · let instCR : CStarRing A := { norm_mul_self_le x := by rw [← sq, ← hcstar x] }
    let instCA : CStarAlgebra A := {}
    exact ⟨instIsSymmetricStarAlgebraOfCStarAlgebra A, fun a ↦ (envelopingSeminorm_eq_norm a).symm⟩
  · rw [cstar_identity_iff_norm_le_ptakRadius]
    exact fun a ↦ by rw [hnorm a, envelopingSeminorm_apply_eq_ptakRadius a]

/-- **Raikov–Pták Characterization of Unital `C⋆`-Algebras (`TFAE`)**: on a unital complex Banach
`⋆`-algebra `A` with isometric involution, the following four assertions are equivalent:
1. `∀ a : A, ‖star a * a‖ = ‖a‖ ^ 2` (the Gelfand–Naimark `C⋆`-identity);
2. `∀ a : A, ‖a‖ ≤ ptakRadius a` (Pták's norm-domination condition);
3. `IsSymmetricStarAlgebra A ∧ ∀ a : A, ‖a‖ = envelopingSeminorm A a` (Raikov's symmetry and
   enveloping-norm condition);
4. `Isometry (toEnveloping A)` (isometric embedding into `EnvelopingCStarAlgebra A`). -/
theorem raikov_ptak_cstar_tfae :
    List.TFAE [
      ∀ a : A, ‖star a * a‖ = ‖a‖ ^ 2,
      ∀ a : A, ‖a‖ ≤ ptakRadius a,
      IsSymmetricStarAlgebra A ∧ ∀ a : A, ‖a‖ = envelopingSeminorm A a,
      Isometry (toEnveloping A)] := by
  tfae_have 1 ↔ 2 := cstar_identity_iff_norm_le_ptakRadius
  tfae_have 1 ↔ 3 := cstar_identity_iff_isSymmetric_and_norm_eq_envelopingSeminorm
  tfae_have 1 ↔ 4 := cstar_identity_iff_isometry_toEnveloping
  tfae_finish
end RaikovPtakTFAE

end StarAlgebra
end
