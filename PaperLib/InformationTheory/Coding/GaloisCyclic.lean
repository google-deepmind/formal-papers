module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import PaperLib.InformationTheory.Coding.CyclicIdempotent

/-!
# Galois Duality, Twisted Reciprocals, and Generator Polynomials of Cyclic Codes

Algebraic theory of Galois LCD and Galois self-dual linear codes, twisted reciprocal polynomials,
and canonical generator-polynomial duality for cyclic codes on `Fin n`:

1. Galois complementary dual (`Submodule.IsGaloisLCD`) and Galois self-dual
   (`Submodule.IsGaloisSelfDual`) linear codes with respect to a ring automorphism `σ : R ≃+* R` via
   `RingEquiv.galoisDual`, specialization at `RingEquiv.refl R` to `Submodule.IsLCD` and
   `Submodule.IsSelfDual`, specialization at `FiniteField.qFrobeniusEquiv` to
   `Submodule.IsHermitianLCD`, lattice complementarity (`IsCompl C (σ.galoisDual C)`),
   half-dimension and even-length consequences over a field, twisted Gram-matrix determinant
   criteria `(G * (G.map σ)ᵀ).det ≠ 0`, permutation and constant-norm monomial invariance, and
   the left–right sesquilinear pairing bridge `Submodule.mem_galoisDual_symm_iff_sesquilinearForm`.
2. Twisted (Galois) reciprocal polynomials `Polynomial.galoisReciprocal` and `θ`-self-reciprocal
   polynomials `Polynomial.IsGaloisSelfReciprocal` over a field `F`, coefficient formula, monicity,
   degree preservation, multiplicativity on binary products, `Finset` products, and powers, and
   invariance of `X - 1` and `X ^ n - 1`.
3. Least-common-multiple intersection formula `InformationTheory.cyclicCodeOfGenPoly_inf`,
   uniqueness on monic divisors of `X ^ n - 1`, unique monic generator theorem
   `InformationTheory.existsUnique_monic_dvd_cyclicCodeOfGenPoly`, and canonical equivalence
   `InformationTheory.cyclicCodeGenPolyEquiv` between monic divisors of `X ^ n - 1` and cyclic codes
   in `Fin n → F`.
4. Cyclicity of Galois duals (`InformationTheory.isCyclicCode_galoisDual`), generator-polynomial
   formulas for Galois duals
   (`InformationTheory.galoisDual_symm_cyclicCodeOfGenPoly_of_mul_eq`,
   `InformationTheory.galoisDual_cyclicCodeOfGenPoly_of_mul_eq`), relative-primality criteria for
   Galois LCD cyclic codes, and equality criteria for Galois self-dual cyclic codes, together with
   concrete positive and negative witnesses over `ZMod 2` and characteristic-`2` fields.

## Main declarations

* `Submodule.IsGaloisLCD`, `Submodule.isGaloisLCD_def`, `Submodule.isGaloisLCD_iff_inf_eq_bot`,
  `Submodule.isGaloisLCD_iff`, `Submodule.isGaloisLCD_bot`, `Submodule.isGaloisLCD_top`,
  `Submodule.isGaloisLCD_refl_iff`, `Submodule.isGaloisLCD_iff_sup_galoisDual_eq_top`,
  `Submodule.isGaloisLCD_iff_isCompl`, `Submodule.isGaloisLCD_galoisDual_iff`,
  `Submodule.isGaloisLCD_iff_galoisDual_of_involutive`,
  `Submodule.isGaloisLCD_iff_det_mul_transpose_map_ne_zero`,
  `Submodule.linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero`,
  `Submodule.isGaloisLCD_of_det_mul_transpose_map_ne_zero`,
  `Submodule.isHermitianLCD_iff_isGaloisLCD`,
  `Submodule.isHermitianLCD_iff_det_mul_transpose_map_ne_zero`,
  `Submodule.isHermitianLCD_iff_det_mul_transpose_pow_ne_zero`,
  `Submodule.linearIndependent_and_isHermitianLCD_of_det_mul_transpose_pow_ne_zero`,
  `Submodule.isHermitianLCD_of_det_mul_transpose_pow_ne_zero`,
  `TauCeti.IsPermutationEquivalent.isGaloisLCD_iff`,
  `TauCeti.IsPermutationEquivalent.isHermitianLCD_iff`,
  `CodingTheory.isGaloisLCD_map_monomialEquiv_iff_of_const`.
* `Submodule.IsGaloisSelfDual`, `Submodule.isGaloisSelfDual_def`,
  `Submodule.isGaloisSelfDual_refl_iff`, `Submodule.IsGaloisSelfDual.two_mul_finrank`,
  `Submodule.IsGaloisSelfDual.even_card`, `Submodule.isGaloisSelfDual_galoisDual_iff`,
  `Submodule.mem_galoisDual_symm_iff_sesquilinearForm`.
* `Polynomial.galoisReciprocal`, `Polynomial.coeff_galoisReciprocal`,
  `Polynomial.monic_galoisReciprocal`, `Polynomial.natDegree_galoisReciprocal`,
  `Polynomial.galoisReciprocal_mul`, `Polynomial.galoisReciprocal_prod`,
  `Polynomial.galoisReciprocal_pow`, `Polynomial.galoisReciprocal_X_sub_one`,
  `Polynomial.galoisReciprocal_X_pow_sub_one`, `Polynomial.galoisReciprocal_mul_eq_X_pow_sub_one`,
  `Polynomial.galoisReciprocal_dvd_X_pow_sub_one`, `Polynomial.IsGaloisSelfReciprocal`,
  `Polynomial.isGaloisSelfReciprocal_iff`, `Polynomial.IsGaloisSelfReciprocal.mul`,
  `Polynomial.IsGaloisSelfReciprocal.pow`, `Polynomial.isGaloisSelfReciprocal_prod`,
  `Polynomial.isGaloisSelfReciprocal_X_sub_one`, `Polynomial.isGaloisSelfReciprocal_X_pow_sub_one`.
* `InformationTheory.cyclicCodeOfGenPoly_inf`,
  `InformationTheory.cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd`,
  `InformationTheory.existsUnique_monic_dvd_cyclicCodeOfGenPoly`,
  `InformationTheory.cyclicCodeGenPolyEquiv`,
  `InformationTheory.cyclicCodeGenPolyEquiv_apply_coe`,
  `InformationTheory.isCyclicCode_galoisDual`,
  `InformationTheory.galoisDual_symm_cyclicCodeOfGenPoly_of_mul_eq`,
  `InformationTheory.galoisDual_cyclicCodeOfGenPoly_of_mul_eq`,
  `InformationTheory.isGaloisLCD_symm_cyclicCodeOfGenPoly_iff_isRelPrime`,
  `InformationTheory.isGaloisLCD_cyclicCodeOfGenPoly_iff_isRelPrime`,
  `InformationTheory.isGaloisSelfDual_symm_cyclicCodeOfGenPoly_iff_eq`,
  `InformationTheory.isGaloisSelfDual_cyclicCodeOfGenPoly_iff_eq`.
* `InformationTheory.isGaloisSelfDual_genPoly_X_sub_one_char_two`,
  `InformationTheory.isGaloisSelfDual_genPoly_X_sub_one_zmod_two_fin_two`,
  `InformationTheory.not_isGaloisLCD_genPoly_X_sub_one_zmod_two_fin_two`,
  `InformationTheory.isGaloisLCD_genPoly_X_sub_one_zmod_two_fin_three`,
  `InformationTheory.not_isGaloisSelfDual_genPoly_X_sub_one_zmod_two_fin_three`,
  `InformationTheory.isGaloisSelfReciprocal_cyclotomic_three_zmod_two`,
  `InformationTheory.not_isGaloisSelfReciprocal_X_zmod_two`,
  `InformationTheory.isGaloisLCD_frobenius_not_isLCD_of_sq_add_self_add_one`,
  `InformationTheory.exists_isGaloisLCD_frobenius_not_isLCD_galoisField`.

## References

* Somphong Jitman, Panthakan Boonsuriyatham, *Good Integers: (T,k)-Subclasses and Applications
  to Galois Duality in Coding Theory*, arXiv:2605.27933 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Polynomial TauCeti
open scoped Matrix

/-! ### Galois LCD codes, Galois self-dual codes, and sesquilinear pairing orientation -/

namespace Submodule

section CommSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

private lemma galoisDual_refl_eq_euclideanDual (C : Submodule R (ι → R)) :
    (RingEquiv.refl R).galoisDual C = C.euclideanDual := by
  ext y
  rw [RingEquiv.mem_galoisDual, mem_euclideanDual]
  rfl

/-- A submodule `C ≤ (ι → R)` is *`σ`-Galois linear complementary dual* (*`σ`-Galois LCD*) when it
is disjoint from its `σ`-Galois dual `σ.galoisDual C`. -/
@[expose]
def IsGaloisLCD (σ : R ≃+* R) (C : Submodule R (ι → R)) : Prop :=
  Disjoint C (σ.galoisDual C)

/-- Definitional characterization of `Submodule.IsGaloisLCD` as disjointness from
`σ.galoisDual C`. -/
theorem isGaloisLCD_def {σ : R ≃+* R} {C : Submodule R (ι → R)} :
    IsGaloisLCD σ C ↔ Disjoint C (σ.galoisDual C) :=
  Iff.rfl

/-- A code is `σ`-Galois LCD if and only if its intersection with `σ.galoisDual C` is `⊥`. -/
theorem isGaloisLCD_iff_inf_eq_bot {σ : R ≃+* R} {C : Submodule R (ι → R)} :
    IsGaloisLCD σ C ↔ C ⊓ σ.galoisDual C = ⊥ :=
  disjoint_iff

/-- Unfolded membership criterion for `Submodule.IsGaloisLCD`. -/
theorem isGaloisLCD_iff {σ : R ≃+* R} {C : Submodule R (ι → R)} :
    IsGaloisLCD σ C ↔ ∀ x ∈ C, x ∈ σ.galoisDual C → x = 0 := by
  rw [isGaloisLCD_iff_inf_eq_bot, Submodule.eq_bot_iff]
  exact ⟨fun h x hx1 hx2 ↦ h x ⟨hx1, hx2⟩, fun h x ⟨hx1, hx2⟩ ↦ h x hx1 hx2⟩

/-- The zero code `⊥` is `σ`-Galois LCD for every ring automorphism `σ`. -/
@[simp]
theorem isGaloisLCD_bot (σ : R ≃+* R) : IsGaloisLCD σ (⊥ : Submodule R (ι → R)) :=
  isGaloisLCD_def.mpr disjoint_bot_left

/-- The ambient word space `⊤` is `σ`-Galois LCD for every ring automorphism `σ`. -/
@[simp]
theorem isGaloisLCD_top (σ : R ≃+* R) : IsGaloisLCD σ (⊤ : Submodule R (ι → R)) := by
  rw [isGaloisLCD_def, RingEquiv.galoisDual_top]
  exact disjoint_bot_right

/-- At the identity ring automorphism `RingEquiv.refl R`, `IsGaloisLCD` coincides with Euclidean
`Submodule.IsLCD`. -/
@[simp]
theorem isGaloisLCD_refl_iff {C : Submodule R (ι → R)} :
    IsGaloisLCD (RingEquiv.refl R) C ↔ C.IsLCD := by
  rw [isGaloisLCD_def, isLCD_def, galoisDual_refl_eq_euclideanDual]

/-- A submodule `C ≤ (ι → R)` is *`σ`-Galois self-dual* when it equals its `σ`-Galois dual
`σ.galoisDual C`. -/
@[expose]
def IsGaloisSelfDual (σ : R ≃+* R) (C : Submodule R (ι → R)) : Prop :=
  C = σ.galoisDual C

/-- Definitional characterization of `Submodule.IsGaloisSelfDual` as equality with
`σ.galoisDual C`. -/
theorem isGaloisSelfDual_def {σ : R ≃+* R} {C : Submodule R (ι → R)} :
    IsGaloisSelfDual σ C ↔ C = σ.galoisDual C :=
  Iff.rfl

/-- At the identity ring automorphism `RingEquiv.refl R`, `IsGaloisSelfDual` coincides with
Euclidean `Submodule.IsSelfDual`. -/
@[simp]
theorem isGaloisSelfDual_refl_iff {C : Submodule R (ι → R)} :
    IsGaloisSelfDual (RingEquiv.refl R) C ↔ C.IsSelfDual := by
  rw [isGaloisSelfDual_def, isSelfDual_iff, galoisDual_refl_eq_euclideanDual]

/-- **Left–right sesquilinear pairing bridge**: a word `v` belongs to `θ.symm.galoisDual C` if and
only if `(θ : R →+* R).sesquilinearForm v c = ∑ i, v i * θ (c i) = 0` for every codeword `c ∈ C`. -/
theorem mem_galoisDual_symm_iff_sesquilinearForm (θ : R ≃+* R) (C : Submodule R (ι → R))
    (v : ι → R) :
    v ∈ θ.symm.galoisDual C ↔ ∀ c ∈ C, (θ : R →+* R).sesquilinearForm v c = 0 := by
  rw [RingEquiv.mem_galoisDual]
  refine forall₂_congr fun c _ ↦ ?_
  have hswap := RingEquiv.sesquilinearForm_symm_swap θ v c
  rw [RingHom.sesquilinearForm_apply, RingHom.coe_coe] at hswap
  rw [hswap, θ.symm.map_eq_zero_iff]

end CommSemiring

section Field

variable {K ι : Type*} [Field K] [Fintype ι] {σ : K ≃+* K} {C : Submodule K (ι → K)}

/-- Over a field, a code `C` is `σ`-Galois LCD if and only if `C` and `σ.galoisDual C` span the
ambient word space. -/
theorem isGaloisLCD_iff_sup_galoisDual_eq_top :
    IsGaloisLCD σ C ↔ C ⊔ σ.galoisDual C = ⊤ := by
  have hsum :
      Module.finrank K ↥(C ⊔ σ.galoisDual C) + Module.finrank K ↥(C ⊓ σ.galoisDual C) =
        Fintype.card ι :=
    (Submodule.finrank_sup_add_finrank_inf_eq C (σ.galoisDual C)).trans
      (σ.finrank_add_finrank_galoisDual C)
  rw [isGaloisLCD_iff_inf_eq_bot]
  constructor
  · intro hinf
    rw [hinf, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq (hsum.trans (Module.finrank_fintype_fun_eq_card K).symm)
  · intro hsup
    rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hsum
    have hzero : Module.finrank K ↥(C ⊓ σ.galoisDual C) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero

/-- Over a field, a code `C` is `σ`-Galois LCD if and only if `C` and `σ.galoisDual C` are lattice
complements in `ι → K`. -/
theorem isGaloisLCD_iff_isCompl :
    IsGaloisLCD σ C ↔ IsCompl C (σ.galoisDual C) := by
  rw [isCompl_iff, codisjoint_iff, ← isGaloisLCD_def, ← isGaloisLCD_iff_sup_galoisDual_eq_top,
    and_self]

/-- Over a field, `σ.galoisDual C` is `σ.symm`-Galois LCD if and only if `C` is `σ`-Galois LCD. -/
@[simp]
theorem isGaloisLCD_galoisDual_iff :
    IsGaloisLCD σ.symm (σ.galoisDual C) ↔ IsGaloisLCD σ C := by
  rw [isGaloisLCD_def, isGaloisLCD_def, RingEquiv.galoisDual_symm_galoisDual, disjoint_comm]

/-- Over a field, a `σ`-Galois self-dual code has twice its dimension equal to the coordinate
cardinality. -/
theorem IsGaloisSelfDual.two_mul_finrank (h : IsGaloisSelfDual σ C) :
    2 * Module.finrank K C = Fintype.card ι := by
  have hd := σ.finrank_add_finrank_galoisDual C
  rw [← isGaloisSelfDual_def.mp h] at hd
  omega

/-- Over a field, the coordinate cardinality of any `σ`-Galois self-dual code is even. -/
theorem IsGaloisSelfDual.even_card (h : IsGaloisSelfDual σ C) :
    Even (Fintype.card ι) :=
  ⟨Module.finrank K C, by rw [← h.two_mul_finrank, two_mul]⟩

/-- Over a field, `σ.galoisDual C` is `σ.symm`-Galois self-dual if and only if `C` is `σ`-Galois
self-dual. -/
@[simp]
theorem isGaloisSelfDual_galoisDual_iff :
    IsGaloisSelfDual σ.symm (σ.galoisDual C) ↔ IsGaloisSelfDual σ C := by
  rw [isGaloisSelfDual_def, isGaloisSelfDual_def, RingEquiv.galoisDual_symm_galoisDual, eq_comm]

/-- For an involutive automorphism `σ`, `C` is `σ`-Galois LCD if and only if its dual
`σ.galoisDual C` is `σ`-Galois LCD. -/
theorem isGaloisLCD_iff_galoisDual_of_involutive (hσ : Function.Involutive σ) :
    IsGaloisLCD σ C ↔ IsGaloisLCD σ (σ.galoisDual C) := by
  have hsymm : σ.symm = σ := DFunLike.coe_injective (hσ.leftInverse_iff.mp σ.left_inv)
  simpa only [hsymm] using (isGaloisLCD_galoisDual_iff (σ := σ) (C := C)).symm

private lemma mulVec_mul_transpose_map_apply {κ : Type*} [Fintype κ]
    (σ : K ≃+* K) (G : _root_.Matrix κ ι K) (b : κ → K) (r : κ) :
    ((G * (G.map σ)ᵀ) *ᵥ (σ ∘ b)) r = ∑ i, G r i * σ ((b ᵥ* G) i) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Matrix.vecMul_apply, Matrix.col_apply,
    Function.comp_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma det_ne_zero_iff_forall_mulVec_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : _root_.Matrix κ κ K) : M.det ≠ 0 ↔ ∀ v : κ → K, M *ᵥ v = 0 → v = 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun h v hv ↦ by by_contra hv0; exact h ⟨v, hv0, hv⟩,
    fun h ⟨v, hv0, hv⟩ ↦ hv0 (h v hv)⟩

private lemma vecMul_mem_galoisDual_iff {κ : Type*} [Fintype κ]
    (σ : K ≃+* K) (G : _root_.Matrix κ ι K) (b : κ → K) :
    b ᵥ* G ∈ σ.galoisDual G.generatedBy ↔ (G * (G.map σ)ᵀ) *ᵥ (σ ∘ b) = 0 := by
  rw [RingEquiv.mem_galoisDual]
  constructor
  · intro h
    ext r
    have hrow := h (G.row r) (G.row_mem_generatedBy r)
    simpa only [mulVec_mul_transpose_map_apply, Pi.zero_apply, Matrix.row_apply] using hrow
  · intro h x hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    have hcol : ∀ r, ∑ i, G r i * σ ((b ᵥ* G) i) = 0 := fun r ↦ by
      rw [← mulVec_mul_transpose_map_apply σ G b r]
      exact congrFun h r
    calc ∑ i, (a ᵥ* G) i * σ ((b ᵥ* G) i)
        = ∑ i, ∑ r, a r * (G r i * σ ((b ᵥ* G) i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r, a r * ∑ i, G r i * σ ((b ᵥ* G) i) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = 0 := by simp [hcol]

/-- **Matrix criterion for Galois LCD codes**: if `G` is a full-row-rank generator matrix of `C`,
then `C` is `σ`-Galois LCD if and only if the `κ × κ` twisted Gram matrix `G * (G.map σ)ᵀ` has
nonzero determinant. -/
theorem isGaloisLCD_iff_det_mul_transpose_map_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : K ≃+* K) {C : LinearCode K ι} {G : _root_.Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent K G.row) :
    IsGaloisLCD σ C ↔ (G * (G.map σ)ᵀ).det ≠ 0 := by
  rw [LinearCode.isGeneratorMatrix_def] at hG
  subst hG
  rw [isGaloisLCD_iff, det_ne_zero_iff_forall_mulVec_eq_zero]
  constructor
  · intro h v hv
    let b : κ → K := σ.symm ∘ v
    have hσb : σ ∘ b = v := by ext r; simp [b]
    rw [← hσb] at hv
    have hmem : b ᵥ* G ∈ σ.galoisDual G.generatedBy :=
      (vecMul_mem_galoisDual_iff σ G b).mpr hv
    have hb0 : b ᵥ* G = 0 := h (b ᵥ* G) (Matrix.mem_generatedBy_iff.mpr ⟨b, rfl⟩) hmem
    have hinv : b = 0 := (Matrix.vecMul_injective_iff.mpr hli) (by simpa using hb0)
    rw [← hσb, hinv]
    ext r
    simp
  · intro h x hx hxdual
    obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    have hmul : (G * (G.map σ)ᵀ) *ᵥ (σ ∘ b) = 0 :=
      (vecMul_mem_galoisDual_iff σ G b).mp hxdual
    have hσb0 : σ ∘ b = 0 := h (σ ∘ b) hmul
    have hb0 : b = 0 := by
      ext r
      exact σ.injective (by simpa using congrFun hσb0 r)
    simp [hb0]

/-- Sufficient Gram determinant criterion without a separate row-independence assumption: if `G`
generates `C` and `(G * (G.map σ)ᵀ).det ≠ 0`, then the rows of `G` are linearly independent and `C`
is `σ`-Galois LCD. -/
theorem linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : K ≃+* K) {C : LinearCode K ι}
    {G : _root_.Matrix κ ι K} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * (G.map σ)ᵀ).det ≠ 0) :
    LinearIndependent K G.row ∧ IsGaloisLCD σ C := by
  have hmul : ∀ v : κ → K, (G * (G.map σ)ᵀ) *ᵥ v = 0 → v = 0 :=
    (det_ne_zero_iff_forall_mulVec_eq_zero _).mp hdet
  have hli : LinearIndependent K G.row := by
    rw [← Matrix.vecMul_injective_iff, Function.Injective]
    intro b₁ b₂ hb
    have hsub : (b₁ - b₂) ᵥ* G = 0 := by
      rw [Matrix.sub_vecMul, hb, sub_self]
    have h0 : (G * (G.map σ)ᵀ) *ᵥ (σ ∘ (b₁ - b₂)) = 0 := by
      ext r
      rw [mulVec_mul_transpose_map_apply, hsub]
      simp
    have hσb := hmul (σ ∘ (b₁ - b₂)) h0
    ext r
    exact sub_eq_zero.mp (σ.injective (by simpa using congrFun hσb r))
  exact ⟨hli, (isGaloisLCD_iff_det_mul_transpose_map_ne_zero σ hG hli).mpr hdet⟩

/-- Sufficient Gram determinant criterion: if `G` generates `C` and `(G * (G.map σ)ᵀ).det ≠ 0`,
then `C` is `σ`-Galois LCD. -/
theorem isGaloisLCD_of_det_mul_transpose_map_ne_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : K ≃+* K) {C : LinearCode K ι}
    {G : _root_.Matrix κ ι K} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * (G.map σ)ᵀ).det ≠ 0) :
    IsGaloisLCD σ C :=
  (linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero σ hG hdet).2

end Field

section HermitianBridge

variable {K ι : Type*} [Field K] [Finite K] [Fintype ι] {q : ℕ}

/-- Over a finite field of cardinality `q ^ 2`, `IsHermitianLCD q hK C` coincides with
`IsGaloisLCD (FiniteField.qFrobeniusEquiv K q hK) C`. -/
theorem isHermitianLCD_iff_isGaloisLCD (hK : Nat.card K = q ^ 2) (C : Submodule K (ι → K)) :
    IsHermitianLCD q hK C ↔ IsGaloisLCD (FiniteField.qFrobeniusEquiv K q hK) C := by
  rw [isHermitianLCD_def, hermitianDual_def, isGaloisLCD_def]

/-- **Hermitian LCD criterion (generator matrix)**: for a full-row-rank generator matrix `G` of `C`,
`C` is Hermitian LCD if and only if `(G * (G.map (FiniteField.qFrobeniusEquiv K q hK))ᵀ).det ≠ 0`.
-/
theorem isHermitianLCD_iff_det_mul_transpose_map_ne_zero (hK : Nat.card K = q ^ 2)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode K ι} {G : _root_.Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent K G.row) :
    IsHermitianLCD q hK C ↔ (G * (G.map (FiniteField.qFrobeniusEquiv K q hK))ᵀ).det ≠ 0 := by
  rw [isHermitianLCD_iff_isGaloisLCD]
  exact isGaloisLCD_iff_det_mul_transpose_map_ne_zero _ hG hli

omit [Fintype ι] in
private lemma map_qFrobeniusEquiv {κ : Type*} (hK : Nat.card K = q ^ 2)
    (G : _root_.Matrix κ ι K) :
    G.map (FiniteField.qFrobeniusEquiv K q hK) = G.map (· ^ q) := by
  ext r i
  simp

/-- Entrywise power spelling of `Submodule.isHermitianLCD_iff_det_mul_transpose_map_ne_zero`. -/
theorem isHermitianLCD_iff_det_mul_transpose_pow_ne_zero (hK : Nat.card K = q ^ 2)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode K ι} {G : _root_.Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent K G.row) :
    IsHermitianLCD q hK C ↔ (G * (G.map (· ^ q))ᵀ).det ≠ 0 := by
  rw [isHermitianLCD_iff_det_mul_transpose_map_ne_zero hK hG hli, map_qFrobeniusEquiv]

/-- Sufficient Hermitian Gram determinant criterion: if `G` generates `C` and
`(G * (G.map (· ^ q))ᵀ).det ≠ 0`, then `G` has linearly independent rows and `C` is Hermitian
LCD. -/
theorem linearIndependent_and_isHermitianLCD_of_det_mul_transpose_pow_ne_zero
    (hK : Nat.card K = q ^ 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : LinearCode K ι} {G : _root_.Matrix κ ι K} (hG : C.IsGeneratorMatrix G)
    (hdet : (G * (G.map (· ^ q))ᵀ).det ≠ 0) :
    LinearIndependent K G.row ∧ IsHermitianLCD q hK C := by
  rw [← map_qFrobeniusEquiv hK G] at hdet
  simpa only [isHermitianLCD_iff_isGaloisLCD] using
    linearIndependent_and_isGaloisLCD_of_det_mul_transpose_map_ne_zero _ hG hdet

/-- Sufficient Hermitian Gram determinant criterion: if `G` generates `C` and
`(G * (G.map (· ^ q))ᵀ).det ≠ 0`, then `C` is Hermitian LCD. -/
theorem isHermitianLCD_of_det_mul_transpose_pow_ne_zero (hK : Nat.card K = q ^ 2)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode K ι} {G : _root_.Matrix κ ι K}
    (hG : C.IsGeneratorMatrix G) (hdet : (G * (G.map (· ^ q))ᵀ).det ≠ 0) :
    IsHermitianLCD q hK C :=
  (linearIndependent_and_isHermitianLCD_of_det_mul_transpose_pow_ne_zero hK hG hdet).2

end HermitianBridge

end Submodule

/-! ### Permutation and isometric monomial invariance of Galois and Hermitian LCD codes -/

namespace TauCeti.IsPermutationEquivalent

section PermutationInvariance

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]

private lemma galoisDual_map_funCongrLeft (σ : R ≃+* R) (C : Submodule R (ι → R)) (e : ι ≃ κ) :
    σ.galoisDual (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      (σ.galoisDual C).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  ext y
  rw [RingEquiv.mem_galoisDual, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨y ∘ e, (σ.mem_galoisDual C _).mpr fun x hx ↦ ?_, by ext j; simp⟩, ?_⟩
  · have hsum := hy (x ∘ e.symm) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [← e.sum_comp] at hsum
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hsum
  · rintro ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
    change ∑ j : κ, x (e.symm j) * σ (z (e.symm j)) = 0
    rw [e.symm.sum_comp (fun i ↦ x i * σ (z i))]
    exact (σ.mem_galoisDual C z).mp hz x hx

/-- Permutation equivalence preserves the `σ`-Galois LCD property for every ring automorphism
`σ`. -/
theorem isGaloisLCD_iff (σ : R ≃+* R)
    {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : TauCeti.IsPermutationEquivalent C D) :
    Submodule.IsGaloisLCD σ C ↔ Submodule.IsGaloisLCD σ D := by
  rw [TauCeti.isPermutationEquivalent_iff] at h
  obtain ⟨e, rfl⟩ := h
  rw [Submodule.isGaloisLCD_iff_inf_eq_bot, Submodule.isGaloisLCD_iff_inf_eq_bot,
    galoisDual_map_funCongrLeft,
    ← Submodule.map_inf (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))
      (LinearEquiv.funCongrLeft R R e.symm).injective]
  exact (Submodule.map_eq_bot_iff (e := LinearEquiv.funCongrLeft R R e.symm)).symm

/-- Permutation equivalence preserves the Hermitian LCD property over `𝔽_{q²}`. -/
theorem isHermitianLCD_iff {K : Type*} [Field K] [Finite K] {q : ℕ}
    (hK : Nat.card K = q ^ 2) {C : Submodule K (ι → K)} {D : Submodule K (κ → K)}
    (h : TauCeti.IsPermutationEquivalent C D) :
    Submodule.IsHermitianLCD q hK C ↔ Submodule.IsHermitianLCD q hK D := by
  rw [Submodule.isHermitianLCD_iff_isGaloisLCD, Submodule.isHermitianLCD_iff_isGaloisLCD]
  exact h.isGaloisLCD_iff (FiniteField.qFrobeniusEquiv K q hK)

end PermutationInvariance

end TauCeti.IsPermutationEquivalent

namespace CodingTheory

section MonomialInvariance

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

private theorem galoisDual_map_monomialEquiv_of_const
    (σ : K ≃+* K) (C : Submodule K (ι → K)) (u : ι → Kˣ) (e : ι ≃ κ) {c : K} (hc : c ≠ 0)
    (hu : ∀ i, (u i : K) * σ (u i : K) = c) :
    σ.galoisDual (C.map (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K))) =
      (σ.galoisDual C).map (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K)) := by
  ext y
  rw [RingEquiv.mem_galoisDual, Submodule.mem_map_equiv, RingEquiv.mem_galoisDual]
  constructor
  · intro hy x hx
    have h0 := hy (monomialEquiv u e x) (Submodule.mem_map_of_mem hx)
    have hsum : c * ∑ i, x i * σ ((monomialEquiv u e).symm y i) =
        ∑ j, (monomialEquiv u e x) j * σ (y j) := by
      rw [← Equiv.sum_comp e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [monomialEquiv_apply, monomialEquiv_symm_apply, Equiv.symm_apply_apply]
      calc c * (x i * σ (↑(u i)⁻¹ * y (e i)))
          = ((u i : K) * σ (u i : K)) * (x i * (σ ↑(u i)⁻¹ * σ (y (e i)))) := by
            rw [hu i, map_mul]
        _ = (u i : K) * x i * (σ (u i : K) * σ ↑(u i)⁻¹) * σ (y (e i)) := by ring
        _ = (u i : K) * x i * σ ((u i : K) * ↑(u i)⁻¹) * σ (y (e i)) := by rw [← map_mul]
        _ = (u i : K) * x i * σ (y (e i)) := by simp
    exact mul_left_cancel₀ hc (hsum.trans h0 |>.trans (mul_zero c).symm)
  · intro hy x' hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    have h0 := hy x hx
    rw [← Equiv.sum_comp e]
    calc ∑ i, (monomialEquiv u e x) (e i) * σ (y (e i))
        = ∑ i, ((u i : K) * σ (u i : K)) * (x i * σ ((monomialEquiv u e).symm y i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [monomialEquiv_apply, monomialEquiv_symm_apply, Equiv.symm_apply_apply, map_mul]
          have hmul : σ (u i : K) * σ ↑(u i)⁻¹ = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          calc (u i : K) * x i * σ (y (e i))
              = (u i : K) * (σ (u i : K) * σ ↑(u i)⁻¹) * x i * σ (y (e i)) := by
                rw [hmul, mul_one]
            _ = ((u i : K) * σ (u i : K)) * (x i * (σ ↑(u i)⁻¹ * σ (y (e i)))) := by ring
      _ = c * ∑ i, x i * σ ((monomialEquiv u e).symm y i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hu i]
      _ = 0 := by rw [h0, mul_zero]

/-- **Isometric monomial scaling preserves Galois LCD**: a monomial transformation `monomialEquiv
u e` satisfying `(u i : K) * σ (u i : K) = c` for a nonzero constant `c` preserves
`Submodule.IsGaloisLCD σ`. In particular, signed coordinate changes (`u i = ±1`) preserve Euclidean
LCD. -/
theorem isGaloisLCD_map_monomialEquiv_iff_of_const (σ : K ≃+* K)
    {C : Submodule K (ι → K)} (u : ι → Kˣ) (e : ι ≃ κ) {c : K} (hc : c ≠ 0)
    (hu : ∀ i, (u i : K) * σ (u i : K) = c) :
    Submodule.IsGaloisLCD σ (C.map (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K))) ↔
      Submodule.IsGaloisLCD σ C := by
  rw [Submodule.isGaloisLCD_iff_inf_eq_bot, Submodule.isGaloisLCD_iff_inf_eq_bot,
    galoisDual_map_monomialEquiv_of_const σ C u e hc hu,
    ← Submodule.map_inf (monomialEquiv u e : (ι → K) →ₗ[K] (κ → K))
      (monomialEquiv u e).injective]
  exact Submodule.map_eq_bot_iff (e := monomialEquiv u e)

end MonomialInvariance

end CodingTheory

/-! ### Twisted (Galois) reciprocal polynomials and `θ`-self-reciprocity -/

namespace Polynomial

section GaloisReciprocal

variable {F : Type*} [Field F]

/-- The *`θ`-Galois reciprocal polynomial* (or *`θ`-twisted reciprocal polynomial*) of `f : F[X]`
with respect to a field automorphism `θ : F ≃+* F`, defined by
`C (θ (f.coeff 0))⁻¹ * (f.map θ.toRingHom).reverse`. When `f.coeff 0 ≠ 0`, this is the unique monic
scalar multiple of `(f.map θ.toRingHom).reverse`. -/
@[expose]
noncomputable def galoisReciprocal (θ : F ≃+* F) (f : F[X]) : F[X] :=
  C (θ (f.coeff 0))⁻¹ * (f.map θ.toRingHom).reverse

/-- Defining equation for `Polynomial.galoisReciprocal`. -/
theorem galoisReciprocal_def (θ : F ≃+* F) (f : F[X]) :
    f.galoisReciprocal θ = C (θ (f.coeff 0))⁻¹ * (f.map θ.toRingHom).reverse :=
  rfl

private lemma reverse_map_ringEquiv (θ : F ≃+* F) (f : F[X]) :
    (f.map θ.toRingHom).reverse = f.reverse.map θ.toRingHom := by
  change reflect (f.map θ.toRingHom).natDegree (f.map θ.toRingHom) =
    (reflect f.natDegree f).map θ.toRingHom
  rw [natDegree_map_eq_of_injective θ.injective f, reflect_map]

private lemma C_mul_galoisReciprocal (θ : F ≃+* F) {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    C (θ (f.coeff 0)) * f.galoisReciprocal θ = (f.map θ.toRingHom).reverse := by
  have hθ0 : θ (f.coeff 0) ≠ 0 := mt θ.map_eq_zero_iff.mp hf0
  rw [galoisReciprocal_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hθ0, C_1, one_mul]

/-- The `θ`-Galois reciprocal of `0` is `0`. -/
@[simp]
theorem galoisReciprocal_zero (θ : F ≃+* F) :
    (0 : F[X]).galoisReciprocal θ = 0 := by
  simp [galoisReciprocal_def]

/-- The `θ`-Galois reciprocal of `1` is `1`. -/
@[simp]
theorem galoisReciprocal_one (θ : F ≃+* F) :
    (1 : F[X]).galoisReciprocal θ = 1 := by
  rw [galoisReciprocal_def, coeff_one, ite_eq_left rfl, map_one, inv_one, C_1, one_mul,
    Polynomial.map_one, ← C_1, reverse_C, C_1]

/-- For `j ≤ f.natDegree`, the `j`-th coefficient of `f.galoisReciprocal θ` equals
`(θ (f.coeff 0))⁻¹ * θ (f.coeff (f.natDegree - j))`. -/
theorem coeff_galoisReciprocal (θ : F ≃+* F) {f : F[X]} {j : ℕ} (hj : j ≤ f.natDegree) :
    (f.galoisReciprocal θ).coeff j = (θ (f.coeff 0))⁻¹ * θ (f.coeff (f.natDegree - j)) := by
  rw [galoisReciprocal_def, coeff_C_mul, reverse_map_ringEquiv, coeff_map, coeff_reverse,
    revAt_le hj]
  rfl

/-- For any polynomial `f` with nonzero constant term `f.coeff 0 ≠ 0`, `f.galoisReciprocal θ` has
the same `natDegree` as `f`. -/
theorem natDegree_galoisReciprocal (θ : F ≃+* F) {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    (f.galoisReciprocal θ).natDegree = f.natDegree := by
  have hinv : (θ (f.coeff 0))⁻¹ ≠ 0 := inv_ne_zero (mt θ.map_eq_zero_iff.mp hf0)
  rw [galoisReciprocal_def, natDegree_C_mul hinv, reverse_map_ringEquiv,
    natDegree_map_eq_of_injective θ.injective, reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr hf0), Nat.sub_zero]

/-- For any polynomial `f` with nonzero constant term `f.coeff 0 ≠ 0`, `f.galoisReciprocal θ` is
monic. -/
theorem monic_galoisReciprocal (θ : F ≃+* F) {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    (f.galoisReciprocal θ).Monic := by
  rw [Monic, leadingCoeff, natDegree_galoisReciprocal θ hf0, coeff_galoisReciprocal θ le_rfl,
    Nat.sub_self, inv_mul_cancel₀ (mt θ.map_eq_zero_iff.mp hf0)]

/-- Multiplicativity of `galoisReciprocal` on products of polynomials with nonzero constant
terms. -/
theorem galoisReciprocal_mul (θ : F ≃+* F) {f g : F[X]} (hf0 : f.coeff 0 ≠ 0)
    (hg0 : g.coeff 0 ≠ 0) :
    (f * g).galoisReciprocal θ = f.galoisReciprocal θ * g.galoisReciprocal θ := by
  have hfg0 : (f * g).coeff 0 ≠ 0 := by
    rw [mul_coeff_zero]
    exact mul_ne_zero hf0 hg0
  have hC_ne : (C (θ ((f * g).coeff 0)) : F[X]) ≠ 0 :=
    C_ne_zero.mpr (mt θ.map_eq_zero_iff.mp hfg0)
  refine mul_left_cancel₀ hC_ne ?_
  rw [C_mul_galoisReciprocal θ hfg0, mul_coeff_zero, map_mul, C_mul,
    show C (θ (f.coeff 0)) * C (θ (g.coeff 0)) * (f.galoisReciprocal θ * g.galoisReciprocal θ) =
      (C (θ (f.coeff 0)) * f.galoisReciprocal θ) * (C (θ (g.coeff 0)) * g.galoisReciprocal θ) by
      ring,
    C_mul_galoisReciprocal θ hf0, C_mul_galoisReciprocal θ hg0, Polynomial.map_mul,
    reverse_mul_of_domain]

/-- Multiplicativity of `galoisReciprocal` over finite products whose factors have nonzero constant
terms. -/
theorem galoisReciprocal_prod {ι : Type*} (θ : F ≃+* F) (s : Finset ι) (f : ι → F[X])
    (hf0 : ∀ i ∈ s, (f i).coeff 0 ≠ 0) :
    (∏ i ∈ s, f i).galoisReciprocal θ = ∏ i ∈ s, (f i).galoisReciprocal θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : (f a).coeff 0 ≠ 0 := hf0 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, (f i).coeff 0 ≠ 0 := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        simpa only [← coeff_zero_eq_eval_zero] using hs0 i hi
    rw [Finset.prod_insert ha, galoisReciprocal_mul θ ha0 hprod0, ih hs0, Finset.prod_insert ha]

/-- Multiplicativity of `galoisReciprocal` on natural powers of a polynomial with nonzero constant
term. -/
theorem galoisReciprocal_pow (θ : F ≃+* F) {f : F[X]} (hf0 : f.coeff 0 ≠ 0) (k : ℕ) :
    (f ^ k).galoisReciprocal θ = (f.galoisReciprocal θ) ^ k := by
  simpa only [Finset.prod_const, Finset.card_range] using
    galoisReciprocal_prod θ (Finset.range k) (fun _ ↦ f) (fun _ _ ↦ hf0)

/-- For `n ≠ 0`, `X ^ n - 1` is fixed by `galoisReciprocal θ`. -/
theorem galoisReciprocal_X_pow_sub_one (θ : F ≃+* F) {n : ℕ} [NeZero n] :
    (X ^ n - 1 : F[X]).galoisReciprocal θ = X ^ n - 1 := by
  have hc0 : (X ^ n - 1 : F[X]).coeff 0 = -1 := by
    simp [(NeZero.ne n).symm]
  have hmap : (X ^ n - 1 : F[X]).map θ.toRingHom = X ^ n - 1 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rw [galoisReciprocal_def, hc0, map_neg, map_one, inv_neg, inv_one, C_neg, C_1, hmap,
    TauCeti.reverse_X_pow_sub_one n, neg_one_mul, neg_neg]

/-- `X - 1` is fixed by `galoisReciprocal θ`. -/
theorem galoisReciprocal_X_sub_one (θ : F ≃+* F) :
    (X - 1 : F[X]).galoisReciprocal θ = X - 1 := by
  simpa only [pow_one] using galoisReciprocal_X_pow_sub_one θ (n := 1)

/-- If `f * g = X ^ n - 1` (`n ≠ 0`), then
`f.galoisReciprocal θ * g.galoisReciprocal θ = X ^ n - 1`. -/
theorem galoisReciprocal_mul_eq_X_pow_sub_one (θ : F ≃+* F) {n : ℕ} [NeZero n] {f g : F[X]}
    (hfg : f * g = X ^ n - 1) :
    f.galoisReciprocal θ * g.galoisReciprocal θ = X ^ n - 1 := by
  have hf0 : f.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using
      TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩
  have hg0 : g.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using
      TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one ⟨f, by rw [← hfg, mul_comm]⟩
  rw [← galoisReciprocal_mul θ hf0 hg0, hfg, galoisReciprocal_X_pow_sub_one θ]

/-- If `f ∣ X ^ n - 1` (`n ≠ 0`), then `f.galoisReciprocal θ ∣ X ^ n - 1`. -/
theorem galoisReciprocal_dvd_X_pow_sub_one (θ : F ≃+* F) {n : ℕ} [NeZero n] {f : F[X]}
    (hf : f ∣ X ^ n - 1) :
    f.galoisReciprocal θ ∣ X ^ n - 1 := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨g.galoisReciprocal θ, (galoisReciprocal_mul_eq_X_pow_sub_one θ hg.symm).symm⟩

/-- A polynomial `f : F[X]` is *`θ`-self-reciprocal* if it is monic, has nonzero constant term
`f.coeff 0 ≠ 0`, and equals its `θ`-Galois reciprocal `f.galoisReciprocal θ`. -/
@[expose]
def IsGaloisSelfReciprocal (θ : F ≃+* F) (f : F[X]) : Prop :=
  f.Monic ∧ f.coeff 0 ≠ 0 ∧ f.galoisReciprocal θ = f

/-- Unfolding equivalence for `Polynomial.IsGaloisSelfReciprocal`. -/
@[simp, grind =]
theorem isGaloisSelfReciprocal_iff {θ : F ≃+* F} {f : F[X]} :
    f.IsGaloisSelfReciprocal θ ↔ f.Monic ∧ f.coeff 0 ≠ 0 ∧ f.galoisReciprocal θ = f :=
  Iff.rfl

/-- The constant polynomial `1` is `θ`-self-reciprocal. -/
theorem isGaloisSelfReciprocal_one (θ : F ≃+* F) :
    (1 : F[X]).IsGaloisSelfReciprocal θ :=
  ⟨monic_one, by simp, galoisReciprocal_one θ⟩

/-- The product of two `θ`-self-reciprocal polynomials is `θ`-self-reciprocal. -/
theorem IsGaloisSelfReciprocal.mul {θ : F ≃+* F} {f g : F[X]} (hf : f.IsGaloisSelfReciprocal θ)
    (hg : g.IsGaloisSelfReciprocal θ) :
    (f * g).IsGaloisSelfReciprocal θ :=
  ⟨hf.1.mul hg.1, by rw [mul_coeff_zero]; exact mul_ne_zero hf.2.1 hg.2.1,
    by rw [galoisReciprocal_mul θ hf.2.1 hg.2.1, hf.2.2, hg.2.2]⟩

/-- Any finite product of `θ`-self-reciprocal polynomials is `θ`-self-reciprocal. -/
theorem isGaloisSelfReciprocal_prod {ι : Type*} (θ : F ≃+* F) (s : Finset ι) (f : ι → F[X])
    (hf : ∀ i ∈ s, (f i).IsGaloisSelfReciprocal θ) :
    (∏ i ∈ s, f i).IsGaloisSelfReciprocal θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using isGaloisSelfReciprocal_one θ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any natural power of a `θ`-self-reciprocal polynomial is `θ`-self-reciprocal. -/
theorem IsGaloisSelfReciprocal.pow {θ : F ≃+* F} {f : F[X]} (hf : f.IsGaloisSelfReciprocal θ)
    (k : ℕ) :
    (f ^ k).IsGaloisSelfReciprocal θ := by
  simpa only [Finset.prod_const, Finset.card_range] using
    isGaloisSelfReciprocal_prod θ (Finset.range k) (fun _ ↦ f) (fun _ _ ↦ hf)

/-- For `n ≠ 0`, `X ^ n - 1` is `θ`-self-reciprocal. -/
theorem isGaloisSelfReciprocal_X_pow_sub_one (θ : F ≃+* F) {n : ℕ} [NeZero n] :
    (X ^ n - 1 : F[X]).IsGaloisSelfReciprocal θ := by
  refine ⟨by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n), ?_,
    galoisReciprocal_X_pow_sub_one θ⟩
  simp [(NeZero.ne n).symm]

/-- `X - 1` is `θ`-self-reciprocal for every field automorphism `θ`. -/
theorem isGaloisSelfReciprocal_X_sub_one (θ : F ≃+* F) :
    (X - 1 : F[X]).IsGaloisSelfReciprocal θ := by
  simpa only [pow_one] using isGaloisSelfReciprocal_X_pow_sub_one θ (n := 1)

end GaloisReciprocal

end Polynomial

/-! ### Canonical generator-polynomial classification and Galois duality of cyclic codes -/

namespace InformationTheory

section GeneratorPolyClassification

variable {F : Type*} [Field F]

/-- Over a field `F`, the intersection of two generator-polynomial codes of length `n` is generated
by the least common multiple `EuclideanDomain.lcm g₁ g₂`. -/
theorem cyclicCodeOfGenPoly_inf [DecidableEq F] (n : ℕ) (g₁ g₂ : F[X]) :
    cyclicCodeOfGenPoly n g₁ ⊓ cyclicCodeOfGenPoly n g₂ =
      cyclicCodeOfGenPoly n (EuclideanDomain.lcm g₁ g₂) := by
  ext v
  rw [Submodule.mem_inf, mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ EuclideanDomain.lcm_dvd h₁ h₂, fun h ↦
    ⟨dvd_trans (EuclideanDomain.dvd_lcm_left g₁ g₂) h,
      dvd_trans (EuclideanDomain.dvd_lcm_right g₁ g₂) h⟩⟩

/-- Two monic divisors `g₁, g₂` of `X ^ n - 1` (`n ≠ 0`) generate the same length-`n` cyclic code if
and only if `g₁ = g₂`. -/
theorem cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd {n : ℕ} [NeZero n] {g₁ g₂ : F[X]}
    (hg₁m : g₁.Monic) (hg₁ : g₁ ∣ X ^ n - 1) (hg₂m : g₂.Monic) (hg₂ : g₂ ∣ X ^ n - 1) :
    cyclicCodeOfGenPoly n g₁ = cyclicCodeOfGenPoly n g₂ ↔ g₁ = g₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  let J₀ : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  have hmap := congrArg (Submodule.map (cyclicQuotLinearEquiv F n).toLinearMap) heq
  rw [map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv hg₁,
    map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv hg₂] at hmap
  have hdvd_of_le : ∀ {a b : F[X]}, b ∣ X ^ n - 1 →
      (Ideal.span ({Ideal.Quotient.mk J₀ a} : Set (F[X] ⧸ J₀))).restrictScalars F ≤
        (Ideal.span ({Ideal.Quotient.mk J₀ b} : Set (F[X] ⧸ J₀))).restrictScalars F →
      b ∣ a := by
    intro a b hb hle
    have hmem : Ideal.Quotient.mk J₀ a ∈ Ideal.span ({Ideal.Quotient.mk J₀ b} : Set (F[X] ⧸ J₀)) :=
      hle (Ideal.mem_span_singleton_self _)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr
    exact (dvd_sub_right (dvd_mul_right b q)).mp (dvd_trans hb hr)
  exact eq_of_monic_of_associated hg₁m hg₂m
    (associated_of_dvd_dvd (hdvd_of_le hg₁ hmap.ge) (hdvd_of_le hg₂ hmap.le))

/-- **Canonical generator polynomial of a cyclic code**: every cyclic linear code `C ≤ Fin n → F`
(`n ≠ 0`) over a field `F` admits a unique monic divisor `g ∣ X ^ n - 1` such that
`C = cyclicCodeOfGenPoly n g`. -/
theorem existsUnique_monic_dvd_cyclicCodeOfGenPoly {n : ℕ} [NeZero n] {C : LinearCode F (Fin n)}
    (hC : IsCyclicCode C) :
    ∃! g : F[X], g.Monic ∧ g ∣ X ^ n - 1 ∧ C = cyclicCodeOfGenPoly n g := by
  let J₀ : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  let e := cyclicQuotLinearEquiv F n
  let S : Submodule F (F[X] ⧸ J₀) := C.map e.toLinearMap
  let M : Submodule F F[X] := S.comap (Ideal.Quotient.mkₐ F J₀).toLinearMap
  have hX_mul : ∀ {f : F[X]}, f ∈ M → X * f ∈ M := by
    intro f hf
    rw [Submodule.mem_comap] at hf ⊢
    obtain ⟨v, hv, hv_eq⟩ := Submodule.mem_map.mp hf
    refine Submodule.mem_map.mpr ⟨cyclicShift F n v, hC v hv, ?_⟩
    change e (cyclicShift F n v) = Ideal.Quotient.mk J₀ (X * f)
    rw [cyclicQuotLinearEquiv_cyclicShift, map_mul]
    exact congrArg (Ideal.Quotient.mk J₀ X * ·) hv_eq
  have hpow_mul : ∀ (k : ℕ) {f : F[X]}, f ∈ M → X ^ k * f ∈ M := by
    intro k
    induction k with
    | zero => intro f hf; simpa only [pow_zero, one_mul] using hf
    | succ k ih => intro f hf; rw [pow_succ', mul_assoc]; exact hX_mul (ih hf)
  let J : Ideal F[X] :=
    { carrier := M.carrier
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      smul_mem' := fun p {f} hf ↦ by
        change p * f ∈ M
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => rw [add_mul]; exact M.add_mem ih₁ ih₂
        | monomial k a =>
          rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul]
          exact M.smul_mem a (hpow_mul k hf) }
  have hXn_mem : X ^ n - 1 ∈ J := by
    change Ideal.Quotient.mk J₀ (X ^ n - 1) ∈ S
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact S.zero_mem
  let g₀ : F[X] := Submodule.IsPrincipal.generator J
  have hspan₀ : Ideal.span ({g₀} : Set F[X]) = J := Submodule.IsPrincipal.span_singleton_generator J
  have hg₀_dvd : g₀ ∣ X ^ n - 1 := Ideal.mem_span_singleton.mp (hspan₀.symm ▸ hXn_mem)
  have hg₀_ne : g₀ ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg₀_dvd
  have hlc_ne : g₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg₀_ne
  let u : Fˣ := Units.mk0 g₀.leadingCoeff⁻¹ (inv_ne_zero hlc_ne)
  let g : F[X] := Polynomial.C (u : F) * g₀
  have hgm : g.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, Units.val_mk0, inv_mul_cancel₀ hlc_ne]
  have hassoc : Associated g₀ g := ⟨u.map (Polynomial.C : F →+* F[X]).toMonoidHom, mul_comm _ _⟩
  have hspan : Ideal.span ({g} : Set F[X]) = J :=
    (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm.trans hspan₀
  have hg_dvd : g ∣ X ^ n - 1 := Ideal.mem_span_singleton.mp (hspan.symm ▸ hXn_mem)
  have hC_eq : C = cyclicCodeOfGenPoly n g := by
    ext v
    have hv_iff : v ∈ C ↔ e v ∈ S :=
      ⟨fun hv ↦ Submodule.mem_map_of_mem hv, fun hmem ↦ by
        obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hmem
        exact e.injective hweq ▸ hw⟩
    rw [hv_iff, cyclicQuotLinearEquiv_apply]
    change Ideal.Quotient.mk J₀ (codewordToPoly v) ∈ S ↔ v ∈ cyclicCodeOfGenPoly n g
    rw [show (Ideal.Quotient.mk J₀ (codewordToPoly v) ∈ S) ↔ codewordToPoly v ∈ J from Iff.rfl,
      ← hspan, Ideal.mem_span_singleton, mem_cyclicCodeOfGenPoly]
  refine ⟨g, ⟨hgm, hg_dvd, hC_eq⟩, ?_⟩
  rintro g' ⟨hg'm, hg'd, hC_eq'⟩
  exact (cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd hg'm hg'd hgm hg_dvd).mp
    (hC_eq'.symm.trans hC_eq)

end GeneratorPolyClassification

section GeneratorPolyEquiv

/-- Canonical equivalence between monic divisors of `X ^ n - 1` in `F[X]` (`n ≠ 0`) and cyclic
linear codes in `Fin n → F`. -/
@[expose]
noncomputable def cyclicCodeGenPolyEquiv (F : Type*) [Field F] (n : ℕ) [NeZero n] :
    { g : F[X] // g.Monic ∧ g ∣ X ^ n - 1 } ≃ { C : LinearCode F (Fin n) // IsCyclicCode C } :=
  Equiv.ofBijective
    (fun g ↦ ⟨cyclicCodeOfGenPoly n g.val, isCyclicCode_cyclicCodeOfGenPoly g.property.2⟩)
    ⟨fun g₁ g₂ h ↦ Subtype.ext <|
        (cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd g₁.property.1 g₁.property.2 g₂.property.1
            g₂.property.2).mp
          (congrArg Subtype.val h),
      fun C ↦ by
        obtain ⟨g, ⟨hgm, hgd, hCeq⟩, -⟩ := existsUnique_monic_dvd_cyclicCodeOfGenPoly C.property
        exact ⟨⟨g, hgm, hgd⟩, Subtype.ext hCeq.symm⟩⟩

/-- Forward evaluation of `cyclicCodeGenPolyEquiv` on underlying linear codes. -/
@[simp, grind =]
theorem cyclicCodeGenPolyEquiv_apply_coe {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (g : { g : F[X] // g.Monic ∧ g ∣ X ^ n - 1 }) :
    ((cyclicCodeGenPolyEquiv F n g) : LinearCode F (Fin n)) = cyclicCodeOfGenPoly n g.val :=
  rfl

/-- Inverse evaluation of `cyclicCodeGenPolyEquiv`: the monic divisor assigned to a cyclic code `C`
generates `C`. -/
@[simp, grind =]
theorem cyclicCodeOfGenPoly_coe_cyclicCodeGenPolyEquiv_symm {F : Type*} [Field F] {n : ℕ}
    [NeZero n] (C : { C : LinearCode F (Fin n) // IsCyclicCode C }) :
    cyclicCodeOfGenPoly n ((cyclicCodeGenPolyEquiv F n).symm C).val = C.val := by
  simpa only [cyclicCodeGenPolyEquiv_apply_coe] using
    congrArg Subtype.val ((cyclicCodeGenPolyEquiv F n).apply_symm_apply C)

end GeneratorPolyEquiv

section GaloisCyclicDuality

/-- Over any commutative semiring `R`, the `σ`-Galois dual of a cyclic linear code of length `n` is
cyclic. -/
theorem isCyclicCode_galoisDual {R : Type*} [CommSemiring R] {n : ℕ} (σ : R ≃+* R)
    {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) :
    IsCyclicCode (σ.galoisDual C) := by
  have hmap : C.map (cyclicShift R n) = C := isCyclicCode_iff_map_eq.mp hC
  intro y hy
  rw [RingEquiv.mem_galoisDual] at hy ⊢
  intro x hx
  rw [← hmap, Submodule.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  simp only [cyclicShift_apply]
  exact (Equiv.sum_comp (cyclicShiftPerm n).symm (fun j ↦ u j * σ (y j))).trans (hy u hu)

section FieldDuality

variable {F : Type*} [Field F] {n : ℕ}

private lemma codewordToPoly_comp_ringEquiv (θ : F ≃+* F) (v : Fin n → F) :
    codewordToPoly (fun i ↦ θ (v i)) = (codewordToPoly v).map θ.toRingHom := by
  ext k
  rw [coeff_map]
  by_cases hk : k < n
  · have hidx : k = ((⟨k, hk⟩ : Fin n) : ℕ) := rfl
    rw [hidx, coeff_codewordToPoly, coeff_codewordToPoly]
    rfl
  · rw [coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk),
      coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk), map_zero]

private lemma mem_cyclicCodeOfGenPoly_map_iff (θ : F ≃+* F) (g : F[X]) (w : Fin n → F) :
    w ∈ cyclicCodeOfGenPoly n (g.map θ.toRingHom) ↔
      (fun i ↦ θ.symm (w i)) ∈ cyclicCodeOfGenPoly n g := by
  rw [mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly, codewordToPoly_comp_ringEquiv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := Polynomial.map_dvd θ.symm.toRingHom h
    rwa [Polynomial.map_map, θ.symm_toRingHom_comp_toRingHom, Polynomial.map_id] at hm
  · have hm := Polynomial.map_dvd θ.toRingHom h
    rwa [Polynomial.map_map, θ.toRingHom_comp_symm_toRingHom, Polynomial.map_id] at hm

variable [NeZero n]

/-- **Generator polynomial of the `θ.symm`-Galois dual**: over a field `F` (`n ≠ 0`), if
`h * g = X ^ n - 1`, then `θ.symm.galoisDual (cyclicCodeOfGenPoly n g)` equals
`cyclicCodeOfGenPoly n (h.galoisReciprocal θ)`. -/
theorem galoisDual_symm_cyclicCodeOfGenPoly_of_mul_eq (θ : F ≃+* F) {h g : F[X]}
    (hhg : h * g = X ^ n - 1) :
    θ.symm.galoisDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (h.galoisReciprocal θ) := by
  have heq_euc : θ.symm.galoisDual (cyclicCodeOfGenPoly n g) =
      Submodule.euclideanDual (cyclicCodeOfGenPoly n (g.map θ.toRingHom)) := by
    ext v
    rw [Submodule.mem_galoisDual_symm_iff_sesquilinearForm, Submodule.mem_euclideanDual]
    constructor
    · intro hv w hw
      have hc := (mem_cyclicCodeOfGenPoly_map_iff θ g w).mp hw
      have h0 := hv (fun i ↦ θ.symm (w i)) hc
      rw [RingHom.sesquilinearForm_apply] at h0
      simpa only [dotProduct, RingHom.coe_coe, RingEquiv.apply_symm_apply, mul_comm] using h0
    · intro hv c hc
      have hw : (fun i ↦ θ (c i)) ∈ cyclicCodeOfGenPoly n (g.map θ.toRingHom) := by
        rw [mem_cyclicCodeOfGenPoly_map_iff]
        simpa only [RingEquiv.symm_apply_apply] using hc
      have h0 := hv (fun i ↦ θ (c i)) hw
      rw [RingHom.sesquilinearForm_apply]
      simpa only [dotProduct, RingHom.coe_coe, mul_comm] using h0
  have hmap_mul : h.map θ.toRingHom * g.map θ.toRingHom = X ^ n - 1 := by
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using congrArg (Polynomial.map θ.toRingHom) hhg
  have hh0 : h.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using
      eval_zero_ne_zero_of_dvd_X_pow_sub_one ⟨g, hhg.symm⟩
  let u : Fˣ := Units.mk0 (θ (h.coeff 0))⁻¹ (inv_ne_zero (mt θ.map_eq_zero_iff.mp hh0))
  rw [heq_euc, euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmap_mul,
    Polynomial.galoisReciprocal_def]
  exact (cyclicCodeOfGenPoly_C_mul_unit n u (h.map θ.toRingHom).reverse).symm

/-- **Generator polynomial of the `θ`-Galois dual**: over a field `F` (`n ≠ 0`), if
`h * g = X ^ n - 1`, then `θ.galoisDual (cyclicCodeOfGenPoly n g)` equals
`cyclicCodeOfGenPoly n (h.galoisReciprocal θ.symm)`. -/
theorem galoisDual_cyclicCodeOfGenPoly_of_mul_eq (θ : F ≃+* F) {h g : F[X]}
    (hhg : h * g = X ^ n - 1) :
    θ.galoisDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (h.galoisReciprocal θ.symm) :=
  galoisDual_symm_cyclicCodeOfGenPoly_of_mul_eq θ.symm hhg

/-- **Relative-primality criterion for `θ.symm`-Galois LCD cyclic codes**: over a field `F`
(`n ≠ 0`), if `g * h = X ^ n - 1`, then `cyclicCodeOfGenPoly n g` is `θ.symm`-Galois LCD if and only
if `g` and `h.galoisReciprocal θ` are relatively prime in `F[X]`. -/
theorem isGaloisLCD_symm_cyclicCodeOfGenPoly_iff_isRelPrime (θ : F ≃+* F) {g h : F[X]}
    (hgh : g * h = X ^ n - 1) :
    (cyclicCodeOfGenPoly n g).IsGaloisLCD θ.symm ↔ IsRelPrime g (h.galoisReciprocal θ) := by
  classical
  have hhg : h * g = X ^ n - 1 := by rw [mul_comm, hgh]
  have hg_dvd : g ∣ X ^ n - 1 := ⟨h, hgh.symm⟩
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, hhg.symm⟩
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hh0_ne : h ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hh_c0 : h.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_one hh_dvd
  set h' : F[X] := h.galoisReciprocal θ
  have hh'm : h'.Monic := Polynomial.monic_galoisReciprocal θ hh_c0
  have hh'0 : h' ≠ 0 := hh'm.ne_zero
  have hh'_dvd : h' ∣ X ^ n - 1 := Polynomial.galoisReciprocal_dvd_X_pow_sub_one θ hh_dvd
  set L : F[X] := EuclideanDomain.lcm g h'
  set d : F[X] := EuclideanDomain.gcd g h'
  have hL_dvd : L ∣ X ^ n - 1 := EuclideanDomain.lcm_dvd hg_dvd hh'_dvd
  have hsum_gh : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul hg0 hh0_ne, hgh, ← C_1, natDegree_X_pow_sub_C]
  have hsum_gh' : g.natDegree + h'.natDegree = n := by
    rwa [Polynomial.natDegree_galoisReciprocal θ hh_c0]
  have hdL_eq : d * L = g * h' := EuclideanDomain.gcd_mul_lcm g h'
  have hdL_ne : d * L ≠ 0 := hdL_eq.symm ▸ mul_ne_zero hg0 hh'0
  have hd_ne : d ≠ 0 := left_ne_zero_of_mul hdL_ne
  have hL_ne : L ≠ 0 := right_ne_zero_of_mul hdL_ne
  have hdL_deg : d.natDegree + L.natDegree = n := by
    rw [← natDegree_mul hd_ne hL_ne, hdL_eq, natDegree_mul hg0 hh'0, hsum_gh']
  rw [Submodule.isGaloisLCD_iff_inf_eq_bot, galoisDual_symm_cyclicCodeOfGenPoly_of_mul_eq θ hhg,
    cyclicCodeOfGenPoly_inf, ← Submodule.finrank_eq_zero, finrank_cyclicCodeOfGenPoly hL_dvd]
  have hL_le : L.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hL_dvd
  have hiff_deg : n - L.natDegree = 0 ↔ d.natDegree = 0 := by omega
  rw [hiff_deg]
  constructor
  · intro hd0 p hpg hph'
    have hc0 : d.coeff 0 ≠ 0 := fun hc ↦ hd_ne ((Polynomial.eq_C_of_natDegree_eq_zero hd0).trans
      (by rw [hc, map_zero]))
    have hu : IsUnit d := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      exact (IsUnit.mk0 (d.coeff 0) hc0).map C
    exact isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hpg hph') hu
  · intro hrp
    exact Polynomial.natDegree_eq_zero_of_isUnit
      (hrp (EuclideanDomain.gcd_dvd_left g h') (EuclideanDomain.gcd_dvd_right g h'))

/-- **Relative-primality criterion for `θ`-Galois LCD cyclic codes**: over a field `F` (`n ≠ 0`), if
`g * h = X ^ n - 1`, then `cyclicCodeOfGenPoly n g` is `θ`-Galois LCD if and only if `g` and
`h.galoisReciprocal θ.symm` are relatively prime in `F[X]`. -/
theorem isGaloisLCD_cyclicCodeOfGenPoly_iff_isRelPrime (θ : F ≃+* F) {g h : F[X]}
    (hgh : g * h = X ^ n - 1) :
    (cyclicCodeOfGenPoly n g).IsGaloisLCD θ ↔ IsRelPrime g (h.galoisReciprocal θ.symm) :=
  isGaloisLCD_symm_cyclicCodeOfGenPoly_iff_isRelPrime θ.symm hgh

/-- **Generator-equality criterion for `θ.symm`-Galois self-dual cyclic codes**: over a field `F`
(`n ≠ 0`), for monic `g` with `g * h = X ^ n - 1`, `cyclicCodeOfGenPoly n g` is `θ.symm`-Galois
self-dual if and only if `g = h.galoisReciprocal θ`. -/
theorem isGaloisSelfDual_symm_cyclicCodeOfGenPoly_iff_eq (θ : F ≃+* F) {g h : F[X]}
    (hgm : g.Monic) (hgh : g * h = X ^ n - 1) :
    (cyclicCodeOfGenPoly n g).IsGaloisSelfDual θ.symm ↔ g = h.galoisReciprocal θ := by
  have hhg : h * g = X ^ n - 1 := by rw [mul_comm, hgh]
  have hg_dvd : g ∣ X ^ n - 1 := ⟨h, hgh.symm⟩
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, hhg.symm⟩
  have hh0 : h.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_one hh_dvd
  rw [Submodule.isGaloisSelfDual_def, galoisDual_symm_cyclicCodeOfGenPoly_of_mul_eq θ hhg,
    cyclicCodeOfGenPoly_eq_iff_eq_of_monic_dvd hgm hg_dvd
      (Polynomial.monic_galoisReciprocal θ hh0)
      (Polynomial.galoisReciprocal_dvd_X_pow_sub_one θ hh_dvd)]

/-- **Generator-equality criterion for `θ`-Galois self-dual cyclic codes**: over a field `F`
(`n ≠ 0`), for monic `g` with `g * h = X ^ n - 1`, `cyclicCodeOfGenPoly n g` is `θ`-Galois self-dual
if and only if `g = h.galoisReciprocal θ.symm`. -/
theorem isGaloisSelfDual_cyclicCodeOfGenPoly_iff_eq (θ : F ≃+* F) {g h : F[X]}
    (hgm : g.Monic) (hgh : g * h = X ^ n - 1) :
    (cyclicCodeOfGenPoly n g).IsGaloisSelfDual θ ↔ g = h.galoisReciprocal θ.symm :=
  isGaloisSelfDual_symm_cyclicCodeOfGenPoly_iff_eq θ.symm hgm hgh

end FieldDuality

end GaloisCyclicDuality

/-! ### Concrete finite-field and characteristic-`2` benchmark witnesses -/

section Witnesses

private lemma X_sub_one_mul_self_char_two {F : Type*} [Field F] [CharP F 2] :
    (X - 1 : F[X]) * (X - 1) = X ^ 2 - 1 := by
  have h2 : (2 : F[X]) = 0 := by
    rw [← Nat.cast_two]
    exact CharP.cast_eq_zero F[X] 2
  calc
    (X - 1 : F[X]) * (X - 1) = X ^ 2 - 1 - 2 * X + 2 := by ring
    _ = X ^ 2 - 1 := by rw [h2, zero_mul, sub_zero, add_zero]

/-- Over any field `F` of characteristic `2` and any field automorphism `θ : F ≃+* F` (including
arbitrary Frobenius powers over `𝔽_{2^m}`), the length-`2` cyclic code generated by `X - 1` is
`θ`-Galois self-dual. -/
theorem isGaloisSelfDual_genPoly_X_sub_one_char_two {F : Type*} [Field F] [CharP F 2]
    (θ : F ≃+* F) :
    (cyclicCodeOfGenPoly 2 (X - 1 : F[X])).IsGaloisSelfDual θ := by
  have hm : (X - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : F)
  exact (isGaloisSelfDual_cyclicCodeOfGenPoly_iff_eq θ hm X_sub_one_mul_self_char_two).mpr
    (Polynomial.galoisReciprocal_X_sub_one θ.symm).symm

/-- Positive Galois self-dual witness: at length `2` over `ZMod 2`, `cyclicCodeOfGenPoly 2 (X - 1)`
is Galois self-dual. -/
theorem isGaloisSelfDual_genPoly_X_sub_one_zmod_two_fin_two :
    (cyclicCodeOfGenPoly 2 (X - 1 : (ZMod 2)[X])).IsGaloisSelfDual (RingEquiv.refl (ZMod 2)) :=
  isGaloisSelfDual_genPoly_X_sub_one_char_two (RingEquiv.refl (ZMod 2))

/-- Negative Galois LCD witness: at length `2` over `ZMod 2`, `cyclicCodeOfGenPoly 2 (X - 1)` is not
Galois LCD because `X - 1` is not coprime to itself. -/
theorem not_isGaloisLCD_genPoly_X_sub_one_zmod_two_fin_two :
    ¬ (cyclicCodeOfGenPoly 2 (X - 1 : (ZMod 2)[X])).IsGaloisLCD (RingEquiv.refl (ZMod 2)) := by
  intro hLCD
  have hrp : IsRelPrime (X - 1 : (ZMod 2)[X]) (X - 1) := by
    have h := (isGaloisLCD_cyclicCodeOfGenPoly_iff_isRelPrime (RingEquiv.refl (ZMod 2))
      X_sub_one_mul_self_char_two).mp hLCD
    rwa [Polynomial.galoisReciprocal_X_sub_one] at h
  have hu : IsUnit (X - 1 : (ZMod 2)[X]) := hrp dvd_rfl dvd_rfl
  have hdeg0 : (X - 1 : (ZMod 2)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hdeg1 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_sub_C (1 : ZMod 2)
  omega

/-- Positive `IsGaloisSelfReciprocal` witness: the cyclotomic polynomial `X ^ 2 + X + 1` over
`ZMod 2` is self-reciprocal. -/
theorem isGaloisSelfReciprocal_cyclotomic_three_zmod_two :
    (X ^ 2 + X + 1 : (ZMod 2)[X]).IsGaloisSelfReciprocal (RingEquiv.refl (ZMod 2)) := by
  have hmul : (X - 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 3 - 1 := by ring
  have hmon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
    have h1 : (X ^ 2 : (ZMod 2)[X]).Monic := monic_X_pow 2
    have hdeg : (X + 1 : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
      have hd1 : (X + 1 : (ZMod 2)[X]).degree = 1 := by
        simpa only [C_1] using degree_X_add_C (1 : ZMod 2)
      rw [hd1, degree_X_pow]
      decide
    simpa only [add_assoc] using h1.add_of_left hdeg
  have hc0 : (X ^ 2 + X + 1 : (ZMod 2)[X]).coeff 0 ≠ 0 := by simp
  have hrec := Polynomial.galoisReciprocal_mul_eq_X_pow_sub_one (RingEquiv.refl (ZMod 2)) hmul
  rw [Polynomial.galoisReciprocal_X_sub_one, ← hmul] at hrec
  have hX1_ne : (X - 1 : (ZMod 2)[X]) ≠ 0 :=
    (by simpa only [C_1] using monic_X_sub_C (1 : ZMod 2) : (X - 1 : (ZMod 2)[X]).Monic).ne_zero
  exact ⟨hmon, hc0, mul_left_cancel₀ hX1_ne hrec⟩

/-- Negative `IsGaloisSelfReciprocal` witness: the monic monomial `X : (ZMod 2)[X]` has zero
constant term and is therefore not self-reciprocal. -/
theorem not_isGaloisSelfReciprocal_X_zmod_two :
    ¬ (X : (ZMod 2)[X]).IsGaloisSelfReciprocal (RingEquiv.refl (ZMod 2)) := by
  simp

/-- Positive Galois LCD witness: at length `3` over `ZMod 2`, the single-parity-check cyclic code
`cyclicCodeOfGenPoly 3 (X - 1)` is Galois LCD. -/
theorem isGaloisLCD_genPoly_X_sub_one_zmod_two_fin_three :
    (cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X])).IsGaloisLCD (RingEquiv.refl (ZMod 2)) := by
  have hmul : (X - 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 3 - 1 := by ring
  rw [isGaloisLCD_cyclicCodeOfGenPoly_iff_isRelPrime (RingEquiv.refl (ZMod 2)) hmul]
  change IsRelPrime (X - 1 : (ZMod 2)[X])
    ((X ^ 2 + X + 1 : (ZMod 2)[X]).galoisReciprocal (RingEquiv.refl (ZMod 2)))
  rw [isGaloisSelfReciprocal_cyclotomic_three_zmod_two.2.2]
  intro p hp1 hp2
  have hX1_mon : (X - 1 : (ZMod 2)[X]).Monic := by
    simpa only [C_1] using monic_X_sub_C (1 : ZMod 2)
  have hX1_deg : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa only [C_1] using natDegree_X_sub_C (1 : ZMod 2)
  have hp_ne : p ≠ 0 := fun h0 ↦ hX1_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hp1))
  have hp_le : p.natDegree ≤ 1 := hX1_deg ▸ Polynomial.natDegree_le_of_dvd hp1 hX1_mon.ne_zero
  rcases Nat.eq_zero_or_pos p.natDegree with hp0 | hp_pos
  · have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp_ne ((Polynomial.eq_C_of_natDegree_eq_zero hp0).trans
      (by rw [hc, map_zero]))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]
    exact (IsUnit.mk0 (p.coeff 0) hc0).map C
  · have hp_deg1 : p.natDegree = 1 := by omega
    obtain ⟨q, hq⟩ := hp1
    have hq_ne : q ≠ 0 := fun h0 ↦ hX1_mon.ne_zero (by simpa [h0] using hq)
    have hq_deg0 : q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hX1_deg, Polynomial.natDegree_mul hp_ne hq_ne, hp_deg1] at hd
      omega
    have hqc0 : q.coeff 0 ≠ 0 := fun hc ↦
      hq_ne ((Polynomial.eq_C_of_natDegree_eq_zero hq_deg0).trans (by rw [hc, map_zero]))
    have hX1_dvd_p : (X - 1 : (ZMod 2)[X]) ∣ p :=
      ⟨C (q.coeff 0)⁻¹, by
        calc
          p = p * (C (q.coeff 0) * C (q.coeff 0)⁻¹) := by
            rw [← C_mul, mul_inv_cancel₀ hqc0, C_1, mul_one]
          _ = (p * q) * C (q.coeff 0)⁻¹ := by
            rw [← mul_assoc, ← Polynomial.eq_C_of_natDegree_eq_zero hq_deg0]
          _ = (X - 1) * C (q.coeff 0)⁻¹ := by rw [← hq]⟩
    have hX1_dvd_cyc : (X - 1 : (ZMod 2)[X]) ∣ (X ^ 2 + X + 1) := dvd_trans hX1_dvd_p hp2
    rw [← C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, C_1] at hX1_dvd_cyc
    simp only [eval_add, eval_pow, eval_X, eval_one] at hX1_dvd_cyc
    exact absurd hX1_dvd_cyc (by decide)

/-- Negative Galois self-dual witness: at odd length `3` over `ZMod 2`,
`cyclicCodeOfGenPoly 3 (X - 1)` is not Galois self-dual. -/
theorem not_isGaloisSelfDual_genPoly_X_sub_one_zmod_two_fin_three :
    ¬ (cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X])).IsGaloisSelfDual (RingEquiv.refl (ZMod 2)) := by
  intro hSD
  have hev := hSD.even_card
  rw [Fintype.card_fin] at hev
  revert hev
  decide

private lemma galoisReciprocal_X_sub_C {F : Type*} [Field F] (σ : F ≃+* F) {a : F} (ha : a ≠ 0) :
    (X - C a : F[X]).galoisReciprocal σ = X - C (σ a)⁻¹ := by
  have hc0 : (X - C a : F[X]).coeff 0 ≠ 0 := by
    rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_ne_zero]
    exact ha
  have hdeg : (X - C a : F[X]).natDegree = 1 := natDegree_X_sub_C a
  have hdeg_rec : ((X - C a : F[X]).galoisReciprocal σ).natDegree = 1 :=
    (Polynomial.natDegree_galoisReciprocal σ hc0).trans hdeg
  have hmon_rec : ((X - C a : F[X]).galoisReciprocal σ).Monic :=
    Polynomial.monic_galoisReciprocal σ hc0
  ext k
  rcases k with _ | _ | k
  · rw [Polynomial.coeff_galoisReciprocal σ (by omega), hdeg, Nat.sub_zero,
      show (X - C a : F[X]).coeff 1 = 1 by rw [← hdeg]; exact (monic_X_sub_C a).leadingCoeff,
      show (X - C a : F[X]).coeff 0 = -a by rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub],
      map_one, mul_one, map_neg, inv_neg, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
  · rw [show ((X - C a : F[X]).galoisReciprocal σ).coeff 1 = 1 by
        rw [← hdeg_rec]; exact hmon_rec.leadingCoeff,
      show (X - C (σ a)⁻¹ : F[X]).coeff 1 = 1 by
        rw [← natDegree_X_sub_C (σ a)⁻¹]; exact (monic_X_sub_C (σ a)⁻¹).leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_C]; omega)]

private lemma isRelPrime_X_sub_C_of_eval_ne_zero {F : Type*} [Field F] {a : F} {h : F[X]}
    (heval : h.eval a ≠ 0) :
    IsRelPrime (X - C a) h := by
  intro p hp1 hp2
  have hmon : (X - C a : F[X]).Monic := monic_X_sub_C a
  have hdeg1 : (X - C a : F[X]).natDegree = 1 := natDegree_X_sub_C a
  have hp_ne : p ≠ 0 := fun h0 ↦ hmon.ne_zero (zero_dvd_iff.mp (h0 ▸ hp1))
  have hp_le : p.natDegree ≤ 1 := hdeg1 ▸ Polynomial.natDegree_le_of_dvd hp1 hmon.ne_zero
  rcases Nat.eq_zero_or_pos p.natDegree with hp0 | hp_pos
  · have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp_ne ((Polynomial.eq_C_of_natDegree_eq_zero hp0).trans
      (by rw [hc, map_zero]))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]
    exact (IsUnit.mk0 (p.coeff 0) hc0).map C
  · have hp_deg1 : p.natDegree = 1 := by omega
    obtain ⟨q, hq⟩ := hp1
    have hq_ne : q ≠ 0 := fun h0 ↦ hmon.ne_zero (by simpa [h0] using hq)
    have hq_deg0 : q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hdeg1, Polynomial.natDegree_mul hp_ne hq_ne, hp_deg1] at hd
      omega
    have hqc0 : q.coeff 0 ≠ 0 := fun hc ↦
      hq_ne ((Polynomial.eq_C_of_natDegree_eq_zero hq_deg0).trans (by rw [hc, map_zero]))
    have hdvd_p : (X - C a : F[X]) ∣ p :=
      ⟨C (q.coeff 0)⁻¹, by
        calc
          p = p * (C (q.coeff 0) * C (q.coeff 0)⁻¹) := by
            rw [← C_mul, mul_inv_cancel₀ hqc0, C_1, mul_one]
          _ = (p * q) * C (q.coeff 0)⁻¹ := by
            rw [← mul_assoc, ← Polynomial.eq_C_of_natDegree_eq_zero hq_deg0]
          _ = (X - C a) * C (q.coeff 0)⁻¹ := by rw [← hq]⟩
    have hdvd_h : (X - C a : F[X]) ∣ h := dvd_trans hdvd_p hp2
    exact absurd (Polynomial.dvd_iff_isRoot.mp hdvd_h) heval

/-- **Frobenius Galois LCD versus Euclidean LCD separation**: over any perfect field `F` of
characteristic `2` and any element `ω : F` satisfying `ω ^ 2 + ω + 1 = 0`, the length-`3` cyclic
code generated by `X - C ω` is `frobeniusEquiv F 2`-Galois LCD yet is *not* Euclidean LCD. -/
theorem isGaloisLCD_frobenius_not_isLCD_of_sq_add_self_add_one {F : Type*} [Field F] [CharP F 2]
    [PerfectRing F 2] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (cyclicCodeOfGenPoly 3 (X - C ω : F[X])).IsGaloisLCD (frobeniusEquiv F 2) ∧
      ¬ (cyclicCodeOfGenPoly 3 (X - C ω : F[X])).IsLCD := by
  have h2F : (2 : F) = 0 := by
    rw [← Nat.cast_two]
    exact CharP.cast_eq_zero F 2
  have hω_ne0 : ω ≠ 0 := by
    rintro rfl
    norm_num at hω
  have hω_ne1 : ω ≠ 1 := by
    rintro rfl
    have h10 : (1 : F) = 0 := by linear_combination hω - h2F
    exact one_ne_zero h10
  have hω3 : ω ^ 3 = 1 := by
    have hsub : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    rw [hω, mul_zero] at hsub
    exact sub_eq_zero.mp hsub
  have hω2_ne0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne0
  have hω2_inv : (ω ^ 2)⁻¹ = ω :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hω3])
  have hω_inv : ω⁻¹ = ω ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hω3])
  set g : F[X] := X - C ω
  set h : F[X] := (X - 1 : F[X]) * (X - C (ω ^ 2))
  have hgh : g * h = X ^ 3 - 1 := by
    have hsum3 : ω ^ 3 + ω ^ 2 + ω = 0 := by
      rw [hω3]
      linear_combination hω
    calc
      g * h = X ^ 3 - C (ω ^ 2 + ω + 1) * X ^ 2 + C (ω ^ 3 + ω ^ 2 + ω) * X - C (ω ^ 3) := by
        dsimp only [g, h]
        simp only [map_add, map_pow, map_one]
        ring
      _ = X ^ 3 - 1 := by
        rw [hω, hsum3, hω3, map_zero, map_one]
        ring
  have hc0_X1 : (X - 1 : F[X]).coeff 0 ≠ 0 := by
    rw [coeff_sub, coeff_X_zero, coeff_one, ite_eq_left rfl, zero_sub, neg_ne_zero]
    exact one_ne_zero
  have hc0_ω2 : (X - C (ω ^ 2) : F[X]).coeff 0 ≠ 0 := by
    rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_ne_zero]
    exact hω2_ne0
  constructor
  · set θ : F ≃+* F := frobeniusEquiv F 2
    have hθ_ω2 : θ (ω ^ 2) = ω := by
      change (ω ^ 2) ^ 2 = ω
      calc
        (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
        _ = ω := by rw [hω3, one_mul]
    have hθsymm_ω2 : θ.symm (ω ^ 2) = ω := by
      have hθ_ω : θ ω = ω ^ 2 := rfl
      exact θ.injective (by rw [θ.apply_symm_apply, hθ_ω])
    have hrec_θ : h.galoisReciprocal θ.symm = h := by
      rw [Polynomial.galoisReciprocal_mul θ.symm hc0_X1 hc0_ω2,
        Polynomial.galoisReciprocal_X_sub_one, galoisReciprocal_X_sub_C θ.symm hω2_ne0,
        hθsymm_ω2, hω_inv]
    rw [isGaloisLCD_cyclicCodeOfGenPoly_iff_isRelPrime θ hgh, hrec_θ]
    refine isRelPrime_X_sub_C_of_eval_ne_zero ?_
    simp only [h, eval_mul, eval_sub, eval_X, eval_one, eval_C]
    refine mul_ne_zero (sub_ne_zero.mpr hω_ne1) (sub_ne_zero.mpr fun heq ↦ ?_)
    have h10 : (1 : F) = 0 := by linear_combination hω + heq - ω * h2F
    exact one_ne_zero h10
  · rw [← Submodule.isGaloisLCD_refl_iff,
      isGaloisLCD_cyclicCodeOfGenPoly_iff_isRelPrime (RingEquiv.refl F) hgh]
    have hrec_id : h.galoisReciprocal (RingEquiv.refl F).symm = (X - 1) * g := by
      rw [Polynomial.galoisReciprocal_mul _ hc0_X1 hc0_ω2,
        Polynomial.galoisReciprocal_X_sub_one, galoisReciprocal_X_sub_C _ hω2_ne0]
      simp only [RingEquiv.symm_refl, RingEquiv.refl_apply, hω2_inv, g]
    rw [hrec_id]
    intro hrp
    have hu : IsUnit g := hrp dvd_rfl (dvd_mul_left g (X - 1))
    have hdeg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg1 : g.natDegree = 1 := natDegree_X_sub_C ω
    omega

/-- Concrete `𝔽₄` witness (`GaloisField 2 2`): there exists `ω : GaloisField 2 2` with
`ω ^ 2 + ω + 1 = 0` such that the length-`3` cyclic code generated by `X - C ω` is
`frobeniusEquiv (GaloisField 2 2) 2`-Galois LCD yet is *not* Euclidean LCD. -/
theorem exists_isGaloisLCD_frobenius_not_isLCD_galoisField :
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 ∧
      (cyclicCodeOfGenPoly 3 (X - C ω)).IsGaloisLCD (frobeniusEquiv (GaloisField 2 2) 2) ∧
      ¬ (cyclicCodeOfGenPoly 3 (X - C ω)).IsLCD := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    have hle : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, hcard]
    omega
  obtain ⟨ω, -, hω_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω_not
  obtain ⟨hω0, hω1⟩ := hω_not
  have hω3 : ω ^ 3 = 1 := by
    have hp := FiniteField.pow_card_sub_one_eq_one ω hω0
    rwa [hcard] at hp
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc
      (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  have hω_eq : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  exact ⟨ω, hω_eq, isGaloisLCD_frobenius_not_isLCD_of_sq_add_self_add_one hω_eq⟩

end Witnesses

end InformationTheory
