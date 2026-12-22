module

public import PaperLib.InformationTheory.Coding.QuasiTwisted.Quotient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Polynomial.Factors

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-!
# Chinese Remainder Theorem and Constituent Decomposition for Quasi-Twisted Codes

Chinese Remainder Theorem (CRT) constituent decomposition over fields and commutative rings for
quasi-twisted linear codes of length `m * ℓ` and index `ℓ`, proved under standard Lean axioms and
extending `PaperLib.InformationTheory.Coding.QuasiTwisted.Quotient`:

1. Separability, squarefreeness, and canonical factorization of `X ^ m - C a` over a field `F`
   with `(m : F) ≠ 0` and `a ≠ 0` into pairwise distinct monic irreducible polynomials.
2. Quotient field structure for irreducible factors, the CRT algebra isomorphism
   `InformationTheory.polyQuotCRTEquiv`, orthogonal CRT idempotents
   `InformationTheory.crtIdempotent`, module product isomorphisms
   `InformationTheory.qtCRTModLinearEquiv` and `InformationTheory.qtCRTLinearEquiv`, and
   root-evaluation embeddings `InformationTheory.polyQuotEvalAlgHom` and
   `InformationTheory.polyQuotEquivAdjoin` onto `F⟮α⟯`.
3. Constituent submodules `InformationTheory.qtConstituent`, generator-span preservation, CRT
   product-image identifications, lattice characterizations, constituent product equivalences, and
   exact dimension decomposition `dim_F C = ∑ i, (f i).natDegree * dim_{F_i} M_i`.
4. Constituent-wise linear complementary pair (LCP) and linear complementary dual (LCD) criteria,
   including the field-constituent disjointness and dimension-sum characterization.
5. Concrete example over `ZMod 2` at `m = 3` and index `ℓ = 2` via
   `X ^ 3 - C 1 = (X - 1) * (X ^ 2 + X + 1)`, exhibiting constituents of `ZMod 2`-dimensions `1`
   and `2`, a complementary pair, and a sharpness pair complementary at one constituent only.

## Main declarations

* `InformationTheory.squarefree_X_pow_sub_C`,
  `InformationTheory.pairwise_isCoprime_of_monic_irreducible`,
  `InformationTheory.prod_factors_eq_of_monic_of_squarefree`,
  `InformationTheory.exists_monic_irreducible_prod_eq_of_monic_of_squarefree`,
  `InformationTheory.exists_monic_irreducible_prod_eq_X_pow_sub_C`,
  `InformationTheory.dvd_of_prod_eq`.
* `InformationTheory.isMaximal_span_singleton_of_irreducible`,
  `InformationTheory.isField_quotient_span_of_irreducible`,
  `InformationTheory.finiteDimensional_quotient_span_of_irreducible`,
  `InformationTheory.polyQuotCRTEquiv`, `InformationTheory.crtIdempotent`,
  `InformationTheory.qtCRTModLinearEquiv`, `InformationTheory.qtCRTLinearEquiv`,
  `InformationTheory.polyQuotEvalAlgHom`, `InformationTheory.polyQuotEquivAdjoin`.
* `InformationTheory.qtConstituent`, `InformationTheory.qtConstituent_span`,
  `InformationTheory.qtConstituent_span_singleton_mk`,
  `InformationTheory.qtConstituent_span_range_mk`, `InformationTheory.map_qtCRTModLinearEquiv`,
  `InformationTheory.map_qtCRTLinearEquiv`, `InformationTheory.qtSubmoduleEquivPiConstituent`,
  `InformationTheory.qtCodeEquivPiConstituent`,
  `InformationTheory.finrank_qtCodeOfSubmodule_eq_sum_constituent`,
  `InformationTheory.finrank_qtCodeOfSubmodule_eq_sum_natDegree_mul`.
* `InformationTheory.isCompl_iff_forall_qtConstituent`,
  `InformationTheory.isCompl_qtCodeOfSubmodule_iff_forall_qtConstituent`,
  `InformationTheory.isCompl_isQuasiTwistedCode_iff_forall_qtConstituent`,
  `InformationTheory.isLCD_qtCodeOfSubmodule_iff_forall_qtConstituent`,
  `InformationTheory.isCompl_constituent_iff_disjoint_and_finrank_add`,
  `InformationTheory.isCompl_qtCodeOfSubmodule_iff_forall_disjoint_and_finrank_add`.
* `InformationTheory.binaryCRTFactors`, `InformationTheory.binaryCRTSubmodule`,
  `InformationTheory.binaryCRTCode`, `InformationTheory.binaryCRTCompSubmodule`,
  `InformationTheory.binaryCRTBadSubmodule`, `InformationTheory.isCompl_binaryCRTCode`,
  `InformationTheory.not_isCompl_binaryCRTCode_bad`.

## References

* Kanat Abdukhalikov, Duy Ho, San Ling, Gyanendra K. Verma, *Linear Complementary Pairs of
  Quasi-Cyclic and Quasi-Twisted Codes*, arXiv:2504.15231 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Polynomial TauCeti

namespace InformationTheory

/-! ### Separability, squarefreeness, and irreducible factorization -/

section Factorization

/-- Over a field `F`, if `(m : F) ≠ 0` and `a ≠ 0`, then `X ^ m - C a` is squarefree. -/
theorem squarefree_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} {a : F}
    (hm : (m : F) ≠ 0) (ha : a ≠ 0) : Squarefree (X ^ m - C a) :=
  (separable_X_pow_sub_C a hm ha).squarefree

/-- Pairwise distinct monic irreducible polynomials over a field `F` are pairwise coprime. -/
theorem pairwise_isCoprime_of_monic_irreducible {F ι : Type*} [Field F] {f : ι → F[X]}
    (hinj : Function.Injective f) (hmonic : ∀ i, (f i).Monic)
    (hirred : ∀ i, Irreducible (f i)) :
    Pairwise (Function.onFun IsCoprime f) := fun i j hij ↦
  (hirred i).coprime_iff_not_dvd.mpr fun hdvd ↦
    hij (hinj (eq_of_monic_of_associated (hmonic i) (hmonic j)
      ((hirred i).associated_of_dvd (hirred j) hdvd)))

/-- A monic squarefree polynomial over a field `F` equals the product of its distinct monic
irreducible factors. -/
theorem prod_factors_eq_of_monic_of_squarefree {F : Type*} [Field F] {P : F[X]}
    (hP_monic : P.Monic) (hP_sq : Squarefree P) [Fintype P.Factors] :
    ∏ p : P.Factors, (p : F[X]) = P :=
  eq_of_monic_of_associated (monic_prod_of_monic _ _ fun p _ ↦ p.monic) hP_monic
    (Polynomial.Factors.associated_prod hP_sq)

/-- Every monic squarefree polynomial `P` over a field `F` factors as a product of `s` pairwise
distinct, pairwise coprime monic irreducible polynomials. -/
theorem exists_monic_irreducible_prod_eq_of_monic_of_squarefree {F : Type*} [Field F] {P : F[X]}
    (hP_monic : P.Monic) (hP_sq : Squarefree P) :
    ∃ (s : ℕ) (f : Fin s → F[X]),
      Function.Injective f ∧ (∀ i, (f i).Monic) ∧ (∀ i, Irreducible (f i)) ∧
        Pairwise (Function.onFun IsCoprime f) ∧ ∏ i, f i = P := by
  classical
  have _ : Finite P.Factors := Polynomial.Factors.finite hP_sq.ne_zero
  let _ : Fintype P.Factors := Fintype.ofFinite P.Factors
  let s : ℕ := Fintype.card P.Factors
  let e : Fin s ≃ P.Factors := (Fintype.equivFin P.Factors).symm
  let f : Fin s → F[X] := fun i ↦ (e i : F[X])
  have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
  exact ⟨s, f, hinj, fun i ↦ (e i).monic, fun i ↦ (e i).irreducible,
    pairwise_isCoprime_of_monic_irreducible hinj (fun i ↦ (e i).monic) (fun i ↦ (e i).irreducible),
    (Fintype.prod_equiv e f (fun p : P.Factors ↦ (p : F[X])) fun _ ↦ rfl).trans
      (prod_factors_eq_of_monic_of_squarefree hP_monic hP_sq)⟩

/-- Over a field `F` with `(m : F) ≠ 0` and `a ≠ 0`, `X ^ m - C a` factors into `s > 0` pairwise
distinct, pairwise coprime monic irreducible polynomials. -/
theorem exists_monic_irreducible_prod_eq_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} {a : F}
    (hm : (m : F) ≠ 0) (ha : a ≠ 0) :
    ∃ (s : ℕ) (f : Fin s → F[X]),
      0 < s ∧ Function.Injective f ∧ (∀ i, (f i).Monic) ∧ (∀ i, Irreducible (f i)) ∧
        Pairwise (Function.onFun IsCoprime f) ∧ ∏ i, f i = X ^ m - C a := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨s, f, hinj, hmon, hirr, hcop, hprod⟩ :=
    exists_monic_irreducible_prod_eq_of_monic_of_squarefree (monic_X_pow_sub_C a hm0)
      (squarefree_X_pow_sub_C hm ha)
  refine ⟨s, f, Nat.pos_of_ne_zero fun hs0 ↦ ?_, hinj, hmon, hirr, hcop, hprod⟩
  subst hs0
  have hdeg := congrArg natDegree (show (1 : F[X]) = X ^ m - C a by simpa using hprod)
  rw [natDegree_one, natDegree_X_pow_sub_C] at hdeg; exact hm0 hdeg.symm

end Factorization

/-! ### Quotient field factors, CRT algebra isomorphism, and root embeddings -/

section CRTAlgebra

/-- Over a field `F`, the ideal generated by an irreducible polynomial `p` is maximal. -/
theorem isMaximal_span_singleton_of_irreducible {F : Type*} [Field F] {p : F[X]}
    (hp : Irreducible p) : (Ideal.span ({p} : Set F[X])).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible hp

/-- Over a field `F`, `F[X] ⧸ Ideal.span {p}` for irreducible `p` is a field. -/
theorem isField_quotient_span_of_irreducible {F : Type*} [Field F] {p : F[X]}
    (hp : Irreducible p) : IsField (F[X] ⧸ Ideal.span ({p} : Set F[X])) :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
    (isMaximal_span_singleton_of_irreducible hp)

/-- Over a field `F`, `F[X] ⧸ Ideal.span {p}` for irreducible `p` is finite-dimensional. -/
theorem finiteDimensional_quotient_span_of_irreducible {F : Type*} [Field F] {p : F[X]}
    (hp : Irreducible p) : FiniteDimensional F (F[X] ⧸ Ideal.span ({p} : Set F[X])) := by
  refine Module.finite_of_finrank_pos (R := F) ?_
  rw [finrank_quotient_span_eq_natDegree]; exact hp.natDegree_pos

/-- Each factor `f i` in a finite product `∏ i, f i = P` divides `P`. -/
theorem dvd_of_prod_eq {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_prod : ∏ i, f i = P) (i : ι) : f i ∣ P :=
  hf_prod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)

/-- Chinese Remainder Theorem `R`-algebra isomorphism
`(R[X] ⧸ Ideal.span {P}) ≃ₐ[R] ((i : ι) → R[X] ⧸ Ideal.span {f i})` for a finite family of
pairwise coprime polynomials `f` whose product equals `P`. -/
noncomputable def polyQuotCRTEquiv {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) :
    (R[X] ⧸ Ideal.span ({P} : Set R[X])) ≃ₐ[R]
      ((i : ι) → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))) :=
  AlgEquiv.ofCommutes
    (e := (Ideal.quotEquivOfEq (by
        rw [← hf_prod, Ideal.iInf_span_singleton fun i j hij ↦ hf_cop hij])).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun i : ι ↦ Ideal.span ({f i} : Set R[X]))
        fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hf_cop hij)))
    fun _ ↦ by ext _; rfl

/-- Defining equation for `polyQuotCRTEquiv`. -/
theorem polyQuotCRTEquiv_def {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) :
    (polyQuotCRTEquiv hf_cop hf_prod).toRingEquiv =
      (Ideal.quotEquivOfEq (by
          rw [← hf_prod, Ideal.iInf_span_singleton fun i j hij ↦ hf_cop hij])).trans
        (Ideal.quotientInfRingEquivPiQuotient (fun i : ι ↦ Ideal.span ({f i} : Set R[X]))
          fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hf_cop hij)) := (rfl)

@[simp, grind =]
theorem polyQuotCRTEquiv_mk_apply {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (g : R[X]) (i : ι) :
    polyQuotCRTEquiv hf_cop hf_prod (Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g) i =
      Ideal.Quotient.mk (Ideal.span ({f i} : Set R[X])) g := (rfl)

/-- Forward evaluation of `polyQuotCRTEquiv` on `mk g` as a tuple over `i : ι`. -/
theorem polyQuotCRTEquiv_mk_eq {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (g : R[X]) :
    polyQuotCRTEquiv hf_cop hf_prod (Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) g) =
      fun i ↦ Ideal.Quotient.mk (Ideal.span ({f i} : Set R[X])) g :=
  funext (polyQuotCRTEquiv_mk_apply hf_cop hf_prod g)

/-- The `i`-th coordinate of `polyQuotCRTEquiv` coincides with `Ideal.Quotient.factor`. -/
theorem polyQuotCRTEquiv_eq_factor {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (x : R[X] ⧸ Ideal.span ({P} : Set R[X])) (i : ι) :
    polyQuotCRTEquiv hf_cop hf_prod x i =
      Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_of_prod_eq hf_prod i)) x := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- Orthogonal CRT idempotent in `R[X] ⧸ Ideal.span {P}` projecting to `1` at `i` and `0`
elsewhere. -/
noncomputable def crtIdempotent {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (i : ι) : R[X] ⧸ Ideal.span ({P} : Set R[X]) :=
  (polyQuotCRTEquiv hf_cop hf_prod).symm (Pi.single i 1)

/-- Defining equation for `crtIdempotent`. -/
theorem crtIdempotent_def {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (i : ι) :
    crtIdempotent hf_cop hf_prod i = (polyQuotCRTEquiv hf_cop hf_prod).symm (Pi.single i 1) := (rfl)

@[simp, grind =]
theorem polyQuotCRTEquiv_crtIdempotent {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (i j : ι) :
    polyQuotCRTEquiv hf_cop hf_prod (crtIdempotent hf_cop hf_prod i) j =
      if j = i then 1 else 0 := by
  rw [crtIdempotent_def, AlgEquiv.apply_symm_apply]
  split_ifs with hji <;> [subst hji; skip] <;> simp [*]

/-- Each `crtIdempotent` is idempotent. -/
theorem isIdempotentElem_crtIdempotent {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (i : ι) : IsIdempotentElem (crtIdempotent hf_cop hf_prod i) := by
  apply (polyQuotCRTEquiv hf_cop hf_prod).injective; ext j
  simp only [map_mul, Pi.mul_apply, polyQuotCRTEquiv_crtIdempotent]; split_ifs <;> simp

/-- Distinct `crtIdempotent` elements are orthogonal. -/
theorem crtIdempotent_mul_of_ne {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) {i j : ι} (hij : i ≠ j) :
    crtIdempotent hf_cop hf_prod i * crtIdempotent hf_cop hf_prod j = 0 := by
  apply (polyQuotCRTEquiv hf_cop hf_prod).injective; ext k
  simp only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, polyQuotCRTEquiv_crtIdempotent]
  split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) hij; simp; simp; simp]

/-- The orthogonal CRT idempotents sum to `1`. -/
theorem sum_crtIdempotent {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) : ∑ i : ι, crtIdempotent hf_cop hf_prod i = 1 := by
  apply (polyQuotCRTEquiv hf_cop hf_prod).injective; ext j
  rw [map_sum, map_one, Finset.sum_apply]; simp [polyQuotCRTEquiv_crtIdempotent]

/-- The `R`-linear CRT isomorphism
`(Fin ℓ → R[X] ⧸ Ideal.span {P}) ≃ₗ[R] ((i : ι) → Fin ℓ → R[X] ⧸ Ideal.span {f i})`. -/
noncomputable def qtCRTModLinearEquiv {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (ℓ : ℕ) :
    (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) ≃ₗ[R]
      ((i : ι) → Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))) where
  toFun w i j := polyQuotCRTEquiv hf_cop hf_prod (w j) i
  invFun y j := (polyQuotCRTEquiv hf_cop hf_prod).symm (fun i ↦ y i j)
  map_add' _ _ := by ext _ _; simp
  map_smul' _ _ := by ext _ _; simp
  left_inv w := by ext j; exact (polyQuotCRTEquiv hf_cop hf_prod).symm_apply_apply (w j)
  right_inv y := by
    ext i j
    change polyQuotCRTEquiv hf_cop hf_prod
      ((polyQuotCRTEquiv hf_cop hf_prod).symm (fun k ↦ y k j)) i = y i j
    rw [(polyQuotCRTEquiv hf_cop hf_prod).apply_symm_apply]

/-- Defining equation for `qtCRTModLinearEquiv`. -/
theorem qtCRTModLinearEquiv_def {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) (ℓ : ℕ) :
    (qtCRTModLinearEquiv hf_cop hf_prod ℓ :
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) →
        ((i : ι) → Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X])))) =
      fun w i j ↦ polyQuotCRTEquiv hf_cop hf_prod (w j) i := (rfl)

@[simp, grind =]
theorem qtCRTModLinearEquiv_apply {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) {ℓ : ℕ}
    (w : Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) (i : ι) (j : Fin ℓ) :
    qtCRTModLinearEquiv hf_cop hf_prod ℓ w i j = polyQuotCRTEquiv hf_cop hf_prod (w j) i := (rfl)

@[simp, grind =]
theorem qtCRTModLinearEquiv_symm_apply {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) {ℓ : ℕ}
    (y : (i : ι) → Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))) (j : Fin ℓ) :
    (qtCRTModLinearEquiv hf_cop hf_prod ℓ).symm y j =
      (polyQuotCRTEquiv hf_cop hf_prod).symm (fun i ↦ y i j) := (rfl)

/-- `qtCRTModLinearEquiv` respects `(R[X] ⧸ Ideal.span {P})`-scalar multiplication coordinatewise
via `polyQuotCRTEquiv`. -/
theorem qtCRTModLinearEquiv_smul {R ι : Type*} [CommRing R] [Fintype ι]
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P) {ℓ : ℕ}
    (r : R[X] ⧸ Ideal.span ({P} : Set R[X]))
    (w : Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) (i : ι) :
    qtCRTModLinearEquiv hf_cop hf_prod ℓ (r • w) i =
      (polyQuotCRTEquiv hf_cop hf_prod r i) • qtCRTModLinearEquiv hf_cop hf_prod ℓ w i := by
  ext j; simp [map_mul]

/-- Composite `R`-linear isomorphism from `Fin (m * ℓ) → R` onto the CRT constituent product
`(i : ι) → Fin ℓ → (R[X] ⧸ Ideal.span {f i})` for `∏ i, f i = X ^ m - C a`. -/
noncomputable def qtCRTLinearEquiv {R ι : Type*} [CommRing R] [Fintype ι]
    (m ℓ : ℕ) [NeZero m] (a : R) {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a) :
    (Fin (m * ℓ) → R) ≃ₗ[R]
      ((i : ι) → Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))) :=
  (qtQuotLinearEquiv R m ℓ a).trans (qtCRTModLinearEquiv hf_cop hf_prod ℓ)

/-- Defining equation for `qtCRTLinearEquiv`. -/
theorem qtCRTLinearEquiv_def {R ι : Type*} [CommRing R] [Fintype ι]
    (m ℓ : ℕ) [NeZero m] (a : R) {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a) :
    qtCRTLinearEquiv m ℓ a hf_cop hf_prod =
      (qtQuotLinearEquiv R m ℓ a).trans (qtCRTModLinearEquiv hf_cop hf_prod ℓ) := (rfl)

@[simp, grind =]
theorem qtCRTLinearEquiv_apply {R ι : Type*} [CommRing R] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] {a : R} {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a)
    (v : Fin (m * ℓ) → R) (i : ι) (j : Fin ℓ) :
    qtCRTLinearEquiv m ℓ a hf_cop hf_prod v i j =
      Ideal.Quotient.mk (Ideal.span ({f i} : Set R[X]))
        (codewordToPoly (qtDeinterleave R m ℓ v j)) := by
  rw [qtCRTLinearEquiv_def, LinearEquiv.trans_apply, qtCRTModLinearEquiv_apply,
    qtQuotLinearEquiv_apply, constacyclicQuotLinearEquiv_apply, polyQuotCRTEquiv_mk_apply]

/-- Given `α : S` with `aeval α p = 0`, the evaluation `R`-algebra homomorphism
`(R[X] ⧸ Ideal.span {p}) →ₐ[R] S` sending `mk g` to `aeval α g`. -/
noncomputable def polyQuotEvalAlgHom {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (p : R[X]) {α : S} (hα : aeval α p = 0) :
    (R[X] ⧸ Ideal.span ({p} : Set R[X])) →ₐ[R] S :=
  Ideal.Quotient.liftₐ (Ideal.span ({p} : Set R[X])) (Polynomial.aeval α) fun g hg ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hg
    rw [hq, map_mul, hα, zero_mul]

/-- Defining equation for `polyQuotEvalAlgHom`. -/
theorem polyQuotEvalAlgHom_def {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (p : R[X]) {α : S} (hα : aeval α p = 0) :
    polyQuotEvalAlgHom p hα =
      Ideal.Quotient.liftₐ (Ideal.span ({p} : Set R[X])) (Polynomial.aeval α) fun g hg ↦ by
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hg
        rw [hq, map_mul, hα, zero_mul] := (rfl)

@[simp, grind =]
theorem polyQuotEvalAlgHom_mk {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (p : R[X]) {α : S} (hα : aeval α p = 0) (g : R[X]) :
    polyQuotEvalAlgHom p hα (Ideal.Quotient.mk (Ideal.span ({p} : Set R[X])) g) =
      aeval α g := (rfl)

/-- When `p` is irreducible over a field `F` and `S` is a nontrivial `F`-algebra,
`polyQuotEvalAlgHom p hα` is injective. -/
theorem polyQuotEvalAlgHom_injective {F S : Type*} [Field F] [Ring S] [Nontrivial S]
    [Algebra F S] {p : F[X]} (hp : Irreducible p) {α : S} (hα : aeval α p = 0) :
    Function.Injective (polyQuotEvalAlgHom p hα) := by
  have _ := isMaximal_span_singleton_of_irreducible hp
  let _ : Field (F[X] ⧸ Ideal.span ({p} : Set F[X])) := Ideal.Quotient.field _
  exact RingHom.injective (polyQuotEvalAlgHom p hα).toRingHom

/-- For an extension field `E / F`, an irreducible polynomial `p : F[X]`, and a root `α : E` of
`p`, evaluation at `α` gives an `F`-algebra isomorphism
`(F[X] ⧸ Ideal.span {p}) ≃ₐ[F] F⟮α⟯`. -/
noncomputable def polyQuotEquivAdjoin {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : F[X]} (hp : Irreducible p) {α : E} (hα : aeval α p = 0) :
    (F[X] ⧸ Ideal.span ({p} : Set F[X])) ≃ₐ[F] IntermediateField.adjoin F ({α} : Set E) :=
  AlgEquiv.ofBijective
    ((polyQuotEvalAlgHom p hα).codRestrict (IntermediateField.adjoin F ({α} : Set E)).toSubalgebra
      fun x ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [polyQuotEvalAlgHom_mk]
        exact IntermediateField.algebra_adjoin_le_adjoin F ({α} : Set E)
          (g.aeval_mem_adjoin_singleton F α))
    ⟨fun _ _ hx ↦ polyQuotEvalAlgHom_injective hp hα (congrArg Subtype.val hx), fun y ↦ by
      have halg : IsAlgebraic F α := ⟨p, hp.ne_zero, hα⟩
      have hy : (y : E) ∈ Algebra.adjoin F ({α} : Set E) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]; exact y.property
      obtain ⟨g, hg⟩ := Algebra.adjoin_singleton_eq_range_aeval F α ▸ hy
      exact ⟨Ideal.Quotient.mk _ g, Subtype.ext hg⟩⟩

/-- Defining equation for `polyQuotEquivAdjoin` on `mk g`. -/
theorem polyQuotEquivAdjoin_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : F[X]} (hp : Irreducible p) {α : E} (hα : aeval α p = 0) (g : F[X]) :
    polyQuotEquivAdjoin hp hα (Ideal.Quotient.mk (Ideal.span ({p} : Set F[X])) g) =
      ⟨aeval α g, IntermediateField.algebra_adjoin_le_adjoin F ({α} : Set E)
        (g.aeval_mem_adjoin_singleton F α)⟩ := by ext; rfl

@[simp, grind =]
theorem coe_polyQuotEquivAdjoin_mk {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : F[X]} (hp : Irreducible p) {α : E} (hα : aeval α p = 0) (g : F[X]) :
    (polyQuotEquivAdjoin hp hα (Ideal.Quotient.mk (Ideal.span ({p} : Set F[X])) g) : E) =
      aeval α g := by
  rw [polyQuotEquivAdjoin_def]

end CRTAlgebra

/-! ### Constituent submodules, generator spans, CRT product image, and dimension -/

section ConstituentDecomposition

/-- The constituent submodule of an `R_P`-submodule `M ≤ Fin ℓ → R_P` at a divisor `q ∣ P`,
obtained as the image of `M` under coordinatewise reduction `R_P → R_q`. -/
noncomputable def qtConstituent {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    (M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    Submodule (R[X] ⧸ Ideal.span ({q} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({q} : Set R[X]))) where
  carrier :=
    (fun (v : Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) j ↦
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq) (v j)) ''
        (M : Set (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))))
  zero_mem' := ⟨0, M.zero_mem, funext fun _ ↦ map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, M.add_mem hu hv, funext fun _ ↦ map_add _ _ _⟩
  smul_mem' r _ := by
    rintro ⟨v, hv, rfl⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.factor_surjective
      (Ideal.span_singleton_le_span_singleton.mpr hq) r
    exact ⟨s • v, M.smul_mem s hv, funext fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul, map_mul]⟩

/-- Defining equation for `qtConstituent` as a set. -/
theorem qtConstituent_def {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    (M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    (qtConstituent hq M : Set (Fin ℓ → (R[X] ⧸ Ideal.span ({q} : Set R[X])))) =
      (fun (v : Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) j ↦
        Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq) (v j)) ''
          (M : Set (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) := (rfl)

@[simp, grind =]
theorem mem_qtConstituent_iff {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    {M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))}
    {w : Fin ℓ → (R[X] ⧸ Ideal.span ({q} : Set R[X]))} :
    w ∈ qtConstituent hq M ↔
      ∃ v ∈ M,
        (fun j ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq) (v j)) =
          w := Iff.rfl

/-- Membership in `qtConstituent` at factor `f i` in terms of `qtCRTModLinearEquiv`. -/
theorem mem_qtConstituent_iff_crt {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    {M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))}
    {i : ι} {w : Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))} :
    w ∈ qtConstituent (dvd_of_prod_eq hf_prod i) M ↔
      ∃ v ∈ M, qtCRTModLinearEquiv hf_cop hf_prod ℓ v i = w := by
  rw [mem_qtConstituent_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [show (fun j ↦ Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_of_prod_eq hf_prod i)) (v j)) =
      qtCRTModLinearEquiv hf_cop hf_prod ℓ v i from
    funext fun j ↦ (polyQuotCRTEquiv_eq_factor hf_cop hf_prod (v j) i).symm]

@[simp]
theorem qtConstituent_bot {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P) :
    qtConstituent hq (⊥ : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) = ⊥ := by
  ext w; simp only [mem_qtConstituent_iff, Submodule.mem_bot]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ by subst hv; rw [← hvw]; ext j; simp,
    fun hw ↦ ⟨0, rfl, by rw [hw]; ext j; simp⟩⟩

@[simp]
theorem qtConstituent_top {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P) :
    qtConstituent hq (⊤ : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) = ⊤ := by
  ext w; simp only [mem_qtConstituent_iff, Submodule.mem_top, true_and, iff_true]
  choose v hv using fun j : Fin ℓ ↦
    Ideal.Quotient.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr hq) (w j)
  exact ⟨v, funext hv⟩

/-- `qtConstituent` is monotone with respect to submodule inclusion. -/
theorem qtConstituent_mono {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    {M N : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))} (hMN : M ≤ N) :
    qtConstituent hq M ≤ qtConstituent hq N := fun _ hw ↦ by
  obtain ⟨v, hv, rfl⟩ := (mem_qtConstituent_iff hq).mp hw
  exact (mem_qtConstituent_iff hq).mpr ⟨v, hMN hv, rfl⟩

@[simp]
theorem qtConstituent_sup {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    (M N : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    qtConstituent hq (M ⊔ N) = qtConstituent hq M ⊔ qtConstituent hq N := by
  ext w; simp only [mem_qtConstituent_iff, Submodule.mem_sup]
  refine ⟨fun ⟨v, ⟨u, hu, z, hz, huv⟩, hvw⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, _, ⟨z, hz, rfl⟩, ?_⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨u + z, ⟨u, hu, z, hz, rfl⟩, ?_⟩⟩
  · ext j; simp [← hvw, ← huv]
  · ext j; simp [← h]

/-- `qtConstituent` is sub-distributive over binary infima. -/
theorem qtConstituent_inf_le {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    (M N : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    qtConstituent hq (M ⊓ N) ≤ qtConstituent hq M ⊓ qtConstituent hq N :=
  le_inf (qtConstituent_mono hq inf_le_left) (qtConstituent_mono hq inf_le_right)

private noncomputable def qtFactorSemilinearMap {R : Type*} [CommRing R] (ℓ : ℕ) {P q : R[X]}
    (hq : q ∣ P) :
    (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) →ₛₗ[
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq)]
      (Fin ℓ → (R[X] ⧸ Ideal.span ({q} : Set R[X]))) where
  toFun v j := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq) (v j)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_mul _ _ _

/-- `qtConstituent` of an `R_P`-span equals the `R_q`-span of the projected generating set. -/
theorem qtConstituent_span {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    (S : Set (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    qtConstituent hq (Submodule.span _ S) =
      Submodule.span _
        ((fun v j ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq) (v j)) ''
          S) := by
  have _ : RingHomSurjective
      (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq)) :=
    ⟨Ideal.Quotient.factor_surjective _⟩
  have heq : qtConstituent hq (Submodule.span _ S) =
      (Submodule.span _ S).map (qtFactorSemilinearMap ℓ hq) := by
    ext w; simp [qtFactorSemilinearMap]
  rw [heq, Submodule.map_span]; rfl

/-- Specialization of `qtConstituent_span` to a singleton generator. -/
theorem qtConstituent_span_singleton {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    (v : Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))) :
    qtConstituent hq (Submodule.span _ {v}) =
      Submodule.span _
        {fun j ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq) (v j)} := by
  rw [qtConstituent_span, Set.image_singleton]

/-- `qtConstituent` sends the span of a single polynomial-residue tuple `fun j ↦ mk P (g j)`
to the span of `fun j ↦ mk q (g j)`. -/
theorem qtConstituent_span_singleton_mk {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    (g : Fin ℓ → R[X]) :
    qtConstituent hq
        (Submodule.span _ {fun j ↦ Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) (g j)}) =
      Submodule.span _ {fun j ↦ Ideal.Quotient.mk (Ideal.span ({q} : Set R[X])) (g j)} := by
  rw [qtConstituent_span_singleton,
    show (fun j ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq)
      (Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) (g j))) =
      fun j ↦ Ideal.Quotient.mk (Ideal.span ({q} : Set R[X])) (g j) from
      funext fun j ↦ Ideal.Quotient.factor_mk _ (g j)]

/-- If `M ≤ R_P ^ ℓ` is spanned over `R_P` by polynomial-residue tuples `fun j ↦ mk P (a b j)`,
then its constituent `qtConstituent hq M` is spanned over `R_q` by `fun j ↦ mk q (a b j)`. -/
theorem qtConstituent_span_range_mk {R : Type*} [CommRing R] {ℓ : ℕ} {P q : R[X]} (hq : q ∣ P)
    {B : Type*} (a : B → Fin ℓ → R[X]) :
    qtConstituent hq
        (Submodule.span _ (Set.range fun b j ↦
          Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) (a b j))) =
      Submodule.span _ (Set.range fun b j ↦
        Ideal.Quotient.mk (Ideal.span ({q} : Set R[X])) (a b j)) := by
  rw [qtConstituent_span]; congr 1; ext w
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun b ↦ ?_
  rw [show (fun j ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hq)
      (Ideal.Quotient.mk (Ideal.span ({P} : Set R[X])) (a b j))) =
      fun j ↦ Ideal.Quotient.mk (Ideal.span ({q} : Set R[X])) (a b j) from
      funext fun j ↦ Ideal.Quotient.factor_mk _ (a b j)]

/-- Pointwise membership in the image of `M.restrictScalars R` under `qtCRTModLinearEquiv`. -/
theorem mem_map_qtCRTModLinearEquiv_iff {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    (M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))))
    (w : (i : ι) → Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))) :
    w ∈ (M.restrictScalars R).map (qtCRTModLinearEquiv hf_cop hf_prod ℓ).toLinearMap ↔
      ∀ i : ι, w i ∈ qtConstituent (dvd_of_prod_eq hf_prod i) M := by
  classical
  rw [Submodule.mem_map]
  refine ⟨fun ⟨v, hv, h⟩ i ↦ by
      subst h; exact (mem_qtConstituent_iff_crt hf_cop hf_prod).mpr ⟨v, hv, rfl⟩,
    fun hw ↦ ?_⟩
  choose v hvM hv_eq using fun i ↦ (mem_qtConstituent_iff_crt hf_cop hf_prod).mp (hw i)
  refine ⟨∑ i : ι, crtIdempotent hf_cop hf_prod i • v i,
    M.sum_mem fun i _ ↦ M.smul_mem _ (hvM i), funext fun i ↦ funext fun j ↦ ?_⟩
  rw [LinearEquiv.coe_toLinearMap, map_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  · rw [qtCRTModLinearEquiv_smul hf_cop hf_prod, Pi.smul_apply, smul_eq_mul,
      polyQuotCRTEquiv_crtIdempotent]
    split_ifs with h <;> [rw [one_mul, hv_eq i]; exact absurd rfl h]
  · rw [qtCRTModLinearEquiv_smul hf_cop hf_prod, Pi.smul_apply, smul_eq_mul,
      polyQuotCRTEquiv_crtIdempotent]
    split_ifs with h <;> [exact absurd h.symm hki; rw [zero_mul]]

/-- Under `qtCRTModLinearEquiv`, every `R_P`-submodule `M ≤ R_P ^ ℓ` maps onto the product of its
constituents `∏ i, M_i`. -/
theorem map_qtCRTModLinearEquiv {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    (M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    (M.restrictScalars R).map (qtCRTModLinearEquiv hf_cop hf_prod ℓ).toLinearMap =
      Submodule.pi Set.univ fun i : ι ↦
        (qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars R := by
  ext w; rw [mem_map_qtCRTModLinearEquiv_iff, Submodule.mem_pi]; simp

/-- Under `qtCRTLinearEquiv`, `qtCodeOfSubmodule R m ℓ a M` maps onto the product of the
constituents of `M`. -/
theorem map_qtCRTLinearEquiv {R ι : Type*} [CommRing R] [Fintype ι] {m ℓ : ℕ} [NeZero m]
    {a : R} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = X ^ m - C a)
    (M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    (qtCodeOfSubmodule R m ℓ a M).map (qtCRTLinearEquiv m ℓ a hf_cop hf_prod).toLinearMap =
      Submodule.pi Set.univ fun i : ι ↦
        (qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars R := by
  have h1 : (qtCodeOfSubmodule R m ℓ a M).map (qtQuotLinearEquiv R m ℓ a).toLinearMap =
      M.restrictScalars R := by
    ext u; rw [Submodule.mem_map]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ mem_qtCodeOfSubmodule_iff.mp hv, fun hu ↦
      ⟨(qtQuotLinearEquiv R m ℓ a).symm u,
        mem_qtCodeOfSubmodule_iff.mpr (by rw [LinearEquiv.apply_symm_apply]; exact hu),
        (qtQuotLinearEquiv R m ℓ a).apply_symm_apply u⟩⟩
  rw [show (qtCRTLinearEquiv m ℓ a hf_cop hf_prod).toLinearMap =
      (qtCRTModLinearEquiv hf_cop hf_prod ℓ).toLinearMap.comp
        (qtQuotLinearEquiv R m ℓ a).toLinearMap by ext v i j; simp,
    Submodule.map_comp, h1]
  exact map_qtCRTModLinearEquiv hf_cop hf_prod M

private lemma pi_univ_inf {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (P Q : ∀ i, Submodule R (M i)) :
    (Submodule.pi Set.univ P) ⊓ (Submodule.pi Set.univ Q) =
      Submodule.pi Set.univ fun i ↦ P i ⊓ Q i := by ext x; simp [forall_and]

private lemma pi_univ_sup {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (P Q : ∀ i, Submodule R (M i)) :
    (Submodule.pi Set.univ P) ⊔ (Submodule.pi Set.univ Q) =
      Submodule.pi Set.univ fun i ↦ P i ⊔ Q i := by
  refine le_antisymm (sup_le (Submodule.pi_mono fun _ _ ↦ le_sup_left)
    (Submodule.pi_mono fun _ _ ↦ le_sup_right)) fun x hx ↦ ?_
  choose p hp q hq hpq using fun i ↦ Submodule.mem_sup.mp (hx i trivial)
  exact Submodule.mem_sup.mpr ⟨p, fun i _ ↦ hp i, q, fun i _ ↦ hq i, funext hpq⟩

private lemma pi_univ_eq_bot_iff {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (P : ∀ i, Submodule R (M i)) :
    Submodule.pi Set.univ P = ⊥ ↔ ∀ i, P i = ⊥ := by
  classical
  refine ⟨fun h i ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, fun h ↦ by
    ext x; simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, h, Submodule.mem_bot]
    exact funext_iff.symm⟩
  have hpi : Pi.single i x ∈ Submodule.pi Set.univ P := fun j _ ↦ by
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [Pi.single_eq_of_ne, *]
  rw [h, Submodule.mem_bot] at hpi; simpa using congr_fun hpi i

private lemma pi_univ_eq_top_iff {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (P : ∀ i, Submodule R (M i)) :
    Submodule.pi Set.univ P = ⊤ ↔ ∀ i, P i = ⊤ := by
  classical
  refine ⟨fun h i ↦ Submodule.eq_top_iff'.mpr fun x ↦ ?_, fun h ↦ by ext x; simp [h]⟩
  have hpi : Pi.single i x ∈ Submodule.pi Set.univ P := by rw [h]; trivial
  simpa using hpi i trivial

private lemma pi_univ_le_iff {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (P Q : ∀ i, Submodule R (M i)) :
    Submodule.pi Set.univ P ≤ Submodule.pi Set.univ Q ↔ ∀ i, P i ≤ Q i := by
  classical
  refine ⟨fun h i x hx ↦ ?_, fun h ↦ Submodule.pi_mono fun i _ ↦ h i⟩
  have hpi : Pi.single i x ∈ Submodule.pi Set.univ P := fun j _ ↦ by
    by_cases hji : j = i <;> [subst hji; skip] <;> simp [Pi.single_eq_of_ne, *]
  simpa using (h hpi) i trivial

/-- Under a CRT decomposition, `qtConstituent` distributes over binary infima. -/
theorem qtConstituent_inf_of_crt {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    (M N : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) (i : ι) :
    qtConstituent (dvd_of_prod_eq hf_prod i) (M ⊓ N) =
      qtConstituent (dvd_of_prod_eq hf_prod i) M ⊓
        qtConstituent (dvd_of_prod_eq hf_prod i) N := by
  classical
  have hmap : Submodule.pi Set.univ (fun k : ι ↦
        (qtConstituent (dvd_of_prod_eq hf_prod k) (M ⊓ N)).restrictScalars R) =
      Submodule.pi Set.univ (fun k : ι ↦
        (qtConstituent (dvd_of_prod_eq hf_prod k) M ⊓
          qtConstituent (dvd_of_prod_eq hf_prod k) N).restrictScalars R) := by
    rw [← map_qtCRTModLinearEquiv hf_cop hf_prod (M ⊓ N),
      show (M ⊓ N).restrictScalars R = M.restrictScalars R ⊓ N.restrictScalars R from rfl,
      Submodule.map_inf _ (qtCRTModLinearEquiv hf_cop hf_prod ℓ).injective,
      map_qtCRTModLinearEquiv, map_qtCRTModLinearEquiv, pi_univ_inf]; rfl
  ext w; refine ⟨fun hw ↦ qtConstituent_inf_le _ M N hw, fun hw ↦ ?_⟩
  let s : (k : ι) → Fin ℓ → (R[X] ⧸ Ideal.span ({f k} : Set R[X])) :=
    Pi.single (M := fun k ↦ Fin ℓ → (R[X] ⧸ Ideal.span ({f k} : Set R[X]))) i w
  have h1 := SetLike.ext_iff.mp hmap s
  simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Submodule.restrictScalars_mem] at h1
  have hmem : ∀ k : ι, s k ∈
      qtConstituent (dvd_of_prod_eq hf_prod k) M ⊓
        qtConstituent (dvd_of_prod_eq hf_prod k) N := fun k ↦ by
    by_cases hki : k = i
    · subst k; simpa [s] using hw
    · simp only [s, Pi.single_eq_of_ne hki]; exact Submodule.zero_mem _
  simpa [s] using (h1.mpr hmem) i

/-- Two `R_P`-submodules `M, N ≤ R_P ^ ℓ` satisfy `M ≤ N` if and only if every constituent
satisfies `M_i ≤ N_i`. -/
theorem le_iff_forall_qtConstituent {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    {M N : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))} :
    M ≤ N ↔ ∀ i : ι,
      qtConstituent (dvd_of_prod_eq hf_prod i) M ≤
        qtConstituent (dvd_of_prod_eq hf_prod i) N := by
  have hle : M ≤ N ↔ M.restrictScalars R ≤ N.restrictScalars R := Iff.rfl
  rw [hle, ← Submodule.map_le_map_iff_of_injective
    (qtCRTModLinearEquiv hf_cop hf_prod ℓ).injective (M.restrictScalars R) (N.restrictScalars R),
    map_qtCRTModLinearEquiv, map_qtCRTModLinearEquiv, pi_univ_le_iff]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- Under a CRT decomposition, an `R_P`-submodule `M` is uniquely determined by its constituents. -/
theorem qtConstituent_inj_of_crt {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    {M N : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))}
    (h : ∀ i : ι,
      qtConstituent (dvd_of_prod_eq hf_prod i) M =
        qtConstituent (dvd_of_prod_eq hf_prod i) N) : M = N :=
  le_antisymm ((le_iff_forall_qtConstituent hf_cop hf_prod).mpr fun i ↦ (h i).le)
    ((le_iff_forall_qtConstituent hf_cop hf_prod).mpr fun i ↦ (h i).ge)

/-- `R`-linear isomorphism between `M.restrictScalars R` and the dependent product of its
constituents `∀ i, qtConstituent (dvd_of_prod_eq hf_prod i) M`. -/
noncomputable def qtSubmoduleEquivPiConstituent {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    (M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    (M.restrictScalars R) ≃ₗ[R]
      ((i : ι) → (qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars R) where
  toFun v i := ⟨qtCRTModLinearEquiv hf_cop hf_prod ℓ (v : Fin ℓ → _) i,
    (mem_qtConstituent_iff_crt hf_cop hf_prod).mpr ⟨v, v.property, rfl⟩⟩
  invFun y := ⟨(qtCRTModLinearEquiv hf_cop hf_prod ℓ).symm (fun i ↦ (y i).val), by
    obtain ⟨v, hv, hveq⟩ := Submodule.mem_map.mp
      ((mem_map_qtCRTModLinearEquiv_iff hf_cop hf_prod M _).mpr fun i ↦ (y i).property)
    have hinv := congrArg (qtCRTModLinearEquiv hf_cop hf_prod ℓ).symm hveq
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hinv; rwa [← hinv]⟩
  map_add' _ _ := by ext _ _; simp
  map_smul' _ _ := by ext _ _; simp
  left_inv _ := Subtype.ext ((qtCRTModLinearEquiv hf_cop hf_prod ℓ).symm_apply_apply _)
  right_inv y := by
    ext i j
    change qtCRTModLinearEquiv hf_cop hf_prod ℓ
      ((qtCRTModLinearEquiv hf_cop hf_prod ℓ).symm (fun k ↦ (y k).val)) i j = _
    rw [(qtCRTModLinearEquiv hf_cop hf_prod ℓ).apply_symm_apply]

/-- Defining equation for `qtSubmoduleEquivPiConstituent`. -/
theorem qtSubmoduleEquivPiConstituent_def {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    (M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    (qtSubmoduleEquivPiConstituent hf_cop hf_prod M :
      (M.restrictScalars R) →
        ((i : ι) → (qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars R)) =
      fun v i ↦ ⟨qtCRTModLinearEquiv hf_cop hf_prod ℓ v i,
        (mem_qtConstituent_iff_crt hf_cop hf_prod).mpr ⟨v, v.property, rfl⟩⟩ := (rfl)

@[simp, grind =]
theorem qtSubmoduleEquivPiConstituent_apply {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    (M : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X]))))
    (v : M.restrictScalars R) (i : ι) (j : Fin ℓ) :
    (qtSubmoduleEquivPiConstituent hf_cop hf_prod M v i :
      Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))) j =
      polyQuotCRTEquiv hf_cop hf_prod ((v : Fin ℓ → _) j) i := (rfl)

/-- `R`-linear isomorphism between `qtCodeOfSubmodule R m ℓ a M` and the dependent product of its
constituents. -/
noncomputable def qtCodeEquivPiConstituent {R ι : Type*} [CommRing R] [Fintype ι]
    (m ℓ : ℕ) [NeZero m] (a : R) {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a)
    (M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    (qtCodeOfSubmodule R m ℓ a M) ≃ₗ[R]
      ((i : ι) → (qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars R) :=
  ((qtQuotLinearEquiv R m ℓ a).submoduleMap (qtCodeOfSubmodule R m ℓ a M)).trans
    ((LinearEquiv.ofEq _ _ (by
        ext u; rw [Submodule.mem_map]
        exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ mem_qtCodeOfSubmodule_iff.mp hv, fun hu ↦
          ⟨(qtQuotLinearEquiv R m ℓ a).symm u,
            mem_qtCodeOfSubmodule_iff.mpr (by rw [LinearEquiv.apply_symm_apply]; exact hu),
            (qtQuotLinearEquiv R m ℓ a).apply_symm_apply u⟩⟩)).trans
      (qtSubmoduleEquivPiConstituent hf_cop hf_prod M))

/-- Defining equation for `qtCodeEquivPiConstituent`. -/
theorem qtCodeEquivPiConstituent_def {R ι : Type*} [CommRing R] [Fintype ι]
    (m ℓ : ℕ) [NeZero m] (a : R) {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a)
    (M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    (qtCodeEquivPiConstituent m ℓ a hf_cop hf_prod M :
      (qtCodeOfSubmodule R m ℓ a M) →
        ((i : ι) → (qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars R)) =
      fun v i ↦ ⟨qtCRTModLinearEquiv hf_cop hf_prod ℓ (qtQuotLinearEquiv R m ℓ a v) i,
        (mem_qtConstituent_iff_crt hf_cop hf_prod).mpr
          ⟨qtQuotLinearEquiv R m ℓ a v, mem_qtCodeOfSubmodule_iff.mp v.property, rfl⟩⟩ := (rfl)

@[simp, grind =]
theorem qtCodeEquivPiConstituent_apply {R ι : Type*} [CommRing R] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] {a : R} {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a)
    {M : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))}
    (v : qtCodeOfSubmodule R m ℓ a M) (i : ι) (j : Fin ℓ) :
    (qtCodeEquivPiConstituent m ℓ a hf_cop hf_prod M v i :
      Fin ℓ → (R[X] ⧸ Ideal.span ({f i} : Set R[X]))) j =
      Ideal.Quotient.mk (Ideal.span ({f i} : Set R[X]))
        (codewordToPoly (qtDeinterleave R m ℓ (v : Fin (m * ℓ) → R) j)) := by
  rw [qtCodeEquivPiConstituent_def]
  simp [qtCRTModLinearEquiv_apply, qtQuotLinearEquiv_apply, constacyclicQuotLinearEquiv_apply]

/-- Over a field `F`, the `F`-dimension of `qtCodeOfSubmodule F m ℓ a M` is the sum of the
`F`-dimensions of its CRT constituents. -/
theorem finrank_qtCodeOfSubmodule_eq_sum_constituent {F ι : Type*} [Field F] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] {a : F} {f : ι → F[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a)
    (M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X])))) :
    Module.finrank F (qtCodeOfSubmodule F m ℓ a M) =
      ∑ i : ι, Module.finrank F
        ((qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars F) := by
  classical
  have _ : FiniteDimensional F
      ((i : ι) → (qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars F) :=
    Module.Finite.equiv (qtCodeEquivPiConstituent m ℓ a hf_cop hf_prod M)
  have _ : ∀ i : ι, FiniteDimensional F
      ((qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars F) := fun i ↦
    Module.Finite.of_injective
      (LinearMap.single F
        (fun i : ι ↦ ↥((qtConstituent (dvd_of_prod_eq hf_prod i) M).restrictScalars F)) i)
      (fun _ _ h ↦ by simpa using congr_fun h i)
  rw [(qtCodeEquivPiConstituent m ℓ a hf_cop hf_prod M).finrank_eq, Module.finrank_pi_fintype]

/-- For an irreducible polynomial `p : F[X]`, restricting scalars from `K = F[X] ⧸ Ideal.span {p}`
to `F` multiplies the dimension of any `K`-subspace `U ≤ Fin ℓ → K` by `p.natDegree`. -/
theorem finrank_restrictScalars_eq_natDegree_mul_of_irreducible {F : Type*} [Field F]
    {p : F[X]} (hp : Irreducible p) {ℓ : ℕ}
    (U : Submodule (F[X] ⧸ Ideal.span ({p} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({p} : Set F[X])))) :
    Module.finrank F (U.restrictScalars F) =
      p.natDegree * Module.finrank (F[X] ⧸ Ideal.span ({p} : Set F[X])) U := by
  have _ := isMaximal_span_singleton_of_irreducible hp
  let _ : Field (F[X] ⧸ Ideal.span ({p} : Set F[X])) := Ideal.Quotient.field _
  have _ := finiteDimensional_quotient_span_of_irreducible hp
  have hlin : U ≃ₗ[F] (U.restrictScalars F) :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩, invFun := fun x ↦ ⟨x.val, x.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← hlin.finrank_eq, ← Module.finrank_mul_finrank F (F[X] ⧸ Ideal.span ({p} : Set F[X])) U,
    finrank_quotient_span_eq_natDegree]

/-- When all CRT factors `f i` are irreducible over `F`, the `F`-dimension of
`qtCodeOfSubmodule F m ℓ a M` equals `∑ i, (f i).natDegree * finrank F_i (qtConstituent _ M)`. -/
theorem finrank_qtCodeOfSubmodule_eq_sum_natDegree_mul {F ι : Type*} [Field F] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] {a : F} {f : ι → F[X]}
    (hirred : ∀ i, Irreducible (f i)) (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = X ^ m - C a)
    (M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X])))) :
    Module.finrank F (qtCodeOfSubmodule F m ℓ a M) =
      ∑ i : ι, (f i).natDegree *
        Module.finrank (F[X] ⧸ Ideal.span ({f i} : Set F[X]))
          (qtConstituent (dvd_of_prod_eq hf_prod i) M) := by
  rw [finrank_qtCodeOfSubmodule_eq_sum_constituent hf_cop hf_prod M]
  exact Finset.sum_congr rfl fun i _ ↦
    finrank_restrictScalars_eq_natDegree_mul_of_irreducible (hirred i) _

end ConstituentDecomposition

/-! ### Constituent-wise complementarity (LCP) and LCD criteria -/

section ConstituentLCP

private lemma isCompl_restrictScalars_iff {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (P Q : Submodule S M) :
    IsCompl P Q ↔ IsCompl (P.restrictScalars R) (Q.restrictScalars R) := by
  have hdisj : P ⊓ Q = ⊥ ↔ P.restrictScalars R ⊓ Q.restrictScalars R = ⊥ := by
    simp only [Submodule.eq_bot_iff, Submodule.mem_inf, Submodule.restrictScalars_mem]
  have hcod : P ⊔ Q = ⊤ ↔ P.restrictScalars R ⊔ Q.restrictScalars R = ⊤ := by
    simp only [Submodule.eq_top_iff', Submodule.mem_sup, Submodule.restrictScalars_mem]
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, isCompl_iff, disjoint_iff, codisjoint_iff,
    hdisj, hcod]

private lemma isCompl_map_linearEquiv_iff {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [Module R M₁] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) (P Q : Submodule R M₁) :
    IsCompl (P.map e.toLinearMap) (Q.map e.toLinearMap) ↔ IsCompl P Q := by
  have htop : (⊤ : Submodule R M₁).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, isCompl_iff, disjoint_iff, codisjoint_iff,
    ← Submodule.map_inf _ e.injective, ← Submodule.map_sup, ← Submodule.map_bot e.toLinearMap,
    ← htop, (Submodule.map_injective_of_injective e.injective).eq_iff,
    (Submodule.map_injective_of_injective e.injective).eq_iff]

private lemma isCompl_pi_univ_iff {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (P Q : ∀ i, Submodule R (M i)) :
    IsCompl (Submodule.pi Set.univ P) (Submodule.pi Set.univ Q) ↔ ∀ i, IsCompl (P i) (Q i) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, pi_univ_inf, pi_univ_sup,
    pi_univ_eq_bot_iff, pi_univ_eq_top_iff, ← forall_and]
  exact forall_congr' fun i ↦ by rw [isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Two `R_P`-submodules `M, N ≤ Fin ℓ → R_P` form a complementary pair if and only if every
pair of constituents `(M_i, N_i)` is complementary in `Fin ℓ → F_i`. -/
theorem isCompl_iff_forall_qtConstituent {R ι : Type*} [CommRing R] [Fintype ι] {ℓ : ℕ}
    {P : R[X]} {f : ι → R[X]} (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = P)
    (M N : Submodule (R[X] ⧸ Ideal.span ({P} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({P} : Set R[X])))) :
    IsCompl M N ↔
      ∀ i : ι,
        IsCompl (qtConstituent (dvd_of_prod_eq hf_prod i) M)
          (qtConstituent (dvd_of_prod_eq hf_prod i) N) := by
  rw [isCompl_restrictScalars_iff (R := R) M N,
    ← isCompl_map_linearEquiv_iff (qtCRTModLinearEquiv hf_cop hf_prod ℓ),
    map_qtCRTModLinearEquiv, map_qtCRTModLinearEquiv, isCompl_pi_univ_iff]
  exact forall_congr' fun i ↦ (isCompl_restrictScalars_iff (R := R) _ _).symm

/-- Two quasi-twisted codes `qtCodeOfSubmodule R m ℓ a M` and `qtCodeOfSubmodule R m ℓ a N` form
a linear complementary pair if and only if every pair of constituents `(M_i, N_i)` is
complementary. -/
theorem isCompl_qtCodeOfSubmodule_iff_forall_qtConstituent {R ι : Type*} [CommRing R] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] {a : R} {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C a)
    (M N : Submodule (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X]))
      (Fin ℓ → (R[X] ⧸ Ideal.span ({X ^ m - C a} : Set R[X])))) :
    IsCompl (qtCodeOfSubmodule R m ℓ a M) (qtCodeOfSubmodule R m ℓ a N) ↔
      ∀ i : ι,
        IsCompl (qtConstituent (dvd_of_prod_eq hf_prod i) M)
          (qtConstituent (dvd_of_prod_eq hf_prod i) N) :=
  (isCompl_qtCodeOfSubmodule_iff).trans (isCompl_iff_forall_qtConstituent hf_cop hf_prod M N)

/-- Two `(c, ℓ)`-quasi-twisted codes `C, D ≤ Fin (m * ℓ) → R` form a linear complementary pair if
and only if every pair of constituents of `qtSubmoduleOfCode m ℓ hC` and
`qtSubmoduleOfCode m ℓ hD` is complementary. -/
theorem isCompl_isQuasiTwistedCode_iff_forall_qtConstituent {R ι : Type*} [CommRing R] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] [NeZero ℓ] {c : Rˣ} {f : ι → R[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C (c : R))
    {C D : LinearCode R (Fin (m * ℓ))}
    (hC : IsQuasiTwistedCode c ℓ C) (hD : IsQuasiTwistedCode c ℓ D) :
    IsCompl C D ↔
      ∀ i : ι,
        IsCompl (qtConstituent (dvd_of_prod_eq hf_prod i) (qtSubmoduleOfCode m ℓ hC))
          (qtConstituent (dvd_of_prod_eq hf_prod i) (qtSubmoduleOfCode m ℓ hD)) := by
  have heq := isCompl_qtCodeOfSubmodule_iff_forall_qtConstituent hf_cop hf_prod
    (qtSubmoduleOfCode m ℓ hC) (qtSubmoduleOfCode m ℓ hD)
  rwa [qtCodeOfSubmodule_qtSubmoduleOfCode hC, qtCodeOfSubmodule_qtSubmoduleOfCode hD] at heq

/-- Over a field `F`, when `c⁻¹ = c`, `qtCodeOfSubmodule F m ℓ (c : F) M` is LCD if and only if
every constituent of `M` is complementary to the corresponding constituent of the Euclidean dual. -/
theorem isLCD_qtCodeOfSubmodule_iff_forall_qtConstituent {F ι : Type*} [Field F] [Fintype ι]
    {m ℓ : ℕ} [NeZero m] [NeZero ℓ] {c : Fˣ} (hc : c⁻¹ = c) {f : ι → F[X]}
    (hf_cop : Pairwise (Function.onFun IsCoprime f)) (hf_prod : ∏ i, f i = X ^ m - C (c : F))
    (M : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C (c : F)} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C (c : F)} : Set F[X])))) :
    Submodule.IsLCD (qtCodeOfSubmodule F m ℓ (c : F) M) ↔
      ∀ i : ι,
        IsCompl (qtConstituent (dvd_of_prod_eq hf_prod i) M)
          (qtConstituent (dvd_of_prod_eq hf_prod i)
            (qtSubmoduleOfCode m ℓ
              (show IsQuasiTwistedCode c ℓ
                  (Submodule.euclideanDual (qtCodeOfSubmodule F m ℓ (c : F) M)) from by
                nth_rw 1 [← hc]
                exact isQuasiTwistedCode_euclideanDual
                  (isQuasiTwistedCode_qtCodeOfSubmodule c M)))) :=
  (isLCD_qtCodeOfSubmodule_iff_isCompl hc M).trans
    (isCompl_iff_forall_qtConstituent hf_cop hf_prod M _)

/-- Over a field `F`, for an irreducible polynomial `p : F[X]`, two subspaces `U, V` of
`Fin ℓ → (F[X] ⧸ Ideal.span {p})` are complementary if and only if they are disjoint and their
dimensions sum to `ℓ`. -/
theorem isCompl_constituent_iff_disjoint_and_finrank_add {F : Type*} [Field F] {p : F[X]}
    (hp : Irreducible p) {ℓ : ℕ}
    (U V : Submodule (F[X] ⧸ Ideal.span ({p} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({p} : Set F[X])))) :
    IsCompl U V ↔
      Disjoint U V ∧
        Module.finrank (F[X] ⧸ Ideal.span ({p} : Set F[X])) U +
          Module.finrank (F[X] ⧸ Ideal.span ({p} : Set F[X])) V = ℓ := by
  have _ := isMaximal_span_singleton_of_irreducible hp
  let _ : Field (F[X] ⧸ Ideal.span ({p} : Set F[X])) := Ideal.Quotient.field _
  refine ⟨fun h ↦ ⟨h.disjoint, ?_⟩, fun ⟨hdisj, hsum⟩ ↦ ?_⟩
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [h.codisjoint.eq_top, h.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at hdim
    exact hdim.symm
  · exact (Submodule.isCompl_iff_disjoint U V (by rw [Module.finrank_fin_fun, hsum])).mpr hdisj

/-- Over a field `F`, when all CRT factors `f i` of `X ^ m - C a` are irreducible,
`qtCodeOfSubmodule F m ℓ a M` and `qtCodeOfSubmodule F m ℓ a N` form an LCP if and only if every
pair of constituents is disjoint with `F_i`-dimensions summing to `ℓ`. -/
theorem isCompl_qtCodeOfSubmodule_iff_forall_disjoint_and_finrank_add {F ι : Type*} [Field F]
    [Fintype ι] {m ℓ : ℕ} [NeZero m] {a : F} {f : ι → F[X]}
    (hirred : ∀ i, Irreducible (f i)) (hf_cop : Pairwise (Function.onFun IsCoprime f))
    (hf_prod : ∏ i, f i = X ^ m - C a)
    (M N : Submodule (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X]))
      (Fin ℓ → (F[X] ⧸ Ideal.span ({X ^ m - C a} : Set F[X])))) :
    IsCompl (qtCodeOfSubmodule F m ℓ a M) (qtCodeOfSubmodule F m ℓ a N) ↔
      ∀ i : ι,
        Disjoint (qtConstituent (dvd_of_prod_eq hf_prod i) M)
          (qtConstituent (dvd_of_prod_eq hf_prod i) N) ∧
          Module.finrank (F[X] ⧸ Ideal.span ({f i} : Set F[X]))
              (qtConstituent (dvd_of_prod_eq hf_prod i) M) +
            Module.finrank (F[X] ⧸ Ideal.span ({f i} : Set F[X]))
              (qtConstituent (dvd_of_prod_eq hf_prod i) N) = ℓ := by
  rw [isCompl_qtCodeOfSubmodule_iff_forall_qtConstituent hf_cop hf_prod M N]
  exact forall_congr' fun i ↦ isCompl_constituent_iff_disjoint_and_finrank_add (hirred i) _ _

end ConstituentLCP

/-! ### Concrete CRT decomposition and LCP example over `ZMod 2` -/

section ConcreteExample

/-- Local primality fact equipping `ZMod 2` with its field structure. -/
local instance instFactPrimeTwoCRT : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The two monic irreducible factors `![X - 1, X ^ 2 + X + 1]` of `X ^ 3 - C 1` over `ZMod 2`. -/
noncomputable def binaryCRTFactors : Fin 2 → (ZMod 2)[X] := ![X - 1, X ^ 2 + X + 1]

/-- Defining equation for `binaryCRTFactors`. -/
theorem binaryCRTFactors_def : binaryCRTFactors = ![X - 1, X ^ 2 + X + 1] := (rfl)

private lemma binaryCRT_deg_zero : (X - 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!

private lemma binaryCRT_deg_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!

/-- Each factor in `binaryCRTFactors` is monic. -/
theorem binaryCRTFactors_monic (i : Fin 2) : (binaryCRTFactors i).Monic := by
  fin_cases i
  · simpa [binaryCRTFactors_def, C_1] using monic_X_sub_C (1 : ZMod 2)
  · rw [binaryCRTFactors_def]; change (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic; monicity!

/-- Each factor in `binaryCRTFactors` is irreducible over `ZMod 2`. -/
theorem binaryCRTFactors_irreducible (i : Fin 2) : Irreducible (binaryCRTFactors i) := by
  fin_cases i
  · simpa [binaryCRTFactors_def, C_1] using irreducible_X_sub_C (1 : ZMod 2)
  · rw [binaryCRTFactors_def]; change Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [binaryCRT_deg_one]; decide) fun x hx ↦ ?_
    rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> exact absurd hx (by decide)

private lemma binaryCRTFactors_injective : Function.Injective binaryCRTFactors := fun i j hij ↦ by
  have h := congrArg natDegree hij
  fin_cases i <;> fin_cases j <;> [rfl; skip; skip; rfl]
  · change (X - 1 : (ZMod 2)[X]).natDegree = (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree at h
    rw [binaryCRT_deg_zero, binaryCRT_deg_one] at h; omega
  · change (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = (X - 1 : (ZMod 2)[X]).natDegree at h
    rw [binaryCRT_deg_zero, binaryCRT_deg_one] at h; omega

/-- The factors in `binaryCRTFactors` are pairwise coprime. -/
theorem binaryCRTFactors_pairwise_isCoprime :
    Pairwise (Function.onFun IsCoprime binaryCRTFactors) :=
  pairwise_isCoprime_of_monic_irreducible binaryCRTFactors_injective
    binaryCRTFactors_monic binaryCRTFactors_irreducible

/-- The product of `binaryCRTFactors` equals `X ^ 3 - C 1`. -/
theorem binaryCRTFactors_prod :
    ∏ i : Fin 2, binaryCRTFactors i = X ^ 3 - C (1 : ZMod 2) := by
  rw [Fin.prod_univ_two, binaryCRTFactors_def]
  change (X - 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 3 - C (1 : ZMod 2); rw [C_1]; ring

/-- Submodule in `Fin 2 → (ZMod 2)[X] ⧸ Ideal.span {X ^ 3 - C 1}` generated by `(mk 1, mk X)`. -/
noncomputable def binaryCRTSubmodule :
    Submodule ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
      (Fin 2 → ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))) :=
  Submodule.span _
    {fun j : Fin 2 ↦ Ideal.Quotient.mk (Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
      (![1, X] j)}

/-- Defining equation for `binaryCRTSubmodule`. -/
theorem binaryCRTSubmodule_def :
    binaryCRTSubmodule = Submodule.span _
      {fun j : Fin 2 ↦ Ideal.Quotient.mk (Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
        (![1, X] j)} := (rfl)

/-- Length-`6` index-`2` quasi-cyclic code over `ZMod 2` associated with `binaryCRTSubmodule`. -/
noncomputable def binaryCRTCode : LinearCode (ZMod 2) (Fin 6) :=
  qtCodeOfSubmodule (ZMod 2) 3 2 (1 : ZMod 2) binaryCRTSubmodule

/-- Defining equation for `binaryCRTCode`. -/
theorem binaryCRTCode_def :
    binaryCRTCode = qtCodeOfSubmodule (ZMod 2) 3 2 (1 : ZMod 2) binaryCRTSubmodule := (rfl)

private lemma binaryCRT_span_singleton_finrank (i : Fin 2) (g : Fin 2 → (ZMod 2)[X])
    (j : Fin 2) (hj : g j = 1) :
    Module.finrank ((ZMod 2)[X] ⧸ Ideal.span ({binaryCRTFactors i} : Set (ZMod 2)[X]))
      (qtConstituent (dvd_of_prod_eq binaryCRTFactors_prod i)
        (Submodule.span _
          {fun k : Fin 2 ↦
            Ideal.Quotient.mk (Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
              (g k)})) = 1 := by
  have _ := isMaximal_span_singleton_of_irreducible (binaryCRTFactors_irreducible i)
  let _ : Field ((ZMod 2)[X] ⧸ Ideal.span ({binaryCRTFactors i} : Set (ZMod 2)[X])) :=
    Ideal.Quotient.field _
  rw [qtConstituent_span_singleton_mk]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h0j := congr_fun h0 j; rw [Pi.zero_apply, hj, map_one] at h0j; exact one_ne_zero h0j

/-- `binaryCRTCode` has `ZMod 2`-dimension `3 = 1 + 2`. -/
theorem finrank_binaryCRTCode : Module.finrank (ZMod 2) binaryCRTCode = 3 := by
  rw [binaryCRTCode_def, finrank_qtCodeOfSubmodule_eq_sum_natDegree_mul
    binaryCRTFactors_irreducible binaryCRTFactors_pairwise_isCoprime binaryCRTFactors_prod
    binaryCRTSubmodule,
    Fin.sum_univ_two, binaryCRTSubmodule_def,
    binaryCRT_span_singleton_finrank 0 ![1, X] 0 rfl,
    binaryCRT_span_singleton_finrank 1 ![1, X] 0 rfl,
    binaryCRTFactors_def]
  change (X - 1 : (ZMod 2)[X]).natDegree * 1 + (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree * 1 = 3
  rw [binaryCRT_deg_zero, binaryCRT_deg_one]

/-- Complementary submodule generated by `(0, 1)`. -/
noncomputable def binaryCRTCompSubmodule :
    Submodule ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
      (Fin 2 → ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))) :=
  Submodule.span _
    {fun j : Fin 2 ↦ Ideal.Quotient.mk (Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
      (![0, 1] j)}

/-- Defining equation for `binaryCRTCompSubmodule`. -/
theorem binaryCRTCompSubmodule_def :
    binaryCRTCompSubmodule = Submodule.span _
      {fun j : Fin 2 ↦ Ideal.Quotient.mk (Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
        (![0, 1] j)} := (rfl)

/-- Positive LCP example over `ZMod 2`: `binaryCRTCode` and the code of `binaryCRTCompSubmodule`
form a linear complementary pair in `Fin 6 → ZMod 2`. -/
theorem isCompl_binaryCRTCode :
    IsCompl binaryCRTCode (qtCodeOfSubmodule (ZMod 2) 3 2 (1 : ZMod 2) binaryCRTCompSubmodule) := by
  rw [binaryCRTCode_def, isCompl_qtCodeOfSubmodule_iff_forall_disjoint_and_finrank_add
    binaryCRTFactors_irreducible binaryCRTFactors_pairwise_isCoprime binaryCRTFactors_prod]
  intro i
  have _ := isMaximal_span_singleton_of_irreducible (binaryCRTFactors_irreducible i)
  let _ : Field ((ZMod 2)[X] ⧸ Ideal.span ({binaryCRTFactors i} : Set (ZMod 2)[X])) :=
    Ideal.Quotient.field _
  refine ⟨Submodule.disjoint_def.mpr fun w hwM hwN ↦ ?_, ?_⟩
  · rw [binaryCRTSubmodule_def, qtConstituent_span_singleton_mk,
      Submodule.mem_span_singleton] at hwM
    rw [binaryCRTCompSubmodule_def, qtConstituent_span_singleton_mk,
      Submodule.mem_span_singleton] at hwN
    obtain ⟨a, ha⟩ := hwM; obtain ⟨b, hb⟩ := hwN
    have h0 := congr_fun (ha.trans hb.symm) 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, map_one, map_zero,
      mul_one, mul_zero] at h0
    rw [h0, zero_smul] at ha; exact ha.symm
  · rw [binaryCRTSubmodule_def, binaryCRTCompSubmodule_def,
      binaryCRT_span_singleton_finrank i ![1, X] 0 rfl,
      binaryCRT_span_singleton_finrank i ![0, 1] 1 rfl]

/-- Submodule generated by `(1, 1)`, colliding with `binaryCRTSubmodule` at `X - 1`. -/
noncomputable def binaryCRTBadSubmodule :
    Submodule ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
      (Fin 2 → ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))) :=
  Submodule.span _
    {fun j : Fin 2 ↦ Ideal.Quotient.mk (Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
      (![1, 1] j)}

/-- Defining equation for `binaryCRTBadSubmodule`. -/
theorem binaryCRTBadSubmodule_def :
    binaryCRTBadSubmodule = Submodule.span _
      {fun j : Fin 2 ↦ Ideal.Quotient.mk (Ideal.span ({X ^ 3 - C (1 : ZMod 2)} : Set (ZMod 2)[X]))
        (![1, 1] j)} := (rfl)

/-- `binaryCRTCode` and the code of `binaryCRTBadSubmodule` fail to form a linear complementary
pair because they intersect nontrivially at factor `0` (`X - 1`). -/
theorem not_isCompl_binaryCRTCode_bad :
    ¬ IsCompl binaryCRTCode
      (qtCodeOfSubmodule (ZMod 2) 3 2 (1 : ZMod 2) binaryCRTBadSubmodule) := by
  rw [binaryCRTCode_def, isCompl_qtCodeOfSubmodule_iff_forall_qtConstituent
    binaryCRTFactors_pairwise_isCoprime binaryCRTFactors_prod]
  intro h
  have hmem1 : (![1, 1] : Fin 2 → (ZMod 2)[X] ⧸
      Ideal.span ({binaryCRTFactors 0} : Set (ZMod 2)[X])) ∈
      qtConstituent (dvd_of_prod_eq binaryCRTFactors_prod 0) binaryCRTSubmodule := by
    rw [binaryCRTSubmodule_def, qtConstituent_span_singleton_mk]
    refine Submodule.mem_span_singleton.mpr ⟨1, funext fun j ↦ ?_⟩
    fin_cases j
    · simp
    · change 1 * Ideal.Quotient.mk _ X = 1
      rw [one_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
        Ideal.mem_span_singleton, binaryCRTFactors_def]; exact dvd_rfl
  have hmem2 : (![1, 1] : Fin 2 → (ZMod 2)[X] ⧸
      Ideal.span ({binaryCRTFactors 0} : Set (ZMod 2)[X])) ∈
      qtConstituent (dvd_of_prod_eq binaryCRTFactors_prod 0) binaryCRTBadSubmodule := by
    rw [binaryCRTBadSubmodule_def, qtConstituent_span_singleton_mk]
    exact Submodule.mem_span_singleton.mpr ⟨1, funext fun j ↦ by fin_cases j <;> simp⟩
  have hbot0 := congr_fun ((Submodule.eq_bot_iff _).mp (h 0).disjoint.eq_bot _ ⟨hmem1, hmem2⟩) 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at hbot0
  exact Ideal.Quotient.zero_ne_one_iff.mpr
    (isMaximal_span_singleton_of_irreducible (binaryCRTFactors_irreducible 0)).ne_top hbot0.symm

end ConcreteExample

end InformationTheory
