module

public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Universal Macaulay Resultant, Projective Zero-Locus Theorem, and Absolute Irreducibility

Constructs the universal Macaulay resultant `univResultant` over `ℤ` and its ring-polymorphic
specialization `multivariateResultant`, proves the projective zero-locus theorem over arbitrary
algebraically closed fields, identifies the linear case $d_i = 1$ with the classical $n \times n$
determinant, and establishes absolute irreducibility in characteristic zero.

## Main definitions

* `PaperLib.MvPolynomial.univResultant`, `PaperLib.MvPolynomial.multivariateResultant`.

## Main results

* `PaperLib.MvPolynomial.irreducible_univResultant`,
  `PaperLib.MvPolynomial.ker_resultantIncHom_int`,
  `PaperLib.MvPolynomial.univResultant_dvd_det_macaulayMatrix`,
  `PaperLib.MvPolynomial.evalResultantCoeffs_X_pow_univResultant`.
* `PaperLib.MvPolynomial.multivariateResultant_def`,
  `PaperLib.MvPolynomial.map_multivariateResultant`,
  `PaperLib.MvPolynomial.multivariateResultant_X_pow`,
  `PaperLib.MvPolynomial.multivariateResultant_dvd_det_macaulayMatrix`,
  `PaperLib.MvPolynomial.multivariateResultant_eq_zero_of_isUnit_lastIdx`.
* `PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff`: over any algebraically closed field
  $K$, `multivariateResultant hn hd F = 0` for homogeneous forms $F_i$ of degrees $d_i \ge 1$ if
  and only if $F_0, \dots, F_{n - 1}$ share a nonzero common zero in $K^n$.
* `PaperLib.MvPolynomial.univResultant_one_eq_det`,
  `PaperLib.MvPolynomial.multivariateResultant_one_eq_det`: agreement of the degree-$1$ resultant
  with the linear coefficient determinant.
* `PaperLib.MvPolynomial.ker_resultantIncHom_field`,
  `PaperLib.MvPolynomial.irreducible_map_univResultant`: kernel generation and absolute
  irreducibility of `univResultant` over any field of characteristic zero.

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge University Press, 1916,
  `doi:10.3792/chmm/1263317740`.
* J.-P. Jouanolou, *Le formalisme du résultant*, Adv. Math. 90 (1991), 117–263,
  `doi:10.1016/0001-8708(91)90031-2`.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, `doi:10.1007/978-0-8176-4771-1`.
* D. A. Cox, J. Little, and D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Graduate Texts in
  Mathematics 185, Springer, 2005, `doi:10.1007/b138611`.
* Projesh Nath Choudhury, Krushnachandra Panigrahy, *Positivity of GCD tensors and their
  determinants*, arXiv:2506.24053 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Universal resultant via minimal polynomial and Gauss's lemma -/

section UniversalResultant

private noncomputable def resultantPolySplitEquiv {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (R : Type*) [CommSemiring R] :
    MvPolynomial (ResultantVar n d) R ≃ₐ[R]
      Polynomial (MvPolynomial (ResultantBaseVar hn d) R) :=
  (renameEquiv R (resultantVarEquivOption hn d)).trans (optionEquivLeft R (ResultantBaseVar hn d))

private lemma resultantPolySplitEquiv_X_last {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (R : Type*) [CommSemiring R] :
    resultantPolySplitEquiv hn d R (X (lastCornerVar hn d)) = Polynomial.X := by
  simp [resultantPolySplitEquiv]

private lemma resultantPolySplitEquiv_X_base {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (R : Type*) [CommSemiring R] (v : ResultantBaseVar hn d) :
    resultantPolySplitEquiv hn d R (X v.val) = Polynomial.C (X v) := by
  simp [resultantPolySplitEquiv, v.property]

private lemma map_resultantPolySplitEquiv {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (P : MvPolynomial (ResultantVar n d) R) :
    (resultantPolySplitEquiv hn d R P).map (MvPolynomial.map φ) =
      resultantPolySplitEquiv hn d S (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [map_C, show resultantPolySplitEquiv hn d R (C r) = Polynomial.C (C r) by
      simp [resultantPolySplitEquiv], show resultantPolySplitEquiv hn d S (C (φ r)) =
      Polynomial.C (C (φ r)) by simp [resultantPolySplitEquiv], Polynomial.map_C, map_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, map_X, map_mul, hp]; congr 1
    by_cases hv : v = lastCornerVar hn d
    · subst hv; simp [resultantPolySplitEquiv_X_last]
    · simp [resultantPolySplitEquiv_X_base hn d R ⟨v, hv⟩,
        resultantPolySplitEquiv_X_base hn d S ⟨v, hv⟩]

private lemma resultantIncHom_symm_split {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (R : Type*) [CommRing R] (Q : Polynomial (MvPolynomial (ResultantBaseVar hn d) R)) :
    resultantIncHom hn d R ((resultantPolySplitEquiv hn d R).symm Q) =
      Polynomial.eval₂ (resultantBaseIncHom hn d R).toRingHom
        (chartCornerFormula hn d R (lastIdx hn)) Q := by
  let lhs := (resultantIncHom hn d R).toRingHom.comp (resultantPolySplitEquiv hn d R).symm.toRingHom
  let rhs := Polynomial.eval₂RingHom (resultantBaseIncHom hn d R).toRingHom
    (chartCornerFormula hn d R (lastIdx hn))
  suffices lhs = rhs from RingHom.congr_fun this Q
  apply Polynomial.ringHom_ext'
  · apply MvPolynomial.ringHom_ext
    · intro r; change resultantIncHom hn d R
          ((resultantPolySplitEquiv hn d R).symm (Polynomial.C (C r))) =
        Polynomial.eval₂ _ _ (Polynomial.C (C r))
      rw [show (resultantPolySplitEquiv hn d R).symm (Polynomial.C (C r)) = C r by
        simp [resultantPolySplitEquiv]]; simp [MvPolynomial.algebraMap_eq]
    · intro v; change resultantIncHom hn d R
          ((resultantPolySplitEquiv hn d R).symm (Polynomial.C (X v))) =
        Polynomial.eval₂ _ _ (Polynomial.C (X v))
      rw [show (resultantPolySplitEquiv hn d R).symm (Polynomial.C (X v)) = X v.val by
        simp [resultantPolySplitEquiv]]; simp
  · change resultantIncHom hn d R ((resultantPolySplitEquiv hn d R).symm Polynomial.X) =
      Polynomial.eval₂ _ _ Polynomial.X
    rw [show (resultantPolySplitEquiv hn d R).symm Polynomial.X = X (lastCornerVar hn d) by
      simp [resultantPolySplitEquiv]]
    rw [show lastCornerVar hn d = ⟨lastIdx hn, cornerMonomial hn d (lastIdx hn)⟩ from
      Sigma.ext (fst_lastCornerVar hn d) (heq_of_eq (snd_lastCornerVar hn d)),
      resultantIncHom_X_corner, Polynomial.eval₂_X]

private lemma irreducible_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (ha : Irreducible a) : Irreducible (e a) := by
  refine ⟨fun hu ↦ ha.not_isUnit (by simpa using hu.map e.symm.toRingHom), fun x y hxy ↦ ?_⟩
  rcases ha.isUnit_or_isUnit (by simpa [map_mul] using congrArg e.symm hxy) with hx | hy
  · left; simpa using hx.map e.toRingHom
  · right; simpa using hy.map e.toRingHom

private noncomputable def mvPolyFracBaseHom (σ R : Type*) [CommRing R] [IsDomain R] :
    FractionRing (MvPolynomial σ R) →+* FractionRing (MvPolynomial σ (FractionRing R)) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial σ (FractionRing R))
      (FractionRing (MvPolynomial σ (FractionRing R)))).comp
      (MvPolynomial.map (algebraMap R (FractionRing R))))
    ((IsFractionRing.injective _ _).comp
      (MvPolynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))))

private lemma mvPolyFracBaseHom_algebraMap {σ R : Type*} [CommRing R] [IsDomain R]
    (p : MvPolynomial σ R) :
    mvPolyFracBaseHom σ R (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) p) =
      algebraMap (MvPolynomial σ (FractionRing R))
        (FractionRing (MvPolynomial σ (FractionRing R)))
        (MvPolynomial.map (algebraMap R (FractionRing R)) p) :=
  IsFractionRing.lift_algebraMap _ p

private noncomputable def mvPolyFracBaseEquiv (σ R : Type*) [CommRing R] [IsDomain R] :
    FractionRing (MvPolynomial σ R) ≃+* FractionRing (MvPolynomial σ (FractionRing R)) :=
  RingEquiv.ofBijective (mvPolyFracBaseHom σ R) ⟨(mvPolyFracBaseHom σ R).injective, by
    let K₀ := FractionRing R; let E := FractionRing (MvPolynomial σ R)
    let E₀ := FractionRing (MvPolynomial σ K₀)
    let S : Subfield E₀ := (mvPolyFracBaseHom σ R).fieldRange
    have hmem_R : ∀ r : R, algebraMap (MvPolynomial σ K₀) E₀ (C (algebraMap R K₀ r)) ∈ S :=
      fun r ↦ ⟨algebraMap (MvPolynomial σ R) E (C r), by
        change mvPolyFracBaseHom σ R _ = _; rw [mvPolyFracBaseHom_algebraMap, map_C]⟩
    have hK₀ : ∀ t : K₀, algebraMap (MvPolynomial σ K₀) E₀ (C t) ∈ S := fun t ↦ by
      obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective R t
      have hden_ne : algebraMap R K₀ den ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden
      have hC_ne : algebraMap (MvPolynomial σ K₀) E₀ (C (algebraMap R K₀ den)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          (fun h0 ↦ hden_ne (C_injective _ K₀ (h0.trans (map_zero C).symm)))
      have hinv : algebraMap (MvPolynomial σ K₀) E₀ (C (algebraMap R K₀ den)⁻¹) =
          (algebraMap (MvPolynomial σ K₀) E₀ (C (algebraMap R K₀ den)))⁻¹ :=
        mul_left_cancel₀ hC_ne (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ hden_ne, map_one,
          map_one, mul_inv_cancel₀ hC_ne])
      rw [div_eq_mul_inv, map_mul, map_mul, hinv]
      exact S.mul_mem (hmem_R num) (S.inv_mem (hmem_R den))
    have hpoly : ∀ p : MvPolynomial σ K₀, algebraMap _ E₀ p ∈ S := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C t => exact hK₀ t
      | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
      | mul_X a v ha =>
        rw [map_mul]; exact S.mul_mem ha ⟨algebraMap (MvPolynomial σ R) E (X v), by
          change mvPolyFracBaseHom σ R _ = _; rw [mvPolyFracBaseHom_algebraMap, map_X]⟩
    intro y; obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ K₀) y
    exact S.div_mem (hpoly num) (hpoly den)⟩

private lemma mvPolyFracBaseEquiv_algebraMap {σ R : Type*} [CommRing R] [IsDomain R]
    (p : MvPolynomial σ R) :
    mvPolyFracBaseEquiv σ R (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) p) =
      algebraMap (MvPolynomial σ (FractionRing R))
        (FractionRing (MvPolynomial σ (FractionRing R)))
        (MvPolynomial.map (algebraMap R (FractionRing R)) p) :=
  mvPolyFracBaseHom_algebraMap p

private noncomputable def rawResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CharZero R] : MvPolynomial (ResultantVar n d) R :=
  let B := MvPolynomial (ResultantBaseVar hn d) R
  let _ : NormalizedGCDMonoid B := Nonempty.some inferInstance
  let E := FractionRing B; let K₀ := FractionRing R
  let _ : CharZero K₀ := charZero_of_injective_algebraMap (IsFractionRing.injective R K₀)
  let L₀ := FractionRing (MvPolynomial (ResultantIncVar hn d) K₀)
  let _ : Algebra E L₀ := ((resultantBaseIncFracHom hn hd K₀).comp
    (mvPolyFracBaseEquiv (ResultantBaseVar hn d) R).toRingHom).toAlgebra
  let α : L₀ := ((algebraMap _ L₀).comp (MvPolynomial.map (algebraMap R K₀)))
    (chartCornerFormula hn d R (lastIdx hn))
  (resultantPolySplitEquiv hn d R).symm
    (IsLocalization.integerNormalization (nonZeroDivisors B) (minpoly E α)).primPart

private lemma rawResultant_spec {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CharZero R] :
    Irreducible (rawResultant hn hd R) ∧
    RingHom.ker (resultantIncHom hn d R).toRingHom = Ideal.span {rawResultant hn hd R} ∧
    (let B := MvPolynomial (ResultantBaseVar hn d) R; let E := FractionRing B
     ∃ (μ : Polynomial E) (u : E), μ.Monic ∧ Irreducible μ ∧ u ≠ 0 ∧
       (resultantPolySplitEquiv hn d R (rawResultant hn hd R)).map (algebraMap B E) =
         Polynomial.C u * μ) := by
  let B := MvPolynomial (ResultantBaseVar hn d) R
  let _ : NormalizedGCDMonoid B := Nonempty.some inferInstance
  let E := FractionRing B; let K₀ := FractionRing R
  let _ : CharZero K₀ := charZero_of_injective_algebraMap (IsFractionRing.injective R K₀)
  let E₀ := FractionRing (MvPolynomial (ResultantBaseVar hn d) K₀)
  let L₀ := FractionRing (MvPolynomial (ResultantIncVar hn d) K₀)
  let eE : E ≃+* E₀ := mvPolyFracBaseEquiv (ResultantBaseVar hn d) R
  let φEL : E →+* L₀ := (resultantBaseIncFracHom hn hd K₀).comp eE.toRingHom
  let _ : Algebra E L₀ := φEL.toAlgebra
  have halg : algebraMap E L₀ = φEL := rfl
  let ιI : MvPolynomial (ResultantIncVar hn d) R →+* L₀ :=
    (algebraMap _ L₀).comp (MvPolynomial.map (algebraMap R K₀))
  have hιI_inj : Function.Injective ιI := (IsFractionRing.injective _ _).comp
    (MvPolynomial.map_injective _ (IsFractionRing.injective R K₀))
  let α : L₀ := ιI (chartCornerFormula hn d R (lastIdx hn))
  have hα_int : IsIntegral E α := by
    let alg₀ : Algebra E₀ L₀ := (resultantBaseIncFracHom hn hd K₀).toAlgebra
    obtain ⟨p, hp_monic, hp_eval⟩ := (@Algebra.IsIntegral.of_finite E₀ L₀ _ _ alg₀
      (finite_fractionRing_resultantIncVar hn hd K₀)).isIntegral α
    refine ⟨p.map eE.symm.toRingHom, hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, halg, show φEL.comp eE.symm.toRingHom =
      resultantBaseIncFracHom hn hd K₀ from RingHom.ext fun _ ↦ by simp [φEL]]; exact hp_eval
  let μ : Polynomial E := minpoly E α
  have hμ_monic : μ.Monic := minpoly.monic hα_int
  have hμ_irred : Irreducible μ := minpoly.irreducible hα_int
  let M_norm := IsLocalization.integerNormalization (nonZeroDivisors B) μ
  let P_prim := M_norm.primPart
  have hraw_eq : rawResultant hn hd R = (resultantPolySplitEquiv hn d R).symm P_prim := rfl
  obtain ⟨c, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) μ
  have hc_ne : algebraMap B E c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc_mem
  have hM_map : M_norm.map (algebraMap B E) = Polynomial.C (algebraMap B E c) * μ := by
    rwa [Algebra.smul_def, IsScalarTower.algebraMap_apply B E (Polynomial E),
      Polynomial.algebraMap_eq] at hc_eq
  have hM_ne : M_norm ≠ 0 := fun h0 ↦ mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne)
    hμ_monic.ne_zero ((h0 ▸ hM_map).symm.trans (Polynomial.map_zero (algebraMap B E)))
  have hM_fac : M_norm = Polynomial.C M_norm.content * P_prim := M_norm.eq_C_content_mul_primPart
  have hcont_ne : algebraMap B E M_norm.content ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective B E)).mpr (Polynomial.content_eq_zero_iff.not.mpr hM_ne)
  let u : E := algebraMap B E c * (algebraMap B E M_norm.content)⁻¹
  have hu_ne : u ≠ 0 := mul_ne_zero hc_ne (inv_ne_zero hcont_ne)
  have hP_map : P_prim.map (algebraMap B E) = Polynomial.C u * μ :=
    mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcont_ne) (by
      have h1 := congrArg (Polynomial.map (algebraMap B E)) hM_fac
      rw [hM_map, Polynomial.map_mul, Polynomial.map_C] at h1; rw [← h1]
      simp only [u, ← mul_assoc, ← Polynomial.C_mul]
      rw [mul_right_comm, mul_inv_cancel₀ hcont_ne, one_mul])
  have hP_prim : P_prim.IsPrimitive := M_norm.isPrimitive_primPart
  have hunit_Cu : IsUnit (Polynomial.C u) := Polynomial.isUnit_C.mpr hu_ne.isUnit
  have hP_irred : Irreducible P_prim := by
    rw [hP_prim.irreducible_iff_irreducible_map_fraction_map (K := E), hP_map]
    exact (associated_unit_mul_left _ _ hunit_Cu).irreducible_iff.mpr hμ_irred
  have hR_irred : Irreducible (rawResultant hn hd R) :=
    hraw_eq ▸ irreducible_of_ringEquiv (resultantPolySplitEquiv hn d R).symm.toRingEquiv hP_irred
  have hbase_comm : ∀ b : B,
      algebraMap E L₀ (algebraMap B E b) = ιI (resultantBaseIncHom hn d R b) := fun b ↦ by
    change resultantBaseIncFracHom hn hd K₀
        (mvPolyFracBaseEquiv (ResultantBaseVar hn d) R (algebraMap B E b)) =
      ιI (resultantBaseIncHom hn d R b)
    rw [mvPolyFracBaseEquiv_algebraMap, resultantBaseIncFracHom_algebraMap,
      ← map_resultantBaseIncHom]; rfl
  have hker : RingHom.ker (resultantIncHom hn d R).toRingHom =
      Ideal.span {rawResultant hn hd R} := by
    ext P; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    let Q := resultantPolySplitEquiv hn d R P
    have hPQ : P = (resultantPolySplitEquiv hn d R).symm Q :=
      ((resultantPolySplitEquiv hn d R).symm_apply_apply P).symm
    have hdvd_iff : rawResultant hn hd R ∣ P ↔ P_prim ∣ Q := by
      rw [hraw_eq, hPQ]; exact map_dvd_iff (resultantPolySplitEquiv hn d R).symm.toRingEquiv
    rw [hdvd_iff, hPQ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, resultantIncHom_symm_split,
      ← map_eq_zero_iff ιI hιI_inj, show ιI (Polynomial.eval₂ (resultantBaseIncHom hn d R).toRingHom
        (chartCornerFormula hn d R (lastIdx hn)) Q) = Polynomial.aeval α (Q.map (algebraMap B E)) by
          rw [Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
          congr 1; exact RingHom.ext fun b ↦ (hbase_comm b).symm,
      ← minpoly.dvd_iff, hP_prim.dvd_iff_fraction_map_dvd_fraction_map E, hP_map]
    exact (associated_unit_mul_left _ _ hunit_Cu).dvd_iff_dvd_left.symm
  refine ⟨hR_irred, hker, μ, u, hμ_monic, hμ_irred, hu_ne, ?_⟩
  rw [hraw_eq, AlgEquiv.apply_symm_apply, hP_map]

private lemma map_comp_intCast_univHomogPoly {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hF : ∀ i, (F i).IsHomogeneous (d i)) (i : Fin n) :
    MvPolynomial.map
      ((evalResultantCoeffs (d := d) F).toRingHom.comp (MvPolynomial.map (Int.castRingHom R)))
      (univHomogPoly n d ℤ i) = F i := by
  rw [show MvPolynomial.map
      ((evalResultantCoeffs (d := d) F).toRingHom.comp (MvPolynomial.map (Int.castRingHom R)))
      (univHomogPoly n d ℤ i) =
      MvPolynomial.map (evalResultantCoeffs (d := d) F) (univHomogPoly n d R i) by
    ext α; rw [coeff_map, coeff_map, coeff_univHomogPoly, coeff_univHomogPoly]; split_ifs <;> simp,
    map_evalResultantCoeffs_univHomogPoly F (hF i)]

/-- The **universal Macaulay resultant** in `MvPolynomial (ResultantVar n d) ℤ` for `1 ≤ n` and
positive degrees `hd : ∀ i, 1 ≤ d i`, sign-normalized to evaluate to `+1` at the pure-power
diagonal system $F_i = X_i^{d_i}$. -/
noncomputable def univResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) : MvPolynomial (ResultantVar n d) ℤ :=
  C (evalResultantCoeffs (d := d) (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)
      (rawResultant hn hd ℤ)) * rawResultant hn hd ℤ

private lemma evalResultantCoeffs_X_pow_det_macaulayMatrix {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    evalResultantCoeffs (d := d) (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)
      (macaulayMatrix hd (univHomogPoly n d ℤ)).det = 1 := by
  change (evalResultantCoeffs (d := d) _).toRingHom _ = 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_macaulayMatrix, show
    (fun i : Fin n ↦ MvPolynomial.map (evalResultantCoeffs (d := d)
      (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ d j)).toRingHom (univHomogPoly n d ℤ i)) =
      fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i from
    _root_.funext fun i ↦ by
      rw [AlgHom.toRingHom_eq_coe]
      exact map_evalResultantCoeffs_univHomogPoly _ (isHomogeneous_X_pow i (d i)),
    det_macaulayMatrix_X_pow]

private lemma isUnit_eval_X_pow_rawResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    IsUnit (evalResultantCoeffs (d := d) (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)
      (rawResultant hn hd ℤ)) := by
  have hmem : (macaulayMatrix hd (univHomogPoly n d ℤ)).det ∈
      RingHom.ker (resultantIncHom hn d ℤ).toRingHom :=
    resultantIncHom_det_macaulayMatrix_eq_zero hn hd ℤ
  rw [(rawResultant_spec hn hd ℤ).2.1, Ideal.mem_span_singleton] at hmem
  have hdvd := map_dvd (evalResultantCoeffs (d := d)
    (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)) hmem
  rw [evalResultantCoeffs_X_pow_det_macaulayMatrix hd] at hdvd
  exact isUnit_of_dvd_one hdvd

private lemma associated_rawResultant_univResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) : Associated (rawResultant hn hd ℤ) (univResultant hn hd) :=
  (associated_unit_mul_left _ _ ((isUnit_eval_X_pow_rawResultant hn hd).map C)).symm

/-- `univResultant hn hd` is irreducible in `MvPolynomial (ResultantVar n d) ℤ`. -/
theorem irreducible_univResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) : Irreducible (univResultant hn hd) :=
  (associated_rawResultant_univResultant hn hd).irreducible (rawResultant_spec hn hd ℤ).1

/-- The kernel of `resultantIncHom hn d ℤ` is generated by `univResultant hn hd`. -/
theorem ker_resultantIncHom_int {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) :
    RingHom.ker (resultantIncHom hn d ℤ).toRingHom = Ideal.span {univResultant hn hd} := by
  rw [(rawResultant_spec hn hd ℤ).2.1]
  exact Ideal.span_singleton_eq_span_singleton.mpr (associated_rawResultant_univResultant hn hd)

/-- `univResultant hn hd` divides the universal Macaulay matrix determinant over `ℤ`. -/
theorem univResultant_dvd_det_macaulayMatrix {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) : univResultant hn hd ∣ (macaulayMatrix hd (univHomogPoly n d ℤ)).det := by
  rw [← Ideal.mem_span_singleton, ← ker_resultantIncHom_int hn hd]
  exact resultantIncHom_det_macaulayMatrix_eq_zero hn hd ℤ

/-- At the pure-power system $F_i = X_i^{d_i}$, `univResultant hn hd` evaluates to `1`. -/
@[simp, grind =] theorem evalResultantCoeffs_X_pow_univResultant {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) :
    evalResultantCoeffs (d := d) (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)
      (univResultant hn hd) = 1 := by
  let ev := evalResultantCoeffs (d := d) (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)
  let r₀ := ev (rawResultant hn hd ℤ)
  change ev (C r₀ * rawResultant hn hd ℤ) = 1
  have hC : ev (C r₀) = r₀ := by simp [ev, evalResultantCoeffs_def]
  rw [map_mul, hC]; change r₀ * r₀ = 1
  rcases Int.isUnit_iff.mp (isUnit_eval_X_pow_rawResultant hn hd) with h1 | h1 <;>
    (change r₀ = _ at h1; rw [h1]; norm_num)

/-- The **multivariate resultant** of `F : Fin n → MvPolynomial (Fin n) R` with respect to degrees
`d : Fin n → ℕ` (`1 ≤ n`, `1 ≤ d i`), obtained by evaluating `univResultant hn hd` at the
degree-`d i` monomial coefficients of `F`. -/
@[expose] noncomputable def multivariateResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] (F : Fin n → MvPolynomial (Fin n) R) : R :=
  evalResultantCoeffs (d := d) F (MvPolynomial.map (Int.castRingHom R) (univResultant hn hd))

/-- Definitional unfolding of `multivariateResultant`. -/
theorem multivariateResultant_def {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] (F : Fin n → MvPolynomial (Fin n) R) :
    multivariateResultant hn hd F = evalResultantCoeffs (d := d) F
      (MvPolynomial.map (Int.castRingHom R) (univResultant hn hd)) := rfl

/-- Base-change functoriality of `multivariateResultant` along `φ : R →+* S`. -/
theorem map_multivariateResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Fin n → MvPolynomial (Fin n) R) :
    φ (multivariateResultant hn hd F) =
      multivariateResultant hn hd (fun i ↦ MvPolynomial.map φ (F i)) := by
  rw [multivariateResultant_def, multivariateResultant_def]
  let lhs := φ.comp ((evalResultantCoeffs (d := d) F).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom R)))
  let rhs := (evalResultantCoeffs (d := d) (fun i ↦ MvPolynomial.map φ (F i))).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom S))
  suffices lhs = rhs from RingHom.congr_fun this (univResultant hn hd)
  apply MvPolynomial.ringHom_ext
  · intro c; simp [lhs, rhs]
  · intro v; simp [lhs, rhs, coeff_map]

/-- At the pure-power diagonal system $F_i = X_i^{d_i}$, `multivariateResultant` equals `1`. -/
@[simp, grind =] theorem multivariateResultant_X_pow {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (R : Type*) [CommRing R] :
    multivariateResultant hn hd (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) R) ^ d i) = 1 := by
  have h := map_multivariateResultant hn hd (Int.castRingHom R)
    (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)
  simp only [map_pow, map_X] at h
  rw [← h, multivariateResultant_def, show Int.castRingHom ℤ = RingHom.id ℤ from
    RingHom.ext fun _ ↦ Int.cast_id, MvPolynomial.map_id,
    evalResultantCoeffs_X_pow_univResultant, map_one]

/-- When each `F i` is homogeneous of degree `d i`, `multivariateResultant hn hd F` divides
`(macaulayMatrix hd F).det`. -/
theorem multivariateResultant_dvd_det_macaulayMatrix {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] {F : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    multivariateResultant hn hd F ∣ (macaulayMatrix hd F).det := by
  let ev := (evalResultantCoeffs (d := d) F).toRingHom.comp (MvPolynomial.map (Int.castRingHom R))
  have hdvd := map_dvd ev (univResultant_dvd_det_macaulayMatrix hn hd)
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, map_macaulayMatrix,
    _root_.funext (map_comp_intCast_univHomogPoly hF)] at hdvd

end UniversalResultant

/-! ### 2. Projective zero-locus characterization over algebraically closed fields -/

section ZeroLocusTheorem

private lemma eval_smul_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {m : ℕ} (hp : p.IsHomogeneous m) (c : R) (x : σ → R) :
    eval (c • x) p = c ^ m * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_deg : (∑ i ∈ s.support, s i) = m := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hp (mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hs_deg]; ring

private lemma evalResultantCoeffs_eq_zero_of_isUnit_lastIdx {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} {R : Type*} [CommRing R] {P : MvPolynomial (ResultantVar n d) R}
    (hP : resultantIncHom hn d R P = 0) {F : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) {x : Fin n → R}
    (hx_last : IsUnit (x (lastIdx hn))) (hx_root : ∀ i, eval x (F i) = 0) :
    evalResultantCoeffs (d := d) F P = 0 := by
  obtain ⟨u, hu⟩ := hx_last
  let y : Fin n → R := ((u⁻¹ : Rˣ) : R) • x
  have hy_last : y (lastIdx hn) = 1 := by simp [y, ← hu]
  have hy_root : ∀ i : Fin n, eval y (F i) = 0 := fun i ↦ by
    rw [eval_smul_of_isHomogeneous (hF i), hx_root i, mul_zero]
  let evInc : MvPolynomial (ResultantIncVar hn d) R →ₐ[R] R :=
    aeval (Sum.elim (fun j : Fin (n - 1) ↦ y ⟨j.val, by omega⟩)
      (fun w : ResultantOffCornerVar hn d ↦ (F w.val.1).coeff w.val.2.val))
  have hcomp : evInc.comp (resultantIncHom hn d R) = evalResultantCoeffs (d := d) F := by
    apply MvPolynomial.algHom_ext; intro v
    rw [AlgHom.comp_apply, evalResultantCoeffs_X]
    by_cases hv : v.2 = cornerMonomial hn d v.1
    · rcases v with ⟨i, β⟩; dsimp at hv ⊢; subst hv
      rw [resultantIncHom_X_corner]; dsimp only [evInc]; rw [aeval_chartCornerFormula]
      have h0 := hy_root i
      have hexp : eval y (F i) = ∑ m : HomogMonomial n (d i),
          (F i).coeff m.val * ∏ k : Fin n, y k ^ m.val k := by
        rw [eval_eq']
        refine (Finset.sum_bij'
          (fun m hm ↦ ⟨m, by
            rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hF i (mem_support_iff.mp hm)⟩)
          (fun m _ ↦ m.val) (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          (fun _ hm ↦ (Finset.mem_filter.mp hm).2)
          (fun _ _ ↦ rfl) (fun _ _ ↦ Subtype.ext rfl)
          (fun m _ ↦ rfl : ∀ m _, (F i).coeff m * ∏ k, y k ^ m k =
            (F i).coeff m * ∏ k, y k ^ m k)).trans
          (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ by
            rw [notMem_support_iff.mp (fun h ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
              zero_mul])
      rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (cornerMonomial hn d i))]
        at h0
      have hcorner1 : (∏ k : Fin n, y k ^ (cornerMonomial hn d i).val k) = 1 := by
        rw [Finset.prod_eq_single (lastIdx hn)]
        · simp [hy_last]
        · intro k _ hk; rw [coe_cornerMonomial, Finsupp.single_eq_of_ne hk, pow_zero]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      rw [hcorner1, mul_one] at h0; rw [eq_neg_of_add_eq_zero_left h0]; congr 1
      rw [Finset.sum_subtype (Finset.univ.erase (cornerMonomial hn d i))
        (p := fun m ↦ m ≠ cornerMonomial hn d i) (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Sum.elim_inr, Sum.elim_inl]; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lastIdx hn)),
        hy_last, one_pow, one_mul, ← Finset.prod_coe_sort (Finset.univ.erase (lastIdx hn))]
      refine Fintype.prod_equiv
        { toFun := fun j ↦ ⟨⟨j.val, by omega⟩,
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩⟩
          invFun := fun k ↦ ⟨k.val.val, by
            have hval : k.val.val ≠ n - 1 :=
                fun h ↦ (Finset.mem_erase.mp k.property).1 (Fin.ext h); omega⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) } _ _ fun _ ↦ rfl
    · rw [resultantIncHom_X_of_ne hn d R hv]; simp [evInc]
  rw [← hcomp, AlgHom.comp_apply, hP, map_zero]

/-- Over any commutative ring `R`, if `F` is a tuple of homogeneous polynomials of degrees
`d i ≥ 1` with a common root `x : Fin n → R` whose last coordinate `x (lastIdx hn)` is a unit in
`R`, then `multivariateResultant hn hd F = 0`. -/
theorem multivariateResultant_eq_zero_of_isUnit_lastIdx {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] {F : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) {x : Fin n → R} (hx_unit : IsUnit (x (lastIdx hn)))
    (hx_root : ∀ i, eval x (F i) = 0) : multivariateResultant hn hd F = 0 := by
  have hker : resultantIncHom hn d R (MvPolynomial.map (Int.castRingHom R) (univResultant hn hd)) =
      0 := by
    rw [← map_resultantIncHom]
    have h0 : (resultantIncHom hn d ℤ).toRingHom (univResultant hn hd) = 0 := by
      rw [← RingHom.mem_ker, ker_resultantIncHom_int hn hd]; exact Ideal.subset_span rfl
    change MvPolynomial.map _ ((resultantIncHom hn d ℤ).toRingHom _) = 0; rw [h0, map_zero]
  exact evalResultantCoeffs_eq_zero_of_isUnit_lastIdx hn hker hF hx_unit hx_root

private lemma evalResultantCoeffs_eq_zero_of_exists_root {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    {P : MvPolynomial (ResultantVar n d) K} (hP : resultantIncHom hn d K P = 0)
    {F : Fin n → MvPolynomial (Fin n) K} (hF : ∀ i, (F i).IsHomogeneous (d i))
    {x : Fin n → K} (hx_ne : x ≠ 0) (hx_root : ∀ i, eval x (F i) = 0) :
    evalResultantCoeffs (d := d) F P = 0 := by
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : Fin n, x p₁ ≠ 0 := by by_contra! hall; exact hx_ne (_root_.funext hall)
  let x_poly : Fin n → Polynomial K := fun k ↦
    (1 - Polynomial.X) * Polynomial.C (x k) + if k = lastIdx hn then Polynomial.X else 0
  have hx_eval : ∀ (t : K) (k : Fin n),
      (x_poly k).eval t = (1 - t) * x k + if k = lastIdx hn then t else 0 := fun t k ↦ by
    simp only [x_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]; split_ifs <;> simp
  have hx_eval_zero : ∀ k : Fin n, (x_poly k).eval 0 = x k := fun k ↦ by simp [hx_eval]
  have hxp1_ne : x_poly p₁ ≠ 0 :=
    fun h0 ↦ hp₁ (by simpa [hx_eval_zero] using congrArg (Polynomial.eval (0 : K)) h0)
  have hxlast_ne : x_poly (lastIdx hn) ≠ 0 := fun h0 ↦ by
    have h1 : (x_poly (lastIdx hn)).eval 1 = 1 := by rw [hx_eval, ite_eq_left rfl]; ring
    rw [h0, Polynomial.eval_zero] at h1; exact zero_ne_one h1
  let Dsum : ℕ := ∑ j : Fin n, d j
  have hd_le : ∀ i : Fin n, d i ≤ Dsum := fun i ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  let F_poly : Fin n → MvPolynomial (Fin n) (Polynomial K) := fun i ↦
    C (x_poly p₁ ^ d i) * (F i).map Polynomial.C -
      C (eval x_poly ((F i).map Polynomial.C)) * X p₁ ^ d i
  have hF_poly_hom : ∀ i : Fin n, (F_poly i).IsHomogeneous (d i) := fun i ↦
    (((hF i).map Polynomial.C).C_mul _).sub ((isHomogeneous_X_pow p₁ (d i)).C_mul _)
  let c_poly : Polynomial K := x_poly p₁ ^ Dsum
  let A_var : ResultantVar n d → Polynomial K := fun v ↦
    x_poly p₁ ^ (Dsum - d v.1) * (F_poly v.1).coeff v.2.val
  let N : ℕ := P.totalDegree
  let P_clear : Polynomial K := ∑ e ∈ P.support,
    Polynomial.C (P.coeff e) * c_poly ^ (N - e.degree) * ∏ v ∈ e.support, A_var v ^ e v
  have hP_clear_eval : ∀ (t : K) (w : ResultantVar n d → K),
      (∀ v, (A_var v).eval t = (c_poly.eval t) * w v) →
      P_clear.eval t = (c_poly.eval t) ^ N * aeval w P := fun t w hw ↦ by
    dsimp only [P_clear]; rw [← Polynomial.coe_evalRingHom, map_sum]
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_le : e.degree ≤ N :=
      Finset.le_sup (f := fun s : ResultantVar n d →₀ ℕ ↦ s.sum fun _ a ↦ a) he
    simp only [map_mul, map_pow, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C, hw,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply,
      aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, Finsupp.prod]
    calc P.coeff e * (c_poly.eval t) ^ (N - e.degree) *
            ((c_poly.eval t) ^ e.degree * ∏ v ∈ e.support, w v ^ e v)
        = ((c_poly.eval t) ^ (N - e.degree) * (c_poly.eval t) ^ e.degree) *
            (P.coeff e * ∏ v ∈ e.support, w v ^ e v) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel he_le]
  let G_poly : Polynomial K := x_poly p₁ * x_poly (lastIdx hn)
  have hGP_zero : G_poly * P_clear = 0 := Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_zero, Polynomial.eval_mul]
    by_cases hGt : G_poly.eval t = 0
    · rw [hGt, zero_mul]
    · suffices P_clear.eval t = 0 by rw [this, mul_zero]
      dsimp only [G_poly] at hGt; rw [Polynomial.eval_mul] at hGt
      have hct_ne : (x_poly p₁).eval t ≠ 0 := left_ne_zero_of_mul hGt
      let ct : K := (x_poly p₁).eval t; let xt : Fin n → K := fun k ↦ (x_poly k).eval t
      let Bt : Fin n → MvPolynomial (Fin n) K := fun i ↦
        C ((ct ^ d i)⁻¹) * MvPolynomial.map (Polynomial.evalRingHom t) (F_poly i)
      have hBt_root : ∀ i : Fin n, eval xt (Bt i) = 0 := fun i ↦ by
        rw [map_mul, eval_C, show eval xt (MvPolynomial.map (Polynomial.evalRingHom t) (F_poly i)) =
          (eval x_poly (F_poly i)).eval t by rw [← Polynomial.coe_evalRingHom, map_eval]; rfl,
          show eval x_poly (F_poly i) = 0 by simp [F_poly, mul_comm],
          Polynomial.eval_zero, mul_zero]
      have hBt_P : evalResultantCoeffs (d := d) Bt P = 0 :=
        evalResultantCoeffs_eq_zero_of_isUnit_lastIdx hn hP
          (fun i ↦ (((hF_poly_hom i).map _).C_mul _)) (right_ne_zero_of_mul hGt).isUnit hBt_root
      rw [hP_clear_eval t (fun v ↦ (Bt v.1).coeff v.2.val) fun v ↦ by
        simp only [A_var, Bt, c_poly, Polynomial.eval_mul, Polynomial.eval_pow, coeff_C_mul,
          coeff_map, Polynomial.coe_evalRingHom]
        change ct ^ (Dsum - d v.1) * _ = ct ^ Dsum * ((ct ^ d v.1)⁻¹ * _)
        rw [show ct ^ Dsum = ct ^ (Dsum - d v.1) * ct ^ d v.1 by
          rw [← pow_add, Nat.sub_add_cancel (hd_le v.1)], mul_assoc, ← mul_assoc (ct ^ d v.1),
          mul_inv_cancel₀ (pow_ne_zero _ hct_ne), one_mul],
        ← evalResultantCoeffs_def, hBt_P, mul_zero]
  have hev0 := congrArg (Polynomial.eval 0)
    ((mul_eq_zero.mp hGP_zero).resolve_left (mul_ne_zero hxp1_ne hxlast_ne))
  rw [Polynomial.eval_zero, hP_clear_eval 0 (fun v ↦ (F v.1).coeff v.2.val) fun v ↦ by
    have hev_F0 : (eval x_poly ((F v.1).map Polynomial.C)).eval 0 = 0 := by
      rw [← Polynomial.coe_evalRingHom, map_eval, MvPolynomial.map_map,
        show (Polynomial.evalRingHom (0 : K)).comp Polynomial.C = RingHom.id K by ext c; simp,
        MvPolynomial.map_id, show (Polynomial.evalRingHom 0 ∘ x_poly) = x from
          _root_.funext hx_eval_zero, hx_root v.1]
    simp only [A_var, F_poly, c_poly, Polynomial.eval_mul, Polynomial.eval_pow, hx_eval_zero,
      AddMonoidAlgebra.coeff_sub, sub_apply, Polynomial.eval_sub, coeff_C_mul, coeff_map,
      hev_F0, zero_mul, sub_zero, Polynomial.eval_C]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hd_le v.1)]] at hev0
  rw [evalResultantCoeffs_def]
  exact (mul_eq_zero.mp hev0).resolve_left (by
    simp only [c_poly, Polynomial.eval_pow, hx_eval_zero]
    exact pow_ne_zero N (pow_ne_zero Dsum hp₁))

section ForwardProj

attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicGeometry in
private theorem mem_toSpecCoeff_asIdeal_iff {R A : Type _} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (x : Proj 𝒜) (r : R) :
    r ∈ (Proj.toSpecCoeff 𝒜 x).asIdeal ↔ algebraMap R A r ∈ x.asHomogeneousIdeal.toIdeal := by
  rw [← not_iff_not]
  have h := Scheme.Hom.comp_preimage (Proj.toSpecZero 𝒜)
    (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) (PrimeSpectrum.basicOpen r)
  rw [SpecMap_preimage_basicOpen, CommRingCat.ofHom_apply,
    Proj.toSpecZero_preimage_basicOpen, SetLike.GradeZero.coe_algebraMap] at h
  change x ∈ Proj.toSpecCoeff 𝒜 ⁻¹ᵁ PrimeSpectrum.basicOpen r ↔
    x ∈ Proj.basicOpen 𝒜 (algebraMap R A r)
  rw [Proj.toSpecCoeff_def, h]

private theorem eval₂Hom_poly_homog {R F ι : Type*} [CommRing R] [CommRing F]
    (φ : R →+* F) (v : ι → F) {d : ℕ} {g : MvPolynomial ι R} (hg : g.IsHomogeneous d) :
    eval₂Hom (Polynomial.C.comp φ) (fun p ↦ Polynomial.C (v p) * Polynomial.X) g =
      Polynomial.C (eval v (MvPolynomial.map φ g)) * Polynomial.X ^ d := by
  conv_lhs => rw [g.as_sum, map_sum]
  rw [eval_map, eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_deg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hg (mem_support_iff.mp hm)
  rw [eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod, Polynomial.C_mul, mul_assoc]; congr 1
  have h1 : ∀ p ∈ m.support, (Polynomial.C (v p) * Polynomial.X) ^ m p =
      Polynomial.C (v p ^ m p) * Polynomial.X ^ m p := fun _ _ ↦ by rw [mul_pow, map_pow]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hm_deg]

private theorem ker_eval₂Hom_poly_isHomogeneous {R F ι : Type*} [CommRing R] [CommRing F]
    (φ : R →+* F) (v : ι → F) :
    (RingHom.ker (eval₂Hom (Polynomial.C.comp φ)
      (fun p ↦ Polynomial.C (v p) * Polynomial.X))).IsHomogeneous
      (homogeneousSubmodule ι R) := by
  let Φ : MvPolynomial ι R →+* Polynomial F :=
    eval₂Hom (Polynomial.C.comp φ) (fun p ↦ Polynomial.C (v p) * Polynomial.X)
  intro d f hf; rw [RingHom.mem_ker] at hf ⊢
  change Φ (DirectSum.decompose (homogeneousSubmodule ι R) f d : MvPolynomial ι R) = 0
  rw [show (DirectSum.decompose (homogeneousSubmodule ι R) f d : MvPolynomial ι R) =
    f.homogeneousComponent d from MvPolynomial.decomposition.decompose'_apply f d]
  by_cases hd : d < f.totalDegree + 1
  · have hcd := eval₂Hom_poly_homog φ v (homogeneousComponent_isHomogeneous d f)
    have hcoeff0 : (Φ f).coeff d = 0 := by rw [hf, Polynomial.coeff_zero]
    have hsum_coeff : (Φ f).coeff d = eval v (MvPolynomial.map φ (f.homogeneousComponent d)) := by
      conv_lhs => rw [← f.sum_homogeneousComponent, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]; rw [Finset.sum_eq_single d]
      · rw [hcd, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro k _ hne; rw [eval₂Hom_poly_homog φ v (homogeneousComponent_isHomogeneous k f),
          Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hne)]
      · exact fun h ↦ absurd (Finset.mem_range.mpr hd) h
    rw [hcd, ← hsum_coeff, hcoeff0, map_zero, zero_mul]
  · rw [homogeneousComponent_eq_zero d f (by omega), map_zero]

private lemma notMem_radical_map_fractionRing {σ R₀ : Type*} [CommRing R₀] [IsDomain R₀]
    {Q₀ : Ideal (MvPolynomial σ R₀)} [hQ₀ : Q₀.IsPrime]
    (hQ₀_disj : ∀ r : R₀, C r ∈ Q₀ → r = 0) {p₁ : σ} (hp₁ : X p₁ ∉ Q₀) :
    X p₁ ∉ (Q₀.map (MvPolynomial.map (algebraMap R₀ (FractionRing R₀)))).radical := by
  let k₀ := FractionRing R₀
  let ιPoly : MvPolynomial σ R₀ →+* MvPolynomial σ k₀ := MvPolynomial.map (algebraMap R₀ k₀)
  rintro ⟨m, hm⟩
  have hclear_poly : ∀ a : MvPolynomial σ k₀, ∃ d₀ ∈ nonZeroDivisors R₀, ∃ b : MvPolynomial σ R₀,
      algebraMap R₀ k₀ d₀ • a = ιPoly b := fun a ↦ by
    classical
    choose frac hfrac using fun e : σ →₀ ℕ ↦
      IsLocalization.surj (nonZeroDivisors R₀) (a.coeff e)
    let d₀ : R₀ := ∏ e ∈ a.support, (frac e).2.val
    let b : MvPolynomial σ R₀ := ∑ e ∈ a.support,
      monomial e ((frac e).1 * ∏ e' ∈ a.support.erase e, (frac e').2.val)
    refine ⟨d₀, Submonoid.prod_mem _ fun e _ ↦ (frac e).2.property, b, ?_⟩
    ext e; rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, coeff_map]
    by_cases he : e ∈ a.support
    · have hbe : b.coeff e = (frac e).1 * ∏ e' ∈ a.support.erase e, (frac e').2.val := by
        simp only [b, coeff_sum]; rw [Finset.sum_eq_single e]
        · simp [coeff_monomial]
        · intro e' _ hne; simp [coeff_monomial, hne.symm]
        · exact fun habs ↦ absurd he habs
      dsimp only [d₀]
      rw [hbe, ← Finset.mul_prod_erase a.support (fun e' ↦ (frac e').2.val) he, map_mul, map_mul,
        mul_right_comm, mul_comm (algebraMap R₀ k₀ _), hfrac e]
    · have hbe : b.coeff e = 0 := by
        simp only [b, coeff_sum]; refine Finset.sum_eq_zero fun e' he' ↦ ?_
        have hne : e' ≠ e := fun h ↦ he (h ▸ he'); simp [coeff_monomial, hne.symm]
      rw [hbe, map_zero, notMem_support_iff.mp he, mul_zero]
  have hspan : ∀ P ∈ Q₀.map ιPoly,
      ∃ d₀ ∈ nonZeroDivisors R₀, ∃ q ∈ Q₀, algebraMap R₀ k₀ d₀ • P = ιPoly q := fun P hP ↦ by
    rw [Ideal.map] at hP; refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨1, Submonoid.one_mem _, q, hq, by simp⟩
    · exact ⟨1, Submonoid.one_mem _, 0, Q₀.zero_mem, by simp⟩
    · rintro x y _ _ ⟨dx, hdx, qx, hqx, hxeq⟩ ⟨dy, hdy, qy, hqy, hyeq⟩
      refine ⟨dx * dy, Submonoid.mul_mem _ hdx hdy, C dy * qx + C dx * qy,
        Q₀.add_mem (Q₀.mul_mem_left _ hqx) (Q₀.mul_mem_left _ hqy), ?_⟩
      rw [map_mul, smul_add, mul_comm (algebraMap R₀ k₀ dx), mul_smul, hxeq,
        mul_comm (algebraMap R₀ k₀ dy), mul_smul, hyeq]; simp [ιPoly, Algebra.smul_def]
    · rintro a x _ ⟨dx, hdx, qx, hqx, hxeq⟩
      obtain ⟨da, hda, ba, haeq⟩ := hclear_poly a
      refine ⟨da * dx, Submonoid.mul_mem _ hda hdx, ba * qx, Q₀.mul_mem_left _ hqx, ?_⟩
      rw [smul_eq_mul, map_mul, ← smul_mul_smul_comm, haeq, hxeq, ← map_mul]
  obtain ⟨d₀, hd₀_mem, q, hq_mem, heq⟩ := hspan (X p₁ ^ m) hm
  have hprod_eq : C d₀ * X p₁ ^ m = q := MvPolynomial.map_injective _
    (IsFractionRing.injective R₀ k₀) (by simpa [ιPoly, Algebra.smul_def] using heq)
  rcases hQ₀.mem_or_mem (hprod_eq.symm ▸ hq_mem) with hd₀_Q | hpow_Q
  · exact nonZeroDivisors.ne_zero hd₀_mem (hQ₀_disj d₀ hd₀_Q)
  · exact hp₁ (hQ₀.mem_of_pow_mem m hpow_Q)

private theorem exists_root_of_multivariateResultant_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) {K : Type*} [Field K] [IsAlgClosed K]
    {F : Fin n → MvPolynomial (Fin n) K} (hF : ∀ i, (F i).IsHomogeneous (d i))
    (hres : multivariateResultant hn hd F = 0) :
    ∃ q : Fin n → K, q ≠ 0 ∧ ∀ i : Fin n, eval q (F i) = 0 := by
  let R_univ := MvPolynomial (ResultantVar n d) ℤ
  let A_ring := MvPolynomial (Fin n) R_univ
  let 𝒜 := homogeneousSubmodule (Fin n) R_univ
  have hsurj0 : Function.Surjective (algebraMap R_univ (𝒜 0)) := fun y ↦ by
    have hy : (y : A_ring) ∈ (Algebra.linearMap R_univ A_ring).range := by
      rw [← Submodule.one_eq_range, ← homogeneousSubmodule_zero (Fin n)]; exact y.property
    obtain ⟨r, hr⟩ := hy; exact ⟨r, Subtype.ext hr⟩
  have hClosedMap : IsClosedMap (AlgebraicGeometry.Proj.toSpecCoeff 𝒜) :=
    @AlgebraicGeometry.Scheme.Hom.isClosedMap _ _ (AlgebraicGeometry.Proj.toSpecCoeff 𝒜)
      (@AlgebraicGeometry.Proj.universallyClosed_toSpecCoeff R_univ A_ring _ _ _ 𝒜 _
        (TauCeti.GradedAlgebra.finiteType_gradeZero_left 𝒜)
        (Algebra.isIntegral_of_surjective hsurj0))
  let S_inc : Set A_ring := Set.range (univHomogPoly n d ℤ)
  let Z : Set (AlgebraicGeometry.Proj 𝒜) := ProjectiveSpectrum.zeroLocus 𝒜 S_inc
  let Φ_gen : A_ring →+* Polynomial (MvPolynomial (ResultantIncVar hn d) ℤ) :=
    eval₂Hom (Polynomial.C.comp (resultantIncHom hn d ℤ).toRingHom)
      (fun k ↦ Polynomial.C (chartVec hn d ℤ k) * Polynomial.X)
  have hI_hom : (RingHom.ker Φ_gen).IsHomogeneous 𝒜 :=
    ker_eval₂Hom_poly_isHomogeneous (resultantIncHom hn d ℤ).toRingHom (chartVec hn d ℤ)
  have hI_not_irrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⟨RingHom.ker Φ_gen, hI_hom⟩ := fun hle ↦ by
    have hX_mem : (X (lastIdx hn) : A_ring) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
      rw [HomogeneousIdeal.irrelevant_eq_span]
      exact Ideal.subset_span (Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Nat.one_pos,
        isHomogeneous_X R_univ (lastIdx hn)⟩⟩)
    have h0 : Φ_gen (X (lastIdx hn)) = 0 := hle hX_mem
    dsimp only [Φ_gen] at h0; rw [eval₂Hom_X', chartVec_lastIdx, map_one, one_mul] at h0
    exact Polynomial.X_ne_zero h0
  let x_gen : AlgebraicGeometry.Proj 𝒜 :=
    ⟨⟨RingHom.ker Φ_gen, hI_hom⟩, RingHom.ker_isPrime Φ_gen, hI_not_irrel⟩
  have hx_gen_Z : x_gen ∈ Z := (ProjectiveSpectrum.mem_zeroLocus 𝒜 x_gen S_inc).mpr (by
    rintro _ ⟨i, rfl⟩; change Φ_gen (univHomogPoly n d ℤ i) = 0
    rw [eval₂Hom_poly_homog _ _ (isHomogeneous_univHomogPoly n d ℤ i)]
    have h0 := eval_chartVec_map_resultantIncHom_univHomogPoly hn d ℤ i
    change eval (chartVec hn d ℤ)
      (MvPolynomial.map (resultantIncHom hn d ℤ).toRingHom (univHomogPoly n d ℤ i)) = 0 at h0
    rw [h0, map_zero, zero_mul])
  have hy_gen : (AlgebraicGeometry.Proj.toSpecCoeff 𝒜 x_gen).asIdeal =
      Ideal.span {univResultant hn hd} := by
    ext r; rw [mem_toSpecCoeff_asIdeal_iff, ← ker_resultantIncHom_int hn hd]
    change Φ_gen (C r) = 0 ↔ r ∈ RingHom.ker (resultantIncHom hn d ℤ).toRingHom
    rw [eval₂Hom_C, RingHom.comp_apply, Polynomial.C_eq_zero, RingHom.mem_ker]
  let evF : R_univ →+* K :=
    (evalResultantCoeffs (d := d) F).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))
  let _ : (RingHom.ker evF).IsPrime := RingHom.ker_isPrime evF
  let m_F : PrimeSpectrum R_univ := ⟨RingHom.ker evF, inferInstance⟩
  have hspec : AlgebraicGeometry.Proj.toSpecCoeff 𝒜 x_gen ⤳ m_F :=
    (PrimeSpectrum.le_iff_specializes _ m_F).mp (by
      change (AlgebraicGeometry.Proj.toSpecCoeff 𝒜 x_gen).asIdeal ≤ m_F.asIdeal
      rw [hy_gen, Ideal.span_singleton_le_iff_mem]; exact hres)
  obtain ⟨x, hxZ, hx_eq⟩ := hspec.mem_closed
    (hClosedMap Z (ProjectiveSpectrum.isClosed_zeroLocus 𝒜 S_inc)) ⟨x_gen, hx_gen_Z, rfl⟩
  let R₀ := R_univ ⧸ RingHom.ker evF
  let mkR₀ : R_univ →+* R₀ := Ideal.Quotient.mk (RingHom.ker evF)
  let πA : A_ring →+* MvPolynomial (Fin n) R₀ := MvPolynomial.map mkR₀
  have hπA_surj : Function.Surjective πA :=
    MvPolynomial.map_surjective mkR₀ Ideal.Quotient.mk_surjective
  have hker_πA : RingHom.ker πA ≤ x.asHomogeneousIdeal.toIdeal := fun f hf ↦ by
    rw [RingHom.mem_ker] at hf; rw [f.as_sum]; refine Ideal.sum_mem _ fun m _ ↦ ?_
    have hm_mk : mkR₀ (f.coeff m) = 0 := by
      have h := congrArg (fun P ↦ P.coeff m) hf; dsimp only [πA] at h; rw [coeff_map] at h; exact h
    have hm_ker : f.coeff m ∈ (AlgebraicGeometry.Proj.toSpecCoeff 𝒜 x).asIdeal := by
      rw [hx_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mp hm_mk
    rw [show monomial m (f.coeff m) = monomial m 1 * C (f.coeff m) by
      rw [mul_comm, C_mul_monomial, mul_one]]
    exact Ideal.mul_mem_left _ _ ((mem_toSpecCoeff_asIdeal_iff 𝒜 x (f.coeff m)).mp hm_ker)
  let Q₀ : Ideal (MvPolynomial (Fin n) R₀) := x.asHomogeneousIdeal.toIdeal.map πA
  have _ : Q₀.IsPrime := Ideal.map_isPrime_of_surjective (H := x.isPrime) hπA_surj hker_πA
  have hQ₀_comap : Q₀.comap πA = x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.comap_map_of_surjective πA hπA_surj]; exact sup_eq_left.mpr hker_πA
  have hQ₀_disj : ∀ r₀ : R₀, C r₀ ∈ Q₀ → r₀ = 0 := fun r₀ hr₀ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
    have hr_x : (C r : A_ring) ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [← hQ₀_comap, Ideal.mem_comap]; dsimp only [πA]; rwa [map_C]
    have hr_mF := (mem_toSpecCoeff_asIdeal_iff 𝒜 x r).mpr hr_x
    rw [hx_eq] at hr_mF; exact Ideal.Quotient.eq_zero_iff_mem.mpr hr_mF
  have hex_X : ∃ p₁ : Fin n, (X p₁ : MvPolynomial (Fin n) R₀) ∉ Q₀ := by
    by_contra! hall; apply x.not_irrelevant_le; rw [HomogeneousIdeal.irrelevant_le]
    intro m hm f hf; rw [f.as_sum]; refine Ideal.sum_mem _ fun s hs ↦ ?_
    have hs_deg : s.degree = m := by
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hf (mem_support_iff.mp hs)
    obtain ⟨p₁, hp₁⟩ := Finsupp.support_nonempty_iff.mpr
      (fun h0 : s = 0 ↦ by rw [h0, map_zero] at hs_deg; omega)
    have hle1 : Finsupp.single p₁ 1 ≤ s := fun k ↦ by
      by_cases hk : k = p₁
      · subst hk; rw [Finsupp.single_eq_same]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₁)
      · rw [Finsupp.single_eq_of_ne hk]; exact Nat.zero_le _
    have hp₁_x : (X p₁ : A_ring) ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [← hQ₀_comap, Ideal.mem_comap]; dsimp only [πA]; rw [map_X]; exact hall p₁
    rw [show monomial s (f.coeff s) = monomial (s - Finsupp.single p₁ 1) (f.coeff s) * X p₁ by
      rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle1]]
    exact Ideal.mul_mem_left _ _ hp₁_x
  obtain ⟨p₁, hp₁_not_Q₀⟩ := hex_X
  let k₀ := FractionRing R₀
  let ιk₀ : k₀ →+* K := IsFractionRing.lift (A := R₀) (K := k₀) (g := RingHom.kerLift evF)
    (RingHom.kerLift_injective evF)
  let _ : Algebra k₀ K := ιk₀.toAlgebra
  let Q_k : Ideal (MvPolynomial (Fin n) k₀) := Q₀.map (MvPolynomial.map (algebraMap R₀ k₀))
  have hp₁_not_rad : (X p₁ : MvPolynomial (Fin n) k₀) ∉ Q_k.radical :=
    notMem_radical_map_fractionRing hQ₀_disj hp₁_not_Q₀
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff] at hp₁_not_rad
  push Not at hp₁_not_rad; obtain ⟨q, hq_zl, hqp₁_ne⟩ := hp₁_not_rad
  refine ⟨q, fun h0 ↦ hqp₁_ne (by simp [h0]), fun i ↦ ?_⟩
  have h0 := (mem_zeroLocus_iff.mp hq_zl) _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem πA
    ((ProjectiveSpectrum.mem_zeroLocus 𝒜 x S_inc).mp hxZ ⟨i, rfl⟩)))
  have hcomp_evF : ((algebraMap k₀ K).comp (algebraMap R₀ k₀)).comp mkR₀ = evF :=
    RingHom.ext fun r ↦ by
      change ιk₀ (algebraMap R₀ k₀ (mkR₀ r)) = evF r; rw [IsFractionRing.lift_algebraMap]; rfl
  rwa [aeval_def, eval₂_eq_eval_map, MvPolynomial.map_map, MvPolynomial.map_map, hcomp_evF,
    map_comp_intCast_univHomogPoly hF i] at h0

end ForwardProj

/-- **Projective Zero-Locus Theorem for the Macaulay Resultant**: over any algebraically closed
field `K`, for `1 ≤ n`, positive degrees `hd : ∀ i, 1 ≤ d i`, and homogeneous polynomials
`F : Fin n → MvPolynomial (Fin n) K` of degrees `d i`, `multivariateResultant hn hd F = 0` if and
only if $F_0, \dots, F_{n - 1}$ have a nonzero common root in $K^n$. -/
theorem multivariateResultant_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {K : Type*} [Field K] [IsAlgClosed K]
    {F : Fin n → MvPolynomial (Fin n) K} (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    multivariateResultant hn hd F = 0 ↔
      ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i : Fin n, eval x (F i) = 0 := by
  refine ⟨exists_root_of_multivariateResultant_eq_zero hn hd hF, ?_⟩
  rintro ⟨x, hx_ne, hx_root⟩; rw [multivariateResultant_def]
  have hker : resultantIncHom hn d K
      (MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)) = 0 := by
    rw [← map_resultantIncHom]
    have h0 : (resultantIncHom hn d ℤ).toRingHom (univResultant hn hd) = 0 := by
      rw [← RingHom.mem_ker, ker_resultantIncHom_int hn hd]
      exact Ideal.subset_span (Set.mem_singleton _)
    change MvPolynomial.map _ ((resultantIncHom hn d ℤ).toRingHom _) = 0; rw [h0, map_zero]
  exact evalResultantCoeffs_eq_zero_of_exists_root hn hker hF hx_ne hx_root

end ZeroLocusTheorem

/-! ### 3. Linear case $d_i = 1$ and absolute irreducibility in characteristic zero -/

section LinearAndAbsIrred

private lemma det_linear_univHomogPoly_totalDegree_le (n : ℕ) (hd : ∀ _ : Fin n, 1 ≤ (1 : ℕ)) :
    (macaulayMatrix (d := fun _ ↦ 1) hd (univHomogPoly n (fun _ ↦ 1) ℤ)).det.totalDegree ≤ n := by
  rw [det_macaulayMatrix_linear_eq_det hd (univHomogPoly n (fun _ ↦ 1) ℤ), Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ ↦ ?_
  have hsign : ∀ p : MvPolynomial (ResultantVar n (fun _ ↦ 1)) ℤ,
      (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (ResultantVar n (fun _ ↦ 1)) ℤ) * p).totalDegree ≤
        p.totalDegree := fun p ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, totalDegree_neg]
  refine (hsign _).trans ((totalDegree_finsetProd Finset.univ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ ?_).trans (by simp)))
  rw [Matrix.of_apply, coeff_univHomogPoly, dite_eq_left (by simp), totalDegree_X]

/-- When all degrees equal `1`, `univResultant` equals the universal Macaulay matrix determinant
over `ℤ`. -/
theorem univResultant_one_eq_det {n : ℕ} (hn : 1 ≤ n) (hd : ∀ _ : Fin n, 1 ≤ (1 : ℕ)) :
    univResultant hn hd =
      (macaulayMatrix (d := fun _ ↦ 1) hd (univHomogPoly n (fun _ ↦ 1) ℤ)).det := by
  let R₁ := univResultant hn hd; let M_det := (macaulayMatrix (d := fun _ ↦ 1) hd
    (univHomogPoly n (fun _ ↦ 1) ℤ)).det
  obtain ⟨Q, hM_eq⟩ : R₁ ∣ M_det := univResultant_dvd_det_macaulayMatrix hn hd
  have hM_eval1 : evalResultantCoeffs (d := fun _ ↦ 1)
      (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ 1) M_det = 1 :=
    evalResultantCoeffs_X_pow_det_macaulayMatrix hd
  have hM_ne : M_det ≠ 0 :=
    fun h0 ↦ one_ne_zero (by rw [h0, map_zero] at hM_eval1; exact hM_eval1.symm)
  have hR₁_ne : R₁ ≠ 0 := left_ne_zero_of_mul (hM_eq ▸ hM_ne)
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hM_eq ▸ hM_ne)
  have hM_deg_le : M_det.totalDegree ≤ n := det_linear_univHomogPoly_totalDegree_le n hd
  let K := AlgebraicClosure ℚ
  let diagHom : MvPolynomial (ResultantVar n (fun _ ↦ 1)) ℤ →+* MvPolynomial (Fin n) K :=
    eval₂Hom (C.comp (Int.castRingHom K)) fun v ↦
      if v.2.val = Finsupp.single v.1 1 then X v.1 else 0
  let P_diag : MvPolynomial (Fin n) K := diagHom R₁
  have hP_diag_deg_le : P_diag.totalDegree ≤ R₁.totalDegree := by
    dsimp only [P_diag, diagHom]; conv_lhs => rw [R₁.as_sum]
    rw [map_sum]; refine totalDegree_finsetSum_le fun s hs ↦ ?_
    rw [eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; refine (totalDegree_finsetProd _ _).trans ?_
    have hterm_le : ∀ v ∈ s.support,
        ((if v.2.val = Finsupp.single v.1 1 then (X v.1 : MvPolynomial (Fin n) K) else 0) ^
          s v).totalDegree ≤ s v := fun v _ ↦ by
      refine (totalDegree_pow _ _).trans ?_; split_ifs <;> simp
    exact (Finset.sum_le_sum hterm_le).trans (le_totalDegree hs)
  have hP_diag_eval : ∀ c : Fin n → K,
      eval c P_diag = multivariateResultant hn hd (fun i ↦ C (c i) * X i) := fun c ↦ by
    rw [multivariateResultant_def]
    let lhs := (eval c).comp diagHom
    let rhs := (evalResultantCoeffs (d := fun _ ↦ 1) (fun i ↦ C (c i) * X i)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom K))
    suffices lhs = rhs from RingHom.congr_fun this R₁
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lhs, rhs, diagHom]
    · intro v; by_cases hv : v.2.val = Finsupp.single v.1 1
      · simp [lhs, rhs, diagHom, hv]
      · simp only [lhs, rhs, diagHom, RingHom.comp_apply, eval₂Hom_X', hv, ↓reduceIte, map_zero,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, evalResultantCoeffs_X, coeff_C_mul,
          coeff_X, mul_zero]
  have hP_diag_ne : P_diag ≠ 0 := fun h0 ↦ by
    have h1 := hP_diag_eval (fun _ ↦ 1); simp only [h0, map_zero, map_one, one_mul] at h1
    rw [show (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) K)) =
      fun i : Fin n ↦ (X i : MvPolynomial (Fin n) K) ^ 1 from
        _root_.funext fun _ ↦ (pow_one _).symm, multivariateResultant_X_pow] at h1
    exact zero_ne_one h1
  obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hP_diag_ne
  have hm₀_pos : ∀ i₀ : Fin n, 1 ≤ m₀ i₀ := fun i₀ ↦ by
    by_contra! hm₀0; have hm₀_z : m₀ i₀ = 0 := by omega
    let kill_i₀ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      aeval fun j ↦ if j = i₀ then 0 else X j
    have hkill_zero : kill_i₀ P_diag = 0 := MvPolynomial.funext fun c ↦ by
      rw [map_zero, show eval c (kill_i₀ P_diag) =
        eval (fun j ↦ if j = i₀ then 0 else c j) P_diag by
          dsimp only [kill_i₀]; rw [aeval_def, eval_eval₂]; congr 1
          exacts [RingHom.ext fun _ ↦ by simp, _root_.funext fun _ ↦ by split_ifs <;> simp],
        hP_diag_eval]
      have hhom : ∀ i : Fin n,
          (C (if i = i₀ then (0 : K) else c i) * X i : MvPolynomial (Fin n) K).IsHomogeneous 1 :=
        fun i ↦ (isHomogeneous_X K i).C_mul _
      let x₀ : Fin n → K := Pi.single i₀ 1
      have hx0_ne : x₀ ≠ 0 := fun h ↦ one_ne_zero (by
        have h1 := congrFun h i₀; dsimp only [x₀] at h1
        rwa [Pi.single_eq_same, Pi.zero_apply] at h1)
      refine (multivariateResultant_eq_zero_iff hn hd hhom).mpr ⟨x₀, hx0_ne, fun i ↦ ?_⟩
      rw [map_mul, eval_C, eval_X]
      by_cases hi : i = i₀
      · subst hi; rw [ite_eq_left rfl, zero_mul]
      · dsimp only [x₀]; rw [Pi.single_eq_of_ne hi, mul_zero]
    have hprod_z : ∀ {s : Fin n →₀ ℕ}, s i₀ = 0 →
        (s.prod fun j k ↦ (if j = i₀ then (0 : MvPolynomial (Fin n) K) else X j) ^ k) =
          monomial s 1 := fun {s} hsi ↦ by
      rw [monomial_eq, map_one, one_mul]; refine Finsupp.prod_congr fun j hj ↦ ?_
      rw [ite_eq_right (fun (h : j = i₀) ↦ Finsupp.mem_support_iff.mp hj (h ▸ hsi))]
    have hcoeff_kill : (kill_i₀ P_diag).coeff m₀ = P_diag.coeff m₀ := by
      conv_lhs => rw [P_diag.as_sum, map_sum]
      rw [coeff_sum, Finset.sum_eq_single m₀]
      · dsimp only [kill_i₀]
        rw [aeval_monomial, algebraMap_eq, hprod_z hm₀_z, C_mul_monomial, mul_one, coeff_monomial,
          ite_eq_left rfl]
      · intro s _ hne; dsimp only [kill_i₀]; rw [aeval_monomial, algebraMap_eq]
        by_cases hsi : s i₀ = 0
        · rw [hprod_z hsi, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right hne.symm]
        · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsi)
            (by simp [zero_pow hsi]), mul_zero]
          simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
      · exact fun habs ↦ absurd hm₀ habs
    rw [hkill_zero] at hcoeff_kill
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff_kill
    exact mem_support_iff.mp hm₀ hcoeff_kill.symm
  have hn_le_R₁ : n ≤ R₁.totalDegree := by
    calc n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, m₀ i := Finset.sum_le_sum fun i _ ↦ hm₀_pos i
      _ = (m₀.sum fun _ k ↦ k) := (Finsupp.sum_fintype m₀ (fun _ k ↦ k) fun _ ↦ rfl).symm
      _ ≤ P_diag.totalDegree := le_totalDegree hm₀
      _ ≤ R₁.totalDegree := hP_diag_deg_le
  have hdeg_sum : M_det.totalDegree = R₁.totalDegree + Q.totalDegree := by
    rw [hM_eq, totalDegree_mul_of_isDomain hR₁_ne hQ_ne]
  have hQ_C : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hev := congrArg (evalResultantCoeffs (d := fun _ ↦ 1)
    (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ 1)) hM_eq
  rw [hM_eval1, map_mul, evalResultantCoeffs_X_pow_univResultant hn hd, one_mul, hQ_C,
    evalResultantCoeffs_def, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hev
  change R₁ = M_det; rw [hM_eq, hQ_C, ← hev, map_one, mul_one]

/-- When all degrees equal `1` and each `F i` is homogeneous of degree `1`,
`multivariateResultant` equals the `n × n` linear coefficient determinant. -/
theorem multivariateResultant_one_eq_det {n : ℕ} (hn : 1 ≤ n) {R : Type*} [CommRing R]
    {F : Fin n → MvPolynomial (Fin n) R} (hF : ∀ i, (F i).IsHomogeneous 1) :
    multivariateResultant hn (d := fun _ ↦ 1) (fun _ ↦ le_rfl) F =
      (Matrix.of fun i j : Fin n ↦ (F i).coeff (Finsupp.single j 1)).det := by
  let hd₁ : ∀ _ : Fin n, 1 ≤ (1 : ℕ) := fun _ ↦ le_rfl
  rw [multivariateResultant_def, univResultant_one_eq_det hn hd₁]
  let ev : MvPolynomial (ResultantVar n (fun _ ↦ 1)) ℤ →+* R :=
    (evalResultantCoeffs (d := fun _ ↦ 1) F).toRingHom.comp (MvPolynomial.map (Int.castRingHom R))
  change ev (macaulayMatrix hd₁ (univHomogPoly n (fun _ ↦ 1) ℤ)).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_macaulayMatrix,
    _root_.funext (map_comp_intCast_univHomogPoly (d := fun _ ↦ 1) hF),
    det_macaulayMatrix_linear_eq_det]

private lemma exists_unit_mul_pow_of_dvd_pow {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {p f : A} (hp : Irreducible p) (hpf : p ∣ f) :
    ∀ {N : ℕ}, f ∣ p ^ N → ∃ (m : ℕ) (u : Aˣ), 1 ≤ m ∧ f = ↑u * p ^ m
  | 0, hf => absurd (isUnit_of_dvd_unit hpf (isUnit_of_dvd_one (pow_zero p ▸ hf))) hp.not_isUnit
  | N + 1, hf => by
    obtain ⟨g, rfl⟩ := hpf; rw [pow_succ'] at hf
    have hg_dvd : g ∣ p ^ N := (mul_dvd_mul_iff_left hp.ne_zero).mp hf
    by_cases hgu : IsUnit g
    · obtain ⟨u, rfl⟩ := hgu; exact ⟨1, u, le_rfl, by rw [pow_one, mul_comm]⟩
    · obtain ⟨q, hq_irred, hq_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hgu
        (fun h0 ↦ pow_ne_zero N hp.ne_zero (zero_dvd_iff.mp (h0 ▸ hg_dvd)))
      have hq_dvd_p : q ∣ p := (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        hq_irred).dvd_of_dvd_pow (hq_dvd_g.trans hg_dvd)
      obtain ⟨m', u, _, rfl⟩ := exists_unit_mul_pow_of_dvd_pow hp
        ((hq_irred.dvd_symm hp hq_dvd_p).trans hq_dvd_g) hg_dvd
      exact ⟨m' + 1, u, Nat.succ_pos _, by rw [pow_succ']; ring⟩

private lemma squarefree_map_split_univResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K] :
    Squarefree ((resultantPolySplitEquiv hn d K
      (MvPolynomial.map (Int.castRingHom K) (univResultant hn hd))).map
        (algebraMap (MvPolynomial (ResultantBaseVar hn d) K)
          (FractionRing (MvPolynomial (ResultantBaseVar hn d) K)))) := by
  let B_Z := MvPolynomial (ResultantBaseVar hn d) ℤ; let E_Z := FractionRing B_Z
  let B_K := MvPolynomial (ResultantBaseVar hn d) K; let E_K := FractionRing B_K
  have _ : CharZero E_Z := charZero_of_injective_algebraMap (IsFractionRing.injective B_Z E_Z)
  obtain ⟨_, _, μ_Z, u_Z, _, hμZ_irred, huZ_ne, hPZ_map⟩ := rawResultant_spec hn hd ℤ
  have hinj_ZK : Function.Injective
      ((algebraMap B_K E_K).comp (MvPolynomial.map (Int.castRingHom K))) :=
    (IsFractionRing.injective B_K E_K).comp (MvPolynomial.map_injective _ Int.cast_injective)
  let j_ZK : E_Z →+* E_K := IsFractionRing.lift (A := B_Z) (K := E_Z) hinj_ZK
  set R_Z := rawResultant hn hd ℤ
  let s₀ := evalResultantCoeffs (d := d)
    (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i) R_Z
  have hs₀_ne : s₀ ≠ 0 := (isUnit_eval_X_pow_rawResultant hn hd).ne_zero
  let c_EK : E_K := j_ZK (algebraMap B_Z E_Z (C s₀) * u_Z)
  have hc_EK_ne : c_EK ≠ 0 := (map_ne_zero_iff j_ZK j_ZK.injective).mpr (mul_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective B_Z E_Z)).mpr
      (fun h0 ↦ hs₀_ne (C_injective _ ℤ (h0.trans (map_zero C).symm)))) huZ_ne)
  rw [show (resultantPolySplitEquiv hn d K
      (MvPolynomial.map (Int.castRingHom K) (univResultant hn hd))).map (algebraMap B_K E_K) =
      Polynomial.C c_EK * μ_Z.map j_ZK by
    rw [show univResultant hn hd = C s₀ * R_Z from rfl, ← map_resultantPolySplitEquiv,
      Polynomial.map_map, show (algebraMap B_K E_K).comp (MvPolynomial.map (Int.castRingHom K)) =
        j_ZK.comp (algebraMap B_Z E_Z) from RingHom.ext fun b ↦
          (IsFractionRing.lift_algebraMap (A := B_Z) (K := E_Z) hinj_ZK b).symm,
      ← Polynomial.map_map, show resultantPolySplitEquiv hn d ℤ (C s₀ * R_Z) =
        Polynomial.C (C s₀) * resultantPolySplitEquiv hn d ℤ R_Z by
          rw [map_mul]; congr 1; simp [resultantPolySplitEquiv],
      Polynomial.map_mul, Polynomial.map_C, hPZ_map, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.map_mul, Polynomial.map_C]]
  exact (associated_unit_mul_left _ _
    (Polynomial.isUnit_C.mpr hc_EK_ne.isUnit)).squarefree_iff.mpr
    (hμZ_irred.separable.map (f := j_ZK)).squarefree

private lemma irreducible_map_univResultant_algClosed {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    Irreducible (MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)) := by
  let R_K := rawResultant hn hd K
  obtain ⟨hRK_irred, hRK_ker, μ_K, u_K, _, hμK_irred, huK_ne, hPK_map⟩ := rawResultant_spec hn hd K
  let R_ZK := MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)
  have hRK_dvd : R_K ∣ R_ZK := by
    rw [← Ideal.mem_span_singleton, ← hRK_ker, RingHom.mem_ker]
    dsimp only [R_ZK]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_resultantIncHom]
    have h0 : (resultantIncHom hn d ℤ).toRingHom (univResultant hn hd) = 0 := by
      rw [← RingHom.mem_ker, ker_resultantIncHom_int hn hd]
      exact Ideal.subset_span (Set.mem_singleton _)
    change MvPolynomial.map _ ((resultantIncHom hn d ℤ).toRingHom _) = 0; rw [h0, map_zero]
  have hRK_rad : R_K ∈ (Ideal.span {R_ZK}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]; intro u hu
    have hu_RZK : aeval u R_ZK = 0 :=
      (mem_zeroLocus_iff.mp hu) R_ZK (Ideal.subset_span (Set.mem_singleton _))
    let F_u : Fin n → MvPolynomial (Fin n) K :=
      fun i ↦ MvPolynomial.map (eval u) (univHomogPoly n d K i)
    have hFu_hom : ∀ i : Fin n, (F_u i).IsHomogeneous (d i) :=
      fun i ↦ (isHomogeneous_univHomogPoly n d K i).map _
    have haeval_eq : ∀ P : MvPolynomial (ResultantVar n d) K,
        aeval u P = evalResultantCoeffs (d := d) F_u P := fun P ↦ by
      congr 1; apply MvPolynomial.algHom_ext; rintro ⟨i, β⟩
      simp [F_u, coeff_map, coeff_univHomogPoly, β.property]
    obtain ⟨x, hx_ne, hx_root⟩ := (multivariateResultant_eq_zero_iff hn hd hFu_hom).mp
      (by rw [multivariateResultant_def, ← haeval_eq R_ZK]; exact hu_RZK)
    rw [haeval_eq R_K]
    exact evalResultantCoeffs_eq_zero_of_exists_root hn
      (show (resultantIncHom hn d K).toRingHom R_K = 0 by
        rw [← RingHom.mem_ker, hRK_ker]; exact Ideal.subset_span (Set.mem_singleton _))
      hFu_hom hx_ne hx_root
  obtain ⟨N, hRZK_dvd_pow⟩ := hRK_rad; rw [Ideal.mem_span_singleton] at hRZK_dvd_pow
  obtain ⟨m, u_unit, hm_pos, hRZK_pow⟩ :=
    exists_unit_mul_pow_of_dvd_pow hRK_irred hRK_dvd hRZK_dvd_pow
  have hm_eq_one : m = 1 := by
    by_contra hm_ne; have hm2 : 2 ≤ m := by omega
    let B_K := MvPolynomial (ResultantBaseVar hn d) K; let E_K := FractionRing B_K
    let PK_E := (resultantPolySplitEquiv hn d K R_K).map (algebraMap B_K E_K)
    have hsq_dvd : PK_E * PK_E ∣
        (resultantPolySplitEquiv hn d K R_ZK).map (algebraMap B_K E_K) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
      have hdvd_UK : R_K ^ 2 ∣ R_ZK := ⟨↑u_unit * R_K ^ k, by rw [hRZK_pow, pow_add]; ring⟩
      have hdvd_BK : (resultantPolySplitEquiv hn d K R_K) ^ 2 ∣
          resultantPolySplitEquiv hn d K R_ZK := by
        rw [← map_pow]; exact map_dvd (resultantPolySplitEquiv hn d K).toRingHom hdvd_UK
      simpa [sq, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap B_K E_K) hdvd_BK
    have hPK_irred : Irreducible PK_E := by
      dsimp only [PK_E, R_K]; rw [hPK_map]
      exact (associated_unit_mul_left _ _
        (Polynomial.isUnit_C.mpr huK_ne.isUnit)).irreducible_iff.mpr hμK_irred
    exact hPK_irred.not_isUnit (squarefree_map_split_univResultant hn hd K PK_E hsq_dvd)
  rw [hm_eq_one, pow_one] at hRZK_pow
  exact Associated.irreducible
    ⟨u_unit, by dsimp only [R_ZK, R_K] at hRZK_pow ⊢; rw [hRZK_pow, mul_comm]⟩ hRK_irred

private lemma isUnit_of_isUnit_map_field {σ K L : Type*} [Field K] [Field L]
    (f : K →+* L) {q : MvPolynomial σ K} (hq : IsUnit (MvPolynomial.map f q)) : IsUnit q := by
  obtain ⟨u, hmul⟩ := isUnit_iff_exists_inv.mp hq
  have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hmap0 : MvPolynomial.map f q ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hdeg : (MvPolynomial.map f q).totalDegree + u.totalDegree = 0 := by
    rw [← totalDegree_mul_of_isDomain hmap0 hu0, hmul, totalDegree_one]
  have hmap_deg : (MvPolynomial.map f q).totalDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hq_deg : q.totalDegree = 0 := by
    rw [totalDegree, ← MvPolynomial.support_map_of_injective q f.injective, ← totalDegree]
    exact hmap_deg
  rw [totalDegree_eq_zero_iff_eq_C.mp hq_deg]
  have hc0 : q.coeff 0 ≠ 0 :=
    fun h0 ↦ hq0 (by rw [totalDegree_eq_zero_iff_eq_C.mp hq_deg, h0, map_zero])
  exact RingHom.isUnit_map C hc0.isUnit

private lemma associated_rawResultant_map_univResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K] :
    Associated (rawResultant hn hd K)
      (MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)) := by
  let R_K := rawResultant hn hd K
  let R_ZK := MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)
  obtain ⟨hRK_irred, hRK_ker, _⟩ := rawResultant_spec hn hd K
  have hRK_dvd : R_K ∣ R_ZK := by
    rw [← Ideal.mem_span_singleton, ← hRK_ker, RingHom.mem_ker]
    dsimp only [R_ZK]; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_resultantIncHom]
    have h0 : (resultantIncHom hn d ℤ).toRingHom (univResultant hn hd) = 0 := by
      rw [← RingHom.mem_ker, ker_resultantIncHom_int hn hd]; exact Ideal.subset_span rfl
    change MvPolynomial.map _ ((resultantIncHom hn d ℤ).toRingHom _) = 0; rw [h0, map_zero]
  obtain ⟨Q, hQ⟩ := hRK_dvd
  let L := AlgebraicClosure K
  have hL_irred : Irreducible (MvPolynomial.map (Int.castRingHom L) (univResultant hn hd)) :=
    irreducible_map_univResultant_algClosed hn hd L
  have hL_eq : MvPolynomial.map (Int.castRingHom L) (univResultant hn hd) =
      MvPolynomial.map (algebraMap K L) R_K * MvPolynomial.map (algebraMap K L) Q := by
    dsimp only [R_ZK] at hQ
    rw [show Int.castRingHom L = (algebraMap K L).comp (Int.castRingHom K) from
      RingHom.ext fun _ ↦ by simp, ← MvPolynomial.map_map, hQ, map_mul]
  rcases hL_irred.isUnit_or_isUnit hL_eq with hRK_u | hQ_u
  · exact absurd (isUnit_of_isUnit_map_field (algebraMap K L) hRK_u) hRK_irred.not_isUnit
  · obtain ⟨u, hu⟩ := (isUnit_of_isUnit_map_field (algebraMap K L) hQ_u)
    exact ⟨u, by dsimp only [R_ZK, R_K] at hQ; rw [hu]; exact hQ.symm⟩

/-- Over any field `K` of characteristic `0`, the image of `univResultant hn hd` in
`MvPolynomial (ResultantVar n d) K` generates the kernel of `resultantIncHom hn d K`. -/
theorem ker_resultantIncHom_field {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K] :
    RingHom.ker (resultantIncHom hn d K).toRingHom =
      Ideal.span {MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)} := by
  rw [(rawResultant_spec hn hd K).2.1]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (associated_rawResultant_map_univResultant hn hd K)

/-- **Absolute irreducibility of `univResultant` in characteristic zero**: over any field `K` of
characteristic `0`, `MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)` is irreducible in
`MvPolynomial (ResultantVar n d) K`. -/
theorem irreducible_map_univResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K] :
    Irreducible (MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)) :=
  (associated_rawResultant_map_univResultant hn hd K).irreducible
    (rawResultant_spec hn hd K).1

end LinearAndAbsIrred

end PaperLib.MvPolynomial
