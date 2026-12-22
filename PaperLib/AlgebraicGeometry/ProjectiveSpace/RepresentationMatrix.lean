module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
public import TauCeti.LinearAlgebra.Matrix.Rank

import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.CommonZero
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Representation Matrices of Projective Hypersurfaces

Reusable, domain-agnostic infrastructure for homogeneous polynomial matrices, projective rank-drop
loci, representation matrices of projective hypersurfaces, maximal-minor GCD characterizations over
algebraically closed fields, and 1D affine-line specialization criteria for certifying maximal-minor
GCDs.

## Main declarations

- **Homogeneous factorization & Projective Nullstellensatz**:
  `MvPolynomial.IsHomogeneous.of_dvd`, `MvPolynomial.IsHomogeneous.of_associated`,
  `MvPolynomial.IsHomogeneous.pos_of_irreducible`,
  `MvPolynomial.IsHomogeneous.projectiveZeroSet_nonempty`,
  `MvPolynomial.IsHomogeneous.projectiveZeroSet_subset_iff_exists_dvd_pow`,
  `MvPolynomial.IsHomogeneous.projectiveZeroSet_eq_iff_associated_pow`,
  `MvPolynomial.IsHomogeneous.linearForm_dvd_of_aeval_eq_zero`.
- **1D affine-line specialization**: `MvPolynomial.lineEval`, `MvPolynomial.lineEval_def`,
  `MvPolynomial.lineEval_X`, `MvPolynomial.lineEval_C`,
  `MvPolynomial.IsHomogeneous.coeff_lineEval_eq_aeval`,
  `MvPolynomial.IsHomogeneous.coeff_lineEval_eq_zero_of_lt`,
  `MvPolynomial.IsHomogeneous.natDegree_lineEval_of_aeval_ne_zero`,
  `MvPolynomial.IsHomogeneous.associated_of_dvd_of_lineEval_natDegree_le`.
- **Homogeneous polynomial matrices, rank-drop loci, representation matrices, and minor GCDs**:
  `Matrix.IsRowHomogeneous`, `Matrix.IsRowHomogeneous.det_submatrix`,
  `Matrix.IsUniformHomogeneous`, `Matrix.IsUniformHomogeneous.det_submatrix`,
  `Matrix.evalPolyMatrix`, `Matrix.HasGenericFullRank`,
  `Matrix.hasGenericFullRank_iff_exists_det_submatrix_ne_zero`,
  `Matrix.hasGenericFullRank_iff_minorGcd_ne_zero`, `Matrix.rankDropLocus`,
  `Matrix.IsRowHomogeneous.mem_rankDropLocus_mk_iff_not_linearIndependent`,
  `Matrix.IsRowHomogeneous.mem_rankDropLocus_mk_iff_rank_lt`,
  `Matrix.IsRepresentationMatrix`, `Matrix.IsMaximalMinorGCD`, `Matrix.isMaximalMinorGCD_minorGcd`,
  `Matrix.isMaximalMinorGCD_iff_associated_minorGcd`,
  `Matrix.IsRowHomogeneous.exists_isHomogeneous_isMaximalMinorGCD`.
- **Maximal-minor GCD characterizations, ACI factorization, and line-specialization criterion**:
  `Matrix.IsRowHomogeneous.rankDropLocus_eq_projectiveZeroSet_fin_two`,
  `Matrix.IsRowHomogeneous.exists_associated_pow_of_isRepresentationMatrix`,
  `Matrix.IsRowHomogeneous.isRepresentationMatrix_iff_associated_pow_and_subset`,
  `Matrix.IsRowHomogeneous.isRepresentationMatrix_square_iff_associated_pow`,
  `Matrix.IsRowHomogeneous.isRepresentationMatrix_fin_two_iff_associated_pow`,
  `Matrix.IsRowHomogeneous.exists_aci_factorization_of_subset_rankDropLocus`,
  `Matrix.isMaximalMinorGCD_of_dvd_and_lineEval_bezout`.
- **Non-vacuity and separating witnesses**: `Matrix.conicRepWitnessMatrix`,
  `Matrix.isRepresentationMatrix_conicRepWitnessMatrix`, `Matrix.not_hasGenericFullRank_zero`,
  `Matrix.not_isRowHomogeneous_add_one`, `Matrix.cofactorLocusWitnessMatrix`,
  `Matrix.isMaximalMinorGCD_cofactorLocusWitnessMatrix`,
  `Matrix.not_isMaximalMinorGCD_cofactorLocusWitnessMatrix_one`,
  `Matrix.not_isRepresentationMatrix_cofactorLocusWitnessMatrix`,
  `Matrix.nonAlgClosedWitnessMatrix`, `Matrix.isRepresentationMatrix_nonAlgClosedWitnessMatrix`,
  `Matrix.not_exists_associated_pow_det_nonAlgClosedWitnessMatrix`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Homogeneous factorization and projective Nullstellensatz -/

section HomogeneousFactorization

/-- Over a commutative semiring without zero divisors, any divisor of a nonzero homogeneous
polynomial is homogeneous of degree equal to its total degree. -/
theorem IsHomogeneous.of_dvd {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {p q : MvPolynomial σ R} {d : ℕ} (hq : q.IsHomogeneous d) (hq0 : q ≠ 0) (hdvd : p ∣ q) :
    p.IsHomogeneous p.totalDegree := by
  obtain ⟨r, rfl⟩ := hdvd; exact hq.of_mul_left (right_ne_zero_of_mul hq0)

/-- Over a field, any polynomial associated to a homogeneous polynomial of degree `d` is homogeneous
of degree `d`. -/
theorem IsHomogeneous.of_associated {σ K : Type*} [Field K] {p q : MvPolynomial σ K} {d : ℕ}
    (hq : q.IsHomogeneous d) (h : Associated p q) : p.IsHomogeneous d := by
  obtain ⟨u, hu⟩ := h
  by_cases hq0 : q = 0
  · subst hq0
    simpa [(mul_eq_zero.mp hu).resolve_right u.ne_zero] using isHomogeneous_zero σ K d
  · have hp0 : p ≠ 0 := fun hp0 ↦ hq0 (by rw [← hu, hp0, zero_mul])
    have hu_deg : (u : MvPolynomial σ K).totalDegree = 0 :=
      (isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit
    have hdeg : p.totalDegree = d := by
      have hmul := totalDegree_mul_of_isDomain hp0 u.ne_zero
      rw [hu, hq.totalDegree hq0, hu_deg, add_zero] at hmul; exact hmul.symm
    rw [← hdeg]; exact hq.of_dvd hq0 ⟨u, hu.symm⟩

/-- Over a field, an irreducible homogeneous polynomial has strictly positive degree. -/
theorem IsHomogeneous.pos_of_irreducible {σ K : Type*} [Field K] {F : MvPolynomial σ K} {dF : ℕ}
    (hF : F.IsHomogeneous dF) (hirr : Irreducible F) : 0 < dF := by
  have hdeg : F.totalDegree ≠ 0 :=
    mt (isUnit_iff_totalDegree_eq_zero hirr.ne_zero).mpr hirr.not_isUnit
  rw [hF.totalDegree hirr.ne_zero] at hdeg; exact Nat.pos_of_ne_zero hdeg

/-- Over an algebraically closed field with `[Finite σ]` and `[Nontrivial σ]`, every homogeneous
polynomial of positive degree has a nonempty projective zero set. -/
theorem IsHomogeneous.projectiveZeroSet_nonempty {σ K : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] [Nontrivial σ] {F : MvPolynomial σ K} {dF : ℕ} (hF : F.IsHomogeneous dF)
    (hdF : 0 < dF) : (F.projectiveZeroSet K).Nonempty := by
  classical
  have hcard : ({F} : Finset (MvPolynomial σ K)).card < Nat.card σ := by
    have : Fintype σ := Fintype.ofFinite σ
    rw [Finset.card_singleton, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨v, hv, hvF⟩ := exists_ne_zero_forall_aeval_eq_zero (K := K) (s := {F}) hcard
    (by simp [hF.constantCoeff_eq_zero hdF.ne'])
  exact ⟨Projectivization.mk K v hv,
    (hF.mem_projectiveZeroSet_mk_iff hv).mpr (hvF F (Finset.mem_singleton_self F))⟩

/-- **Projective Nullstellensatz (hypersurface inclusion)**: over an algebraically closed field `K`
with finite `σ`, for homogeneous `P, Q` with `0 < dQ`,
`P.projectiveZeroSet K ⊆ Q.projectiveZeroSet K ↔ ∃ m : ℕ, P ∣ Q ^ m`. -/
theorem IsHomogeneous.projectiveZeroSet_subset_iff_exists_dvd_pow {σ K : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {P Q : MvPolynomial σ K} {dP dQ : ℕ} (hP : P.IsHomogeneous dP)
    (hQ : Q.IsHomogeneous dQ) (hdQ : 0 < dQ) :
    P.projectiveZeroSet K ⊆ Q.projectiveZeroSet K ↔ ∃ m : ℕ, P ∣ Q ^ m := by
  constructor
  · intro hsub
    have hmem : Q ∈ (Ideal.span ({P} : Set (MvPolynomial σ K))).radical := by
      rw [mem_radical_iff_forall_eval_eq_zero]
      intro v hv
      by_cases hv0 : v = 0
      · subst hv0; rw [eval_zero, hQ.constantCoeff_eq_zero hdQ.ne']
      · have hvP : _root_.MvPolynomial.aeval v P = 0 := by
          simpa [zeroLocus_span] using hv P (Ideal.subset_span (Set.mem_singleton P))
        have hxQ := hsub ((hP.mem_projectiveZeroSet_mk_iff hv0).mpr hvP)
        simpa [aeval_eq_eval] using (hQ.mem_projectiveZeroSet_mk_iff hv0).mp hxQ
    obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hmem
    exact ⟨m, Ideal.mem_span_singleton.mp hm⟩
  · rintro ⟨m, ⟨R, hR⟩⟩ x hx
    rw [hP.mem_projectiveZeroSet_iff_aeval_rep] at hx
    rw [hQ.mem_projectiveZeroSet_iff_aeval_rep]
    exact _root_.eq_zero_of_pow_eq_zero (show (_root_.MvPolynomial.aeval x.rep Q) ^ m = 0 by
      rw [← map_pow, hR, map_mul, hx, zero_mul])

/-- **Projective Nullstellensatz (irreducible hypersurface equality)**: over `[IsAlgClosed K]`,
`[Finite σ]`, `[Nontrivial σ]`, if `F` is irreducible homogeneous and `D` is nonzero homogeneous,
then `D.projectiveZeroSet K = F.projectiveZeroSet K ↔ ∃ δ > 0, Associated D (F ^ δ)`. -/
theorem IsHomogeneous.projectiveZeroSet_eq_iff_associated_pow {σ K : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] [Nontrivial σ] {F D : MvPolynomial σ K} {dF dD : ℕ}
    (hF : F.IsHomogeneous dF) (hirr : Irreducible F) (hD : D.IsHomogeneous dD) (hD0 : D ≠ 0) :
    D.projectiveZeroSet K = F.projectiveZeroSet K ↔ ∃ δ : ℕ, 0 < δ ∧ Associated D (F ^ δ) := by
  have hdF : 0 < dF := hF.pos_of_irreducible hirr
  constructor
  · intro heq
    obtain ⟨m, hm⟩ := (hD.projectiveZeroSet_subset_iff_exists_dvd_pow hF hdF).mp heq.subset
    obtain ⟨δ, -, hassoc⟩ := (dvd_prime_pow hirr.prime m).mp hm
    refine ⟨δ, ?_, hassoc⟩
    by_contra hδ0
    obtain rfl : δ = 0 := Nat.eq_zero_of_not_pos hδ0
    rw [pow_zero] at hassoc
    have hc := totalDegree_eq_zero_iff_eq_C.mp
      ((isUnit_iff_totalDegree_eq_zero hD0).mp (hassoc.isUnit_iff.mpr isUnit_one))
    have hc0 : D.coeff 0 ≠ 0 := fun h ↦ hD0 (by rw [hc, h, map_zero])
    have hempty : D.projectiveZeroSet K = ∅ :=
      hc ▸ projectiveZeroSet_C_of_ne_zero K (by simpa using hc0)
    exact (hF.projectiveZeroSet_nonempty hdF).ne_empty (hempty ▸ heq).symm
  · rintro ⟨δ, hδ, ⟨u, hu⟩⟩; ext x
    rw [hD.mem_projectiveZeroSet_iff_aeval_rep, hF.mem_projectiveZeroSet_iff_aeval_rep]
    have hu_unit := u.isUnit.map (_root_.MvPolynomial.aeval x.rep)
    have hmul : _root_.MvPolynomial.aeval x.rep D *
        _root_.MvPolynomial.aeval x.rep (u : MvPolynomial σ K) =
          (_root_.MvPolynomial.aeval x.rep F) ^ δ := by rw [← map_mul, hu, map_pow]
    refine ⟨fun hDx ↦ _root_.eq_zero_of_pow_eq_zero (by rw [← hmul, hDx, zero_mul]), fun hFx ↦ ?_⟩
    exact (mul_eq_zero.mp (by rw [hmul, hFx, zero_pow hδ.ne'])).resolve_right hu_unit.ne_zero

/-- Over any field `K`, if a binary homogeneous polynomial `Q ∈ K[X₀, X₁]` vanishes at a nonzero
vector `v : Fin 2 → K`, then `C (v 1) * X 0 - C (v 0) * X 1 ∣ Q`. -/
theorem IsHomogeneous.linearForm_dvd_of_aeval_eq_zero {K : Type*} [Field K]
    {Q : MvPolynomial (Fin 2) K} {m : ℕ} (hQ : Q.IsHomogeneous m) {v : Fin 2 → K} (hv : v ≠ 0)
    (hQv : _root_.MvPolynomial.aeval v Q = 0) : C (v 1) * X 0 - C (v 0) * X 1 ∣ Q := by
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hm_pos : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm0
    have hc := totalDegree_eq_zero_iff_eq_C.mp (hQ.totalDegree hQ0)
    have hc0 : Q.coeff 0 = 0 := by
      rwa [hc, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hQv
    exact hQ0 (hc.trans (by rw [hc0, map_zero]))
  have hchart (i : Fin 2) (hvi : v i ≠ 0) :
      X (i.succAbove 0) - C (v (i.succAbove 0) / v i) * X i ∣ Q := by
    let toP : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K :=
      _root_.MvPolynomial.aeval (fun _ ↦ Polynomial.X)
    let ofP : Polynomial K →ₐ[K] MvPolynomial (Fin 1) K := Polynomial.aeval (X 0)
    let c : K := v (i.succAbove 0) / v i
    have hp_root : (toP (TauCeti.dehomogenize i Q)).IsRoot c := by
      have hcomp : (Polynomial.aeval c).comp toP =
          _root_.MvPolynomial.aeval (fun _ : Fin 1 ↦ c) := by ext j; fin_cases j; simp [toP]
      rw [Polynomial.IsRoot.def, ← Polynomial.coe_aeval_eq_eval,
        show Polynomial.aeval c (toP (TauCeti.dehomogenize i Q)) =
          _root_.MvPolynomial.aeval (fun _ : Fin 1 ↦ c) (TauCeti.dehomogenize i Q) from
            AlgHom.congr_fun hcomp _,
        TauCeti.aeval_dehomogenize,
        show Fin.insertNth (α := fun _ ↦ K) i 1 (fun _ : Fin 1 ↦ c) = (v i)⁻¹ • v from
          _root_.funext fun j ↦ Fin.succAboveCases i (by simp [inv_mul_cancel₀ hvi])
            (fun k ↦ by fin_cases k; simp [c, div_eq_inv_mul]) j,
        hQ.aeval_smul, hQv, smul_zero]
    obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
    let r : MvPolynomial (Fin 1) K := ofP q₁
    have hdehom : TauCeti.dehomogenize i Q = (X 0 - C c) * r := by
      have hof : ofP (toP (TauCeti.dehomogenize i Q)) = TauCeti.dehomogenize i Q :=
        AlgHom.congr_fun (show ofP.comp toP = AlgHom.id K _ by
          ext j; fin_cases j; simp [toP, ofP]) _
      rw [← hof, hq₁, map_mul, map_sub]; simp [ofP, r, algebraMap_eq]
    have hr_deg : r.totalDegree ≤ m - 1 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      have hlin0 : (X (0 : Fin 1) - C c : MvPolynomial (Fin 1) K) ≠ 0 := fun h0 ↦ by
        simpa [coeff_C] using
          congrArg (fun p : MvPolynomial (Fin 1) K ↦ p.coeff (Finsupp.single 0 1)) h0
      have hlin_deg : (X (0 : Fin 1) - C c : MvPolynomial (Fin 1) K).totalDegree = 1 :=
        le_antisymm ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) (by
          simpa using le_totalDegree (show Finsupp.single (0 : Fin 1) 1 ∈
            (X (0 : Fin 1) - C c : MvPolynomial (Fin 1) K).support by
              rw [mem_support_iff]; simp [coeff_C]))
      have hmul := totalDegree_mul_of_isDomain hlin0 hr0
      rw [← hdehom, hlin_deg] at hmul
      have hle := (TauCeti.totalDegree_dehomogenize_le i Q).trans hQ.totalDegree_le; omega
    obtain ⟨R, hR_hom, hR_dehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i hr_deg
    have hLR_hom : ((X (i.succAbove 0) - C c * X i) * R).IsHomogeneous m := by
      have hL := (isHomogeneous_X K (i.succAbove 0)).sub ((isHomogeneous_X K i).C_mul c)
      simpa [show 1 + (m - 1) = m by omega] using hL.mul hR_hom
    refine ⟨R, TauCeti.dehomogenize_injOn i m hQ hLR_hom ?_⟩
    rw [map_mul, map_sub, map_mul, algHom_C, algebraMap_eq, TauCeti.dehomogenize_X,
      TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, mul_one,
      hR_dehom, hdehom]
  by_cases hv1 : v 1 ≠ 0
  · obtain ⟨R, hR⟩ := hchart 1 hv1
    have hR' : Q = (X 0 - C (v 0 / v 1) * X 1) * R := hR
    refine ⟨C (v 1)⁻¹ * R, ?_⟩
    have hinv : (C (v 1) * C (v 1)⁻¹ : MvPolynomial (Fin 2) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hv1, map_one]
    rw [hR', show (C (v 1) * X 0 - C (v 0) * X 1 : MvPolynomial (Fin 2) K) =
      C (v 1) * (X 0 - C (v 0 / v 1) * X 1) by
        rw [mul_sub, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hv1]]
    linear_combination -((X 0 - C (v 0 / v 1) * X 1) * R) * hinv
  · push Not at hv1
    have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (_root_.funext fun j ↦ by fin_cases j <;> assumption)
    obtain ⟨R, hR⟩ := hchart 0 hv0
    have hR' : Q = X 1 * R := by simpa [Fin.succAbove, hv1] using hR
    have hinv : (C (v 0) * C (v 0)⁻¹ : MvPolynomial (Fin 2) K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hv0, map_one]
    refine ⟨-C (v 0)⁻¹ * R, ?_⟩
    rw [hR', hv1, map_zero, zero_mul, zero_sub]
    linear_combination -(X 1 * R) * hinv

end HomogeneousFactorization

/-! ### 2. 1D affine-line specialization -/

section LineEval

variable {σ R : Type*} [CommSemiring R]

/-- Restriction of a multivariate polynomial to the 1D affine line `t ↦ a + t • b`, sending each
variable `X i` to `C (a i) + C (b i) * X` in `Polynomial R`. -/
noncomputable def lineEval (a b : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)

theorem lineEval_def (a b : σ → R) :
    lineEval a b = aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) := rfl

@[simp, grind =] theorem lineEval_X (a b : σ → R) (i : σ) :
    lineEval a b (X i) = Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X := aeval_X _ i

@[grind =] theorem lineEval_C (a b : σ → R) (c : R) :
    lineEval a b (C c) = Polynomial.C c := by simp [lineEval_def, Polynomial.algebraMap_eq]

@[simp] theorem eval_lineEval (a b : σ → R) (P : MvPolynomial σ R) (t : R) :
    (lineEval a b P).eval t = eval (a + t • b) P := eval_aeval_C_add_C_mul_X P a b t

/-- The univariate degree of `lineEval a b P` is at most `P.totalDegree`. -/
theorem natDegree_lineEval_le (a b : σ → R) (P : MvPolynomial σ R) :
    (lineEval a b P).natDegree ≤ P.totalDegree := by
  simpa only [lineEval_def, aeval_def, Polynomial.algebraMap_eq, coe_eval₂Hom,
    RingHom.comp_id] using natDegree_eval₂_C_add_C_mul_X_le P (RingHom.id R) a b

/-- For homogeneous `P` of degree `d`, `(lineEval a b P).coeff d = aeval b P`. -/
theorem IsHomogeneous.coeff_lineEval_eq_aeval {P : MvPolynomial σ R} {d : ℕ}
    (hP : P.IsHomogeneous d) (a b : σ → R) :
    (lineEval a b P).coeff d = _root_.MvPolynomial.aeval b P := by
  have h := coeff_eval₂_C_add_C_mul_X_of_totalDegree_le P (RingHom.id R) a b hP.totalDegree_le
  rw [homogeneousComponent_of_mem hP, ite_eq_left rfl] at h
  simpa only [lineEval_def, aeval_def, Polynomial.algebraMap_eq, coe_eval₂Hom,
    RingHom.comp_id, Algebra.algebraMap_self] using h

/-- For homogeneous `P` of degree `d`, `(lineEval a b P).coeff k = 0` for all `k > d`. -/
theorem IsHomogeneous.coeff_lineEval_eq_zero_of_lt {P : MvPolynomial σ R} {d k : ℕ}
    (hP : P.IsHomogeneous d) (a b : σ → R) (hk : d < k) : (lineEval a b P).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_lineEval_le a b P).trans_lt (hP.totalDegree_le.trans_lt hk))

/-- If `P` is homogeneous of degree `d` and `aeval b P ≠ 0`, then `(lineEval a b P).natDegree = d`.
-/
theorem IsHomogeneous.natDegree_lineEval_of_aeval_ne_zero {P : MvPolynomial σ R} {d : ℕ}
    (hP : P.IsHomogeneous d) {a b : σ → R} (hb : _root_.MvPolynomial.aeval b P ≠ 0) :
    (lineEval a b P).natDegree = d :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_lineEval_le a b P).trans hP.totalDegree_le) (by rwa [hP.coeff_lineEval_eq_aeval])

/-- **1D line-specialization degree bound for association**: over a field `K`, if `F` is homogeneous
of degree `dF`, `D` is homogeneous, `F ∣ D`, `aeval b D ≠ 0`, and `(lineEval a b D).natDegree ≤ dF`,
then `Associated D F`. -/
theorem IsHomogeneous.associated_of_dvd_of_lineEval_natDegree_le {K : Type*} [Field K]
    {F D : MvPolynomial σ K} {dF dD : ℕ} (hF : F.IsHomogeneous dF) (hD : D.IsHomogeneous dD)
    (hdvd : F ∣ D) {a b : σ → K} (hb : _root_.MvPolynomial.aeval b D ≠ 0)
    (hdeg : (lineEval a b D).natDegree ≤ dF) : Associated D F := by
  have hD0 : D ≠ 0 := fun h ↦ hb (by simp [h])
  have hdD_le : dD ≤ dF := by rwa [hD.natDegree_lineEval_of_aeval_ne_zero hb] at hdeg
  obtain ⟨Q, hQ⟩ := hdvd
  have hF0 : F ≠ 0 := fun h ↦ hD0 (by rw [hQ, h, zero_mul])
  have hQ0 : Q ≠ 0 := fun h ↦ hD0 (by rw [hQ, h, mul_zero])
  have htot := totalDegree_mul_of_isDomain hF0 hQ0
  rw [← hQ, hD.totalDegree hD0, hF.totalDegree hF0] at htot
  have hQunit : IsUnit Q := (isUnit_iff_totalDegree_eq_zero hQ0).mpr (by omega)
  exact ((associated_mul_unit_left F Q hQunit).symm.trans (hQ ▸ Associated.refl D)).symm

end LineEval

end MvPolynomial

/-! ### 3. Homogeneous polynomial matrices, rank-drop loci, and minor GCDs -/

namespace Matrix

section HomogeneousPolyMatrix

variable {r c σ R : Type*} [CommSemiring R]

/-- A polynomial matrix `M` is *row-homogeneous* of row degrees `d : r → ℕ` if every entry `M i j`
is homogeneous of degree `d i`. -/
def IsRowHomogeneous (M : Matrix r c (MvPolynomial σ R)) (d : r → ℕ) : Prop :=
  ∀ i j, (M i j).IsHomogeneous (d i)

theorem isRowHomogeneous_def (M : Matrix r c (MvPolynomial σ R)) (d : r → ℕ) :
    M.IsRowHomogeneous d ↔ ∀ i j, (M i j).IsHomogeneous (d i) := Iff.rfl

@[simp, grind =] theorem isRowHomogeneous_iff {M : Matrix r c (MvPolynomial σ R)} {d : r → ℕ} :
    M.IsRowHomogeneous d ↔ ∀ i j, (M i j).IsHomogeneous (d i) := Iff.rfl

theorem IsRowHomogeneous.submatrix {r' c' : Type*} {M : Matrix r c (MvPolynomial σ R)} {d : r → ℕ}
    (hM : M.IsRowHomogeneous d) (f : r' → r) (g : c' → c) :
    (M.submatrix f g).IsRowHomogeneous (d ∘ f) := fun i j ↦ hM (f i) (g j)

/-- A polynomial matrix `M` is *uniformly homogeneous* of degree `d` if every entry `M i j` is
homogeneous of degree `d`. -/
def IsUniformHomogeneous (M : Matrix r c (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∀ i j, (M i j).IsHomogeneous d

theorem isUniformHomogeneous_def (M : Matrix r c (MvPolynomial σ R)) (d : ℕ) :
    M.IsUniformHomogeneous d ↔ ∀ i j, (M i j).IsHomogeneous d := Iff.rfl

@[simp, grind =] theorem isUniformHomogeneous_iff {M : Matrix r c (MvPolynomial σ R)} {d : ℕ} :
    M.IsUniformHomogeneous d ↔ ∀ i j, (M i j).IsHomogeneous d := Iff.rfl

theorem isUniformHomogeneous_iff_isRowHomogeneous {M : Matrix r c (MvPolynomial σ R)} {d : ℕ} :
    M.IsUniformHomogeneous d ↔ M.IsRowHomogeneous (fun _ ↦ d) := Iff.rfl

theorem IsUniformHomogeneous.isRowHomogeneous {M : Matrix r c (MvPolynomial σ R)} {d : ℕ}
    (hM : M.IsUniformHomogeneous d) : M.IsRowHomogeneous (fun _ ↦ d) := hM

end HomogeneousPolyMatrix

section HomogeneousPolyMatrixDet

variable {r c σ R : Type*} [CommRing R] [Fintype r] [DecidableEq r]

/-- The determinant of a square row-homogeneous matrix of row degrees `d` is homogeneous of degree
`∑ i, d i`. -/
theorem IsRowHomogeneous.det {M : Matrix r r (MvPolynomial σ R)} {d : r → ℕ}
    (hM : M.IsRowHomogeneous d) : M.det.IsHomogeneous (∑ i, d i) := by
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  have hprod : (∏ i, M (τ i) i).IsHomogeneous (∑ i, d i) := by
    have h1 := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ M (τ i) i)
      (fun i ↦ d (τ i)) (fun i _ ↦ hM (τ i) i)
    rwa [Equiv.sum_comp τ d] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs, hprod, hprod.neg]

/-- Every maximal minor `(M.submatrix id e).det` of a row-homogeneous matrix of row degrees `d` is
homogeneous of degree `∑ i, d i`. -/
theorem IsRowHomogeneous.det_submatrix {M : Matrix r c (MvPolynomial σ R)} {d : r → ℕ}
    (hM : M.IsRowHomogeneous d) (e : r → c) :
    (M.submatrix id e).det.IsHomogeneous (∑ i, d i) := (hM.submatrix id e).det

/-- Every maximal minor of a uniformly homogeneous matrix of degree `d` is homogeneous of degree
`Fintype.card r * d`. -/
theorem IsUniformHomogeneous.det_submatrix {M : Matrix r c (MvPolynomial σ R)} {d : ℕ}
    (hM : M.IsUniformHomogeneous d) (e : r → c) :
    (M.submatrix id e).det.IsHomogeneous (Fintype.card r * d) := by
  simpa [Finset.sum_const, smul_eq_mul] using hM.isRowHomogeneous.det_submatrix e

end HomogeneousPolyMatrixDet

section EvalPolyMatrix

variable {r c σ R L : Type*} [CommSemiring R] [CommSemiring L] [Algebra R L]

/-- Entrywise evaluation of a polynomial matrix `M` at `x : σ → L`. -/
noncomputable def evalPolyMatrix (M : Matrix r c (MvPolynomial σ R)) (x : σ → L) : Matrix r c L :=
  M.map (MvPolynomial.aeval x)

theorem evalPolyMatrix_def (M : Matrix r c (MvPolynomial σ R)) (x : σ → L) :
    M.evalPolyMatrix x = M.map (MvPolynomial.aeval x) := rfl

@[simp, grind =] theorem evalPolyMatrix_apply (M : Matrix r c (MvPolynomial σ R)) (x : σ → L)
    (i : r) (j : c) : M.evalPolyMatrix x i j = MvPolynomial.aeval x (M i j) := rfl

@[simp, grind =] theorem submatrix_evalPolyMatrix {r' c' : Type*}
    (M : Matrix r c (MvPolynomial σ R)) (x : σ → L) (f : r' → r) (g : c' → c) :
    (M.evalPolyMatrix x).submatrix f g = (M.submatrix f g).evalPolyMatrix x := rfl

end EvalPolyMatrix

section EvalPolyMatrixDet

variable {r c σ R L : Type*} [CommRing R] [CommRing L] [Algebra R L] [Fintype r] [DecidableEq r]

@[simp, grind =] theorem det_evalPolyMatrix (M : Matrix r r (MvPolynomial σ R)) (x : σ → L) :
    (M.evalPolyMatrix x).det = MvPolynomial.aeval x M.det := by
  rw [evalPolyMatrix_def, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

@[grind =] theorem det_submatrix_evalPolyMatrix (M : Matrix r c (MvPolynomial σ R))
    (x : σ → L) (e : r → c) :
    ((M.evalPolyMatrix x).submatrix id e).det = MvPolynomial.aeval x (M.submatrix id e).det := by
  rw [submatrix_evalPolyMatrix, det_evalPolyMatrix]

end EvalPolyMatrixDet

section GenericFullRank

/-- A polynomial matrix `M` has *generic full row rank* if its rows are linearly independent over
`MvPolynomial σ R`. -/
def HasGenericFullRank {r c σ R : Type*} [CommSemiring R] (M : Matrix r c (MvPolynomial σ R)) :
    Prop := LinearIndependent (MvPolynomial σ R) M.row

theorem hasGenericFullRank_def {r c σ R : Type*} [CommSemiring R]
    (M : Matrix r c (MvPolynomial σ R)) :
    M.HasGenericFullRank ↔ LinearIndependent (MvPolynomial σ R) M.row := Iff.rfl

@[simp, grind =] theorem hasGenericFullRank_iff {r c σ R : Type*} [CommSemiring R]
    {M : Matrix r c (MvPolynomial σ R)} :
    M.HasGenericFullRank ↔ LinearIndependent (MvPolynomial σ R) M.row := Iff.rfl

variable {r c σ R : Type*} [CommRing R] [Fintype r] [DecidableEq r]

/-- Over an integral domain `R`, `M.HasGenericFullRank` iff some maximal minor is nonzero. -/
theorem hasGenericFullRank_iff_exists_det_submatrix_ne_zero [IsDomain R] [Finite c]
    {M : Matrix r c (MvPolynomial σ R)} :
    M.HasGenericFullRank ↔ ∃ e : r ↪ c, (M.submatrix id e).det ≠ 0 :=
  linearIndependent_row_iff_exists_det_submatrix_ne_zero

/-- Over a nontrivial `NormalizedGCDMonoid` polynomial ring,
`M.HasGenericFullRank ↔ M.minorGcd ≠ 0`. -/
theorem hasGenericFullRank_iff_minorGcd_ne_zero [Nontrivial R]
    [NormalizedGCDMonoid (MvPolynomial σ R)] [Fintype c] {M : Matrix r c (MvPolynomial σ R)} :
    M.HasGenericFullRank ↔ M.minorGcd ≠ 0 := minorGcd_ne_zero_iff.symm

private lemma det_submatrix_id_emb_eq_sign_mul_det (M : Matrix r r R) (e : r ↪ r) :
    (M.submatrix id e).det =
      (Equiv.Perm.sign (Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)) : R) *
        M.det := by
  let τ : Equiv.Perm r := Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)
  have hsub : M.submatrix id e = M.submatrix id τ := rfl
  rw [hsub, Matrix.det_permute']

/-- Over an integral domain `R`, a square polynomial matrix has generic full row rank iff
`M.det ≠ 0`. -/
theorem hasGenericFullRank_square_iff [IsDomain R] {M : Matrix r r (MvPolynomial σ R)} :
    M.HasGenericFullRank ↔ M.det ≠ 0 := by
  rw [hasGenericFullRank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨e, he⟩ h0 ↦ he (by rw [det_submatrix_id_emb_eq_sign_mul_det, h0, mul_zero]),
    fun h0 ↦ ⟨Function.Embedding.refl r, ?_⟩⟩
  rw [show M.submatrix id (Function.Embedding.refl r) = M from M.submatrix_id_id]; exact h0

end GenericFullRank

section RankDropAndRepMatrix

variable (L : Type*) [Field L] {r c σ R : Type*} [CommRing R] [Algebra R L]
  [Fintype r] [DecidableEq r]

/-- The *projective rank-drop locus* of `M` over `L`: the common projective zero locus in `ℙ(L^σ)`
of all maximal minors `(M.submatrix id e).det`. -/
def rankDropLocus (M : Matrix r c (MvPolynomial σ R)) : Set (Projectivization L (σ → L)) :=
  MvPolynomial.projectiveZeroLocus L {p | ∃ e : r ↪ c, p = (M.submatrix id e).det}

theorem rankDropLocus_def (M : Matrix r c (MvPolynomial σ R)) :
    M.rankDropLocus L =
      MvPolynomial.projectiveZeroLocus L {p | ∃ e : r ↪ c, p = (M.submatrix id e).det} := rfl

@[simp, grind =] theorem mem_rankDropLocus_iff {M : Matrix r c (MvPolynomial σ R)}
    {x : Projectivization L (σ → L)} :
    x ∈ M.rankDropLocus L ↔ ∀ e : r ↪ c, x ∈ ((M.submatrix id e).det).projectiveZeroSet L := by
  simp only [rankDropLocus_def, MvPolynomial.mem_projectiveZeroLocus_iff, Set.mem_ofPred_eq,
    forall_exists_index, forall_eq_apply_imp_iff]

/-- For a square polynomial matrix `M`, `M.rankDropLocus L = M.det.projectiveZeroSet L`. -/
theorem rankDropLocus_square (M : Matrix r r (MvPolynomial σ R)) :
    M.rankDropLocus L = M.det.projectiveZeroSet L := by
  ext x; rw [mem_rankDropLocus_iff]
  refine ⟨fun h ↦ ?_, fun hx e v hv hmk ↦ ?_⟩
  · have h0 := h (Function.Embedding.refl r)
    rwa [show M.submatrix id (Function.Embedding.refl r) = M from M.submatrix_id_id] at h0
  · rw [det_submatrix_id_emb_eq_sign_mul_det, map_mul, hx v hv hmk, mul_zero]

/-- For row-homogeneous `M`, `[v] ∈ M.rankDropLocus L` iff every maximal minor vanishes at `v`. -/
theorem IsRowHomogeneous.mem_rankDropLocus_mk_iff_forall_det_eq_zero
    {M : Matrix r c (MvPolynomial σ R)} {d : r → ℕ} (hM : M.IsRowHomogeneous d) {v : σ → L}
    (hv : v ≠ 0) :
    Projectivization.mk L v hv ∈ M.rankDropLocus L ↔
      ∀ e : r ↪ c, MvPolynomial.aeval v (M.submatrix id e).det = 0 := by
  simp only [mem_rankDropLocus_iff]
  exact forall_congr' fun e ↦ (hM.det_submatrix e).mem_projectiveZeroSet_mk_iff hv

/-- For row-homogeneous `M` with `[Finite c]`, `[v] ∈ M.rankDropLocus L` iff the rows of
`M.evalPolyMatrix v` are linearly dependent over `L`. -/
theorem IsRowHomogeneous.mem_rankDropLocus_mk_iff_not_linearIndependent [Finite c]
    {M : Matrix r c (MvPolynomial σ R)} {d : r → ℕ} (hM : M.IsRowHomogeneous d) {v : σ → L}
    (hv : v ≠ 0) :
    Projectivization.mk L v hv ∈ M.rankDropLocus L ↔
      ¬ LinearIndependent L (M.evalPolyMatrix v).row := by
  rw [hM.mem_rankDropLocus_mk_iff_forall_det_eq_zero L hv,
    linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  simp only [det_submatrix_evalPolyMatrix, not_exists, not_not]

/-- For row-homogeneous `M` with `[Finite c]`, `[v] ∈ M.rankDropLocus L` iff
`(M.evalPolyMatrix v).rank < Fintype.card r`. -/
theorem IsRowHomogeneous.mem_rankDropLocus_mk_iff_rank_lt [Finite c]
    {M : Matrix r c (MvPolynomial σ R)} {d : r → ℕ} (hM : M.IsRowHomogeneous d) {v : σ → L}
    (hv : v ≠ 0) :
    Projectivization.mk L v hv ∈ M.rankDropLocus L ↔
      (M.evalPolyMatrix v).rank < Fintype.card r := by
  rw [hM.mem_rankDropLocus_mk_iff_not_linearIndependent L hv, ← Matrix.vecMul_injective_iff,
    ← rank_eq_card_iff_vecMul_injective, lt_iff_le_and_ne,
    and_iff_right (Matrix.rank_le_card_height (M.evalPolyMatrix v))]

/-- A polynomial matrix `M` is a *representation matrix* of `S ⊆ ℙ(L^σ)` over `L` if `M` has
generic full row rank and `M.rankDropLocus L = S`. -/
def IsRepresentationMatrix (M : Matrix r c (MvPolynomial σ R))
    (S : Set (Projectivization L (σ → L))) : Prop :=
  M.HasGenericFullRank ∧ M.rankDropLocus L = S

theorem isRepresentationMatrix_def (M : Matrix r c (MvPolynomial σ R))
    (S : Set (Projectivization L (σ → L))) :
    M.IsRepresentationMatrix L S ↔ M.HasGenericFullRank ∧ M.rankDropLocus L = S := Iff.rfl

@[simp, grind =] theorem isRepresentationMatrix_iff {M : Matrix r c (MvPolynomial σ R)}
    {S : Set (Projectivization L (σ → L))} :
    M.IsRepresentationMatrix L S ↔ M.HasGenericFullRank ∧ M.rankDropLocus L = S := Iff.rfl

end RankDropAndRepMatrix

section MinorGCD

variable {r c R : Type*} [CommRing R] [Fintype r] [DecidableEq r]

/-- `D : R` is a *maximal-minor GCD* of `M` if `D` divides every maximal minor
`(M.submatrix id e).det` and is divisible by every common divisor of all maximal minors. -/
def IsMaximalMinorGCD (M : Matrix r c R) (D : R) : Prop :=
  (∀ e : r ↪ c, D ∣ (M.submatrix id e).det) ∧
    ∀ g, (∀ e : r ↪ c, g ∣ (M.submatrix id e).det) → g ∣ D

theorem isMaximalMinorGCD_def (M : Matrix r c R) (D : R) : M.IsMaximalMinorGCD D ↔
    (∀ e : r ↪ c, D ∣ (M.submatrix id e).det) ∧
      ∀ g, (∀ e : r ↪ c, g ∣ (M.submatrix id e).det) → g ∣ D := Iff.rfl

@[simp, grind =] theorem isMaximalMinorGCD_iff {M : Matrix r c R} {D : R} :
    M.IsMaximalMinorGCD D ↔
      (∀ e : r ↪ c, D ∣ (M.submatrix id e).det) ∧
        ∀ g, (∀ e : r ↪ c, g ∣ (M.submatrix id e).det) → g ∣ D := Iff.rfl

theorem IsMaximalMinorGCD.associated [IsCancelMulZero R] {M : Matrix r c R} {D₁ D₂ : R}
    (h₁ : M.IsMaximalMinorGCD D₁) (h₂ : M.IsMaximalMinorGCD D₂) : Associated D₁ D₂ :=
  associated_of_dvd_dvd (h₂.2 D₁ h₁.1) (h₁.2 D₂ h₂.1)

theorem IsMaximalMinorGCD.of_associated {M : Matrix r c R} {D₁ D₂ : R}
    (h₁ : M.IsMaximalMinorGCD D₁) (h : Associated D₁ D₂) : M.IsMaximalMinorGCD D₂ :=
  ⟨fun e ↦ h.symm.dvd.trans (h₁.1 e), fun g hg ↦ (h₁.2 g hg).trans h.dvd⟩

theorem isMaximalMinorGCD_minorGcd [NormalizedGCDMonoid R] [Fintype c] (M : Matrix r c R) :
    M.IsMaximalMinorGCD M.minorGcd := ⟨minorGcd_dvd M, fun _ hg ↦ dvd_minorGcd_iff.mpr hg⟩

theorem isMaximalMinorGCD_iff_associated_minorGcd [NormalizedGCDMonoid R] [Fintype c]
    {M : Matrix r c R} {D : R} : M.IsMaximalMinorGCD D ↔ Associated D M.minorGcd :=
  ⟨fun h ↦ h.associated (isMaximalMinorGCD_minorGcd M),
    fun h ↦ (isMaximalMinorGCD_minorGcd M).of_associated h.symm⟩

theorem isMaximalMinorGCD_det_square (M : Matrix r r R) : M.IsMaximalMinorGCD M.det := by
  refine ⟨fun e ↦ ?_, fun g hg ↦ ?_⟩
  · rw [det_submatrix_id_emb_eq_sign_mul_det]; exact dvd_mul_left _ _
  · have h0 := hg (Function.Embedding.refl r)
    rwa [show M.submatrix id (Function.Embedding.refl r) = M from M.submatrix_id_id] at h0

/-- Over an integral domain `R`, a matrix with maximal-minor GCD `D` has generic full row rank iff
`D ≠ 0`. -/
theorem IsMaximalMinorGCD.hasGenericFullRank_iff {σ : Type*} [IsDomain R] [Finite c]
    {M : Matrix r c (MvPolynomial σ R)} {D : MvPolynomial σ R} (hD : M.IsMaximalMinorGCD D) :
    M.HasGenericFullRank ↔ D ≠ 0 := by
  rw [hasGenericFullRank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨e, he⟩ h0 ↦ he (zero_dvd_iff.mp (h0 ▸ hD.1 e)), fun hD0 ↦ ?_⟩
  by_contra hall; push Not at hall
  exact hD0 (zero_dvd_iff.mp (hD.2 0 fun e ↦ by rw [hall e]))

/-- The projective zero set of any maximal-minor GCD `D` is contained in `M.rankDropLocus L`. -/
theorem IsMaximalMinorGCD.projectiveZeroSet_subset_rankDropLocus (L : Type*) [Field L] {σ : Type*}
    [Algebra R L] {M : Matrix r c (MvPolynomial σ R)} {D : MvPolynomial σ R}
    (hD : M.IsMaximalMinorGCD D) : D.projectiveZeroSet L ⊆ M.rankDropLocus L := by
  intro x hx; rw [mem_rankDropLocus_iff]
  intro e v hv hmk; obtain ⟨Q, hQ⟩ := hD.1 e; rw [hQ, map_mul, hx v hv hmk, zero_mul]

/-- Over a field `K`, every row-homogeneous matrix `M` with `[Finite c]` admits a homogeneous
maximal-minor GCD `D` of degree `D.totalDegree`. -/
theorem IsRowHomogeneous.exists_isHomogeneous_isMaximalMinorGCD {σ K : Type*} [Field K] [Finite c]
    {M : Matrix r c (MvPolynomial σ K)} {d : r → ℕ} (hM : M.IsRowHomogeneous d) :
    ∃ D : MvPolynomial σ K, M.IsMaximalMinorGCD D ∧ D.IsHomogeneous D.totalDegree := by
  classical
  have : Fintype c := Fintype.ofFinite c
  let _ : NormalizationMonoid (MvPolynomial σ K) :=
    Classical.choice ((inferInstance : Nonempty (StrongNormalizationMonoid (MvPolynomial σ K))).map
      fun inst ↦ inst.toNormalizationMonoid)
  let _ : NormalizedGCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial σ K)
  refine ⟨M.minorGcd, isMaximalMinorGCD_minorGcd M, ?_⟩
  by_cases h0 : M.minorGcd = 0
  · rw [h0]; exact MvPolynomial.isHomogeneous_zero σ K _
  · obtain ⟨e, he⟩ := hasGenericFullRank_iff_exists_det_submatrix_ne_zero.mp
      ((isMaximalMinorGCD_minorGcd M).hasGenericFullRank_iff.mpr h0)
    exact (hM.det_submatrix e).of_dvd he (minorGcd_dvd M e)

end MinorGCD

/-! ### 4. Maximal-minor GCD characterizations and 1D line-specialization criterion -/

section Characterization

variable {r c σ K : Type*} [Field K] [Fintype r] [DecidableEq r]

/-- Over any field `K` on `ℙ¹(K)`, the rank-drop locus of a row-homogeneous matrix with generic full
row rank and maximal-minor GCD `D` equals `D.projectiveZeroSet K`. -/
theorem IsRowHomogeneous.rankDropLocus_eq_projectiveZeroSet_fin_two [Finite c]
    {M : Matrix r c (MvPolynomial (Fin 2) K)} {d : r → ℕ} (hM : M.IsRowHomogeneous d)
    (hgen : M.HasGenericFullRank) {D : MvPolynomial (Fin 2) K} (hD : M.IsMaximalMinorGCD D) :
    M.rankDropLocus K = D.projectiveZeroSet K := by
  have hD0 : D ≠ 0 := hD.hasGenericFullRank_iff.mp hgen
  obtain ⟨e₀, he₀⟩ := hasGenericFullRank_iff_exists_det_submatrix_ne_zero.mp hgen
  have hD_hom : D.IsHomogeneous D.totalDegree := (hM.det_submatrix e₀).of_dvd he₀ (hD.1 e₀)
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (hD.projectiveZeroSet_subset_rankDropLocus K)
  induction x using Projectivization.ind with | h v hv =>
  rw [hM.mem_rankDropLocus_mk_iff_forall_det_eq_zero K hv] at hx
  rw [hD_hom.mem_projectiveZeroSet_mk_iff hv]
  by_contra hvD
  let L : MvPolynomial (Fin 2) K := MvPolynomial.C (v 1) * MvPolynomial.X 0 -
    MvPolynomial.C (v 0) * MvPolynomial.X 1
  have hL_dvd : ∀ e : r ↪ c, D * L ∣ (M.submatrix id e).det := by
    intro e; obtain ⟨Q, hQ⟩ := hD.1 e
    by_cases hQ0 : Q = 0
    · simp [hQ, hQ0]
    have hQ_hom : Q.IsHomogeneous Q.totalDegree :=
      (hQ ▸ hM.det_submatrix e).of_mul_right hD0
    have hvQ : MvPolynomial.aeval v Q = 0 :=
      (mul_eq_zero.mp (by rw [← map_mul, ← hQ]; exact hx e)).resolve_left hvD
    obtain ⟨R, hR⟩ := hQ_hom.linearForm_dvd_of_aeval_eq_zero hv hvQ
    exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  obtain ⟨S, hS⟩ := hD.2 (D * L) hL_dvd
  have hLS : L * S = 1 :=
    mul_left_cancel₀ hD0 (by calc D * (L * S) = D * L * S := by ring
      _ = D := hS.symm
      _ = D * 1 := (mul_one D).symm)
  have hL_unit : IsUnit L := ⟨⟨L, S, hLS, mul_comm L S ▸ hLS⟩, rfl⟩
  have hL_hom : L.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X K 0).C_mul _).sub ((MvPolynomial.isHomogeneous_X K 1).C_mul _)
  have hL_deg0 : L.totalDegree = 0 :=
    (MvPolynomial.isUnit_iff_totalDegree_eq_zero hL_unit.ne_zero).mp hL_unit
  rw [hL_hom.totalDegree hL_unit.ne_zero] at hL_deg0; exact one_ne_zero hL_deg0

private lemma exists_pow_mul_not_dvd {F : MvPolynomial σ K} (hirr : Irreducible F)
    {D : MvPolynomial σ K} (hD0 : D ≠ 0) :
    ∃ (δ : ℕ) (G : MvPolynomial σ K), ¬ F ∣ G ∧ D = F ^ δ * G := by
  induction hn : D.totalDegree using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases hFD : F ∣ D
    · obtain ⟨Q, hQ⟩ := hFD
      have hQ0 : Q ≠ 0 := fun h ↦ hD0 (by rw [hQ, h, mul_zero])
      have hF_deg : 0 < F.totalDegree := Nat.pos_of_ne_zero
        (mt (MvPolynomial.isUnit_iff_totalDegree_eq_zero hirr.ne_zero).mpr hirr.not_isUnit)
      have hQ_lt : Q.totalDegree < n := by
        have hmul := MvPolynomial.totalDegree_mul_of_isDomain hirr.ne_zero hQ0
        rw [← hQ, hn] at hmul; omega
      obtain ⟨δ, G, hFG, hQG⟩ := ih Q.totalDegree hQ_lt hQ0 rfl
      exact ⟨δ + 1, G, hFG, by rw [hQ, hQG, pow_succ', mul_assoc]⟩
    · exact ⟨0, D, hFD, by simp⟩

/-- **Almost-complete-intersection (ACI) factorization**: over `[IsAlgClosed K]`, `[Finite σ]`,
`[Nontrivial σ]`, if a row-homogeneous matrix `M` has generic full row rank, maximal-minor GCD `D`,
and `F.projectiveZeroSet K ⊆ M.rankDropLocus K` for irreducible homogeneous `F`, then
`∃ δ > 0, ∃ G, ¬ F ∣ G ∧ Associated D (F ^ δ * G)`. -/
theorem IsRowHomogeneous.exists_aci_factorization_of_subset_rankDropLocus [IsAlgClosed K]
    [Finite σ] [Nontrivial σ] [Finite c] {M : Matrix r c (MvPolynomial σ K)} {d : r → ℕ}
    (hM : M.IsRowHomogeneous d) (hgen : M.HasGenericFullRank) {F D : MvPolynomial σ K} {dF : ℕ}
    (hF : F.IsHomogeneous dF) (hirr : Irreducible F) (hD : M.IsMaximalMinorGCD D)
    (hsub : F.projectiveZeroSet K ⊆ M.rankDropLocus K) :
    ∃ (δ : ℕ) (G : MvPolynomial σ K), 0 < δ ∧ ¬ F ∣ G ∧ Associated D (F ^ δ * G) := by
  have hdF : 0 < dF := hF.pos_of_irreducible hirr
  have hD0 : D ≠ 0 := hD.hasGenericFullRank_iff.mp hgen
  obtain ⟨e₀, he₀⟩ := hasGenericFullRank_iff_exists_det_submatrix_ne_zero.mp hgen
  have hsum_pos : 0 < ∑ i, d i := by
    by_contra h0
    have hdet_hom : (M.submatrix id e₀).det.IsHomogeneous 0 :=
      (Nat.eq_zero_of_not_pos h0) ▸ hM.det_submatrix e₀
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hdet_hom.totalDegree he₀)
    have hc0 : (M.submatrix id e₀).det.coeff 0 ≠ 0 := fun h ↦ he₀ (by rw [hc, h, map_zero])
    obtain ⟨x, hxF⟩ := hF.projectiveZeroSet_nonempty hdF
    have hx_det : x ∈ ((M.submatrix id e₀).det).projectiveZeroSet K :=
      (mem_rankDropLocus_iff K).mp (hsub hxF) e₀
    rw [hc, MvPolynomial.projectiveZeroSet_C_of_ne_zero K (by simpa using hc0)] at hx_det
    exact hx_det
  have hF_dvd_D : F ∣ D := hD.2 F fun e ↦ by
    have hsub_e : F.projectiveZeroSet K ⊆ ((M.submatrix id e).det).projectiveZeroSet K :=
      fun x hx ↦ (mem_rankDropLocus_iff K).mp (hsub hx) e
    obtain ⟨m, hm⟩ :=
      (hF.projectiveZeroSet_subset_iff_exists_dvd_pow (hM.det_submatrix e) hsum_pos).mp hsub_e
    exact hirr.prime.dvd_of_dvd_pow hm
  obtain ⟨δ, G, hFG, hDG⟩ := exists_pow_mul_not_dvd hirr hD0
  refine ⟨δ, G, ?_, hFG, hDG ▸ Associated.refl _⟩
  by_contra hδ0
  have hδ : δ = 0 := Nat.eq_zero_of_not_pos hδ0
  subst hδ; rw [pow_zero, one_mul] at hDG; exact hFG (hDG ▸ hF_dvd_D)

/-- **Unconditional necessity for representation matrices**: over `[IsAlgClosed K]`, `[Finite σ]`,
`[Nontrivial σ]`, if a row-homogeneous matrix `M` with maximal-minor GCD `D` represents
`F.projectiveZeroSet K` for irreducible homogeneous `F`, then `∃ δ > 0, Associated D (F ^ δ)`. -/
theorem IsRowHomogeneous.exists_associated_pow_of_isRepresentationMatrix [IsAlgClosed K]
    [Finite σ] [Nontrivial σ] [Finite c] {M : Matrix r c (MvPolynomial σ K)} {d : r → ℕ}
    (hM : M.IsRowHomogeneous d) {F D : MvPolynomial σ K} {dF : ℕ} (hF : F.IsHomogeneous dF)
    (hirr : Irreducible F) (hD : M.IsMaximalMinorGCD D)
    (hrep : M.IsRepresentationMatrix K (F.projectiveZeroSet K)) :
    ∃ δ : ℕ, 0 < δ ∧ Associated D (F ^ δ) := by
  have hdF : 0 < dF := hF.pos_of_irreducible hirr
  obtain ⟨hgen, hlocus⟩ := hrep
  obtain ⟨e₀, he₀⟩ := hasGenericFullRank_iff_exists_det_submatrix_ne_zero.mp hgen
  have hD_hom : D.IsHomogeneous D.totalDegree := (hM.det_submatrix e₀).of_dvd he₀ (hD.1 e₀)
  obtain ⟨m, hm⟩ := (hD_hom.projectiveZeroSet_subset_iff_exists_dvd_pow hF hdF).mp
    (hlocus ▸ hD.projectiveZeroSet_subset_rankDropLocus K)
  obtain ⟨δ, -, hassoc⟩ := (dvd_prime_pow hirr.prime m).mp hm
  obtain ⟨δ', G, hδ', -, hDG⟩ :=
    hM.exists_aci_factorization_of_subset_rankDropLocus hgen hF hirr hD hlocus.symm.subset
  have hFD : F ∣ D := (dvd_pow_self F hδ'.ne').trans ((dvd_mul_right _ G).trans hDG.symm.dvd)
  refine ⟨δ, ?_, hassoc⟩
  by_contra hδ0
  have hδ : δ = 0 := Nat.eq_zero_of_not_pos hδ0
  subst hδ; rw [pow_zero] at hassoc
  exact hirr.not_isUnit (isUnit_of_dvd_one (hFD.trans hassoc.dvd))

/-- **Sharp repaired characterization of representation matrices**: over `[IsAlgClosed K]`,
`[Finite σ]`, `[Nontrivial σ]`, a row-homogeneous matrix `M` with maximal-minor GCD `D` represents
`F.projectiveZeroSet K` (for irreducible homogeneous `F`) iff `(∃ δ > 0, Associated D (F ^ δ))` and
`M.rankDropLocus K ⊆ D.projectiveZeroSet K`. -/
theorem IsRowHomogeneous.isRepresentationMatrix_iff_associated_pow_and_subset [IsAlgClosed K]
    [Finite σ] [Nontrivial σ] [Finite c] {M : Matrix r c (MvPolynomial σ K)} {d : r → ℕ}
    (hM : M.IsRowHomogeneous d) {F D : MvPolynomial σ K} {dF : ℕ} (hF : F.IsHomogeneous dF)
    (hirr : Irreducible F) (hD : M.IsMaximalMinorGCD D) :
    M.IsRepresentationMatrix K (F.projectiveZeroSet K) ↔
      (∃ δ : ℕ, 0 < δ ∧ Associated D (F ^ δ)) ∧ M.rankDropLocus K ⊆ D.projectiveZeroSet K := by
  constructor
  · intro hrep
    obtain ⟨δ, hδ, hassoc⟩ := hM.exists_associated_pow_of_isRepresentationMatrix hF hirr hD hrep
    have hDF : D.projectiveZeroSet K = F.projectiveZeroSet K :=
      (hF.projectiveZeroSet_eq_iff_associated_pow hirr ((hF.pow δ).of_associated hassoc)
        (hD.hasGenericFullRank_iff.mp hrep.1)).mpr ⟨δ, hδ, hassoc⟩
    exact ⟨⟨δ, hδ, hassoc⟩, by rw [hrep.2, hDF]⟩
  · rintro ⟨⟨δ, hδ, hassoc⟩, hcof⟩
    have hD0 : D ≠ 0 := hassoc.ne_zero_iff.mpr (pow_ne_zero δ hirr.ne_zero)
    have hDF : D.projectiveZeroSet K = F.projectiveZeroSet K :=
      (hF.projectiveZeroSet_eq_iff_associated_pow hirr ((hF.pow δ).of_associated hassoc) hD0).mpr
        ⟨δ, hδ, hassoc⟩
    exact ⟨hD.hasGenericFullRank_iff.mpr hD0, Set.Subset.antisymm (hcof.trans_eq hDF)
      (hDF ▸ hD.projectiveZeroSet_subset_rankDropLocus K)⟩

/-- **Unconditional characterization for square matrices**: over `[IsAlgClosed K]`, `[Finite σ]`,
`[Nontrivial σ]`, a square row-homogeneous matrix `M` represents `F.projectiveZeroSet K` (for
irreducible homogeneous `F`) iff `∃ δ > 0, Associated M.det (F ^ δ)`. -/
theorem IsRowHomogeneous.isRepresentationMatrix_square_iff_associated_pow [IsAlgClosed K]
    [Finite σ] [Nontrivial σ] {M : Matrix r r (MvPolynomial σ K)} {d : r → ℕ}
    (hM : M.IsRowHomogeneous d) {F : MvPolynomial σ K} {dF : ℕ} (hF : F.IsHomogeneous dF)
    (hirr : Irreducible F) :
    M.IsRepresentationMatrix K (F.projectiveZeroSet K) ↔
      ∃ δ : ℕ, 0 < δ ∧ Associated M.det (F ^ δ) := by
  rw [hM.isRepresentationMatrix_iff_associated_pow_and_subset hF hirr
      (isMaximalMinorGCD_det_square M),
    rankDropLocus_square K M, and_iff_left Set.Subset.rfl]

/-- **Unconditional characterization on `ℙ¹(K)`**: over `[IsAlgClosed K]`, a row-homogeneous matrix
`M` on `ℙ¹(K)` with maximal-minor GCD `D` represents `F.projectiveZeroSet K` (for irreducible
homogeneous `F`) iff `∃ δ > 0, Associated D (F ^ δ)`. -/
theorem IsRowHomogeneous.isRepresentationMatrix_fin_two_iff_associated_pow [IsAlgClosed K]
    [Finite c] {M : Matrix r c (MvPolynomial (Fin 2) K)} {d : r → ℕ} (hM : M.IsRowHomogeneous d)
    {F D : MvPolynomial (Fin 2) K} {dF : ℕ} (hF : F.IsHomogeneous dF) (hirr : Irreducible F)
    (hD : M.IsMaximalMinorGCD D) :
    M.IsRepresentationMatrix K (F.projectiveZeroSet K) ↔
      ∃ δ : ℕ, 0 < δ ∧ Associated D (F ^ δ) := by
  rw [hM.isRepresentationMatrix_iff_associated_pow_and_subset hF hirr hD]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨δ, -, hassoc⟩ := h
  rw [hM.rankDropLocus_eq_projectiveZeroSet_fin_two
    (hD.hasGenericFullRank_iff.mpr (hassoc.ne_zero_iff.mpr (pow_ne_zero δ hirr.ne_zero))) hD]

/-- **1D affine-line specialization criterion for maximal-minor GCDs**: if `F` is homogeneous of
degree `dF` dividing every maximal minor of row-homogeneous `M`, some minor does not vanish at `b`,
and a `Polynomial K`-linear combination of `MvPolynomial.lineEval a b (M.submatrix id e).det` equals
a nonzero `P` of degree `≤ dF`, then `M.IsMaximalMinorGCD F`. -/
theorem isMaximalMinorGCD_of_dvd_and_lineEval_bezout [Finite c]
    {M : Matrix r c (MvPolynomial σ K)} {d : r → ℕ} (hM : M.IsRowHomogeneous d)
    {F : MvPolynomial σ K} {dF : ℕ} (hF : F.IsHomogeneous dF)
    (hdvd : ∀ e : r ↪ c, F ∣ (M.submatrix id e).det) (a b : σ → K)
    (hb : ∃ e₀ : r ↪ c, MvPolynomial.aeval b (M.submatrix id e₀).det ≠ 0)
    (S : Finset (r ↪ c)) (u : (r ↪ c) → Polynomial K) {P : Polynomial K} (hP0 : P ≠ 0)
    (hPdeg : P.natDegree ≤ dF)
    (hbez : ∑ e ∈ S, u e * MvPolynomial.lineEval a b (M.submatrix id e).det = P) :
    M.IsMaximalMinorGCD F := by
  obtain ⟨D, hD, hD_hom⟩ := hM.exists_isHomogeneous_isMaximalMinorGCD
  obtain ⟨e₀, he₀⟩ := hb
  have hbD : MvPolynomial.aeval b D ≠ 0 := by
    obtain ⟨Q, hQ⟩ := hD.1 e₀; exact fun h0 ↦ he₀ (by rw [hQ, map_mul, h0, zero_mul])
  have hline_dvd_P : MvPolynomial.lineEval a b D ∣ P := by
    rw [← hbez]
    exact Finset.dvd_sum fun e _ ↦
      dvd_mul_of_dvd_right (map_dvd (MvPolynomial.lineEval a b) (hD.1 e)) (u e)
  exact hD.of_associated
    (MvPolynomial.IsHomogeneous.associated_of_dvd_of_lineEval_natDegree_le hF hD_hom (hD.2 F hdvd)
      hbD ((Polynomial.natDegree_le_of_dvd hline_dvd_P hP0).trans hPdeg))

end Characterization

/-! ### 5. Non-vacuity and separating witnesses -/

section Witnesses

variable (K : Type*) [Field K]

/-- The `2 × 2` symmetric linear matrix `[[X 0, X 1], [X 1, X 2]]` over `K[X₀, X₁, X₂]`. -/
noncomputable def conicRepWitnessMatrix : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then MvPolynomial.X 0
    else if i = 1 ∧ j = 1 then MvPolynomial.X 2 else MvPolynomial.X 1

theorem conicRepWitnessMatrix_def : conicRepWitnessMatrix K = Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then MvPolynomial.X 0
    else if i = 1 ∧ j = 1 then MvPolynomial.X 2 else MvPolynomial.X 1 := rfl

@[simp, grind =] theorem conicRepWitnessMatrix_apply (i j : Fin 2) : conicRepWitnessMatrix K i j =
    if i = 0 ∧ j = 0 then MvPolynomial.X 0
    else if i = 1 ∧ j = 1 then MvPolynomial.X 2 else MvPolynomial.X 1 := rfl

theorem isUniformHomogeneous_conicRepWitnessMatrix :
    (conicRepWitnessMatrix K).IsUniformHomogeneous 1 := fun i j ↦ by
  rw [conicRepWitnessMatrix_apply]; split_ifs <;> exact MvPolynomial.isHomogeneous_X K _

theorem det_conicRepWitnessMatrix : (conicRepWitnessMatrix K).det =
    MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by
  simp [Matrix.det_fin_two, pow_two]

/-- Positive witness: `conicRepWitnessMatrix K` represents `V_+(X₀ X₂ - X₁²) ⊆ ℙ²(K)`. -/
theorem isRepresentationMatrix_conicRepWitnessMatrix :
    (conicRepWitnessMatrix K).IsRepresentationMatrix K (MvPolynomial.projectiveZeroSet K
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) K)) := by
  refine ⟨hasGenericFullRank_square_iff.mpr ?_, by
    rw [rankDropLocus_square, det_conicRepWitnessMatrix]⟩
  rw [det_conicRepWitnessMatrix]
  exact fun h0 ↦ by simpa using congrArg (MvPolynomial.eval (![1, 0, 1] : Fin 3 → K)) h0

/-- Negative witness: the zero `1 × 2` polynomial matrix does not have generic full row rank. -/
theorem not_hasGenericFullRank_zero :
    ¬ (0 : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 3) K)).HasGenericFullRank := by
  rw [hasGenericFullRank_iff_exists_det_submatrix_ne_zero]; push Not; intro e; simp

/-- Negative witness: `[X 0 + 1]` is not row-homogeneous of degree `1`. -/
theorem not_isRowHomogeneous_add_one : ¬ (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦
    (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) K)).IsRowHomogeneous (fun _ ↦ 1) := fun h ↦ by
  have h0 := (h 0 0).coeff_eq_zero (d := 0) (by simp); simp [MvPolynomial.coeff_zero_X] at h0

/-- The `1 × 2` homogeneous degree-`2` matrix `[X 0 * X 2, X 1 * X 2]` on `ℙ²(K)`. -/
noncomputable def cofactorLocusWitnessMatrix : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 3) K) :=
  Matrix.of fun _ j ↦
    if j = 0 then MvPolynomial.X 0 * MvPolynomial.X 2 else MvPolynomial.X 1 * MvPolynomial.X 2

theorem cofactorLocusWitnessMatrix_def : cofactorLocusWitnessMatrix K = Matrix.of fun _ j ↦
    if j = 0 then MvPolynomial.X 0 * MvPolynomial.X 2
    else MvPolynomial.X 1 * MvPolynomial.X 2 := rfl

@[simp, grind =] theorem cofactorLocusWitnessMatrix_apply (i : Fin 1) (j : Fin 2) :
    cofactorLocusWitnessMatrix K i j = if j = 0 then MvPolynomial.X 0 * MvPolynomial.X 2
    else MvPolynomial.X 1 * MvPolynomial.X 2 := rfl

theorem isUniformHomogeneous_cofactorLocusWitnessMatrix :
    (cofactorLocusWitnessMatrix K).IsUniformHomogeneous 2 := fun i j ↦ by
  rw [cofactorLocusWitnessMatrix_apply]
  split_ifs <;> exact (MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)

theorem hasGenericFullRank_cofactorLocusWitnessMatrix :
    (cofactorLocusWitnessMatrix K).HasGenericFullRank := by
  rw [hasGenericFullRank_iff_exists_det_submatrix_ne_zero]
  refine ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  simp only [Matrix.det_fin_one, Matrix.submatrix_apply, cofactorLocusWitnessMatrix_apply]
  exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 2)

/-- `X 2` is a maximal-minor GCD of `cofactorLocusWitnessMatrix K` over any field `K`. -/
theorem isMaximalMinorGCD_cofactorLocusWitnessMatrix :
    (cofactorLocusWitnessMatrix K).IsMaximalMinorGCD (MvPolynomial.X 2) := by
  let e0 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e1 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have he0 : e0 0 = 0 := rfl; have he1 : e1 0 = 1 := rfl
  refine isMaximalMinorGCD_of_dvd_and_lineEval_bezout
    (isUniformHomogeneous_cofactorLocusWitnessMatrix K).isRowHomogeneous
    (MvPolynomial.isHomogeneous_X K 2) (fun e ↦ ?_) (![0, 1, 0]) (![1, 0, 1]) ⟨e0, by simp [he0]⟩
    {e0, e1} (fun e ↦ if e = e0 then 0 else Polynomial.C 1) (P := Polynomial.X)
    Polynomial.X_ne_zero (by simp) ?_
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply, cofactorLocusWitnessMatrix_apply]
    split_ifs <;> exact dvd_mul_left _ _
  · have hne : e0 ≠ e1 := fun h ↦ Fin.zero_ne_one (by rw [← he0, ← he1, h])
    rw [Finset.sum_pair hne]; simp [hne.symm, he1]

/-- Negative witness: `1` is not a maximal-minor GCD of `cofactorLocusWitnessMatrix K`. -/
theorem not_isMaximalMinorGCD_cofactorLocusWitnessMatrix_one :
    ¬ (cofactorLocusWitnessMatrix K).IsMaximalMinorGCD 1 := fun h1 ↦ by
  have hunit : IsUnit (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) :=
    isUnit_of_dvd_one (h1.2 _ (isMaximalMinorGCD_cofactorLocusWitnessMatrix K).1)
  simpa using (MvPolynomial.isUnit_iff_totalDegree_eq_zero (MvPolynomial.X_ne_zero 2)).mp hunit

/-- Separating witness: over any field `K`, `cofactorLocusWitnessMatrix K` drops rank at
`[0 : 0 : 1] ∉ V_+(X 2)`, so it fails to represent `V_+(X 2)` despite having generic full row rank
and maximal-minor GCD `X 2`. -/
theorem not_isRepresentationMatrix_cofactorLocusWitnessMatrix :
    ¬ (cofactorLocusWitnessMatrix K).IsRepresentationMatrix K
      ((MvPolynomial.X 2 : MvPolynomial (Fin 3) K).projectiveZeroSet K) := fun hrep ↦ by
  have hv : (![0, 0, 1] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
  have hmem : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) hv ∈
      (cofactorLocusWitnessMatrix K).rankDropLocus K := by
    rw [(isUniformHomogeneous_cofactorLocusWitnessMatrix K).isRowHomogeneous
      |>.mem_rankDropLocus_mk_iff_forall_det_eq_zero K hv]
    intro e; rw [Matrix.det_fin_one, Matrix.submatrix_apply, cofactorLocusWitnessMatrix_apply]
    split_ifs <;> simp
  rw [hrep.2, (MvPolynomial.isHomogeneous_X K 2).mem_projectiveZeroSet_mk_iff hv] at hmem
  simp at hmem

/-- The `1 × 1` homogeneous degree-`3` matrix `[X 0 * (X 0 ^ 2 + X 1 ^ 2)]` over `ℚ[X₀, X₁]`. -/
noncomputable def nonAlgClosedWitnessMatrix : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℚ) :=
  Matrix.of fun _ _ ↦ MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)

theorem nonAlgClosedWitnessMatrix_def : nonAlgClosedWitnessMatrix = Matrix.of fun _ _ ↦
    MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := rfl

@[simp, grind =] theorem nonAlgClosedWitnessMatrix_apply (i j : Fin 1) :
    nonAlgClosedWitnessMatrix i j =
      MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := rfl

theorem isUniformHomogeneous_nonAlgClosedWitnessMatrix :
    nonAlgClosedWitnessMatrix.IsUniformHomogeneous 3 := fun _ _ ↦
  (MvPolynomial.isHomogeneous_X ℚ 0).mul
    ((MvPolynomial.isHomogeneous_X_pow 0 2).add (MvPolynomial.isHomogeneous_X_pow 1 2))

/-- Over `ℚ`, `nonAlgClosedWitnessMatrix` represents `V_+(X 0) ⊆ ℙ¹(ℚ)`. -/
theorem isRepresentationMatrix_nonAlgClosedWitnessMatrix :
    nonAlgClosedWitnessMatrix.IsRepresentationMatrix ℚ
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).projectiveZeroSet ℚ) := by
  have hdet : nonAlgClosedWitnessMatrix.det = nonAlgClosedWitnessMatrix 0 0 := by simp
  refine ⟨hasGenericFullRank_square_iff.mpr ?_, ?_⟩
  · rw [hdet, nonAlgClosedWitnessMatrix_apply]
    exact fun h0 ↦ by simpa using congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
  · rw [rankDropLocus_square, hdet]; ext x
    induction x using Projectivization.ind with | h v hv =>
    rw [(isUniformHomogeneous_nonAlgClosedWitnessMatrix 0 0).mem_projectiveZeroSet_mk_iff hv,
      (MvPolynomial.isHomogeneous_X ℚ 0).mem_projectiveZeroSet_mk_iff hv,
      nonAlgClosedWitnessMatrix_apply]
    simp only [map_mul, map_add, map_pow, MvPolynomial.aeval_X, mul_eq_zero]
    exact ⟨fun h ↦ h.elim id fun hsq ↦ by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)], Or.inl⟩

/-- Separating witness (necessity of `[IsAlgClosed K]`): `nonAlgClosedWitnessMatrix.det` is not
associated to `(X 0) ^ δ` in `ℚ[X₀, X₁]` for any `δ : ℕ`, although it represents `V_+(X 0)` over
`ℚ`. -/
theorem not_exists_associated_pow_det_nonAlgClosedWitnessMatrix :
    ¬ ∃ δ : ℕ, Associated nonAlgClosedWitnessMatrix.det
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ δ) := by
  rintro ⟨δ, u, hu⟩
  rw [show nonAlgClosedWitnessMatrix.det =
    MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) by simp] at hu
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hu
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 1 := ⟨δ - 1, by omega⟩
    have hcancel : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) *
        (u : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 0 ^ k :=
      mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) (by
        rw [← mul_assoc, hu, pow_succ'])
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hcancel
    · have hu_unit := u.isUnit.map (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ))
      have h0 : MvPolynomial.eval (![0, 1] : Fin 2 → ℚ) (u : MvPolynomial (Fin 2) ℚ) = 0 := by
        simpa [zero_pow hk.ne'] using congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)) hcancel
      exact not_isUnit_zero (h0 ▸ hu_unit)

end Witnesses

end Matrix
