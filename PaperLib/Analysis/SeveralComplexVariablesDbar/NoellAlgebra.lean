module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Analysis.Complex.CoordinateRealification
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Polynomiality, Polarization, Linear Shears, and Segre Variety for Noell Bumping

Under standard Lean axioms, polynomial, linear-change-of-variables, and Segre-polarization
foundations supporting
`Complex.noell_homogeneousBumping`:
1. **Polynomiality & polarization**: Every `C^∞` positively real-homogeneous function of integer
   degree `d` on `ℂ^n` is a homogeneous real polynomial in `2n` real coordinates
   (`TauCeti.complexPiEquivRealPi`), extends to a Hermitian-symmetric complex polynomial
   `polarizeRealPoly` on `ℂ^n × ℂ^n`, and has polynomial Levi-form matrix `leviRealMatrixPoly`.
2. **One-step monic shear**: Any polynomial of positive degree can be linearly sheared via
   `MvPolynomial.linearSubstAlgEquiv` to be monic of the same degree in `X 0`.
3. **Segre polarization**: Along a holomorphic curve where `P ∘ f = Re h`, `P` agrees with the real
   part of a holomorphic polynomial of total degree `≤ 2 * k` on the Zariski closure of the curve.
-/

@[expose] public section

open Filter Metric MvPolynomial Set
open scoped ComplexConjugate ContDiff Matrix Topology

namespace Complex

/-! ### Real/Complex Coordinate Bridges and Polynomiality of Smooth Homogeneous Functions -/

section Polynomiality

/-- Standard `ℝ`-basis vector of `ℂ^n` corresponding to real coordinate `i : Fin (2 * n)`. -/
noncomputable def realBasisVec (n : ℕ) (i : Fin (2 * n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 ((TauCeti.complexPiEquivRealPi n).symm (Pi.single i (1 : ℝ)))

/-- Expansion of `z ∈ ℂ^n` in the real basis `realBasisVec n`. -/
theorem eq_sum_realCoords_smul_realBasisVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    z = ∑ i : Fin (2 * n), (TauCeti.complexPiEquivRealPi n z.ofLp i) • realBasisVec n i := by
  apply WithLp.ofLp_injective 2
  apply (TauCeti.complexPiEquivRealPi n).injective
  rw [WithLp.ofLp_sum, map_sum]
  ext j
  simp only [Finset.sum_apply, WithLp.ofLp_smul, realBasisVec, map_smul,
    Pi.smul_apply, smul_eq_mul, ContinuousLinearEquiv.apply_symm_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Squared Euclidean norm expressed in terms of `TauCeti.complexPiEquivRealPi n`. -/
theorem norm_sq_eq_sum_realCoords_sq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ∑ i : Fin (2 * n), (TauCeti.complexPiEquivRealPi n z.ofLp i) ^ 2 := by
  rw [← (TauCeti.complexEuclideanRealLinearIsometryEquiv n).norm_map z,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, TauCeti.ofLp_complexEuclideanRealLinearIsometryEquiv]

private lemma iteratedDeriv_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z : E) (d : ℕ) :
    iteratedDeriv d (fun t : ℝ ↦ f (t • z)) 0 = iteratedFDeriv ℝ d f 0 (fun _ ↦ z) := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z
  have hfn : (fun t : ℝ ↦ f (t • z)) = f ∘ L := by ext t; simp [L]
  rw [hfn, iteratedDeriv_eq_iteratedFDeriv]
  have hcomp := L.iteratedFDeriv_comp_right
    (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (d : ℕ∞) ≤ ⊤))) (0 : ℝ) (i := d) le_rfl
  have h0 : L (0 : ℝ) = (0 : E) := map_zero L
  rw [hcomp, h0]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, L]

private lemma iteratedDeriv_pow_self_zero (d : ℕ) :
    iteratedDeriv d (fun s : ℝ ↦ s ^ d) 0 = (Nat.factorial d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun s : ℝ ↦ s ^ (d + 1)) = fun s : ℝ ↦ ((d + 1 : ℕ) : ℝ) * s ^ d := by
      ext s
      simp [(hasDerivAt_pow (d + 1) s).deriv]
    rw [hderiv, iteratedDeriv_const_mul_field, ih, Nat.factorial_succ]
    push_cast; ring

/-- Every `C^∞` positively real-homogeneous function of integer degree `d` on `ℂ^n` is the
evaluation of a homogeneous real multivariate polynomial of degree `d` in the `2n` real
coordinates `TauCeti.complexPiEquivRealPi n`. -/
theorem exists_mvPoly_of_contDiff_isRealHomogeneous {n d : ℕ}
    {P : EuclideanSpace ℂ (Fin n) → ℝ} (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous n (d : ℝ) P) :
    ∃ Q : MvPolynomial (Fin (2 * n)) ℝ, Q.IsHomogeneous d ∧
      ∀ z : EuclideanSpace ℂ (Fin n),
        P z = MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q := by
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ EuclideanSpace ℂ (Fin n)) ℝ :=
    iteratedFDeriv ℝ d P 0
  let Q : MvPolynomial (Fin (2 * n)) ℝ :=
    MvPolynomial.C ((Nat.factorial d : ℝ)⁻¹ : ℝ) *
      ∑ α : Fin d → Fin (2 * n),
        MvPolynomial.C (M (fun r ↦ realBasisVec n (α r))) *
          ∏ r : Fin d, MvPolynomial.X (α r)
  refine ⟨Q, ?_, fun z ↦ ?_⟩
  · have hsum_hom : (∑ α : Fin d → Fin (2 * n),
        MvPolynomial.C (M (fun r ↦ realBasisVec n (α r))) *
          ∏ r : Fin d, (MvPolynomial.X (α r) : MvPolynomial (Fin (2 * n)) ℝ)).IsHomogeneous d := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
      have hprod :
          (∏ r : Fin d, (MvPolynomial.X (α r) : MvPolynomial (Fin (2 * n)) ℝ)).IsHomogeneous
            (∑ _r : Fin d, 1) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun r _ ↦
          MvPolynomial.isHomogeneous_X ℝ (α r)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        (MvPolynomial.isHomogeneous_C (Fin (2 * n))
          (M (fun r ↦ realBasisVec n (α r)))).mul hprod
    simpa using
      (MvPolynomial.isHomogeneous_C (Fin (2 * n)) ((Nat.factorial d : ℝ)⁻¹)).mul hsum_hom
  · have hcont1 : ContDiff ℝ ∞ (fun t : ℝ ↦ P (t • z)) :=
      hP_sm.comp (contDiff_id.smul contDiff_const)
    have hcont2 : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ d * P z) :=
      (contDiff_id.pow d).mul contDiff_const
    have heq_pos : ∀ t : ℝ, 0 < t →
        iteratedDeriv d (fun s : ℝ ↦ P (s • z)) t =
          iteratedDeriv d (fun s : ℝ ↦ s ^ d * P z) t := fun t ht ↦ by
      refine Filter.EventuallyEq.iteratedDeriv_eq d ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hP_hom s (le_of_lt hs) z, Real.rpow_natCast]
    have hlim1 : Tendsto (iteratedDeriv d (fun s : ℝ ↦ P (s • z))) (𝓝[>] 0)
        (𝓝 (iteratedDeriv d (fun s : ℝ ↦ P (s • z)) 0)) :=
      (hcont1.continuous_iteratedDeriv d (by simp)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim2 : Tendsto (iteratedDeriv d (fun s : ℝ ↦ s ^ d * P z)) (𝓝[>] 0)
        (𝓝 (iteratedDeriv d (fun s : ℝ ↦ s ^ d * P z) 0)) :=
      (hcont2.continuous_iteratedDeriv d (by simp)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hderiv_eq : iteratedDeriv d (fun s : ℝ ↦ P (s • z)) 0 =
        iteratedDeriv d (fun s : ℝ ↦ s ^ d * P z) 0 := by
      refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht using (heq_pos t ht).symm
    have hpow : iteratedDeriv d (fun s : ℝ ↦ s ^ d * P z) 0 = (Nat.factorial d : ℝ) * P z := by
      have hmul : (fun s : ℝ ↦ s ^ d * P z) = fun s : ℝ ↦ P z * s ^ d := by
        ext s; ring
      rw [hmul, iteratedDeriv_const_mul_field, iteratedDeriv_pow_self_zero]
      ring
    have hMz : M (fun _ ↦ z) = (Nat.factorial d : ℝ) * P z := by
      rw [← iteratedDeriv_comp_smul hP_sm z d, hderiv_eq, hpow]
    have hM_expand : M (fun _ ↦ z) =
        ∑ α : Fin d → Fin (2 * n),
          (∏ r : Fin d, TauCeti.complexPiEquivRealPi n z.ofLp (α r)) *
            M (fun r ↦ realBasisVec n (α r)) := by
      have harg : (fun _ : Fin d ↦ z) =
          fun _ ↦ ∑ i : Fin (2 * n),
            (TauCeti.complexPiEquivRealPi n z.ofLp i) • realBasisVec n i :=
        funext fun _ ↦ eq_sum_realCoords_smul_realBasisVec z
      rw [harg, ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [ContinuousMultilinearMap.map_smul_univ]; rfl
    have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hevalQ : MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q =
        (Nat.factorial d : ℝ)⁻¹ * M (fun _ ↦ z) := by
      simp only [Q, map_mul, eval_C, map_sum, map_prod, eval_X, hM_expand]
      congr 1; refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    rw [hevalQ, hMz, inv_mul_cancel_left₀ hfac_ne]

/-- Polarize a real polynomial in `2n` real coordinates `(x_0, y_0, ..., x_{n-1}, y_{n-1})` into a
complex polynomial in `(z, w) ∈ ℂ^n × ℂ^n` via `x_j = (z_j + w_j) / 2`,
`y_j = (z_j - w_j) / (2 * I)`. -/
noncomputable def polarizeRealPoly (n : ℕ) (Q : MvPolynomial (Fin (2 * n)) ℝ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.aeval (fun i : Fin (2 * n) ↦
    let j : Fin n := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then
      MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
    else
      MvPolynomial.C ((2 * I : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))) Q

/-- Evaluating `polarizeRealPoly n Q` on `(z, conj z)` recovers
`((eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q) : ℂ)`. -/
theorem eval_polarizeRealPoly_self {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.eval (Sum.elim (fun j ↦ z.ofLp j) (fun j ↦ conj (z.ofLp j)))
        (polarizeRealPoly n Q) =
      ((MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q : ℝ) : ℂ) := by
  rw [polarizeRealPoly]
  have hcomp :
      (MvPolynomial.eval (Sum.elim (fun j ↦ z.ofLp j) (fun j ↦ conj (z.ofLp j)))).comp
        (MvPolynomial.aeval (fun i : Fin (2 * n) ↦
          let j : Fin n := ⟨i.val / 2, by omega⟩
          if i.val % 2 = 0 then
            MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
          else
            MvPolynomial.C ((2 * I : ℂ)⁻¹) *
              (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)))).toRingHom =
      (algebraMap ℝ ℂ).comp (MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X,
        Complex.coe_algebraMap]
      let j : Fin n := ⟨i.val / 2, by omega⟩
      by_cases h : i.val % 2 = 0
      · simp only [h, ↓reduceIte, map_mul, eval_C, map_add, eval_X, Sum.elim_inl, Sum.elim_inr]
        have hi : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hcoord : TauCeti.complexPiEquivRealPi n z.ofLp i = (z.ofLp j).re := by
          rw [hi, TauCeti.complexPiEquivRealPi_apply_two_mul]
        rw [hcoord, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      · simp only [h, ↓reduceIte, map_mul, eval_C, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr]
        have hi : i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hcoord : TauCeti.complexPiEquivRealPi n z.ofLp i = (z.ofLp j).im := by
          rw [hi, TauCeti.complexPiEquivRealPi_apply_two_mul_add_one]
        rw [hcoord, Complex.sub_conj]
        have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
        field_simp [h2I]
        push_cast; rfl
  have h := congrArg (fun φ ↦ φ Q) hcomp
  simpa using h

/-- Hermitian symmetry of `polarizeRealPoly n Q`: conjugating `eval (z, w) (polarizeRealPoly Q)`
equals `eval (conj w, conj z) (polarizeRealPoly Q)`. -/
theorem conj_eval_polarizeRealPoly {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (z w : Fin n → ℂ) :
    conj (MvPolynomial.eval (Sum.elim z w) (polarizeRealPoly n Q)) =
      MvPolynomial.eval (Sum.elim (fun j ↦ conj (w j)) (fun j ↦ conj (z j)))
        (polarizeRealPoly n Q) := by
  rw [polarizeRealPoly]
  let f1 : MvPolynomial (Fin (2 * n)) ℝ →+* ℂ :=
    (starRingEnd ℂ).comp
      ((MvPolynomial.eval (Sum.elim z w)).comp
        (MvPolynomial.aeval (fun i : Fin (2 * n) ↦
          let j : Fin n := ⟨i.val / 2, by omega⟩
          if i.val % 2 = 0 then
            MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
          else
            MvPolynomial.C ((2 * I : ℂ)⁻¹) *
              (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)))).toRingHom)
  let f2 : MvPolynomial (Fin (2 * n)) ℝ →+* ℂ :=
    (MvPolynomial.eval (Sum.elim (fun j ↦ conj (w j)) (fun j ↦ conj (z j)))).comp
      (MvPolynomial.aeval (fun i : Fin (2 * n) ↦
        let j : Fin n := ⟨i.val / 2, by omega⟩
        if i.val % 2 = 0 then
          MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
        else
          MvPolynomial.C ((2 * I : ℂ)⁻¹) *
            (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)))).toRingHom
  have heq : f1 = f2 := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f1, f2]
    · intro i
      simp only [f1, f2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      by_cases h : i.val % 2 = 0
      · simp only [h, ↓reduceIte, map_mul, eval_C, map_add, eval_X, Sum.elim_inl, Sum.elim_inr,
          map_inv₀, map_ofNat]
        ring
      · simp only [h, ↓reduceIte, map_mul, eval_C, map_sub, eval_X, Sum.elim_inl, Sum.elim_inr,
          map_inv₀, map_ofNat, Complex.conj_I]
        have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
        field_simp [h2I]; ring
  exact congrArg (fun φ ↦ φ Q) heq

/-- If `Q` is homogeneous of degree `d`, then `polarizeRealPoly n Q` has total degree at
most `d`. -/
theorem totalDegree_polarizeRealPoly_le {n d : ℕ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hQ : Q.IsHomogeneous d) : (polarizeRealPoly n Q).totalDegree ≤ d := by
  rw [polarizeRealPoly]
  let g : Fin (2 * n) → MvPolynomial (Fin n ⊕ Fin n) ℂ := fun i ↦
    let j : Fin n := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then
      MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
    else
      MvPolynomial.C ((2 * I : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦ by
    dsimp only [g]
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_add _ _).trans
        (max_le (totalDegree_X _).le (totalDegree_X _).le)
    · simp only [h, ↓reduceIte]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_sub _ _).trans
        (max_le (totalDegree_X _).le (totalDegree_X _).le)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  have hs_deg : s.sum (fun _ k ↦ k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (MvPolynomial.mem_support_iff.mp hs)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC_deg :
      ((algebraMap ℝ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (Q.coeff s)).totalDegree = 0 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
  rw [hC_deg, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin (2 * n), (g i ^ s i).totalDegree
      ≤ ∑ i : Fin (2 * n), s i * (g i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i : Fin (2 * n), s i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg_deg i)
    _ = d := by simpa [Finsupp.sum_fintype] using hs_deg

/-- Smoothness (`C^∞`) of real multivariate polynomial evaluation. -/
theorem contDiff_eval_mvPoly {N : ℕ} (Q : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ ∞ (fun y : Fin N → ℝ ↦ MvPolynomial.eval y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const (c := a)
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p j hp =>
    have hproj : ContDiff ℝ ∞ (fun y : Fin N → ℝ ↦ y j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).contDiff
    simpa [map_mul, eval_X] using hp.mul hproj

/-- Second-order partial derivatives of `MvPolynomial.eval · Q` are given by
`pderiv j (pderiv i Q)`. -/
theorem fderiv_fderiv_eval_mvPoly {N : ℕ} (Q : MvPolynomial (Fin N) ℝ) (x v w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : Fin N → ℝ ↦ MvPolynomial.eval y Q)) x v w =
      ∑ i : Fin N, ∑ j : Fin N,
        MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) * v j * w i := by
  have h1 : fderiv ℝ (fun y : Fin N → ℝ ↦ MvPolynomial.eval y Q) =
      fun y ↦ ∑ i : Fin N, MvPolynomial.eval y (MvPolynomial.pderiv i Q) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i := by
    ext y u; exact congrArg (fun L ↦ L u) (MvPolynomial.hasFDerivAt_eval Q y).fderiv
  rw [h1]
  have hterm : ∀ i : Fin N, HasFDerivAt
      (fun y : Fin N → ℝ ↦ MvPolynomial.eval y (MvPolynomial.pderiv i Q) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)
      ((∑ j : Fin N, MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) x :=
    fun i ↦ (MvPolynomial.hasFDerivAt_eval (MvPolynomial.pderiv i Q) x).smul_const _
  have hsum : HasFDerivAt
      (fun y : Fin N → ℝ ↦ ∑ i : Fin N, MvPolynomial.eval y (MvPolynomial.pderiv i Q) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)
      (∑ i : Fin N, (∑ j : Fin N,
        MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  rw [hsum.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_mul]

/-- The standard almost-complex structure matrix `J` on `ℝ^{2n}` representing multiplication by `I`
in the coordinates `TauCeti.complexPiEquivRealPi n`. -/
noncomputable def realJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a b ↦
    if a.val / 2 = b.val / 2 then
      if a.val % 2 = 0 ∧ b.val % 2 = 1 then -1
      else if a.val % 2 = 1 ∧ b.val % 2 = 0 then 1
      else 0
    else 0

/-- Entry formula for `realJ n`. -/
@[simp] theorem realJ_apply (n : ℕ) (a b : Fin (2 * n)) :
    realJ n a b =
      if a.val / 2 = b.val / 2 then
        if a.val % 2 = 0 ∧ b.val % 2 = 1 then -1
        else if a.val % 2 = 1 ∧ b.val % 2 = 0 then 1
        else 0
      else 0 := by
  rfl

/-- Matrix action of `realJ n` matches multiplication by `I` under
`TauCeti.complexPiEquivRealPi n`. -/
theorem realJ_mulVec {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    realJ n *ᵥ TauCeti.complexPiEquivRealPi n v.ofLp =
      TauCeti.complexPiEquivRealPi n (I • v).ofLp := by
  ext a
  simp only [Matrix.mulVec, dotProduct, realJ, Matrix.of_apply]
  have hI : ∀ j : Fin n, ((I • v).ofLp j) = I * v.ofLp j := fun j ↦ rfl
  let j : Fin n := ⟨a.val / 2, by omega⟩
  by_cases ha : a.val % 2 = 0
  · have ha_eq : a = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [ha_eq, TauCeti.complexPiEquivRealPi_apply_two_mul, hI, Complex.I_mul]
    change ∑ x, _ = -(v.ofLp j).im
    rw [Finset.sum_eq_single ⟨2 * j.val + 1, by omega⟩]
    · simp [TauCeti.complexPiEquivRealPi_apply_two_mul_add_one,
        show (2 * j.val) / 2 = j.val by omega, show (2 * j.val + 1) / 2 = j.val by omega,
        show (2 * j.val) % 2 = 0 by omega, show (2 * j.val + 1) % 2 = 1 by omega]
    · intro b _ hb
      by_cases h1 : j.val = b.val / 2
      · by_cases h2 : b.val % 2 = 1
        · exact absurd (Fin.ext (by dsimp; omega)) hb
        · simp [h1, h2]
      · simp [show (2 * j.val) / 2 = j.val by omega, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have ha1 : a.val % 2 = 1 := by omega
    have ha_eq : a = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [ha_eq, TauCeti.complexPiEquivRealPi_apply_two_mul_add_one, hI, Complex.I_mul]
    change ∑ x, _ = (v.ofLp j).re
    rw [Finset.sum_eq_single ⟨2 * j.val, by omega⟩]
    · simp [TauCeti.complexPiEquivRealPi_apply_two_mul,
        show (2 * j.val) / 2 = j.val by omega, show (2 * j.val + 1) / 2 = j.val by omega,
        show (2 * j.val) % 2 = 0 by omega, show (2 * j.val + 1) % 2 = 1 by omega]
    · intro b _ hb
      by_cases h1 : j.val = b.val / 2
      · by_cases h2 : b.val % 2 = 0
        · exact absurd (Fin.ext (by dsimp; omega)) hb
        · simp [h1, h2]
      · simp [show (2 * j.val + 1) / 2 = j.val by omega, h1]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Polynomial `2n × 2n` real matrix representing `4 * Re(L_P)` on `ℝ^{2n}`:
`H_Q(x) = D²Q(x) + Jᵀ D²Q(x) J`. -/
noncomputable def leviRealMatrixPoly {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin (2 * n)) ℝ) :=
  Matrix.of fun a b ↦
    MvPolynomial.pderiv a (MvPolynomial.pderiv b Q) +
      ∑ c : Fin (2 * n), ∑ d : Fin (2 * n),
        MvPolynomial.C (realJ n c a * realJ n d b) *
          MvPolynomial.pderiv c (MvPolynomial.pderiv d Q)

/-- Entry formula for `leviRealMatrixPoly Q`. -/
@[simp] theorem leviRealMatrixPoly_apply {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (a b : Fin (2 * n)) :
    leviRealMatrixPoly Q a b =
      MvPolynomial.pderiv a (MvPolynomial.pderiv b Q) +
        ∑ c : Fin (2 * n), ∑ d : Fin (2 * n),
          MvPolynomial.C (realJ n c a * realJ n d b) *
            MvPolynomial.pderiv c (MvPolynomial.pderiv d Q) := by
  rfl

/-- Evaluating `leviRealMatrixPoly Q` at `TauCeti.complexPiEquivRealPi n z.ofLp` reproduces
`4 * (TauCeti.leviForm P z v w).re`. -/
theorem eval_leviRealMatrixPoly_bilinear {n : ℕ} {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hPQ : ∀ z, P z = MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q)
    (z v w : EuclideanSpace ℂ (Fin n)) :
    4 * (TauCeti.leviForm P z v w).re =
      dotProduct (TauCeti.complexPiEquivRealPi n v.ofLp)
        ((leviRealMatrixPoly Q).map
            (MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp)) *ᵥ
          TauCeti.complexPiEquivRealPi n w.ofLp) := by
  let φ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] (Fin (2 * n) → ℝ) :=
    (TauCeti.complexEuclideanRealLinearIsometryEquiv n).toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (2 * n)) ℝ)
  have hφ (x : EuclideanSpace ℂ (Fin n)) : φ x = TauCeti.complexPiEquivRealPi n x.ofLp :=
    TauCeti.ofLp_complexEuclideanRealLinearIsometryEquiv x
  have hP_eq : P = (fun y : Fin (2 * n) → ℝ ↦ MvPolynomial.eval y Q) ∘ φ :=
    funext fun x ↦ by simp only [Function.comp_apply, hφ, hPQ]
  have hf2 (u₁ u₂ : EuclideanSpace ℂ (Fin n)) :
      fderiv ℝ (fderiv ℝ P) z u₁ u₂ =
        fderiv ℝ (fderiv ℝ (fun y : Fin (2 * n) → ℝ ↦ MvPolynomial.eval y Q))
          (φ z) (φ u₁) (φ u₂) := by
    have hcont : ContDiff ℝ ∞ (fun y : Fin (2 * n) → ℝ ↦ MvPolynomial.eval y Q) :=
      contDiff_eval_mvPoly Q
    have h1 : fderiv ℝ P = fun x ↦
        (fderiv ℝ (fun y ↦ MvPolynomial.eval y Q) (φ x)).comp φ.toContinuousLinearMap := by
      ext x u
      rw [hP_eq, fderiv_comp x ((hcont.differentiable (by simp)) _)
        φ.differentiableAt, ContinuousLinearEquiv.fderiv]
    have hcomp_clm :
        HasFDerivAt
          (fun x ↦ (fderiv ℝ (fun y ↦ MvPolynomial.eval y Q) (φ x)).comp φ.toContinuousLinearMap)
          (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℂ (Fin n)) (Fin (2 * n) → ℝ) ℝ).flip
            φ.toContinuousLinearMap).comp
              ((fderiv ℝ (fderiv ℝ (fun y ↦ MvPolynomial.eval y Q)) (φ z)).comp
                φ.toContinuousLinearMap)) z := by
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ MvPolynomial.eval y Q)) (φ z) :=
        (((hcont.of_le (by norm_cast : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞)).fderiv_right
          (m := (1 : ℕ)) (by norm_cast)).differentiable (by simp)) _
      exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℂ (Fin n)) (Fin (2 * n) → ℝ) ℝ).flip
        φ.toContinuousLinearMap).hasFDerivAt).comp z
          (hfd_diff.hasFDerivAt.comp z φ.hasFDerivAt)
    rw [h1, hcomp_clm.fderiv]; rfl
  rw [TauCeti.re_leviForm_apply, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), hf2 v w,
    hf2 (I • v) (I • w), fderiv_fderiv_eval_mvPoly, fderiv_fderiv_eval_mvPoly,
    hφ z, hφ v, hφ w, hφ (I • v), hφ (I • w), ← realJ_mulVec v, ← realJ_mulVec w]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, leviRealMatrixPoly, Matrix.of_apply,
    map_add, map_sum, map_mul, eval_C, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  · let H : Fin (2 * n) → Fin (2 * n) → ℝ := fun i j ↦
      MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp)
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i Q))
    calc ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ l : Fin (2 * n), ∑ k : Fin (2 * n),
            H i j * (realJ n j k * TauCeti.complexPiEquivRealPi n v.ofLp k) *
              (realJ n i l * TauCeti.complexPiEquivRealPi n w.ofLp l)
        = ∑ i, ∑ j, ∑ k, ∑ l,
            H i j * (realJ n j k * TauCeti.complexPiEquivRealPi n v.ofLp k) *
              (realJ n i l * TauCeti.complexPiEquivRealPi n w.ofLp l) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ j, ∑ i,
            TauCeti.complexPiEquivRealPi n v.ofLp k *
              (realJ n j k * realJ n i l * H i j * TauCeti.complexPiEquivRealPi n w.ofLp l) := by
          rw [Finset.sum_comm]
          trans ∑ j, ∑ k, ∑ i, ∑ l,
            H i j * (realJ n j k * TauCeti.complexPiEquivRealPi n v.ofLp k) *
              (realJ n i l * TauCeti.complexPiEquivRealPi n w.ofLp l)
          · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          trans ∑ j, ∑ l, ∑ i,
            H i j * (realJ n j k * TauCeti.complexPiEquivRealPi n v.ofLp k) *
              (realJ n i l * TauCeti.complexPiEquivRealPi n w.ofLp l)
          · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring

/-- If `Q` is homogeneous of degree `d`, then `polarizeRealPoly n Q` is homogeneous of
degree `d`. -/
theorem isHomogeneous_polarizeRealPoly {n d : ℕ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hQ : Q.IsHomogeneous d) : (polarizeRealPoly n Q).IsHomogeneous d := by
  rw [polarizeRealPoly]
  let g : Fin (2 * n) → MvPolynomial (Fin n ⊕ Fin n) ℂ := fun i ↦
    let j : Fin n := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then
      MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
    else
      MvPolynomial.C ((2 * I : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))
  have hg_hom : ∀ i, (g i).IsHomogeneous 1 := fun i ↦ by
    dsimp only [g]
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]
      simpa using (MvPolynomial.isHomogeneous_C _ ((2 : ℂ)⁻¹)).mul
        ((MvPolynomial.isHomogeneous_X ℂ _).add (MvPolynomial.isHomogeneous_X ℂ _))
    · simp only [h, ↓reduceIte]
      simpa using (MvPolynomial.isHomogeneous_C _ ((2 * I : ℂ)⁻¹)).mul
        ((MvPolynomial.isHomogeneous_X ℂ _).sub (MvPolynomial.isHomogeneous_X ℂ _))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_deg : ∑ i : Fin (2 * n), s i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hQ (MvPolynomial.mem_support_iff.mp hs)
  have hC : ((algebraMap ℝ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (Q.coeff s)).IsHomogeneous 0 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ, MvPolynomial.algebraMap_eq]
    exact MvPolynomial.isHomogeneous_C _ _
  have hprod : (∏ i : Fin (2 * n), g i ^ s i).IsHomogeneous d := by
    rw [← hs_deg]
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ ?_
    simpa using (hg_hom i).pow (s i)
  have hmul := hC.mul hprod
  rw [zero_add] at hmul
  exact hmul

end Polynomiality

/-! ### One-Step Monic Shear -/

section LinearShear

/-- Any multivariate polynomial of total degree at most `D` splits as its degree-`D` homogeneous
component plus the sum of its homogeneous components of degrees `< D`. -/
lemma split_homogeneousComponent_of_totalDegree_le {σ R : Type*} [CommSemiring R] {D : ℕ}
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ D) :
    p = MvPolynomial.homogeneousComponent D p +
      ∑ d ∈ Finset.range D, MvPolynomial.homogeneousComponent d p := by
  conv_lhs =>
    rw [← MvPolynomial.sum_homogeneousComponent_of_totalDegree_le hp,
      Finset.sum_range_succ, add_comm]

/-- One-step linear shear making a nonzero polynomial `f` of positive degree `D` monic of degree
`D` in variable `X 0` while preserving `totalDegree ≤ D`. -/
lemma linear_shear_monic {m : ℕ} {f : MvPolynomial (Fin (m + 1)) ℂ}
    (hf_deg : 1 ≤ f.totalDegree) :
    ∃ (M : GL (Fin (m + 1)) ℂ) (c : ℂ), c ≠ 0 ∧
      let q := MvPolynomial.C c * MvPolynomial.linearSubstAlgEquiv M f
      q.totalDegree ≤ f.totalDegree ∧
        (MvPolynomial.finSuccEquiv ℂ m q).Monic ∧
        (MvPolynomial.finSuccEquiv ℂ m q).natDegree = f.totalDegree := by
  set D := f.totalDegree
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp [D] at hf_deg
  have htop_ne : MvPolynomial.homogeneousComponent D f ≠ 0 :=
    MvPolynomial.homogeneousComponent_totalDegree_ne_zero f hf_ne
  have hv_ex : ∃ v : Fin (m + 1) → ℂ,
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent D f) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htop_ne (MvPolynomial.funext fun v ↦ by simpa using hall v)
  obtain ⟨v, hv_ne⟩ := hv_ex
  have hv_nz : v ≠ 0 := by
    intro h0; subst h0
    have hzero : MvPolynomial.eval (0 : Fin (m + 1) → ℂ)
        (MvPolynomial.homogeneousComponent D f) = 0 := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_deg : s.degree = D := by
        rw [MvPolynomial.support_homogeneousComponent] at hs
        exact (Finset.mem_filter.mp hs).2
      have hne0 : s ≠ 0 := by intro hs0; subst hs0; simp at hs_deg; omega
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have hsi : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hprod0 : (∏ j : Fin (m + 1), (0 : Fin (m + 1) → ℂ) j ^ s j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hsi])
      rw [hprod0, mul_zero]
    exact hv_ne hzero
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv_nz (funext h)
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let Pswap : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ σ
  let w : Fin (m + 1) → ℂ := (v i₀)⁻¹ • (Pswap.symm v)
  have hw0 : w 0 = 1 := by simp [w, Pswap, σ, inv_mul_cancel₀ hi₀]
  let S : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun y i ↦ if i = 0 then y 0 else y i + w i * y 0
      map_add' := fun x y ↦ by ext i; by_cases h : i = 0 <;> simp [h]; ring
      map_smul' := fun a x ↦ by ext i; by_cases h : i = 0 <;> simp [h]; ring
      invFun := fun y i ↦ if i = 0 then y 0 else y i - w i * y 0
      left_inv := fun y ↦ by ext i; by_cases h : i = 0 <;> simp [h]
      right_inv := fun y ↦ by ext i; by_cases h : i = 0 <;> simp [h] }
  let A : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) := S.trans Pswap
  let M : GL (Fin (m + 1)) ℂ :=
    ⟨LinearMap.toMatrix' A.toLinearMap, LinearMap.toMatrix' A.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp]; simp [LinearEquiv.comp_coe],
      by rw [← LinearMap.toMatrix'_comp]; simp [LinearEquiv.comp_coe]⟩
  have hM_mulVec (y : Fin (m + 1) → ℂ) : (M : Matrix _ _ ℂ) *ᵥ y = A y :=
    LinearMap.toMatrix'_mulVec A.toLinearMap y
  have hAe0 : A (Pi.single 0 1) = (v i₀)⁻¹ • v := by
    ext i
    have hS0 : S (Pi.single 0 1) = w := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [S, hw0]
      · simp [S, hj]
    change Pswap (S (Pi.single 0 1)) i = _
    rw [hS0]
    simp [w, Pswap]
  let g : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.linearSubstAlgEquiv M f
  have hg_deg : g.totalDegree ≤ D := by
    dsimp only [g]
    rw [MvPolynomial.linearSubstAlgEquiv_apply]
    exact MvPolynomial.totalDegree_linearSubst_le (M : Matrix _ _ ℂ) f
  have hpoly_deg : (MvPolynomial.finSuccEquiv ℂ m g).natDegree ≤ D := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree g 0).trans hg_deg
  have hcoeffD : (MvPolynomial.finSuccEquiv ℂ m g).coeff D =
      MvPolynomial.C (MvPolynomial.eval ((v i₀)⁻¹ • v)
        (MvPolynomial.homogeneousComponent D f)) := by
    have hsplit : g = MvPolynomial.homogeneousComponent D g +
        ∑ d ∈ Finset.range D, MvPolynomial.homogeneousComponent d g :=
      split_homogeneousComponent_of_totalDegree_le hg_deg
    have hlow_coeff :
        (MvPolynomial.finSuccEquiv ℂ m
          (∑ d ∈ Finset.range D, MvPolynomial.homogeneousComponent d g)).coeff D = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [MvPolynomial.natDegree_finSuccEquiv]
      refine lt_of_le_of_lt (MvPolynomial.degreeOf_le_totalDegree _ 0) ?_
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_lt_iff (by omega : 0 < D)]
      intro d hd
      have hhd := MvPolynomial.homogeneousComponent_isHomogeneous d g
      exact lt_of_le_of_lt hhd.totalDegree_le (Finset.mem_range.mp hd)
    have htop_coeff :
        (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.homogeneousComponent D g)).coeff D =
          MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1)
            (MvPolynomial.homogeneousComponent D g)) := by
      have hhom := MvPolynomial.homogeneousComponent_isHomogeneous D g
      ext t
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
      by_cases ht : t = 0
      · subst ht
        simp only [↓reduceIte]
        have hev : MvPolynomial.eval (Pi.single 0 (1 : ℂ))
            (MvPolynomial.homogeneousComponent D g) =
            (MvPolynomial.homogeneousComponent D g).coeff (Finsupp.single 0 D) := by
          rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 0 D)]
          · have hprod1 :
                (∏ i : Fin (m + 1), (Pi.single 0 (1 : ℂ) : Fin (m + 1) → ℂ) i ^
                  (Finsupp.single (0 : Fin (m + 1)) D) i) = 1 := by
              refine Finset.prod_eq_one fun i _ ↦ ?_
              by_cases hi : i = 0
              · subst hi; simp
              · simp [Finsupp.single_eq_of_ne hi]
            rw [hprod1, mul_one]
          · intro s hs hne
            have hdeg_s : s.degree = D := by
              rw [MvPolynomial.support_homogeneousComponent] at hs
              exact (Finset.mem_filter.mp hs).2
            have hex_pos : ∃ j : Fin m, s j.succ ≠ 0 := by
              by_contra hall
              push Not at hall
              have hs_eq : s = Finsupp.single 0 (s 0) := by
                ext i
                cases i using Fin.cases with
                | zero => simp
                | succ j => simp [hall j]
              have hs0 : s 0 = D := by
                have h1 : (Finsupp.single (0 : Fin (m + 1)) (s 0)).degree = s 0 := by
                  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
                    Finsupp.sum_single_index (by simp)]
                  simp
                rw [hs_eq] at hdeg_s; omega
              exact hne (hs_eq.trans (by rw [hs0]))
            obtain ⟨j, hj⟩ := hex_pos
            have hprod0 :
                (∏ i : Fin (m + 1), (Pi.single 0 (1 : ℂ) : Fin (m + 1) → ℂ) i ^ s i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j.succ) (by simp [zero_pow hj])
            rw [hprod0, mul_zero]
          · intro hnot
            rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
        rw [hev]
        congr 1
        ext i
        cases i using Fin.cases with
        | zero => simp [Finsupp.cons_zero]
        | succ j => simp [Finsupp.cons_succ]
      · simp only [ht, ↓reduceIte]
        have hgt : D < (Finsupp.cons D t).degree := by
          have ht_ne : t.degree ≠ 0 := by
            intro h0
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ht
            have hpos : 0 < t j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            have hle : t j ≤ t.degree := by
              rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
                Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
              simpa using Finset.single_le_sum (f := fun i : Fin m ↦ t i)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega
          have hcons : (Finsupp.cons D t).degree = D + t.degree := by
            rw [Finsupp.degree_eq_weight_one, Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
              Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_succ]
            simp [Finsupp.cons_zero, Finsupp.cons_succ]
          omega
        exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
          (lt_of_le_of_lt hhom.totalDegree_le hgt)
    calc (MvPolynomial.finSuccEquiv ℂ m g).coeff D
        = (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.homogeneousComponent D g)).coeff D +
            (MvPolynomial.finSuccEquiv ℂ m
              (∑ d ∈ Finset.range D, MvPolynomial.homogeneousComponent d g)).coeff D := by
          conv_lhs => rw [hsplit]
          rw [map_add, Polynomial.coeff_add]
      _ = MvPolynomial.C (MvPolynomial.eval (Pi.single 0 1)
            (MvPolynomial.homogeneousComponent D g)) := by rw [hlow_coeff, add_zero, htop_coeff]
      _ = MvPolynomial.C (MvPolynomial.eval ((v i₀)⁻¹ • v)
            (MvPolynomial.homogeneousComponent D f)) := by
          congr 1
          dsimp only [g]
          rw [MvPolynomial.linearSubstAlgEquiv_apply, MvPolynomial.homogeneousComponent_linearSubst,
            MvPolynomial.eval_linearSubst, hM_mulVec, hAe0]
  set val := MvPolynomial.eval ((v i₀)⁻¹ • v) (MvPolynomial.homogeneousComponent D f)
  have hval_ne : val ≠ 0 := by
    have hhom := MvPolynomial.homogeneousComponent_isHomogeneous D f
    change MvPolynomial.eval ((v i₀)⁻¹ • v) (MvPolynomial.homogeneousComponent D f) ≠ 0
    rw [hhom.eval_smul]
    exact mul_ne_zero (pow_ne_zero D (inv_ne_zero hi₀)) hv_ne
  have hfg_eq : MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C val⁻¹ * g) =
      Polynomial.C (MvPolynomial.C val⁻¹) * MvPolynomial.finSuccEquiv ℂ m g := by
    rw [map_mul, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    simp [MvPolynomial.finSuccEquiv_apply]
  have hnat : (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C val⁻¹ * g)).natDegree = D := by
    apply le_antisymm
    · rw [hfg_eq]; exact (Polynomial.natDegree_C_mul_le _ _).trans hpoly_deg
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hfg_eq, Polynomial.coeff_C_mul, hcoeffD, ← map_mul, inv_mul_cancel₀ hval_ne, map_one]
      exact one_ne_zero
  refine ⟨M, val⁻¹, inv_ne_zero hval_ne, ?_, ?_, hnat⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hg_deg
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hfg_eq, Polynomial.coeff_C_mul, hcoeffD,
      ← map_mul, inv_mul_cancel₀ hval_ne, map_one]

end LinearShear

/-! ### Segre Polarization along Holomorphic Curves -/

section SegrePolarization

private lemma analyticOnNhd_conj_comp_conj {r : ℝ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) :
    AnalyticOnNhd ℂ (fun z ↦ conj (g (conj z))) (ball 0 r) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_ball
  have hcz : conj z ∈ ball (0 : ℂ) r := by simpa [Complex.norm_conj] using hz
  have hgd : HasDerivAt g (deriv g (conj z)) (conj z) :=
    (hg (conj z) hcz).differentiableAt.hasDerivAt
  have hhd : HasDerivAt (fun w ↦ conj (g (conj w))) (conj (deriv g (conj z))) z := by
    rw [hasDerivAt_iff_tendsto] at hgd ⊢
    have hcont : Tendsto (fun w : ℂ ↦ conj w) (𝓝 z) (𝓝 (conj z)) :=
      Complex.continuous_conj.continuousAt.tendsto
    refine (hgd.comp hcont).congr fun w ↦ ?_
    dsimp only [Function.comp_apply]
    have h1 : ‖conj w - conj z‖ = ‖w - z‖ := by rw [← map_sub, Complex.norm_conj]
    have h2 : ‖g (conj w) - g (conj z) - (conj w - conj z) • deriv g (conj z)‖ =
        ‖conj (g (conj w)) - conj (g (conj z)) - (w - z) • conj (deriv g (conj z))‖ := by
      rw [← Complex.norm_conj]
      congr 1
      simp only [smul_eq_mul, map_sub, map_mul, Complex.conj_conj]
    rw [h1, h2]
  exact hhd.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_eval_mvPoly {σ : Type*} (P : MvPolynomial σ ℂ) {U : Set ℂ}
    {F : σ → ℂ → ℂ} (hF : ∀ i, AnalyticOnNhd ℂ (F i) U) :
    AnalyticOnNhd ℂ (fun ζ ↦ MvPolynomial.eval (fun i ↦ F i ζ) P) U := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const (𝕜 := ℂ) (v := a) (s := U)
  | add p q hp hq =>
    have hadd : (fun ζ ↦ MvPolynomial.eval (fun i ↦ F i ζ) (p + q)) =
        (fun ζ ↦ MvPolynomial.eval (fun i ↦ F i ζ) p) +
          (fun ζ ↦ MvPolynomial.eval (fun i ↦ F i ζ) q) := by
      ext ζ; simp [map_add]
    rw [hadd]
    exact hp.add hq
  | mul_X p j hp =>
    have hmul : (fun ζ ↦ MvPolynomial.eval (fun i ↦ F i ζ) (p * MvPolynomial.X j)) =
        (fun ζ ↦ MvPolynomial.eval (fun i ↦ F i ζ) p) * F j := by
      ext ζ; simp [map_mul, eval_X]
    rw [hmul]
    exact hp.mul (hF j)

private lemma frequently_eq_zero_of_real_line {r : ℝ} (hr : 0 < r) {ψ : ℂ → ℂ} {c : ℂ}
    (hc : ‖c‖ = 1) (hzero : ∀ t : ℝ, |t| < r → ψ ((t : ℂ) * c) = 0) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), ψ z = 0 := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV_open, h0V, hVU⟩ := hU
  obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  set t : ℝ := min (r / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hδ_pos)
  have ht_lt_r : |t| < r := by
    rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have ht_lt_δ : ‖(t : ℂ) * c‖ < δ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hc, mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hne : (t : ℂ) * c ≠ 0 := by
    intro h0
    have hnorm : ‖(t : ℂ) * c‖ = 0 := by rw [h0, norm_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hc, mul_one] at hnorm
    linarith
  have hmemV : (t : ℂ) * c ∈ V := hδV (by simpa [mem_ball, dist_zero_right] using ht_lt_δ)
  exact ⟨(t : ℂ) * c, hVU ⟨hmemV, hne⟩, hzero t ht_lt_r⟩

/-- Segre polarization along a holomorphic curve: if `P (f ζ) = (h ζ).re` on `ball 0 r`, then
`h ζ + conj (h η) = 2 * P_polar(f ζ, conj (f η))` for all `ζ, η ∈ ball 0 (r / 4)`. -/
private lemma segre_polarize_on_ball {n : ℕ} {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hPQ : ∀ z, P z = MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q)
    {r : ℝ} (hr : 0 < r) {f : ℂ → EuclideanSpace ℂ (Fin n)} {h : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hh : AnalyticOnNhd ℂ h (ball 0 r))
    (hPf : ∀ ζ ∈ ball 0 r, P (f ζ) = (h ζ).re) :
    ∀ ζ ∈ ball (0 : ℂ) (r / 4), ∀ η ∈ ball (0 : ℂ) (r / 4),
      h ζ + conj (h η) =
        2 * MvPolynomial.eval
          (Sum.elim (fun j ↦ (f ζ).ofLp j) (fun j ↦ conj ((f η).ofLp j)))
          (polarizeRealPoly n Q) := by
  let h_bar : ℂ → ℂ := fun w ↦ conj (h (conj w))
  let f_j : Fin n → ℂ → ℂ := fun j ζ ↦ (f ζ).ofLp j
  let f_bar_j : Fin n → ℂ → ℂ := fun j w ↦ conj ((f (conj w)).ofLp j)
  have hf_j_ana : ∀ j : Fin n, AnalyticOnNhd ℂ (f_j j) (ball 0 r) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) j).analyticOnNhd univ).comp hf (mapsTo_univ _ _)
  have hh_bar_ana : AnalyticOnNhd ℂ h_bar (ball 0 r) := analyticOnNhd_conj_comp_conj hh
  have hf_bar_ana : ∀ j : Fin n, AnalyticOnNhd ℂ (f_bar_j j) (ball 0 r) := fun j ↦
    analyticOnNhd_conj_comp_conj (hf_j_ana j)
  let Φ : ℂ → ℂ → ℂ := fun ζ w ↦
    h ζ + h_bar w -
      2 * MvPolynomial.eval (Sum.elim (fun j ↦ f_j j ζ) (fun j ↦ f_bar_j j w))
        (polarizeRealPoly n Q)
  have hΦ_diag : ∀ ζ ∈ ball (0 : ℂ) r, Φ ζ (conj ζ) = 0 := fun ζ hζ ↦ by
    simp only [Φ, h_bar, f_j, f_bar_j, Complex.conj_conj]
    rw [eval_polarizeRealPoly_self, ← hPQ (f ζ), hPf ζ hζ, Complex.add_conj]
    push_cast; ring
  have hstep1 : ∀ x : ℝ, |x| < r / 2 → ∀ z ∈ ball (0 : ℂ) (r / 2),
      Φ ((x : ℂ) + z) ((x : ℂ) - z) = 0 := by
    intro x hx
    let ψ : ℂ → ℂ := fun z ↦ Φ ((x : ℂ) + z) ((x : ℂ) - z)
    have hmap1 : MapsTo (fun z : ℂ ↦ (x : ℂ) + z) (ball 0 (r / 2)) (ball 0 r) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      calc ‖(x : ℂ) + z‖ ≤ ‖(x : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = |x| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ < r / 2 + r / 2 := add_lt_add hx hz
        _ = r := add_halves r
    have hmap2 : MapsTo (fun z : ℂ ↦ (x : ℂ) - z) (ball 0 (r / 2)) (ball 0 r) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      calc ‖(x : ℂ) - z‖ ≤ ‖(x : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = |x| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ < r / 2 + r / 2 := add_lt_add hx hz
        _ = r := add_halves r
    have hψ_ana : AnalyticOnNhd ℂ ψ (ball 0 (r / 2)) := by
      have ha1 : AnalyticOnNhd ℂ (fun z ↦ h ((x : ℂ) + z)) (ball 0 (r / 2)) :=
        hh.comp (analyticOnNhd_const.add analyticOnNhd_id) hmap1
      have ha2 : AnalyticOnNhd ℂ (fun z ↦ h_bar ((x : ℂ) - z)) (ball 0 (r / 2)) :=
        hh_bar_ana.comp (analyticOnNhd_const.sub analyticOnNhd_id) hmap2
      have ha3 : AnalyticOnNhd ℂ (fun z ↦ MvPolynomial.eval
          (Sum.elim (fun j ↦ f_j j ((x : ℂ) + z)) (fun j ↦ f_bar_j j ((x : ℂ) - z)))
          (polarizeRealPoly n Q)) (ball 0 (r / 2)) := by
        refine analyticOnNhd_eval_mvPoly (polarizeRealPoly n Q) fun s ↦ ?_
        cases s with
        | inl j => exact (hf_j_ana j).comp (analyticOnNhd_const.add analyticOnNhd_id) hmap1
        | inr j => exact (hf_bar_ana j).comp (analyticOnNhd_const.sub analyticOnNhd_id) hmap2
      exact (ha1.add ha2).sub (analyticOnNhd_const.mul ha3)
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ψ z = 0 := by
      refine frequently_eq_zero_of_real_line (half_pos hr) Complex.norm_I fun t ht ↦ ?_
      have hmem : (x : ℂ) + (t : ℂ) * I ∈ ball (0 : ℂ) r := by
        refine hmap1 ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one]
        exact ht
      have hconj : (x : ℂ) - (t : ℂ) * I = conj ((x : ℂ) + (t : ℂ) * I) := by
        simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
      simpa only [ψ, hconj] using hΦ_diag ((x : ℂ) + (t : ℂ) * I) hmem
    intro z hz
    exact hψ_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) (r / 2)).isPreconnected (mem_ball_self (half_pos hr)) hfreq hz
  have hstep2 : ∀ w ∈ ball (0 : ℂ) (r / 4), ∀ u ∈ ball (0 : ℂ) (r / 4),
      Φ (2 * u - w) w = 0 := by
    intro w hw
    let η : ℂ → ℂ := fun u ↦ Φ (2 * u - w) w
    have hmap : MapsTo (fun u : ℂ ↦ 2 * u - w) (ball 0 (r / 4)) (ball 0 r) := fun u hu ↦ by
      rw [mem_ball_zero_iff] at hw hu ⊢
      calc ‖2 * u - w‖ ≤ ‖2 * u‖ + ‖w‖ := norm_sub_le _ _
        _ = 2 * ‖u‖ + ‖w‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ < 2 * (r / 4) + r / 4 := by linarith
        _ < r := by linarith
    have hη_ana : AnalyticOnNhd ℂ η (ball 0 (r / 4)) := by
      have hlin : AnalyticOnNhd ℂ (fun u : ℂ ↦ 2 * u - w) (ball 0 (r / 4)) :=
        (analyticOnNhd_const.mul analyticOnNhd_id).sub analyticOnNhd_const
      have ha1 : AnalyticOnNhd ℂ (fun u ↦ h (2 * u - w)) (ball 0 (r / 4)) := hh.comp hlin hmap
      have ha2 : AnalyticOnNhd ℂ (fun _ : ℂ ↦ h_bar w) (ball 0 (r / 4)) := analyticOnNhd_const
      have ha3 : AnalyticOnNhd ℂ (fun u ↦ MvPolynomial.eval
          (Sum.elim (fun j ↦ f_j j (2 * u - w)) (fun j ↦ f_bar_j j w))
          (polarizeRealPoly n Q)) (ball 0 (r / 4)) := by
        refine analyticOnNhd_eval_mvPoly (polarizeRealPoly n Q) fun s ↦ ?_
        cases s with
        | inl j => exact (hf_j_ana j).comp hlin hmap
        | inr j => exact analyticOnNhd_const
      exact (ha1.add ha2).sub (analyticOnNhd_const.mul ha3)
    have hfreq : ∃ᶠ u in 𝓝[≠] (0 : ℂ), η u = 0 := by
      refine frequently_eq_zero_of_real_line (by linarith : 0 < r / 4) norm_one fun t ht ↦ ?_
      have hmem_z : (t : ℂ) - w ∈ ball (0 : ℂ) (r / 2) := by
        rw [mem_ball_zero_iff] at hw ⊢
        calc ‖(t : ℂ) - w‖ ≤ ‖(t : ℂ)‖ + ‖w‖ := norm_sub_le _ _
          _ = |t| + ‖w‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ < r / 4 + r / 4 := add_lt_add ht hw
          _ = r / 2 := by ring
      have hsub := hstep1 t (by linarith) ((t : ℂ) - w) hmem_z
      have h1 : (t : ℂ) + ((t : ℂ) - w) = 2 * ((t : ℂ) * 1) - w := by ring
      have h2 : (t : ℂ) - ((t : ℂ) - w) = w := by ring
      simpa only [η, h1, h2] using hsub
    intro u hu
    exact hη_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) (r / 4)).isPreconnected (mem_ball_self (by linarith)) hfreq hu
  intro ζ hζ η hη
  have hw : conj η ∈ ball (0 : ℂ) (r / 4) := by simpa [Complex.norm_conj] using hη
  have hu : (ζ + conj η) / 2 ∈ ball (0 : ℂ) (r / 4) := by
    rw [mem_ball_zero_iff] at hζ hw ⊢
    calc ‖(ζ + conj η) / 2‖ = ‖ζ + conj η‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖ζ‖ + ‖conj η‖) / 2 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ < r / 4 := by linarith
  have h0 := hstep2 (conj η) hw ((ζ + conj η) / 2) hu
  have h2u : 2 * ((ζ + conj η) / 2) - conj η = ζ := by ring
  rw [h2u] at h0
  simp only [Φ, h_bar, f_j, f_bar_j, Complex.conj_conj] at h0
  exact sub_eq_zero.mp h0

/-- On the Zariski closure of the analytic curve `f (ball 0 (r / 4))`, `P` agrees with the real
part of a holomorphic polynomial `w₀` of total degree at most `2 * k`. -/
lemma segre_variety_harmonic_poly {n k : ℕ} {P : EuclideanSpace ℂ (Fin n) → ℝ}
    {Q : MvPolynomial (Fin (2 * n)) ℝ} (hQ_hom : Q.IsHomogeneous (2 * k))
    (hPQ : ∀ z, P z = MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp) Q)
    {r : ℝ} (hr : 0 < r) {f : ℂ → EuclideanSpace ℂ (Fin n)} {h : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hh : AnalyticOnNhd ℂ h (ball 0 r))
    (hPf : ∀ ζ ∈ ball 0 r, P (f ζ) = (h ζ).re) :
    let I : Ideal (MvPolynomial (Fin n) ℂ) :=
      MvPolynomial.vanishingIdeal ℂ ((fun ζ ↦ (f ζ).ofLp) '' ball (0 : ℂ) (r / 4))
    ∃ w₀ : MvPolynomial (Fin n) ℂ, w₀.totalDegree ≤ 2 * k ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ I,
        P (WithLp.toLp 2 z) = (MvPolynomial.eval z w₀).re := by
  intro I
  have hpol := segre_polarize_on_ball hPQ hr hf hh hPf
  let spec (b : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (b j)))
      (polarizeRealPoly n Q)
  have heval_spec (b z : Fin n → ℂ) :
      MvPolynomial.eval z (spec b) =
        MvPolynomial.eval (Sum.elim z b) (polarizeRealPoly n Q) := by
    dsimp only [spec]
    have hcomp :
        (MvPolynomial.eval z).comp
          (MvPolynomial.aeval
            (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (b j)))).toRingHom =
        MvPolynomial.eval (Sum.elim z b) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro s; cases s <;> simp
    exact congrArg (fun φ ↦ φ (polarizeRealPoly n Q)) hcomp
  have hdeg_spec (b : Fin n → ℂ) : (spec b).totalDegree ≤ 2 * k := by
    have hPdeg : (polarizeRealPoly n Q).totalDegree ≤ 2 * k :=
      totalDegree_polarizeRealPoly_le hQ_hom
    dsimp only [spec]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro s hs
    have hs_deg : ∑ i : Fin n ⊕ Fin n, s i ≤ 2 * k := by
      have h1 : s.sum (fun _ m ↦ m) ≤ (polarizeRealPoly n Q).totalDegree :=
        Finset.le_sup (f := fun t : Fin n ⊕ Fin n →₀ ℕ ↦ t.sum fun _ m ↦ m) hs
      simpa [Finsupp.sum_fintype] using h1.trans hPdeg
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have hle : ∀ i : Fin n ⊕ Fin n,
        (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (b j)) i).totalDegree ≤ 1 := by
      intro i; cases i with
      | inl j => simp [MvPolynomial.totalDegree_X]
      | inr j => simp [MvPolynomial.totalDegree_C]
    calc ∑ i : Fin n ⊕ Fin n,
          (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (b j)) i ^ s i).totalDegree
        ≤ ∑ i : Fin n ⊕ Fin n, s i *
            (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (b j)) i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i : Fin n ⊕ Fin n, s i * 1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hle i)
      _ ≤ 2 * k := by simpa using hs_deg
  let w₀ : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.C (2 : ℂ) * spec (fun j ↦ conj ((f 0).ofLp j)) - MvPolynomial.C (conj (h 0))
  refine ⟨w₀, ?_, fun z hz ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hdeg_spec _
  · have hw₀_on_f : ∀ ζ ∈ ball (0 : ℂ) (r / 4),
        MvPolynomial.eval (f ζ).ofLp w₀ = h ζ := by
      intro ζ hζ
      simp only [w₀, map_sub, map_mul, eval_C, heval_spec]
      have h0 := hpol ζ hζ 0 (mem_ball_self (by linarith))
      linear_combination -h0
    have hstepA : ∀ η ∈ ball (0 : ℂ) (r / 4),
        MvPolynomial.eval z w₀ + conj (h η) =
          2 * MvPolynomial.eval (Sum.elim z (fun j ↦ conj ((f η).ofLp j)))
            (polarizeRealPoly n Q) := by
      intro η hη
      let Rη : MvPolynomial (Fin n) ℂ :=
        w₀ + MvPolynomial.C (conj (h η)) -
          MvPolynomial.C (2 : ℂ) * spec (fun j ↦ conj ((f η).ofLp j))
      have hRη_mem : Rη ∈ I := by
        intro u hu
        rcases hu with ⟨ζ, hζ, rfl⟩
        change MvPolynomial.eval (f ζ).ofLp Rη = 0
        simp only [Rη, map_sub, map_add, map_mul, eval_C, hw₀_on_f ζ hζ, heval_spec]
        exact sub_eq_zero.mpr (hpol ζ hζ η hη)
      have hz0 : MvPolynomial.eval z Rη = 0 := hz Rη hRη_mem
      simp only [Rη, map_sub, map_add, map_mul, eval_C, heval_spec] at hz0
      exact sub_eq_zero.mp hz0
    let Sz : MvPolynomial (Fin n) ℂ :=
      MvPolynomial.C (conj (MvPolynomial.eval z w₀)) + w₀ -
        MvPolynomial.C (2 : ℂ) * spec (fun j ↦ conj (z j))
    have hSz_mem : Sz ∈ I := by
      intro u hu
      rcases hu with ⟨η, hη, rfl⟩
      change MvPolynomial.eval (f η).ofLp Sz = 0
      simp only [Sz, map_sub, map_add, map_mul, eval_C, hw₀_on_f η hη, heval_spec]
      have hconj := congrArg (starRingEnd ℂ) (hstepA η hη)
      simp only [map_add, map_mul, Complex.conj_conj, map_ofNat,
        conj_eval_polarizeRealPoly] at hconj
      exact sub_eq_zero.mpr hconj
    have hzS : MvPolynomial.eval z Sz = 0 := hz Sz hSz_mem
    simp only [Sz, map_sub, map_add, map_mul, eval_C, heval_spec] at hzS
    have hpol_self := eval_polarizeRealPoly_self Q (WithLp.toLp 2 z)
    rw [← hPQ (WithLp.toLp 2 z)] at hpol_self
    have heq_c : conj (MvPolynomial.eval z w₀) + MvPolynomial.eval z w₀ =
        2 * ((P (WithLp.toLp 2 z) : ℝ) : ℂ) := by
      rw [← hpol_self]; exact sub_eq_zero.mp hzS
    have hre := congrArg Complex.re heq_c
    simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith

end SegrePolarization

end Complex


