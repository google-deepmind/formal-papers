module

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Complex Spherical Harmonic Evaluation, `L²` Orthogonality, and Real Folded Spectral Bases

Complex-conjugate evaluation `evalComplexConj` and spherical restriction `complexSphereEval`,
the real-coordinate algebra isomorphism `toRealCoords` intertwining `Δ_ℝ` and `4 Δ_ℂ`, complex
`L²(volume.toSphere)` orthogonality of distinct `(j, k)` modes, and the folded real subspaces
`ℋ_{j,k}^{ℝ}` (`j ≤ k`) with exact dimensions, pairwise orthogonality, completeness, orthonormal
`HilbertBasis` of `Lp ℝ 2 (volume.toSphere)`, and explicit low-degree modes.

## Main declarations

* `MvPolynomial.evalComplexConj`, `MvPolynomial.complexSphereEval`, `MvPolynomial.conjPoly`,
  `MvPolynomial.toRealCoords`, `MvPolynomial.laplacian_toRealCoords`,
  `MvPolynomial.biharmonicSphereSubmodule`, `MvPolynomial.finrank_biharmonicSphereSubmodule`,
  `MvPolynomial.integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne`
* `MvPolynomial.reComplexSphereEval`, `MvPolynomial.realFoldedBiharmonicSubmodule`,
  `MvPolynomial.realFoldedBiharmonicLpSubmodule`, `MvPolynomial.realFoldedBiharmonicEquivLp`,
  `MvPolynomial.finrank_realFoldedBiharmonicSubmodule`,
  `MvPolynomial.finrank_realFoldedBiharmonicLpSubmodule`,
  `MvPolynomial.orthogonalFamily_realFoldedBiharmonicLpSubmodule`,
  `MvPolynomial.orthogonal_iSup_realFoldedBiharmonicLpSubmodule_eq_bot`,
  `MvPolynomial.realBiharmonicHilbertBasis`
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix RealInnerProductSpace

namespace MvPolynomial

/-! ### Section 3: Coordinates, conjugation, spherical evaluation, and complex `L²` orthogonality -/

section ComplexEvalAndOrthogonality

/-- Evaluation of `P ∈ MvPolynomial (Fin m ⊕ Fin m) ℂ` at `(ζ, conj ζ)`. -/
def evalComplexConj {m : ℕ} (ζ : EuclideanSpace ℂ (Fin m)) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ →ₐ[ℂ] ℂ :=
  aeval (Sum.elim (fun r ↦ ζ r) (fun r ↦ star (ζ r)))

@[simp, grind =]
theorem evalComplexConj_X_inl {m : ℕ} (ζ : EuclideanSpace ℂ (Fin m)) (r : Fin m) :
    evalComplexConj ζ (X (Sum.inl r)) = ζ r := by simp [evalComplexConj]

@[simp, grind =]
theorem evalComplexConj_X_inr {m : ℕ} (ζ : EuclideanSpace ℂ (Fin m)) (r : Fin m) :
    evalComplexConj ζ (X (Sum.inr r)) = star (ζ r) := by simp [evalComplexConj]

@[simp]
theorem evalComplexConj_normSqPoly {m : ℕ} (ζ : EuclideanSpace ℂ (Fin m)) :
    evalComplexConj ζ (normSqPoly m) = (‖ζ‖ ^ 2 : ℂ) := by
  rw [normSqPoly_def, map_sum, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, evalComplexConj_X_inl, evalComplexConj_X_inr, Complex.star_def, Complex.mul_conj]
  exact_mod_cast Complex.normSq_eq_norm_sq (ζ r)

/-- Equivariance of `(j, k)`-bihomogeneous evaluation under circle phase rotation. -/
theorem evalComplexConj_circlePhaseEquiv {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) (θ : ℝ) (ζ : EuclideanSpace ℂ (Fin m)) :
    evalComplexConj (circlePhaseEquiv m θ ζ) P =
      Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) * evalComplexConj ζ P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hj, hk⟩ := hP s hs
  simp only [evalComplexConj, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, circlePhaseEquiv_apply, PiLp.smul_apply,
    smul_eq_mul, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, mul_pow, Finset.prod_mul_distrib, ← Complex.exp_natCast_mul,
    ← Complex.exp_sum]
  have h1 : ∑ r : Fin m, (s (Sum.inl r) : ℂ) * ((θ : ℂ) * Complex.I) =
      (j : ℂ) * ((θ : ℂ) * Complex.I) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, show ∑ r : Fin m, s (Sum.inl r) = j from hj]
  have h2 : ∑ r : Fin m, -((s (Sum.inr r) : ℂ) * ((θ : ℂ) * Complex.I)) =
      -((k : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
      show ∑ r : Fin m, s (Sum.inr r) = k from hk]
  rw [h1, h2]
  have hexp : Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
      Complex.exp (-((k : ℂ) * ((θ : ℂ) * Complex.I))) =
      Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((k : ℂ) * ((θ : ℂ) * Complex.I)))) *
          (algebraMap ℂ ℂ (P.coeff s) * ((∏ r : Fin m, ζ r ^ s (Sum.inl r)) *
            ∏ r : Fin m, (starRingEnd ℂ) (ζ r) ^ s (Sum.inr r))) := by ring
    _ = _ := by rw [hexp]

/-- Restriction of `P ∈ MvPolynomial (Fin m ⊕ Fin m) ℂ` to `S^{2m-1}` as
`ζ ↦ evalComplexConj ζ P`. -/
def complexSphereEval (m : ℕ) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ →ₐ[ℂ] C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ) :=
  aeval (Sum.elim
    (fun r ↦ ⟨fun ζ ↦ ζ.val r, (EuclideanSpace.proj r).continuous.comp continuous_subtypeVal⟩)
    (fun r ↦ ⟨fun ζ ↦ star (ζ.val r),
      continuous_star.comp ((EuclideanSpace.proj r).continuous.comp continuous_subtypeVal)⟩))

@[simp, grind =]
theorem complexSphereEval_apply {m : ℕ} (P : MvPolynomial (Fin m ⊕ Fin m) ℂ)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    complexSphereEval m P ζ = evalComplexConj ζ.val P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [complexSphereEval, evalComplexConj]
  | add A B hA hB => simp [hA, hB]
  | mul_X A s hA =>
    rw [map_mul, mul_apply, hA, map_mul]; congr 1
    cases s with
    | inl r =>
      rw [complexSphereEval, aeval_X, Sum.elim_inl, evalComplexConj_X_inl]; rfl
    | inr r =>
      rw [complexSphereEval, aeval_X, Sum.elim_inr, evalComplexConj_X_inr]; rfl

@[simp]
theorem complexSphereEval_normSqPoly {m : ℕ} : complexSphereEval m (normSqPoly m) = 1 := by
  ext ζ; simp [norm_eq_of_mem_sphere ζ]

/-- Complex conjugation involution swapping `z_r ↔ w_r` and conjugating coefficients. -/
def conjPoly (m : ℕ) : MvPolynomial (Fin m ⊕ Fin m) ℂ →+* MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  (rename Sum.swap).toRingHom.comp (map (starRingEnd ℂ))

@[simp]
theorem evalComplexConj_conjPoly {m : ℕ} (ζ : EuclideanSpace ℂ (Fin m))
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    evalComplexConj ζ (conjPoly m P) = star (evalComplexConj ζ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [conjPoly, evalComplexConj]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP =>
    rw [map_mul, map_mul, hP, map_mul, Complex.star_def, map_mul, ← Complex.star_def]
    congr 1; cases s <;> simp [conjPoly]

theorem isBihomogeneous_conjPoly {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : IsBihomogeneous j k P) : IsBihomogeneous k j (conjPoly m P) := by
  rw [P.as_sum, map_sum, ← mem_bihomogeneousSubmodule_iff]
  refine Submodule.sum_mem _ fun s hs ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
  obtain ⟨hj, hk⟩ := hP s hs
  simp only [conjPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_monomial, rename_monomial]
  have hswap : Function.Injective (Sum.swap : Fin m ⊕ Fin m → Fin m ⊕ Fin m) :=
    fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
  have h1 : holoDeg (Finsupp.mapDomain Sum.swap s) = k := by
    rw [holoDeg_def]; convert hk using 1
    exact Finset.sum_congr rfl fun r _ ↦ Finsupp.mapDomain_apply_of_injective hswap s (Sum.inr r)
  have h2 : antiHoloDeg (Finsupp.mapDomain Sum.swap s) = j := by
    rw [antiHoloDeg_def]; convert hj using 1
    exact Finset.sum_congr rfl fun r _ ↦ Finsupp.mapDomain_apply_of_injective hswap s (Sum.inl r)
  rw [← h1, ← h2]; exact isBihomogeneous_monomial _ _

theorem conjPoly_mem_biharmonicSubmodule {m j k : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : P ∈ biharmonicSubmodule m j k) : conjPoly m P ∈ biharmonicSubmodule m k j := by
  have hp (i : Fin m ⊕ Fin m) (Q : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
      pderiv i (conjPoly m Q) = conjPoly m (pderiv (Sum.swap i) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [conjPoly]
    | add A B hA hB => simp [hA, hB]
    | mul_X A s hA =>
      rw [map_mul, pderiv_mul, hA, pderiv_mul, map_add, map_mul, map_mul]
      have hX : pderiv i (conjPoly m (X s)) = conjPoly m (pderiv (Sum.swap i) (X s)) := by
        cases i <;> cases s <;>
          simp only [conjPoly, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_X, rename_X, Sum.swap_inl, Sum.swap_inr, pderiv_X] <;> simp [Pi.single_apply]
      rw [hX]
  rw [mem_biharmonicSubmodule_iff] at hP ⊢
  refine ⟨isBihomogeneous_conjPoly hP.1, ?_⟩
  rw [complexLaplacian_apply]
  have hcl : ∑ r : Fin m, pderiv (Sum.inl r) (pderiv (Sum.inr r) (conjPoly m P)) =
      conjPoly m (complexLaplacian m P) := by
    rw [complexLaplacian_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hp, hp, Sum.swap_inl, Sum.swap_inr, pderiv_comm]
  rw [hcl, hP.2, map_zero]

/-- Invertible `ℂ`-algebra isomorphism substituting `z_r ↦ x_r + i y_r`, `w_r ↦ x_r - i y_r`. -/
def toRealCoords (m : ℕ) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  AlgEquiv.ofAlgHom
    (aeval (Sum.elim (fun r ↦ X (Sum.inl r) + C Complex.I * X (Sum.inr r))
      (fun r ↦ X (Sum.inl r) - C Complex.I * X (Sum.inr r))))
    (aeval (Sum.elim (fun r ↦ C (2⁻¹ : ℂ) * (X (Sum.inl r) + X (Sum.inr r)))
      (fun r ↦ C (-(Complex.I / 2)) * (X (Sum.inl r) - X (Sum.inr r)))))
    (by
      apply MvPolynomial.algHom_ext; intro s; cases s with
      | inl r =>
        simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, Sum.elim_inl, AlgHom.id_apply,
          map_mul, map_add, aeval_C, algebraMap_eq, Sum.elim_inr]
        calc _ = C ((2⁻¹ : ℂ) * 2) * X (Sum.inl r) := by rw [map_mul, map_ofNat]; ring
          _ = _ := by norm_num
      | inr r =>
        simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, Sum.elim_inr, AlgHom.id_apply,
          map_mul, map_sub, aeval_C, algebraMap_eq, Sum.elim_inl]
        have h : -(Complex.I / 2) * (2 * Complex.I) = 1 := by ring_nf; rw [Complex.I_sq]; norm_num
        calc _ = C (-(Complex.I / 2) * (2 * Complex.I)) * X (Sum.inr r) := by
              rw [map_mul, map_mul, map_ofNat]; ring
          _ = _ := by rw [h, map_one, one_mul])
    (by
      have h1 : (2⁻¹ : ℂ) + Complex.I * -(Complex.I / 2) = 1 := by
        ring_nf; rw [Complex.I_sq]; norm_num
      have h2 : (2⁻¹ : ℂ) - Complex.I * -(Complex.I / 2) = 0 := by
        ring_nf; rw [Complex.I_sq]; norm_num
      apply MvPolynomial.algHom_ext; intro s; cases s with
      | inl r =>
        simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, Sum.elim_inl, AlgHom.id_apply,
          map_add, map_mul, aeval_C, algebraMap_eq, Sum.elim_inr]
        calc _ = C ((2⁻¹ : ℂ) + Complex.I * -(Complex.I / 2)) * X (Sum.inl r) +
              C ((2⁻¹ : ℂ) - Complex.I * -(Complex.I / 2)) * X (Sum.inr r) := by
                simp only [map_add, map_sub, map_mul]; ring
          _ = _ := by rw [h1, h2, map_one, map_zero]; ring
      | inr r =>
        simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, Sum.elim_inr, AlgHom.id_apply,
          map_sub, map_mul, aeval_C, algebraMap_eq, Sum.elim_inl]
        calc _ = C ((2⁻¹ : ℂ) - Complex.I * -(Complex.I / 2)) * X (Sum.inl r) +
              C ((2⁻¹ : ℂ) + Complex.I * -(Complex.I / 2)) * X (Sum.inr r) := by
                simp only [map_add, map_sub, map_mul]; ring
          _ = _ := by rw [h1, h2, map_one, map_zero]; ring)

theorem eval_toRealCoords_complexToRealEuclidean {m : ℕ} (ζ : EuclideanSpace ℂ (Fin m))
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    eval (fun s ↦ (complexToRealEuclidean m ζ s : ℂ)) (toRealCoords m P) =
      evalComplexConj ζ P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [toRealCoords, evalComplexConj]
  | add A B hA hB => simp [hA, hB]
  | mul_X A s hA =>
    rw [map_mul, eval_mul, hA, map_mul]; congr 1
    cases s with
    | inl r =>
      simp only [toRealCoords, AlgEquiv.ofAlgHom_apply, aeval_X, Sum.elim_inl, eval_add, eval_mul,
        eval_C, eval_X, complexToRealEuclidean_apply_inl, complexToRealEuclidean_apply_inr,
        evalComplexConj_X_inl]
      rw [mul_comm Complex.I, Complex.re_add_im]
    | inr r =>
      simp only [toRealCoords, AlgEquiv.ofAlgHom_apply, aeval_X, Sum.elim_inr, map_sub, eval_X,
        map_mul, eval_C, complexToRealEuclidean_apply_inl, complexToRealEuclidean_apply_inr,
        evalComplexConj_X_inr]
      apply Complex.ext <;> simp

private lemma pderiv_toRealCoords_eq {m : ℕ} (j : Fin m ⊕ Fin m)
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    pderiv j (toRealCoords m P) =
      ∑ i : Fin m ⊕ Fin m, pderiv j (toRealCoords m (X i)) * toRealCoords m (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show toRealCoords m (C c) = C c from AlgEquiv.commutes _ c, pderiv_C]; simp
  | add A B hA hB => simp [hA, hB, mul_add, Finset.sum_add_distrib]
  | mul_X A s hA =>
    simp only [map_mul, pderiv_mul, hA, map_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    have h1 : ∑ i : Fin m ⊕ Fin m, pderiv j (toRealCoords m (X i)) *
        (toRealCoords m A * toRealCoords m (pderiv i (X s))) =
        toRealCoords m A * pderiv j (toRealCoords m (X s)) := by
      rw [Finset.sum_eq_single s
        (fun i _ hne ↦ by rw [pderiv_X_of_ne (Ne.symm hne), map_zero, mul_zero, mul_zero])
        (by simp), pderiv_X_self, map_one, mul_one, mul_comm]
    rw [h1]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Laplacian intertwining identity**: `Δ_ℝ (toRealCoords m P) = 4 • toRealCoords m (Δ_ℂ P)`. -/
theorem laplacian_toRealCoords {m : ℕ} (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    laplacian (toRealCoords m P) = (4 : ℂ) • toRealCoords m (complexLaplacian m P) := by
  have hp_inl (r : Fin m) (Q : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
      pderiv (Sum.inl r) (toRealCoords m Q) =
        toRealCoords m (pderiv (Sum.inl r) Q + pderiv (Sum.inr r) Q) := by
    rw [pderiv_toRealCoords_eq, Fintype.sum_sum_type]
    have h1 (r' : Fin m) : pderiv (Sum.inl r) (toRealCoords m (X (Sum.inl r'))) =
        if r' = r then 1 else 0 := by simp [toRealCoords, pderiv_X, Pi.single_apply, eq_comm]
    have h2 (r' : Fin m) : pderiv (Sum.inl r) (toRealCoords m (X (Sum.inr r'))) =
        if r' = r then 1 else 0 := by simp [toRealCoords, pderiv_X, Pi.single_apply, eq_comm]
    simp only [h1, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      map_add]
  have hp_inr (r : Fin m) (Q : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
      pderiv (Sum.inr r) (toRealCoords m Q) =
        C Complex.I * toRealCoords m (pderiv (Sum.inl r) Q - pderiv (Sum.inr r) Q) := by
    rw [pderiv_toRealCoords_eq, Fintype.sum_sum_type]
    have h1 (r' : Fin m) : pderiv (Sum.inr r) (toRealCoords m (X (Sum.inl r'))) =
        if r' = r then C Complex.I else 0 := by
      simp [toRealCoords, pderiv_X, Pi.single_apply, eq_comm]
    have h2 (r' : Fin m) : pderiv (Sum.inr r) (toRealCoords m (X (Sum.inr r'))) =
        if r' = r then -C Complex.I else 0 := by
      simp only [toRealCoords, AlgEquiv.ofAlgHom_apply, aeval_X, Sum.elim_inr, map_sub,
        pderiv_C_mul, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp_all
    simp only [h1, h2, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      map_sub, neg_mul]; ring
  rw [laplacian_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib, complexLaplacian_apply,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hp_inl, hp_inl, hp_inr, pderiv_C_mul, hp_inr]
  simp only [map_add, map_sub, pderiv_comm (Sum.inr r) (Sum.inl r), Algebra.smul_def, map_ofNat]
  have hI2 : (C Complex.I : MvPolynomial (Fin m ⊕ Fin m) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  calc _ = toRealCoords m (pderiv (Sum.inl r) (pderiv (Sum.inl r) P)) +
        2 * toRealCoords m (pderiv (Sum.inl r) (pderiv (Sum.inr r) P)) +
        toRealCoords m (pderiv (Sum.inr r) (pderiv (Sum.inr r) P)) +
        (C Complex.I * C Complex.I) *
          (toRealCoords m (pderiv (Sum.inl r) (pderiv (Sum.inl r) P)) -
            2 * toRealCoords m (pderiv (Sum.inl r) (pderiv (Sum.inr r) P)) +
            toRealCoords m (pderiv (Sum.inr r) (pderiv (Sum.inr r) P))) := by ring
    _ = _ := by rw [hI2]; ring

theorem isHomogeneous_toRealCoords_iff {m d : ℕ} {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} :
    (toRealCoords m P).IsHomogeneous d ↔ P.IsHomogeneous d := by
  have hfwd (f : Fin m ⊕ Fin m → MvPolynomial (Fin m ⊕ Fin m) ℂ)
      (hf : ∀ s, (f s).IsHomogeneous 1) {Q : MvPolynomial (Fin m ⊕ Fin m) ℂ}
      (hQ : Q.IsHomogeneous d) : (aeval f Q).IsHomogeneous d := by
    rw [Q.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [aeval_monomial, algebraMap_eq]
    have hdeg : ∑ i ∈ s.support, s i = d := by
      have hs' : Finsupp.weight (fun _ ↦ (1 : ℕ)) s = d := hQ (mem_support_iff.mp hs)
      rw [← Finsupp.degree_eq_weight_one] at hs'; exact hs'
    have hprod : (s.prod fun i e ↦ f i ^ e).IsHomogeneous d := by
      rw [Finsupp.prod, ← hdeg]
      simpa using IsHomogeneous.prod s.support (fun i ↦ f i ^ s i) (fun i ↦ s i)
        fun i _ ↦ by simpa using (hf i).pow (s i)
    simpa using (isHomogeneous_C _ (Q.coeff s)).mul hprod
  refine ⟨fun h ↦ ?_, fun h ↦ hfwd _ (fun s ↦ by cases s <;>
    simp [isHomogeneous_X, IsHomogeneous.add, IsHomogeneous.sub, IsHomogeneous.C_mul]) h⟩
  have hback : ((toRealCoords m).symm (toRealCoords m P)).IsHomogeneous d :=
    hfwd _ (fun s ↦ by cases s with
      | inl r =>
        exact IsHomogeneous.C_mul (IsHomogeneous.add (isHomogeneous_X _ _) (isHomogeneous_X _ _)) _
      | inr r =>
        exact IsHomogeneous.C_mul
          (IsHomogeneous.sub (isHomogeneous_X _ _) (isHomogeneous_X _ _)) _) h
  rwa [(toRealCoords m).symm_apply_apply] at hback

private def rePoly {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ P.support, monomial s (P.coeff s).re

private def imPoly {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ P.support, monomial s (P.coeff s).im

private lemma coeff_rePoly {σ : Type*} (P : MvPolynomial σ ℂ) (t : σ →₀ ℕ) :
    (rePoly P).coeff t = (P.coeff t).re := by
  classical
  simp only [rePoly, coeff_sum, coeff_monomial, Finset.sum_ite_eq, mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> [rw [h, Complex.zero_re]; rfl]

private lemma coeff_imPoly {σ : Type*} (P : MvPolynomial σ ℂ) (t : σ →₀ ℕ) :
    (imPoly P).coeff t = (P.coeff t).im := by
  classical
  simp only [imPoly, coeff_sum, coeff_monomial, Finset.sum_ite_eq, mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> [rw [h, Complex.zero_im]; rfl]

private lemma eq_map_rePoly_add_I_mul_imPoly {σ : Type*} (P : MvPolynomial σ ℂ) :
    P = map Complex.ofRealHom (rePoly P) + C Complex.I * map Complex.ofRealHom (imPoly P) := by
  ext s
  have hadd : (map Complex.ofRealHom (rePoly P) +
      C Complex.I * map Complex.ofRealHom (imPoly P)).coeff s =
      (map Complex.ofRealHom (rePoly P)).coeff s +
        (C Complex.I * map Complex.ofRealHom (imPoly P)).coeff s := by
    simp only [AddMonoidAlgebra.coeff_add]; rfl
  rw [hadd, coeff_map, coeff_C_mul, coeff_map, coeff_rePoly, coeff_imPoly]
  change P.coeff s = (P.coeff s).re + Complex.I * (P.coeff s).im
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma eval_ofReal_map {σ : Type*} (x : σ → ℝ) (Q : MvPolynomial σ ℝ) :
    eval (fun i ↦ (x i : ℂ)) (map Complex.ofRealHom Q) = (eval x Q : ℂ) := by
  rw [eval_map]; exact (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x Q).symm

private lemma eval_ofReal_eq_rePoly_add_I_imPoly {σ : Type*} (x : σ → ℝ) (P : MvPolynomial σ ℂ) :
    eval (fun i ↦ (x i : ℂ)) P =
      (eval x (rePoly P) : ℂ) + (eval x (imPoly P) : ℂ) * Complex.I := by
  conv_lhs => rw [eq_map_rePoly_add_I_mul_imPoly P]
  simp only [map_add, map_mul, eval_C, eval_ofReal_map]; ring

private lemma rePoly_mem_harmonicSubmodule {m d : ℕ} {Q : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hQ : Q.IsHomogeneous d) (hΔ : laplacian Q = 0) :
    rePoly Q ∈ harmonicSubmodule (Fin m ⊕ Fin m) ℝ d ∧
      imPoly Q ∈ harmonicSubmodule (Fin m ⊕ Fin m) ℝ d := by
  have hhom : (rePoly Q).IsHomogeneous d ∧ (imPoly Q).IsHomogeneous d :=
    ⟨fun s hs ↦ hQ fun h0 ↦ hs (by rw [coeff_rePoly, h0, Complex.zero_re]),
     fun s hs ↦ hQ fun h0 ↦ hs (by rw [coeff_imPoly, h0, Complex.zero_im])⟩
  have hlap_map (R : MvPolynomial (Fin m ⊕ Fin m) ℝ) :
      laplacian (map Complex.ofRealHom R) = map Complex.ofRealHom (laplacian R) := by
    simp only [laplacian_apply, map_sum, ← pderiv_map (φ := Complex.ofRealHom)]
  have hΔ' : map Complex.ofRealHom (laplacian (rePoly Q)) +
      C Complex.I * map Complex.ofRealHom (laplacian (imPoly Q)) = 0 := by
    conv_rhs => rw [← hΔ, eq_map_rePoly_add_I_mul_imPoly Q]
    rw [map_add, hlap_map]; congr 1
    rw [laplacian_apply, laplacian_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pderiv_C_mul, pderiv_C_mul, pderiv_map, pderiv_map]
  refine ⟨mem_harmonicSubmodule_iff.mpr ⟨hhom.1, by
      ext s; simpa [coeff_map] using congrArg (fun R ↦ (R.coeff s).re) hΔ'⟩,
    mem_harmonicSubmodule_iff.mpr ⟨hhom.2, by
      ext s; simpa [coeff_map] using congrArg (fun R ↦ (R.coeff s).im) hΔ'⟩⟩

/-- **Injectivity of `complexSphereEval m`** on fixed total homogeneous degree (`m ≥ 1`). -/
theorem IsHomogeneous.eq_zero_of_complexSphereEval_eq_zero {m d : ℕ} [NeZero m]
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : P.IsHomogeneous d)
    (h : complexSphereEval m P = 0) : P = 0 := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, NeZero.pos m⟩⟩
  have hQ : (toRealCoords m P).IsHomogeneous d := isHomogeneous_toRealCoords_iff.mpr hP
  have hre_hom : (rePoly (toRealCoords m P)).IsHomogeneous d := fun s hs ↦
    hQ fun h0 ↦ hs (by rw [coeff_rePoly, h0, Complex.zero_re])
  have him_hom : (imPoly (toRealCoords m P)).IsHomogeneous d := fun s hs ↦
    hQ fun h0 ↦ hs (by rw [coeff_imPoly, h0, Complex.zero_im])
  have hsph (u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :
      (sphereEval (rePoly (toRealCoords m P)) u : ℂ) +
        (sphereEval (imPoly (toRealCoords m P)) u : ℂ) * Complex.I = 0 := by
    have h0 := congrArg (fun f ↦ f ((complexToRealSphereHomeomorph m).symm u)) h
    rw [complexSphereEval_apply, zero_apply,
      ← eval_toRealCoords_complexToRealEuclidean, coe_complexToRealSphereHomeomorph_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, eval_ofReal_eq_rePoly_add_I_imPoly] at h0
    simpa [sphereEval_apply] using h0
  have hre0 : rePoly (toRealCoords m P) = 0 := hre_hom.eq_zero_of_sphereEval_eq_zero <| by
    ext u; simpa using congrArg Complex.re (hsph u)
  have him0 : imPoly (toRealCoords m P) = 0 := him_hom.eq_zero_of_sphereEval_eq_zero <| by
    ext u; simpa using congrArg Complex.im (hsph u)
  apply (toRealCoords m).injective
  rw [eq_map_rePoly_add_I_mul_imPoly (toRealCoords m P), hre0, him0]; simp

/-- Complex spherical harmonic subspace `ℋ_{j,k} ⊂ C(S^{2m-1}, ℂ)`. -/
def biharmonicSphereSubmodule (m j k : ℕ) :
    Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ) :=
  (biharmonicSubmodule m j k).map (complexSphereEval m).toLinearMap

/-- Complex dimension of `ℋ_{j,k}` equals `finrank ℂ H_{j,k}` (`m ≥ 1`). -/
theorem finrank_biharmonicSphereSubmodule {m j k : ℕ} [NeZero m] :
    Module.finrank ℂ (biharmonicSphereSubmodule m j k) =
      Module.finrank ℂ (biharmonicSubmodule m j k) := by
  have hinj : Function.Injective ((complexSphereEval m).toLinearMap.comp
      (biharmonicSubmodule m j k).subtype) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨P, hP⟩ h ↦ Subtype.ext <|
      (mem_biharmonicSubmodule_iff.mp hP).1.isHomogeneous.eq_zero_of_complexSphereEval_eq_zero h
  rw [show biharmonicSphereSubmodule m j k =
      LinearMap.range ((complexSphereEval m).toLinearMap.comp (biharmonicSubmodule m j k).subtype)
      by ext; simp [biharmonicSphereSubmodule]]
  exact LinearMap.finrank_range_of_inj hinj

/-- **Complex `L²(volume.toSphere)` orthogonality of bigraded spherical harmonics**:
`∫ star (P ζ) * Q ζ ∂toSphere = 0` whenever `(j, k) ≠ (j', k')`. -/
theorem integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne {m j k j' k' : ℕ}
    {P Q : MvPolynomial (Fin m ⊕ Fin m) ℂ}
    (hP : P ∈ biharmonicSubmodule m j k) (hQ : Q ∈ biharmonicSubmodule m j' k')
    (hne : (j, k) ≠ (j', k')) :
    ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      star (complexSphereEval m P ζ) * complexSphereEval m Q ζ
      ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere = 0 := by
  rw [mem_biharmonicSubmodule_iff] at hP hQ
  by_cases hsum : j + k = j' + k'
  · have hdiff : ((j' : ℤ) - k' : ℤ) - ((j : ℤ) - k : ℤ) ≠ 0 := fun h ↦ hne (by ext <;> omega)
    set d : ℤ := ((j' : ℤ) - k' : ℤ) - ((j : ℤ) - k : ℤ)
    set θ : ℝ := Real.pi / (d : ℝ)
    set I := ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      star (complexSphereEval m P ζ) * complexSphereEval m Q ζ
      ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere
    have hI : I = Complex.exp ((d : ℂ) * ((θ : ℂ) * Complex.I)) * I := by
      have hmp := (measurePreserving_circlePhaseSphereHomeomorph m θ).integral_comp
        (circlePhaseSphereHomeomorph m θ).toMeasurableEquiv.measurableEmbedding
        (fun ζ ↦ star (complexSphereEval m P ζ) * complexSphereEval m Q ζ)
      change ∫ x, star (complexSphereEval m P (circlePhaseSphereHomeomorph m θ x)) *
          complexSphereEval m Q (circlePhaseSphereHomeomorph m θ x)
          ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere = I at hmp
      conv_lhs => rw [← hmp]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      simp only [complexSphereEval_apply, coe_circlePhaseSphereHomeomorph_apply,
        evalComplexConj_circlePhaseEquiv hP.1, evalComplexConj_circlePhaseEquiv hQ.1,
        star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, map_intCast, mul_neg]
      have hexp : Complex.exp (-((((j : ℤ) - k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) *
          Complex.exp ((((j' : ℤ) - k' : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp ((d : ℂ) * ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; simp only [d]; push_cast; ring
      rw [← hexp]; ring
    have hdθ : (d : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      have hd0 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdiff
      simp only [θ, Complex.ofReal_div, Complex.ofReal_intCast]; field_simp [hd0]
    rw [hdθ, Complex.exp_pi_mul_I, neg_one_mul] at hI
    exact (mul_eq_zero.mp (show (2 : ℂ) * I = 0 by linear_combination hI)).resolve_left
      (by norm_num)
  · have hP' := rePoly_mem_harmonicSubmodule (isHomogeneous_toRealCoords_iff.mpr hP.1.isHomogeneous)
      (by rw [laplacian_toRealCoords, hP.2, map_zero, smul_zero])
    have hQ' := rePoly_mem_harmonicSubmodule (isHomogeneous_toRealCoords_iff.mpr hQ.1.isHomogeneous)
      (by rw [laplacian_toRealCoords, hQ.2, map_zero, smul_zero])
    have hmp := (measurePreserving_complexToRealSphereHomeomorph_symm m).integral_comp
      (complexToRealSphereHomeomorph m).symm.toMeasurableEquiv.measurableEmbedding
      (fun ζ ↦ star (complexSphereEval m P ζ) * complexSphereEval m Q ζ)
    change ∫ u, star (complexSphereEval m P ((complexToRealSphereHomeomorph m).symm u)) *
        complexSphereEval m Q ((complexToRealSphereHomeomorph m).symm u)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere = _ at hmp
    rw [← hmp]
    let f1 (u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :=
      sphereEval (rePoly (toRealCoords m P)) u * sphereEval (rePoly (toRealCoords m Q)) u
    let f2 (u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :=
      sphereEval (imPoly (toRealCoords m P)) u * sphereEval (imPoly (toRealCoords m Q)) u
    let g1 (u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :=
      sphereEval (rePoly (toRealCoords m P)) u * sphereEval (imPoly (toRealCoords m Q)) u
    let g2 (u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :=
      sphereEval (imPoly (toRealCoords m P)) u * sphereEval (rePoly (toRealCoords m Q)) u
    have hpt (u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :
        star (complexSphereEval m P ((complexToRealSphereHomeomorph m).symm u)) *
          complexSphereEval m Q ((complexToRealSphereHomeomorph m).symm u) =
        (((f1 u + f2 u : ℝ) : ℂ) + ((g1 u - g2 u : ℝ) : ℂ) * Complex.I) := by
      simp only [complexSphereEval_apply, ← eval_toRealCoords_complexToRealEuclidean,
        coe_complexToRealSphereHomeomorph_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        eval_ofReal_eq_rePoly_add_I_imPoly, sphereEval_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        f1, f2, g1, g2]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hpt]
    have hint (A B : MvPolynomial (Fin m ⊕ Fin m) ℝ) :
        Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1 ↦
          sphereEval A u * sphereEval B u)
          (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere :=
      ((sphereEval A).continuous.mul (sphereEval B).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_int : Integrable (fun u ↦ ((f1 u + f2 u : ℝ) : ℂ))
        (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere :=
      ((hint _ _).add (hint _ _)).ofReal
    have him_int : Integrable (fun u ↦ ((g1 u - g2 u : ℝ) : ℂ) * Complex.I)
        (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere :=
      ((hint _ _).sub (hint _ _)).ofReal.mul_const Complex.I
    rw [integral_add hre_int him_int, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, integral_add (hint _ _) (hint _ _),
      integral_sub (hint _ _) (hint _ _),
      integral_sphereEval_mul_toSphere_eq_zero_of_ne hP'.1 hQ'.1 hsum,
      integral_sphereEval_mul_toSphere_eq_zero_of_ne hP'.2 hQ'.2 hsum,
      integral_sphereEval_mul_toSphere_eq_zero_of_ne hP'.1 hQ'.2 hsum,
      integral_sphereEval_mul_toSphere_eq_zero_of_ne hP'.2 hQ'.1 hsum]; simp

end ComplexEvalAndOrthogonality

/-! ### Section 4: Folded real subspaces, completeness, real `HilbertBasis`, and low-degree modes -/

section RealFoldedBasis

/-- Real part of `complexSphereEval m` as an `ℝ`-linear map into `C(S^{2m-1}, ℝ)`. -/
def reComplexSphereEval (m : ℕ) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ →ₗ[ℝ] C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ) where
  toFun P := ⟨fun ζ ↦ (complexSphereEval m P ζ).re,
    Complex.continuous_re.comp (complexSphereEval m P).continuous⟩
  map_add' P Q := by ext ζ; simp
  map_smul' c P := by
    ext ζ; dsimp only [ContinuousMap.coe_mk, RingHom.id_apply, smul_apply,
      smul_eq_mul]
    rw [← algebraMap_smul ℂ c P, map_smul]; simp

@[simp, grind =]
theorem reComplexSphereEval_apply {m : ℕ} (P : MvPolynomial (Fin m ⊕ Fin m) ℂ)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    reComplexSphereEval m P ζ = (evalComplexConj ζ.val P).re := by simp [reComplexSphereEval]

@[simp]
theorem reComplexSphereEval_conjPoly {m : ℕ} (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    reComplexSphereEval m (conjPoly m P) = reComplexSphereEval m P := by ext ζ; simp

/-- Folded real bigraded spherical harmonic subspace `ℋ_{j,k}^{ℝ}` (`j ≤ k`) in
`C(S^{2m-1}, ℝ)`. -/
def realFoldedBiharmonicSubmodule (m : ℕ) (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    Submodule ℝ C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ) :=
  ((biharmonicSubmodule m p.val.1 p.val.2).restrictScalars ℝ).map (reComplexSphereEval m)

theorem mem_realFoldedBiharmonicSubmodule_iff {m : ℕ} {p : {q : ℕ × ℕ // q.1 ≤ q.2}}
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)} :
    f ∈ realFoldedBiharmonicSubmodule m p ↔
      ∃ P ∈ biharmonicSubmodule m p.val.1 p.val.2, reComplexSphereEval m P = f := Iff.rfl

instance instFiniteDimensionalRealFoldedBiharmonicSubmodule (m : ℕ)
    (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    FiniteDimensional ℝ (realFoldedBiharmonicSubmodule m p) := by
  have : FiniteDimensional ℝ ((biharmonicSubmodule m p.val.1 p.val.2).restrictScalars ℝ) :=
    FiniteDimensional.trans ℝ ℂ (biharmonicSubmodule m p.val.1 p.val.2)
  rw [show realFoldedBiharmonicSubmodule m p = LinearMap.range ((reComplexSphereEval m).comp
      ((biharmonicSubmodule m p.val.1 p.val.2).restrictScalars ℝ).subtype) by
    ext; simp [realFoldedBiharmonicSubmodule]]
  exact LinearMap.finiteDimensional_range _

/-- Folded real bigraded subspace embedded in `Lp ℝ 2 (volume.toSphere)`. -/
def realFoldedBiharmonicLpSubmodule (m : ℕ) (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere) :=
  (realFoldedBiharmonicSubmodule m p).map
    (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere ℝ).toLinearMap

theorem mem_realFoldedBiharmonicLpSubmodule_iff {m : ℕ} {p : {q : ℕ × ℕ // q.1 ≤ q.2}}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere} :
    f ∈ realFoldedBiharmonicLpSubmodule m p ↔ ∃ Y ∈ realFoldedBiharmonicSubmodule m p,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere ℝ Y = f :=
  Iff.rfl

/-- Linear equivalence between `realFoldedBiharmonicSubmodule m p` and its `L²` image. -/
def realFoldedBiharmonicEquivLp (m : ℕ) (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    realFoldedBiharmonicSubmodule m p ≃ₗ[ℝ] realFoldedBiharmonicLpSubmodule m p :=
  Submodule.equivMapOfInjective _ (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) _) _

instance instFiniteDimensionalRealFoldedBiharmonicLpSubmodule (m : ℕ)
    (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    FiniteDimensional ℝ (realFoldedBiharmonicLpSubmodule m p) :=
  Module.Finite.equiv (realFoldedBiharmonicEquivLp m p)

instance instCompleteSpaceRealFoldedBiharmonicLpSubmodule (m : ℕ)
    (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    CompleteSpace (realFoldedBiharmonicLpSubmodule m p) :=
  FiniteDimensional.completeSpace ℝ _

/-- Exact `ℝ`-dimension of `realFoldedBiharmonicSubmodule m p` (`m ≥ 1`):
`finrank ℂ H_{j,j}` if `j = k`, and `2 * finrank ℂ H_{j,k}` if `j < k`. -/
theorem finrank_realFoldedBiharmonicSubmodule {m : ℕ} [NeZero m]
    (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    Module.finrank ℝ (realFoldedBiharmonicSubmodule m p) =
      if p.val.1 = p.val.2 then Module.finrank ℂ (biharmonicSubmodule m p.val.1 p.val.2)
      else 2 * Module.finrank ℂ (biharmonicSubmodule m p.val.1 p.val.2) := by
  have hfr2 (a b : ℕ) : Module.finrank ℝ ((biharmonicSubmodule m a b).restrictScalars ℝ) =
      2 * Module.finrank ℂ (biharmonicSubmodule m a b) := by
    change Module.finrank ℝ (biharmonicSubmodule m a b) = _
    rw [← Module.finrank_mul_finrank ℝ ℂ (biharmonicSubmodule m a b),
      Complex.finrank_real_complex]
  set f : ((biharmonicSubmodule m p.val.1 p.val.2).restrictScalars ℝ) →ₗ[ℝ]
      C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ) :=
    (reComplexSphereEval m).comp ((biharmonicSubmodule m p.val.1 p.val.2).restrictScalars ℝ).subtype
  have hrange : LinearMap.range f = realFoldedBiharmonicSubmodule m p := by
    ext g; simp [f, realFoldedBiharmonicSubmodule]
  split_ifs with heq
  · rcases p with ⟨⟨j, k⟩, hle⟩; dsimp only at heq f hrange ⊢; subst heq
    have : FiniteDimensional ℝ ((biharmonicSubmodule m j j).restrictScalars ℝ) :=
      FiniteDimensional.trans ℝ ℂ (biharmonicSubmodule m j j)
    let mulI : ((biharmonicSubmodule m j j).restrictScalars ℝ) →ₗ[ℝ]
        ((biharmonicSubmodule m j j).restrictScalars ℝ) :=
      { toFun := fun P ↦ ⟨Complex.I • P.val, Submodule.smul_mem
          (biharmonicSubmodule m j j) _ P.property⟩
        map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (smul_comm _ _ _) }
    have hbij :
        Function.Bijective (f.rangeRestrict.comp (mulI.comp (LinearMap.ker f).subtype)) := by
      refine ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ h ↦ Subtype.ext <| Subtype.ext <| sub_eq_zero.mp ?_,
        fun ⟨g, P, hP⟩ ↦ ?_⟩
      · have h1 : reComplexSphereEval m (P.val - Q.val) = 0 := by
          have hker := LinearMap.mem_ker.mp (Submodule.sub_mem _ hP hQ)
          rw [map_sub] at hker; simpa [f] using hker
        have h2 : reComplexSphereEval m (Complex.I • (P.val - Q.val)) = 0 := by
          have hv := congrArg Subtype.val h
          change reComplexSphereEval m (Complex.I • P.val) =
            reComplexSphereEval m (Complex.I • Q.val) at hv
          rw [smul_sub, map_sub, hv, sub_self]
        have hcs : complexSphereEval m (P.val - Q.val) = 0 := by
          ext ζ; have hr := congrArg (· ζ) h1; have hi := congrArg (· ζ) h2
          simp only [reComplexSphereEval_apply, map_smul, smul_eq_mul, Complex.mul_re,
            Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, neg_eq_zero,
            zero_apply] at hr hi
          exact Complex.ext (by simpa using hr) (by simpa using hi)
        exact (mem_biharmonicSubmodule_iff.mp
          (Submodule.sub_mem _ P.property
              Q.property)).1.isHomogeneous.eq_zero_of_complexSphereEval_eq_zero hcs
      · subst hP
        set R : MvPolynomial (Fin m ⊕ Fin m) ℂ := (2⁻¹ : ℂ) • (P.val + conjPoly m P.val)
        have hRmem : R ∈ biharmonicSubmodule m j j :=
          Submodule.smul_mem _ _ (Submodule.add_mem _ P.property
              (conjPoly_mem_biharmonicSubmodule P.property))
        set S : MvPolynomial (Fin m ⊕ Fin m) ℂ := (-Complex.I) • R
        have hSmem : S ∈ (biharmonicSubmodule m j j).restrictScalars ℝ :=
          Submodule.smul_mem (biharmonicSubmodule m j j) _ hRmem
        have hSker : ⟨S, hSmem⟩ ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker]; ext ζ; simp only [f, LinearMap.comp_apply, Submodule.coe_subtype,
            reComplexSphereEval_apply, zero_apply, S, R, map_smul, map_add,
            evalComplexConj_conjPoly, Complex.star_def, smul_eq_mul, Complex.add_conj]
          simp [Complex.mul_re]
        refine ⟨⟨⟨S, hSmem⟩, hSker⟩, Subtype.ext ?_⟩
        ext ζ; have hIS : Complex.I • S = R := by simp [S, smul_smul]
        change reComplexSphereEval m (Complex.I • S) ζ = reComplexSphereEval m P.val ζ
        simp only [reComplexSphereEval_apply, hIS, R, map_smul, map_add, evalComplexConj_conjPoly,
          Complex.star_def, smul_eq_mul, Complex.add_conj]
        have h2 : (2⁻¹ : ℂ) * ((2 * (evalComplexConj ζ.val P.val).re : ℝ) : ℂ) =
            ((evalComplexConj ζ.val P.val).re : ℂ) := by push_cast; ring
        rw [h2, Complex.ofReal_re]
    have hker := (LinearEquiv.ofBijective _ hbij).finrank_eq
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hfr2 j j] at hrank
    have hk : Module.finrank ℝ (LinearMap.ker f) =
        Module.finrank ℝ (realFoldedBiharmonicSubmodule m ⟨(j, j), hle⟩) := by
      rw [← hrange]; exact hker
    rw [hk] at hrank; omega
  · have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun P hP ↦ by
      have heq0 (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
          complexSphereEval m P.val ζ = -complexSphereEval m (conjPoly m P.val) ζ := by
        have hζ : (evalComplexConj ζ.val P.val).re = 0 := by simpa [f] using congrArg (· ζ) hP
        apply eq_neg_of_add_eq_zero_left
        simp only [complexSphereEval_apply, evalComplexConj_conjPoly, Complex.star_def]
        rw [Complex.add_conj, hζ]; simp
      have horth := integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne P.property
        (conjPoly_mem_biharmonicSubmodule P.property) (fun h ↦ heq (congrArg Prod.fst h))
      have hint : ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
          star (complexSphereEval m P.val ζ) * complexSphereEval m P.val ζ
          ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere = 0 := by
        calc _ = ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
              -(star (complexSphereEval m P.val ζ) * complexSphereEval m (conjPoly m P.val) ζ)
              ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere :=
                integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by
                  dsimp only; rw [heq0 ζ, mul_neg])
          _ = 0 := by rw [integral_neg, horth, neg_zero]
      have hnorm0 : ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
          ‖complexSphereEval m P.val ζ‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere = 0 := by
        have hre := integral_re
          (μ := (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere)
          (((continuous_star.comp (complexSphereEval m P.val).continuous).mul
            (complexSphereEval m P.val).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        simp only [Function.comp_apply, Pi.mul_apply, RCLike.re_eq_complex_re] at hre
        rw [hint, Complex.zero_re] at hre
        simpa [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using hre
      have hae : (fun ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ↦
            ‖complexSphereEval m P.val ζ‖ ^ 2)
          =ᵐ[(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (((complexSphereEval m P.val).continuous.norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).mp hnorm0
      have hcs : complexSphereEval m P.val = 0 := by
        ext ζ; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun
          (((complexSphereEval m P.val).continuous.norm.pow 2).ae_eq_iff_eq
            (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere continuous_const |>.mp hae)
          ζ))
      exact Subtype.ext
        ((mem_biharmonicSubmodule_iff.mp
            P.property).1.isHomogeneous.eq_zero_of_complexSphereEval_eq_zero
          hcs)
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, hfr2]

/-- Exact `ℝ`-dimension of `realFoldedBiharmonicLpSubmodule m p`. -/
theorem finrank_realFoldedBiharmonicLpSubmodule (m : ℕ)
    (p : {q : ℕ × ℕ // q.1 ≤ q.2}) :
    Module.finrank ℝ (realFoldedBiharmonicLpSubmodule m p) =
      Module.finrank ℝ (realFoldedBiharmonicSubmodule m p) :=
  (realFoldedBiharmonicEquivLp m p).symm.finrank_eq

/-- Pairwise `L²(volume.toSphere)` orthogonality of distinct folded real subspaces. -/
theorem orthogonalFamily_realFoldedBiharmonicLpSubmodule (m : ℕ) :
    OrthogonalFamily ℝ (fun p : {q : ℕ × ℕ // q.1 ≤ q.2} ↦ realFoldedBiharmonicLpSubmodule m p)
      (fun p ↦ (realFoldedBiharmonicLpSubmodule m p).subtypeₗᵢ) := by
  intro p q hpq f g
  rcases f.property with ⟨_, ⟨P, hP, rfl⟩, hPf⟩
  rcases g.property with ⟨_, ⟨Q, hQ, rfl⟩, hQg⟩
  change ⟪(f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere),
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere)⟫ = 0
  rw [← hPf, ← hQg, L2.inner_def]
  have hneq1 : (p.val.1, p.val.2) ≠ (q.val.1, q.val.2) := fun h ↦ hpq (Subtype.ext h)
  have hneq2 : (p.val.1, p.val.2) ≠ (q.val.2, q.val.1) := fun h ↦ hpq (Subtype.ext <|
    Prod.ext (by have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega)
      (by have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega))
  have hint1 : Integrable (fun ζ ↦ star (complexSphereEval m P ζ) * complexSphereEval m Q ζ)
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere :=
    ((continuous_star.comp (complexSphereEval m P).continuous).mul
      (complexSphereEval m Q).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable
      (fun ζ ↦ star (complexSphereEval m P ζ) * complexSphereEval m (conjPoly m Q) ζ)
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere :=
    ((continuous_star.comp (complexSphereEval m P).continuous).mul
      (complexSphereEval m (conjPoly m Q)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      (star (complexSphereEval m P ζ) * complexSphereEval m Q ζ +
        star (complexSphereEval m P ζ) * complexSphereEval m (conjPoly m Q) ζ)
      ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere = 0 := by
    rw [integral_add hint1 hint2,
      integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne hP hQ hneq1,
      integral_star_complexSphereEval_mul_toSphere_eq_zero_of_ne hP
        (conjPoly_mem_biharmonicSubmodule hQ) hneq2, add_zero]
  have hre : ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      (star (complexSphereEval m P ζ) * complexSphereEval m Q ζ +
        star (complexSphereEval m P ζ) * complexSphereEval m (conjPoly m Q) ζ).re
      ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere = 0 := by
    have h1 := integral_re (hint1.add hint2)
    simp only [Pi.add_apply, RCLike.re_eq_complex_re] at h1
    rw [h1, hsum, Complex.zero_re]
  have hpt (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
      (star (complexSphereEval m P ζ) * complexSphereEval m Q ζ +
        star (complexSphereEval m P ζ) * complexSphereEval m (conjPoly m Q) ζ).re =
      2 * (reComplexSphereEval m P ζ * reComplexSphereEval m Q ζ) := by
    simp only [complexSphereEval_apply, evalComplexConj_conjPoly, reComplexSphereEval_apply,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [hpt, integral_const_mul] at hre
  have hmul : ∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
      reComplexSphereEval m P ζ * reComplexSphereEval m Q ζ
      ∂(volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere = 0 := by linarith
  refine (integral_congr_ae ?_).trans hmul
  filter_upwards [(reComplexSphereEval m P).coeFn_toAEEqFun
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere,
    (reComplexSphereEval m Q).coeFn_toAEEqFun
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere] with ζ h1 h2
  simp [h1, h2, mul_comm]

private def sphereLpEquiv (m : ℕ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℝ (complexToRealSphereHomeomorph m)
      (measurePreserving_complexToRealSphereHomeomorph m))
    (Lp.compMeasurePreservingₗᵢ ℝ (complexToRealSphereHomeomorph m).symm
      (measurePreserving_complexToRealSphereHomeomorph_symm m)).toLinearMap
    (LinearMap.ext fun g ↦ by
      change Lp.compMeasurePreserving (complexToRealSphereHomeomorph m)
        (measurePreserving_complexToRealSphereHomeomorph m)
        (Lp.compMeasurePreserving (complexToRealSphereHomeomorph m).symm
          (measurePreserving_complexToRealSphereHomeomorph_symm m) g) = g
      rw [← Lp.compMeasurePreserving_comp_apply]
      have h : (complexToRealSphereHomeomorph m).symm ∘ (complexToRealSphereHomeomorph m) = id :=
        funext (complexToRealSphereHomeomorph m).symm_apply_apply
      simp [h])
    (LinearMap.ext fun g ↦ by
      change Lp.compMeasurePreserving (complexToRealSphereHomeomorph m).symm
        (measurePreserving_complexToRealSphereHomeomorph_symm m)
        (Lp.compMeasurePreserving (complexToRealSphereHomeomorph m)
          (measurePreserving_complexToRealSphereHomeomorph m) g) = g
      rw [← Lp.compMeasurePreserving_comp_apply]
      have h : (complexToRealSphereHomeomorph m) ∘ (complexToRealSphereHomeomorph m).symm = id :=
        funext (complexToRealSphereHomeomorph m).apply_symm_apply
      simp [h])

private lemma complexLaplacian_bihomogeneousComponent_eq_zero {m d : ℕ}
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hPhom : P.IsHomogeneous d)
    (hPΔ : complexLaplacian m P = 0) {p : ℕ × ℕ} (hp : p ∈ Finset.antidiagonal d) :
    complexLaplacian m (bihomogeneousComponent p.1 p.2 P) = 0 := by
  have hsum0 : ∑ q ∈ Finset.antidiagonal d,
      complexLaplacian m (bihomogeneousComponent q.1 q.2 P) = 0 := by
    rw [← map_sum, sum_bihomogeneousComponent_eq_of_isHomogeneous hPhom, hPΔ]
  ext s
  by_cases hs : s ∈ (complexLaplacian m (bihomogeneousComponent p.1 p.2 P)).support
  · have hbi := (isBihomogeneous_bihomogeneousComponent p.1 p.2 P).complexLaplacian s hs
    have h0 := congrArg (fun R ↦ R.coeff s) hsum0
    change (∑ q ∈ Finset.antidiagonal d,
      complexLaplacian m (bihomogeneousComponent q.1 q.2 P)).coeff s =
      (0 : MvPolynomial _ ℂ).coeff s at h0
    rw [coeff_sum, Finset.sum_eq_single p] at h0
    · simpa using h0
    · intro q hq hqp; by_contra hnz
      have hqbi := (isBihomogeneous_bihomogeneousComponent q.1 q.2 P).complexLaplacian s
        (mem_support_iff.mpr hnz)
      have hpos (a b : ℕ)
          (hs' : s ∈ (complexLaplacian m (bihomogeneousComponent a b P)).support) :
          1 ≤ a ∧ 1 ≤ b := by
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · rw [(isBihomogeneous_bihomogeneousComponent 0 b P).complexLaplacian_eq_zero_of_left_zero]
            at hs'
          simp at hs'
        · rcases Nat.eq_zero_or_pos b with rfl | hb
          · rw [(isBihomogeneous_bihomogeneousComponent a 0
              P).complexLaplacian_eq_zero_of_right_zero] at hs'
            simp at hs'
          · exact ⟨ha, hb⟩
      have hppos := hpos p.1 p.2 hs
      have hqpos := hpos q.1 q.2 (mem_support_iff.mpr hnz)
      exact hqp (Prod.ext (by omega) (by omega))
    · intro hnp; exact (hnp hp).elim
  · simpa using hs

/-- **Completeness of folded real bigraded spherical harmonics** in `L²(volume.toSphere)`. -/
theorem orthogonal_iSup_realFoldedBiharmonicLpSubmodule_eq_bot {m : ℕ} [NeZero m] :
    (⨆ p : {q : ℕ × ℕ // q.1 ≤ q.2}, realFoldedBiharmonicLpSubmodule m p)ᗮ = ⊥ := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, NeZero.pos m⟩⟩
  have hle : (⨆ d : ℕ, sphericalHarmonicToSphereLpSubmodule (Fin m ⊕ Fin m) d).map
      (sphereLpEquiv m).toLinearMap ≤
      ⨆ p : {q : ℕ × ℕ // q.1 ≤ q.2}, realFoldedBiharmonicLpSubmodule m p := by
    rw [Submodule.map_iSup]; refine iSup_le fun d ↦ ?_
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rcases mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨h, hh, rfl⟩
    let φ : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1,
        sphere (0 : EuclideanSpace ℝ (Fin m ⊕ Fin m)) 1) :=
      ⟨complexToRealSphereHomeomorph m, (complexToRealSphereHomeomorph m).continuous⟩
    have hcomp : sphereLpEquiv m (ContinuousMap.toLp 2 _ ℝ (sphereEval h)) =
        ContinuousMap.toLp 2 _ ℝ ((sphereEval h).comp φ) := by
      ext1; refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
      have h1 :=
        (measurePreserving_complexToRealSphereHomeomorph m).quasiMeasurePreserving.ae_eq_comp
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
            (volume : Measure (EuclideanSpace ℝ (Fin m ⊕ Fin m))).toSphere (sphereEval h))
      exact h1.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
        (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere ((sphereEval h).comp φ)).symm
    change sphereLpEquiv m (ContinuousMap.toLp 2 _ ℝ (sphereEval h)) ∈ _; rw [hcomp]
    set P : MvPolynomial (Fin m ⊕ Fin m) ℂ := (toRealCoords m).symm (map Complex.ofRealHom h)
    have hh' := mem_harmonicSubmodule_iff.mp hh
    have hPhom : P.IsHomogeneous d := isHomogeneous_toRealCoords_iff.mp <| by
      rw [AlgEquiv.apply_symm_apply]
      intro s hs; exact hh'.1 (fun h0 ↦ hs (by rw [coeff_map, h0, map_zero]))
    have hPΔ : complexLaplacian m P = 0 := by
      apply (toRealCoords m).injective
      have h4 : (4 : ℂ) • toRealCoords m (complexLaplacian m P) = 0 := by
        rw [← laplacian_toRealCoords, AlgEquiv.apply_symm_apply]
        have hlap : laplacian (map Complex.ofRealHom h) =
            map Complex.ofRealHom (laplacian h) := by
          simp only [laplacian_apply, map_sum, ← pderiv_map (φ := Complex.ofRealHom)]
        rw [hlap, hh'.2, map_zero]
      exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
    have hfun : (sphereEval h).comp φ =
        ∑ p ∈ Finset.antidiagonal d,
          reComplexSphereEval m (bihomogeneousComponent p.1 p.2 P) := by
      ext ζ
      simp only [ContinuousMap.comp_apply, φ, ContinuousMap.coe_mk, sphereEval_apply,
        coe_complexToRealSphereHomeomorph_apply, FunLike.coe_sum, Finset.sum_apply,
        reComplexSphereEval_apply]
      have hev : (eval (fun i ↦ complexToRealEuclidean m ζ.val i) h : ℂ) =
          evalComplexConj ζ.val P := by
        rw [← eval_toRealCoords_complexToRealEuclidean, AlgEquiv.apply_symm_apply, eval_ofReal_map]
      calc eval (fun i ↦ complexToRealEuclidean m ζ.val i) h
        _ = (evalComplexConj ζ.val P).re := by rw [← Complex.ofReal_re (eval _ h), hev]
        _ = (evalComplexConj ζ.val
              (∑ p ∈ Finset.antidiagonal d, bihomogeneousComponent p.1 p.2 P)).re := by
            rw [sum_bihomogeneousComponent_eq_of_isHomogeneous hPhom]
        _ = _ := by rw [map_sum, Complex.re_sum]
    rw [hfun, map_sum]; refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hmem : bihomogeneousComponent p.1 p.2 P ∈ biharmonicSubmodule m p.1 p.2 :=
      mem_biharmonicSubmodule_iff.mpr ⟨isBihomogeneous_bihomogeneousComponent p.1 p.2 P,
        complexLaplacian_bihomogeneousComponent_eq_zero hPhom hPΔ hp⟩
    by_cases hle' : p.1 ≤ p.2
    · exact Submodule.mem_iSup_of_mem ⟨p, hle'⟩
        ⟨reComplexSphereEval m (bihomogeneousComponent p.1 p.2 P),
          ⟨bihomogeneousComponent p.1 p.2 P, hmem, rfl⟩, rfl⟩
    · refine Submodule.mem_iSup_of_mem ⟨(p.2, p.1), by omega⟩ ?_
      rw [← reComplexSphereEval_conjPoly]
      exact ⟨reComplexSphereEval m (conjPoly m (bihomogeneousComponent p.1 p.2 P)),
        ⟨conjPoly m (bihomogeneousComponent p.1 p.2 P),
          conjPoly_mem_biharmonicSubmodule hmem, rfl⟩, rfl⟩
  rw [eq_bot_iff]; intro g hg
  have hg' : (sphereLpEquiv m).symm g ∈
      (⨆ d : ℕ, sphericalHarmonicToSphereLpSubmodule (Fin m ⊕ Fin m) d)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have h0 := (Submodule.mem_orthogonal _ g).mp hg _ (hle (Submodule.mem_map_of_mem hu))
    simpa [LinearIsometryEquiv.inner_map_eq_flip] using h0
  rw [orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot] at hg'
  exact (sphereLpEquiv m).symm.injective (by simpa using hg')

/-- Complete folded real orthonormal `HilbertBasis` of `Lp ℝ 2 (volume.toSphere)` on `S^{2m-1}`. -/
def realBiharmonicHilbertBasis (m : ℕ) [NeZero m] :
    HilbertBasis
      (Σ p : {q : ℕ × ℕ // q.1 ≤ q.2},
        Fin (Module.finrank ℝ (realFoldedBiharmonicLpSubmodule m p)))
      ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere) :=
  .mkOfOrthogonalEqBot
    ((orthogonalFamily_realFoldedBiharmonicLpSubmodule m).orthonormal_sigma_orthonormal fun p ↦
      (stdOrthonormalBasis ℝ (realFoldedBiharmonicLpSubmodule m p)).orthonormal)
    (by
      have hspan : Submodule.span ℝ
          (Set.range fun a : Σ p : {q : ℕ × ℕ // q.1 ≤ q.2},
              Fin (Module.finrank ℝ (realFoldedBiharmonicLpSubmodule m p)) ↦
            (realFoldedBiharmonicLpSubmodule m a.1).subtypeₗᵢ
              (stdOrthonormalBasis ℝ (realFoldedBiharmonicLpSubmodule m a.1) a.2)) =
          ⨆ p : {q : ℕ × ℕ // q.1 ≤ q.2}, realFoldedBiharmonicLpSubmodule m p := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun p f hf ↦ ?_)
        · rintro _ ⟨⟨p, i⟩, rfl⟩
          exact Submodule.mem_iSup_of_mem p (stdOrthonormalBasis ℝ _ i).property
        · have hval := congrArg Subtype.val
            ((stdOrthonormalBasis ℝ (realFoldedBiharmonicLpSubmodule m p)).sum_repr' ⟨f, hf⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
          exact hval ▸ Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, i⟩, rfl⟩)
      rw [hspan, orthogonal_iSup_realFoldedBiharmonicLpSubmodule_eq_bot])

theorem realBiharmonicHilbertBasis_mem {m : ℕ} [NeZero m]
    (idx : Σ p : {q : ℕ × ℕ // q.1 ≤ q.2},
      Fin (Module.finrank ℝ (realFoldedBiharmonicLpSubmodule m p))) :
    realBiharmonicHilbertBasis m idx ∈ realFoldedBiharmonicLpSubmodule m idx.1 := by
  rw [realBiharmonicHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (stdOrthonormalBasis ℝ (realFoldedBiharmonicLpSubmodule m idx.1) idx.2).property

/-- Explicit `(0, 0)` folded mode: constant functions `ℝ ∙ 1`. -/
theorem realFoldedBiharmonicSubmodule_zero_zero (m : ℕ) :
    realFoldedBiharmonicSubmodule m ⟨(0, 0), le_rfl⟩ = Submodule.span ℝ {1} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨P, hP, rfl⟩
    have hdeg : P.totalDegree = 0 := by
      by_cases h0 : P = 0 <;>
        simp [h0, (mem_biharmonicSubmodule_iff.mp hP).1.isHomogeneous.totalDegree]
    refine Submodule.mem_span_singleton.mpr ⟨(P.coeff 0).re, ?_⟩
    rw [totalDegree_eq_zero_iff_eq_C.mp hdeg]; ext ζ; simp [evalComplexConj]
  · rintro _ rfl
    exact ⟨1, mem_biharmonicSubmodule_iff.mpr ⟨isBihomogeneous_C m 1, by simp [complexLaplacian]⟩,
      by ext ζ; simp [evalComplexConj]⟩

theorem finrank_realFoldedBiharmonicSubmodule_zero_zero {m : ℕ} [NeZero m] :
    Module.finrank ℝ (realFoldedBiharmonicSubmodule m ⟨(0, 0), le_rfl⟩) = 1 := by
  simp [finrank_realFoldedBiharmonicSubmodule]

/-- Explicit `(0, 1)` folded mode: real span of coordinate real and imaginary parts. -/
theorem realFoldedBiharmonicSubmodule_zero_one (m : ℕ) :
    realFoldedBiharmonicSubmodule m ⟨(0, 1), Nat.zero_le 1⟩ =
      Submodule.span ℝ
        (Set.range (fun r : Fin m ↦
          (⟨fun ζ ↦ (ζ.val r).re,
            Complex.continuous_re.comp ((EuclideanSpace.proj r).continuous.comp
              continuous_subtypeVal)⟩ : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ))) ∪
         Set.range (fun r : Fin m ↦
          (⟨fun ζ ↦ (ζ.val r).im,
            Complex.continuous_im.comp ((EuclideanSpace.proj r).continuous.comp
              continuous_subtypeVal)⟩ : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨P, hP, rfl⟩
    rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
    obtain ⟨h0, h1⟩ := (mem_biharmonicSubmodule_iff.mp hP).1 s hs
    have h1' : ∑ r : Fin m, s (Sum.inr r) = 1 := h1
    have hex : ∃ r : Fin m, s = Finsupp.single (Sum.inr r) 1 := by
      obtain ⟨r, -, hrpos⟩ : ∃ r ∈ Finset.univ, 0 < s (Sum.inr r) := by
        by_contra h
        have hzero : ∑ r : Fin m, s (Sum.inr r) = 0 := Finset.sum_eq_zero fun r hr ↦ by
          by_contra hne; exact h ⟨r, hr, Nat.pos_of_ne_zero hne⟩
        omega
      refine ⟨r, ?_⟩; ext t; cases t with
      | inl r' => simp [Finset.sum_eq_zero_iff.mp h0 r' (Finset.mem_univ r')]
      | inr r' =>
        by_cases hrr : r' = r
        · subst hrr
          have hle : s (Sum.inr r') ≤ ∑ i : Fin m, s (Sum.inr i) :=
            Finset.single_le_sum (f := fun i ↦ s (Sum.inr i)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ r')
          simp; omega
        · have hle : s (Sum.inr r) + s (Sum.inr r') ≤ ∑ i : Fin m, s (Sum.inr i) :=
            Finset.add_le_sum (f := fun i ↦ s (Sum.inr i)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ r) (Finset.mem_univ r') (Ne.symm hrr)
          simp [hrr]; omega
    rcases hex with ⟨r, rfl⟩
    have hsplit : reComplexSphereEval m (monomial (Finsupp.single (Sum.inr r) 1)
        (P.coeff (Finsupp.single (Sum.inr r) 1))) =
        (P.coeff (Finsupp.single (Sum.inr r) 1)).re • ⟨fun ζ ↦ (ζ.val r).re,
          Complex.continuous_re.comp ((EuclideanSpace.proj r).continuous.comp
            continuous_subtypeVal)⟩ +
        (P.coeff (Finsupp.single (Sum.inr r) 1)).im • ⟨fun ζ ↦ (ζ.val r).im,
          Complex.continuous_im.comp ((EuclideanSpace.proj r).continuous.comp
            continuous_subtypeVal)⟩ := by
      ext ζ; simp only [reComplexSphereEval_apply, add_apply,
        smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
      rw [← C_mul_X_eq_monomial]; simp [Complex.mul_re]
    rw [hsplit]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨r, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨r, rfl⟩)))
  · rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨X (Sum.inr r), mem_biharmonicSubmodule_iff.mpr
        ⟨isBihomogeneous_X_inr r,
          (isBihomogeneous_X_inr r).complexLaplacian_eq_zero_of_left_zero⟩,
        by ext ζ; simp⟩
    · have hbi : IsBihomogeneous 0 1 (C Complex.I * X (Sum.inr r)) := by
        simpa using (isBihomogeneous_C m Complex.I).mul (isBihomogeneous_X_inr r)
      exact ⟨C Complex.I * X (Sum.inr r),
        mem_biharmonicSubmodule_iff.mpr ⟨hbi, hbi.complexLaplacian_eq_zero_of_left_zero⟩,
        by ext ζ; simp [evalComplexConj]⟩

theorem finrank_realFoldedBiharmonicSubmodule_zero_one {m : ℕ} [NeZero m] :
    Module.finrank ℝ (realFoldedBiharmonicSubmodule m ⟨(0, 1), Nat.zero_le 1⟩) = 2 * m := by
  simp [finrank_realFoldedBiharmonicSubmodule]

private lemma basisVec0_mem_sphere {m : ℕ} [NeZero m] :
    (WithLp.toLp 2 (Pi.single (0 : Fin m) (1 : ℂ)) :
      EuclideanSpace ℂ (Fin m)) ∈ sphere (0 : EuclideanSpace ℂ (Fin m)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq,
    Finset.sum_eq_single (0 : Fin m) (fun r _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)]
  simp

/-- Non-vacuity witness in `(0, 2)` mode (`m ≥ 1`): `ζ ↦ ((ζ 0)^2).re` is nonzero in
`ℋ_{0,2}^{ℝ}`. -/
theorem re_sq_coord_zero_mem_realFoldedBiharmonicSubmodule_zero_two {m : ℕ} [NeZero m] :
    (⟨fun ζ ↦ ((ζ.val (0 : Fin m)) ^ 2).re,
      Complex.continuous_re.comp (((EuclideanSpace.proj (0 : Fin m)).continuous.comp
        continuous_subtypeVal).pow 2)⟩ : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)) ∈
      realFoldedBiharmonicSubmodule m ⟨(0, 2), Nat.zero_le 2⟩ ∧
    (⟨fun ζ ↦ ((ζ.val (0 : Fin m)) ^ 2).re,
      Complex.continuous_re.comp (((EuclideanSpace.proj (0 : Fin m)).continuous.comp
        continuous_subtypeVal).pow 2)⟩ : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)) ≠ 0 := by
  have hbi : IsBihomogeneous 0 2 (X (Sum.inr (0 : Fin m)) ^ 2 :
      MvPolynomial (Fin m ⊕ Fin m) ℂ) := by
    simpa [sq] using (isBihomogeneous_X_inr (0 : Fin m)).mul (isBihomogeneous_X_inr (0 : Fin m))
  refine ⟨⟨X (Sum.inr (0 : Fin m)) ^ 2,
    mem_biharmonicSubmodule_iff.mpr ⟨hbi, hbi.complexLaplacian_eq_zero_of_left_zero⟩,
    by
      ext ζ; rw [reComplexSphereEval_apply]; change _ = ((ζ.val (0 : Fin m)) ^ 2).re
      rw [map_pow, evalComplexConj_X_inr, Complex.star_def, ← map_pow, Complex.conj_re]⟩, ?_⟩
  intro h0
  have h1 := congrArg (fun g ↦ g ⟨_, basisVec0_mem_sphere (m := m)⟩) h0
  change (((WithLp.toLp 2 (Pi.single (0 : Fin m) (1 : ℂ)) :
    EuclideanSpace ℂ (Fin m)) (0 : Fin m)) ^ 2).re = 0 at h1
  simp at h1

/-- Negative witness (`m ≥ 1`): constant `1` does not belong to the `(0, 1)` mode. -/
theorem one_notMem_realFoldedBiharmonicSubmodule_zero_one {m : ℕ} [NeZero m] :
    (1 : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)) ∉
      realFoldedBiharmonicSubmodule m ⟨(0, 1), Nat.zero_le 1⟩ := by
  intro h1
  have h0 : (1 : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)) ∈
      realFoldedBiharmonicSubmodule m ⟨(0, 0), le_rfl⟩ := by
    rw [realFoldedBiharmonicSubmodule_zero_zero]; exact Submodule.subset_span rfl
  have horth := orthogonalFamily_realFoldedBiharmonicLpSubmodule m
    (i := ⟨(0, 0), le_rfl⟩) (j := ⟨(0, 1), Nat.zero_le 1⟩) (by decide)
    ⟨ContinuousMap.toLp 2 _ ℝ 1, Submodule.mem_map_of_mem h0⟩
    ⟨ContinuousMap.toLp 2 _ ℝ 1, Submodule.mem_map_of_mem h1⟩
  have hzero : ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere ℝ
      (1 : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)) = 0 := inner_self_eq_zero.mp horth
  have hae : (1 : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℝ)) = 0 :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere (by simpa using hzero)
  have hbot := congrArg (fun g ↦ g ⟨_, basisVec0_mem_sphere (m := m)⟩) hae
  simp at hbot

end RealFoldedBasis

end MvPolynomial
