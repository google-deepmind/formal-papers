module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Algebra.Polynomial.Parity
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.InvariantFactors
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Similarity to Negation and Factorizations into Skew-Symmetric and Symmetric Matrices

Every square matrix over a field is similar to its transpose, and an invertible matrix `M` over a
field of characteristic not `2` is similar to `-M` if and only if all of its invariant factors are
even polynomials, in which case the matrix size is even and `M.charpoly` is even. Explicitly
factoring every even-degree monic even companion matrix as `A * S` with `A` invertible alternating
and `S` symmetric yields Rodman's theorem: an invertible matrix `M` satisfies `M = A * S` for an
invertible alternating matrix `A` and a symmetric matrix `S` if and only if `M` is similar to `-M`.
A `4 × 4` nilpotent witness `J₃(0) ⊕ J₁(0)` over `ℚ` shows that invertibility of `M` cannot be
dropped.

## Main declarations

- `Matrix.invariantFactors_neg`, `Matrix.invariantFactors_transpose`: invariant factors of `-A`
  and `Aᵀ`.
- `Matrix.isConj_companion_transpose`, `Matrix.isConj_transpose`: similarity of every companion
  matrix (over any commutative ring) and every matrix (over any field) to its transpose.
- `Matrix.isConj_neg_iff_isEven_invariantFactors`, `Matrix.even_card_of_isUnit_of_isConj_neg`,
  `Matrix.isEven_charpoly_of_isConj_neg`: characterization of `IsConj A (-A)` for invertible `A`
  when `2 ≠ 0` in terms of even invariant factors, plus even dimension and even characteristic
  polynomial.
- `Matrix.evenCompanionPair`, `Matrix.evenCompanionSkew`, `Matrix.evenCompanionSkew_def`,
  `Matrix.evenCompanionSkew_apply`, `Matrix.evenCompanionSymm`, `Matrix.evenCompanionSymm_def`,
  `Matrix.evenCompanionSymm_apply`, `Matrix.isAlternating_evenCompanionSkew`,
  `Matrix.isUnit_evenCompanionSkew`, `Matrix.isSymm_evenCompanionSymm`,
  `Matrix.evenCompanionSkew_mul_evenCompanionSymm`: explicit alternating-times-symmetric
  factorization of `2 * r × 2 * r` companion matrices of even polynomials with nonzero constant
  term.
- `Matrix.exists_isAlternating_isUnit_isSymm_mul_eq_of_isConj`,
  `Matrix.isConj_neg_of_isAlternating_isUnit_isSymm_mul`,
  `Matrix.exists_isAlternating_isUnit_isSymm_mul_eq_iff_isConj_neg`,
  `Matrix.exists_isAlternating_isUnit_isSymm_mul_eq_companion_two`,
  `Matrix.not_exists_isAlternating_isUnit_isSymm_mul_eq_jordan_three_one`: congruence invariance,
  general necessity, Rodman's theorem for invertible matrices, positive `2 × 2` companion witness,
  and the singular `J₃(0) ⊕ J₁(0)` sharpness counterexample.

## References

* Chung-Ru Lee, *Determination of the Hamiltonian from the Equations of Motion with Illustration
  from Examples*, arXiv:2406.10925 (2024) (source licensed under CC0 1.0).
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### Invariant factors of `-A` and similarity to transpose -/

section InvariantFactorsNeg

private noncomputable def negTwistPoly {K : Type*} [Field K] (p : K[X]) : K[X] :=
  (-1 : K) ^ p.natDegree • p.comp (-Polynomial.X)

private lemma negTwistPoly_coeff {K : Type*} [Field K] (p : K[X]) (k : ℕ) :
    (negTwistPoly p).coeff k = (-1 : K) ^ p.natDegree * ((-1 : K) ^ k * p.coeff k) := by
  simp [negTwistPoly, Polynomial.comp_neg_X_coeff]

private lemma monic_negTwistPoly {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) :
    (negTwistPoly p).Monic ∧ (negTwistPoly p).natDegree = p.natDegree := by
  have hle : (negTwistPoly p).natDegree ≤ p.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    rw [negTwistPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN, mul_zero, mul_zero]
  have htop : (negTwistPoly p).coeff p.natDegree = 1 := by
    rw [negTwistPoly_coeff, hp.coeff_natDegree, mul_one, ← mul_pow, neg_mul, one_mul, neg_neg,
      one_pow]
  have hge : p.natDegree ≤ (negTwistPoly p).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero)
  have hdeg : (negTwistPoly p).natDegree = p.natDegree := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

private lemma negTwistPoly_associated {K : Type*} [Field K] (p : K[X]) :
    Associated (negTwistPoly p) (p.comp (-Polynomial.X)) := by
  have hu : IsUnit (Polynomial.C ((-1 : K) ^ p.natDegree)) :=
    (IsUnit.pow _ isUnit_one.neg).map Polynomial.C
  rw [negTwistPoly, Polynomial.smul_eq_C_mul]
  exact associated_unit_mul_left _ _ hu

private lemma isInvariantFactorChain_map_negTwistPoly {K : Type*} [Field K] {f : List K[X]}
    (hf : PaperLib.Polynomial.IsInvariantFactorChain f) :
    PaperLib.Polynomial.IsInvariantFactorChain (f.map negTwistPoly) := by
  induction f with
  | nil => exact PaperLib.Polynomial.isInvariantFactorChain_nil
  | cons p rest ih =>
    cases rest with
    | nil =>
      rw [List.map_cons, List.map_nil, PaperLib.Polynomial.isInvariantFactorChain_singleton_iff]
      have hp := PaperLib.Polynomial.isInvariantFactorChain_singleton_iff.mp hf
      have hmon := monic_negTwistPoly hp.1
      exact ⟨hmon.1, hmon.2 ▸ hp.2⟩
    | cons q tail =>
      rcases PaperLib.Polynomial.isInvariantFactorChain_cons_cons_iff.mp hf with
        ⟨hpm, hpdeg, hpq, hrest⟩
      rw [List.map_cons, List.map_cons, PaperLib.Polynomial.isInvariantFactorChain_cons_cons_iff]
      have hmon := monic_negTwistPoly hpm
      refine ⟨hmon.1, hmon.2 ▸ hpdeg, ?_, ih hrest⟩
      have hdvd : p.comp (-Polynomial.X) ∣ q.comp (-Polynomial.X) := by
        simpa [Polynomial.compNegXAlgEquiv_apply] using
          map_dvd (Polynomial.compNegXAlgEquiv : K[X] ≃ₐ[K] K[X]).toRingHom hpq
      exact (negTwistPoly_associated p).dvd_iff_dvd_left.mpr
        ((negTwistPoly_associated q).dvd_iff_dvd_right.mpr hdvd)

private lemma aeval_neg_eq_aeval_comp_neg_X {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (φ : Module.End K V) (q : K[X]) :
    Polynomial.aeval (-φ) q = Polynomial.aeval φ (Polynomial.compNegXAlgEquiv q) := by
  have h : (Polynomial.aeval (-φ) : K[X] →ₐ[K] Module.End K V) =
      (Polynomial.aeval φ).comp (Polynomial.compNegXAlgEquiv : K[X] ≃ₐ[K] K[X]).toAlgHom := by
    apply Polynomial.algHom_ext
    simp [Polynomial.compNegXAlgEquiv_apply]
  exact AlgHom.congr_fun h q

private noncomputable def quotNegMap {K : Type*} [Field K] (p : K[X]) :
    (K[X] ⧸ Ideal.span {p}) →+* (K[X] ⧸ Ideal.span {negTwistPoly p}) :=
  Ideal.Quotient.lift (Ideal.span {p})
    ((Ideal.Quotient.mk (Ideal.span {negTwistPoly p})).comp
      (Polynomial.compNegXAlgEquiv : K[X] ≃ₐ[K] K[X]).toRingHom)
    fun r hr ↦ by
      rw [Ideal.mem_span_singleton] at hr
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have h1 : p.comp (-Polynomial.X) ∣ Polynomial.compNegXAlgEquiv r := by
        simpa [Polynomial.compNegXAlgEquiv_apply] using
          map_dvd (Polynomial.compNegXAlgEquiv : K[X] ≃ₐ[K] K[X]).toRingHom hr
      exact (negTwistPoly_associated p).dvd_iff_dvd_left.mpr h1

private noncomputable def quotNegInv {K : Type*} [Field K] (p : K[X]) :
    (K[X] ⧸ Ideal.span {negTwistPoly p}) →+* (K[X] ⧸ Ideal.span {p}) :=
  Ideal.Quotient.lift (Ideal.span {negTwistPoly p})
    ((Ideal.Quotient.mk (Ideal.span {p})).comp
      (Polynomial.compNegXAlgEquiv : K[X] ≃ₐ[K] K[X]).toRingHom)
    fun r hr ↦ by
      rw [Ideal.mem_span_singleton] at hr
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have h1 : p.comp (-Polynomial.X) ∣ r := (negTwistPoly_associated p).dvd_iff_dvd_left.mp hr
      have h2 := map_dvd (Polynomial.compNegXAlgEquiv : K[X] ≃ₐ[K] K[X]).toRingHom h1
      simpa [Polynomial.compNegXAlgEquiv_apply, Polynomial.comp_assoc] using h2

private lemma quotNegInv_quotNegMap {K : Type*} [Field K] (p : K[X])
    (x : K[X] ⧸ Ideal.span {p}) : quotNegInv p (quotNegMap p x) = x := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [quotNegMap, quotNegInv, Polynomial.compNegXAlgEquiv_apply, Polynomial.comp_assoc]

private lemma quotNegMap_quotNegInv {K : Type*} [Field K] (p : K[X])
    (x : K[X] ⧸ Ideal.span {negTwistPoly p}) : quotNegMap p (quotNegInv p x) = x := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [quotNegMap, quotNegInv, Polynomial.compNegXAlgEquiv_apply, Polynomial.comp_assoc]

private lemma quotNegMap_smul {K : Type*} [Field K] (p q : K[X])
    (x : K[X] ⧸ Ideal.span {p}) :
    quotNegMap p ((Polynomial.compNegXAlgEquiv q) • x) = q • quotNegMap p x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change quotNegMap p (Ideal.Quotient.mk _ (Polynomial.compNegXAlgEquiv q * r)) =
    Ideal.Quotient.mk _ (q * Polynomial.compNegXAlgEquiv r)
  rw [quotNegMap, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul]
  simp [Polynomial.compNegXAlgEquiv_apply, Polynomial.comp_assoc]

/-- The invariant factors of `-A` are obtained from those of `A` by substituting `-X` and
re-normalizing each factor to be monic via `(-1 : K) ^ p.natDegree`. -/
theorem invariantFactors_neg {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    PaperLib.Matrix.invariantFactors (-A) =
      (PaperLib.Matrix.invariantFactors A).map fun p ↦
        (-1 : K) ^ p.natDegree • p.comp (-Polynomial.X) := by
  change PaperLib.Matrix.invariantFactors (-A) =
    (PaperLib.Matrix.invariantFactors A).map negTwistPoly
  rw [PaperLib.Matrix.invariantFactors_def, PaperLib.Matrix.invariantFactors_def]
  have hneg : (Matrix.toLin' (-A) : Module.End K (n → K)) = -(Matrix.toLin' A) :=
    map_neg Matrix.toLin' A
  rw [hneg, PaperLib.Module.End.invariantFactors_eq_iff]
  let φ : Module.End K (n → K) := Matrix.toLin' A
  let f := PaperLib.Module.End.invariantFactors φ
  let g := f.map negTwistPoly
  have hdec : PaperLib.Module.End.IsInvariantFactorDecomp φ f :=
    PaperLib.Module.End.isInvariantFactorDecomp_invariantFactors φ
  refine ⟨isInvariantFactorChain_map_negTwistPoly hdec.isInvariantFactorChain, ⟨?_⟩⟩
  let e := hdec.equiv
  have hlen : g.length = f.length := List.length_map negTwistPoly
  let toFun : Module.AEval K (n → K) (-φ) → ∀ i : Fin g.length, K[X] ⧸ Ideal.span {g[i]} :=
    fun v i ↦
      have hi : g[i] = negTwistPoly f[i.cast hlen] := by simp [g, f]
      (Submodule.quotEquivOfEq _ _ (congrArg (fun x : K[X] ↦ Ideal.span {x}) hi)).symm
        (quotNegMap f[i.cast hlen]
          (e (Module.AEval.of K (n → K) φ ((Module.AEval.of K (n → K) (-φ)).symm v))
            (i.cast hlen)))
  let invFun : (∀ i : Fin g.length, K[X] ⧸ Ideal.span {g[i]}) → Module.AEval K (n → K) (-φ) :=
    fun w ↦
      Module.AEval.of K (n → K) (-φ)
        ((Module.AEval.of K (n → K) φ).symm
          (e.symm fun j : Fin f.length ↦
            have hj : g[j.cast hlen.symm] = negTwistPoly f[j] := by simp [g, f]
            quotNegInv f[j]
              ((Submodule.quotEquivOfEq _ _ (congrArg (fun x : K[X] ↦ Ideal.span {x}) hj))
                (w (j.cast hlen.symm)))))
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun v₁ v₂ ↦ by ext i; simp only [toFun, map_add, Pi.add_apply]
      map_smul' := fun q v ↦ by
        ext i
        simp only [toFun, RingHom.id_apply, Pi.smul_apply]
        have hsmul :
            Module.AEval.of K (n → K) φ ((Module.AEval.of K (n → K) (-φ)).symm (q • v)) =
              (Polynomial.compNegXAlgEquiv q) •
                Module.AEval.of K (n → K) φ ((Module.AEval.of K (n → K) (-φ)).symm v) := by
          obtain ⟨x, rfl⟩ := (Module.AEval.of K (n → K) (-φ)).surjective v
          rw [← Module.AEval.of_aeval_smul (-φ) q x, LinearEquiv.symm_apply_apply,
            LinearEquiv.symm_apply_apply, aeval_neg_eq_aeval_comp_neg_X,
            Module.AEval.of_aeval_smul]
        rw [hsmul, map_smul, Pi.smul_apply, quotNegMap_smul, map_smul]
      left_inv := fun v ↦ by
        obtain ⟨x, rfl⟩ := (Module.AEval.of K (n → K) (-φ)).surjective v
        simp only [toFun, invFun, LinearEquiv.symm_apply_apply]
        congr 1
        refine (Module.AEval.of K (n → K) φ).symm_apply_eq.mpr (e.injective ?_)
        rw [e.apply_symm_apply]
        ext j
        simp [quotNegInv_quotNegMap]
      right_inv := fun w ↦ by
        ext i
        simp only [toFun, invFun, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
          e.apply_symm_apply]
        simp [quotNegMap_quotNegInv] }

end InvariantFactorsNeg

section CompanionTranspose

private def hankelSeq {R : Type*} [Ring R] (n : ℕ) (p : R[X]) : ℕ → R
  | k =>
    if k < n then 0
    else if k = n then 1
    else -∑ m : Fin (n + 1), p.coeff m.val * hankelSeq n p (k - (n + 1) + m.val)
termination_by k => k
decreasing_by omega

private lemma hankelSeq_of_lt {R : Type*} [Ring R] (n : ℕ) (p : R[X]) {k : ℕ} (hk : k < n) :
    hankelSeq n p k = 0 := by
  rw [hankelSeq, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

private lemma hankelSeq_self {R : Type*} [Ring R] (n : ℕ) (p : R[X]) :
    hankelSeq n p n = 1 := by
  rw [hankelSeq, ite_eq_right_iff.mpr fun h ↦ absurd rfl (ne_of_lt h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma hankelSeq_add {R : Type*} [Ring R] (n : ℕ) (p : R[X]) (m : ℕ) :
    hankelSeq n p (m + (n + 1)) =
      -∑ r : Fin (n + 1), p.coeff r.val * hankelSeq n p (m + r.val) := by
  rw [hankelSeq, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  simp

private def hankelMatrix {R : Type*} [Ring R] (n : ℕ) (p : R[X]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ hankelSeq n p (i.val + j.val)

private lemma hankelMatrix_transpose {R : Type*} [Ring R] (n : ℕ) (p : R[X]) :
    (hankelMatrix n p)ᵀ = hankelMatrix n p := by
  ext i j; simp [hankelMatrix, add_comm]

private lemma hankelMatrix_mul_companion_apply {R : Type*} [CommRing R] (n : ℕ) (p : R[X])
    (i j : Fin (n + 1)) :
    (hankelMatrix n p * PaperLib.Matrix.companion (n + 1) p) i j =
      hankelSeq n p (i.val + j.val + 1) := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val + 1 < n + 1
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · simp [hankelMatrix, PaperLib.Matrix.companion_apply, hj, add_assoc]
    · intro k _ hk
      have hne : k.val ≠ j.val + 1 := fun he ↦ hk (Fin.ext he)
      simp [PaperLib.Matrix.companion_apply, hj, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hjn : j.val = n := by omega
    have hsum :
        (∑ k : Fin (n + 1), hankelMatrix n p i k * PaperLib.Matrix.companion (n + 1) p k j) =
          -∑ k : Fin (n + 1), p.coeff k.val * hankelSeq n p (i.val + k.val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [hankelMatrix, PaperLib.Matrix.companion_apply, hj, mul_comm]
    rw [hsum, hjn, add_assoc i.val n 1, ← hankelSeq_add]

private lemma hankelMatrix_mul_companion {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) :
    hankelMatrix n p * PaperLib.Matrix.companion (n + 1) p =
      (PaperLib.Matrix.companion (n + 1) p)ᵀ * hankelMatrix n p := by
  ext i j
  have ht :
      (hankelMatrix n p * PaperLib.Matrix.companion (n + 1) p)ᵀ =
        (PaperLib.Matrix.companion (n + 1) p)ᵀ * hankelMatrix n p := by
    rw [Matrix.transpose_mul, hankelMatrix_transpose]
  rw [← ht, Matrix.transpose_apply, hankelMatrix_mul_companion_apply,
    hankelMatrix_mul_companion_apply, add_comm j.val i.val]

private lemma isUnit_hankelMatrix {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) :
    IsUnit (hankelMatrix n p) := by
  let σ : Equiv.Perm (Fin (n + 1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (hankelMatrix n p).submatrix id σ
  have hlow : T.IsLowerTriangular := fun i j hij ↦ by
    change hankelSeq n p (i.val + (Fin.rev j).val) = 0
    have hlt : i.val + (Fin.rev j).val < n := by
      have : i.val < j.val := hij
      simp only [Fin.val_rev]; omega
    exact hankelSeq_of_lt n p hlt
  have hdiag : ∀ i : Fin (n + 1), T i i = 1 := fun i ↦ by
    change hankelSeq n p (i.val + (Fin.rev i).val) = 1
    simp only [Fin.val_rev]
    rw [show i.val + (n + 1 - (i.val + 1)) = n by omega, hankelSeq_self]
  have hdetT : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T hlow]; simp [hdiag]
  have hmul : ((Equiv.Perm.sign σ : ℤ) : R) * (hankelMatrix n p).det = 1 := by
    rw [← Matrix.det_permute' σ (hankelMatrix n p), hdetT]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one_right _ hmul)

/-- Every Frobenius companion matrix over a commutative ring is conjugate to its transpose. -/
theorem isConj_companion_transpose {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    IsConj (PaperLib.Matrix.companion d p) (PaperLib.Matrix.companion d p)ᵀ := by
  cases d with
  | zero =>
    exact Subsingleton.elim (PaperLib.Matrix.companion 0 p)ᵀ
      (PaperLib.Matrix.companion 0 p) ▸ IsConj.refl _
  | succ n =>
    exact ⟨(isUnit_hankelMatrix n p).unit, hankelMatrix_mul_companion n p⟩

private lemma isConj_transpose_of_isConj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A B : Matrix n n R} (h : IsConj A B) : IsConj Aᵀ Bᵀ := by
  rcases h with ⟨u, hu⟩
  let v : (Matrix n n R)ˣ :=
    { val := ((u⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ
      inv := (u : Matrix n n R)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  refine ⟨v, ?_⟩
  have ht := congrArg Matrix.transpose hu.eq
  simp only [Matrix.transpose_mul] at ht
  calc
    (v : Matrix n n R) * Aᵀ =
        ((u⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ * (Aᵀ * (u : Matrix n n R)ᵀ) *
          ((u⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ := by
      simp [v, Matrix.mul_assoc, ← Matrix.transpose_mul]
    _ = ((u⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ * ((u : Matrix n n R)ᵀ * Bᵀ) *
          ((u⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ := by rw [ht]
    _ = Bᵀ * (v : Matrix n n R) := by simp [v, ← Matrix.transpose_mul]

/-- Every square matrix over a field is conjugate (`IsConj`) to its transpose. -/
theorem isConj_transpose {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) : IsConj A Aᵀ := by
  obtain ⟨e, hconj⟩ :=
    PaperLib.Matrix.exists_equiv_isConj_reindex_blockDiagonal'_companion_invariantFactors A
  let f := PaperLib.Matrix.invariantFactors A
  let B := Matrix.blockDiagonal' fun i : Fin f.length ↦
    PaperLib.Matrix.companion f[i].natDegree f[i]
  have hblocks : IsConj B Bᵀ := by
    have hcomp : ∀ i : Fin f.length,
        IsConj (PaperLib.Matrix.companion f[i].natDegree f[i])
          (PaperLib.Matrix.companion f[i].natDegree f[i])ᵀ :=
      fun i ↦ isConj_companion_transpose f[i].natDegree f[i]
    choose u hu using hcomp
    let U : Matrix (Σ i : Fin f.length, Fin f[i].natDegree)
        (Σ i : Fin f.length, Fin f[i].natDegree) K :=
      Matrix.blockDiagonal' fun i ↦ ((u i : (Matrix (Fin f[i].natDegree)
        (Fin f[i].natDegree) K)ˣ) : Matrix _ _ K)
    let V : Matrix (Σ i : Fin f.length, Fin f[i].natDegree)
        (Σ i : Fin f.length, Fin f[i].natDegree) K :=
      Matrix.blockDiagonal' fun i ↦ (((u i)⁻¹ : (Matrix (Fin f[i].natDegree)
        (Fin f[i].natDegree) K)ˣ) : Matrix _ _ K)
    let Uunit : (Matrix (Σ i : Fin f.length, Fin f[i].natDegree)
        (Σ i : Fin f.length, Fin f[i].natDegree) K)ˣ :=
      { val := U, inv := V
        val_inv := by
          rw [← Matrix.blockDiagonal'_mul]
          simp only [Units.mul_inv]
          exact Matrix.blockDiagonal'_one
        inv_val := by
          rw [← Matrix.blockDiagonal'_mul]
          simp only [Units.inv_mul]
          exact Matrix.blockDiagonal'_one }
    refine ⟨Uunit, ?_⟩
    change U * B = Bᵀ * U
    have hBt : Bᵀ = Matrix.blockDiagonal' fun i : Fin f.length ↦
        (PaperLib.Matrix.companion f[i].natDegree f[i])ᵀ := Matrix.blockDiagonal'_transpose _
    rw [hBt, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; exact (hu i).eq
  have hreind : IsConj (B.reindex e.symm e.symm) (B.reindex e.symm e.symm)ᵀ := by
    have htr : (B.reindex e.symm e.symm)ᵀ = Bᵀ.reindex e.symm e.symm := rfl
    rw [htr]
    exact (Matrix.reindexRingEquiv K e.symm).toMonoidHom.map_isConj hblocks
  exact hconj.trans (hreind.trans (isConj_transpose_of_isConj hconj).symm)

/-- A square matrix over a field has the same invariant factors as its transpose. -/
theorem invariantFactors_transpose {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    PaperLib.Matrix.invariantFactors Aᵀ = PaperLib.Matrix.invariantFactors A :=
  (PaperLib.Matrix.isConj_iff_invariantFactors_eq.mp (isConj_transpose A)).symm

end CompanionTranspose

/-! ### Conjugacy to `-A` and parity of invariant factors -/

section ConjNegParity

private lemma coeff_zero_ne_zero_of_isUnit {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} (hA : IsUnit A) : A.charpoly.coeff 0 ≠ 0 := by
  have hdet : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hA |>.ne_zero
  have hev : A.charpoly.coeff 0 = (-1 : K) ^ Fintype.card n * A.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
      Matrix.det_neg]
  rw [hev]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet

private lemma list_eq_map_iff {α : Type*} (l : List α) (f : α → α) :
    l = l.map f ↔ ∀ x ∈ l, f x = x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa [List.getElem?_eq_getElem hi] using (congrArg (fun m ↦ m[i]?) h).symm
  · conv_lhs => rw [← List.map_id l]
    exact List.map_congr_left fun x hx ↦ (h x hx).symm

private lemma even_natDegree_of_monic_of_isEven {R : Type*} [Ring R] [Nontrivial R] {p : R[X]}
    (hm : p.Monic) (he : p.IsEven) : Even p.natDegree := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h0 : p.coeff p.natDegree = 0 := he p.natDegree hodd
  rw [hm.coeff_natDegree] at h0
  exact one_ne_zero h0

/-- Over a field of characteristic not `2`, an invertible matrix `A` is conjugate to `-A` if and
only if every invariant factor of `A` is an even polynomial. -/
theorem isConj_neg_iff_isEven_invariantFactors {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (h2 : (2 : K) ≠ 0) {A : Matrix n n K} (hA : IsUnit A) :
    IsConj A (-A) ↔ ∀ p ∈ PaperLib.Matrix.invariantFactors A, p.IsEven := by
  rw [PaperLib.Matrix.isConj_iff_invariantFactors_eq, invariantFactors_neg, list_eq_map_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hp_eq := h p hp
    have hdvd : p ∣ A.charpoly := by
      rw [← PaperLib.Matrix.prod_invariantFactors_eq_charpoly A]; exact List.dvd_prod hp
    have hc0 : p.coeff 0 ≠ 0 := fun hp0 ↦ by
      have hchar0 : A.charpoly.eval 0 = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by rwa [← Polynomial.coeff_zero_eq_eval_zero])
      rw [← Polynomial.coeff_zero_eq_eval_zero] at hchar0
      exact coeff_zero_ne_zero_of_isUnit hA hchar0
    have hcoeff0 := congrArg (fun q : K[X] ↦ q.coeff 0) hp_eq
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.comp_neg_X_coeff,
      pow_zero, one_mul] at hcoeff0
    have hpow : (-1 : K) ^ p.natDegree = 1 := mul_right_cancel₀ hc0 (by simpa using hcoeff0)
    have hcomp : p.comp (-Polynomial.X) = p := by simpa [hpow] using hp_eq
    rw [Polynomial.isEven_iff]
    intro k hk
    have hck := congrArg (fun q : K[X] ↦ q.coeff k) hcomp
    rw [Polynomial.comp_neg_X_coeff, hk.neg_one_pow, neg_one_mul] at hck
    have hmul : (2 : K) * p.coeff k = 0 := by
      calc (2 : K) * p.coeff k = p.coeff k - (-p.coeff k) := by ring
        _ = 0 := sub_eq_zero.mpr hck.symm
    exact (mul_eq_zero.mp hmul).resolve_left h2
  · have hmon : p.Monic := (PaperLib.Matrix.isInvariantFactorChain_invariantFactors A).monic hp
    have heven : Even p.natDegree := even_natDegree_of_monic_of_isEven hmon (h p hp)
    rw [heven.neg_one_pow, one_smul, (h p hp).comp_neg_X]

/-- If an invertible matrix `A : Matrix n n K` over a field with `2 ≠ 0` is conjugate to `-A`,
then `Fintype.card n` is even. -/
theorem even_card_of_isUnit_of_isConj_neg {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (h2 : (2 : K) ≠ 0) {A : Matrix n n K} (hA : IsUnit A) (hconj : IsConj A (-A)) :
    Even (Fintype.card n) := by
  have hev := (isConj_neg_iff_isEven_invariantFactors h2 hA).mp hconj
  rw [← PaperLib.Matrix.sum_natDegree_invariantFactors_eq_card A]
  have hlist : ∀ l : List K[X],
      (∀ p ∈ l, p.Monic ∧ p.IsEven) → Even (l.map Polynomial.natDegree).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hl p List.mem_cons_self
      exact (even_natDegree_of_monic_of_isEven hp.1 hp.2).add
        (ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
  exact hlist (PaperLib.Matrix.invariantFactors A) fun p hp ↦
    ⟨(PaperLib.Matrix.isInvariantFactorChain_invariantFactors A).monic hp, hev p hp⟩

/-- If an invertible matrix `A : Matrix n n K` over a field with `2 ≠ 0` is conjugate to `-A`,
then `A.charpoly` is an even polynomial. -/
theorem isEven_charpoly_of_isConj_neg {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (h2 : (2 : K) ≠ 0) {A : Matrix n n K} (hA : IsUnit A) (hconj : IsConj A (-A)) :
    A.charpoly.IsEven := by
  have hev := (isConj_neg_iff_isEven_invariantFactors h2 hA).mp hconj
  rw [← PaperLib.Matrix.prod_invariantFactors_eq_charpoly A]
  have hprod : ∀ l : List K[X], (∀ p ∈ l, p.IsEven) → l.prod.IsEven := by
    intro l hl
    induction l with
    | nil => exact Polynomial.isEven_one
    | cons p rest ih =>
      rw [List.prod_cons]
      exact (hl p List.mem_cons_self).mul (ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq))
  exact hprod (PaperLib.Matrix.invariantFactors A) hev

end ConjNegParity

/-! ### Explicit factorization of even-degree even companion matrices -/

section EvenCompanion

/-- Mutual recurrence producing the `(bₘ, yₘ)` diagonal/anti-diagonal coefficients used in
`Matrix.evenCompanionSkew` and `Matrix.evenCompanionSymm`. -/
noncomputable def evenCompanionPair {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) : ℕ → K × K
  | 0 =>
    let b0 : K := -p.coeff 0
    (b0, ((IsUnit.mk0 b0 (neg_ne_zero.mpr hp0)).unit⁻¹ : Kˣ))
  | m + 1 =>
    let b0 : K := (evenCompanionPair r p hp0 0).1
    let y0 : K := (evenCompanionPair r p hp0 0).2
    let prefixSum : K :=
      ∑ l : Fin m, (evenCompanionPair r p hp0 (l.val + 1)).1 *
        (evenCompanionPair r p hp0 (m - l.val)).2
    let bNext : K := b0 * (p.coeff (2 * r - 2 * (m + 1)) - prefixSum)
    (bNext, y0 * (bNext * y0 + prefixSum))
termination_by m => m
decreasing_by all_goals omega

private noncomputable def evenB {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0)
    (m : ℕ) : K :=
  (evenCompanionPair r p hp0 m).1

private noncomputable def evenY {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0)
    (m : ℕ) : K :=
  (evenCompanionPair r p hp0 m).2

private noncomputable def evenBSigned {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (s : ℕ) : K :=
  if s = 0 then -evenB r p hp0 0 else evenB r p hp0 s

private lemma evenB_zero {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0) :
    evenB r p hp0 0 = -p.coeff 0 := by simp [evenB, evenCompanionPair]

private lemma evenY_zero {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0) :
    evenY r p hp0 0 = (-p.coeff 0)⁻¹ := by simp [evenY, evenCompanionPair]

private lemma evenY_zero_ne_zero {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0) :
    evenY r p hp0 0 ≠ 0 := by rw [evenY_zero]; exact inv_ne_zero (neg_ne_zero.mpr hp0)

private lemma evenB_zero_mul_evenY_zero {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) : evenB r p hp0 0 * evenY r p hp0 0 = 1 := by
  rw [evenB_zero, evenY_zero, mul_inv_cancel₀ (neg_ne_zero.mpr hp0)]

private lemma sum_fin_eq_sum_Ico {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (m : ℕ) :
    (∑ l : Fin m, evenB r p hp0 (l.val + 1) * evenY r p hp0 (m - l.val)) =
      ∑ l ∈ Finset.Ico 1 (m + 1), evenB r p hp0 l * evenY r p hp0 (m + 1 - l) := by
  refine Finset.sum_nbij (fun l : Fin m ↦ l.val + 1)
    (fun l _ ↦ Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.add_lt_add_right l.isLt 1⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun l hl ↦ let ⟨_, _⟩ := Finset.mem_Ico.mp hl
      ⟨⟨l - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    fun l _ ↦ by rw [show m + 1 - (l.val + 1) = m - l.val by omega]

private lemma evenB_succ {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0) (m : ℕ) :
    evenB r p hp0 (m + 1) = evenB r p hp0 0 * (p.coeff (2 * r - 2 * (m + 1)) -
      ∑ l ∈ Finset.Ico 1 (m + 1), evenB r p hp0 l * evenY r p hp0 (m + 1 - l)) := by
  rw [evenB, evenCompanionPair]
  dsimp only
  change evenB r p hp0 0 * (p.coeff (2 * r - 2 * (m + 1)) -
    ∑ l : Fin m, evenB r p hp0 (l.val + 1) * evenY r p hp0 (m - l.val)) = _
  rw [sum_fin_eq_sum_Ico]

private lemma evenY_succ {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0) (m : ℕ) :
    evenY r p hp0 (m + 1) = evenY r p hp0 0 *
      ∑ l ∈ Finset.Icc 1 (m + 1), evenB r p hp0 l * evenY r p hp0 (m + 1 - l) := by
  have hsplit : (∑ l ∈ Finset.Icc 1 (m + 1), evenB r p hp0 l * evenY r p hp0 (m + 1 - l)) =
      evenB r p hp0 (m + 1) * evenY r p hp0 0 +
        ∑ l ∈ Finset.Ico 1 (m + 1), evenB r p hp0 l * evenY r p hp0 (m + 1 - l) := by
    rw [← Finset.Ico_succ_right_eq_Icc 1 (m + 1)]
    change (∑ l ∈ Finset.Ico 1 ((m + 1) + 1), evenB r p hp0 l * evenY r p hp0 (m + 1 - l)) = _
    rw [Finset.sum_Ico_succ_top (Nat.succ_pos m), Nat.sub_self, add_comm]
  rw [hsplit, ← sum_fin_eq_sum_Ico, evenY, evenB, evenCompanionPair]
  rfl

private lemma sum_Icc_evenB_mul_evenY {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (∑ l ∈ Finset.Icc 1 m, evenB r p hp0 l * evenY r p hp0 (m - l)) =
      p.coeff (2 * r - 2 * m) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨k, rfl⟩
  rw [← Finset.Ico_succ_right_eq_Icc 1 (k + 1)]
  change (∑ l ∈ Finset.Ico 1 ((k + 1) + 1), evenB r p hp0 l * evenY r p hp0 (k + 1 - l)) = _
  rw [Finset.sum_Ico_succ_top (Nat.succ_pos k), Nat.sub_self, add_comm, evenB_succ]
  set S := ∑ l ∈ Finset.Ico 1 (k + 1), evenB r p hp0 l * evenY r p hp0 (k + 1 - l)
  calc
    evenB r p hp0 0 * (p.coeff (2 * r - 2 * (k + 1)) - S) * evenY r p hp0 0 + S
      = (evenB r p hp0 0 * evenY r p hp0 0) * (p.coeff (2 * r - 2 * (k + 1)) - S) + S := by ring
    _ = p.coeff (2 * r - 2 * (k + 1)) := by rw [evenB_zero_mul_evenY_zero, one_mul, sub_add_cancel]

private lemma sum_range_evenBSigned_mul_evenY {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (m : ℕ) :
    (∑ l ∈ Finset.range (m + 1), evenBSigned r p hp0 l * evenY r p hp0 (m - l)) =
      if m = 0 then -1 else 0 := by
  cases m with
  | zero => simp [evenBSigned, evenB_zero_mul_evenY_zero]
  | succ k =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    have h0 : evenBSigned r p hp0 0 * evenY r p hp0 (k + 1 - 0) =
        -(evenB r p hp0 0 * evenY r p hp0 (k + 1)) := by simp [evenBSigned]
    have h1 : (∑ l ∈ Finset.Ico 1 (k + 1 + 1), evenBSigned r p hp0 l * evenY r p hp0 (k + 1 - l)) =
        ∑ l ∈ Finset.Icc 1 (k + 1), evenB r p hp0 l * evenY r p hp0 (k + 1 - l) := by
      change (∑ l ∈ Finset.Ico 1 (Order.succ (k + 1)),
        evenBSigned r p hp0 l * evenY r p hp0 (k + 1 - l)) = _
      rw [Finset.Ico_succ_right_eq_Icc]
      exact Finset.sum_congr rfl fun l hl ↦ by
        simp [evenBSigned, Nat.ne_of_gt (Finset.mem_Icc.mp hl).1]
    rw [h0, h1, evenY_succ]
    set T := ∑ l ∈ Finset.Icc 1 (k + 1), evenB r p hp0 l * evenY r p hp0 (k + 1 - l)
    calc -(evenB r p hp0 0 * (evenY r p hp0 0 * T)) + T
        = -(evenB r p hp0 0 * evenY r p hp0 0) * T + T := by ring
      _ = 0 := by rw [evenB_zero_mul_evenY_zero, neg_one_mul, neg_add_cancel]

private noncomputable def evenSkewEntry {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (i j : ℕ) : K :=
  if i < 2 ∧ j < 2 then
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  else if 2 ≤ i ∧ 2 ≤ j then
    let i' := i - 2; let j' := j - 2
    if (i' + j') % 2 = 1 ∧ i' + j' ≤ 2 * r - 3 then
      (-1 : K) ^ (i' + 1) * evenY r p hp0 (r - 2 - (i' + j' - 1) / 2)
    else 0
  else 0

/-- Constructive invertible alternating factor `A` in `A * S = companion (2 * r) p` for an
even-degree monic even polynomial `p` with `p.coeff 0 ≠ 0`. -/
noncomputable def evenCompanionSkew {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) : Matrix (Fin (2 * r)) (Fin (2 * r)) K :=
  Matrix.of fun i j ↦ evenSkewEntry r p hp0 i.val j.val

private lemma evenCompanionSkew_entry {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (i j : Fin (2 * r)) :
    evenCompanionSkew r p hp0 i j = evenSkewEntry r p hp0 i.val j.val := rfl

/-- Definitional expansion of `Matrix.evenCompanionSkew`. -/
theorem evenCompanionSkew_def {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0) :
    evenCompanionSkew r p hp0 = Matrix.of fun i j ↦
      if i.val < 2 ∧ j.val < 2 then
        if i.val = 0 ∧ j.val = 1 then -1 else if i.val = 1 ∧ j.val = 0 then 1 else 0
      else if 2 ≤ i.val ∧ 2 ≤ j.val then
        let i' := i.val - 2; let j' := j.val - 2
        if (i' + j') % 2 = 1 ∧ i' + j' ≤ 2 * r - 3 then
          (-1 : K) ^ (i' + 1) * (evenCompanionPair r p hp0 (r - 2 - (i' + j' - 1) / 2)).2
        else 0
      else 0 := by rfl

/-- Entrywise evaluation of `Matrix.evenCompanionSkew`. -/
@[simp, grind =]
theorem evenCompanionSkew_apply {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0)
    (i j : Fin (2 * r)) :
    evenCompanionSkew r p hp0 i j =
      if i.val < 2 ∧ j.val < 2 then
        if i.val = 0 ∧ j.val = 1 then -1 else if i.val = 1 ∧ j.val = 0 then 1 else 0
      else if 2 ≤ i.val ∧ 2 ≤ j.val then
        if (i.val - 2 + (j.val - 2)) % 2 = 1 ∧ i.val - 2 + (j.val - 2) ≤ 2 * r - 3 then
          (-1 : K) ^ (i.val - 2 + 1) *
            (evenCompanionPair r p hp0 (r - 2 - (i.val - 2 + (j.val - 2) - 1) / 2)).2
        else 0
      else 0 := by rfl

private lemma evenSkewEntry_add_two {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (i' j' : ℕ) :
    evenSkewEntry r p hp0 (i' + 2) (j' + 2) =
      if (i' + j') % 2 = 1 ∧ i' + j' ≤ 2 * r - 3 then
        (-1 : K) ^ (i' + 1) * evenY r p hp0 (r - 2 - (i' + j' - 1) / 2)
      else 0 := by
  rw [evenSkewEntry, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  simp only [Nat.add_sub_cancel]

private noncomputable def evenSymmEntry {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (i j : ℕ) : K :=
  if i = 0 ∧ j = 0 then 1
  else if 1 ≤ i ∧ 1 ≤ j then
    let i' := i - 1; let j' := j - 1
    if 2 * (r - 1) ≤ i' + j' ∧ (i' + j') % 2 = 0 then
      (-1 : K) ^ i' * evenBSigned r p hp0 ((i' + j' - 2 * (r - 1)) / 2)
    else 0
  else 0

private lemma evenSymmEntry_add_one {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (i' j' : ℕ) :
    evenSymmEntry r p hp0 (i' + 1) (j' + 1) =
      if 2 * (r - 1) ≤ i' + j' ∧ (i' + j') % 2 = 0 then
        (-1 : K) ^ i' * evenBSigned r p hp0 ((i' + j' - 2 * (r - 1)) / 2)
      else 0 := by
  rw [evenSymmEntry, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  simp only [Nat.add_sub_cancel]

/-- Constructive symmetric factor `S` in `A * S = companion (2 * r) p` for an even-degree monic
even polynomial `p` with `p.coeff 0 ≠ 0`. -/
noncomputable def evenCompanionSymm {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) : Matrix (Fin (2 * r)) (Fin (2 * r)) K :=
  Matrix.of fun i j ↦ evenSymmEntry r p hp0 i.val j.val

private lemma evenCompanionSymm_entry {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (i j : Fin (2 * r)) :
    evenCompanionSymm r p hp0 i j = evenSymmEntry r p hp0 i.val j.val := rfl

/-- Definitional expansion of `Matrix.evenCompanionSymm`. -/
theorem evenCompanionSymm_def {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0) :
    evenCompanionSymm r p hp0 = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then 1
      else if 1 ≤ i.val ∧ 1 ≤ j.val then
        let i' := i.val - 1; let j' := j.val - 1
        if 2 * (r - 1) ≤ i' + j' ∧ (i' + j') % 2 = 0 then
          (-1 : K) ^ i' *
            (if (i' + j' - 2 * (r - 1)) / 2 = 0 then -(evenCompanionPair r p hp0 0).1
            else (evenCompanionPair r p hp0 ((i' + j' - 2 * (r - 1)) / 2)).1)
        else 0
      else 0 := by rfl

/-- Entrywise evaluation of `Matrix.evenCompanionSymm`. -/
@[simp, grind =]
theorem evenCompanionSymm_apply {K : Type*} [Field K] (r : ℕ) (p : K[X]) (hp0 : p.coeff 0 ≠ 0)
    (i j : Fin (2 * r)) :
    evenCompanionSymm r p hp0 i j =
      if i.val = 0 ∧ j.val = 0 then 1
      else if 1 ≤ i.val ∧ 1 ≤ j.val then
        if 2 * (r - 1) ≤ i.val - 1 + (j.val - 1) ∧ (i.val - 1 + (j.val - 1)) % 2 = 0 then
          (-1 : K) ^ (i.val - 1) *
            (if (i.val - 1 + (j.val - 1) - 2 * (r - 1)) / 2 = 0 then
              -(evenCompanionPair r p hp0 0).1
            else (evenCompanionPair r p hp0 ((i.val - 1 + (j.val - 1) - 2 * (r - 1)) / 2)).1)
        else 0
      else 0 := by rfl

private lemma evenSkewEntry_of_lt_two {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    evenSkewEntry r p hp0 i j =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [evenSkewEntry, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi, hj⟩ h)]

private lemma evenSkewEntry_eq_zero_of_cross {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) {i j : ℕ} (h : (i < 2 ∧ 2 ≤ j) ∨ (2 ≤ i ∧ j < 2)) :
    evenSkewEntry r p hp0 i j = 0 := by
  rw [evenSkewEntry, ite_eq_right_iff.mpr (fun _ ↦ by omega),
    ite_eq_right_iff.mpr (fun _ ↦ by omega)]

/-- `Matrix.evenCompanionSkew r p hp0` is alternating over every field `K`. -/
theorem isAlternating_evenCompanionSkew {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) : (evenCompanionSkew r p hp0).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, evenCompanionSkew_entry, evenCompanionSkew_entry]
    by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
    · rw [evenSkewEntry_of_lt_two r p hp0 hj hi, evenSkewEntry_of_lt_two r p hp0 hi hj]
      interval_cases i.val <;> interval_cases j.val <;> simp
    · rw [evenSkewEntry_eq_zero_of_cross r p hp0 (Or.inr ⟨by omega, hi⟩),
        evenSkewEntry_eq_zero_of_cross r p hp0 (Or.inl ⟨hi, by omega⟩), neg_zero]
    · rw [evenSkewEntry_eq_zero_of_cross r p hp0 (Or.inl ⟨hj, by omega⟩),
        evenSkewEntry_eq_zero_of_cross r p hp0 (Or.inr ⟨by omega, hj⟩), neg_zero]
    · rw [show j.val = (j.val - 2) + 2 by omega, show i.val = (i.val - 2) + 2 by omega,
        evenSkewEntry_add_two, evenSkewEntry_add_two, add_comm (j.val - 2) (i.val - 2)]
      split_ifs with h
      · have hodd : (i.val - 2 + (j.val - 2)) % 2 = 1 := h.1
        have hpow : (-1 : K) ^ (j.val - 2 + 1) = -(-1 : K) ^ (i.val - 2 + 1) := by
          by_cases ha : (i.val - 2) % 2 = 0
          · rw [(Nat.even_iff.mpr ha).add_one.neg_one_pow,
              (Nat.odd_iff.mpr (by omega : (j.val - 2) % 2 = 1)).add_one.neg_one_pow]
            ring
          · rw [(Nat.odd_iff.mpr (by omega : (i.val - 2) % 2 = 1)).add_one.neg_one_pow,
              (Nat.even_iff.mpr (by omega : (j.val - 2) % 2 = 0)).add_one.neg_one_pow]
        rw [hpow]; ring
      · rw [neg_zero]
  · rw [evenCompanionSkew_entry]
    by_cases hi : i.val < 2
    · rw [evenSkewEntry_of_lt_two r p hp0 hi hi]; interval_cases i.val <;> simp
    · rw [show i.val = (i.val - 2) + 2 by omega, evenSkewEntry_add_two]
      exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- `Matrix.evenCompanionSkew r p hp0` is invertible over every field `K`. -/
theorem isUnit_evenCompanionSkew {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) : IsUnit (evenCompanionSkew r p hp0) := by
  cases r with
  | zero =>
    have h1 : evenCompanionSkew 0 p hp0 = 1 := by
      ext i; exact Fin.elim0 (i.cast (by omega))
    rw [h1]; exact isUnit_one
  | succ r' =>
    have hinj : ∀ v : Fin (2 * (r' + 1)) → K,
        evenCompanionSkew (r' + 1) p hp0 *ᵥ v = 0 → v = 0 := by
      intro v hv
      let i0 : Fin (2 * (r' + 1)) := ⟨0, by omega⟩
      let i1 : Fin (2 * (r' + 1)) := ⟨1, by omega⟩
      have hi0v : i0.val = 0 := rfl
      have hi1v : i1.val = 1 := rfl
      have hv0 : v i0 = 0 := by
        have h1 := congrFun hv i1
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i0] at h1
        · rw [evenCompanionSkew_entry, evenSkewEntry_of_lt_two _ _ _ (by rw [hi1v]; omega)
            (by rw [hi0v]; omega), hi0v, hi1v] at h1
          simpa using h1
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          have hzero : evenCompanionSkew (r' + 1) p hp0 i1 j = 0 := by
            rw [evenCompanionSkew_entry]
            by_cases hj2 : j.val < 2
            · rw [evenSkewEntry_of_lt_two _ _ _ (by rw [hi1v]; omega) hj2, hi1v]
              simp [hj0]
            · exact evenSkewEntry_eq_zero_of_cross _ _ _ (Or.inl ⟨by rw [hi1v]; omega, by omega⟩)
          rw [hzero, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hv1 : v i1 = 0 := by
        have h0 := congrFun hv i0
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i1] at h0
        · rw [evenCompanionSkew_entry, evenSkewEntry_of_lt_two _ _ _ (by rw [hi0v]; omega)
            (by rw [hi1v]; omega), hi0v, hi1v] at h0
          simpa using h0
        · intro j _ hj
          have hj1 : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
          have hzero : evenCompanionSkew (r' + 1) p hp0 i0 j = 0 := by
            rw [evenCompanionSkew_entry]
            by_cases hj2 : j.val < 2
            · rw [evenSkewEntry_of_lt_two _ _ _ (by rw [hi0v]; omega) hj2, hi0v]
              simp [hj1]
            · exact evenSkewEntry_eq_zero_of_cross _ _ _ (Or.inl ⟨by rw [hi0v]; omega, by omega⟩)
          rw [hzero, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hv_ge2 : ∀ m (hm : m < 2 * r'), v ⟨m + 2, by omega⟩ = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          let iIdx : Fin (2 * (r' + 1)) := ⟨2 * r' - 1 - m + 2, by omega⟩
          have hi_row := congrFun hv iIdx
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi_row
          have hsum :
              (∑ j : Fin (2 * (r' + 1)), evenCompanionSkew (r' + 1) p hp0 iIdx j * v j) =
                evenCompanionSkew (r' + 1) p hp0 iIdx ⟨m + 2, by omega⟩ *
                  v ⟨m + 2, by omega⟩ := by
            refine Finset.sum_eq_single (⟨m + 2, by omega⟩ : Fin (2 * (r' + 1))) ?_
              fun hm ↦ (hm (Finset.mem_univ _)).elim
            intro j _ hj
            by_cases hj2 : j.val < 2
            · rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
              · rw [show j = i0 from Fin.ext h0, hv0, mul_zero]
              · rw [show j = i1 from Fin.ext h1, hv1, mul_zero]
            · have hj' : j.val - 2 ≠ m := fun he ↦ hj (Fin.ext (by dsimp; omega))
              by_cases hlt : j.val - 2 < m
              · have hvn : v j = 0 := by
                  rw [show j = ⟨(j.val - 2) + 2, by omega⟩ from Fin.ext (by dsimp; omega)]
                  exact ih (j.val - 2) hlt (by omega)
                rw [hvn, mul_zero]
              · have ha0 : evenCompanionSkew (r' + 1) p hp0 iIdx j = 0 := by
                  rw [evenCompanionSkew_entry,
                    show iIdx.val = (2 * r' - 1 - m) + 2 from rfl,
                    show j.val = (j.val - 2) + 2 from by omega, evenSkewEntry_add_two]
                  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
                rw [ha0, zero_mul]
          rw [hsum] at hi_row
          have hcoeff : evenCompanionSkew (r' + 1) p hp0 iIdx ⟨m + 2, by omega⟩ =
              (-1 : K) ^ ((2 * r' - 1 - m) + 1) * evenY (r' + 1) p hp0 0 := by
            rw [evenCompanionSkew_entry, show iIdx.val = (2 * r' - 1 - m) + 2 from rfl,
              show (⟨m + 2, _⟩ : Fin _).val = m + 2 from rfl, evenSkewEntry_add_two,
              ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
            have hsub : r' + 1 - 2 - (2 * r' - 1 - m + m - 1) / 2 = 0 := by omega
            rw [hsub]
          rw [hcoeff] at hi_row
          exact (mul_eq_zero.mp hi_row).resolve_left
            (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (evenY_zero_ne_zero _ p hp0))
      ext i
      by_cases hi2 : i.val < 2
      · rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
        · exact (Fin.ext h0 : i = i0) ▸ hv0
        · exact (Fin.ext h1 : i = i1) ▸ hv1
      · rw [show i = ⟨(i.val - 2) + 2, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact hv_ge2 (i.val - 2) (by omega)
    have hdet : (evenCompanionSkew (r' + 1) p hp0).det ≠ 0 := fun hd ↦
      let ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd; hv0 (hinj v hmul)
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)

/-- `Matrix.evenCompanionSymm r p hp0` is symmetric over every field `K`. -/
theorem isSymm_evenCompanionSymm {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) : (evenCompanionSymm r p hp0).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, evenCompanionSymm_entry, evenCompanionSymm_entry]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · simp [evenSymmEntry, hi, hj]
  · rw [evenSymmEntry, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [evenSymmEntry, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [evenSymmEntry, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [evenSymmEntry, ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [show j.val = (j.val - 1) + 1 by omega, show i.val = (i.val - 1) + 1 by omega,
      evenSymmEntry_add_one, evenSymmEntry_add_one, add_comm (j.val - 1) (i.val - 1)]
    split_ifs with h
    · have heven : ((i.val - 1) + (j.val - 1)) % 2 = 0 := h.2
      have hpow : (-1 : K) ^ (j.val - 1) = (-1 : K) ^ (i.val - 1) := by
        by_cases ha : (i.val - 1) % 2 = 0
        · rw [(Nat.even_iff.mpr ha).neg_one_pow,
            (Nat.even_iff.mpr (by omega : (j.val - 1) % 2 = 0)).neg_one_pow]
        · rw [(Nat.odd_iff.mpr (by omega : (i.val - 1) % 2 = 1)).neg_one_pow,
            (Nat.odd_iff.mpr (by omega : (j.val - 1) % 2 = 1)).neg_one_pow]
      rw [hpow]
    · rfl

private lemma evenCompanionSkew_mul_symm_row_ge2 {K : Type*} [Field K] {r' : ℕ} {p : K[X]}
    (hp0 : p.coeff 0 ≠ 0) (hpEven : p.IsEven) (i' j' : ℕ) (hi' : i' < 2 * r')
    (hj' : j' < 2 * r' + 1) :
    (evenCompanionSkew (r' + 1) p hp0 * evenCompanionSymm (r' + 1) p hp0)
        ⟨i' + 2, by omega⟩ ⟨j' + 1, by omega⟩ =
      PaperLib.Matrix.companion (2 * (r' + 1)) p ⟨i' + 2, by omega⟩ ⟨j' + 1, by omega⟩ := by
  classical
  have hsum :
      ((evenCompanionSkew (r' + 1) p hp0 * evenCompanionSymm (r' + 1) p hp0)
          ⟨i' + 2, by omega⟩ ⟨j' + 1, by omega⟩) =
        ∑ k' : Fin (2 * r'),
          evenSkewEntry (r' + 1) p hp0 (i' + 2) (k'.val + 2) *
            evenSymmEntry (r' + 1) p hp0 ((k'.val + 1) + 1) (j' + 1) := by
    rw [Matrix.mul_apply]
    let e : Fin (2 * (r' + 1)) ≃ Fin (2 * r' + 1 + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : evenCompanionSkew (r' + 1) p hp0 ⟨i' + 2, by omega⟩ (e.symm 0) = 0 := by
      have he0 : (e.symm 0).val = 0 := by
        simp only [e, finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_zero]
      rw [evenCompanionSkew_entry]
      exact evenSkewEntry_eq_zero_of_cross _ _ _ (Or.inr ⟨by dsimp; omega, by rw [he0]; omega⟩)
    have h1 : evenCompanionSkew (r' + 1) p hp0 ⟨i' + 2, by omega⟩ (e.symm (Fin.succ 0)) = 0 := by
      have he1 : (e.symm (Fin.succ 0)).val = 1 := by
        simp only [e, finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_succ, Fin.val_zero]
      rw [evenCompanionSkew_entry]
      exact evenSkewEntry_eq_zero_of_cross _ _ _ (Or.inr ⟨by dsimp; omega, by rw [he1]; omega⟩)
    rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [evenCompanionSkew_entry, evenCompanionSymm_entry]
    rfl
  rw [hsum]
  simp_rw [evenSkewEntry_add_two, evenSymmEntry_add_one]
  by_cases hpar : j' < i' ∨ (j' - i') % 2 = 1
  · have hzero : ∀ k' : Fin (2 * r'),
        (if (i' + k'.val) % 2 = 1 ∧ i' + k'.val ≤ 2 * (r' + 1) - 3 then
          (-1 : K) ^ (i' + 1) * evenY (r' + 1) p hp0 (r' + 1 - 2 - (i' + k'.val - 1) / 2)
        else 0) *
        (if 2 * (r' + 1 - 1) ≤ (k'.val + 1) + j' ∧ ((k'.val + 1) + j') % 2 = 0 then
          (-1 : K) ^ (k'.val + 1) *
            evenBSigned (r' + 1) p hp0 (((k'.val + 1) + j' - 2 * (r' + 1 - 1)) / 2)
        else 0) = 0 := fun k' ↦ by
      split_ifs
      · exfalso; omega
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [Finset.sum_eq_zero fun k' _ ↦ hzero k', PaperLib.Matrix.companion_apply]
    dsimp only
    split_ifs with hlt heq
    · exfalso; omega
    · rfl
    · rw [hpEven _ (Nat.odd_iff.mpr (by omega)), neg_zero]
  · set m : ℕ := (j' - i') / 2
    have hm_eq : j' = i' + 2 * m := by omega
    have hterm : ∀ k' : Fin (2 * r'),
        (if (i' + k'.val) % 2 = 1 ∧ i' + k'.val ≤ 2 * (r' + 1) - 3 then
          (-1 : K) ^ (i' + 1) * evenY (r' + 1) p hp0 (r' + 1 - 2 - (i' + k'.val - 1) / 2)
        else 0) *
        (if 2 * (r' + 1 - 1) ≤ (k'.val + 1) + j' ∧ ((k'.val + 1) + j') % 2 = 0 then
          (-1 : K) ^ (k'.val + 1) *
            evenBSigned (r' + 1) p hp0 (((k'.val + 1) + j' - 2 * (r' + 1 - 1)) / 2)
        else 0) =
        if ∃ l : ℕ, k'.val + 1 + j' = 2 * r' + 2 * l ∧ l ≤ m then
          -evenBSigned (r' + 1) p hp0 ((k'.val + 1 + j' - 2 * r') / 2) *
            evenY (r' + 1) p hp0 (m - (k'.val + 1 + j' - 2 * r') / 2)
        else 0 := fun k' ↦ by
      by_cases hex : ∃ l : ℕ, k'.val + 1 + j' = 2 * r' + 2 * l ∧ l ≤ m
      · rcases hex with ⟨l, hk', hlm⟩
        have hA : (i' + k'.val) % 2 = 1 ∧ i' + k'.val ≤ 2 * (r' + 1) - 3 := ⟨by omega, by omega⟩
        have hS : 2 * (r' + 1 - 1) ≤ (k'.val + 1) + j' ∧ ((k'.val + 1) + j') % 2 = 0 :=
          ⟨by omega, by omega⟩
        have hRHS : ∃ l : ℕ, k'.val + 1 + j' = 2 * r' + 2 * l ∧ l ≤ m := ⟨l, hk', hlm⟩
        simp only [hA, hS, hRHS, ↓reduceIte]
        have hodd : Odd (i' + k'.val) := Nat.odd_iff.mpr (by omega)
        have hpow : (-1 : K) ^ (i' + 1) * (-1 : K) ^ (k'.val + 1) = -1 := by
          rw [← pow_add, show i' + 1 + (k'.val + 1) = (i' + k'.val) + 2 by omega, pow_add,
            hodd.neg_one_pow]; norm_num
        rw [show r' + 1 - 2 - (i' + k'.val - 1) / 2 = m - (k'.val + 1 + j' - 2 * r') / 2 by omega,
          show (k'.val + 1 + j' - 2 * (r' + 1 - 1)) / 2 = (k'.val + 1 + j' - 2 * r') / 2 by omega]
        calc
          (-1 : K) ^ (i' + 1) * evenY (r' + 1) p hp0 (m - (k'.val + 1 + j' - 2 * r') / 2) *
              ((-1 : K) ^ (k'.val + 1) *
                evenBSigned (r' + 1) p hp0 ((k'.val + 1 + j' - 2 * r') / 2))
            = ((-1 : K) ^ (i' + 1) * (-1 : K) ^ (k'.val + 1)) *
                (evenBSigned (r' + 1) p hp0 ((k'.val + 1 + j' - 2 * r') / 2) *
                  evenY (r' + 1) p hp0 (m - (k'.val + 1 + j' - 2 * r') / 2)) := by ring
          _ = -evenBSigned (r' + 1) p hp0 ((k'.val + 1 + j' - 2 * r') / 2) *
                evenY (r' + 1) p hp0 (m - (k'.val + 1 + j' - 2 * r') / 2) := by rw [hpow]; ring
      · have hA_or : ¬ ((i' + k'.val) % 2 = 1 ∧ i' + k'.val ≤ 2 * (r' + 1) - 3) ∨
            ¬ (2 * (r' + 1 - 1) ≤ (k'.val + 1) + j' ∧ ((k'.val + 1) + j') % 2 = 0) := by
          by_contra hboth
          push Not at hboth
          exact hex ⟨(k'.val + 1 + j' - 2 * r') / 2, by omega, by omega⟩
        simp only [hex, ↓reduceIte]
        rcases hA_or with hnA | hnS
        · simp only [hnA, ↓reduceIte, zero_mul]
        · simp only [hnS, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    by_cases hj_last : j' < 2 * r'
    · have hbij :
          (∑ k' : Fin (2 * r'),
              if ∃ l : ℕ, k'.val + 1 + j' = 2 * r' + 2 * l ∧ l ≤ m then
                -evenBSigned (r' + 1) p hp0 ((k'.val + 1 + j' - 2 * r') / 2) *
                  evenY (r' + 1) p hp0 (m - (k'.val + 1 + j' - 2 * r') / 2)
              else 0) =
            -∑ l ∈ Finset.range (m + 1), evenBSigned (r' + 1) p hp0 l *
              evenY (r' + 1) p hp0 (m - l) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun k' : Fin (2 * r') ↦ (k'.val + 1 + j' - 2 * r') / 2)
          (fun k' hk' ↦ let ⟨_, _, _⟩ := (Finset.mem_filter.mp hk').2
            Finset.mem_range.mpr (by omega))
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            rcases (Finset.mem_filter.mp hk₁).2 with ⟨l₁, hl₁, _⟩
            rcases (Finset.mem_filter.mp hk₂).2 with ⟨l₂, hl₂, _⟩
            dsimp only at heq
            exact Fin.ext (by omega))
          (fun l hl ↦ by
            have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            refine ⟨⟨2 * r' + 2 * l - (j' + 1), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, by dsimp; omega, hlm⟩,
              by dsimp; omega⟩)
          fun k' _ ↦ by ring
      rw [hbij, sum_range_evenBSigned_mul_evenY, PaperLib.Matrix.companion_apply]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j' + 1 + 1 < 2 * (r' + 1)) h)]
      by_cases hm0 : m = 0
      · simp [hm0, show i' + 2 = j' + 1 + 1 by omega]
      · simp [hm0, show i' ≠ j' by omega]
    · have hj_eq : j' = 2 * r' := by omega
      have hm_pos : 1 ≤ m := by omega
      have hbij :
          (∑ k' : Fin (2 * r'),
              if ∃ l : ℕ, k'.val + 1 + j' = 2 * r' + 2 * l ∧ l ≤ m then
                -evenBSigned (r' + 1) p hp0 ((k'.val + 1 + j' - 2 * r') / 2) *
                  evenY (r' + 1) p hp0 (m - (k'.val + 1 + j' - 2 * r') / 2)
              else 0) =
            -∑ l ∈ Finset.Icc 1 m, evenB (r' + 1) p hp0 l *
              evenY (r' + 1) p hp0 (m - l) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun k' : Fin (2 * r') ↦ (k'.val + 1 + j' - 2 * r') / 2)
          (fun k' hk' ↦ let ⟨_, _, _⟩ := (Finset.mem_filter.mp hk').2
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            rcases (Finset.mem_filter.mp hk₁).2 with ⟨l₁, hl₁, _⟩
            rcases (Finset.mem_filter.mp hk₂).2 with ⟨l₂, hl₂, _⟩
            dsimp only at heq
            exact Fin.ext (by omega))
          (fun l hl ↦ by
            rcases Finset.mem_Icc.mp hl with ⟨hl1, hlm⟩
            refine ⟨⟨2 * r' + 2 * l - (j' + 1), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, by dsimp; omega, hlm⟩,
              by dsimp; omega⟩)
          fun k' hk' ↦ by
            rcases (Finset.mem_filter.mp hk').2 with ⟨_, _, _⟩
            have hidx : (k'.val + 1 + j' - 2 * r') / 2 ≠ 0 := by omega
            simp [evenBSigned, hidx]
      rw [hbij, sum_Icc_evenB_mul_evenY _ p hp0 m hm_pos, PaperLib.Matrix.companion_apply]
      dsimp only
      rw [ite_eq_right_iff.mpr (by omega), show 2 * (r' + 1) - 2 * m = i' + 2 by omega]

/-- For an even polynomial `p` with `p.coeff 0 ≠ 0` and any `r : ℕ`,
`evenCompanionSkew r p hp0 * evenCompanionSymm r p hp0 = PaperLib.Matrix.companion (2 * r) p`. -/
theorem evenCompanionSkew_mul_evenCompanionSymm {K : Type*} [Field K] (r : ℕ) (p : K[X])
    (hp0 : p.coeff 0 ≠ 0) (hpEven : p.IsEven) :
    evenCompanionSkew r p hp0 * evenCompanionSymm r p hp0 =
      PaperLib.Matrix.companion (2 * r) p := by
  cases r with
  | zero => ext i; exact Fin.elim0 (i.cast (by omega))
  | succ r' =>
    ext i j
    let i0 : Fin (2 * (r' + 1)) := ⟨0, by omega⟩
    let i1 : Fin (2 * (r' + 1)) := ⟨1, by omega⟩
    have hi0v : i0.val = 0 := rfl
    have hi1v : i1.val = 1 := rfl
    by_cases hj0 : j.val = 0
    · rw [show j = i0 from Fin.ext hj0, Matrix.mul_apply, Finset.sum_eq_single i0]
      · rw [evenCompanionSkew_entry, evenCompanionSymm_entry, PaperLib.Matrix.companion_apply, hi0v]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 + 1 < 2 * (r' + 1)) h)]
        rw [show evenSymmEntry (r' + 1) p hp0 0 0 = 1 from by simp [evenSymmEntry]]
        rw [mul_one]
        by_cases hi2 : i.val < 2
        · rw [evenSkewEntry_of_lt_two _ _ _ hi2 (by omega)]
          interval_cases i.val <;> simp
        · rw [evenSkewEntry_eq_zero_of_cross _ _ _ (Or.inr ⟨by omega, by omega⟩),
            ite_eq_right_iff.mpr (fun h ↦ by omega)]
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        have hS0 : evenCompanionSymm (r' + 1) p hp0 k i0 = 0 := by
          rw [evenCompanionSymm_entry, evenSymmEntry]
          rw [ite_eq_right_iff.mpr (fun h : k.val = 0 ∧ i0.val = 0 ↦ absurd h.1 hk0),
            ite_eq_right_iff.mpr (fun h : 1 ≤ k.val ∧ 1 ≤ i0.val ↦ by rw [hi0v] at h; omega)]
        rw [hS0, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · by_cases hi0 : i.val = 0
      · rw [show i = i0 from Fin.ext hi0, Matrix.mul_apply, Finset.sum_eq_single i1]
        · have hA : evenCompanionSkew (r' + 1) p hp0 i0 i1 = -1 := by
            rw [evenCompanionSkew_entry, evenSkewEntry_of_lt_two _ _ _ (by rw [hi0v]; omega)
              (by rw [hi1v]; omega), hi0v, hi1v]
            simp
          rw [hA, neg_one_mul, evenCompanionSymm_entry, PaperLib.Matrix.companion_apply]
          have hi1_succ : i1.val = 0 + 1 := rfl
          have hj_succ : j.val = (j.val - 1) + 1 := by omega
          conv_lhs => rw [hi1_succ, hj_succ, evenSymmEntry_add_one]
          rw [hi0v]
          by_cases hj_last : j.val = 2 * r' + 1
          · have hS : 2 * (r' + 1 - 1) ≤ 0 + (j.val - 1) ∧ (0 + (j.val - 1)) % 2 = 0 :=
              ⟨by omega, by omega⟩
            have hR : ¬ (j.val + 1 < 2 * (r' + 1)) := by omega
            simp only [hS, hR, ↓reduceIte, pow_zero, one_mul]
            rw [show (0 + (j.val - 1) - 2 * (r' + 1 - 1)) / 2 = 0 by omega]
            simp [evenBSigned, evenB_zero]
          · have hS : ¬ (2 * (r' + 1 - 1) ≤ 0 + (j.val - 1) ∧ (0 + (j.val - 1)) % 2 = 0) := by omega
            have hR1 : j.val + 1 < 2 * (r' + 1) := by omega
            have hR2 : (0 : ℕ) ≠ j.val + 1 := by omega
            simp only [hS, hR1, hR2, ↓reduceIte, neg_zero]
        · intro k _ hk
          have hk1 : k.val ≠ 1 := fun h ↦ hk (Fin.ext h)
          have hA0 : evenCompanionSkew (r' + 1) p hp0 i0 k = 0 := by
            rw [evenCompanionSkew_entry]
            by_cases hk2 : k.val < 2
            · rw [evenSkewEntry_of_lt_two _ _ _ (by rw [hi0v]; omega) hk2, hi0v]
              simp [hk1]
            · exact evenSkewEntry_eq_zero_of_cross _ _ _ (Or.inl ⟨by rw [hi0v]; omega, by omega⟩)
          rw [hA0, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · by_cases hi1 : i.val = 1
        · rw [show i = i1 from Fin.ext hi1, Matrix.mul_apply, Finset.sum_eq_single i0]
          · have hA1 : evenCompanionSkew (r' + 1) p hp0 i1 i0 = 1 := by
              rw [evenCompanionSkew_entry, evenSkewEntry_of_lt_two _ _ _ (by rw [hi1v]; omega)
                (by rw [hi0v]; omega), hi0v, hi1v]
              simp
            have hS0 : evenCompanionSymm (r' + 1) p hp0 i0 j = 0 := by
              rw [evenCompanionSymm_entry, evenSymmEntry]
              rw [ite_eq_right_iff.mpr (fun h : i0.val = 0 ∧ j.val = 0 ↦ absurd h.2 hj0),
                ite_eq_right_iff.mpr (fun h : 1 ≤ i0.val ∧ 1 ≤ j.val ↦ by rw [hi0v] at h; omega)]
            rw [hA1, hS0, mul_zero, PaperLib.Matrix.companion_apply, hi1v]
            split_ifs with hlt heq
            · exfalso; omega
            · rfl
            · rw [hpEven 1 odd_one, neg_zero]
          · intro k _ hk
            have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
            have hA0 : evenCompanionSkew (r' + 1) p hp0 i1 k = 0 := by
              rw [evenCompanionSkew_entry]
              by_cases hk2 : k.val < 2
              · rw [evenSkewEntry_of_lt_two _ _ _ (by rw [hi1v]; omega) hk2, hi1v]
                simp [hk0]
              · exact evenSkewEntry_eq_zero_of_cross _ _ _ (Or.inl ⟨by rw [hi1v]; omega, by omega⟩)
            rw [hA0, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [show i = ⟨(i.val - 2) + 2, by omega⟩ from Fin.ext (by dsimp; omega),
            show j = ⟨(j.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact evenCompanionSkew_mul_symm_row_ge2 hp0 hpEven (i.val - 2) (j.val - 1)
            (by omega) (by omega)

end EvenCompanion

/-! ### Congruence invariance, Rodman's theorem, and sharpness -/

section Rodman

/-- Matrix similarity preserves the existence of a factorization `M = A * S` with `A` invertible
alternating and `S` symmetric. -/
theorem exists_isAlternating_isUnit_isSymm_mul_eq_of_isConj {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] {M N : Matrix n n R} (hconj : IsConj M N)
    (hM : ∃ A S : Matrix n n R, A.IsAlternating ∧ IsUnit A ∧ S.IsSymm ∧ M = A * S) :
    ∃ A S : Matrix n n R, A.IsAlternating ∧ IsUnit A ∧ S.IsSymm ∧ N = A * S := by
  rcases hM with ⟨A, S, hAalt, hAu, hS, rfl⟩
  rcases hconj with ⟨P, hP⟩
  have hPe : (P : Matrix n n R) * (A * S) * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = N := by
    rw [hP.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  let Pt : Matrix n n R := (P : Matrix n n R)ᵀ
  let Pinvt : Matrix n n R := ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)ᵀ
  have hPt_inv : Pt * Pinvt = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have hPinvt_t : Pinvt * Pt = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hPtu : IsUnit Pt := ⟨⟨Pt, Pinvt, hPt_inv, hPinvt_t⟩, rfl⟩
  refine ⟨Ptᵀ * A * Pt, Pinvt * S * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R), hAalt.congr Pt,
    ?_, ?_, ?_⟩
  · have hPtt : IsUnit Ptᵀ := by simp [Pt, Matrix.transpose_transpose]
    exact (hPtt.mul hAu).mul hPtu
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS.eq,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [← hPe]
    have hPtt : Ptᵀ = (P : Matrix n n R) := Matrix.transpose_transpose _
    rw [hPtt]
    calc
      (P : Matrix n n R) * (A * S) * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)
        = (P : Matrix n n R) * A * (1 * S * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by
            simp [Matrix.mul_assoc]
      _ = (P : Matrix n n R) * A * ((Pt * Pinvt) * S *
            ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by rw [hPt_inv]
      _ = ((P : Matrix n n R) * A * Pt) *
            (Pinvt * S * ((P⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) := by simp [Matrix.mul_assoc]

/-- Over any field, every matrix of the form `M = A * S` with `A` invertible alternating and `S`
symmetric is conjugate to `-M` (without assuming `M` is invertible). -/
theorem isConj_neg_of_isAlternating_isUnit_isSymm_mul {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {M A S : Matrix n n K} (hAalt : A.IsAlternating) (hAu : IsUnit A) (hS : S.IsSymm)
    (hM : M = A * S) : IsConj M (-M) := by
  have hMt : Mᵀ = -(S * A) := by
    rw [hM, Matrix.transpose_mul, hS.eq, hAalt.transpose_eq_neg, Matrix.mul_neg]
  have hconjT : IsConj Mᵀ (-M) := by
    refine ⟨hAu.unit, ?_⟩
    change (hAu.unit : Matrix n n K) * Mᵀ = (-M) * (hAu.unit : Matrix n n K)
    rw [hAu.unit_spec, hMt, hM, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  exact (isConj_transpose M).trans hconjT

private lemma blockDiagonal'_isAlternating_isUnit_isSymm_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Type*} [Field K] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {M A S : ∀ i, Matrix (κ i) (κ i) K}
    (hAalt : ∀ i, (A i).IsAlternating) (hAu : ∀ i, IsUnit (A i)) (hS : ∀ i, (S i).IsSymm)
    (hM : ∀ i, M i = A i * S i) :
    (Matrix.blockDiagonal' A).IsAlternating ∧ IsUnit (Matrix.blockDiagonal' A) ∧
      (Matrix.blockDiagonal' S).IsSymm ∧
      Matrix.blockDiagonal' M = Matrix.blockDiagonal' A * Matrix.blockDiagonal' S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isAlternating_iff]
    refine ⟨?_, fun ⟨i, a⟩ ↦ by simp [(hAalt i).diag_eq_zero a]⟩
    rw [Matrix.blockDiagonal'_transpose]
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [Matrix.neg_apply, Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h; exact (hAalt i₁).apply_symm a₁ a₂
    · rw [neg_zero]
  · refine ⟨⟨Matrix.blockDiagonal' A, Matrix.blockDiagonal' fun i ↦ ((hAu i).unit⁻¹ : _), ?_, ?_⟩,
      rfl⟩
    · rw [← Matrix.blockDiagonal'_mul,
        show (fun i ↦ A i * ((hAu i).unit⁻¹ : _)) = 1 from
          funext fun i ↦ by nth_rw 1 [← (hAu i).unit_spec]; exact (hAu i).unit.mul_inv,
        Matrix.blockDiagonal'_one]
    · rw [← Matrix.blockDiagonal'_mul,
        show (fun i ↦ ((hAu i).unit⁻¹ : _) * A i) = 1 from
          funext fun i ↦ by nth_rw 2 [← (hAu i).unit_spec]; exact (hAu i).unit.inv_mul,
        Matrix.blockDiagonal'_one]
  · rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
    congr 1; funext i; exact (hS i).eq
  · rw [← Matrix.blockDiagonal'_mul]; congr 1; funext i; exact hM i

/-- **Rodman's Theorem**: over any field `K` with `2 ≠ 0`, an invertible square matrix `M` factors
as `M = A * S` with `A` invertible alternating and `S` symmetric if and only if `M` is conjugate
to `-M`. -/
theorem exists_isAlternating_isUnit_isSymm_mul_eq_iff_isConj_neg {n K : Type*} [Fintype n]
    [DecidableEq n] [Field K] (h2 : (2 : K) ≠ 0) {M : Matrix n n K} (hM : IsUnit M) :
    (∃ A S : Matrix n n K, A.IsAlternating ∧ IsUnit A ∧ S.IsSymm ∧ M = A * S) ↔
      IsConj M (-M) := by
  refine ⟨fun ⟨A, S, hAalt, hAu, hS, hEq⟩ ↦
      isConj_neg_of_isAlternating_isUnit_isSymm_mul hAalt hAu hS hEq, fun hconj ↦ ?_⟩
  have heven_inv := (isConj_neg_iff_isEven_invariantFactors h2 hM).mp hconj
  let f := PaperLib.Matrix.invariantFactors M
  have hchain := PaperLib.Matrix.isInvariantFactorChain_invariantFactors M
  have hc0 : ∀ i : Fin f.length, f[i].coeff 0 ≠ 0 := fun i hp0 ↦ by
    have hdvd : f[i] ∣ M.charpoly := by
      rw [← PaperLib.Matrix.prod_invariantFactors_eq_charpoly M]
      exact List.dvd_prod (List.getElem_mem i.isLt)
    have hev0 : M.charpoly.eval 0 = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by rwa [← Polynomial.coeff_zero_eq_eval_zero])
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hev0
    exact coeff_zero_ne_zero_of_isUnit hM hev0
  have hdeg_even : ∀ i : Fin f.length, Even f[i].natDegree := fun i ↦
    even_natDegree_of_monic_of_isEven (hchain.monic (List.getElem_mem i.isLt))
      (heven_inv f[i] (List.getElem_mem i.isLt))
  let r : Fin f.length → ℕ := fun i ↦ f[i].natDegree / 2
  have hr : ∀ i : Fin f.length, 2 * r i = f[i].natDegree := fun i ↦
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (hdeg_even i))
  let Ablk : ∀ i : Fin f.length, Matrix (Fin f[i].natDegree) (Fin f[i].natDegree) K := fun i ↦
    (evenCompanionSkew (r i) f[i] (hc0 i)).reindex (finCongr (hr i)) (finCongr (hr i))
  let Sblk : ∀ i : Fin f.length, Matrix (Fin f[i].natDegree) (Fin f[i].natDegree) K := fun i ↦
    (evenCompanionSymm (r i) f[i] (hc0 i)).reindex (finCongr (hr i)) (finCongr (hr i))
  have hAblk_alt : ∀ i, (Ablk i).IsAlternating := fun i ↦
    (isAlternating_evenCompanionSkew (r i) f[i] (hc0 i)).reindex (finCongr (hr i))
  have hAblk_unit : ∀ i, IsUnit (Ablk i) := fun i ↦
    IsUnit.map (Matrix.reindexRingEquiv K (finCongr (hr i))).toMonoidHom
      (isUnit_evenCompanionSkew (r i) f[i] (hc0 i))
  have hSblk_symm : ∀ i, (Sblk i).IsSymm := fun i ↦
    (isSymm_evenCompanionSymm (r i) f[i] (hc0 i)).reindex (finCongr (hr i))
  have hMblk : ∀ i, PaperLib.Matrix.companion f[i].natDegree f[i] = Ablk i * Sblk i := fun i ↦ by
    have hmul := evenCompanionSkew_mul_evenCompanionSymm (r i) f[i] (hc0 i)
      (heven_inv f[i] (List.getElem_mem i.isLt))
    have h1 : Ablk i * Sblk i =
        Matrix.reindexRingEquiv K (finCongr (hr i))
          (evenCompanionSkew (r i) f[i] (hc0 i) * evenCompanionSymm (r i) f[i] (hc0 i)) :=
      (Matrix.reindexRingEquiv K (finCongr (hr i))).map_mul _ _ |>.symm
    rw [h1, hmul]
    ext a b
    simp [PaperLib.Matrix.companion_apply, hr i]
  obtain ⟨hBD_alt, hBD_unit, hBD_symm, hBD_eq⟩ :=
    blockDiagonal'_isAlternating_isUnit_isSymm_mul hAblk_alt hAblk_unit hSblk_symm hMblk
  obtain ⟨e, he⟩ :=
    PaperLib.Matrix.exists_equiv_isConj_reindex_blockDiagonal'_companion_invariantFactors M
  refine exists_isAlternating_isUnit_isSymm_mul_eq_of_isConj he.symm ?_
  refine ⟨(Matrix.blockDiagonal' Ablk).reindex e.symm e.symm,
    (Matrix.blockDiagonal' Sblk).reindex e.symm e.symm, hBD_alt.reindex e.symm, ?_,
    hBD_symm.reindex e.symm, ?_⟩
  · exact IsUnit.map (Matrix.reindexRingEquiv K e.symm).toMonoidHom hBD_unit
  · change Matrix.reindexRingEquiv K e.symm (Matrix.blockDiagonal' _ ) =
      Matrix.reindexRingEquiv K e.symm (Matrix.blockDiagonal' Ablk) *
        Matrix.reindexRingEquiv K e.symm (Matrix.blockDiagonal' Sblk)
    rw [← (Matrix.reindexRingEquiv K e.symm).map_mul, hBD_eq]

/-- Positive concrete witness: the `2 × 2` companion matrix of `X ^ 2 + 1` over `ℚ` admits an
explicit invertible-alternating-times-symmetric factorization. -/
theorem exists_isAlternating_isUnit_isSymm_mul_eq_companion_two :
    ∃ A S : Matrix (Fin 2) (Fin 2) ℚ,
      A.IsAlternating ∧ IsUnit A ∧ S.IsSymm ∧
        PaperLib.Matrix.companion 2 (Polynomial.X ^ 2 + 1 : ℚ[X]) = A * S := by
  have hp0 : (Polynomial.X ^ 2 + 1 : ℚ[X]).coeff 0 ≠ 0 := by simp
  refine ⟨evenCompanionSkew 1 (Polynomial.X ^ 2 + 1) hp0,
    evenCompanionSymm 1 (Polynomial.X ^ 2 + 1) hp0,
    isAlternating_evenCompanionSkew 1 _ hp0, isUnit_evenCompanionSkew 1 _ hp0,
    isSymm_evenCompanionSymm 1 _ hp0, ?_⟩
  exact (evenCompanionSkew_mul_evenCompanionSymm 1 (Polynomial.X ^ 2 + 1) hp0
    ((Polynomial.isEven_X_pow_of_even even_two).add Polynomial.isEven_one)).symm

/-- Sharpness counterexample: the singular `4 × 4` nilpotent Jordan matrix `J₃(0) ⊕ J₁(0)` over
`ℚ` is conjugate to its negative (`IsConj M (-M)`), yet admits no factorization `M = A * S` with
`A` invertible alternating and `S` symmetric. -/
theorem not_exists_isAlternating_isUnit_isSymm_mul_eq_jordan_three_one :
    let M : Matrix (Fin 4) (Fin 4) ℚ :=
      Matrix.of fun i j ↦ if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
    IsConj M (-M) ∧
      ¬ ∃ A S : Matrix (Fin 4) (Fin 4) ℚ,
        A.IsAlternating ∧ IsUnit A ∧ S.IsSymm ∧ M = A * S := by
  dsimp only
  let M : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
  refine ⟨?_, ?_⟩
  · let P : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal ![1, -1, 1, 1]
    have hPP : P * P = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    refine ⟨⟨P, P, hPP, hPP⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  · rintro ⟨A, S, hAalt, hAu, hS, hEq⟩
    let B : Matrix (Fin 4) (Fin 4) ℚ := (hAu.unit⁻¹ : (Matrix (Fin 4) (Fin 4) ℚ)ˣ)
    have hBA : B * A = 1 := Units.inv_mul hAu.unit
    have hAB : A * B = 1 := Units.mul_inv hAu.unit
    have hBM : B * M = S := by
      have hEq' : M = A * S := hEq
      rw [hEq', ← Matrix.mul_assoc, hBA, Matrix.one_mul]
    have hBt : Bᵀ = -B := by
      have h1 : Bᵀ * (-A) = 1 := by
        rw [← hAalt.transpose_eq_neg, ← Matrix.transpose_mul, hAB, Matrix.transpose_one]
      have h2 : (-Bᵀ) * A = 1 := by rw [Matrix.neg_mul, ← Matrix.mul_neg, h1]
      calc Bᵀ = -((-Bᵀ) * 1) := by simp
        _ = -((-Bᵀ) * (A * B)) := by rw [hAB]
        _ = -(((-Bᵀ) * A) * B) := by rw [Matrix.mul_assoc]
        _ = -B := by rw [h2, Matrix.one_mul]
    have hBalt : B.IsAlternating :=
      (Matrix.isAlternating_iff_transpose_eq_neg (fun _ hx ↦ by linarith) B).mpr hBt
    have hS0 : ∀ i : Fin 4, S i 0 = 0 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have : M k 0 = 0 := by fin_cases k <;> simp [M]
        rw [this, mul_zero]
    have hS3 : ∀ i : Fin 4, S i 3 = 0 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have : M k 3 = 0 := by fin_cases k <;> simp [M]
        rw [this, mul_zero]
    have hS1 : ∀ i : Fin 4, S i 1 = B i 0 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [M]
      · intro k _ hk
        have : M k 1 = 0 := by fin_cases k <;> first | exact (hk rfl).elim | simp [M]
        rw [this, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hS2 : ∀ i : Fin 4, S i 2 = B i 1 := fun i ↦ by
      rw [← hBM, Matrix.mul_apply, Finset.sum_eq_single 1]
      · simp [M]
      · intro k _ hk
        have : M k 2 = 0 := by fin_cases k <;> first | exact (hk rfl).elim | simp [M]
        rw [this, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hB00 : B 0 0 = 0 := hBalt.diag_eq_zero 0
    have hB10 : B 1 0 = 0 := by
      have h01 : B 0 1 = 0 := by rw [← hS2 0, hS.apply, hS0 2]
      rw [hBalt.apply_symm 0 1, h01, neg_zero]
    have hB20 : B 2 0 = 0 := by rw [← hS1 2, hS.apply, hS2 1, hBalt.diag_eq_zero 1]
    have hB30 : B 3 0 = 0 := by rw [← hS1 3, hS.apply, hS3 1]
    have hcol0 : B *ᵥ Pi.single 0 1 = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
      · simp only [Pi.single_eq_same, mul_one]; fin_cases i <;> assumption
      · intro k _ hk; rw [Pi.single_eq_of_ne hk, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hunit : (A * B) *ᵥ Pi.single (0 : Fin 4) 1 = Pi.single (0 : Fin 4) 1 := by
      rw [hAB, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hcol0, Matrix.mulVec_zero] at hunit
    have h01 := congrFun hunit (0 : Fin 4)
    simp at h01

end Rodman

end Matrix
