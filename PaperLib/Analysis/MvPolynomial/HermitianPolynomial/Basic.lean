module

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.SphericalBasis
public import PaperLib.LinearAlgebra.SesquilinearForm.IndefiniteHermitian

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Hermitian Polynomials, Hermitian Rank, Signed-SOS Decomposition, Pullback, and Homogenization

Theory of Hermitian polynomials $P(z, \bar z) \in \mathbb{C}[z_1, \dots, z_n, w_1, \dots, w_n]$:
conjugate evaluation `evalConj`, identity principle on $\{(z, \bar z)\}$, real-valuedness
characterization of `IsHermitianPoly`, quadratic Hermitian form polynomials `hermitianFormPoly`,
Hermitian squares `hermitianSq`, holomorphic slices `holoSlice`, Hermitian span `hermitianSpan`
and rank `hermitianRank`, diagonalization into minimal signed sums of Hermitian squares (including
the bihomogeneous case), uniqueness of signature and generalized unitary $U(p, q)$ ambiguity,
linear pullbacks `pullbackHermitian`, and rank-preserving bihomogeneous homogenization
`hermitianHomogenize`.

## Main declarations

* `MvPolynomial.evalConj`, `MvPolynomial.eq_zero_of_forall_evalConj_eq_zero`,
  `MvPolynomial.IsHermitianPoly`, `MvPolynomial.isHermitianPoly_iff_forall_im_evalConj_eq_zero`,
  `MvPolynomial.IsHermitianPoly.coeff_swap`, `MvPolynomial.IsHermitianPoly.eq_of_isBihomogeneous`
* `MvPolynomial.hermitianFormPoly`, `MvPolynomial.eval_hermitianFormPoly`,
  `MvPolynomial.hermitianFormPoly_indefiniteHermitianForm_zero`,
  `MvPolynomial.hermitianFormPoly_eq_zero_iff`, `MvPolynomial.hermitianSq`,
  `MvPolynomial.eval_hermitianSq`, `MvPolynomial.IsHomogeneous.isBihomogeneous_hermitianSq`
* `MvPolynomial.holoSlice`, `MvPolynomial.hermitianSpan`, `MvPolynomial.hermitianRank`,
  `MvPolynomial.hermitianRank_eq_zero_iff`, `MvPolynomial.hermitianRank_normSqPoly`,
  `MvPolynomial.hermitianSpan_eq_span_of_signedSOS`,
  `MvPolynomial.hermitianRank_eq_of_signedSOS`, `MvPolynomial.hermitianRank_le_of_signedSOS`,
  `MvPolynomial.IsHermitianPoly.exists_signedSOS_decomposition`,
  `MvPolynomial.IsHermitianPoly.exists_homogeneous_signedSOS_decomposition`,
  `MvPolynomial.signedSOS_signature_unique`, `MvPolynomial.exists_isometry_of_signedSOS_eq`
* `MvPolynomial.pullbackHermitian`, `MvPolynomial.pullbackHermitian_hermitianFormPoly`,
  `MvPolynomial.hermitianRank_pullbackHermitian_le`,
  `MvPolynomial.hermitianRank_pullbackHermitian_eq_of_equiv`,
  `MvPolynomial.projCastSucc`, `LinearMap.HasHermitianSignature.compl₁₂_projCastSucc`,
  `MvPolynomial.hermitianHomogenize`, `MvPolynomial.isBihomogeneous_hermitianHomogenize`,
  `MvPolynomial.isHermitianPoly_hermitianHomogenize`, `MvPolynomial.hermitianHomogenize_mul`,
  `MvPolynomial.hermitianHomogenize_one_hermitianFormPoly`,
  `MvPolynomial.hermitianRank_hermitianHomogenize_eq`
* `MvPolynomial.exists_hermitianPoly_witnesses`

## References

* Yun Gao, Sui-Chung Ng, *On the rank of Hermitian polynomials and the SOS Conjecture*,
  arXiv:2112.11655 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

private lemma sum_swap_injective {α : Type*} : Function.Injective (Sum.swap : α ⊕ α → α ⊕ α) :=
  fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
private lemma infinite_ne_zero_complex : ({c : ℂ | c ≠ 0}).Infinite := by
  rw [show ({c : ℂ | c ≠ 0}) = Set.univ \ {0} by ext; simp]
  exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
private lemma isBihomogeneous_pow {n a b : ℕ} {Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hQ : IsBihomogeneous a b Q) (e : ℕ) : IsBihomogeneous (e * a) (e * b) (Q ^ e) := by
  induction e with
  | zero => simpa using isBihomogeneous_C n (1 : ℂ)
  | succ e ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact ih.mul hQ
private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    u = ∑ i : ι, u i • Pi.single i (1 : ℂ) := by ext k; simp [Finset.sum_apply, Pi.single_apply]

/-! ### Section 1: Conjugate evaluation and Hermitian polynomials -/

section EvalConjAndHermitian

variable {n : ℕ}

/-- Evaluation of `P ∈ MvPolynomial (Fin n ⊕ Fin n) ℂ` on the conjugate diagonal `(z, star z)`. -/
def evalConj (z : Fin n → ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] ℂ :=
  aeval (Sum.elim z (star z))
/-- Unfolding lemma for `MvPolynomial.evalConj`. -/
theorem evalConj_def (z : Fin n → ℂ) : evalConj z = aeval (Sum.elim z (star z)) := rfl
@[simp, grind =] theorem evalConj_X_inl (z : Fin n → ℂ) (i : Fin n) :
    evalConj z (X (Sum.inl i)) = z i := by simp [evalConj]
@[simp, grind =] theorem evalConj_X_inr (z : Fin n → ℂ) (i : Fin n) :
    evalConj z (X (Sum.inr i)) = star (z i) := by simp [evalConj]
@[grind =] theorem evalConj_C (z : Fin n → ℂ) (c : ℂ) : evalConj z (C c) = c := aeval_C _ c
/-- Compatibility between `evalConj` on `Fin n → ℂ` and `evalComplexConj` on
`EuclideanSpace ℂ (Fin n)`. -/
theorem evalConj_eq_evalComplexConj (z : Fin n → ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    evalConj z P = evalComplexConj (WithLp.toLp 2 z) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [evalConj_C, ← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P s hP =>
    rw [map_mul, map_mul, hP]
    cases s with
    | inl i => rw [evalConj_X_inl, evalComplexConj_X_inl]
    | inr i => rw [evalConj_X_inr, evalComplexConj_X_inr]
@[simp] theorem evalConj_conjPoly (z : Fin n → ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    evalConj z (conjPoly n P) = star (evalConj z P) := by
  rw [evalConj_eq_evalComplexConj, evalComplexConj_conjPoly, ← evalConj_eq_evalComplexConj]
@[simp] theorem evalConj_normSqPoly (z : Fin n → ℂ) :
    evalConj z (normSqPoly n) = ∑ i : Fin n, (Complex.normSq (z i) : ℂ) := by
  rw [normSqPoly_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, evalConj_X_inl, evalConj_X_inr, Complex.star_def, Complex.mul_conj]
/-- **Complexification identity principle**: a polynomial in `MvPolynomial (Fin n ⊕ Fin n) ℂ`
vanishing along `(z, star z)` for all `z : Fin n → ℂ` is identically `0`. -/
theorem eq_zero_of_forall_evalConj_eq_zero {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (h : ∀ z : Fin n → ℂ, evalConj z P = 0) : P = 0 := by
  apply (toRealCoords n).injective; rw [map_zero]
  refine MvPolynomial.funext_set (fun _ ↦ Set.range ((↑) : ℝ → ℂ))
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective) fun x hx ↦ ?_
  choose r hr using fun s : Fin n ⊕ Fin n ↦ hx s (Set.mem_univ s)
  let z : Fin n → ℂ := fun i ↦ ⟨r (Sum.inl i), r (Sum.inr i)⟩
  let ζ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 z
  have hx_eq : x = fun s ↦ (complexToRealEuclidean n ζ s : ℂ) := by
    ext s; cases s with
    | inl i => rw [complexToRealEuclidean_apply_inl, ← hr (Sum.inl i)]
    | inr i => rw [complexToRealEuclidean_apply_inr, ← hr (Sum.inr i)]
  rw [hx_eq, eval_toRealCoords_complexToRealEuclidean, ← evalConj_eq_evalComplexConj, h z, map_zero]
/-- Two polynomials in `(z, w)` agreeing on all conjugate pairs `(z, star z)` are equal. -/
theorem eq_of_forall_evalConj_eq {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (h : ∀ z : Fin n → ℂ, evalConj z P = evalConj z Q) : P = Q :=
  sub_eq_zero.mp <| eq_zero_of_forall_evalConj_eq_zero fun z ↦ by rw [map_sub, h z, sub_self]
private lemma eval_map_star (w : Fin n → ℂ) (h : MvPolynomial (Fin n) ℂ) :
    eval w (map (starRingEnd ℂ) h) = star (eval (star w) h) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp, star_mul']
private lemma conjPoly_eq_rename_map (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    conjPoly n P = rename Sum.swap (map (starRingEnd ℂ) P) := by
  refine eq_of_forall_evalConj_eq fun z ↦ ?_; rw [evalConj_conjPoly]
  induction P using MvPolynomial.induction_on with
  | C c => simp | add A B hA hB => simp [hA, hB]
  | mul_X A s hA =>
    rw [map_mul, map_mul, map_mul, map_mul, star_mul', hA]; congr 1; cases s <;> simp
private lemma coeff_conjPoly (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (s : (Fin n ⊕ Fin n) →₀ ℕ) :
    (conjPoly n P).coeff (Finsupp.mapDomain Sum.swap s) = star (P.coeff s) := by
  rw [conjPoly_eq_rename_map, coeff_rename_mapDomain _ sum_swap_injective, coeff_map,
    starRingEnd_apply]
/-- A polynomial `P ∈ MvPolynomial (Fin n ⊕ Fin n) ℂ` is **Hermitian** if `conjPoly n P = P`. -/
def IsHermitianPoly (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop := conjPoly n P = P
/-- Unfolding lemma for `MvPolynomial.IsHermitianPoly`. -/
theorem isHermitianPoly_def (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    IsHermitianPoly P = (conjPoly n P = P) := rfl
@[simp, grind =] theorem isHermitianPoly_iff {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    IsHermitianPoly P ↔ conjPoly n P = P := Iff.rfl
/-- A polynomial is Hermitian if and only if its values along `(z, star z)` are all real. -/
theorem isHermitianPoly_iff_forall_im_evalConj_eq_zero {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    IsHermitianPoly P ↔ ∀ z : Fin n → ℂ, (evalConj z P).im = 0 := by
  rw [isHermitianPoly_iff]
  exact ⟨fun h z ↦ Complex.conj_eq_iff_im.mp (by rw [← Complex.star_def, ← evalConj_conjPoly, h]),
    fun h ↦ eq_of_forall_evalConj_eq fun z ↦ by
      rw [evalConj_conjPoly, Complex.star_def, Complex.conj_eq_iff_im.mpr (h z)]⟩

/-- The zero polynomial is Hermitian. -/
theorem isHermitianPoly_zero :
    IsHermitianPoly (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by rw [isHermitianPoly_iff, map_zero]
/-- The constant polynomial `1` is Hermitian. -/
theorem isHermitianPoly_one :
    IsHermitianPoly (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by rw [isHermitianPoly_iff, map_one]
/-- Real constants are Hermitian polynomials. -/
theorem isHermitianPoly_ofReal_C (r : ℝ) :
    IsHermitianPoly (C (r : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  isHermitianPoly_iff_forall_im_evalConj_eq_zero.mpr fun _ ↦ by simp
/-- Sums of Hermitian polynomials are Hermitian. -/
theorem IsHermitianPoly.add {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianPoly P) (hQ : IsHermitianPoly Q) : IsHermitianPoly (P + Q) := by
  rw [isHermitianPoly_iff, map_add, hP, hQ]
/-- Negatives of Hermitian polynomials are Hermitian. -/
theorem IsHermitianPoly.neg {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : IsHermitianPoly P) :
    IsHermitianPoly (-P) := by rw [isHermitianPoly_iff, map_neg, hP]
/-- Differences of Hermitian polynomials are Hermitian. -/
theorem IsHermitianPoly.sub {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianPoly P) (hQ : IsHermitianPoly Q) : IsHermitianPoly (P - Q) := by
  rw [isHermitianPoly_iff, map_sub, hP, hQ]
/-- Products of Hermitian polynomials are Hermitian. -/
theorem IsHermitianPoly.mul {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianPoly P) (hQ : IsHermitianPoly Q) : IsHermitianPoly (P * Q) := by
  rw [isHermitianPoly_iff, map_mul, hP, hQ]
/-- Finite sums of Hermitian polynomials are Hermitian. -/
theorem IsHermitianPoly.sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hf : ∀ i ∈ s, IsHermitianPoly (f i)) : IsHermitianPoly (∑ i ∈ s, f i) := by
  rw [isHermitianPoly_iff, map_sum]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi
/-- Coefficient conjugate-symmetry of a Hermitian polynomial under swapping variables. -/
theorem IsHermitianPoly.coeff_swap {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : IsHermitianPoly P)
    (s : (Fin n ⊕ Fin n) →₀ ℕ) : P.coeff (Finsupp.mapDomain Sum.swap s) = star (P.coeff s) := by
  rw [← coeff_conjPoly, hP]
/-- Any nonzero `(j, k)`-bihomogeneous Hermitian polynomial has equal bidegrees `j = k`. -/
theorem IsHermitianPoly.eq_of_isBihomogeneous {j k : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianPoly P) (hne : P ≠ 0) (hbi : IsBihomogeneous j k P) : j = k := by
  obtain ⟨s, hs⟩ := support_nonempty.mpr hne
  exact (hbi s hs).1.symm.trans ((hP ▸ isBihomogeneous_conjPoly hbi) s hs).1
end EvalConjAndHermitian

/-! ### Section 2: Hermitian form polynomials and Hermitian squares -/

section FormPolyAndSq

variable {n : ℕ}

/-- The `(1, 1)`-bihomogeneous polynomial associated to a sesquilinear form
`B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ`. -/
def hermitianFormPoly (B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, C (B (Pi.single j 1) (Pi.single i 1)) * X (Sum.inl i) * X (Sum.inr j)
/-- Unfolding lemma for `MvPolynomial.hermitianFormPoly`. -/
theorem hermitianFormPoly_def (B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    hermitianFormPoly B =
      ∑ i : Fin n, ∑ j : Fin n,
        C (B (Pi.single j 1) (Pi.single i 1)) * X (Sum.inl i) * X (Sum.inr j) := rfl
/-- Evaluation of `hermitianFormPoly B` at `(z, star w)` recovers `B w z`. -/
theorem eval_hermitianFormPoly (B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (z w : Fin n → ℂ) : eval (Sum.elim z (star w)) (hermitianFormPoly B) = B w z := by
  rw [hermitianFormPoly_def]; simp_rw [map_sum]
  conv_rhs => rw [pi_eq_sum_single w, pi_eq_sum_single z, LinearMap.map_sum₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, Pi.star_apply,
      LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
      RingHom.id_apply]; ring
@[simp] theorem evalConj_hermitianFormPoly
    (B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) (z : Fin n → ℂ) :
    evalConj z (hermitianFormPoly B) = B z z := eval_hermitianFormPoly B z z
/-- Every `hermitianFormPoly B` is `(1, 1)`-bihomogeneous. -/
theorem isBihomogeneous_hermitianFormPoly
    (B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    IsBihomogeneous 1 1 (hermitianFormPoly B) := by
  rw [hermitianFormPoly_def, ← mem_bihomogeneousSubmodule_iff]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    mem_bihomogeneousSubmodule_iff.mpr <| by
      simpa using ((isBihomogeneous_C n _).mul (isBihomogeneous_X_inl i)).mul
        (isBihomogeneous_X_inr j)
/-- The polynomial of a Hermitian sesquilinear form `B.IsSymm` is a Hermitian polynomial. -/
theorem isHermitianPoly_hermitianFormPoly
    {B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ} (hB : B.IsSymm) :
    IsHermitianPoly (hermitianFormPoly B) :=
  isHermitianPoly_iff_forall_im_evalConj_eq_zero.mpr fun z ↦ by
    rw [evalConj_hermitianFormPoly]; exact hB.im_apply_self z
/-- The positive definite Hermitian form of signature `(m, 0, 0)` yields `normSqPoly m`. -/
theorem hermitianFormPoly_indefiniteHermitianForm_zero (m : ℕ) :
    hermitianFormPoly (LinearMap.indefiniteHermitianForm m 0 0) = normSqPoly m := by
  rw [hermitianFormPoly_def, normSqPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_eq_single i
    (fun j _ hji ↦ by
      rw [LinearMap.indefiniteHermitianForm_single_of_ne m 0 0 hji, map_zero, zero_mul, zero_mul])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
  rw [LinearMap.indefiniteHermitianForm_single_self_of_lt m 0 0 i.isLt, map_one, one_mul]
/-- `hermitianFormPoly B = 0` if and only if `B = 0`. -/
theorem hermitianFormPoly_eq_zero_iff
    {B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ} :
    hermitianFormPoly B = 0 ↔ B = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ ?_,
    fun h ↦ by subst h; simp [hermitianFormPoly_def]⟩
  rw [← eval_hermitianFormPoly B z w, h, map_zero]; rfl
/-- `hermitianFormPoly (indefiniteHermitianForm r s t)` is nonzero whenever `1 ≤ r + s`. -/
theorem hermitianFormPoly_indefiniteHermitianForm_ne_zero {r s t : ℕ} (h : 1 ≤ r + s) :
    hermitianFormPoly (LinearMap.indefiniteHermitianForm r s t) ≠ 0 := by
  rw [ne_eq, hermitianFormPoly_eq_zero_iff]; intro h0
  let i₀ : Fin (r + s + t) := ⟨0, by omega⟩
  have hv := congrArg (fun f ↦ f (Pi.single i₀ 1) (Pi.single i₀ 1)) h0
  by_cases hr : 0 < r
  · rw [LinearMap.indefiniteHermitianForm_single_self_of_lt r s t hr] at hv; norm_num at hv
  · rw [LinearMap.indefiniteHermitianForm_single_self_of_le_of_lt r s t (by omega)
      (by dsimp [i₀]; omega)] at hv; norm_num at hv
/-- The **Hermitian square** `|h(z)|² = h(z) * conj(h)(w)` of `h : MvPolynomial (Fin n) ℂ`. -/
def hermitianSq (h : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  rename Sum.inl h * rename Sum.inr (map (starRingEnd ℂ) h)
/-- Unfolding lemma for `MvPolynomial.hermitianSq`. -/
theorem hermitianSq_def (h : MvPolynomial (Fin n) ℂ) :
    hermitianSq h = rename Sum.inl h * rename Sum.inr (map (starRingEnd ℂ) h) := rfl
/-- Evaluation of `hermitianSq h` at `(z, star w)` equals `eval z h * star (eval w h)`. -/
theorem eval_hermitianSq (h : MvPolynomial (Fin n) ℂ) (z w : Fin n → ℂ) :
    eval (Sum.elim z (star w)) (hermitianSq h) = eval z h * star (eval w h) := by
  rw [hermitianSq_def, map_mul, eval_rename, eval_rename]
  change eval z h * eval (star w) (map (starRingEnd ℂ) h) = _
  rw [eval_map_star, star_star]
@[simp] theorem evalConj_hermitianSq (h : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    evalConj z (hermitianSq h) = (Complex.normSq (eval z h) : ℂ) := by
  change eval (Sum.elim z (star z)) (hermitianSq h) = _
  rw [eval_hermitianSq, Complex.star_def, Complex.mul_conj]
/-- Every Hermitian square is a Hermitian polynomial. -/
theorem isHermitianPoly_hermitianSq (h : MvPolynomial (Fin n) ℂ) :
    IsHermitianPoly (hermitianSq h) :=
  isHermitianPoly_iff_forall_im_evalConj_eq_zero.mpr fun z ↦ by
    rw [evalConj_hermitianSq, Complex.ofReal_im]
@[simp] theorem hermitianSq_zero : hermitianSq (0 : MvPolynomial (Fin n) ℂ) = 0 := by
  simp [hermitianSq_def]
/-- Multiplicativity of `hermitianSq`. -/
theorem hermitianSq_mul (f g : MvPolynomial (Fin n) ℂ) :
    hermitianSq (f * g) = hermitianSq f * hermitianSq g := by
  simp only [hermitianSq_def, map_mul]; ring
@[simp] theorem hermitianSq_X (i : Fin n) :
    hermitianSq (X i : MvPolynomial (Fin n) ℂ) = X (Sum.inl i) * X (Sum.inr i) := by
  simp [hermitianSq_def]
/-- If `h` is homogeneous of degree `d`, then `hermitianSq h` is `(d, d)`-bihomogeneous. -/
theorem IsHomogeneous.isBihomogeneous_hermitianSq {d : ℕ} {h : MvPolynomial (Fin n) ℂ}
    (hh : h.IsHomogeneous d) : IsBihomogeneous d d (hermitianSq h) := by
  have hdeg {q : MvPolynomial (Fin n) ℂ} (hq : q.IsHomogeneous d) {α : Fin n →₀ ℕ}
      (hα : α ∈ q.support) : ∑ r : Fin n, α r = d := by
    have h1 : Finsupp.weight (fun _ ↦ (1 : ℕ)) α = d := hq (mem_support_iff.mp hα)
    rwa [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h1
  have hinl : IsBihomogeneous d 0 (rename Sum.inl h) := fun s hs ↦ by
    rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hs
    obtain ⟨α, hα, rfl⟩ := hs
    refine ⟨(Finset.sum_congr rfl fun r _ ↦
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective α r).trans (hdeg hh hα),
      Finset.sum_eq_zero fun r _ ↦
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ ↦ by cases h⟩
  have hinr : IsBihomogeneous 0 d (rename Sum.inr (map (starRingEnd ℂ) h)) := fun s hs ↦ by
    rw [support_rename_of_injective Sum.inr_injective, Finset.mem_image] at hs
    obtain ⟨α, hα, rfl⟩ := hs
    refine ⟨Finset.sum_eq_zero fun r _ ↦
        Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_, h⟩ ↦ by cases h), ?_⟩
    exact (Finset.sum_congr rfl fun r _ ↦
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective α r).trans
      (hdeg (hh.map (starRingEnd ℂ)) hα)
  rw [hermitianSq_def]; simpa using hinl.mul hinr
end FormPolyAndSq

/-! ### Section 3: Holomorphic slices, Hermitian rank, and signed-SOS diagonalization -/

section SliceSpanRank

variable {n : ℕ}

/-- The **holomorphic slice** of `P ∈ MvPolynomial (Fin n ⊕ Fin n) ℂ` at `w : Fin n → ℂ`. -/
def holoSlice (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (w : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  aeval (Sum.elim X (fun i ↦ C (w i))) P
/-- Unfolding lemma for `MvPolynomial.holoSlice`. -/
theorem holoSlice_def (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (w : Fin n → ℂ) :
    holoSlice P w = aeval (Sum.elim X (fun i ↦ C (w i))) P := rfl
@[simp] theorem holoSlice_zero (w : Fin n → ℂ) :
    holoSlice (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) w = 0 := map_zero _
@[simp] theorem holoSlice_add (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (w : Fin n → ℂ) :
    holoSlice (P + Q) w = holoSlice P w + holoSlice Q w := map_add _ P Q
@[simp] theorem holoSlice_sub (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (w : Fin n → ℂ) :
    holoSlice (P - Q) w = holoSlice P w - holoSlice Q w := map_sub _ P Q
@[simp] theorem holoSlice_neg (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (w : Fin n → ℂ) :
    holoSlice (-P) w = -holoSlice P w := map_neg _ P
@[simp] theorem holoSlice_mul (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (w : Fin n → ℂ) :
    holoSlice (P * Q) w = holoSlice P w * holoSlice Q w := map_mul _ P Q
@[simp] theorem holoSlice_smul (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (w : Fin n → ℂ) :
    holoSlice (c • P) w = c • holoSlice P w := map_smul _ c P
@[simp] theorem holoSlice_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (w : Fin n → ℂ) : holoSlice (∑ i ∈ s, f i) w = ∑ i ∈ s, holoSlice (f i) w := map_sum _ f s
/-- Evaluation of `holoSlice P w` at `z` equals `eval (Sum.elim z w) P`. -/
theorem eval_holoSlice (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z w : Fin n → ℂ) :
    eval z (holoSlice P w) = eval (Sum.elim z w) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [holoSlice_def] | add A B hA hB => simp [hA, hB]
  | mul_X A s hA =>
    rw [holoSlice_mul, map_mul, map_mul, hA]; congr 1; cases s <;> simp [holoSlice_def]
/-- Holomorphic slice of `hermitianSq h` at `w`. -/
theorem holoSlice_hermitianSq (h : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) :
    holoSlice (hermitianSq h) w = eval w (map (starRingEnd ℂ) h) • h := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_holoSlice, smul_eq_C_mul, map_mul, eval_C]
  conv_lhs => rw [← star_star w, eval_hermitianSq]
  rw [eval_map_star, mul_comm]
private lemma holoSlice_eq_zero_iff {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    (∀ w : Fin n → ℂ, holoSlice P w = 0) ↔ P = 0 := by
  refine ⟨fun h ↦ MvPolynomial.funext fun x ↦ ?_, fun h w ↦ by rw [h, holoSlice_zero]⟩
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext s; cases s <;> rfl
  rw [hx, ← eval_holoSlice, h, map_zero, map_zero]
/-- The **Hermitian span** of `P`: the `ℂ`-subspace of `MvPolynomial (Fin n) ℂ` spanned by all
holomorphic slices `holoSlice P w`. -/
def hermitianSpan (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
  Submodule.span ℂ (Set.range (holoSlice P))
/-- Unfolding lemma for `MvPolynomial.hermitianSpan`. -/
theorem hermitianSpan_def (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    hermitianSpan P = Submodule.span ℂ (Set.range (holoSlice P)) := rfl

private lemma holoSlice_monomial (s : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) (w : Fin n → ℂ) :
    holoSlice (monomial s c) w =
      (c * (Finsupp.sumFinsuppEquivProdFinsupp s).2.prod (fun i e ↦ w i ^ e)) •
        monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 1 := by
  refine MvPolynomial.funext fun z ↦ ?_
  rw [eval_holoSlice, smul_eq_C_mul, map_mul, eval_C, eval_monomial, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.fst_sumFinsuppEquivProdFinsupp,
    Finsupp.snd_sumFinsuppEquivProdFinsupp]; ring

/-- `hermitianSpan P` is finite-dimensional over `ℂ`. -/
instance finiteDimensional_hermitianSpan (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    FiniteDimensional ℂ (hermitianSpan P) := by
  classical
  let T : Finset (MvPolynomial (Fin n) ℂ) :=
    P.support.image fun s ↦ monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 (1 : ℂ)
  have hle : hermitianSpan P ≤ Submodule.span ℂ (T : Set (MvPolynomial (Fin n) ℂ)) := by
    rw [hermitianSpan_def, Submodule.span_le]; rintro _ ⟨w, rfl⟩
    rw [P.as_sum, holoSlice_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_; rw [holoSlice_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))
  have : FiniteDimensional ℂ (Submodule.span ℂ (T : Set (MvPolynomial (Fin n) ℂ))) :=
    FiniteDimensional.span_of_finite ℂ T.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

/-- The **Hermitian rank** of `P`: `Module.finrank ℂ (hermitianSpan P)`. -/
def hermitianRank (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℕ := Module.finrank ℂ (hermitianSpan P)

/-- Unfolding lemma for `MvPolynomial.hermitianRank`. -/
theorem hermitianRank_def (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    hermitianRank P = Module.finrank ℂ (hermitianSpan P) := rfl

@[simp] theorem hermitianRank_zero : hermitianRank (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
  have hbot : hermitianSpan (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = ⊥ := by
    rw [hermitianSpan_def, Submodule.span_eq_bot]; rintro _ ⟨w, rfl⟩; exact holoSlice_zero w
  rw [hermitianRank_def, hbot, finrank_bot]

/-- `hermitianRank P = 0` if and only if `P = 0`. -/
theorem hermitianRank_eq_zero_iff {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    hermitianRank P = 0 ↔ P = 0 := by
  rw [hermitianRank_def, Submodule.finrank_eq_zero, hermitianSpan_def, Submodule.span_eq_bot,
    ← holoSlice_eq_zero_iff]; simp

/-- `0 < hermitianRank P` if and only if `P ≠ 0`. -/
theorem hermitianRank_pos_iff {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    0 < hermitianRank P ↔ P ≠ 0 := by rw [Nat.pos_iff_ne_zero, ne_eq, hermitianRank_eq_zero_iff]

/-- In any signed-SOS representation `P = ∑ i, |hPos i|² - ∑ j, |hNeg j|²`, `hermitianSpan P` is
contained in the span of `Sum.elim hPos hNeg`. -/
theorem hermitianSpan_le_span_of_signedSOS {p q : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {hPos : Fin p → MvPolynomial (Fin n) ℂ} {hNeg : Fin q → MvPolynomial (Fin n) ℂ}
    (hP : P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j)) :
    hermitianSpan P ≤ Submodule.span ℂ (Set.range (Sum.elim hPos hNeg)) := by
  rw [hermitianSpan_def, Submodule.span_le]; rintro _ ⟨w, rfl⟩
  rw [hP, holoSlice_sub, holoSlice_sum, holoSlice_sum]
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun i _ ↦ by
      rw [holoSlice_hermitianSq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
    (Submodule.sum_mem _ fun j _ ↦ by
      rw [holoSlice_hermitianSq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))

/-- If `P = ∑ i, |hPos i|² - ∑ j, |hNeg j|²` with `Sum.elim hPos hNeg` linearly independent, then
`hermitianSpan P = Submodule.span ℂ (Set.range (Sum.elim hPos hNeg))`. -/
theorem hermitianSpan_eq_span_of_signedSOS {p q : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {hPos : Fin p → MvPolynomial (Fin n) ℂ} {hNeg : Fin q → MvPolynomial (Fin n) ℂ}
    (hli : LinearIndependent ℂ (Sum.elim hPos hNeg))
    (hP : P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j)) :
    hermitianSpan P = Submodule.span ℂ (Set.range (Sum.elim hPos hNeg)) := by
  refine le_antisymm (hermitianSpan_le_span_of_signedSOS hP) ?_
  rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; by_contra hk
  obtain ⟨φ, hφk, hker⟩ := Submodule.exists_le_ker_of_notMem hk
  let c : Fin p ⊕ Fin q → ℂ :=
    Sum.elim (fun i ↦ star (φ (hPos i))) (fun j ↦ -star (φ (hNeg j)))
  have hcomb : ∑ x : Fin p ⊕ Fin q, c x • Sum.elim hPos hNeg x = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    have hmem : holoSlice P (star z) ∈ hermitianSpan P := Submodule.subset_span ⟨star z, rfl⟩
    have h0 := congrArg star (LinearMap.mem_ker.mp (hker hmem))
    rw [hP, holoSlice_sub, holoSlice_sum, holoSlice_sum, map_sub, map_sum, map_sum, star_zero,
      star_sub, star_sum, star_sum] at h0
    rw [map_sum, Fintype.sum_sum_type, map_zero]
    simp only [c, Sum.elim_inl, Sum.elim_inr, smul_eq_C_mul, map_mul, eval_C, neg_mul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg]
    convert h0 using 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [holoSlice_hermitianSq, map_smul, smul_eq_mul, star_mul', eval_map_star, star_star,
        star_star, mul_comm]
  have hc0 : ∀ x, c x = 0 := (Fintype.linearIndependent_iff.mp hli) c hcomb
  cases k with
  | inl i => exact hφk (star_eq_zero.mp (hc0 (Sum.inl i)))
  | inr j => exact hφk (star_eq_zero.mp (neg_eq_zero.mp (hc0 (Sum.inr j))))

/-- If `P = ∑ i, |hPos i|² - ∑ j, |hNeg j|²` with `Sum.elim hPos hNeg` linearly independent, then
`hermitianRank P = p + q`. -/
theorem hermitianRank_eq_of_signedSOS {p q : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {hPos : Fin p → MvPolynomial (Fin n) ℂ} {hNeg : Fin q → MvPolynomial (Fin n) ℂ}
    (hli : LinearIndependent ℂ (Sum.elim hPos hNeg))
    (hP : P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j)) :
    hermitianRank P = p + q := by
  rw [hermitianRank_def, hermitianSpan_eq_span_of_signedSOS hli hP, finrank_span_eq_card hli,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Upper bounds on `hermitianRank P` from any signed-SOS representation. -/
theorem hermitianRank_le_of_signedSOS {p q : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {hPos : Fin p → MvPolynomial (Fin n) ℂ} {hNeg : Fin q → MvPolynomial (Fin n) ℂ}
    (hP : P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j)) :
    hermitianRank P ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (Sum.elim hPos hNeg))) ∧
      hermitianRank P ≤ p + q := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (Sum.elim hPos hNeg))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h1 : hermitianRank P ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range (Sum.elim hPos hNeg))) :=
    Submodule.finrank_mono (hermitianSpan_le_span_of_signedSOS hP)
  have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range (Sum.elim hPos hNeg))) ≤ p + q := by
    rw [← Fintype.range_linearCombination ℂ (Sum.elim hPos hNeg)]
    simpa [Fintype.card_sum, Fintype.card_fin] using
      LinearMap.finrank_range_le (Fintype.linearCombination ℂ (Sum.elim hPos hNeg))
  exact ⟨h1, h1.trans h2⟩

/-- The Hermitian rank of `normSqPoly m` equals `m`. -/
@[simp] theorem hermitianRank_normSqPoly (m : ℕ) : hermitianRank (normSqPoly m) = m := by
  have hP : normSqPoly m = ∑ i : Fin m, hermitianSq (X i) -
      ∑ j : Fin 0, hermitianSq (Fin.elim0 j : MvPolynomial (Fin m) ℂ) := by simp [normSqPoly_def]
  have hli : LinearIndependent ℂ
      (Sum.elim (X : Fin m → MvPolynomial (Fin m) ℂ) (Fin.elim0 : Fin 0 → _)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg x
    cases x with
    | inr j => exact j.elim0
    | inl i =>
      have h0 := congrArg (eval (Pi.single i (1 : ℂ))) hg
      rw [map_sum, Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero, map_zero,
        Finset.sum_eq_single i] at h0
      · simpa [smul_eq_C_mul] using h0
      · intro k _ hki; simp [smul_eq_C_mul, Pi.single_eq_of_ne hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  simpa using hermitianRank_eq_of_signedSOS hli hP

private lemma mapDomain_swap_pair (α β : Fin n →₀ ℕ) :
    Finsupp.mapDomain Sum.swap (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (β, α) := by
  ext s; cases s <;> simp

private lemma sum_fin_split_sign {p q t : ℕ} (F : Fin (p + q + t) → ℂ) :
    ∑ k : Fin (p + q + t),
        (if k.val < p then (1 : ℂ) else if k.val < p + q then -1 else 0) * F k =
      ∑ i : Fin p, F ⟨i.val, by omega⟩ - ∑ j : Fin q, F ⟨p + j.val, by omega⟩ := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have ht : ∑ k : Fin t, (if (Fin.natAdd (p + q) k).val < p then (1 : ℂ)
      else if (Fin.natAdd (p + q) k).val < p + q then -1 else 0) * F (Fin.natAdd (p + q) k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right (show ¬ (Fin.natAdd (p + q) k).val < p by simp; omega),
        ite_eq_right (show ¬ (Fin.natAdd (p + q) k).val < p + q by simp), zero_mul]
  rw [ht, add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceIte, one_mul]; rfl
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ite_eq_right (show ¬ (Fin.castAdd t (Fin.natAdd p j)).val < p by simp),
        ite_eq_left (show (Fin.castAdd t (Fin.natAdd p j)).val < p + q by simp), neg_one_mul]; rfl

private lemma exists_signedSOS_of_support_subset {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianPoly P) (S : Finset (Fin n →₀ ℕ))
    (hS : ∀ s ∈ P.support, (Finsupp.sumFinsuppEquivProdFinsupp s).1 ∈ S ∧
      (Finsupp.sumFinsuppEquivProdFinsupp s).2 ∈ S) :
    ∃ (p q : ℕ) (hPos : Fin p → MvPolynomial (Fin n) ℂ) (hNeg : Fin q → MvPolynomial (Fin n) ℂ),
      LinearIndependent ℂ (Sum.elim hPos hNeg) ∧ (∀ i, (hPos i).support ⊆ S) ∧
      (∀ j, (hNeg j).support ⊆ S) ∧
      P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j) ∧ p + q = hermitianRank P := by
  classical
  let pair (α β : Fin n →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)
  let H : (S → ℂ) →ₛₗ[starRingEnd ℂ] (S → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun x y ↦ ∑ α : S, ∑ β : S, P.coeff (pair α.val β.val) * star (x β) * y α)
      (fun _ _ _ ↦ by
        simp only [Pi.add_apply, star_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hH_symm : H.IsSymm := ⟨fun x y ↦ by
    change star (∑ α : S, ∑ β : S, P.coeff (pair α.val β.val) * star (x β) * y α) =
      ∑ α : S, ∑ β : S, P.coeff (pair α.val β.val) * star (y β) * x α
    simp only [star_sum, star_mul', star_star]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← hP.coeff_swap (pair β.val α.val), mapDomain_swap_pair]; ring⟩
  obtain ⟨p, q, t, e, he⟩ := hH_symm.exists_hasHermitianSignature
  let f : (S → ℂ) ≃ₗ[ℂ] (Fin (p + q + t) → ℂ) := e.symm
  have hf_eq (x y : S → ℂ) : H x y = LinearMap.indefiniteHermitianForm p q t (f x) (f y) := by
    simpa [f] using he (f x) (f y)
  let g (k : Fin (p + q + t)) : MvPolynomial (Fin n) ℂ :=
    ∑ α : S, monomial α.val (f (Pi.single α 1) k)
  let hPos (i : Fin p) := g ⟨i.val, by omega⟩
  let hNeg (j : Fin q) := g ⟨p + j.val, by omega⟩
  have hcoeff_g (k : Fin (p + q + t)) (α : S) : (g k).coeff α.val = f (Pi.single α 1) k := by
    simp only [g, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single α (fun β _ h ↦ by simp [h.symm])
      (fun h ↦ (h (Finset.mem_univ α)).elim)]; simp
  have hsupp_g (k : Fin (p + q + t)) : (g k).support ⊆ S := fun α hα ↦ by
    by_contra hnot; refine (mem_support_iff.mp hα) ?_
    simp only [g, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun h : α = β.val ↦ hnot (h.symm ▸ β.property)
  have hli_g : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]; intro c hc k₀
    have hα0 (α : S) : ∑ k, c k * f (Pi.single α 1) k = 0 := by
      have h0 := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff α.val) hc
      simpa only [coeff_sum, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hcoeff_g, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
        Pi.zero_apply] using h0
    have hall (y : S → ℂ) : ∑ k, c k * f y k = 0 := by
      conv_lhs => rw [pi_eq_sum_single y, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun α _ ↦ by
        rw [show ∑ k, c k * (y α * f (Pi.single α 1) k) =
            y α * ∑ k, c k * f (Pi.single α 1) k from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hα0 α, mul_zero]
    have hv := hall (f.symm (Pi.single k₀ 1))
    rw [f.apply_symm_apply, Finset.sum_eq_single k₀ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun h ↦ (h (Finset.mem_univ k₀)).elim)] at hv
    simpa using hv
  let idx : Fin p ⊕ Fin q → Fin (p + q + t) :=
    Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨p + j.val, by omega⟩)
  have hinj : Function.Injective idx := by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [idx, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  have hli : LinearIndependent ℂ (Sum.elim hPos hNeg) := by
    have hcomp : Sum.elim hPos hNeg = g ∘ idx := _root_.funext fun x ↦ by cases x <;> rfl
    rw [hcomp]; exact hli_g.comp idx hinj
  have hdecomp : P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j) := by
    refine MvPolynomial.funext fun x ↦ ?_
    let z : Fin n → ℂ := x ∘ Sum.inl; let w : Fin n → ℂ := star (x ∘ Sum.inr)
    have hx : x = Sum.elim z (star w) := by ext s; cases s <;> simp [z, w]
    rw [hx]
    let vx : S → ℂ := fun β ↦ eval w (monomial β.val 1)
    let vy : S → ℂ := fun α ↦ eval z (monomial α.val 1)
    have hP_eq_H : eval (Sum.elim z (star w)) P = H vx vy := by
      change eval (Sum.elim z (star w)) P =
        ∑ α : S, ∑ β : S, P.coeff (pair α.val β.val) * star (vx β) * vy α
      have hterm (α β : Fin n →₀ ℕ) :
          P.coeff (pair α β) * star (eval w (monomial β 1)) * eval z (monomial α 1) =
            eval (Sum.elim z (star w)) (monomial (pair α β) (P.coeff (pair α β))) := by
        simp only [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, star_prod, star_pow]
        have h1 (i : Fin n) : pair α β (Sum.inl i) = α i := by simp [pair]
        have h2 (i : Fin n) : pair α β (Sum.inr i) = β i := by simp [pair]
        simp only [h1, h2]; ring
      let T := (S ×ˢ S).map ⟨fun ab ↦ pair ab.1 ab.2, fun _ _ h ↦
        Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h⟩
      have hsub : P.support ⊆ T := fun s hs ↦ Finset.mem_map.mpr
        ⟨Finsupp.sumFinsuppEquivProdFinsupp s, Finset.mem_product.mpr (hS s hs),
          Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply s⟩
      calc eval (Sum.elim z (star w)) P
          = ∑ s ∈ P.support, eval (Sum.elim z (star w)) (monomial s (P.coeff s)) := by
            conv_lhs => rw [P.as_sum, map_sum]
        _ = ∑ s ∈ T, eval (Sum.elim z (star w)) (monomial s (P.coeff s)) :=
            Finset.sum_subset hsub fun s _ hs ↦ by
              rw [notMem_support_iff.mp hs, monomial_zero, map_zero]
        _ = ∑ α ∈ S, ∑ β ∈ S,
              eval (Sum.elim z (star w)) (monomial (pair α β) (P.coeff (pair α β))) := by
            rw [Finset.sum_map, Finset.sum_product]; rfl
        _ = _ := by simp only [← Finset.sum_coe_sort S, vx, vy, hterm]
    have hfg (u : Fin n → ℂ) (k : Fin (p + q + t)) :
        f (fun α : S ↦ eval u (monomial α.val 1)) k = eval u (g k) := by
      conv_lhs => rw [pi_eq_sum_single (fun α : S ↦ eval u (monomial α.val 1)), map_sum]
      simp only [g, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
        eval_monomial, one_mul, mul_comm]
    rw [hP_eq_H, hf_eq vx vy, LinearMap.indefiniteHermitianForm_apply, map_sub, map_sum, map_sum]
    have hprod (k : Fin (p + q + t)) :
        (if k.val < p then (1 : ℂ) else if k.val < p + q then -1 else 0) * star (f vx k) * f vy k =
          (if k.val < p then (1 : ℂ) else if k.val < p + q then -1 else 0) *
            (eval z (g k) * star (eval w (g k))) := by rw [hfg w k, hfg z k]; ring
    simp_rw [hprod, sum_fin_split_sign, eval_hermitianSq]; rfl
  exact ⟨p, q, hPos, hNeg, hli, fun i ↦ hsupp_g _, fun j ↦ hsupp_g _, hdecomp,
    (hermitianRank_eq_of_signedSOS hli hdecomp).symm⟩

/-- **Signed-SOS diagonalization**: every Hermitian polynomial `P` decomposes as
`∑ i : Fin p, hermitianSq (hPos i) - ∑ j : Fin q, hermitianSq (hNeg j)` with `Sum.elim hPos hNeg`
linearly independent and `p + q = hermitianRank P`. -/
theorem IsHermitianPoly.exists_signedSOS_decomposition {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianPoly P) :
    ∃ (p q : ℕ) (hPos : Fin p → MvPolynomial (Fin n) ℂ) (hNeg : Fin q → MvPolynomial (Fin n) ℂ),
      LinearIndependent ℂ (Sum.elim hPos hNeg) ∧
      P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j) ∧ p + q = hermitianRank P := by
  classical
  let S := P.support.image (fun s ↦ (Finsupp.sumFinsuppEquivProdFinsupp s).1) ∪
    P.support.image (fun s ↦ (Finsupp.sumFinsuppEquivProdFinsupp s).2)
  obtain ⟨p, q, hPos, hNeg, hli, _, _, hdecomp, hrank⟩ := exists_signedSOS_of_support_subset hP S
    fun s hs ↦ ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)⟩
  exact ⟨p, q, hPos, hNeg, hli, hdecomp, hrank⟩

/-- **Homogeneous signed-SOS diagonalization**: every `(d, d)`-bihomogeneous Hermitian polynomial
`P` admits a minimal signed-SOS decomposition whose summands are all homogeneous of degree `d`. -/
theorem IsHermitianPoly.exists_homogeneous_signedSOS_decomposition {d : ℕ}
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : IsHermitianPoly P) (hbi : IsBihomogeneous d d P) :
    ∃ (p q : ℕ) (hPos : Fin p → MvPolynomial (Fin n) ℂ) (hNeg : Fin q → MvPolynomial (Fin n) ℂ),
      LinearIndependent ℂ (Sum.elim hPos hNeg) ∧ (∀ i, (hPos i).IsHomogeneous d) ∧
      (∀ j, (hNeg j).IsHomogeneous d) ∧
      P = ∑ i, hermitianSq (hPos i) - ∑ j, hermitianSq (hNeg j) ∧ p + q = hermitianRank P := by
  classical
  let S := P.support.image (fun s ↦ (Finsupp.sumFinsuppEquivProdFinsupp s).1) ∪
    P.support.image (fun s ↦ (Finsupp.sumFinsuppEquivProdFinsupp s).2)
  have hSdeg : ∀ α ∈ S, Finsupp.weight (fun _ ↦ (1 : ℕ)) α = d := fun α hα ↦ by
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
    rcases Finset.mem_union.mp hα with h1 | h2
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1; simpa [holoDeg_def] using (hbi s hs).1
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2; simpa [antiHoloDeg_def] using (hbi s hs).2
  obtain ⟨p, q, hPos, hNeg, hli, hsuppPos, hsuppNeg, hdecomp, hrank⟩ :=
    exists_signedSOS_of_support_subset hP S fun s hs ↦
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩),
       Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)⟩
  exact ⟨p, q, hPos, hNeg, hli, fun i α hα ↦ hSdeg α (hsuppPos i (mem_support_iff.mpr hα)),
    fun j α hα ↦ hSdeg α (hsuppNeg j (mem_support_iff.mpr hα)), hdecomp, hrank⟩

private lemma linearIndependent_hermitianCross {ι : Type*} [Fintype ι]
    {f : ι → MvPolynomial (Fin n) ℂ} (hli : LinearIndependent ℂ f) {A : ι → ι → ℂ}
    (hA : ∑ i, ∑ j, A i j •
      (rename Sum.inl (f i) * rename Sum.inr (map (starRingEnd ℂ) (f j))) = 0) :
    ∀ i j, A i j = 0 := by
  have hslice (w : Fin n → ℂ) : ∀ i, ∑ j, A i j * eval w (map (starRingEnd ℂ) (f j)) = 0 := by
    have h0 := congrArg (fun Q ↦ holoSlice Q w) hA
    rw [holoSlice_zero, holoSlice_sum] at h0
    have hterm (i : ι) :
        holoSlice (∑ j, A i j •
          (rename Sum.inl (f i) * rename Sum.inr (map (starRingEnd ℂ) (f j)))) w =
          (∑ j, A i j * eval w (map (starRingEnd ℂ) (f j))) • f i := by
      rw [holoSlice_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [holoSlice_smul, holoSlice_mul, mul_smul]
      have hL : holoSlice (rename Sum.inl (f i)) w = f i := MvPolynomial.funext fun z ↦ by
        rw [eval_holoSlice, eval_rename]; rfl
      have hR : holoSlice (rename Sum.inr (map (starRingEnd ℂ) (f j))) w =
          C (eval w (map (starRingEnd ℂ) (f j))) := MvPolynomial.funext fun z ↦ by
        rw [eval_holoSlice, eval_rename, eval_C]; rfl
      rw [hL, hR, mul_comm, ← smul_eq_C_mul]
    simp_rw [hterm] at h0; exact (Fintype.linearIndependent_iff.mp hli) _ h0
  intro i j
  have hcomb : ∑ k, star (A i k) • f k = 0 := MvPolynomial.funext fun z ↦ by
    have hz := congrArg star (hslice (star z) i)
    simp only [star_zero, star_sum, star_mul', eval_map_star, star_star] at hz
    rw [map_sum, map_zero]; convert hz using 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_C_mul, map_mul, eval_C, mul_comm]
  exact star_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli) _ hcomb j)

private lemma signedSOS_transition {p₁ q₁ p₂ q₂ : ℕ}
    {hPos₁ : Fin p₁ → MvPolynomial (Fin n) ℂ} {hNeg₁ : Fin q₁ → MvPolynomial (Fin n) ℂ}
    {hPos₂ : Fin p₂ → MvPolynomial (Fin n) ℂ} {hNeg₂ : Fin q₂ → MvPolynomial (Fin n) ℂ}
    (hli₁ : LinearIndependent ℂ (Sum.elim hPos₁ hNeg₁))
    (hli₂ : LinearIndependent ℂ (Sum.elim hPos₂ hNeg₂))
    (heq : ∑ i, hermitianSq (hPos₁ i) - ∑ j, hermitianSq (hNeg₁ j) =
      ∑ i, hermitianSq (hPos₂ i) - ∑ j, hermitianSq (hNeg₂ j)) :
    ∃ U : (Fin (p₁ + q₁ + 0) → ℂ) ≃ₗ[ℂ] (Fin (p₂ + q₂ + 0) → ℂ),
      (∀ u v, LinearMap.indefiniteHermitianForm p₂ q₂ 0 (U u) (U v) =
        LinearMap.indefiniteHermitianForm p₁ q₁ 0 u v) ∧
      ∀ l : Fin (p₂ + q₂), Sum.elim hPos₂ hNeg₂ (finSumFinEquiv.symm l) =
        ∑ k : Fin (p₁ + q₁),
          U (Pi.single k 1) l • Sum.elim hPos₁ hNeg₁ (finSumFinEquiv.symm k) := by
  let f₁ (k : Fin (p₁ + q₁)) := Sum.elim hPos₁ hNeg₁ (finSumFinEquiv.symm k)
  let f₂ (l : Fin (p₂ + q₂)) := Sum.elim hPos₂ hNeg₂ (finSumFinEquiv.symm l)
  have hli₁' : LinearIndependent ℂ f₁ := hli₁.comp _ finSumFinEquiv.symm.injective
  have hli₂' : LinearIndependent ℂ f₂ := hli₂.comp _ finSumFinEquiv.symm.injective
  let P := ∑ i, hermitianSq (hPos₁ i) - ∑ j, hermitianSq (hNeg₁ j)
  have hW₁ : hermitianSpan P = Submodule.span ℂ (Set.range f₁) := by
    rw [show Set.range f₁ = Set.range (Sum.elim hPos₁ hNeg₁) from
      finSumFinEquiv.symm.surjective.range_comp _]
    exact hermitianSpan_eq_span_of_signedSOS hli₁ rfl
  have hW₂ : hermitianSpan P = Submodule.span ℂ (Set.range f₂) := by
    rw [show Set.range f₂ = Set.range (Sum.elim hPos₂ hNeg₂) from
      finSumFinEquiv.symm.surjective.range_comp _]
    exact hermitianSpan_eq_span_of_signedSOS hli₂ heq
  let b₁ : Module.Basis (Fin (p₁ + q₁)) ℂ (hermitianSpan P) :=
    (Module.Basis.span hli₁').map (LinearEquiv.ofEq _ _ hW₁.symm)
  let b₂ : Module.Basis (Fin (p₂ + q₂)) ℂ (hermitianSpan P) :=
    (Module.Basis.span hli₂').map (LinearEquiv.ofEq _ _ hW₂.symm)
  have hb₁ (k : Fin (p₁ + q₁)) : (b₁ k : MvPolynomial (Fin n) ℂ) = f₁ k := by
    simp [b₁, Module.Basis.span_apply]
  have hb₂ (l : Fin (p₂ + q₂)) : (b₂ l : MvPolynomial (Fin n) ℂ) = f₂ l := by
    simp [b₂, Module.Basis.span_apply]
  let M (l : Fin (p₂ + q₂)) (k : Fin (p₁ + q₁)) : ℂ := b₁.repr (b₂ l) k
  let N (k : Fin (p₁ + q₁)) (l : Fin (p₂ + q₂)) : ℂ := b₂.repr (b₁ k) l
  have hf₂_eq (l : Fin (p₂ + q₂)) : f₂ l = ∑ k, M l k • f₁ k := by
    have hsum := congrArg (hermitianSpan P).subtype (b₁.sum_repr (b₂ l))
    rw [map_sum] at hsum
    simpa only [map_smul, Submodule.coe_subtype, hb₁, hb₂] using hsum.symm
  have hNM (k₁ k₂ : Fin (p₁ + q₁)) : ∑ l, N k₁ l * M l k₂ = if k₁ = k₂ then 1 else 0 := by
    have h1 : b₁ k₁ = ∑ k', (∑ l, N k₁ l * M l k') • b₁ k' := by
      conv_lhs => rw [← b₂.sum_repr (b₁ k₁)]
      conv_lhs => arg 2; ext l; rw [← b₁.sum_repr (b₂ l), Finset.smul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k' _ ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun l _ ↦ by
          change N k₁ l • M l k' • b₁ k' = _; rw [smul_smul]
    have h2 := congrArg (fun x ↦ b₁.repr x k₂) h1
    rw [map_sum] at h2
    change _ = (FunLike.evalAddMonoidHom (Fin (p₁ + q₁) →₀ ℂ) k₂) (∑ x, _) at h2
    rw [map_sum, Finset.sum_eq_single k₂
      (fun _ _ h ↦ by simp [Module.Basis.repr_self, h])
      (fun h ↦ (h (Finset.mem_univ k₂)).elim)] at h2
    simpa [Module.Basis.repr_self, Finsupp.single_apply, eq_comm] using h2.symm
  have hMN (l₁ l₂ : Fin (p₂ + q₂)) : ∑ k, M l₁ k * N k l₂ = if l₁ = l₂ then 1 else 0 := by
    have h1 : b₂ l₁ = ∑ l', (∑ k, M l₁ k * N k l') • b₂ l' := by
      conv_lhs => rw [← b₁.sum_repr (b₂ l₁)]
      conv_lhs => arg 2; ext k; rw [← b₂.sum_repr (b₁ k), Finset.smul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l' _ ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun k _ ↦ by
          change M l₁ k • N k l' • b₂ l' = _; rw [smul_smul]
    have h2 := congrArg (fun x ↦ b₂.repr x l₂) h1
    rw [map_sum] at h2
    change _ = (FunLike.evalAddMonoidHom (Fin (p₂ + q₂) →₀ ℂ) l₂) (∑ x, _) at h2
    rw [map_sum, Finset.sum_eq_single l₂
      (fun _ _ h ↦ by simp [Module.Basis.repr_self, h])
      (fun h ↦ (h (Finset.mem_univ l₂)).elim)] at h2
    simpa [Module.Basis.repr_self, Finsupp.single_apply, eq_comm] using h2.symm
  let U : (Fin (p₁ + q₁ + 0) → ℂ) ≃ₗ[ℂ] (Fin (p₂ + q₂ + 0) → ℂ) :=
    { toFun := fun u l ↦ ∑ k, M l k * u k
      invFun := fun v k ↦ ∑ l, N k l * v l
      map_add' := fun _ _ ↦ by ext l; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      left_inv := fun u ↦ by
        ext k; dsimp only; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [show ∀ k' : Fin (p₁ + q₁), ∑ l, N k l * (M l k' * u k') =
            (∑ l, N k l * M l k') * u k' from fun k' ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hNM k]; simp
      right_inv := fun v ↦ by
        ext l; dsimp only; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [show ∀ l' : Fin (p₂ + q₂), ∑ k, M l k * (N k l' * v l') =
            (∑ k, M l k * N k l') * v l' from fun l' ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hMN l]; simp }
  let σ₁ (k : Fin (p₁ + q₁)) : ℂ := if k.val < p₁ then 1 else -1
  let σ₂ (l : Fin (p₂ + q₂)) : ℂ := if l.val < p₂ then 1 else -1
  have hP_sign {p q : ℕ} (hp : Fin p → MvPolynomial (Fin n) ℂ)
      (hn : Fin q → MvPolynomial (Fin n) ℂ) :
      ∑ i, hermitianSq (hp i) - ∑ j, hermitianSq (hn j) =
        ∑ k : Fin (p + q), (if k.val < p then (1 : ℂ) else -1) •
          hermitianSq (Sum.elim hp hn (finSumFinEquiv.symm k)) := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [finSumFinEquiv_apply_left])
      (Finset.sum_congr rfl fun j _ ↦ by
        simp [finSumFinEquiv_apply_right, show ¬ p + j.val < p by omega])
  have hdiff : ∑ k₁, ∑ k₂, (∑ l, σ₂ l * M l k₁ * star (M l k₂) - if k₁ = k₂ then σ₁ k₁ else 0) •
      (rename Sum.inl (f₁ k₁) * rename Sum.inr (map (starRingEnd ℂ) (f₁ k₂))) = 0 := by
    have h1 : ∑ l, σ₂ l • hermitianSq (f₂ l) = ∑ k₁, ∑ k₂,
        (∑ l, σ₂ l * M l k₁ * star (M l k₂)) •
          (rename Sum.inl (f₁ k₁) * rename Sum.inr (map (starRingEnd ℂ) (f₁ k₂))) := by
      have hexp (l : Fin (p₂ + q₂)) : σ₂ l • hermitianSq (f₂ l) = ∑ k₁, ∑ k₂,
          (σ₂ l * M l k₁ * star (M l k₂)) •
            (rename Sum.inl (f₁ k₁) * rename Sum.inr (map (starRingEnd ℂ) (f₁ k₂))) := by
        rw [hf₂_eq l, hermitianSq_def, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.mul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k₂ _ ↦ by
          simp only [smul_eq_C_mul, map_mul, map_C, rename_C, starRingEnd_apply]; ring
      simp_rw [hexp]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_smul]
    have h2 : ∑ k, σ₁ k • hermitianSq (f₁ k) = ∑ k₁, ∑ k₂, (if k₁ = k₂ then σ₁ k₁ else 0) •
        (rename Sum.inl (f₁ k₁) * rename Sum.inr (map (starRingEnd ℂ) (f₁ k₂))) := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single k₁ (fun _ _ hk ↦ by rw [ite_eq_right hk.symm, zero_smul])
        (fun h ↦ (h (Finset.mem_univ k₁)).elim), ite_eq_left rfl, hermitianSq_def]
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← h1, ← h2]
    rw [show ∑ l, σ₂ l • hermitianSq (f₂ l) = _ from (hP_sign hPos₂ hNeg₂).symm,
      show ∑ k, σ₁ k • hermitianSq (f₁ k) = _ from (hP_sign hPos₁ hNeg₁).symm, heq, sub_self]
  have hgram (k₁ k₂ : Fin (p₁ + q₁)) :
      ∑ l, σ₂ l * M l k₁ * star (M l k₂) = if k₁ = k₂ then σ₁ k₁ else 0 :=
    sub_eq_zero.mp (linearIndependent_hermitianCross hli₁' hdiff k₁ k₂)
  refine ⟨U, fun u v ↦ ?_, fun l ↦ ?_⟩
  · rw [LinearMap.indefiniteHermitianForm_apply, LinearMap.indefiniteHermitianForm_apply]
    simp_rw [show ∀ l : Fin (p₂ + q₂),
        (if l.val < p₂ then (1 : ℂ) else if l.val < p₂ + q₂ then -1 else 0) = σ₂ l from
        fun l ↦ by simp [σ₂, l.isLt],
      show ∀ k : Fin (p₁ + q₁),
        (if k.val < p₁ then (1 : ℂ) else if k.val < p₁ + q₁ then -1 else 0) = σ₁ k from
        fun k ↦ by simp [σ₁, k.isLt]]
    change ∑ l, σ₂ l * star (∑ k₂, M l k₂ * u k₂) * (∑ k₁, M l k₁ * v k₁) =
      ∑ k, σ₁ k * star (u k) * v k
    have hexp (l : Fin (p₂ + q₂)) :
        σ₂ l * star (∑ k₂, M l k₂ * u k₂) * (∑ k₁, M l k₁ * v k₁) =
          ∑ k₁, ∑ k₂, (σ₂ l * M l k₁ * star (M l k₂)) * (star (u k₂) * v k₁) := by
      simp only [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.sum_comm]
    simp_rw [show ∀ k₂ : Fin (p₁ + q₁),
        ∑ l, (σ₂ l * M l k₁ * star (M l k₂)) * (star (u k₂) * v k₁) =
          (∑ l, σ₂ l * M l k₁ * star (M l k₂)) * (star (u k₂) * v k₁) from
        fun _ ↦ by rw [Finset.sum_mul], hgram]
    rw [Finset.sum_eq_single k₁ (fun _ _ hk ↦ by rw [ite_eq_right hk.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ k₁)).elim), ite_eq_left rfl]; ring
  · change f₂ l = ∑ k, U (Pi.single k 1) l • f₁ k
    rw [hf₂_eq l]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show U (Pi.single k 1) l = M l k from by
        change ∑ k' : Fin (p₁ + q₁), M l k' * (Pi.single k (1 : ℂ) : Fin (p₁ + q₁) → ℂ) k' = M l k
        rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
          (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp]

/-- **Uniqueness of signed-SOS signature**: any two minimal signed-SOS decompositions of the same
Hermitian polynomial have identical positive and negative counts `p₁ = p₂` and `q₁ = q₂`. -/
theorem signedSOS_signature_unique {p₁ q₁ p₂ q₂ : ℕ}
    {hPos₁ : Fin p₁ → MvPolynomial (Fin n) ℂ} {hNeg₁ : Fin q₁ → MvPolynomial (Fin n) ℂ}
    {hPos₂ : Fin p₂ → MvPolynomial (Fin n) ℂ} {hNeg₂ : Fin q₂ → MvPolynomial (Fin n) ℂ}
    (hli₁ : LinearIndependent ℂ (Sum.elim hPos₁ hNeg₁))
    (hli₂ : LinearIndependent ℂ (Sum.elim hPos₂ hNeg₂))
    (heq : ∑ i, hermitianSq (hPos₁ i) - ∑ j, hermitianSq (hNeg₁ j) =
      ∑ i, hermitianSq (hPos₂ i) - ∑ j, hermitianSq (hNeg₂ j)) : p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨U, hU, _⟩ := signedSOS_transition hli₁ hli₂ heq
  have hsig₁ : (LinearMap.indefiniteHermitianForm p₂ q₂ 0).HasHermitianSignature p₁ q₁ 0 := ⟨U, hU⟩
  obtain ⟨hp, hq, _⟩ := hsig₁.eq_of_hasHermitianSignature
    (LinearMap.hasHermitianSignature_indefiniteHermitianForm _ _ _)
  exact ⟨hp, hq⟩

/-- **Generalized unitary $U(p, q)$ ambiguity** of minimal signed-SOS decompositions. -/
theorem exists_isometry_of_signedSOS_eq {p q : ℕ}
    {hPos₁ hPos₂ : Fin p → MvPolynomial (Fin n) ℂ} {hNeg₁ hNeg₂ : Fin q → MvPolynomial (Fin n) ℂ}
    (hli₁ : LinearIndependent ℂ (Sum.elim hPos₁ hNeg₁))
    (hli₂ : LinearIndependent ℂ (Sum.elim hPos₂ hNeg₂))
    (heq : ∑ i, hermitianSq (hPos₁ i) - ∑ j, hermitianSq (hNeg₁ j) =
      ∑ i, hermitianSq (hPos₂ i) - ∑ j, hermitianSq (hNeg₂ j)) :
    ∃ U : (Fin (p + q + 0) → ℂ) ≃ₗ[ℂ] (Fin (p + q + 0) → ℂ),
      (∀ u v, LinearMap.indefiniteHermitianForm p q 0 (U u) (U v) =
        LinearMap.indefiniteHermitianForm p q 0 u v) ∧
      ∀ l : Fin (p + q), Sum.elim hPos₂ hNeg₂ (finSumFinEquiv.symm l) =
        ∑ k : Fin (p + q),
          U (Pi.single k 1) l • Sum.elim hPos₁ hNeg₁ (finSumFinEquiv.symm k) :=
  signedSOS_transition hli₁ hli₂ heq

end SliceSpanRank

/-! ### Section 4: Linear pullback and Hermitian homogenization -/

section PullbackAndHomogenize

/-- Linear pullback of Hermitian polynomials along `L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)`. -/
def pullbackHermitian {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  aeval (Sum.elim
    (fun i ↦ ∑ j : Fin m, C (L (Pi.single j 1) i) * X (Sum.inl j))
    (fun i ↦ ∑ j : Fin m, C (star (L (Pi.single j 1) i)) * X (Sum.inr j)))
/-- Unfolding lemma for `MvPolynomial.pullbackHermitian`. -/
theorem pullbackHermitian_def {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    pullbackHermitian L = aeval (Sum.elim
      (fun i ↦ ∑ j : Fin m, C (L (Pi.single j 1) i) * X (Sum.inl j))
      (fun i ↦ ∑ j : Fin m, C (star (L (Pi.single j 1) i)) * X (Sum.inr j))) := rfl
@[simp, grind =] theorem pullbackHermitian_X_inl {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (i : Fin n) : pullbackHermitian L (X (Sum.inl i)) =
      ∑ j : Fin m, C (L (Pi.single j 1) i) * X (Sum.inl j) := by simp [pullbackHermitian]
@[simp, grind =] theorem pullbackHermitian_X_inr {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (i : Fin n) : pullbackHermitian L (X (Sum.inr i)) =
      ∑ j : Fin m, C (star (L (Pi.single j 1) i)) * X (Sum.inr j) := by simp [pullbackHermitian]
private lemma linearMap_apply_eq_sum {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (z : Fin m → ℂ) (i : Fin n) : L z i = ∑ j : Fin m, L (Pi.single j 1) i * z j := by
  conv_lhs => rw [pi_eq_sum_single z, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
/-- Evaluation of `pullbackHermitian L P` at `(z, star w)` equals `P` at `(L z, star (L w))`. -/
theorem eval_pullbackHermitian {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z w : Fin m → ℂ) :
    eval (Sum.elim z (star w)) (pullbackHermitian L P) = eval (Sum.elim (L z) (star (L w))) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pullbackHermitian_def] | add A B hA hB => simp [hA, hB]
  | mul_X A s hA =>
    rw [map_mul, map_mul, map_mul, hA]; congr 1
    cases s with
    | inl i =>
      rw [pullbackHermitian_X_inl, map_sum, eval_X, Sum.elim_inl, linearMap_apply_eq_sum]; simp
    | inr i =>
      rw [pullbackHermitian_X_inr, map_sum, eval_X, Sum.elim_inr, Pi.star_apply,
        linearMap_apply_eq_sum, star_sum]; simp [star_mul']
@[simp] theorem evalConj_pullbackHermitian {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin m → ℂ) :
    evalConj z (pullbackHermitian L P) = evalConj (L z) P := eval_pullbackHermitian L P z z

/-- `pullbackHermitian L` preserves Hermitian polynomials. -/
theorem isHermitianPoly_pullbackHermitian {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : IsHermitianPoly P) :
    IsHermitianPoly (pullbackHermitian L P) :=
  isHermitianPoly_iff_forall_im_evalConj_eq_zero.mpr fun z ↦ by
    rw [evalConj_pullbackHermitian]
    exact isHermitianPoly_iff_forall_im_evalConj_eq_zero.mp hP (L z)

/-- `pullbackHermitian L` preserves `(j, k)`-bihomogeneity. -/
theorem isBihomogeneous_pullbackHermitian {m n j k : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : IsBihomogeneous j k P) :
    IsBihomogeneous j k (pullbackHermitian L P) := by
  have hX_inl (i : Fin n) : IsBihomogeneous 1 0 (pullbackHermitian L (X (Sum.inl i))) := by
    rw [pullbackHermitian_X_inl, ← mem_bihomogeneousSubmodule_iff]
    exact Submodule.sum_mem _ fun r _ ↦ mem_bihomogeneousSubmodule_iff.mpr <| by
      simpa using (isBihomogeneous_C m _).mul (isBihomogeneous_X_inl r)
  have hX_inr (i : Fin n) : IsBihomogeneous 0 1 (pullbackHermitian L (X (Sum.inr i))) := by
    rw [pullbackHermitian_X_inr, ← mem_bihomogeneousSubmodule_iff]
    exact Submodule.sum_mem _ fun r _ ↦ mem_bihomogeneousSubmodule_iff.mpr <| by
      simpa using (isBihomogeneous_C m _).mul (isBihomogeneous_X_inr r)
  rw [P.as_sum, map_sum, ← mem_bihomogeneousSubmodule_iff]
  refine Submodule.sum_mem _ fun s hs ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
  obtain ⟨hj, hk⟩ := hP s hs
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, map_mul, map_prod,
    map_prod]
  have hprod_inl : IsBihomogeneous (∑ i : Fin n, s (Sum.inl i)) 0
      (∏ i : Fin n, pullbackHermitian L (X (Sum.inl i)) ^ s (Sum.inl i)) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simpa using isBihomogeneous_C m (1 : ℂ)
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      simpa using (isBihomogeneous_pow (hX_inl a) (s (Sum.inl a))).mul ih
  have hprod_inr : IsBihomogeneous 0 (∑ i : Fin n, s (Sum.inr i))
      (∏ i : Fin n, pullbackHermitian L (X (Sum.inr i)) ^ s (Sum.inr i)) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simpa using isBihomogeneous_C m (1 : ℂ)
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      simpa using (isBihomogeneous_pow (hX_inr a) (s (Sum.inr a))).mul ih
  rw [show ∑ i : Fin n, s (Sum.inl i) = j from hj] at hprod_inl
  rw [show ∑ i : Fin n, s (Sum.inr i) = k from hk] at hprod_inr
  simpa using (isBihomogeneous_C m _).mul (hprod_inl.mul hprod_inr)

/-- Pullback of `hermitianFormPoly B` along `L` equals `hermitianFormPoly ((B.comp L).compl₂ L)`. -/
theorem pullbackHermitian_hermitianFormPoly {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    pullbackHermitian L (hermitianFormPoly B) = hermitianFormPoly ((B.comp L).compl₂ L) := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hx : x = Sum.elim (x ∘ Sum.inl) (star (star (x ∘ Sum.inr))) := by ext s; cases s <;> simp
  rw [hx, eval_pullbackHermitian, eval_hermitianFormPoly, eval_hermitianFormPoly]; rfl

/-- Pullback along the identity linear map is the identity algebra homomorphism. -/
theorem pullbackHermitian_id (n : ℕ) :
    pullbackHermitian (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun s ↦ ?_
  cases s with
  | inl i =>
    rw [pullbackHermitian_X_inl, AlgHom.id_apply,
      Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp
  | inr i =>
    rw [pullbackHermitian_X_inr, AlgHom.id_apply,
      Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp

/-- Contravariant functoriality of `pullbackHermitian`. -/
theorem pullbackHermitian_comp {l m n : ℕ} (L₁ : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (L₂ : (Fin l → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    pullbackHermitian (L₁.comp L₂) P = pullbackHermitian L₂ (pullbackHermitian L₁ P) := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hx : x = Sum.elim (x ∘ Sum.inl) (star (star (x ∘ Sum.inr))) := by ext s; cases s <;> simp
  rw [hx, eval_pullbackHermitian, eval_pullbackHermitian, eval_pullbackHermitian]; rfl

/-- Linear pullback does not increase Hermitian rank. -/
theorem hermitianRank_pullbackHermitian_le {m n : ℕ} (L : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    hermitianRank (pullbackHermitian L P) ≤ hermitianRank P := by
  let Lholo : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    aeval (fun i ↦ ∑ j : Fin m, C (L (Pi.single j 1) i) * X j)
  have heval_Lholo (h : MvPolynomial (Fin n) ℂ) (z : Fin m → ℂ) :
      eval z (Lholo h) = eval (L z) h := by
    induction h using MvPolynomial.induction_on with
    | C c => simp [Lholo] | add A B hA hB => simp [hA, hB]
    | mul_X A i hA =>
      rw [map_mul, map_mul, map_mul, hA]; congr 1
      rw [eval_X, linearMap_apply_eq_sum]; simp [Lholo]
  have hle : hermitianSpan (pullbackHermitian L P) ≤ (hermitianSpan P).map Lholo.toLinearMap := by
    rw [hermitianSpan_def, Submodule.span_le]; rintro _ ⟨w, rfl⟩
    refine ⟨holoSlice P (star (L (star w))), Submodule.subset_span ⟨_, rfl⟩,
      MvPolynomial.funext fun z ↦ ?_⟩
    change eval z (Lholo (holoSlice P (star (L (star w))))) =
      eval z (holoSlice (pullbackHermitian L P) w)
    rw [heval_Lholo, eval_holoSlice, eval_holoSlice]
    conv_rhs => rw [← star_star w, eval_pullbackHermitian]
  rw [hermitianRank_def, hermitianRank_def]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le Lholo.toLinearMap _)

/-- Invertible linear pullbacks preserve Hermitian rank. -/
theorem hermitianRank_pullbackHermitian_eq_of_equiv {m n : ℕ}
    (L : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    hermitianRank (pullbackHermitian L.toLinearMap P) = hermitianRank P := by
  refine le_antisymm (hermitianRank_pullbackHermitian_le L.toLinearMap P) ?_
  have hback : pullbackHermitian L.symm.toLinearMap (pullbackHermitian L.toLinearMap P) = P := by
    rw [← pullbackHermitian_comp, show L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id by
      ext z i; simp, pullbackHermitian_id, AlgHom.id_apply]
  calc hermitianRank P
      = hermitianRank (pullbackHermitian L.symm.toLinearMap
          (pullbackHermitian L.toLinearMap P)) := by rw [hback]
    _ ≤ hermitianRank (pullbackHermitian L.toLinearMap P) :=
        hermitianRank_pullbackHermitian_le L.symm.toLinearMap _

/-- Coordinate projection `(Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ)` dropping the last coordinate. -/
def projCastSucc (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.funLeft ℂ ℂ Fin.castSucc

/-- Unfolding lemma for `MvPolynomial.projCastSucc`. -/
theorem projCastSucc_def (n : ℕ) : projCastSucc n = LinearMap.funLeft ℂ ℂ Fin.castSucc := rfl

@[simp, grind =] theorem projCastSucc_apply {n : ℕ} (z : Fin (n + 1) → ℂ) (i : Fin n) :
    projCastSucc n z i = z i.castSucc := rfl

/-- **Hermitian homogenization** of `P ∈ MvPolynomial (Fin n ⊕ Fin n) ℂ` to bidegree `(d, d)` in
`n + 1` complex variables. -/
def hermitianHomogenize {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ :=
  ∑ s ∈ P.support,
    monomial (Finsupp.mapDomain (Sum.map Fin.castSucc Fin.castSucc) s) (P.coeff s) *
      X (Sum.inl (Fin.last n)) ^ (d - holoDeg s) * X (Sum.inr (Fin.last n)) ^ (d - antiHoloDeg s)

/-- Unfolding lemma for `MvPolynomial.hermitianHomogenize`. -/
theorem hermitianHomogenize_def {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    hermitianHomogenize d P =
      ∑ s ∈ P.support,
        monomial (Finsupp.mapDomain (Sum.map Fin.castSucc Fin.castSucc) s) (P.coeff s) *
          X (Sum.inl (Fin.last n)) ^ (d - holoDeg s) *
          X (Sum.inr (Fin.last n)) ^ (d - antiHoloDeg s) := rfl

private lemma sum_map_castSucc_injective (n : ℕ) :
    Function.Injective
      (Sum.map (Fin.castSucc : Fin n → Fin (n + 1)) (Fin.castSucc : Fin n → Fin (n + 1))) :=
  (Fin.castSucc_injective n).sumMap (Fin.castSucc_injective n)

/-- Under `∀ s ∈ P.support, holoDeg s ≤ d ∧ antiHoloDeg s ≤ d`, `hermitianHomogenize d P` is
`(d, d)`-bihomogeneous. -/
theorem isBihomogeneous_hermitianHomogenize {n d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hd : ∀ s ∈ P.support, holoDeg s ≤ d ∧ antiHoloDeg s ≤ d) :
    IsBihomogeneous d d (hermitianHomogenize d P) := by
  rw [hermitianHomogenize_def, ← mem_bihomogeneousSubmodule_iff]
  refine Submodule.sum_mem _ fun s hs ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
  obtain ⟨h1, h2⟩ := hd s hs
  have hholo : holoDeg (Finsupp.mapDomain (Sum.map Fin.castSucc Fin.castSucc) s) = holoDeg s := by
    rw [holoDeg_def, holoDeg_def, Fin.sum_univ_castSucc,
      Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i | i, hi⟩
        · exact Fin.castSucc_ne_last i (Sum.inl.inj hi)
        · cases hi), add_zero]
    exact Finset.sum_congr rfl fun i _ ↦
      Finsupp.mapDomain_apply_of_injective (sum_map_castSucc_injective n) s (Sum.inl i)
  have hanti : antiHoloDeg (Finsupp.mapDomain (Sum.map Fin.castSucc Fin.castSucc) s) =
      antiHoloDeg s := by
    rw [antiHoloDeg_def, antiHoloDeg_def, Fin.sum_univ_castSucc,
      Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i | i, hi⟩
        · cases hi
        · exact Fin.castSucc_ne_last i (Sum.inr.inj hi)), add_zero]
    exact Finset.sum_congr rfl fun i _ ↦
      Finsupp.mapDomain_apply_of_injective (sum_map_castSucc_injective n) s (Sum.inr i)
  have hm : IsBihomogeneous (holoDeg s) (antiHoloDeg s)
      (monomial (Finsupp.mapDomain (Sum.map Fin.castSucc Fin.castSucc) s) (P.coeff s)) := by
    rw [← hholo, ← hanti]; exact isBihomogeneous_monomial _ _
  have hX1 : IsBihomogeneous (d - holoDeg s) 0
      (X (Sum.inl (Fin.last n)) ^ (d - holoDeg s) :
        MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) := by
    simpa using isBihomogeneous_pow (isBihomogeneous_X_inl (Fin.last n)) (d - holoDeg s)
  have hX2 : IsBihomogeneous 0 (d - antiHoloDeg s)
      (X (Sum.inr (Fin.last n)) ^ (d - antiHoloDeg s) :
        MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) := by
    simpa using isBihomogeneous_pow (isBihomogeneous_X_inr (Fin.last n)) (d - antiHoloDeg s)
  have hmul := (hm.mul hX1).mul hX2
  rwa [add_zero, Nat.add_sub_of_le h1, add_zero, Nat.add_sub_of_le h2] at hmul

private lemma eval_hermitianHomogenize_snoc_one {n d : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (z w : Fin n → ℂ) :
    eval (Sum.elim (Fin.snoc z 1) (Fin.snoc w 1)) (hermitianHomogenize d P) =
      eval (Sum.elim z w) P := by
  rw [hermitianHomogenize_def, map_sum]; conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, one_pow, mul_one,
    eval_monomial]; congr 1
  rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  exact Finsupp.prod_congr fun i _ ↦ by cases i <;> simp

private lemma eval_hermitianHomogenize_of_ne_zero {n d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hd : ∀ s ∈ P.support, holoDeg s ≤ d ∧ antiHoloDeg s ≤ d) {z w : Fin (n + 1) → ℂ}
    (hz : z (Fin.last n) ≠ 0) (hw : w (Fin.last n) ≠ 0) :
    eval (Sum.elim z w) (hermitianHomogenize d P) =
      z (Fin.last n) ^ d * w (Fin.last n) ^ d *
        eval (Sum.elim (fun i ↦ z i.castSucc / z (Fin.last n))
          (fun i ↦ w i.castSucc / w (Fin.last n))) P := by
  rw [hermitianHomogenize_def, map_sum]; conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_; obtain ⟨h1, h2⟩ := hd s hs
  simp only [map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, eval_monomial]
  rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i : Fin n, s (Sum.inl i) = holoDeg s from rfl,
    show ∑ i : Fin n, s (Sum.inr i) = antiHoloDeg s from rfl]
  have hzd : z (Fin.last n) ^ holoDeg s ≠ 0 := pow_ne_zero _ hz
  have hwd : w (Fin.last n) ^ antiHoloDeg s ≠ 0 := pow_ne_zero _ hw
  field_simp [hzd, hwd]
  rw [← show z (Fin.last n) ^ holoDeg s * z (Fin.last n) ^ (d - holoDeg s) = z (Fin.last n) ^ d from
      by rw [← pow_add, Nat.add_sub_of_le h1],
    ← show w (Fin.last n) ^ antiHoloDeg s * w (Fin.last n) ^ (d - antiHoloDeg s) =
      w (Fin.last n) ^ d from by rw [← pow_add, Nat.add_sub_of_le h2]]
  ring

/-- `hermitianHomogenize d` preserves Hermitian polynomials. -/
theorem isHermitianPoly_hermitianHomogenize {n d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsHermitianPoly P) : IsHermitianPoly (hermitianHomogenize d P) := by
  rw [isHermitianPoly_iff, hermitianHomogenize_def, map_sum]
  have hswap_supp (s : (Fin n ⊕ Fin n) →₀ ℕ) (hs : s ∈ P.support) :
      Finsupp.mapDomain Sum.swap s ∈ P.support := by
    rw [mem_support_iff, hP.coeff_swap s, ne_eq, star_eq_zero]; exact mem_support_iff.mp hs
  have hswap_inv (s : (Fin n ⊕ Fin n) →₀ ℕ) :
      Finsupp.mapDomain Sum.swap (Finsupp.mapDomain Sum.swap s) = s := by
    rw [← Finsupp.mapDomain_comp, show (Sum.swap : Fin n ⊕ Fin n → Fin n ⊕ Fin n) ∘ Sum.swap = id
      from _root_.funext Sum.swap_swap, Finsupp.mapDomain_id]
  refine Finset.sum_nbij' (Finsupp.mapDomain Sum.swap) (Finsupp.mapDomain Sum.swap)
    hswap_supp hswap_supp (fun s _ ↦ hswap_inv s) (fun s _ ↦ hswap_inv s) fun s _ ↦ ?_
  have hholo : holoDeg (Finsupp.mapDomain Sum.swap s) = antiHoloDeg s :=
    Finset.sum_congr rfl fun i _ ↦
      Finsupp.mapDomain_apply_of_injective sum_swap_injective s (Sum.inr i)
  have hanti : antiHoloDeg (Finsupp.mapDomain Sum.swap s) = holoDeg s :=
    Finset.sum_congr rfl fun i _ ↦
      Finsupp.mapDomain_apply_of_injective sum_swap_injective s (Sum.inl i)
  rw [conjPoly_eq_rename_map, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    map_pow, map_monomial, rename_monomial, map_X, map_X, rename_X, rename_X, Sum.swap_inl,
    Sum.swap_inr, starRingEnd_apply, ← hP.coeff_swap s, hholo, hanti, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp, show Sum.swap ∘ Sum.map (Fin.castSucc : Fin n → Fin (n + 1))
      Fin.castSucc = Sum.map Fin.castSucc Fin.castSucc ∘ Sum.swap by ext x; cases x <;> rfl]
  ring

/-- `hermitianHomogenize d P` is nonzero whenever `P ≠ 0`. -/
theorem hermitianHomogenize_ne_zero {n d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : P ≠ 0) : hermitianHomogenize d P ≠ 0 := fun h0 ↦ hP <| MvPolynomial.funext fun x ↦ by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext s; cases s <;> rfl
  rw [hx, ← eval_hermitianHomogenize_snoc_one (d := d), h0, map_zero, map_zero]

/-- Multiplicativity of `hermitianHomogenize` under bidegree bounds. -/
theorem hermitianHomogenize_mul {n d₁ d₂ : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hd₁ : ∀ s ∈ P.support, holoDeg s ≤ d₁ ∧ antiHoloDeg s ≤ d₁)
    (hd₂ : ∀ s ∈ Q.support, holoDeg s ≤ d₂ ∧ antiHoloDeg s ≤ d₂) :
    hermitianHomogenize (d₁ + d₂) (P * Q) =
      hermitianHomogenize d₁ P * hermitianHomogenize d₂ Q := by
  have hd₁₂ : ∀ s ∈ (P * Q).support, holoDeg s ≤ d₁ + d₂ ∧ antiHoloDeg s ≤ d₁ + d₂ := fun s hs ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul P Q hs)
    refine ⟨?_, ?_⟩
    · simp only [holoDeg_def, FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      exact Nat.add_le_add (hd₁ a ha).1 (hd₂ b hb).1
    · simp only [antiHoloDeg_def, FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      exact Nat.add_le_add (hd₁ a ha).2 (hd₂ b hb).2
  refine MvPolynomial.funext_set (fun _ ↦ {c : ℂ | c ≠ 0}) (fun _ ↦ infinite_ne_zero_complex)
    fun x hx ↦ ?_
  have hx_eq : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext s; cases s <;> rfl
  have hz : (x ∘ Sum.inl) (Fin.last n) ≠ 0 := hx (Sum.inl (Fin.last n)) (Set.mem_univ _)
  have hw : (x ∘ Sum.inr) (Fin.last n) ≠ 0 := hx (Sum.inr (Fin.last n)) (Set.mem_univ _)
  rw [hx_eq, map_mul, eval_hermitianHomogenize_of_ne_zero hd₁₂ hz hw,
    eval_hermitianHomogenize_of_ne_zero hd₁ hz hw,
    eval_hermitianHomogenize_of_ne_zero hd₂ hz hw, map_mul, pow_add, pow_add]; ring

/-- Degree-`1` homogenization of `hermitianFormPoly B` pulls `B` back along `projCastSucc n`. -/
theorem hermitianHomogenize_one_hermitianFormPoly {n : ℕ}
    (B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ) :
    hermitianHomogenize 1 (hermitianFormPoly B) =
      hermitianFormPoly ((B.comp (projCastSucc n)).compl₂ (projCastSucc n)) := by
  have hd : ∀ s ∈ (hermitianFormPoly B).support, holoDeg s ≤ 1 ∧ antiHoloDeg s ≤ 1 := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := isBihomogeneous_hermitianFormPoly B s hs; omega
  refine MvPolynomial.funext_set (fun _ ↦ {c : ℂ | c ≠ 0}) (fun _ ↦ infinite_ne_zero_complex)
    fun x hx ↦ ?_
  let z : Fin (n + 1) → ℂ := x ∘ Sum.inl; let w : Fin (n + 1) → ℂ := star (x ∘ Sum.inr)
  have hx_eq : x = Sum.elim z (star w) := by ext s; cases s <;> simp [z, w]
  have hz : z (Fin.last n) ≠ 0 := hx (Sum.inl (Fin.last n)) (Set.mem_univ _)
  have hsw : star w (Fin.last n) ≠ 0 := by
    simpa [w] using hx (Sum.inr (Fin.last n)) (Set.mem_univ _)
  rw [hx_eq, eval_hermitianHomogenize_of_ne_zero hd hz hsw, eval_hermitianFormPoly,
    show (fun i : Fin n ↦ star w i.castSucc / star w (Fin.last n)) =
      star (fun i : Fin n ↦ w i.castSucc / w (Fin.last n)) by ext i; simp,
    eval_hermitianFormPoly,
    show (fun i : Fin n ↦ w i.castSucc / w (Fin.last n)) = (w (Fin.last n))⁻¹ • projCastSucc n w by
      ext i; simp [div_eq_inv_mul],
    show (fun i : Fin n ↦ z i.castSucc / z (Fin.last n)) = (z (Fin.last n))⁻¹ • projCastSucc n z by
      ext i; simp [div_eq_inv_mul],
    LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    starRingEnd_apply, star_inv₀, pow_one, pow_one]
  change z (Fin.last n) * star (w (Fin.last n)) *
      ((z (Fin.last n))⁻¹ * ((star (w (Fin.last n)))⁻¹ * B (projCastSucc n w) (projCastSucc n z))) =
    B (projCastSucc n w) (projCastSucc n z)
  have hsw' : star (w (Fin.last n)) ≠ 0 := hsw
  field_simp [hz, hsw']

/-- **Rank invariance of Hermitian homogenization**: under `∀ s ∈ P.support, holoDeg s ≤ d ∧
antiHoloDeg s ≤ d`, `hermitianRank (hermitianHomogenize d P) = hermitianRank P`. -/
theorem hermitianRank_hermitianHomogenize_eq {n d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hd : ∀ s ∈ P.support, holoDeg s ≤ d ∧ antiHoloDeg s ≤ d) :
    hermitianRank (hermitianHomogenize d P) = hermitianRank P := by
  let dehomog : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval (Fin.snoc X 1)
  have heval_dehomog (h : MvPolynomial (Fin (n + 1)) ℂ) (z₀ : Fin n → ℂ) :
      eval z₀ (dehomog h) = eval (Fin.snoc z₀ 1) h := by
    induction h using MvPolynomial.induction_on with
    | C c => simp [dehomog] | add A B hA hB => simp [hA, hB]
    | mul_X A i hA =>
      rw [map_mul, map_mul, map_mul, hA]; congr 1
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [dehomog]
  have hbi := isBihomogeneous_hermitianHomogenize hd
  have hspan_hom : hermitianSpan (hermitianHomogenize d P) ≤ homogeneousSubmodule _ ℂ d := by
    rw [hermitianSpan_def, Submodule.span_le]; rintro _ ⟨w, rfl⟩
    rw [(hermitianHomogenize d P).as_sum, holoSlice_sum]
    refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [holoSlice_monomial, smul_eq_C_mul]
    exact (isHomogeneous_monomial (1 : ℂ) (by
      rw [Finsupp.degree_eq_sum]; simpa [holoDeg_def] using (hbi s hs).1)).C_mul _
  have hinj : Function.Injective (dehomog.toLinearMap.comp
      (hermitianSpan (hermitianHomogenize d P)).subtype) := by
    rw [injective_iff_map_eq_zero]; rintro ⟨h, hh⟩ h0; apply Subtype.ext
    have hhom : h.IsHomogeneous d := hspan_hom hh
    refine MvPolynomial.funext_set (fun _ ↦ {c : ℂ | c ≠ 0}) (fun _ ↦ infinite_ne_zero_complex)
      fun z hz ↦ ?_
    have hzlast : z (Fin.last n) ≠ 0 := hz (Fin.last n) (Set.mem_univ _)
    let z' : Fin n → ℂ := fun i ↦ z i.castSucc / z (Fin.last n)
    have hscale : z = z (Fin.last n) • Fin.snoc z' 1 := by
      ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [z', mul_div_cancel₀ _ hzlast]) i
    have heval_scale : eval (z (Fin.last n) • Fin.snoc z' 1) h =
        z (Fin.last n) ^ d * eval (Fin.snoc z' 1) h := by
      conv_lhs => rw [h.as_sum, map_sum]
      conv_rhs => rw [h.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hdeg : ∑ i : Fin (n + 1), α i = d := by
        have h1 : Finsupp.weight (fun _ ↦ (1 : ℕ)) α = d := hhom (mem_support_iff.mp hα)
        rwa [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h1
      rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hdeg]; ring
    rw [hscale, heval_scale, ← heval_dehomog]
    change z (Fin.last n) ^ d * eval z' (dehomog h) = eval _ 0
    have hd0 : dehomog h = 0 := h0
    rw [hd0, map_zero, mul_zero, map_zero]
  have hmap_eq : (hermitianSpan (hermitianHomogenize d P)).map dehomog.toLinearMap =
      hermitianSpan P := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, hermitianSpan_def, Submodule.span_le]; rintro _ ⟨w, rfl⟩
      change dehomog (holoSlice (hermitianHomogenize d P) w) ∈ hermitianSpan P
      have hdehomog_ne (v : Fin (n + 1) → ℂ) (hv : v (Fin.last n) ≠ 0) :
          dehomog (holoSlice (hermitianHomogenize d P) v) ∈ hermitianSpan P := by
        let v' : Fin n → ℂ := fun i ↦ v i.castSucc / v (Fin.last n)
        have heq : dehomog (holoSlice (hermitianHomogenize d P) v) =
            v (Fin.last n) ^ d • holoSlice P v' := MvPolynomial.funext fun z₀ ↦ by
          rw [heval_dehomog, eval_holoSlice, eval_hermitianHomogenize_of_ne_zero hd (by simp) hv,
            smul_eq_C_mul, map_mul, eval_C, eval_holoSlice]
          simp [v']
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v', rfl⟩)
      by_cases hw : w (Fin.last n) ≠ 0
      · exact hdehomog_ne w hw
      · push Not at hw; by_contra hnot
        obtain ⟨φ, hφne, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
        let term (s : (Fin n ⊕ Fin n) →₀ ℕ) : MvPolynomial (Fin n) ℂ :=
          (P.coeff s * ∏ i : Fin n, w i.castSucc ^ s (Sum.inr i)) •
            monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 1
        let q : Polynomial ℂ :=
          ∑ s ∈ P.support, Polynomial.C (φ (term s)) * Polynomial.X ^ (d - antiHoloDeg s)
        have hq_eval (t : ℂ) : q.eval t = φ (dehomog (holoSlice (hermitianHomogenize d P)
            (Function.update w (Fin.last n) t))) := by
          have hupd_eq : dehomog (holoSlice (hermitianHomogenize d P)
              (Function.update w (Fin.last n) t)) = ∑ s ∈ P.support, t ^ (d - antiHoloDeg s) •
              term s := MvPolynomial.funext fun z₀ ↦ by
            rw [heval_dehomog, eval_holoSlice, hermitianHomogenize_def, map_sum, map_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last,
              one_pow, mul_one, Function.update_self, eval_monomial, term, smul_eq_C_mul, eval_C]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
            simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc,
              Function.update_of_ne (Fin.castSucc_ne_last _),
              Finsupp.fst_sumFinsuppEquivProdFinsupp]; ring
          rw [hupd_eq, map_sum]
          change Polynomial.evalRingHom t q = _
          rw [map_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by
            rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
            exact (LinearMap.map_smul φ (t ^ (d - antiHoloDeg s)) (term s)).symm
        have hq_zero : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q <|
          infinite_ne_zero_complex.mono fun t ht ↦ by
            change q.eval t = 0; rw [hq_eval t]
            exact LinearMap.mem_ker.mp (hker (hdehomog_ne _ (by simpa using ht)))
        have hupd0 : Function.update w (Fin.last n) 0 = w := by
          ext i; by_cases hi : i = Fin.last n
          · subst hi; simp [hw]
          · simp [Function.update_of_ne hi]
        have h0 := hq_eval 0
        rw [hq_zero, Polynomial.eval_zero, hupd0] at h0
        exact hφne h0.symm
    · rw [hermitianSpan_def, Submodule.span_le]; rintro _ ⟨w₀, rfl⟩
      refine ⟨holoSlice (hermitianHomogenize d P) (Fin.snoc w₀ 1),
        Submodule.subset_span ⟨_, rfl⟩, MvPolynomial.funext fun z₀ ↦ ?_⟩
      change eval z₀ (dehomog (holoSlice (hermitianHomogenize d P) (Fin.snoc w₀ 1))) = _
      rw [heval_dehomog, eval_holoSlice, eval_holoSlice, eval_hermitianHomogenize_snoc_one]
  rw [hermitianRank_def, hermitianRank_def, ← hmap_eq,
    show (hermitianSpan (hermitianHomogenize d P)).map dehomog.toLinearMap =
      LinearMap.range (dehomog.toLinearMap.comp (hermitianSpan (hermitianHomogenize d P)).subtype)
      by ext; simp, LinearMap.finrank_range_of_inj hinj]

end PullbackAndHomogenize

end MvPolynomial

namespace LinearMap

/-- Pulling back a Hermitian form of signature `(r, s, t)` on `Fin n → ℂ` along
`MvPolynomial.projCastSucc n` yields signature `(r, s, t + 1)` on `Fin (n + 1) → ℂ`. -/
theorem HasHermitianSignature.compl₁₂_projCastSucc {n r s t : ℕ}
    {B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ}
    (hB : B.HasHermitianSignature r s t) :
    ((B.comp (MvPolynomial.projCastSucc n)).compl₂
      (MvPolynomial.projCastSucc n)).HasHermitianSignature r s (t + 1) := by
  obtain ⟨e, he⟩ := hB
  let e' : (Fin (r + s + (t + 1)) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun := fun u ↦ Fin.snoc (e (MvPolynomial.projCastSucc (r + s + t) u))
        (u (Fin.last (r + s + t)))
      invFun := fun v ↦ Fin.snoc (e.symm (MvPolynomial.projCastSucc n v)) (v (Fin.last n))
      map_add' := fun _ _ ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun _ _ ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
      left_inv := fun u ↦ by
        ext i; dsimp only; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
        rw [Fin.snoc_castSucc, show MvPolynomial.projCastSucc n _ =
          e (MvPolynomial.projCastSucc (r + s + t) u) by ext k; simp, e.symm_apply_apply]; rfl
      right_inv := fun v ↦ by
        ext i; dsimp only; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
        rw [Fin.snoc_castSucc, show MvPolynomial.projCastSucc (r + s + t) _ =
          e.symm (MvPolynomial.projCastSucc n v) by ext k; simp, e.apply_symm_apply]; rfl }
  refine ⟨e', fun u v ↦ ?_⟩
  change B (MvPolynomial.projCastSucc n (e' u)) (MvPolynomial.projCastSucc n (e' v)) =
    indefiniteHermitianForm r s (t + 1) u v
  rw [show MvPolynomial.projCastSucc n (e' u) = e (MvPolynomial.projCastSucc (r + s + t) u) by
      ext i; simp [e'],
    show MvPolynomial.projCastSucc n (e' v) = e (MvPolynomial.projCastSucc (r + s + t) v) by
      ext i; simp [e'],
    he, indefiniteHermitianForm_apply, indefiniteHermitianForm_apply]
  symm
  change ∑ i : Fin ((r + s + t) + 1), _ = _
  rw [Fin.sum_univ_castSucc,
    ite_eq_right (show ¬ (Fin.last (r + s + t)).val < r by simp; omega),
    ite_eq_right (show ¬ (Fin.last (r + s + t)).val < r + s by simp), zero_mul, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end LinearMap

namespace MvPolynomial

/-! ### Section 5: Nontrivial witnesses -/

section Witnesses

/-- Nontrivial positive and negative witnesses for Hermitian polynomials: `P₁ = |z₀|² - |z₁|²` is
nonzero, `(1, 1)`-bihomogeneous, Hermitian, and has `hermitianRank P₁ = 2`, whereas `P₂ = z₀` is
nonzero and fails `IsHermitianPoly`. -/
theorem exists_hermitianPoly_witnesses :
    ∃ (P₁ P₂ : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ),
      IsHermitianPoly P₁ ∧ IsBihomogeneous 1 1 P₁ ∧ P₁ ≠ 0 ∧ hermitianRank P₁ = 2 ∧
      ¬ IsHermitianPoly P₂ ∧ P₂ ≠ 0 := by
  let P₁ := hermitianFormPoly (LinearMap.indefiniteHermitianForm 1 1 0)
  let P₂ : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ := X (Sum.inl 0)
  have hP₁_eq : P₁ = ∑ _ : Fin 1, hermitianSq (X (0 : Fin 2)) -
      ∑ _ : Fin 1, hermitianSq (X (1 : Fin 2)) := eq_of_forall_evalConj_eq fun z ↦ by
    rw [evalConj_hermitianFormPoly, LinearMap.indefiniteHermitianForm_apply, Fin.sum_univ_two,
      map_sub, Fin.sum_univ_one, Fin.sum_univ_one, evalConj_hermitianSq, evalConj_hermitianSq]
    simp only [Fin.isValue, Fin.val_zero, zero_lt_one, ↓reduceIte, one_mul, Fin.val_one,
      lt_self_iff_false, Nat.reduceAdd, Nat.one_lt_ofNat, neg_one_mul, eval_X, Complex.star_def]
    rw [mul_comm (starRingEnd ℂ (z 0)), Complex.mul_conj, neg_mul,
      mul_comm (starRingEnd ℂ (z 1)), Complex.mul_conj]; ring
  have hli : LinearIndependent ℂ
      (Sum.elim (fun _ : Fin 1 ↦ (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ))
        (fun _ : Fin 1 ↦ (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ))) := by
    rw [Fintype.linearIndependent_iff]; intro c hc x
    have h0 := congrArg (eval ![1, 0]) hc; have h1 := congrArg (eval ![0, 1]) hc
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
      smul_eq_C_mul, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    rcases x with i | j
    · fin_cases i; exact h0
    · fin_cases j; exact h1
  refine ⟨P₁, P₂,
    isHermitianPoly_hermitianFormPoly (LinearMap.isSymm_indefiniteHermitianForm 1 1 0),
    isBihomogeneous_hermitianFormPoly _,
    hermitianFormPoly_indefiniteHermitianForm_ne_zero (by omega),
    hermitianRank_eq_of_signedSOS hli hP₁_eq, ?_, fun h0 ↦ by
      have := congrArg (eval fun _ ↦ (1 : ℂ)) h0; simp [P₂] at this⟩
  rw [isHermitianPoly_iff_forall_im_evalConj_eq_zero]; push Not
  exact ⟨fun _ ↦ Complex.I, by simp [P₂]⟩

end Witnesses

end MvPolynomial
