module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Algebra.CentralSimple.ReducedCharpoly
import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Polynomial Spectral Counting, Hermitian Inertia Bounds, and Orthogonal Projections

For Hermitian matrices over `[RCLike 𝕜]`, this module develops real polynomial functional calculus
and exact eigenvalue-threshold counting identities, real-to-`𝕜` spectral lifting, Kronecker
multiplicity amplification (`A ⊗ₖ 1`), isometric compression threshold bounds from eigenvalue
interlacing, the Hermitian inertia bound `Matrix.IsHermitian.inertiaBound`, and the spectral
resolution and Frobenius trace-orthogonality theory of orthogonal projections (`IsStarProjection`).

## Main declarations

- `IsHermitian.aeval`, `IsHermitian.aeval_mulVec_eigenvectorBasis`,
  `IsHermitian.aeval_eq_conj_diagonal`, `IsHermitian.card_eigenvalues_aeval`,
  `IsHermitian.card_eigenvalues_aeval_ge`, `IsHermitian.card_eigenvalues_aeval_le`:
  real polynomial functional calculus and exact spectral-mapping threshold counts.
- `IsHermitian.card_eigenvalues₀_eq_card_eigenvaluesInc`,
  `IsHermitian.card_eigenvalues_eq_card_eigenvaluesInc`: count equivalences across eigenvalue
  enumerations.
- `IsHermitian.map_algebraMap_real`, `IsHermitian.eigenvalues_map_algebraMap_real`,
  `IsHermitian.card_eigenvalues_map_algebraMap_real_ge`,
  `IsHermitian.card_eigenvalues_map_algebraMap_real_le`: invariance of Hermitian spectra under
  `algebraMap ℝ 𝕜`.
- `IsHermitian.kronecker_one`, `IsHermitian.card_eigenvalues_kronecker_one`,
  `IsHermitian.card_eigenvalues_kronecker_one_ge`,
  `IsHermitian.card_eigenvalues_kronecker_one_le`: Kronecker multiplicity amplification.
- `Interlaces.card_eigenvalues_ge_le`, `Interlaces.card_eigenvalues_le_le`,
  `Interlaces.card_le_card_eigenvalues_ge`, `Interlaces.card_le_card_eigenvalues_le`,
  `IsHermitian.card_le_card_eigenvalues_ge_of_conjTranspose_mul_mul`,
  `IsHermitian.card_le_card_eigenvalues_le_of_conjTranspose_mul_mul`: isometric compression
  threshold bounds from Cauchy/Poincare interlacing.
- `IsHermitian.inertiaBound`, `IsHermitian.inertiaBound_def`, `IsHermitian.inertiaBound_congr`,
  `IsHermitian.inertiaBound_le_card`, `IsHermitian.inertiaBound_zero`,
  `IsHermitian.inertiaBound_neg`, `IsHermitian.inertiaBound_map_algebraMap_real`,
  `IsHermitian.inertiaBound_eq_card_zero_add_min`, `IsHermitian.inertiaBound_eq_nullity_add_min`,
  `IsHermitian.inertiaBound_mul_mul_conjTranspose`: Hermitian inertia bound and Sylvester
  invariance.
- `IsStarProjection.isHermitian`, `isStarProjection_eigenvalues_eq_zero_or_one`,
  `isStarProjection_trace_eq_rank`, `isStarProjection_re_trace_eq_rank`,
  `isStarProjection_transpose`, `re_trace_conjTranspose_mul_nonneg_of_isStarProjection`,
  `trace_conjTranspose_mul_eq_zero_iff_mul_eq_zero_of_isStarProjection`,
  `frobenius_inner_eq_zero_iff_mul_eq_zero_of_isStarProjection`,
  `isStarProjection_sum_of_pairwise_mul_eq_zero`,
  `mul_eq_zero_of_sum_isStarProjection_eq_one`, `IsStarProjection.exists_orthonormal_sum_vecMulVec`,
  `isStarProjection_sum_vecMulVec`, `trace_conjTranspose_mul_sum_vecMulVec`,
  `trace_conjTranspose_mul_eq_zero_iff_forall_inner_eq_zero`: spectral resolution and Frobenius
  trace-orthogonality of orthogonal projections.
- `exists_hermitian_inertiaBound_and_aeval_fin_two`,
  `exists_isStarProjection_orthogonal_and_nonorthogonal_fin_two`: explicit `Fin 2` witnesses.
-/

@[expose] public section

open scoped Finset InnerProductSpace Kronecker Matrix Polynomial

namespace Matrix

/-! ### 1. Real Polynomial Functional Calculus and Spectral Counting -/

section RealCastBasic

/-- Casting a real symmetric matrix to an `RCLike` scalar field `𝕜` via `algebraMap ℝ 𝕜` yields a
Hermitian matrix. -/
theorem IsHermitian.map_algebraMap_real {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : (A.map (algebraMap ℝ 𝕜)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, RCLike.algebraMap_eq_ofReal, RCLike.star_def,
    RCLike.conj_ofReal]
  exact congrArg RCLike.ofReal (congrFun (congrFun hA.eq i) j)

end RealCastBasic

section PolynomialFunctionalCalculus

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma aeval_diagonal_ofReal (d : n → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (diagonal fun i ↦ (d i : 𝕜)) p =
      diagonal fun i ↦ RCLike.ofReal (K := 𝕜) (p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      diagonal_pow]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
    · simp [hij]

private lemma multiset_map_eigenvalues_eq_of_charpoly {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {d : m → ℝ} (hchar : A.charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have hroots : A.charpoly.roots = Multiset.map (RCLike.ofReal ∘ d) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmap := congrArg (Multiset.map (RCLike.re (K := 𝕜)))
    (hA.roots_charpoly_eq_eigenvalues.symm.trans hroots)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using hmap

private lemma card_eigenvalues_eq_of_charpoly {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {d : m → ℝ} (hchar : A.charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜)))
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : n | P (hA.eigenvalues i)} = #{j : m | P (d j)} := by
  have h := congrArg (fun s ↦ Multiset.card (Multiset.filter P s))
    (multiset_map_eigenvalues_eq_of_charpoly hA hchar)
  simpa only [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val,
    Function.comp_def] using h

/-- Evaluating a real polynomial `p : ℝ[X]` at a Hermitian matrix `A` yields a Hermitian matrix
diagonalized by the eigenbasis of `A`. -/
theorem IsHermitian.aeval_eq_conj_diagonal {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℝ[X]) :
    Polynomial.aeval A p =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ RCLike.ofReal (K := 𝕜) (p.eval (hA.eigenvalues i))) *
        (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  let φ : Matrix n n 𝕜 →ₐ[ℝ] Matrix n n 𝕜 :=
    ((Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hA.eigenvectorUnitary).toAlgEquiv.restrictScalars
      ℝ).toAlgHom
  have hspec : A = φ (diagonal fun i ↦ (hA.eigenvalues i : 𝕜)) := by
    simpa [φ, Function.comp_def] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Polynomial.aeval_algHom_apply φ, aeval_diagonal_ofReal]
  simp [φ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]

/-- Evaluating a real polynomial `p : ℝ[X]` at a Hermitian matrix `A` preserves Hermiticity. -/
theorem IsHermitian.aeval {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℝ[X]) :
    (Polynomial.aeval A p).IsHermitian := by
  rw [hA.aeval_eq_conj_diagonal p]
  exact isHermitian_mul_mul_conjTranspose _
    (isHermitian_diagonal_of_self_adjoint _ (by ext i; simp))

/-- Every eigenvector `hA.eigenvectorBasis j` of a Hermitian matrix `A` is an eigenvector of
`Polynomial.aeval A p` with eigenvalue `p.eval (hA.eigenvalues j)`. -/
theorem IsHermitian.aeval_mulVec_eigenvectorBasis {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (p : ℝ[X]) (j : n) :
    Polynomial.aeval A p *ᵥ ⇑(hA.eigenvectorBasis j) =
      (p.eval (hA.eigenvalues j)) • ⇑(hA.eigenvectorBasis j) := by
  rw [hA.aeval_eq_conj_diagonal p, ← mulVec_mulVec, ← mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, hA.star_eigenvectorUnitary_mulVec j,
    diagonal_mulVec_single, mul_one, mulVec_single, hA.eigenvectorUnitary_col_eq j,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), op_smul_eq_smul]

/-- Spectral mapping for eigenvalue counts: for any predicate `P : ℝ → Prop`, the eigenvalues of
`Polynomial.aeval A p` satisfying `P` match in multiplicity the values `p.eval (hA.eigenvalues i)`
satisfying `P`. -/
theorem IsHermitian.card_eigenvalues_aeval {A : Matrix n n 𝕜} (hA : A.IsHermitian) (p : ℝ[X])
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : n | P ((hA.aeval p).eigenvalues i)} = #{i : n | P (p.eval (hA.eigenvalues i))} := by
  refine card_eigenvalues_eq_of_charpoly (hA.aeval p) ?_ P
  rw [hA.aeval_eq_conj_diagonal p, charpoly_mul_comm, ← Matrix.mul_assoc]
  have hunit : (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
      (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hunit, Matrix.one_mul, charpoly_diagonal]

/-- Exact upper-threshold eigenvalue count for a real polynomial of a Hermitian matrix. -/
theorem IsHermitian.card_eigenvalues_aeval_ge {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (p : ℝ[X]) (c : ℝ) :
    #{i : n | c ≤ (hA.aeval p).eigenvalues i} = #{i : n | c ≤ p.eval (hA.eigenvalues i)} :=
  hA.card_eigenvalues_aeval p (fun x ↦ c ≤ x)

/-- Exact lower-threshold eigenvalue count for a real polynomial of a Hermitian matrix. -/
theorem IsHermitian.card_eigenvalues_aeval_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (p : ℝ[X]) (c : ℝ) :
    #{i : n | (hA.aeval p).eigenvalues i ≤ c} = #{i : n | p.eval (hA.eigenvalues i) ≤ c} :=
  hA.card_eigenvalues_aeval p (fun x ↦ x ≤ c)

/-- Eigenvalue predicate counts coincide between the decreasing enumeration `eigenvalues₀` and the
ascending enumeration `eigenvaluesInc`. -/
theorem IsHermitian.card_eigenvalues₀_eq_card_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card n) | P (hA.eigenvalues₀ i)} =
      #{i : Fin (Fintype.card n) | P (hA.eigenvaluesInc i)} := by
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun k hk ↦ ⟨k.rev, ?_, Fin.rev_rev k⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, eigenvaluesInc_rev_eq_eigenvalues₀]
      at hi ⊢
    exact hi
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by simpa only [eigenvaluesInc_def] using hk.2⟩

/-- Eigenvalue predicate counts coincide between the matrix-indexed enumeration `eigenvalues` and
the ascending enumeration `eigenvaluesInc`. -/
theorem IsHermitian.card_eigenvalues_eq_card_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : n | P (hA.eigenvalues i)} = #{i : Fin (Fintype.card n) | P (hA.eigenvaluesInc i)} := by
  rw [← Fintype.card_subtype]
  exact (hA.card_eigenvalues_eq_card_eigenvalues₀ P).trans
    (hA.card_eigenvalues₀_eq_card_eigenvaluesInc P)

/-- Casting a real symmetric matrix to an `RCLike` field `𝕜` preserves its matrix-indexed
eigenvalue function `eigenvalues`. -/
theorem IsHermitian.eigenvalues_map_algebraMap_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).eigenvalues = hA.eigenvalues := by
  ext i
  exact congrFun (hA.eigenvalues₀_map_algebraMap (hA.map_algebraMap_real (𝕜 := 𝕜))) _

/-- Casting a real symmetric matrix to `𝕜` preserves upper-threshold eigenvalue counts. -/
theorem IsHermitian.card_eigenvalues_map_algebraMap_real_ge {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (c : ℝ) :
    #{i : n | c ≤ (hA.map_algebraMap_real (𝕜 := 𝕜)).eigenvalues i} =
      #{i : n | c ≤ hA.eigenvalues i} := by
  rw [hA.eigenvalues_map_algebraMap_real (𝕜 := 𝕜)]

/-- Casting a real symmetric matrix to `𝕜` preserves lower-threshold eigenvalue counts. -/
theorem IsHermitian.card_eigenvalues_map_algebraMap_real_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (c : ℝ) :
    #{i : n | (hA.map_algebraMap_real (𝕜 := 𝕜)).eigenvalues i ≤ c} =
      #{i : n | hA.eigenvalues i ≤ c} := by
  rw [hA.eigenvalues_map_algebraMap_real (𝕜 := 𝕜)]

end PolynomialFunctionalCalculus

/-! ### 2. Kronecker Multiplicity Amplification -/

/-- Tensoring a Hermitian matrix `A` on the right by an identity matrix produces a Hermitian matrix
`A ⊗ₖ 1`. -/
theorem IsHermitian.kronecker_one {R m n : Type*} [CommSemiring R] [StarRing R] [DecidableEq m]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    (A ⊗ₖ (1 : Matrix m m R)).IsHermitian :=
  hA.kronecker isHermitian_one

section KroneckerAmplification

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Tensoring a Hermitian matrix `A` with the identity matrix `1 : Matrix m m 𝕜` multiplies every
eigenvalue predicate count by `Fintype.card m`. -/
theorem IsHermitian.card_eigenvalues_kronecker_one {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (P : ℝ → Prop) [DecidablePred P] :
    #{ij : n × m | P ((hA.kronecker_one (m := m)).eigenvalues ij)} =
      Fintype.card m * #{i : n | P (hA.eigenvalues i)} := by
  have hchar : (A ⊗ₖ (1 : Matrix m m 𝕜)).charpoly =
      ∏ ij : n × m, (Polynomial.X - Polynomial.C (hA.eigenvalues ij.1 : 𝕜)) := by
    rw [Matrix.charpoly_kronecker_one, hA.charpoly_eq, Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ, Finset.prod_pow]
  rw [card_eigenvalues_eq_of_charpoly (hA.kronecker_one (m := m)) hchar P]
  have hfilt : Finset.filter (fun ij : n × m ↦ P (hA.eigenvalues ij.1)) Finset.univ =
      (Finset.filter (fun i : n ↦ P (hA.eigenvalues i)) Finset.univ) ×ˢ
        (Finset.univ : Finset m) := by
    ext ⟨i, j⟩
    simp
  rw [hfilt, Finset.card_product, Finset.card_univ, mul_comm]

/-- Tensoring a Hermitian matrix `A` with `1 : Matrix m m 𝕜` multiplies the count of eigenvalues
at least `c` by `Fintype.card m`. -/
theorem IsHermitian.card_eigenvalues_kronecker_one_ge {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (c : ℝ) :
    #{ij : n × m | c ≤ (hA.kronecker_one (m := m)).eigenvalues ij} =
      Fintype.card m * #{i : n | c ≤ hA.eigenvalues i} :=
  hA.card_eigenvalues_kronecker_one (fun x ↦ c ≤ x)

/-- Tensoring a Hermitian matrix `A` with `1 : Matrix m m 𝕜` multiplies the count of eigenvalues
at most `c` by `Fintype.card m`. -/
theorem IsHermitian.card_eigenvalues_kronecker_one_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (c : ℝ) :
    #{ij : n × m | (hA.kronecker_one (m := m)).eigenvalues ij ≤ c} =
      Fintype.card m * #{i : n | hA.eigenvalues i ≤ c} :=
  hA.card_eigenvalues_kronecker_one (fun x ↦ x ≤ c)

end KroneckerAmplification

/-! ### 3. Isometric Compression Threshold Bounds -/

section CompressionBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- If `B` interlaces `A`, then `A` has at least as many eigenvalues `≥ c` as `B`. -/
theorem Interlaces.card_eigenvalues_ge_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) (c : ℝ) :
    #{j : m | c ≤ hB.eigenvalues j} ≤ #{i : n | c ≤ hA.eigenvalues i} := by
  rw [hB.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ c ≤ x),
    hA.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ c ≤ x)]
  let f : Fin (Fintype.card m) → Fin (Fintype.card n) :=
    fun j ↦ ⟨j.val + (Fintype.card n - Fintype.card m), by have := j.isLt; have := h.card_le; omega⟩
  refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans (h.eigenvaluesInc_le j)
  · exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hEq))

/-- If `B` interlaces `A`, then `A` has at least as many eigenvalues `≤ c` as `B`. -/
theorem Interlaces.card_eigenvalues_le_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) (c : ℝ) :
    #{j : m | hB.eigenvalues j ≤ c} ≤ #{i : n | hA.eigenvalues i ≤ c} := by
  rw [hB.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ x ≤ c),
    hA.card_eigenvalues_eq_card_eigenvaluesInc (fun x ↦ x ≤ c)]
  refine Finset.card_le_card_of_injOn (Fin.castLE h.card_le) (fun j hj ↦ ?_)
    (fun _ _ _ _ hEq ↦ Fin.castLE_injective h.card_le hEq)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact (h.le_eigenvaluesInc j).trans hj

/-- If `B` interlaces `A` and every eigenvalue of `B` is at least `c`, then `A` has at least
`Fintype.card m` eigenvalues `≥ c`. -/
theorem Interlaces.card_le_card_eigenvalues_ge {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) {c : ℝ}
    (hc : ∀ j, c ≤ hB.eigenvalues j) :
    Fintype.card m ≤ #{i : n | c ≤ hA.eigenvalues i} := by
  have hfull : #{j : m | c ≤ hB.eigenvalues j} = Fintype.card m := by
    rw [Finset.filter_true_of_mem fun j _ ↦ hc j, Finset.card_univ]
  exact hfull ▸ h.card_eigenvalues_ge_le c

/-- If `B` interlaces `A` and every eigenvalue of `B` is at most `c`, then `A` has at least
`Fintype.card m` eigenvalues `≤ c`. -/
theorem Interlaces.card_le_card_eigenvalues_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) {c : ℝ}
    (hc : ∀ j, hB.eigenvalues j ≤ c) :
    Fintype.card m ≤ #{i : n | hA.eigenvalues i ≤ c} := by
  have hfull : #{j : m | hB.eigenvalues j ≤ c} = Fintype.card m := by
    rw [Finset.filter_true_of_mem fun j _ ↦ hc j, Finset.card_univ]
  exact hfull ▸ h.card_eigenvalues_le_le c

/-- If an isometric compression `Uᴴ * A * U` of a Hermitian matrix `A` equals a real diagonal matrix
with entries `≥ c`, then `A` has at least `Fintype.card m` eigenvalues `≥ c`. -/
theorem IsHermitian.card_le_card_eigenvalues_ge_of_conjTranspose_mul_mul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1) {d : m → ℝ}
    (hUAU : Uᴴ * A * U = diagonal fun j ↦ (d j : 𝕜)) {c : ℝ} (hc : ∀ j, c ≤ d j) :
    Fintype.card m ≤ #{i : n | c ≤ hA.eigenvalues i} := by
  have hB : (Uᴴ * A * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hA
  have hinter : Interlaces hB hA := Interlaces.conjTranspose_mul_mul hA hU
  have hchar : (Uᴴ * A * U).charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜)) := by
    rw [hUAU, charpoly_diagonal]
  have hcount : #{j : m | c ≤ hB.eigenvalues j} = Fintype.card m := by
    rw [card_eigenvalues_eq_of_charpoly hB hchar (fun x ↦ c ≤ x),
      Finset.filter_true_of_mem fun j _ ↦ hc j, Finset.card_univ]
  exact hcount ▸ hinter.card_eigenvalues_ge_le c

/-- If an isometric compression `Uᴴ * A * U` of a Hermitian matrix `A` equals a real diagonal matrix
with entries `≤ c`, then `A` has at least `Fintype.card m` eigenvalues `≤ c`. -/
theorem IsHermitian.card_le_card_eigenvalues_le_of_conjTranspose_mul_mul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {U : Matrix n m 𝕜} (hU : Uᴴ * U = 1) {d : m → ℝ}
    (hUAU : Uᴴ * A * U = diagonal fun j ↦ (d j : 𝕜)) {c : ℝ} (hc : ∀ j, d j ≤ c) :
    Fintype.card m ≤ #{i : n | hA.eigenvalues i ≤ c} := by
  have hB : (Uᴴ * A * U).IsHermitian := isHermitian_conjTranspose_mul_mul U hA
  have hinter : Interlaces hB hA := Interlaces.conjTranspose_mul_mul hA hU
  have hchar : (Uᴴ * A * U).charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜)) := by
    rw [hUAU, charpoly_diagonal]
  have hcount : #{j : m | hB.eigenvalues j ≤ c} = Fintype.card m := by
    rw [card_eigenvalues_eq_of_charpoly hB hchar (fun x ↦ x ≤ c),
      Finset.filter_true_of_mem fun j _ ↦ hc j, Finset.card_univ]
  exact hcount ▸ hinter.card_eigenvalues_le_le c

end CompressionBounds

/-! ### 4. Hermitian Inertia Bound -/

private lemma card_filter_nonneg_eq_add {n : Type*} [Fintype n] (f : n → ℝ) :
    #{i : n | 0 ≤ f i} = #{i : n | f i = 0} + #{i : n | 0 < f i} := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm id, fun h ↦ h.elim (fun h0 ↦ h0.symm.le) le_of_lt⟩
  · rw [Finset.disjoint_filter]; exact fun _ _ h0 hpos ↦ hpos.ne' h0

section InertiaBound

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Hermitian inertia bound `min (#{i | 0 ≤ λᵢ(A)}) (#{i | λᵢ(A) ≤ 0})`, governing the
largest dimension of a totally isotropic subspace (and Cvetkovic-type spectral bounds). -/
noncomputable def IsHermitian.inertiaBound {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℕ :=
  min (#{i : n | 0 ≤ hA.eigenvalues i}) (#{i : n | hA.eigenvalues i ≤ 0})

/-- Definitional formula for `Matrix.IsHermitian.inertiaBound`. -/
theorem IsHermitian.inertiaBound_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.inertiaBound = min (#{i : n | 0 ≤ hA.eigenvalues i}) (#{i : n | hA.eigenvalues i ≤ 0}) :=
  rfl

/-- `IsHermitian.inertiaBound` depends only on the matrix, not on the proof of Hermiticity. -/
theorem IsHermitian.inertiaBound_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.inertiaBound = hB.inertiaBound := by
  subst h; rfl

/-- The inertia bound of a Hermitian matrix never exceeds its size `Fintype.card n`. -/
theorem IsHermitian.inertiaBound_le_card {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.inertiaBound ≤ Fintype.card n := by
  refine (min_le_left _ _).trans ?_
  rw [← Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- Decomposition of `inertiaBound` into the zero-eigenvalue multiplicity plus the minimum of the
strictly positive and strictly negative eigenvalue counts. -/
theorem IsHermitian.inertiaBound_eq_card_zero_add_min {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.inertiaBound =
      #{i : n | hA.eigenvalues i = 0} +
        min (#{i : n | 0 < hA.eigenvalues i}) (#{i : n | hA.eigenvalues i < 0}) := by
  have hnonpos : #{i : n | hA.eigenvalues i ≤ 0} =
      #{i : n | hA.eigenvalues i = 0} + #{i : n | hA.eigenvalues i < 0} := by
    simpa [neg_eq_zero, neg_nonneg, neg_pos] using
      card_filter_nonneg_eq_add (fun i ↦ -hA.eigenvalues i)
  rw [inertiaBound_def, card_filter_nonneg_eq_add, hnonpos, min_add_add_left]

/-- Exact formula expressing `IsHermitian.inertiaBound` in terms of `Matrix.nullity`,
`IsHermitian.posInertia`, and `IsHermitian.negInertia`. -/
theorem IsHermitian.inertiaBound_eq_nullity_add_min {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.inertiaBound = A.nullity + min hA.posInertia hA.negInertia := by
  rw [hA.inertiaBound_eq_card_zero_add_min, hA.card_eigenvalues_eq_zero,
    hA.posInertia_def, hA.negInertia_def]

/-- The zero matrix has inertia bound equal to its size `Fintype.card n`. -/
@[simp, grind =]
theorem IsHermitian.inertiaBound_zero :
    (isHermitian_zero : (0 : Matrix n n 𝕜).IsHermitian).inertiaBound = Fintype.card n := by
  rw [IsHermitian.inertiaBound_eq_nullity_add_min, Matrix.nullity_zero,
    IsHermitian.posInertia_zero, IsHermitian.negInertia_zero, min_self, add_zero]

/-- Negating a Hermitian matrix preserves its inertia bound. -/
@[simp, grind =]
theorem IsHermitian.inertiaBound_neg {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.neg.inertiaBound = hA.inertiaBound := by
  rw [hA.neg.inertiaBound_eq_nullity_add_min, hA.inertiaBound_eq_nullity_add_min,
    Matrix.nullity_neg, hA.posInertia_neg, hA.negInertia_neg, min_comm]

/-- Casting a real symmetric matrix to an `RCLike` scalar field `𝕜` preserves its inertia bound. -/
@[grind =]
theorem IsHermitian.inertiaBound_map_algebraMap_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).inertiaBound = hA.inertiaBound := by
  rw [inertiaBound_def, inertiaBound_def, hA.eigenvalues_map_algebraMap_real (𝕜 := 𝕜)]

/-- **Sylvester invariance of the Hermitian inertia bound**: congruence `P * A * Pᴴ` by an
invertible matrix `P` preserves `IsHermitian.inertiaBound`. -/
theorem IsHermitian.inertiaBound_mul_mul_conjTranspose {A P : Matrix n n 𝕜} (hP : IsUnit P.det)
    (hA : A.IsHermitian) :
    (isHermitian_mul_mul_conjTranspose P hA).inertiaBound = hA.inertiaBound := by
  have hPH : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP.star
  rw [(isHermitian_mul_mul_conjTranspose P hA).inertiaBound_eq_nullity_add_min,
    hA.inertiaBound_eq_nullity_add_min, Matrix.nullity_congr hP hPH A,
    hA.posInertia_congr hP, hA.negInertia_congr hP]

end InertiaBound

/-! ### 5. Orthogonal Projections, Trace-Orthogonality, and Spectral Resolution -/

section StarProjectionBasic

/-- Every star projection matrix (`IsStarProjection P`) is Hermitian. -/
theorem _root_.IsStarProjection.isHermitian {R m : Type*} [NonUnitalNonAssocSemiring R]
    [StarRing R] [Fintype m] {P : Matrix m m R} (hP : IsStarProjection P) :
    P.IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr hP.isSelfAdjoint

/-- The transpose of an orthogonal projection matrix over a commutative star semiring is again an
orthogonal projection. -/
theorem isStarProjection_transpose {R m : Type*} [CommSemiring R] [StarRing R] [Fintype m]
    {P : Matrix m m R} (hP : IsStarProjection P) :
    IsStarProjection Pᵀ := by
  refine ⟨?_, ?_⟩
  · change Pᵀ * Pᵀ = Pᵀ
    rw [← Matrix.transpose_mul, hP.isIdempotentElem.eq]
  · change Pᵀᴴ = Pᵀ
    ext i j
    have hij := congrFun (congrFun hP.isHermitian.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using hij

/-- A finite sum of pairwise orthogonal (`P i * P j = 0` for `i ≠ j`) star projections is a star
projection. -/
theorem isStarProjection_sum_of_pairwise_mul_eq_zero {R m ι : Type*} [Semiring R] [StarRing R]
    [Fintype m] {s : Finset ι} {P : ι → Matrix m m R}
    (hP : ∀ i ∈ s, IsStarProjection (P i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    IsStarProjection (∑ i ∈ s, P i) := by
  refine ⟨?_, ?_⟩
  · change (∑ i ∈ s, P i) * (∑ j ∈ s, P j) = ∑ i ∈ s, P i
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j hj hji ↦ hpair i hi j hj hji.symm)
      (fun hi' ↦ (hi' hi).elim)]
    exact (hP i hi).isIdempotentElem.eq
  · change star (∑ i ∈ s, P i) = ∑ i ∈ s, P i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hP i hi).isSelfAdjoint

end StarProjectionBasic

section StarProjectionEigenvalues

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every eigenvalue of an orthogonal projection matrix (`IsStarProjection P`) is either `0` or
`1`. -/
theorem isStarProjection_eigenvalues_eq_zero_or_one {P : Matrix n n 𝕜} (hP : IsStarProjection P)
    (i : n) :
    hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  let hH := hP.isHermitian
  let v : n → 𝕜 := ⇑(hH.eigenvectorBasis i)
  have hv0 : v ≠ 0 := by
    intro h0
    exact hH.eigenvectorBasis.orthonormal.ne_zero i
      (WithLp.ofLp_injective 2 (by simpa [v] using h0))
  have hv : P *ᵥ v = (hH.eigenvalues i) • v := hH.mulVec_eigenvectorBasis i
  have hidem : (P * P) *ᵥ v = P *ᵥ v := by rw [hP.isIdempotentElem.eq]
  rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul] at hidem
  have hsub : (hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) • v = 0 := by
    rw [sub_smul, hidem, sub_self]
  have hmul : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by
    have hcoeff : hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hv0
    linarith
  exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp

end StarProjectionEigenvalues

section StarProjectionSpectral

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The trace of an orthogonal projection matrix equals its rank (cast to the scalar field `𝕜`). -/
theorem isStarProjection_trace_eq_rank {P : Matrix n n 𝕜} (hP : IsStarProjection P) :
    P.trace = (P.rank : 𝕜) := by
  classical
  let hH := hP.isHermitian
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases isStarProjection_eigenvalues_eq_zero_or_one hP i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The real part of the trace of an orthogonal projection matrix equals its rank. -/
theorem isStarProjection_re_trace_eq_rank {P : Matrix n n 𝕜} (hP : IsStarProjection P) :
    RCLike.re P.trace = (P.rank : ℝ) := by
  rw [isStarProjection_trace_eq_rank hP]
  simp

private lemma trace_conjTranspose_mul_eq_trace_mul_conjTranspose_mul_self
    {P Q : Matrix n n 𝕜} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (Pᴴ * Q).trace = ((P * Q)ᴴ * (P * Q)).trace := by
  have hPs : Pᴴ = P := hP.isHermitian.eq
  have hQs : Qᴴ = Q := hQ.isHermitian.eq
  have hPi : P * P = P := hP.isIdempotentElem.eq
  have hQi : Q * Q = Q := hQ.isIdempotentElem.eq
  calc (Pᴴ * Q).trace
      = (P * Q).trace := by rw [hPs]
    _ = (Q * P).trace := trace_mul_comm P Q
    _ = ((Q * Q) * P).trace := by rw [hQi]
    _ = (Q * (Q * P)).trace := by rw [Matrix.mul_assoc]
    _ = ((Q * P) * Q).trace := trace_mul_comm Q (Q * P)
    _ = (Q * (P * P) * Q).trace := by rw [hPi]
    _ = ((P * Q)ᴴ * (P * Q)).trace := by
      simp only [conjTranspose_mul, hQs, hPs, Matrix.mul_assoc]

/-- The real part of the Frobenius inner product `(Pᴴ * Q).trace` of two orthogonal projections is
always nonnegative. -/
theorem re_trace_conjTranspose_mul_nonneg_of_isStarProjection {P Q : Matrix n n 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    0 ≤ RCLike.re (Pᴴ * Q).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [trace_conjTranspose_mul_eq_trace_mul_conjTranspose_mul_self hP hQ,
    ← frobenius_inner_eq_trace_conjTranspose_mul, ← norm_sq_eq_re_inner (𝕜 := 𝕜)]
  exact sq_nonneg _

/-- Two orthogonal projections satisfy `(Pᴴ * Q).trace = 0` if and only if `P * Q = 0`. -/
theorem trace_conjTranspose_mul_eq_zero_iff_mul_eq_zero_of_isStarProjection {P Q : Matrix n n 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (Pᴴ * Q).trace = 0 ↔ P * Q = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [trace_conjTranspose_mul_eq_trace_mul_conjTranspose_mul_self hP hQ,
    ← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_zero]

open scoped Matrix.Norms.Frobenius in
/-- Two orthogonal projections are orthogonal in the Frobenius inner product if and only if their
product vanishes. -/
theorem frobenius_inner_eq_zero_iff_mul_eq_zero_of_isStarProjection {P Q : Matrix n n 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ⟪P, Q⟫_𝕜 = 0 ↔ P * Q = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul]
  exact trace_conjTranspose_mul_eq_zero_iff_mul_eq_zero_of_isStarProjection hP hQ

/-- If a finite family of orthogonal projections sums to the identity matrix `1`, then distinct
projections in the family are pairwise orthogonal (`P i * P j = 0`). -/
theorem mul_eq_zero_of_sum_isStarProjection_eq_one [DecidableEq n] {ι : Type*} [Fintype ι]
    {P : ι → Matrix n n 𝕜} (hP : ∀ i, IsStarProjection (P i))
    (hsum : ∑ i, P i = 1) {i j : ι} (hij : i ≠ j) :
    P i * P j = 0 := by
  classical
  have hmul : ∑ k : ι, (P i)ᴴ * P k = P i := by
    rw [← Finset.mul_sum, hsum, Matrix.mul_one, (hP i).isHermitian.eq]
  have hre : ∑ k : ι, RCLike.re ((P i)ᴴ * P k).trace = RCLike.re (P i).trace := by
    have htr := congrArg (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) hmul
    simpa only [trace_sum, map_sum] using htr
  have hdiag : RCLike.re ((P i)ᴴ * P i).trace = RCLike.re (P i).trace := by
    have hPi : (P i)ᴴ * P i = P i := by
      rw [(hP i).isHermitian.eq, (hP i).isIdempotentElem.eq]
    rw [hPi]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag] at hre
  have herase : ∑ k ∈ Finset.univ.erase i, RCLike.re ((P i)ᴴ * P k).trace = 0 := by linarith
  have hj0 : RCLike.re ((P i)ᴴ * P j).trace = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      re_trace_conjTranspose_mul_nonneg_of_isStarProjection (hP i) (hP k)).mp herase j
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  open scoped Matrix.Norms.Frobenius in
  rw [trace_conjTranspose_mul_eq_trace_mul_conjTranspose_mul_self (hP i) (hP j),
    ← frobenius_inner_eq_trace_conjTranspose_mul, ← norm_sq_eq_re_inner (𝕜 := 𝕜),
    sq_eq_zero_iff, norm_eq_zero] at hj0
  exact hj0

/-- **Spectral resolution of an orthogonal projection**: every orthogonal projection `P` decomposes
as a sum of `P.rank` mutually orthogonal rank-one outer products `v k ⊗ (v k)*` for an orthonormal
family `v : Fin P.rank → EuclideanSpace 𝕜 n`. -/
theorem _root_.IsStarProjection.exists_orthonormal_sum_vecMulVec {P : Matrix n n 𝕜}
    (hP : IsStarProjection P) :
    ∃ v : Fin P.rank → EuclideanSpace 𝕜 n, Orthonormal 𝕜 v ∧
      P = ∑ k, vecMulVec (v k).ofLp (star (v k).ofLp) := by
  classical
  let hH := hP.isHermitian
  let e : Fin P.rank ≃ {i : n // hH.eigenvalues i ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hH.rank_eq_card_non_zero_eigs])
  refine ⟨fun k ↦ hH.eigenvectorBasis (e k).val,
    hH.eigenvectorBasis.orthonormal.comp (fun k ↦ (e k).val)
        (Subtype.val_injective.comp e.injective),
    ?_⟩
  ext a b
  have hspec : P = (hH.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hH.eigenvalues i : 𝕜)) *
      (hH.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply,
    Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  have hterm : ∀ i : n,
      (hH.eigenvectorBasis i).ofLp a * (hH.eigenvalues i : 𝕜) *
        star ((hH.eigenvectorBasis i).ofLp b) =
      if hH.eigenvalues i ≠ 0 then
        (hH.eigenvectorBasis i).ofLp a * star ((hH.eigenvectorBasis i).ofLp b)
      else 0 := fun i ↦ by
    rcases isStarProjection_eigenvalues_eq_zero_or_one hP i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum : ∑ i : n, (hH.eigenvectorBasis i).ofLp a * (hH.eigenvalues i : 𝕜) *
        star ((hH.eigenvectorBasis i).ofLp b) =
      ∑ i : {i : n // hH.eigenvalues i ≠ 0},
        (hH.eigenvectorBasis i.val).ofLp a * star ((hH.eigenvectorBasis i.val).ofLp b) := by
    simp_rw [hterm, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.filter (fun i ↦ hH.eigenvalues i ≠ 0) Finset.univ)
      (p := fun i ↦ hH.eigenvalues i ≠ 0) (fun _ ↦ by simp)
      (fun i ↦ (hH.eigenvectorBasis i).ofLp a * star ((hH.eigenvectorBasis i).ofLp b)))
  rw [hsum]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- A sum of rank-one outer products `v k ⊗ (v k)*` indexed by an orthonormal family `v` is an
orthogonal projection. -/
theorem isStarProjection_sum_vecMulVec {ι : Type*} [Fintype ι] {v : ι → EuclideanSpace 𝕜 n}
    (hv : Orthonormal 𝕜 v) :
    IsStarProjection (∑ k : ι, vecMulVec (v k).ofLp (star (v k).ofLp)) := by
  have hmul : ∀ k l : ι,
      vecMulVec (v k).ofLp (star (v k).ofLp) * vecMulVec (v l).ofLp (star (v l).ofLp) =
        ⟪v k, v l⟫_𝕜 • vecMulVec (v k).ofLp (star (v l).ofLp) := fun k l ↦ by
    ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply']
    calc ∑ c : n, (v k).ofLp a * star ((v k).ofLp c) * ((v l).ofLp c * star ((v l).ofLp b))
        = ∑ c : n, (star ((v k).ofLp c) * (v l).ofLp c) *
            ((v k).ofLp a * star ((v l).ofLp b)) := by
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ c : n, star ((v k).ofLp c) * (v l).ofLp c) *
            ((v k).ofLp a * star ((v l).ofLp b)) := (Finset.sum_mul ..).symm
      _ = (∑ c : n, (starRingEnd 𝕜) ((v k).ofLp c) * (v l).ofLp c) *
            ((v k).ofLp a * star ((v l).ofLp b)) := by simp [RCLike.star_def]
  refine isStarProjection_sum_of_pairwise_mul_eq_zero (fun k _ ↦ ⟨?_, ?_⟩) (fun k _ l _ hkl ↦ ?_)
  · change vecMulVec (v k).ofLp (star (v k).ofLp) * vecMulVec (v k).ofLp (star (v k).ofLp) = _
    rw [hmul k k, inner_self_eq_norm_sq_to_K, hv.1 k]
    simp
  · change (vecMulVec (v k).ofLp (star (v k).ofLp))ᴴ = _
    simp [conjTranspose_vecMulVec]
  · rw [hmul k l, hv.2 hkl, zero_smul]

/-- Explicit trace formula for the Frobenius pairing of two sums of rank-one outer products:
`(Pᴴ * Q).trace = ∑ k, ∑ l, ‖⟪ψ k, φ l⟫_𝕜‖ ^ 2`. -/
theorem trace_conjTranspose_mul_sum_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : ι → EuclideanSpace 𝕜 n) (φ : κ → EuclideanSpace 𝕜 n) :
    ((∑ k : ι, vecMulVec (ψ k).ofLp (star (ψ k).ofLp))ᴴ *
      (∑ l : κ, vecMulVec (φ l).ofLp (star (φ l).ofLp))).trace =
      ∑ k : ι, ∑ l : κ, ((‖⟪ψ k, φ l⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  have hsingle : ∀ (u w : EuclideanSpace 𝕜 n),
      ((vecMulVec u.ofLp (star u.ofLp))ᴴ * vecMulVec w.ofLp (star w.ofLp)).trace =
        ((‖⟪u, w⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := fun u w ↦ by
    have hconj : (vecMulVec u.ofLp (star u.ofLp))ᴴ = vecMulVec u.ofLp (star u.ofLp) := by
      simp [conjTranspose_vecMulVec]
    rw [hconj]
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have hfactor : ∑ a : n, ∑ b : n, u.ofLp a * star (u.ofLp b) * (w.ofLp b * star (w.ofLp a)) =
        (∑ a : n, star (w.ofLp a) * u.ofLp a) * (∑ b : n, star (u.ofLp b) * w.ofLp b) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hinner1 : ∑ b : n, star (u.ofLp b) * w.ofLp b = ⟪u, w⟫_𝕜 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def]
    have hinner2 : ∑ a : n, star (w.ofLp a) * u.ofLp a = (starRingEnd 𝕜) ⟪u, w⟫_𝕜 := by
      rw [inner_conj_symm]
      simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def]
    rw [hfactor, hinner1, hinner2, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [conjTranspose_sum, Finset.sum_mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace_sum]
  exact Finset.sum_congr rfl fun l _ ↦ hsingle (ψ k) (φ l)

/-- Two sums of rank-one outer products `P = ∑ k, ψ k ⊗ (ψ k)*` and `Q = ∑ l, φ l ⊗ (φ l)*`
satisfy `(Pᴴ * Q).trace = 0` if and only if every `ψ k` is orthogonal to every `φ l`. -/
theorem trace_conjTranspose_mul_eq_zero_iff_forall_inner_eq_zero {ι κ : Type*}
    [Fintype ι] [Fintype κ] {P Q : Matrix n n 𝕜}
    {ψ : ι → EuclideanSpace 𝕜 n} {φ : κ → EuclideanSpace 𝕜 n}
    (hP : P = ∑ k : ι, vecMulVec (ψ k).ofLp (star (ψ k).ofLp))
    (hQ : Q = ∑ l : κ, vecMulVec (φ l).ofLp (star (φ l).ofLp)) :
    (Pᴴ * Q).trace = 0 ↔ ∀ k l, ⟪ψ k, φ l⟫_𝕜 = 0 := by
  rw [hP, hQ, trace_conjTranspose_mul_sum_vecMulVec]
  constructor
  · intro h k l
    have hre := congrArg (RCLike.re (K := 𝕜)) h
    simp only [map_sum, RCLike.ofReal_re, map_zero] at hre
    have hk : ∑ l' : κ, ‖⟪ψ k, φ l'⟫_𝕜‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        Finset.sum_nonneg fun l' _ ↦ sq_nonneg _).mp hre k (Finset.mem_univ k)
    have hkl : ‖⟪ψ k, φ l⟫_𝕜‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ sq_nonneg _).mp hk l (Finset.mem_univ l)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hkl)
  · intro h
    simp [h]

end StarProjectionSpectral

/-! ### 6. Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Explicit `Fin 2` witness for `IsHermitian.inertiaBound`, polynomial spectral mapping, and
Kronecker multiplicity amplification on the Pauli diagonal matrix `diag(1, -1)`. -/
theorem exists_hermitian_inertiaBound_and_aeval_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (p : ℝ[X]),
      A ≠ 0 ∧ hA.inertiaBound = 1 ∧ (hA.aeval p).inertiaBound = 2 ∧
        #{ij : Fin 2 × Fin 2 | 0 ≤ (hA.kronecker_one (m := Fin 2)).eigenvalues ij} = 2 := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint d (by ext i; simp)
  have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A, d] using congrFun (congrFun h0 0) 0
  have hpos : hA.posInertia = 1 :=
    (IsHermitian.posInertia_diagonal (𝕜 := ℝ) (d := d)).trans
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num [d])
  have hneg : hA.negInertia = 1 :=
    (IsHermitian.negInertia_diagonal (𝕜 := ℝ) (d := d)).trans
      (by rw [Finset.card_filter, Fin.sum_univ_two]; norm_num [d])
  have hnull : A.nullity = 0 := by
    rw [Matrix.nullity_diagonal, Finset.card_filter, Fin.sum_univ_two]; norm_num [d]
  have hib : hA.inertiaBound = 1 := by
    rw [hA.inertiaBound_eq_nullity_add_min, hnull, hpos, hneg]; norm_num
  let p : ℝ[X] := Polynomial.X ^ 2 - 1
  have haeval : Polynomial.aeval A p = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, A, d, sq]
  have hib_p : (hA.aeval p).inertiaBound = 2 := by
    rw [IsHermitian.inertiaBound_congr haeval (hA.aeval p) isHermitian_zero,
      IsHermitian.inertiaBound_zero, Fintype.card_fin]
  have hge : #{i : Fin 2 | 0 ≤ hA.eigenvalues i} = 1 := by
    rw [card_filter_nonneg_eq_add, hA.card_eigenvalues_eq_zero, hnull, ← hA.posInertia_def, hpos]
  have hkron : #{ij : Fin 2 × Fin 2 | 0 ≤ (hA.kronecker_one (m := Fin 2)).eigenvalues ij} = 2 := by
    rw [hA.card_eigenvalues_kronecker_one_ge 0, hge, Fintype.card_fin]
  exact ⟨A, hA, p, hA_ne, hib, hib_p, hkron⟩

/-- Explicit `Fin 2` witness exhibiting nontrivial orthogonal projections `P₀, P₁ : Matrix (Fin 2)
(Fin 2) ℂ` that sum to `1`, satisfy `(P₀ᴴ * P₁).trace = 0` and `P₀ * P₁ = 0`, and separate from
the non-orthogonal self-pairing `(P₀ᴴ * P₀).trace ≠ 0`. -/
theorem exists_isStarProjection_orthogonal_and_nonorthogonal_fin_two :
    ∃ P₀ P₁ : Matrix (Fin 2) (Fin 2) ℂ,
      IsStarProjection P₀ ∧ IsStarProjection P₁ ∧ P₀ ≠ 0 ∧ P₀ ≠ 1 ∧
      P₀ + P₁ = 1 ∧ P₀.rank = 1 ∧ P₀.trace = 1 ∧
      (P₀ᴴ * P₁).trace = 0 ∧ P₀ * P₁ = 0 ∧ (P₀ᴴ * P₀).trace ≠ 0 := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ
  have he : Orthonormal ℂ e := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  let P₀ : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (e 0).ofLp (star (e 0).ofLp)
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (e 1).ofLp (star (e 1).ofLp)
  have hP₀ : IsStarProjection P₀ := by
    simpa [P₀] using isStarProjection_sum_vecMulVec (v := fun _ : Fin 1 ↦ e 0)
      (he.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) fun a b _ ↦ Subsingleton.elim a b)
  have hP₁ : IsStarProjection P₁ := by
    simpa [P₁] using isStarProjection_sum_vecMulVec (v := fun _ : Fin 1 ↦ e 1)
      (he.comp (fun _ : Fin 1 ↦ (1 : Fin 2)) fun a b _ ↦ Subsingleton.elim a b)
  have hsum : P₀ + P₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀, P₁, e, vecMulVec_apply, EuclideanSpace.basisFun_apply]
  have hP₀_ne0 : P₀ ≠ 0 := fun h0 ↦ by
    simpa [P₀, e, vecMulVec_apply, EuclideanSpace.basisFun_apply] using congrFun (congrFun h0 0) 0
  have hP₀_ne1 : P₀ ≠ 1 := fun h1 ↦ by
    simpa [P₀, e, vecMulVec_apply, EuclideanSpace.basisFun_apply] using congrFun (congrFun h1 1) 1
  have htr : P₀.trace = 1 := by
    simp [P₀, e, trace, vecMulVec_apply, EuclideanSpace.basisFun_apply, Fin.sum_univ_two]
  have hrk : P₀.rank = 1 := by
    have h := isStarProjection_trace_eq_rank hP₀
    rw [htr, ← Nat.cast_one] at h; exact Nat.cast_injective h.symm
  have hmul : P₀ * P₁ = 0 := by
    have hfam : ∀ k : Fin 2, IsStarProjection (if k = 0 then P₀ else P₁) := fun k ↦ by
      fin_cases k <;> simpa using ‹_›
    simpa using mul_eq_zero_of_sum_isStarProjection_eq_one hfam
      (by simpa [Fin.sum_univ_two] using hsum) (show (0 : Fin 2) ≠ 1 by decide)
  have htr01 : (P₀ᴴ * P₁).trace = 0 :=
    (trace_conjTranspose_mul_eq_zero_iff_mul_eq_zero_of_isStarProjection hP₀ hP₁).mpr hmul
  have htr00 : (P₀ᴴ * P₀).trace ≠ 0 := by
    rw [hP₀.isHermitian.eq, hP₀.isIdempotentElem.eq, htr]; exact one_ne_zero
  exact ⟨P₀, P₁, hP₀, hP₁, hP₀_ne0, hP₀_ne1, hsum, hrk, htr, htr01, hmul, htr00⟩

end Witnesses

end Matrix
