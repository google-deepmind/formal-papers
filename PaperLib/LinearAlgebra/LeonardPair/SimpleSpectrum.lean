module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import PaperLib.LinearAlgebra.LeonardPair.Defs

/-!
# Simple Spectrum, Lagrange Primitive Idempotents, and Scalar Recurrence Relations

Spectral preliminaries and scalar recurrence equivalences for multiplicity-free linear
endomorphisms over an arbitrary field $K$:

1. **Multiplicity-free endomorphisms and primitive idempotents**:
   - `Module.End.HasSimpleSpectrum`: characteristic polynomial splits over $K$ with pairwise
     distinct roots (`Splits ∧ Separable`), equivalent to possessing $\dim_K V$ distinct
     eigenvalues in $K$ and to admitting a diagonalizing basis with injective diagonal.
   - `Module.End.lagrangePoly`, `Module.End.primitiveIdempotent`: Lagrange interpolation
     idempotents $E_i = \prod_{j \neq i} \frac{A - \theta_j I}{\theta_i - \theta_j}$, their
     orthogonality and spectral sum identities, bases of the subalgebra $\mathcal{D} = K[A]$,
     eigenspace direct-sum decomposition, and the commutant characterization
     $\mathrm{Commute}\; A\; U \iff U \in K[A]$.
2. **$\beta$-recurrent and $(\beta, \gamma)$-recurrent scalar sequences**:
   - `Module.End.IsBetaRecurrent`, `Module.End.IsBetaGammaRecurrent`, their equivalence, and the
     symmetric quadratic characterization via `Module.End.askeyWilsonPoly`.

## Main declarations

- `Module.End.HasSimpleSpectrum`, `Module.End.lagrangePoly`, `Module.End.primitiveIdempotent`,
  `Module.End.commute_iff_mem_adjoin`.
- `Module.End.IsBetaRecurrent`, `Module.End.IsBetaGammaRecurrent`,
  `Module.End.isBetaRecurrent_iff_exists_isBetaGammaRecurrent`,
  `Module.End.exists_askeyWilsonPoly_eq_zero_of_isBetaGammaRecurrent`,
  `Module.End.isBetaGammaRecurrent_of_askeyWilsonPoly_eq_zero`.
-/

@[expose] public section

open Finset Polynomial

namespace Module.End

section MultiplicityFree

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear endomorphism `A : Module.End K V` of a finite-dimensional `K`-vector space `V` is
*multiplicity-free* when its characteristic polynomial splits over `K` into distinct linear
factors (`A.charpoly.Splits ∧ A.charpoly.Separable`), i.e., `A` has `dim_K V` pairwise distinct
eigenvalues in `K`. -/
def HasSimpleSpectrum [FiniteDimensional K V] (A : Module.End K V) : Prop :=
  A.charpoly.Splits ∧ A.charpoly.Separable

/-- Definitional characterization of `Module.End.HasSimpleSpectrum`. -/
theorem hasSimpleSpectrum_def [FiniteDimensional K V] (A : Module.End K V) :
    A.HasSimpleSpectrum ↔ A.charpoly.Splits ∧ A.charpoly.Separable :=
  Iff.rfl

/-- Equivalence characterization of `Module.End.HasSimpleSpectrum`. -/
@[grind =]
theorem hasSimpleSpectrum_iff [FiniteDimensional K V] {A : Module.End K V} :
    A.HasSimpleSpectrum ↔ A.charpoly.Splits ∧ A.charpoly.Separable :=
  Iff.rfl

/-- Applying an endomorphism whose matrix in basis `b` is diagonal scales `b i` by its `i`-th
diagonal entry. -/
theorem apply_basis_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Module.End K V} {b : Module.Basis ι K V}
    (hdiag : (LinearMap.toMatrix b b A).IsDiag) (i : ι) :
    A (b i) = LinearMap.toMatrix b b A i i • b i := by
  conv_lhs => rw [← b.sum_repr (A (b i))]
  rw [Finset.sum_eq_single i]
  · rw [← LinearMap.toMatrix_apply]
  · intro k _ hki
    have h0 : LinearMap.toMatrix b b A k i = 0 := hdiag hki
    rw [← LinearMap.toMatrix_apply, h0, zero_smul]
  · simp

/-- If `A` is diagonal in an ordered basis `b` with injective diagonal entries, then `A` is
multiplicity-free. -/
theorem hasSimpleSpectrum_of_isDiag_injective {n : ℕ} [FiniteDimensional K V]
    {A : Module.End K V} (b : Module.Basis (Fin n) K V)
    (hdiag : (LinearMap.toMatrix b b A).IsDiag)
    (hinj : Function.Injective (fun i : Fin n ↦ LinearMap.toMatrix b b A i i)) :
    A.HasSimpleSpectrum := by
  have hmat : LinearMap.toMatrix b b A =
      Matrix.diagonal (fun i : Fin n ↦ LinearMap.toMatrix b b A i i) :=
    (hdiag.diagonal_diag).symm
  have hcp : A.charpoly = ∏ i : Fin n, (X - C (LinearMap.toMatrix b b A i i)) := by
    rw [← LinearMap.charpoly_toMatrix A b, hmat, Matrix.charpoly_diagonal]
    simp
  rw [hasSimpleSpectrum_def, hcp]
  exact ⟨Splits.prod fun i _ ↦ Splits.X_sub_C _, separable_prod_X_sub_C_iff.mpr hinj⟩

/-- Every multiplicity-free endomorphism on a space with a `Fin n`-indexed basis admits an
ordered eigenbasis in which its matrix is diagonal with pairwise distinct diagonal entries. -/
theorem HasSimpleSpectrum.exists_diag_basis {n : ℕ} [FiniteDimensional K V]
    {A : Module.End K V} (hA : A.HasSimpleSpectrum) (b₀ : Module.Basis (Fin n) K V) :
    ∃ b : Module.Basis (Fin n) K V,
      (LinearMap.toMatrix b b A).IsDiag ∧
        Function.Injective (fun i : Fin n ↦ LinearMap.toMatrix b b A i i) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b₀, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hfin : Module.finrank K V = n := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  have hmonic : A.charpoly.Monic := LinearMap.charpoly_monic A
  have hdeg : A.charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree A, hfin]
  have hnodup : A.charpoly.roots.Nodup := nodup_roots hA.2
  have hrcard : A.charpoly.roots.card = n := by
    have := Splits.natDegree_eq_card_roots hA.1
    omega
  have hcard : A.charpoly.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hrcard]
  let e : Fin n ≃ A.charpoly.roots.toFinset :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let θ : Fin n → K := fun i ↦ (e i : K)
  have hθ : Function.Injective θ := fun i j hij ↦ e.injective (Subtype.ext hij)
  have heig : ∀ i : Fin n, A.HasEigenvalue (θ i) := by
    intro i
    rw [hasEigenvalue_iff_isRoot_charpoly]
    have hmem : θ i ∈ A.charpoly.roots := Multiset.mem_toFinset.mp (e i).property
    exact (mem_roots hmonic.ne_zero).mp hmem
  choose v hv using fun i : Fin n ↦ (heig i).exists_hasEigenvector
  have hli : LinearIndependent K v := eigenvectors_linearIndependent' A θ hθ v hv
  let b : Module.Basis (Fin n) K V := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  have hb_eq : ∀ i : Fin n, b i = v i := by
    intro i
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hmat : LinearMap.toMatrix b b A = Matrix.diagonal θ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb_eq, (hv j).apply_eq_smul, ← hb_eq, map_smul,
      b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · have hne : i ≠ j := Ne.symm hij
      simp [hne]
  refine ⟨b, ?_, ?_⟩
  · rw [hmat]
    exact Matrix.isDiag_diagonal θ
  · intro i j hij
    apply hθ
    simpa [hmat] using hij

/-- An endomorphism `A` on a space with a `Fin n`-basis is multiplicity-free if and only if there
exists an ordered basis `b` in which `A` is diagonal with injective diagonal entries. -/
theorem hasSimpleSpectrum_iff_exists_diag_basis {n : ℕ} [FiniteDimensional K V]
    {A : Module.End K V} (b₀ : Module.Basis (Fin n) K V) :
    A.HasSimpleSpectrum ↔
      ∃ b : Module.Basis (Fin n) K V,
        (LinearMap.toMatrix b b A).IsDiag ∧
          Function.Injective (fun i : Fin n ↦ LinearMap.toMatrix b b A i i) :=
  ⟨fun hA ↦ hA.exists_diag_basis b₀, fun ⟨b, hdiag, hinj⟩ ↦
    hasSimpleSpectrum_of_isDiag_injective b hdiag hinj⟩

/-- An endomorphism `A` of a finite-dimensional `K`-vector space `V` is multiplicity-free if and
only if the number of distinct roots of its characteristic polynomial in `K` equals
`Module.rank K V`. -/
theorem hasSimpleSpectrum_iff_card_rootSet [FiniteDimensional K V] {A : Module.End K V} :
    A.HasSimpleSpectrum ↔ (Nat.card (A.charpoly.rootSet K) : Cardinal) = Module.rank K V := by
  classical
  have hmonic : A.charpoly.Monic := LinearMap.charpoly_monic A
  have hdeg : A.charpoly.natDegree = Module.finrank K V := LinearMap.charpoly_natDegree A
  have hnc : Nat.card (A.charpoly.rootSet K) = A.charpoly.roots.toFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp [mem_rootSet_of_ne hmonic.ne_zero, mem_roots hmonic.ne_zero]
  rw [hnc, ← Module.finrank_eq_rank K V, Nat.cast_inj, ← hdeg]
  constructor
  · rintro ⟨hspl, hsep⟩
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← Splits.natDegree_eq_card_roots hspl]
  · intro hcard
    have h2 := Multiset.toFinset_card_le A.charpoly.roots
    have h3 := card_roots' A.charpoly
    have hrcard : A.charpoly.roots.card = A.charpoly.natDegree := by omega
    have hspl : A.charpoly.Splits := splits_iff_card_roots.mpr hrcard
    have hnodup : A.charpoly.roots.Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
    exact ⟨hspl, (nodup_roots_iff_of_splits hmonic.ne_zero hspl).mp hnodup⟩

/-- Positive non-vacuity witness: `diag(0, 1)` on `Fin 2 → ℚ` is multiplicity-free. -/
theorem exists_hasSimpleSpectrum_fin_two :
    ∃ A : Module.End ℚ (Fin 2 → ℚ), A.HasSimpleSpectrum := by
  refine ⟨Matrix.mulVecLin (Matrix.diagonal ![0, 1]), ?_⟩
  apply hasSimpleSpectrum_of_isDiag_injective (Pi.basisFun ℚ (Fin 2))
  · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
    exact Matrix.isDiag_diagonal _
  · intro i j hij
    rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Negative non-tautology witness: the zero endomorphism on `Fin 2 → ℚ` is not
multiplicity-free. -/
theorem exists_not_hasSimpleSpectrum_fin_two :
    ∃ A : Module.End ℚ (Fin 2 → ℚ), ¬ A.HasSimpleSpectrum := by
  refine ⟨0, ?_⟩
  rw [hasSimpleSpectrum_iff_exists_diag_basis (Pi.basisFun ℚ (Fin 2))]
  rintro ⟨b, _, hinj⟩
  have h01 : (0 : Fin 2) = 1 := hinj (by simp)
  exact absurd h01 (by decide)

end MultiplicityFree

section PrimitiveIdempotents

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The `i`-th Lagrange interpolation polynomial
$\ell_i(X) = \prod_{j \neq i} (\theta_i - \theta_j)^{-1} (X - \theta_j) \in K[X]$. -/
noncomputable def lagrangePoly {n : ℕ} (θ : Fin n → K) (i : Fin n) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, C (θ i - θ j)⁻¹ * (X - C (θ j))

/-- Definitional expansion of `Module.End.lagrangePoly`. -/
theorem lagrangePoly_def {n : ℕ} (θ : Fin n → K) (i : Fin n) :
    lagrangePoly θ i = ∏ j ∈ Finset.univ.erase i, C (θ i - θ j)⁻¹ * (X - C (θ j)) :=
  rfl

/-- Evaluating `lagrangePoly θ i` at `θ k` gives the Kronecker delta when `θ` is injective. -/
theorem eval_lagrangePoly {n : ℕ} {θ : Fin n → K} (hθ : Function.Injective θ) (i k : Fin n) :
    (lagrangePoly θ i).eval (θ k) = if i = k then 1 else 0 := by
  rw [lagrangePoly_def, eval_prod]
  split_ifs with hik
  · subst hik
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hsub : θ i - θ j ≠ 0 := sub_ne_zero.mpr (hθ.ne hij)
    simp [eval_mul, eval_sub, inv_mul_cancel₀ hsub]
  · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩) ?_
    simp

/-- Degree bound `degree (lagrangePoly θ i) ≤ d` for `θ : Fin (d + 1) → K`. -/
theorem degree_lagrangePoly_le {d : ℕ} (θ : Fin (d + 1) → K) (i : Fin (d + 1)) :
    (lagrangePoly θ i).degree ≤ d := by
  rw [lagrangePoly_def]
  calc
    (∏ j ∈ Finset.univ.erase i, C (θ i - θ j)⁻¹ * (X - C (θ j))).degree
        ≤ ∑ j ∈ Finset.univ.erase i, (C (θ i - θ j)⁻¹ * (X - C (θ j))).degree :=
          degree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : WithBot ℕ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          (C (θ i - θ j)⁻¹ * (X - C (θ j))).degree
              ≤ (C (θ i - θ j)⁻¹).degree + (X - C (θ j)).degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (degree_X_sub_C_le (θ j))
          _ = 1 := zero_add 1
    _ = d := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- The primitive idempotent $E_i = \prod_{j \neq i} \frac{A - \theta_j I}{\theta_i - \theta_j}$
of `A` associated with scalar `θ i`. -/
noncomputable def primitiveIdempotent {n : ℕ} (A : Module.End K V)
    (θ : Fin n → K) (i : Fin n) : Module.End K V :=
  Polynomial.aeval A (lagrangePoly θ i)

/-- Definitional expansion of `Module.End.primitiveIdempotent`. -/
theorem primitiveIdempotent_def {n : ℕ} (A : Module.End K V) (θ : Fin n → K) (i : Fin n) :
    primitiveIdempotent A θ i = Polynomial.aeval A (lagrangePoly θ i) :=
  rfl

private lemma aeval_apply_of_eigenvector {A : Module.End K V} {μ : K} {v : V}
    (hv : A v = μ • v) (p : K[X]) :
    (Polynomial.aeval A p) v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, eval_add, add_smul, ihp, ihq]
  | monomial m c =>
    have hpow : (A ^ m) v = (μ ^ m) • v := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hv, smul_smul, pow_succ]
    simp [aeval_monomial, eval_monomial, algebraMap_end_apply, hpow, smul_smul, mul_comm]

/-- Action of `primitiveIdempotent A θ i` on an eigenbasis `b` with `A (b k) = θ k • b k`. -/
theorem primitiveIdempotent_apply_eigenbasis {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i k : Fin n) :
    primitiveIdempotent A θ i (b k) = if i = k then b i else 0 := by
  rw [primitiveIdempotent_def, aeval_apply_of_eigenvector (hb k), eval_lagrangePoly hθ]
  split_ifs with hik
  · subst hik; simp
  · simp

/-- Left multiplication eigenrelation $A E_i = \theta_i E_i$. -/
theorem mul_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i : Fin n) :
    A * primitiveIdempotent A θ i = θ i • primitiveIdempotent A θ i := by
  apply b.ext
  intro k
  rw [mul_apply_eq_comp, LinearMap.smul_apply, primitiveIdempotent_apply_eigenbasis hθ hb]
  split_ifs with hik
  · subst hik; exact hb i
  · simp

/-- Right multiplication eigenrelation $E_i A = \theta_i E_i$. -/
theorem primitiveIdempotent_mul {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i : Fin n) :
    primitiveIdempotent A θ i * A = θ i • primitiveIdempotent A θ i := by
  apply b.ext
  intro k
  rw [mul_apply_eq_comp, LinearMap.smul_apply, hb k, map_smul,
    primitiveIdempotent_apply_eigenbasis hθ hb]
  split_ifs with hik
  · subst hik; rfl
  · simp

/-- Mutual orthogonality and idempotence $E_i E_j = \delta_{ij} E_i$. -/
theorem primitiveIdempotent_mul_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i j : Fin n) :
    primitiveIdempotent A θ i * primitiveIdempotent A θ j =
      if i = j then primitiveIdempotent A θ i else 0 := by
  apply b.ext
  intro k
  rw [mul_apply_eq_comp, primitiveIdempotent_apply_eigenbasis hθ hb]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    by_cases hik : i = k
    · subst hik
      simp [primitiveIdempotent_apply_eigenbasis hθ hb]
    · simp [primitiveIdempotent_apply_eigenbasis hθ hb, hik]
  · have hRHS : (if i = j then primitiveIdempotent A θ i else 0) (b k) = 0 := by
      simp [hij]
    rw [hRHS]
    by_cases hjk : j = k
    · subst hjk
      simp [primitiveIdempotent_apply_eigenbasis hθ hb, hij]
    · simp [hjk]

/-- Spectral resolution of the identity $\sum_{i=0}^d E_i = I$. -/
theorem sum_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    ∑ i : Fin n, primitiveIdempotent A θ i = 1 := by
  apply b.ext
  intro k
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp [primitiveIdempotent_apply_eigenbasis hθ hb]
  · intro i _ hik
    simp [primitiveIdempotent_apply_eigenbasis hθ hb, hik]
  · simp

/-- Spectral decomposition $A = \sum_{i=0}^d \theta_i E_i$. -/
theorem sum_smul_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    ∑ i : Fin n, θ i • primitiveIdempotent A θ i = A := by
  apply b.ext
  intro k
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp [primitiveIdempotent_apply_eigenbasis hθ hb, hb k]
  · intro i _ hik
    simp [primitiveIdempotent_apply_eigenbasis hθ hb, hik]
  · simp

/-- Each primitive idempotent belongs to the $K$-subalgebra $\mathcal{D} = K[A]$ generated by
`A`. -/
theorem primitiveIdempotent_mem_adjoin {n : ℕ} (A : Module.End K V)
    (θ : Fin n → K) (i : Fin n) :
    primitiveIdempotent A θ i ∈ Algebra.adjoin K ({A} : Set (Module.End K V)) := by
  rw [primitiveIdempotent_def, Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨lagrangePoly θ i, rfl⟩

/-- Each primitive idempotent $E_i$ is nonzero on an eigenbasis. -/
theorem primitiveIdempotent_ne_zero {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i : Fin n) :
    primitiveIdempotent A θ i ≠ 0 := by
  intro h0
  have hi := LinearMap.congr_fun h0 (b i)
  simp only [primitiveIdempotent_apply_eigenbasis hθ hb, ↓reduceIte,
    LinearMap.zero_apply] at hi
  exact b.ne_zero i hi

/-- Spectral evaluation of any polynomial $p(A) = \sum_i p(\theta_i) E_i$. -/
theorem aeval_eq_sum_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (p : K[X]) :
    Polynomial.aeval A p = ∑ i : Fin n, p.eval (θ i) • primitiveIdempotent A θ i := by
  apply b.ext
  intro k
  rw [aeval_apply_of_eigenvector (hb k), LinearMap.sum_apply, Finset.sum_eq_single k]
  · simp [primitiveIdempotent_apply_eigenbasis hθ hb]
  · intro i _ hik
    simp [primitiveIdempotent_apply_eigenbasis hθ hb, hik]
  · simp

/-- Minimal-polynomial annihilation $\prod_i (A - \theta_i I) = 0$. -/
theorem aeval_prod_X_sub_C_eq_zero {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    Polynomial.aeval A (∏ i : Fin n, (X - C (θ i))) = 0 := by
  rw [aeval_eq_sum_primitiveIdempotent hθ hb]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hev : (∏ j : Fin n, (X - C (θ j))).eval (θ i) = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hev, zero_smul]

/-- Linear independence of the primitive idempotents $E_0, \dots, E_{n-1}$. -/
theorem linearIndependent_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    LinearIndependent K (primitiveIdempotent A θ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := LinearMap.congr_fun hc (b i)
  rw [LinearMap.sum_apply, LinearMap.zero_apply, Finset.sum_eq_single i] at hi
  · simp only [LinearMap.smul_apply, primitiveIdempotent_apply_eigenbasis hθ hb,
      ↓reduceIte, smul_eq_zero] at hi
    exact hi.resolve_right (b.ne_zero i)
  · intro j _ hji
    simp [primitiveIdempotent_apply_eigenbasis hθ hb, hji]
  · simp

/-- Characterization of $\mathcal{D} = K[A]$ as the $K$-linear span of $E_0, \dots, E_{n-1}$. -/
theorem mem_adjoin_iff_exists_sum_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) {Z : Module.End K V} :
    Z ∈ Algebra.adjoin K ({A} : Set (Module.End K V)) ↔
      ∃ c : Fin n → K, Z = ∑ i : Fin n, c i • primitiveIdempotent A θ i := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun i ↦ p.eval (θ i), aeval_eq_sum_primitiveIdempotent hθ hb p⟩
  · rintro ⟨c, rfl⟩
    refine ⟨∑ i : Fin n, C (c i) * lagrangePoly θ i, ?_⟩
    simp [map_sum, Algebra.smul_def, primitiveIdempotent_def]

/-- The primitive idempotents $E_0, \dots, E_{n-1}$ form a $K$-basis for the subalgebra
$\mathcal{D} = K[A]$. -/
noncomputable def primitiveIdempotentBasis {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    Module.Basis (Fin n) K (Algebra.adjoin K ({A} : Set (Module.End K V))) :=
  @Module.Basis.mk (Fin n) K (Algebra.adjoin K ({A} : Set (Module.End K V))) _ _ _
    (fun i ↦ ⟨primitiveIdempotent A θ i, primitiveIdempotent_mem_adjoin A θ i⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i : Fin n, c i • primitiveIdempotent A θ i = 0 := by
        simpa using congr_arg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp (linearIndependent_primitiveIdempotent hθ hb) c hc')
    (by
      rintro ⟨Z, hZ⟩ _
      rcases (mem_adjoin_iff_exists_sum_primitiveIdempotent hθ hb).mp hZ with ⟨c, rfl⟩
      refine Submodule.mem_span.mpr fun p hp ↦ ?_
      have hsum : (⟨∑ i : Fin n, c i • primitiveIdempotent A θ i, hZ⟩ :
          Algebra.adjoin K ({A} : Set (Module.End K V))) =
          ∑ i : Fin n, c i • ⟨primitiveIdempotent A θ i, primitiveIdempotent_mem_adjoin A θ i⟩ := by
        ext
        simp
      rw [hsum]
      exact p.sum_mem fun i _ ↦ p.smul_mem (c i) (hp (Set.mem_range_self i)))

/-- Coerced evaluation of `Module.End.primitiveIdempotentBasis` at index `i`. -/
@[simp, grind =]
theorem primitiveIdempotentBasis_apply {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i : Fin n) :
    (primitiveIdempotentBasis hθ hb i : Module.End K V) = primitiveIdempotent A θ i := by
  simp [primitiveIdempotentBasis]

/-- Every element $Z \in \mathcal{D} = K[A]$ on a $(d + 1)$-dimensional eigenbasis has the form
$Z = p(A)$ for a polynomial $p \in K[X]$ of degree at most $d$. -/
theorem exists_poly_degree_le_of_mem_adjoin {d : ℕ} {A : Module.End K V}
    {θ : Fin (d + 1) → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin (d + 1)) K V}
    (hb : ∀ k : Fin (d + 1), A (b k) = θ k • b k)
    {Z : Module.End K V} (hZ : Z ∈ Algebra.adjoin K ({A} : Set (Module.End K V))) :
    ∃ p : K[X], p.degree ≤ d ∧ Polynomial.aeval A p = Z := by
  rcases (mem_adjoin_iff_exists_sum_primitiveIdempotent hθ hb).mp hZ with ⟨c, rfl⟩
  refine ⟨∑ i : Fin (d + 1), C (c i) * lagrangePoly θ i, ?_, ?_⟩
  · refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (degree_mul_le _ _).trans
      ((add_le_add degree_C_le (degree_lagrangePoly_le θ i)).trans (zero_add _).le)
  · simp [map_sum, Algebra.smul_def, primitiveIdempotent_def]

/-- The powers $\{A^i \mid 0 \le i \le d\}$ form a $K$-basis for $\mathcal{D} = K[A]$. -/
noncomputable def powBasisAdjoin {d : ℕ} {A : Module.End K V}
    {θ : Fin (d + 1) → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin (d + 1)) K V}
    (hb : ∀ k : Fin (d + 1), A (b k) = θ k • b k) :
    Module.Basis (Fin (d + 1)) K (Algebra.adjoin K ({A} : Set (Module.End K V))) :=
  @Module.Basis.mk (Fin (d + 1)) K (Algebra.adjoin K ({A} : Set (Module.End K V))) _ _ _
    (fun i ↦ ⟨A ^ (i : ℕ), Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton K A) i⟩)
    (by
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_val : ∑ i : Fin (d + 1), c i • A ^ (i : ℕ) = 0 := by
        simpa using congr_arg Subtype.val hc
      let p : K[X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
      have hdeg : p.degree ≤ d := by
        refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
        exact (degree_monomial_le (i : ℕ) (c i)).trans
          (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
      have haeval : Polynomial.aeval A p = 0 := by
        simpa [p, map_sum, aeval_monomial, Algebra.smul_def] using hc_val
      have hroots : ∀ k : Fin (d + 1), p.eval (θ k) = 0 := by
        intro k
        have hk := LinearMap.congr_fun haeval (b k)
        rw [aeval_apply_of_eigenvector (hb k), LinearMap.zero_apply] at hk
        exact (smul_eq_zero.mp hk).resolve_right (b.ne_zero k)
      have hp0 : p = 0 := by
        by_contra hp_ne
        have hcard : (Finset.image θ Finset.univ).card ≤ p.roots.card := by
          calc
            (Finset.image θ Finset.univ).card
                ≤ p.roots.toFinset.card := by
                  apply Finset.card_le_card
                  intro x hx
                  rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
                  exact Multiset.mem_toFinset.mpr ((mem_roots hp_ne).mpr (hroots k))
            _ ≤ p.roots.card := Multiset.toFinset_card_le _
        have h1 : d + 1 ≤ p.natDegree := by
          have himg : (Finset.image θ Finset.univ).card = d + 1 := by
            rw [Finset.card_image_of_injective _ hθ, Finset.card_fin]
          exact himg ▸ hcard.trans (card_roots' p)
        have h2 : p.natDegree ≤ d := natDegree_le_of_degree_le hdeg
        omega
      intro i
      have hci : (lcoeff K (i : ℕ)) p = 0 := by rw [hp0, map_zero]
      dsimp only [p] at hci
      rw [map_sum, Finset.sum_eq_single i] at hci
      · simpa [lcoeff_apply, coeff_monomial] using hci
      · intro j _ hji
        have hne : (j : ℕ) ≠ (i : ℕ) := fun heq ↦ hji (Fin.ext heq)
        simp [lcoeff_apply, coeff_monomial, hne]
      · simp)
    (by
      rintro ⟨Z, hZ⟩ _
      rcases exists_poly_degree_le_of_mem_adjoin hθ hb hZ with ⟨p, hp_deg, rfl⟩
      have hp_nat : p.natDegree < d + 1 := by
        have := natDegree_le_of_degree_le hp_deg; omega
      have hp_sum : p = ∑ i : Fin (d + 1), monomial (i : ℕ) (p.coeff (i : ℕ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun r ↦ monomial r (p.coeff r)) (d + 1)]
        exact as_sum_range' p (d + 1) hp_nat
      have haeval_sum :
          Polynomial.aeval A p = ∑ i : Fin (d + 1), p.coeff (i : ℕ) • A ^ (i : ℕ) := by
        conv_lhs => rw [hp_sum]
        simp [map_sum, aeval_monomial, Algebra.smul_def]
      refine Submodule.mem_span.mpr fun q hq ↦ ?_
      have hsub_eq : (⟨Polynomial.aeval A p, hZ⟩ :
          Algebra.adjoin K ({A} : Set (Module.End K V))) =
          ∑ i : Fin (d + 1), p.coeff (i : ℕ) •
            ⟨A ^ (i : ℕ), Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton K A) i⟩ := by
        apply Subtype.ext
        simpa using haeval_sum
      rw [hsub_eq]
      exact q.sum_mem fun i _ ↦ q.smul_mem (p.coeff (i : ℕ)) (hq (Set.mem_range_self i)))

/-- Coerced evaluation of `Module.End.powBasisAdjoin` at index `i`. -/
@[simp, grind =]
theorem powBasisAdjoin_apply {d : ℕ} {A : Module.End K V}
    {θ : Fin (d + 1) → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin (d + 1)) K V}
    (hb : ∀ k : Fin (d + 1), A (b k) = θ k • b k) (i : Fin (d + 1)) :
    (powBasisAdjoin hθ hb i : Module.End K V) = A ^ (i : ℕ) := by
  simp [powBasisAdjoin]

/-- Commutant theorem for multiplicity-free endomorphisms: `Commute A U` if and only if
`U ∈ Algebra.adjoin K {A}`. -/
theorem commute_iff_mem_adjoin {n : ℕ} {A U : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    Commute A U ↔ U ∈ Algebra.adjoin K ({A} : Set (Module.End K V)) := by
  constructor
  · intro hcomm
    rw [mem_adjoin_iff_exists_sum_primitiveIdempotent hθ hb]
    refine ⟨fun i ↦ LinearMap.toMatrix b b U i i, ?_⟩
    apply b.ext
    intro k
    have hUk : U (b k) = ∑ i : Fin n, LinearMap.toMatrix b b U i k • b i := by
      conv_lhs => rw [← b.sum_repr (U (b k))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← LinearMap.toMatrix_apply]
    have hoff : ∀ i : Fin n, i ≠ k → LinearMap.toMatrix b b U i k = 0 := by
      intro i hik
      have h1 : primitiveIdempotent A θ i ((A * U) (b k)) =
          θ i • (LinearMap.toMatrix b b U i k • b i) := by
        calc
          primitiveIdempotent A θ i ((A * U) (b k))
              = (primitiveIdempotent A θ i * A) (U (b k)) := rfl
          _ = θ i • primitiveIdempotent A θ i (U (b k)) := by
              rw [primitiveIdempotent_mul hθ hb]
              rfl
          _ = θ i • (LinearMap.toMatrix b b U i k • b i) := by
              rw [hUk, map_sum, Finset.sum_eq_single i]
              · simp [primitiveIdempotent_apply_eigenbasis hθ hb]
              · intro j _ hji
                simp [primitiveIdempotent_apply_eigenbasis hθ hb, hji.symm]
              · simp
      have h2 : primitiveIdempotent A θ i ((U * A) (b k)) =
          θ k • (LinearMap.toMatrix b b U i k • b i) := by
        rw [mul_apply_eq_comp, hb k, map_smul, map_smul, hUk, map_sum, Finset.sum_eq_single i]
        · simp [primitiveIdempotent_apply_eigenbasis hθ hb]
        · intro j _ hji
          simp [primitiveIdempotent_apply_eigenbasis hθ hb, hji.symm]
        · simp
      have heq : θ i • (LinearMap.toMatrix b b U i k • b i) =
          θ k • (LinearMap.toMatrix b b U i k • b i) := by
        rw [← h1, hcomm.eq, h2]
      have hsub : ((θ i - θ k) * LinearMap.toMatrix b b U i k) • b i = 0 := by
        rw [sub_mul, sub_smul, mul_smul, mul_smul, heq, sub_self]
      have hmul0 : (θ i - θ k) * LinearMap.toMatrix b b U i k = 0 :=
        (smul_eq_zero.mp hsub).resolve_right (b.ne_zero i)
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (hθ.ne hik))
    rw [hUk, Finset.sum_eq_single k (fun i _ hik ↦ by rw [hoff i hik, zero_smul]) (by simp),
      LinearMap.sum_apply, Finset.sum_eq_single k]
    · simp [primitiveIdempotent_apply_eigenbasis hθ hb]
    · intro i _ hik
      simp [primitiveIdempotent_apply_eigenbasis hθ hb, hik]
    · simp
  · intro hU
    rcases (mem_adjoin_iff_exists_sum_primitiveIdempotent hθ hb).mp hU with ⟨c, rfl⟩
    rw [commute_iff_eq]
    simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      mul_primitiveIdempotent hθ hb, primitiveIdempotent_mul hθ hb]

/-- Range of $E_i$ equals the eigenspace of `A` for eigenvalue $\theta_i$. -/
theorem range_primitiveIdempotent_eq_eigenspace {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) (i : Fin n) :
    LinearMap.range (primitiveIdempotent A θ i) = A.eigenspace (θ i) := by
  ext v
  simp only [LinearMap.mem_range, mem_eigenspace_iff]
  constructor
  · rintro ⟨w, rfl⟩
    change (A * primitiveIdempotent A θ i) w = (θ i • primitiveIdempotent A θ i) w
    rw [mul_primitiveIdempotent hθ hb]
  · intro hv
    refine ⟨v, ?_⟩
    have hsum : (∑ j : Fin n, primitiveIdempotent A θ j) v = v := by
      rw [sum_primitiveIdempotent hθ hb]; rfl
    rw [LinearMap.sum_apply, Finset.sum_eq_single i] at hsum
    · exact hsum
    · intro j _ hji
      rw [primitiveIdempotent_def, aeval_apply_of_eigenvector hv]
      have hev : (lagrangePoly θ j).eval (θ i) = 0 := by
        simp [eval_lagrangePoly hθ, hji]
      rw [hev, zero_smul]
    · simp

/-- Direct-sum decomposition $V = \bigoplus_{i=0}^d E_i V$ (spanning). -/
theorem iSup_range_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    (⨆ i : Fin n, LinearMap.range (primitiveIdempotent A θ i)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin n, primitiveIdempotent A θ i v := by
    rw [← LinearMap.sum_apply, sum_primitiveIdempotent hθ hb]; rfl
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i ⟨v, rfl⟩

/-- Direct-sum independence of the eigenspaces $E_i V$. -/
theorem iSupIndep_range_primitiveIdempotent {n : ℕ} {A : Module.End K V}
    {θ : Fin n → K} (hθ : Function.Injective θ) {b : Module.Basis (Fin n) K V}
    (hb : ∀ k : Fin n, A (b k) = θ k • b k) :
    iSupIndep (fun i : Fin n ↦ LinearMap.range (primitiveIdempotent A θ i)) := by
  have heq : (fun i : Fin n ↦ LinearMap.range (primitiveIdempotent A θ i)) =
      fun i : Fin n ↦ A.eigenspace (θ i) := by
    ext i : 1
    exact range_primitiveIdempotent_eq_eigenspace hθ hb i
  rw [heq]
  exact (eigenspaces_iSupIndep A).comp hθ

end PrimitiveIdempotents

section Recurrences

variable {K : Type*} [Field K]

/-- A scalar sequence $\theta_0, \dots, \theta_d$ is *$\beta$-recurrent* when
$\theta_{i-2} - (\beta + 1)\theta_{i-1} + (\beta + 1)\theta_i - \theta_{i+1} = 0$ for
$2 \le i \le d - 1$. -/
def IsBetaRecurrent {d : ℕ} (β : K) (θ : Fin (d + 1) → K) : Prop :=
  ∀ (i : ℕ) (hi : i + 3 ≤ d),
    θ ⟨i, by omega⟩ - (β + 1) * θ ⟨i + 1, by omega⟩ +
      (β + 1) * θ ⟨i + 2, by omega⟩ - θ ⟨i + 3, by omega⟩ = 0

/-- Definitional characterization of `Module.End.IsBetaRecurrent`. -/
theorem isBetaRecurrent_def {d : ℕ} (β : K) (θ : Fin (d + 1) → K) :
    IsBetaRecurrent β θ ↔
      ∀ (i : ℕ) (hi : i + 3 ≤ d),
        θ ⟨i, by omega⟩ - (β + 1) * θ ⟨i + 1, by omega⟩ +
          (β + 1) * θ ⟨i + 2, by omega⟩ - θ ⟨i + 3, by omega⟩ = 0 :=
  Iff.rfl

/-- A scalar sequence $\theta_0, \dots, \theta_d$ is *$(\beta, \gamma)$-recurrent* when
$\theta_{i-1} - \beta \theta_i + \theta_{i+1} = \gamma$ for $1 \le i \le d - 1$. -/
def IsBetaGammaRecurrent {d : ℕ} (β γ : K) (θ : Fin (d + 1) → K) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 ≤ d),
    θ ⟨i, by omega⟩ - β * θ ⟨i + 1, by omega⟩ + θ ⟨i + 2, by omega⟩ = γ

/-- Definitional characterization of `Module.End.IsBetaGammaRecurrent`. -/
theorem isBetaGammaRecurrent_def {d : ℕ} (β γ : K) (θ : Fin (d + 1) → K) :
    IsBetaGammaRecurrent β γ θ ↔
      ∀ (i : ℕ) (hi : i + 2 ≤ d),
        θ ⟨i, by omega⟩ - β * θ ⟨i + 1, by omega⟩ + θ ⟨i + 2, by omega⟩ = γ :=
  Iff.rfl

/-- A sequence $\theta_0, \dots, \theta_d$ is $\beta$-recurrent if and only if there exists
$\gamma \in K$ such that $\theta_0, \dots, \theta_d$ is $(\beta, \gamma)$-recurrent. -/
@[grind =]
theorem isBetaRecurrent_iff_exists_isBetaGammaRecurrent {d : ℕ} (β : K)
    (θ : Fin (d + 1) → K) :
    IsBetaRecurrent β θ ↔ ∃ γ : K, IsBetaGammaRecurrent β γ θ := by
  constructor
  · intro hβ
    by_cases hd : 2 ≤ d
    · refine ⟨θ ⟨0, by omega⟩ - β * θ ⟨1, by omega⟩ + θ ⟨2, by omega⟩, ?_⟩
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hstep := hβ i (by omega)
        have hprev := ih (by omega)
        linear_combination -hstep + hprev
    · refine ⟨0, fun i hi ↦ by omega⟩
  · rintro ⟨γ, hβγ⟩ i hi
    have h1 := hβγ i (by omega)
    have h2 := hβγ (i + 1) (by omega)
    linear_combination h1 - h2

/-- If $\theta_0, \dots, \theta_d$ is $(\beta, \gamma)$-recurrent, then there exists
$\varrho \in K$ such that
$\theta_{i-1}^2 - \beta \theta_{i-1}\theta_i + \theta_i^2 - \gamma(\theta_{i-1} + \theta_i) =
\varrho$ for $1 \le i \le d$. -/
theorem exists_askeyWilsonPoly_eq_zero_of_isBetaGammaRecurrent {d : ℕ} {β γ : K}
    {θ : Fin (d + 1) → K} (hrec : IsBetaGammaRecurrent β γ θ) :
    ∃ ϱ : K, ∀ i : Fin d,
      (θ i.castSucc) ^ 2 - β * θ i.castSucc * θ i.succ + (θ i.succ) ^ 2 -
        γ * (θ i.castSucc + θ i.succ) = ϱ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, fun i ↦ Fin.elim0 i⟩
  · let q : Fin d → K := fun i ↦
      (θ i.castSucc) ^ 2 - β * θ i.castSucc * θ i.succ + (θ i.succ) ^ 2 -
        γ * (θ i.castSucc + θ i.succ)
    refine ⟨q ⟨0, hd⟩, fun i ↦ ?_⟩
    rcases i with ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : m < d := by omega
      have hprev : q ⟨m, hm'⟩ = q ⟨0, hd⟩ := ih hm'
      have hdiff : q ⟨m, hm'⟩ - q ⟨m + 1, hm⟩ =
          (θ ⟨m, by omega⟩ - θ ⟨m + 2, by omega⟩) *
            (θ ⟨m, by omega⟩ - β * θ ⟨m + 1, by omega⟩ + θ ⟨m + 2, by omega⟩ - γ) := by
        dsimp [q, Fin.castSucc, Fin.succ]
        ring
      have hrec_m := hrec m (by omega)
      have hsub0 : θ ⟨m, by omega⟩ - β * θ ⟨m + 1, by omega⟩ + θ ⟨m + 2, by omega⟩ - γ = 0 := by
        linear_combination hrec_m
      rw [hsub0, mul_zero] at hdiff
      change q ⟨m + 1, hm⟩ = q ⟨0, hd⟩
      linear_combination -hdiff + hprev

/-- If there exists $\varrho \in K$ such that
$\theta_{i-1}^2 - \beta \theta_{i-1}\theta_i + \theta_i^2 - \gamma(\theta_{i-1} + \theta_i) =
\varrho$ for $1 \le i \le d$ and $\theta_{i-1} \neq \theta_{i+1}$ for $1 \le i \le d - 1$, then
$\theta_0, \dots, \theta_d$ is $(\beta, \gamma)$-recurrent. -/
theorem isBetaGammaRecurrent_of_askeyWilsonPoly_eq_zero {d : ℕ} {β γ : K}
    {θ : Fin (d + 1) → K}
    (hform : ∃ ϱ : K, ∀ i : Fin d,
      (θ i.castSucc) ^ 2 - β * θ i.castSucc * θ i.succ + (θ i.succ) ^ 2 -
        γ * (θ i.castSucc + θ i.succ) = ϱ)
    (hdistinct : ∀ (i : ℕ) (hi : i + 2 ≤ d), θ ⟨i, by omega⟩ ≠ θ ⟨i + 2, by omega⟩) :
    IsBetaGammaRecurrent β γ θ := by
  rcases hform with ⟨ϱ, hϱ⟩
  intro i hi
  have h1 := hϱ ⟨i, by omega⟩
  have h2 := hϱ ⟨i + 1, by omega⟩
  have hprod : (θ ⟨i, by omega⟩ - θ ⟨i + 2, by omega⟩) *
      (θ ⟨i, by omega⟩ - β * θ ⟨i + 1, by omega⟩ + θ ⟨i + 2, by omega⟩ - γ) = 0 := by
    dsimp [Fin.castSucc, Fin.succ] at h1 h2
    linear_combination h1 - h2
  have hne : θ ⟨i, by omega⟩ - θ ⟨i + 2, by omega⟩ ≠ 0 := sub_ne_zero.mpr (hdistinct i hi)
  have hzero := (mul_eq_zero.mp hprod).resolve_left hne
  linear_combination hzero

/-- Positive non-vacuity witness: the arithmetic progression `0, 1, 2, 3` over `ℚ` is
`2`-recurrent. -/
theorem exists_isBetaRecurrent_fin_four :
    ∃ θ : Fin 4 → ℚ, IsBetaRecurrent 2 θ := by
  refine ⟨fun i ↦ (i : ℚ), ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  norm_num

/-- Negative non-tautology witness: `(0, 0, 0, 1)` over `ℚ` is not `2`-recurrent. -/
theorem exists_not_isBetaRecurrent_fin_four :
    ∃ θ : Fin 4 → ℚ, ¬ IsBetaRecurrent 2 θ := by
  refine ⟨![0, 0, 0, 1], fun h ↦ ?_⟩
  have h0 := h 0 (by omega)
  norm_num at h0

end Recurrences

end Module.End
