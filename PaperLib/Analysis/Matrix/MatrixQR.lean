module

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Rectangular QR Factorization and Schur-Complement Determinant Bounds

For matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module defines
rectangular upper triangularity `Matrix.IsUpperTriangularRect`, establishes rank-agnostic unitary
and real orthogonal QR factorizations `A = Q * R` for rectangular ($N \times M$ with $M \le N$) and
square matrices via order-preserving extraction of nonzero Gram–Schmidt vectors on concatenated
columns and standard basis vectors, proves the Schur-complement QR diagonal product and
log-determinant bounds for `1 + T * Tᴴ`, and exhibits concrete `Fin 3 × Fin 2` rectangular QR and
strict Schur-complement separation witnesses.

## Main declarations

- `Matrix.IsUpperTriangularRect`, `Matrix.isUpperTriangularRect_def`,
  `Matrix.isUpperTriangularRect_iff`, `Matrix.isUpperTriangularRect_iff_isUpperTriangular`:
  rectangular upper triangularity (`(j : ℕ) < (i : ℕ) → R i j = 0`) and its equivalence with
  `Matrix.IsUpperTriangular` in the square case.
- `Matrix.exists_unitary_mul_isUpperTriangularRect`, `Matrix.exists_unitary_mul_isUpperTriangular`,
  `Matrix.exists_orthogonal_mul_isUpperTriangularRect`,
  `Matrix.exists_orthogonal_mul_isUpperTriangular`: unitary and real orthogonal QR factorizations
  `A = Q * R` with `R` upper triangular and nonnegative real diagonal entries, valid without any
  full-rank hypothesis.
- `Matrix.prod_one_add_diag_normSq_le_det_re_one_add_mul_conjTranspose`,
  `Matrix.sum_log_one_add_diag_normSq_le_log_det_re`,
  `Matrix.det_one_add_mul_conjTranspose_eq_of_unitary_mul`: Schur-complement determinant and
  log-determinant bounds `∏ m, (1 + ‖T m m‖ ^ 2) ≤ RCLike.re (1 + T * Tᴴ).det` and
  `∑ m, Real.log (1 + ‖T m m‖ ^ 2) ≤ Real.log (RCLike.re (1 + T * Tᴴ).det)`, together with
  unitary invariance `det (1 + A * Aᴴ) = det (1 + R * Rᴴ)`.
- `Matrix.qrWitnessAFinThreeTwo`, `Matrix.qrWitnessQFinThree`, `Matrix.qrWitnessRFinThreeTwo`,
  `Matrix.qrStrictSepTFinThreeTwo`, `Matrix.exists_rect_qr_witness_fin_three_two`,
  `Matrix.strict_qr_logDet_separation_fin_three_two`: explicit `Fin 3 × Fin 2` rectangular QR
  factorization and strict product/log-determinant separation witnesses.

## References

* Zhiguo Ding, H. Vincent Poor, *Advantages of NOMA for Multi-User BackCom Networks*,
  arXiv:2105.14830 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Matrix

/-! ### Rectangular Upper-Triangular Matrices -/

section RectangularUpperTriangular

/-- A rectangular matrix `R : Matrix (Fin m) (Fin n) α` is upper triangular if every entry
strictly below the main diagonal vanishes: `(j : ℕ) < (i : ℕ) → R i j = 0`. -/
def IsUpperTriangularRect {m n : ℕ} {α : Type*} [Zero α] (R : Matrix (Fin m) (Fin n) α) :
    Prop :=
  ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (j : ℕ) < (i : ℕ) → R i j = 0

/-- Unfolded definition of `Matrix.IsUpperTriangularRect`. -/
theorem isUpperTriangularRect_def {m n : ℕ} {α : Type*} [Zero α]
    (R : Matrix (Fin m) (Fin n) α) :
    R.IsUpperTriangularRect ↔ ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (j : ℕ) < (i : ℕ) → R i j = 0 :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsUpperTriangularRect`. -/
@[simp, grind =]
theorem isUpperTriangularRect_iff {m n : ℕ} {α : Type*} [Zero α]
    (R : Matrix (Fin m) (Fin n) α) :
    R.IsUpperTriangularRect ↔ ∀ (i : Fin m) (j : Fin n), (j : ℕ) < (i : ℕ) → R i j = 0 :=
  ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

/-- Entrywise application of `Matrix.IsUpperTriangularRect`. -/
theorem IsUpperTriangularRect.apply {m n : ℕ} {α : Type*} [Zero α]
    {R : Matrix (Fin m) (Fin n) α} (hR : R.IsUpperTriangularRect)
    {i : Fin m} {j : Fin n} (hij : (j : ℕ) < (i : ℕ)) : R i j = 0 :=
  hR hij

/-- The zero matrix is rectangular upper triangular. -/
theorem isUpperTriangularRect_zero {m n : ℕ} {α : Type*} [Zero α] :
    (0 : Matrix (Fin m) (Fin n) α).IsUpperTriangularRect :=
  fun _ _ _ ↦ rfl

/-- For square matrices on `Fin n`, `Matrix.IsUpperTriangularRect` coincides with
`Matrix.IsUpperTriangular`. -/
theorem isUpperTriangularRect_iff_isUpperTriangular {n : ℕ} {α : Type*} [Zero α]
    (R : Matrix (Fin n) (Fin n) α) :
    R.IsUpperTriangularRect ↔ R.IsUpperTriangular := by
  simp only [isUpperTriangularRect_def, IsUpperTriangular, BlockTriangular, Fin.lt_def, id_eq]

end RectangularUpperTriangular

/-! ### Rank-Agnostic Unitary and Orthogonal QR Factorization -/

noncomputable section QRFactorization

private lemma val_le_orderEmbOfFin {K N : ℕ} {S : Finset (Fin K)} (hS : S.card = N)
    (i : Fin N) : (i : ℕ) ≤ (S.orderEmbOfFin hS i : ℕ) := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn' : n < N := Nat.lt_of_succ_lt hn
    have hlt : S.orderEmbOfFin hS ⟨n, hn'⟩ < S.orderEmbOfFin hS ⟨n + 1, hn⟩ :=
      (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') hlt)

/-- **Rectangular unitary QR factorization**: every matrix `A : Matrix (Fin N) (Fin M) 𝕜` with
`M ≤ N` over an `RCLike` field `𝕜` (without any full-rank assumption) factors as `A = Q * R` with
`Q ∈ Matrix.unitaryGroup (Fin N) 𝕜` and `R` rectangular upper triangular with nonnegative real
diagonal entries `0 ≤ R (Fin.castLE hMN m) m`. -/
theorem exists_unitary_mul_isUpperTriangularRect {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (hMN : M ≤ N)
    (A : Matrix (Fin N) (Fin M) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin N) 𝕜, ∃ R : Matrix (Fin N) (Fin M) 𝕜,
      R.IsUpperTriangularRect ∧ (∀ m : Fin M, 0 ≤ R (Fin.castLE hMN m) m) ∧ A = Q * R := by
  let E := EuclideanSpace 𝕜 (Fin N)
  let e0 : OrthonormalBasis (Fin N) 𝕜 E := EuclideanSpace.basisFun (Fin N) 𝕜
  let f : Fin (M + N) → E := fun k ↦
    if hk : (k : ℕ) < M then
      WithLp.toLp 2 (fun i : Fin N ↦ A i ⟨k, hk⟩)
    else
      e0 ⟨k - M, by omega⟩
  let u : Fin (M + N) → E := InnerProductSpace.gramSchmidtNormed 𝕜 f
  let S : Finset (Fin (M + N)) := Finset.univ.filter (fun k ↦ u k ≠ 0)
  have hspan_f : (⊤ : Submodule 𝕜 E) ≤ Submodule.span 𝕜 (Set.range f) := by
    rw [← e0.toBasis.span_eq, Submodule.span_le]
    rintro x ⟨r, rfl⟩
    refine Submodule.subset_span ⟨⟨M + r, by omega⟩, ?_⟩
    have hnot : ¬ (M + (r : ℕ) < M) := by omega
    dsimp only [f]
    rw [dite_eq_right hnot]
    exact congrArg e0 (Fin.ext (by simp))
  have hspan_u : (⊤ : Submodule 𝕜 E) ≤ Submodule.span 𝕜 (Set.range u) := by
    rw [InnerProductSpace.span_gramSchmidtNormed_range f,
      InnerProductSpace.span_gramSchmidt 𝕜 f]
    exact hspan_f
  let v : S → E := fun s ↦ u s
  have hv_on : Orthonormal 𝕜 v := by
    refine ⟨fun s ↦ InnerProductSpace.gramSchmidtNormed_unit_length'
      (Finset.mem_filter.mp s.property).2, ?_⟩
    intro s₁ s₂ hs
    have hne : (s₁ : Fin (M + N)) ≠ s₂ := Subtype.coe_ne_coe.mpr hs
    simp only [v, u, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal 𝕜 f hne, mul_zero]
  have hv_sp : (⊤ : Submodule 𝕜 E) ≤ Submodule.span 𝕜 (Set.range v) := by
    refine hspan_u.trans (Submodule.span_le.mpr ?_)
    rintro x ⟨k, rfl⟩
    by_cases hk : u k = 0
    · rw [hk]
      exact Submodule.zero_mem _
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      exact Submodule.subset_span ⟨⟨k, hkS⟩, rfl⟩
  let bS : Module.Basis S 𝕜 E := Module.Basis.mk hv_on.linearIndependent hv_sp
  have hS : S.card = N := by
    have h1 : Fintype.card S = Module.finrank 𝕜 E := (Module.finrank_eq_card_basis bS).symm
    have h2 : Module.finrank 𝕜 E = Fintype.card (Fin N) :=
      Module.finrank_eq_card_basis e0.toBasis
    simpa only [Fintype.card_coe, Fintype.card_fin] using h1.trans h2
  let emb : Fin N ↪o Fin (M + N) := S.orderEmbOfFin hS
  let qFun : Fin N → E := fun i ↦ u (emb i)
  have hq_on : Orthonormal 𝕜 qFun := by
    refine ⟨fun i ↦ InnerProductSpace.gramSchmidtNormed_unit_length'
      (Finset.mem_filter.mp (S.orderEmbOfFin_mem hS i)).2, ?_⟩
    intro i j hij
    have hne : emb i ≠ emb j := emb.injective.ne hij
    simp only [qFun, u, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal 𝕜 f hne, mul_zero]
  have hq_sp : (⊤ : Submodule 𝕜 E) ≤ Submodule.span 𝕜 (Set.range qFun) := by
    refine hspan_u.trans (Submodule.span_le.mpr ?_)
    rintro x ⟨k, rfl⟩
    by_cases hk : u k = 0
    · rw [hk]
      exact Submodule.zero_mem _
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [← Finset.image_orderEmbOfFin_univ S hS] at hkS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkS
      exact Submodule.subset_span ⟨i, rfl⟩
  let q : OrthonormalBasis (Fin N) 𝕜 E := OrthonormalBasis.mk hq_on hq_sp
  let Q : Matrix (Fin N) (Fin N) 𝕜 := e0.toBasis.toMatrix q.toBasis
  let R : Matrix (Fin N) (Fin M) 𝕜 := Matrix.of fun i m ↦ ⟪q i, f ⟨m, by omega⟩⟫_𝕜
  refine ⟨Q, e0.toMatrix_orthonormalBasis_mem_unitary q, R, ?_, ?_, ?_⟩
  · intro i m him
    have hlt : (⟨m, by omega⟩ : Fin (M + N)) < emb i :=
      Fin.mk_lt_mk.mpr (lt_of_lt_of_le him (val_le_orderEmbOfFin hS i))
    have hq_eq : q i = u (emb i) := by
      simp only [q, OrthonormalBasis.coe_mk, qFun]
    simp only [R, Matrix.of_apply, hq_eq, u, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      InnerProductSpace.gramSchmidt_inv_triangular 𝕜 f hlt, mul_zero]
  · intro m
    have hle : (⟨m, by omega⟩ : Fin (M + N)) ≤ emb (Fin.castLE hMN m) :=
      Fin.mk_le_mk.mpr (val_le_orderEmbOfFin hS (Fin.castLE hMN m))
    have hq_eq : q (Fin.castLE hMN m) = u (emb (Fin.castLE hMN m)) := by
      simp only [q, OrthonormalBasis.coe_mk, qFun]
    simp only [R, Matrix.of_apply, hq_eq]
    rcases lt_or_eq_of_le hle with hlt | heq
    · simp only [u, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
        InnerProductSpace.gramSchmidt_inv_triangular 𝕜 f hlt, mul_zero, le_refl]
    · rw [← heq]
      simp only [u, InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
      exact RCLike.ofReal_nonneg.mpr (norm_nonneg _)
  · ext r m
    have hQ_apply : ∀ i : Fin N, Q r i = (q i).ofLp r := fun _ ↦ rfl
    have hsum_emb :
        (∑ i : Fin N, ⟪q i, f ⟨m, by omega⟩⟫_𝕜 • q i) =
          ∑ k ∈ S, ⟪u k, f ⟨m, by omega⟩⟫_𝕜 • u k := by
      have hq_eq : ∀ i : Fin N, q i = u (emb i) := fun i ↦ by
        simp only [q, OrthonormalBasis.coe_mk, qFun]
      simp_rw [hq_eq]
      rw [← Finset.sum_image (f := fun k ↦ ⟪u k, f ⟨m, by omega⟩⟫_𝕜 • u k)
        (fun i _ j _ hij ↦ emb.injective hij)]
      congr 1
      exact Finset.image_orderEmbOfFin_univ S hS
    have hsum_univ :
        (∑ k ∈ S, ⟪u k, f ⟨m, by omega⟩⟫_𝕜 • u k) =
          ∑ k : Fin (M + N), ⟪u k, f ⟨m, by omega⟩⟫_𝕜 • u k := by
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ ?_
      have hk0 : u k = 0 := by
        by_contra hne
        exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      simp [hk0]
    have hexp :
        (∑ i : Fin N, ⟪q i, f ⟨m, by omega⟩⟫_𝕜 • q i) = f ⟨m, by omega⟩ :=
      hsum_emb.trans (hsum_univ.trans
        (InnerProductSpace.gramSchmidt_sum_univ_eq (𝕜 := 𝕜) f ⟨m, by omega⟩))
    have hfm : (f ⟨m, by omega⟩).ofLp r = A r m := by
      simp [f, m.isLt]
    have hsum_ofLp : ∀ s : Finset (Fin N),
        (∑ i ∈ s, ⟪q i, f ⟨m, by omega⟩⟫_𝕜 • q i).ofLp r =
          ∑ i ∈ s, (⟪q i, f ⟨m, by omega⟩⟫_𝕜 • q i).ofLp r := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, WithLp.ofLp_add, Pi.add_apply, ih]
        conv_rhs => rw [Finset.sum_insert ha]
    rw [← hfm, ← hexp, hsum_ofLp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hQ_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl

/-- **Square unitary QR factorization**: every square matrix `A : Matrix (Fin N) (Fin N) 𝕜` over
an `RCLike` field `𝕜` factors as `A = Q * R` with `Q ∈ Matrix.unitaryGroup (Fin N) 𝕜` and `R`
upper triangular with nonnegative real diagonal entries. -/
theorem exists_unitary_mul_isUpperTriangular {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin N) 𝕜, ∃ R : Matrix (Fin N) (Fin N) 𝕜,
      R.IsUpperTriangular ∧ (∀ i : Fin N, 0 ≤ R i i) ∧ A = Q * R := by
  obtain ⟨Q, hQ, R, hR, hdiag, hA⟩ := exists_unitary_mul_isUpperTriangularRect le_rfl A
  exact ⟨Q, hQ, R, (isUpperTriangularRect_iff_isUpperTriangular R).mp hR,
    fun i ↦ by simpa using hdiag i, hA⟩

/-- **Rectangular real orthogonal QR factorization**: every real matrix
`A : Matrix (Fin N) (Fin M) ℝ` with `M ≤ N` factors as `A = Q * R` with
`Q ∈ Matrix.orthogonalGroup (Fin N) ℝ` and `R` rectangular upper triangular with nonnegative
diagonal entries. -/
theorem exists_orthogonal_mul_isUpperTriangularRect {N M : ℕ} (hMN : M ≤ N)
    (A : Matrix (Fin N) (Fin M) ℝ) :
    ∃ Q ∈ orthogonalGroup (Fin N) ℝ, ∃ R : Matrix (Fin N) (Fin M) ℝ,
      R.IsUpperTriangularRect ∧ (∀ m : Fin M, 0 ≤ R (Fin.castLE hMN m) m) ∧ A = Q * R := by
  obtain ⟨Q, hQ, R, hR, hdiag, hA⟩ := exists_unitary_mul_isUpperTriangularRect hMN A
  refine ⟨Q, (mem_orthogonalGroup_iff (Fin N) ℝ).mpr ?_, R, hR, hdiag, hA⟩
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (mem_unitaryGroup_iff).mp hQ

/-- **Square real orthogonal QR factorization**: every square real matrix
`A : Matrix (Fin N) (Fin N) ℝ` factors as `A = Q * R` with `Q ∈ Matrix.orthogonalGroup (Fin N) ℝ`
and `R` upper triangular with nonnegative diagonal entries. -/
theorem exists_orthogonal_mul_isUpperTriangular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ∃ Q ∈ orthogonalGroup (Fin N) ℝ, ∃ R : Matrix (Fin N) (Fin N) ℝ,
      R.IsUpperTriangular ∧ (∀ i : Fin N, 0 ≤ R i i) ∧ A = Q * R := by
  obtain ⟨Q, hQ, R, hR, hdiag, hA⟩ := exists_orthogonal_mul_isUpperTriangularRect le_rfl A
  exact ⟨Q, hQ, R, (isUpperTriangularRect_iff_isUpperTriangular R).mp hR,
    fun i ↦ by simpa using hdiag i, hA⟩

end QRFactorization

/-! ### Schur-Complement Determinant and Log-Determinant Bounds -/

section SchurComplementDeterminant

private lemma posDef_one_add_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Finite n] [DecidableEq n] (B : Matrix m n 𝕜) :
    (1 + Bᴴ * B).PosDef := by
  let instFinN : Fintype n := Fintype.ofFinite n
  exact PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self B)

private lemma posDef_one_add_mul_conjTranspose_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Finite m] [Fintype n] [DecidableEq m] (B : Matrix m n 𝕜) :
    (1 + B * Bᴴ).PosDef := by
  let instFinM : Fintype m := Fintype.ofFinite m
  exact PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose B)

private lemma one_sub_mul_inv_one_add_conjTranspose_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (B : Matrix m n 𝕜) :
    1 - B * (1 + Bᴴ * B)⁻¹ * Bᴴ = (1 + B * Bᴴ)⁻¹ := by
  have hA : IsUnit (1 + Bᴴ * B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_one_add_conjTranspose_mul_self B).isUnit
  have hmid :
      B * (1 + Bᴴ * B)⁻¹ * Bᴴ + (B * Bᴴ) * (B * (1 + Bᴴ * B)⁻¹ * Bᴴ) =
        B * ((1 + Bᴴ * B) * (1 + Bᴴ * B)⁻¹) * Bᴴ := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
  refine (Matrix.inv_eq_right_inv (A := 1 + B * Bᴴ) (B := 1 - B * (1 + Bᴴ * B)⁻¹ * Bᴴ) ?_).symm
  calc (1 + B * Bᴴ) * (1 - B * (1 + Bᴴ * B)⁻¹ * Bᴴ)
      = (1 + B * Bᴴ) * (1 : Matrix m m 𝕜) - (1 + B * Bᴴ) * (B * (1 + Bᴴ * B)⁻¹ * Bᴴ) :=
          Matrix.mul_sub _ _ _
    _ = 1 + B * Bᴴ - (B * (1 + Bᴴ * B)⁻¹ * Bᴴ + (B * Bᴴ) * (B * (1 + Bᴴ * B)⁻¹ * Bᴴ)) := by
          rw [Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
    _ = 1 + B * Bᴴ - B * ((1 + Bᴴ * B) * (1 + Bᴴ * B)⁻¹) * Bᴴ := by
          rw [hmid]
    _ = 1 + B * Bᴴ - B * (1 : Matrix n n 𝕜) * Bᴴ := by
          rw [Matrix.mul_nonsing_inv _ hA]
    _ = 1 := by
          rw [Matrix.mul_one, add_sub_cancel_right]

private lemma prod_one_add_diag_normSq_le_det_re_square {𝕜 : Type*} [RCLike 𝕜] :
    ∀ {m : ℕ} {B : Matrix (Fin m) (Fin m) 𝕜}, B.IsUpperTriangular →
      ∏ i : Fin m, (1 + ‖B i i‖ ^ 2) ≤ RCLike.re (1 + Bᴴ * B).det
  | 0, _, _ => by simp
  | m + 1, B, hB => by
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    let B' : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) 𝕜 := B.submatrix e e
    let B₁₁ : Matrix (Fin m) (Fin m) 𝕜 := B'.toBlocks₁₁
    let u : Matrix (Fin m) (Fin 1) 𝕜 := B'.toBlocks₁₂
    let v : Matrix (Fin 1) (Fin m) 𝕜 := B'.toBlocks₂₁
    let c : Matrix (Fin 1) (Fin 1) 𝕜 := B'.toBlocks₂₂
    have hB₁₁ : B₁₁.IsUpperTriangular := by
      intro i j hij
      have hval : (e (Sum.inl j) : ℕ) < (e (Sum.inl i) : ℕ) := by
        simpa [e] using hij
      exact hB (Fin.lt_def.mpr hval)
    have hv : v = 0 := by
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hval : (e (Sum.inl j) : ℕ) < (e (Sum.inr 0) : ℕ) := by
        simp [e]
      exact hB (Fin.lt_def.mpr hval)
    have hB'_eq : B' = fromBlocks B₁₁ u 0 c := by
      rw [← hv]
      exact (fromBlocks_toBlocks B').symm
    have hblock :
        (1 + B'ᴴ * B') =
          fromBlocks (1 + B₁₁ᴴ * B₁₁) (B₁₁ᴴ * u) (uᴴ * B₁₁) (1 + cᴴ * c + uᴴ * u) := by
      rw [hB'_eq, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
        ← fromBlocks_one, fromBlocks_add]
      congr 1 <;> simp [add_comm, add_left_comm]
    let A₁₁ : Matrix (Fin m) (Fin m) 𝕜 := 1 + B₁₁ᴴ * B₁₁
    let Q₁₁ : Matrix (Fin m) (Fin m) 𝕜 := 1 + B₁₁ * B₁₁ᴴ
    have hA₁₁_pd : A₁₁.PosDef := posDef_one_add_conjTranspose_mul_self B₁₁
    have hQ₁₁_pd : Q₁₁.PosDef := posDef_one_add_mul_conjTranspose_self B₁₁
    have hA₁₁_det_pos : 0 < RCLike.re A₁₁.det ∧ RCLike.im A₁₁.det = 0 :=
      RCLike.pos_iff.mp hA₁₁_pd.det_pos
    let instInvA₁₁ : Invertible A₁₁ := hA₁₁_pd.isUnit.invertible
    have hschur_eq :
        1 + cᴴ * c + uᴴ * u - (uᴴ * B₁₁) * ⅟A₁₁ * (B₁₁ᴴ * u) =
          1 + cᴴ * c + uᴴ * Q₁₁⁻¹ * u := by
      rw [invOf_eq_nonsing_inv]
      have hquad : uᴴ * u - (uᴴ * B₁₁) * A₁₁⁻¹ * (B₁₁ᴴ * u) = uᴴ * Q₁₁⁻¹ * u := by
        have hfac : uᴴ * (1 - B₁₁ * A₁₁⁻¹ * B₁₁ᴴ) * u =
            uᴴ * u - (uᴴ * B₁₁) * A₁₁⁻¹ * (B₁₁ᴴ * u) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
        rw [← hfac, one_sub_mul_inv_one_add_conjTranspose_mul B₁₁]
      calc 1 + cᴴ * c + uᴴ * u - (uᴴ * B₁₁) * A₁₁⁻¹ * (B₁₁ᴴ * u)
          = 1 + cᴴ * c + (uᴴ * u - (uᴴ * B₁₁) * A₁₁⁻¹ * (B₁₁ᴴ * u)) := by abel
        _ = 1 + cᴴ * c + uᴴ * Q₁₁⁻¹ * u := by rw [hquad]
    have hdet_prod :
        (1 + Bᴴ * B).det = A₁₁.det * (1 + cᴴ * c + uᴴ * Q₁₁⁻¹ * u).det := by
      have hsub : (1 + Bᴴ * B).submatrix e e = 1 + B'ᴴ * B' := by
        simp [B', submatrix_add, submatrix_one_equiv, submatrix_mul_equiv, conjTranspose_submatrix]
      rw [← det_submatrix_equiv_self e (1 + Bᴴ * B), hsub, hblock,
        det_fromBlocks₁₁ A₁₁ (B₁₁ᴴ * u) (uᴴ * B₁₁) (1 + cᴴ * c + uᴴ * u), hschur_eq]
    let S : Matrix (Fin 1) (Fin 1) 𝕜 := 1 + cᴴ * c + uᴴ * Q₁₁⁻¹ * u
    have huQu_psd : (uᴴ * Q₁₁⁻¹ * u).PosSemidef :=
      hQ₁₁_pd.inv.posSemidef.conjTranspose_mul_mul_same u
    have huQu_nonneg :
        0 ≤ RCLike.re ((uᴴ * Q₁₁⁻¹ * u) 0 0) ∧ RCLike.im ((uᴴ * Q₁₁⁻¹ * u) 0 0) = 0 :=
      RCLike.nonneg_iff.mp huQu_psd.diag_nonneg
    have hc_eq : c 0 0 = B (Fin.last m) (Fin.last m) := by
      have hlast : e (Sum.inr 0) = Fin.last m := Fin.ext (by simp [e])
      change B (e (Sum.inr 0)) (e (Sum.inr 0)) = _
      rw [hlast]
    have hS00 :
        S 0 0 = 1 + ((‖B (Fin.last m) (Fin.last m)‖ ^ 2 : ℝ) : 𝕜) +
          (uᴴ * Q₁₁⁻¹ * u) 0 0 := by
      simp only [S, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.conjTranspose_apply, RCLike.star_def, hc_eq, RCLike.conj_mul, RCLike.ofReal_pow]
    have hS_det_re :
        1 + ‖B (Fin.last m) (Fin.last m)‖ ^ 2 ≤ RCLike.re S.det := by
      rw [det_fin_one, hS00]
      simp only [map_add, RCLike.one_re, RCLike.ofReal_re]
      linarith [huQu_nonneg.1]
    have hS_det_im : RCLike.im S.det = 0 := by
      rw [det_fin_one, hS00]
      simp only [map_add, RCLike.one_im, RCLike.ofReal_im, add_zero, huQu_nonneg.2]
    have hre_mul :
        RCLike.re (1 + Bᴴ * B).det = RCLike.re A₁₁.det * RCLike.re S.det := by
      rw [hdet_prod, RCLike.mul_re, hA₁₁_det_pos.2, hS_det_im, mul_zero, sub_zero]
    have hdiag_prev : ∀ i : Fin m, B₁₁ i i = B (Fin.castSucc i) (Fin.castSucc i) := fun i ↦ by
      have hcast : e (Sum.inl i) = Fin.castSucc i := Fin.ext (by simp [e])
      change B (e (Sum.inl i)) (e (Sum.inl i)) = _
      rw [hcast]
    have hih :
        ∏ i : Fin m, (1 + ‖B (Fin.castSucc i) (Fin.castSucc i)‖ ^ 2) ≤ RCLike.re A₁₁.det := by
      simpa only [hdiag_prev] using prod_one_add_diag_normSq_le_det_re_square hB₁₁
    rw [Fin.prod_univ_castSucc, hre_mul]
    exact mul_le_mul hih hS_det_re (add_nonneg zero_le_one (sq_nonneg _))
      (le_of_lt hA₁₁_det_pos.1)

private lemma conjTranspose_mul_self_eq_submatrix_castLE {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (hMN : M ≤ N) {T : Matrix (Fin N) (Fin M) 𝕜} (hT : T.IsUpperTriangularRect) :
    Tᴴ * T = (T.submatrix (Fin.castLE hMN) id)ᴴ * (T.submatrix (Fin.castLE hMN) id) := by
  let e : Fin M ⊕ Fin (N - M) ≃ Fin N :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hMN)).toEquiv
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  rw [← Fintype.sum_equiv e _ (fun k ↦ star (T k i) * T k j) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  have hleft :
      (∑ m : Fin M, star (T (e (Sum.inl m)) i) * T (e (Sum.inl m)) j) =
        ∑ m : Fin M, star (T (Fin.castLE hMN m) i) * T (Fin.castLE hMN m) j := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have heq : e (Sum.inl m) = Fin.castLE hMN m := by
      ext
      simp [e]
    rw [heq]
  have hright :
      (∑ r : Fin (N - M), star (T (e (Sum.inr r)) i) * T (e (Sum.inr r)) j) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hir : (i : ℕ) < (e (Sum.inr r) : ℕ) := by
      simp [e]
      omega
    simp [hT.apply hir]
  rw [hleft, hright, add_zero]

/-- **Schur-complement QR diagonal product bound**: for any rectangular upper-triangular matrix
`T : Matrix (Fin N) (Fin M) 𝕜` with `M ≤ N`, the product `∏ m, (1 + ‖T m m‖ ^ 2)` is bounded
above by `RCLike.re (1 + T * Tᴴ).det`. -/
theorem prod_one_add_diag_normSq_le_det_re_one_add_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜]
    {N M : ℕ} (hMN : M ≤ N) {T : Matrix (Fin N) (Fin M) 𝕜} (hT : T.IsUpperTriangularRect) :
    ∏ m : Fin M, (1 + ‖T (Fin.castLE hMN m) m‖ ^ 2) ≤ RCLike.re (1 + T * Tᴴ).det := by
  let T_M : Matrix (Fin M) (Fin M) 𝕜 := T.submatrix (Fin.castLE hMN) id
  have hT_M : T_M.IsUpperTriangular := by
    intro i j hij
    have hij' : (j : ℕ) < (Fin.castLE hMN i : ℕ) := hij
    exact hT.apply hij'
  have hdet : (1 + T * Tᴴ).det = (1 + T_Mᴴ * T_M).det := by
    rw [Matrix.det_one_add_mul_comm T Tᴴ, conjTranspose_mul_self_eq_submatrix_castLE hMN hT]
  rw [hdet]
  simpa [T_M] using prod_one_add_diag_normSq_le_det_re_square hT_M

/-- **Schur-complement QR diagonal log-determinant bound**: for any rectangular upper-triangular
matrix `T : Matrix (Fin N) (Fin M) 𝕜` with `M ≤ N`,
`∑ m, Real.log (1 + ‖T m m‖ ^ 2) ≤ Real.log (RCLike.re (1 + T * Tᴴ).det)`. -/
theorem sum_log_one_add_diag_normSq_le_log_det_re {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (hMN : M ≤ N) {T : Matrix (Fin N) (Fin M) 𝕜} (hT : T.IsUpperTriangularRect) :
    ∑ m : Fin M, Real.log (1 + ‖T (Fin.castLE hMN m) m‖ ^ 2) ≤
      Real.log (RCLike.re (1 + T * Tᴴ).det) := by
  have hne : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      (1 + ‖T (Fin.castLE hMN m) m‖ ^ 2 : ℝ) ≠ 0 := fun m _ ↦ by
    positivity
  have hpos : (0 : ℝ) < ∏ m : Fin M, (1 + ‖T (Fin.castLE hMN m) m‖ ^ 2) :=
    Finset.prod_pos fun m _ ↦ by positivity
  rw [← Real.log_prod hne]
  exact Real.log_le_log hpos (prod_one_add_diag_normSq_le_det_re_one_add_mul_conjTranspose hMN hT)

/-- **Unitary invariance of `det (1 + A * Aᴴ)`**: if `A = Q * R` with `Q ∈ unitaryGroup (Fin N) 𝕜`,
then `(1 + A * Aᴴ).det = (1 + R * Rᴴ).det`. -/
theorem det_one_add_mul_conjTranspose_eq_of_unitary_mul {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    {A R : Matrix (Fin N) (Fin M) 𝕜} {Q : Matrix (Fin N) (Fin N) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin N) 𝕜) (hA : A = Q * R) :
    (1 + A * Aᴴ).det = (1 + R * Rᴴ).det := by
  have hQQ : Q * Qᴴ = 1 := (mem_unitaryGroup_iff).mp hQ
  have hmat : 1 + A * Aᴴ = Q * (1 + R * Rᴴ) * Qᴴ := by
    calc 1 + A * Aᴴ
        = Q * Qᴴ + (Q * R) * (Q * R)ᴴ := by rw [hQQ, hA]
      _ = Q * (1 + R * Rᴴ) * Qᴴ := by
          simp only [conjTranspose_mul, mul_add, add_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmat, det_mul, det_mul, mul_right_comm, ← det_mul, hQQ, det_one, one_mul]

/-- **QR factor diagonal product bound**: for any matrix `A : Matrix (Fin N) (Fin M) 𝕜` with
`M ≤ N` and unitary QR factorization `A = Q * R`,
`∏ m, (1 + ‖R m m‖ ^ 2) ≤ RCLike.re (1 + A * Aᴴ).det`. -/
theorem prod_one_add_diag_normSq_le_det_re_of_unitary_mul {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (hMN : M ≤ N) {A R : Matrix (Fin N) (Fin M) 𝕜} {Q : Matrix (Fin N) (Fin N) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin N) 𝕜) (hR : R.IsUpperTriangularRect) (hA : A = Q * R) :
    ∏ m : Fin M, (1 + ‖R (Fin.castLE hMN m) m‖ ^ 2) ≤ RCLike.re (1 + A * Aᴴ).det := by
  rw [det_one_add_mul_conjTranspose_eq_of_unitary_mul hQ hA]
  exact prod_one_add_diag_normSq_le_det_re_one_add_mul_conjTranspose hMN hR

/-- **QR factor diagonal log-determinant bound**: for any matrix `A : Matrix (Fin N) (Fin M) 𝕜`
with `M ≤ N` and unitary QR factorization `A = Q * R`,
`∑ m, Real.log (1 + ‖R m m‖ ^ 2) ≤ Real.log (RCLike.re (1 + A * Aᴴ).det)`. -/
theorem sum_log_one_add_diag_normSq_le_log_det_re_of_unitary_mul {𝕜 : Type*} [RCLike 𝕜]
    {N M : ℕ} (hMN : M ≤ N) {A R : Matrix (Fin N) (Fin M) 𝕜} {Q : Matrix (Fin N) (Fin N) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin N) 𝕜) (hR : R.IsUpperTriangularRect) (hA : A = Q * R) :
    ∑ m : Fin M, Real.log (1 + ‖R (Fin.castLE hMN m) m‖ ^ 2) ≤
      Real.log (RCLike.re (1 + A * Aᴴ).det) := by
  rw [det_one_add_mul_conjTranspose_eq_of_unitary_mul hQ hA]
  exact sum_log_one_add_diag_normSq_le_log_det_re hMN hR

end SchurComplementDeterminant

/-! ### Concrete `Fin 3 × Fin 2` QR and Strict Determinant-Separation Witnesses -/

section Witnesses

/-- Concrete $3 \times 2$ real matrix witness `!![(3 : ℝ), 3; 0, 2; 4, 4]`. -/
def qrWitnessAFinThreeTwo : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(3 : ℝ), 3], ![0, 2], ![4, 4]]

/-- Unfolded definition of `Matrix.qrWitnessAFinThreeTwo`. -/
theorem qrWitnessAFinThreeTwo_def :
    qrWitnessAFinThreeTwo = Matrix.of ![![(3 : ℝ), 3], ![0, 2], ![4, 4]] :=
  rfl

/-- Entrywise evaluation of `Matrix.qrWitnessAFinThreeTwo`. -/
@[simp, grind =]
theorem qrWitnessAFinThreeTwo_apply (i : Fin 3) (j : Fin 2) :
    qrWitnessAFinThreeTwo i j = ![![(3 : ℝ), 3], ![0, 2], ![4, 4]] i j :=
  rfl

/-- Explicit $3 \times 3$ real orthogonal factor for `Matrix.qrWitnessAFinThreeTwo`. -/
noncomputable def qrWitnessQFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(3 : ℝ) / 5, 0, -4 / 5], ![0, 1, 0], ![4 / 5, 0, 3 / 5]]

/-- Unfolded definition of `Matrix.qrWitnessQFinThree`. -/
theorem qrWitnessQFinThree_def :
    qrWitnessQFinThree =
      Matrix.of ![![(3 : ℝ) / 5, 0, -4 / 5], ![0, 1, 0], ![4 / 5, 0, 3 / 5]] :=
  rfl

/-- Entrywise evaluation of `Matrix.qrWitnessQFinThree`. -/
@[simp, grind =]
theorem qrWitnessQFinThree_apply (i j : Fin 3) :
    qrWitnessQFinThree i j =
      ![![(3 : ℝ) / 5, 0, -4 / 5], ![0, 1, 0], ![4 / 5, 0, 3 / 5]] i j :=
  rfl

/-- Explicit $3 \times 2$ rectangular upper-triangular factor for `Matrix.qrWitnessAFinThreeTwo`. -/
def qrWitnessRFinThreeTwo : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(5 : ℝ), 5], ![0, 2], ![0, 0]]

/-- Unfolded definition of `Matrix.qrWitnessRFinThreeTwo`. -/
theorem qrWitnessRFinThreeTwo_def :
    qrWitnessRFinThreeTwo = Matrix.of ![![(5 : ℝ), 5], ![0, 2], ![0, 0]] :=
  rfl

/-- Entrywise evaluation of `Matrix.qrWitnessRFinThreeTwo`. -/
@[simp, grind =]
theorem qrWitnessRFinThreeTwo_apply (i : Fin 3) (j : Fin 2) :
    qrWitnessRFinThreeTwo i j = ![![(5 : ℝ), 5], ![0, 2], ![0, 0]] i j :=
  rfl

/-- Concrete `Fin 3 × Fin 2` rectangular QR factorization witness:
`qrWitnessQFinThree ∈ orthogonalGroup (Fin 3) ℝ`, `qrWitnessRFinThreeTwo.IsUpperTriangularRect`
with nonnegative diagonal entries, and `qrWitnessAFinThreeTwo = qrWitnessQFinThree *
qrWitnessRFinThreeTwo`. -/
theorem exists_rect_qr_witness_fin_three_two :
    qrWitnessQFinThree ∈ orthogonalGroup (Fin 3) ℝ ∧
      qrWitnessQFinThree ∈ unitaryGroup (Fin 3) ℝ ∧
      qrWitnessRFinThreeTwo.IsUpperTriangularRect ∧
      (∀ m : Fin 2, 0 ≤ qrWitnessRFinThreeTwo (Fin.castLE (by omega) m) m) ∧
      qrWitnessAFinThreeTwo = qrWitnessQFinThree * qrWitnessRFinThreeTwo := by
  have hQ : qrWitnessQFinThree * qrWitnessQFinThreeᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQu : qrWitnessQFinThree ∈ unitaryGroup (Fin 3) ℝ :=
    (mem_unitaryGroup_iff).mpr
      (by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hQ)
  refine ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mpr hQ, hQu, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro m
    fin_cases m <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Concrete $3 \times 2$ rectangular upper-triangular matrix `!![(1 : ℝ), 1; 0, 1; 0, 0]`
exhibiting strict separation in the Schur-complement QR determinant and log-determinant
bounds. -/
def qrStrictSepTFinThreeTwo : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![0, 1], ![0, 0]]

/-- Unfolded definition of `Matrix.qrStrictSepTFinThreeTwo`. -/
theorem qrStrictSepTFinThreeTwo_def :
    qrStrictSepTFinThreeTwo = Matrix.of ![![(1 : ℝ), 1], ![0, 1], ![0, 0]] :=
  rfl

/-- Entrywise evaluation of `Matrix.qrStrictSepTFinThreeTwo`. -/
@[simp, grind =]
theorem qrStrictSepTFinThreeTwo_apply (i : Fin 3) (j : Fin 2) :
    qrStrictSepTFinThreeTwo i j = ![![(1 : ℝ), 1], ![0, 1], ![0, 0]] i j :=
  rfl

/-- Strict QR-vs-logDet separation witness on `Fin 3 × Fin 2`: `qrStrictSepTFinThreeTwo` is
rectangular upper triangular with `∏ m : Fin 2, (1 + ‖T m m‖ ^ 2) = 4 < 5 = (1 + T * Tᵀ).det`,
and consequently `∑ m : Fin 2, Real.log (1 + ‖T m m‖ ^ 2) < Real.log (1 + T * Tᵀ).det`. -/
theorem strict_qr_logDet_separation_fin_three_two :
    qrStrictSepTFinThreeTwo.IsUpperTriangularRect ∧
      (∏ m : Fin 2, (1 + ‖qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2)) = 4 ∧
      RCLike.re (1 + qrStrictSepTFinThreeTwo * qrStrictSepTFinThreeTwoᴴ).det = 5 ∧
      (∏ m : Fin 2, (1 + ‖qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2)) <
        RCLike.re (1 + qrStrictSepTFinThreeTwo * qrStrictSepTFinThreeTwoᴴ).det ∧
      (∑ m : Fin 2, Real.log (1 + ‖qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2)) <
        Real.log (RCLike.re (1 + qrStrictSepTFinThreeTwo * qrStrictSepTFinThreeTwoᴴ).det) := by
  have hT : qrStrictSepTFinThreeTwo.IsUpperTriangularRect := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hprod :
      (∏ m : Fin 2, (1 + ‖qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2)) = 4 := by
    simp [Fin.prod_univ_two]
    norm_num
  have hdet :
      RCLike.re (1 + qrStrictSepTFinThreeTwo * qrStrictSepTFinThreeTwoᴴ).det = 5 := by
    have hmat :
        (1 + qrStrictSepTFinThreeTwo * qrStrictSepTFinThreeTwoᴴ : Matrix (Fin 3) (Fin 3) ℝ) =
          Matrix.of ![![(3 : ℝ), 1, 0], ![1, 2, 0], ![0, 0, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hmat, RCLike.re_to_real, Matrix.det_fin_three]
    norm_num
  have hlt :
      (∏ m : Fin 2, (1 + ‖qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2)) <
        RCLike.re (1 + qrStrictSepTFinThreeTwo * qrStrictSepTFinThreeTwoᴴ).det := by
    rw [hprod, hdet]
    norm_num
  have hlog_lt :
      (∑ m : Fin 2, Real.log (1 + ‖qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2)) <
        Real.log (RCLike.re (1 + qrStrictSepTFinThreeTwo * qrStrictSepTFinThreeTwoᴴ).det) := by
    have hne : ∀ m ∈ (Finset.univ : Finset (Fin 2)),
        (1 + ‖qrStrictSepTFinThreeTwo (Fin.castLE (by omega) m) m‖ ^ 2 : ℝ) ≠ 0 :=
      fun m _ ↦ by positivity
    rw [← Real.log_prod hne, hprod, hdet]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨hT, hprod, hdet, hlt, hlog_lt⟩

end Witnesses

end Matrix
