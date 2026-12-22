module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.Eigenvalue

import Mathlib.Analysis.Matrix.PosDef

/-!
# Symmetric Cones of Squares, Spectral Radius, and Symmetric Matrix Models

Convex cone geometry, spectral radius bounds, compact separation, and concrete matrix models for
finite-dimensional Euclidean Jordan algebras over `ℝ` (Faraut–Korányi, *Analysis on Symmetric
Cones*, Chapter III):

1. **Symmetric cone of squares (`CommJordan.symmetricCone`)**:
   On any finite-dimensional Euclidean Jordan algebra `J` (without requiring
   `IsCanonicalTraceInner J`), the cone of squares `{z : J | ∃ u : J, u * u = z}` coincides with:
   - conical combinations of primitive idempotents in some (equivalently every) spectral Jordan
     frame of `z`;
   - `{z : J | ∀ c : J, IsIdempotentElem c → 0 ≤ ⟪z, c⟫_ℝ}`;
   - `{z : J | ∀ w : J, 0 ≤ ⟪z, w * w⟫_ℝ}`.
   Consequently `symmetricCone J` is a closed, salient, self-dual pointed convex cone
   (`mem_symmetricCone_iff_forall_mem_inner_nonneg`, `isClosed_symmetricCone`,
   `salient_symmetricCone`), and under `[IsCanonicalTraceInner J]` membership is equivalent to
   nonnegativity of `eigvals z` (`mem_symmetricCone_iff_eigvals_nonneg`).
2. **Idempotent norm lower bound, spectral radius, and compact negative-eigenvalue separation**:
   - Continuity of bilinear Jordan multiplication yields a uniform positive lower bound `μ > 0` on
     `‖c‖ ^ 2` across all nonzero idempotents `c : J`
     (`exists_pos_forall_norm_sq_ge_of_isIdempotentElem`), while any Jordan frame `F` satisfies
     `∑ i, ‖F.idem i‖ ^ 2 = ‖(1 : J)‖ ^ 2` (`sum_norm_sq_idem`).
   - `maxAbsSpectralVal x` computes the maximum absolute eigenvalue of `x` independently of the
     spectral Jordan frame (`maxAbsSpectralVal_eq_fold_of_jordanFrame`), vanishes iff `x = 0`, is
     absolutely homogeneous (`maxAbsSpectralVal_smul`), satisfies a linear norm bound
     (`exists_pos_forall_maxAbsSpectralVal_le_mul_norm`), and agrees with the maximum absolute
     entry of `eigvals x` under `[IsCanonicalTraceInner J]`
     (`maxAbsSpectralVal_eq_fold_eigvals`).
   - Any compact set `S ⊆ J` disjoint from `symmetricCone J` has a uniform strictly negative
     eigenvalue bound `-α < 0` in every Jordan-frame decomposition
     (`exists_pos_neg_eigenvalue_of_isCompact_disjoint_symmetricCone`).
3. **Concrete models (`DiagJordan r` and real symmetric matrices `SymmMatrix n`)**:
   - Coordinatewise characterizations of `symmetricCone (DiagJordan r)` and `maxAbsSpectralVal` on
     `DiagJordan r`.
   - `CommJordan.SymmMatrix n` equips real `n × n` symmetric matrices (`[Fintype n]`, without
     requiring `[DecidableEq n]`) with the symmetrized Jordan product
     `A * B = (1 / 2) • (A B + B A)` and trace inner product `⟪A, B⟫_ℝ = (A B).trace`,
     instantiating `EuclideanJordanAlgebra (SymmMatrix n)` and `FiniteDimensional ℝ (SymmMatrix n)`
     and identifying `symmetricCone (SymmMatrix n)` with `Matrix.PosSemidef`
     (`SymmMatrix.mem_symmetricCone_iff`), together with positive and negative separation witnesses
     on `SymmMatrix (Fin 2)`.

## Main declarations

- `CommJordan.inner_mul_self_isIdempotentElem_eq`,
  `CommJordan.inner_mul_self_isIdempotentElem_nonneg`,
  `CommJordan.exists_mul_self_iff_forall_inner_mul_self_nonneg`
- `CommJordan.symmetricCone`, `CommJordan.symmetricCone_def`, `CommJordan.mem_symmetricCone_iff`,
  `CommJordan.mul_self_mem_symmetricCone`, `CommJordan.one_mem_symmetricCone`,
  `CommJordan.isIdempotentElem_mem_symmetricCone`,
  `CommJordan.mem_symmetricCone_iff_forall_isIdempotentElem`,
  `CommJordan.mem_symmetricCone_iff_forall_jordanFrame`,
  `CommJordan.mem_symmetricCone_iff_exists_jordanFrame`,
  `CommJordan.mem_symmetricCone_iff_forall_inner_mul_self_nonneg`,
  `CommJordan.mem_symmetricCone_iff_forall_mem_inner_nonneg`, `CommJordan.isClosed_symmetricCone`,
  `CommJordan.salient_symmetricCone`, `CommJordan.mem_symmetricCone_iff_eigvals_nonneg`
- `CommJordan.exists_pos_forall_norm_sq_ge_of_isIdempotentElem`, `CommJordan.sum_norm_sq_idem`,
  `CommJordan.maxAbsSpectralVal`, `CommJordan.maxAbsSpectralVal_eq_fold_of_jordanFrame`,
  `CommJordan.abs_le_maxAbsSpectralVal_of_jordanFrame`, `CommJordan.maxAbsSpectralVal_nonneg`,
  `CommJordan.maxAbsSpectralVal_eq_zero_iff`, `CommJordan.maxAbsSpectralVal_smul`,
  `CommJordan.exists_pos_forall_maxAbsSpectralVal_le_mul_norm`,
  `CommJordan.maxAbsSpectralVal_eq_fold_eigvals`,
  `CommJordan.exists_pos_neg_eigenvalue_of_isCompact_disjoint_symmetricCone`
- `CommJordan.DiagJordan.mem_symmetricCone_iff`, `CommJordan.DiagJordan.maxAbsSpectralVal_eq`
- `CommJordan.SymmMatrix`, `CommJordan.SymmMatrix.instEuclideanJordanAlgebra`,
  `CommJordan.SymmMatrix.instFiniteDimensional`, `CommJordan.SymmMatrix.mem_symmetricCone_iff`,
  `CommJordan.SymmMatrix.one_fin2_mem_symmetricCone`,
  `CommJordan.SymmMatrix.diagonal_one_neg_one_notMem_symmetricCone`

## References

* Masakazu Muramatsu, Hayato Waki, Levent Tuncel, *A Perturbed Sums of Squares Theorem for
  Polynomial Optimization and its Applications*, arXiv:1304.0065 (2013) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

open scoped InnerProductSpace BigOperators Matrix

namespace CommJordan

/-! ### 1. Symmetric cone of squares and equivalent nonnegativity characterizations -/

section NonnegCharacterizations

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- For any element `u : J` and any idempotent `c : J`, the inner product `⟪u * u, c⟫_ℝ` expands in
the Peirce decomposition of `u` relative to `c` as
`‖peirceProjOne ℝ c u‖ ^ 2 + (1 / 2) * ‖peirceProjHalf ℝ c u‖ ^ 2`. -/
theorem inner_mul_self_isIdempotentElem_eq (u : J) {c : J} (hc : IsIdempotentElem c) :
    ⟪u * u, c⟫_ℝ = ‖peirceProjOne ℝ c u‖ ^ 2 + (1 / 2 : ℝ) * ‖peirceProjHalf ℝ c u‖ ^ 2 := by
  set u₁ := peirceProjOne ℝ c u
  set u₂ := peirceProjHalf ℝ c u
  set u₀ := peirceProjZero ℝ c u
  have hud : u = u₁ + u₂ + u₀ := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ c u
  have hu1 : u₁ ∈ peirceOne ℝ c := peirceProjOne_mem_peirceOne ℝ hc u
  have hu2 : u₂ ∈ peirceHalf ℝ c := peirceProjHalf_mem_peirceHalf ℝ hc u
  have hu0 : u₀ ∈ peirceZero ℝ c := peirceProjZero_mem_peirceZero ℝ hc u
  have hcu : c * u = u₁ + (1 / 2 : ℝ) • u₂ := by
    conv_lhs => rw [hud]
    rw [mul_add, mul_add, (mem_peirceOne_iff ℝ).mp hu1, (mem_peirceHalf_iff ℝ).mp hu2,
      (mem_peirceZero_iff ℝ).mp hu0, invOf_eq_inv, one_div, add_zero]
  have o12 : ⟪u₁, u₂⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceHalf c)) u₁ hu1 u₂ hu2
  have o21 : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm, o12]
  have o01 : ⟪u₀, u₁⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceZero c)) u₁ hu1 u₀ hu0
  have o02 : ⟪u₀, u₂⟫_ℝ = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceZero_peirceHalf c)) u₀ hu0 u₂ hu2
  calc ⟪u * u, c⟫_ℝ = ⟪u, u * c⟫_ℝ := EuclideanJordanAlgebra.inner_mul_left u u c
    _ = ⟪u, c * u⟫_ℝ := by rw [mul_comm u c]
    _ = ⟪u₁ + u₂ + u₀, u₁ + (1 / 2 : ℝ) • u₂⟫_ℝ := by rw [← hud, hcu]
    _ = ⟪u₁, u₁⟫_ℝ + (1 / 2 : ℝ) * ⟪u₂, u₂⟫_ℝ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_right, o12, o21, o01, o02]
        ring
    _ = ‖u₁‖ ^ 2 + (1 / 2 : ℝ) * ‖u₂‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Every Jordan square `u * u` has nonnegative inner product with every idempotent `c : J`. -/
theorem inner_mul_self_isIdempotentElem_nonneg (u : J) {c : J} (hc : IsIdempotentElem c) :
    0 ≤ ⟪u * u, c⟫_ℝ := by
  rw [inner_mul_self_isIdempotentElem_eq u hc]
  positivity

private lemma jordanFrame_sum_mul_sum {r : ℕ} (F : JordanFrame J r) (α β : Fin r → ℝ) :
    (∑ i, α i • F.idem i) * (∑ j, β j • F.idem j) = ∑ i, (α i * β i) • F.idem i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
  · intro j _ hji
    rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma jordanFrame_inner_sum_sum {r : ℕ} (F : JordanFrame J r) (α β : Fin r → ℝ) :
    ⟪∑ i, α i • F.idem i, ∑ j, β j • F.idem j⟫_ℝ = ∑ i, α i * β i * ‖F.idem i‖ ^ 2 := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc]
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, F.inner_idem_eq_zero_of_ne hji.symm,
      mul_zero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma forall_jordanFrame_nonneg_of_forall_idem_nonneg {z : J}
    (hc : ∀ c : J, IsIdempotentElem c → 0 ≤ ⟪z, c⟫_ℝ) :
    ∀ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
      z = ∑ i, α i • F.idem i → ∀ i, 0 ≤ α i := by
  intro r F α hz i
  have h0 : 0 ≤ ⟪z, F.idem i⟫_ℝ := hc _ (F.idem_isIdempotent i)
  have hexp : ⟪z, F.idem i⟫_ℝ = α i * ‖F.idem i‖ ^ 2 := by
    rw [hz, sum_inner, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    · intro j _ hji
      rw [real_inner_smul_left, F.inner_idem_eq_zero_of_ne hji, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hexp] at h0
  have hpos : 0 < ‖F.idem i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (F.idem_ne_zero i))
  exact nonneg_of_mul_nonneg_left h0 hpos

private lemma exists_mul_self_of_exists_jordanFrame_nonneg {z : J}
    (h : ∃ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
      (∀ i, 0 ≤ α i) ∧ z = ∑ i, α i • F.idem i) :
    ∃ u : J, u * u = z := by
  obtain ⟨r, F, α, hα, rfl⟩ := h
  refine ⟨∑ i, Real.sqrt (α i) • F.idem i, ?_⟩
  rw [jordanFrame_sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.mul_self_sqrt (hα i)]

variable [FiniteDimensional ℝ J]

private lemma forall_idem_nonneg_iff_forall_sq_nonneg {z : J} :
    (∀ c : J, IsIdempotentElem c → 0 ≤ ⟪z, c⟫_ℝ) ↔ ∀ w : J, 0 ≤ ⟪z, w * w⟫_ℝ := by
  constructor
  · intro hc w
    obtain ⟨r, F, β, rfl⟩ := exists_jordanFrame_spectral_decomp w
    rw [jordanFrame_sum_mul_sum, inner_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [real_inner_smul_right]
    exact mul_nonneg (mul_self_nonneg (β i)) (hc _ (F.idem_isIdempotent i))
  · intro hw c hc
    rw [← hc.eq]
    exact hw c

private lemma exists_jordanFrame_nonneg_of_forall_jordanFrame_nonneg {z : J}
    (h : ∀ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
      z = ∑ i, α i • F.idem i → ∀ i, 0 ≤ α i) :
    ∃ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
      (∀ i, 0 ≤ α i) ∧ z = ∑ i, α i • F.idem i := by
  obtain ⟨r, F, α, hz⟩ := exists_jordanFrame_spectral_decomp z
  exact ⟨r, F, α, h r F α hz.symm, hz.symm⟩

/-- In a finite-dimensional Euclidean Jordan algebra, `z` is a square (`∃ u, u * u = z`) if and
only if `0 ≤ ⟪z, w * w⟫_ℝ` for every `w : J`. -/
theorem exists_mul_self_iff_forall_inner_mul_self_nonneg {z : J} :
    (∃ u : J, u * u = z) ↔ ∀ w : J, 0 ≤ ⟪z, w * w⟫_ℝ := by
  constructor
  · rintro ⟨u, rfl⟩
    exact forall_idem_nonneg_iff_forall_sq_nonneg.mp
      (fun c hc ↦ inner_mul_self_isIdempotentElem_nonneg u hc)
  · intro hw
    exact exists_mul_self_of_exists_jordanFrame_nonneg
      (exists_jordanFrame_nonneg_of_forall_jordanFrame_nonneg
        (forall_jordanFrame_nonneg_of_forall_idem_nonneg
          (forall_idem_nonneg_iff_forall_sq_nonneg.mpr hw)))

variable (J) in
/-- The **symmetric cone** (cone of squares) `{z : J | ∃ u : J, u * u = z}` of a
finite-dimensional Euclidean Jordan algebra `J`, bundled as a `PointedCone ℝ J`. -/
noncomputable def symmetricCone : PointedCone ℝ J where
  carrier := {z : J | ∃ u : J, u * u = z}
  zero_mem' := ⟨0, zero_mul 0⟩
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, exists_mul_self_iff_forall_inner_mul_self_nonneg] at hx hy ⊢
    intro w
    rw [inner_add_left]
    exact add_nonneg (hx w) (hy w)
  smul_mem' c {x} hx := by
    obtain ⟨u, rfl⟩ := hx
    refine ⟨Real.sqrt c.val • u, ?_⟩
    rw [smul_mul_smul_comm, Real.mul_self_sqrt c.val_nonneg]
    rfl

/-- Carrier unfolding of `CommJordan.symmetricCone`. -/
theorem symmetricCone_def : (symmetricCone J : Set J) = {z : J | ∃ u : J, u * u = z} := rfl

/-- Membership in `symmetricCone J`: `z ∈ symmetricCone J` iff `z` is a Jordan square. -/
@[simp, grind =]
theorem mem_symmetricCone_iff {z : J} : z ∈ symmetricCone J ↔ ∃ u : J, u * u = z := Iff.rfl

/-- Every Jordan square `u * u` belongs to `symmetricCone J`. -/
theorem mul_self_mem_symmetricCone (u : J) : u * u ∈ symmetricCone J := ⟨u, rfl⟩

/-- The multiplicative identity `1 : J` belongs to `symmetricCone J`. -/
theorem one_mem_symmetricCone : (1 : J) ∈ symmetricCone J := ⟨1, one_mul 1⟩

/-- Every idempotent `c : J` belongs to `symmetricCone J`. -/
theorem isIdempotentElem_mem_symmetricCone {c : J} (hc : IsIdempotentElem c) :
    c ∈ symmetricCone J := ⟨c, hc.eq⟩

/-- An element `z : J` belongs to `symmetricCone J` if and only if `0 ≤ ⟪z, c⟫_ℝ` for every
idempotent `c : J`. -/
theorem mem_symmetricCone_iff_forall_isIdempotentElem {z : J} :
    z ∈ symmetricCone J ↔ ∀ c : J, IsIdempotentElem c → 0 ≤ ⟪z, c⟫_ℝ :=
  exists_mul_self_iff_forall_inner_mul_self_nonneg.trans
    forall_idem_nonneg_iff_forall_sq_nonneg.symm

/-- An element `z : J` belongs to `symmetricCone J` if and only if in every spectral Jordan-frame
decomposition `z = ∑ i, α i • F.idem i`, all eigenvalues `α i` are nonnegative. -/
theorem mem_symmetricCone_iff_forall_jordanFrame {z : J} :
    z ∈ symmetricCone J ↔
      ∀ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
        z = ∑ i, α i • F.idem i → ∀ i, 0 ≤ α i :=
  ⟨fun hz ↦ forall_jordanFrame_nonneg_of_forall_idem_nonneg
    (mem_symmetricCone_iff_forall_isIdempotentElem.mp hz),
   fun h ↦ exists_mul_self_of_exists_jordanFrame_nonneg
    (exists_jordanFrame_nonneg_of_forall_jordanFrame_nonneg h)⟩

/-- An element `z : J` belongs to `symmetricCone J` if and only if `z` admits a spectral
Jordan-frame decomposition with nonnegative eigenvalues. -/
theorem mem_symmetricCone_iff_exists_jordanFrame {z : J} :
    z ∈ symmetricCone J ↔
      ∃ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ),
        (∀ i, 0 ≤ α i) ∧ z = ∑ i, α i • F.idem i :=
  ⟨fun hz ↦ exists_jordanFrame_nonneg_of_forall_jordanFrame_nonneg
    (mem_symmetricCone_iff_forall_jordanFrame.mp hz),
   exists_mul_self_of_exists_jordanFrame_nonneg⟩

/-- An element `z : J` belongs to `symmetricCone J` if and only if `0 ≤ ⟪z, w * w⟫_ℝ` for every
`w : J`. -/
theorem mem_symmetricCone_iff_forall_inner_mul_self_nonneg {z : J} :
    z ∈ symmetricCone J ↔ ∀ w : J, 0 ≤ ⟪z, w * w⟫_ℝ :=
  exists_mul_self_iff_forall_inner_mul_self_nonneg

/-- **Self-duality of the symmetric cone**: `z ∈ symmetricCone J` if and only if `0 ≤ ⟪z, w⟫_ℝ`
for all `w ∈ symmetricCone J`. -/
theorem mem_symmetricCone_iff_forall_mem_inner_nonneg {z : J} :
    z ∈ symmetricCone J ↔ ∀ w ∈ symmetricCone J, 0 ≤ ⟪z, w⟫_ℝ := by
  constructor
  · rintro hz _ ⟨u, rfl⟩; exact (exists_mul_self_iff_forall_inner_mul_self_nonneg.mp hz) u
  · exact fun h ↦ exists_mul_self_iff_forall_inner_mul_self_nonneg.mpr
      fun u ↦ h (u * u) (mul_self_mem_symmetricCone u)

/-- The symmetric cone `symmetricCone J` is topologically closed in `J`. -/
theorem isClosed_symmetricCone : IsClosed (symmetricCone J : Set J) := by
  have hEq : (symmetricCone J : Set J) = ⋂ w : J, {z : J | 0 ≤ ⟪z, w * w⟫_ℝ} := by
    ext z
    simp only [SetLike.mem_coe, mem_symmetricCone_iff,
      exists_mul_self_iff_forall_inner_mul_self_nonneg, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hEq]
  exact isClosed_iInter fun w ↦
    isClosed_le continuous_const (Continuous.inner continuous_id continuous_const)

/-- The symmetric cone `symmetricCone J` is salient (`x ∈ K`, `x ≠ 0` implies `-x ∉ K`). -/
theorem salient_symmetricCone : (symmetricCone J : ConvexCone ℝ J).Salient := by
  intro x hx hx0 hneg
  rw [PointedCone.mem_toConvexCone, mem_symmetricCone_iff_exists_jordanFrame] at hx
  obtain ⟨r, F, α, hα, hx_eq⟩ := hx
  have hneg_eq : -x = ∑ i, (-α i) • F.idem i := by
    rw [hx_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (neg_smul (α i) (F.idem i)).symm
  rw [PointedCone.mem_toConvexCone, mem_symmetricCone_iff_forall_jordanFrame] at hneg
  have hα_nonpos := hneg r F (fun i ↦ -α i) hneg_eq
  have hα0 : ∀ i, α i = 0 := fun i ↦ le_antisymm (neg_nonneg.mp (hα_nonpos i)) (hα i)
  apply hx0
  rw [hx_eq]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hα0 i, zero_smul]

/-- Under `IsCanonicalTraceInner J`, `z ∈ symmetricCone J` holds if and only if every ordered
eigenvalue of `z` is nonnegative. -/
theorem mem_symmetricCone_iff_eigvals_nonneg [IsCanonicalTraceInner J] {z : J} :
    z ∈ symmetricCone J ↔ ∀ i, 0 ≤ eigvals z i := by
  let F := (frames_nonempty z).choose
  have hF : F ∈ frames z := (frames_nonempty z).choose_spec
  have hz : z = ∑ i, eigvals z i • F.idem i := by
    rw [eigvals_eq_diag_of_mem_frames hF, ← Diag_def]
    exact hF.1
  exact ⟨fun h ↦ mem_symmetricCone_iff_forall_jordanFrame.mp h (jordanRank J) F (eigvals z) hz,
    fun h ↦ mem_symmetricCone_iff_exists_jordanFrame.mpr ⟨jordanRank J, F, eigvals z, h, hz⟩⟩

end NonnegCharacterizations

/-! ### 2. Idempotent norm lower bound, `maxAbsSpectralVal`, and compact cone separation -/

section SpectralRadiusAndSeparation

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- For any Jordan frame `F : JordanFrame J r`, the squared norms of its primitive idempotents sum
to `‖(1 : J)‖ ^ 2`. -/
theorem sum_norm_sq_idem {r : ℕ} (F : JordanFrame J r) :
    ∑ i, ‖F.idem i‖ ^ 2 = ‖(1 : J)‖ ^ 2 := by
  have h1 : (1 : J) = ∑ i, (1 : ℝ) • F.idem i := by simp [F.sum_eq_one]
  have hsq : ‖(1 : J)‖ ^ 2 = ⟪(1 : J), (1 : J)⟫_ℝ := (real_inner_self_eq_norm_sq (1 : J)).symm
  rw [hsq, h1, jordanFrame_inner_sum_sum]
  simp

private lemma sum_idem_eq_zero_iff_empty {r : ℕ} (F : JordanFrame J r) (s : Finset (Fin r)) :
    ∑ i ∈ s, F.idem i = 0 ↔ s = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun hs ↦ by rw [hs, Finset.sum_empty]⟩
  have hinner : ∑ i ∈ s, ‖F.idem i‖ ^ 2 = 0 := by
    calc ∑ i ∈ s, ‖F.idem i‖ ^ 2
        = ∑ i ∈ s, ⟪(1 : J), F.idem i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ norm_sq_of_isIdempotentElem (F.idem_isIdempotent i)
      _ = ⟪(1 : J), ∑ i ∈ s, F.idem i⟫_ℝ := (inner_sum s F.idem (1 : J)).symm
      _ = 0 := by rw [h0, inner_zero_right]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖F.idem j‖).mp hinner i hi
  exact F.idem_ne_zero i (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))

variable [FiniteDimensional ℝ J]

/-- On any finite-dimensional Euclidean Jordan algebra `J`, there exists a uniform positive constant
`μ > 0` such that `μ ≤ ‖c‖ ^ 2` for every nonzero idempotent `c : J`. -/
theorem exists_pos_forall_norm_sq_ge_of_isIdempotentElem :
    ∃ μ > 0, ∀ c : J, IsIdempotentElem c → c ≠ 0 → μ ≤ ‖c‖ ^ 2 := by
  let toCLM : (J →ₗ[ℝ] J) →ₗ[ℝ] (J →L[ℝ] J) := LinearMap.toContinuousLinearMap.toLinearMap
  let B : J →L[ℝ] (J →L[ℝ] J) := LinearMap.toContinuousLinearMap (toCLM.comp (mulLeftLinearMap J))
  let M : ℝ := max ‖B‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(M⁻¹) ^ 2, sq_pos_of_pos (inv_pos.mpr hM_pos), fun c hc hc0 ↦ ?_⟩
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hmul : ‖c‖ ≤ M * ‖c‖ * ‖c‖ := by
    calc ‖c‖ = ‖c * c‖ := by rw [hc.eq]
      _ = ‖B c c‖ := rfl
      _ ≤ ‖B‖ * ‖c‖ * ‖c‖ := ContinuousLinearMap.le_opNorm₂ B c c
      _ ≤ M * ‖c‖ * ‖c‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg c)) (norm_nonneg c)
  have h1 : 1 ≤ M * ‖c‖ := by nlinarith
  have hinv : M⁻¹ ≤ ‖c‖ := (inv_le_iff_one_le_mul₀' hM_pos).mpr h1
  exact sq_le_sq' (by linarith [inv_pos.mpr hM_pos]) hinv

private lemma fold_max_le_iff {ι : Type*} (s : Finset ι) (b B : ℝ) (u : ι → ℝ) :
    Finset.fold max b u s ≤ B ↔ b ≤ B ∧ ∀ i ∈ s, u i ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

private lemma fold_max_mul_nonneg {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (u : ι → ℝ) :
    Finset.fold max 0 (fun i ↦ a * u i) s = a * Finset.fold max 0 u s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.fold_insert hj, Finset.fold_insert hj, ih, ← mul_max_of_nonneg _ _ ha]

/-- The **spectral radius** (maximum absolute eigenvalue) of `x : J` in a finite-dimensional
Euclidean Jordan algebra, defined without assuming `IsCanonicalTraceInner J`. -/
noncomputable def maxAbsSpectralVal (x : J) : ℝ :=
  Finset.fold max 0
    (fun i ↦ |(exists_jordanFrame_spectral_decomp x).choose_spec.choose_spec.choose i|)
    Finset.univ

/-- Definitional unfolding of `CommJordan.maxAbsSpectralVal`. -/
theorem maxAbsSpectralVal_def (x : J) :
    maxAbsSpectralVal x =
      Finset.fold max 0
        (fun i ↦ |(exists_jordanFrame_spectral_decomp x).choose_spec.choose_spec.choose i|)
        Finset.univ := rfl

/-- **Frame independence of `maxAbsSpectralVal`**: in every spectral Jordan-frame decomposition
`x = ∑ i, α i • F.idem i`, `maxAbsSpectralVal x` equals `Finset.fold max 0 (fun i ↦ |α i|) univ`. -/
theorem maxAbsSpectralVal_eq_fold_of_jordanFrame {x : J} {r : ℕ} (F : JordanFrame J r)
    (α : Fin r → ℝ) (hx : x = ∑ i, α i • F.idem i) :
    maxAbsSpectralVal x = Finset.fold max 0 (fun i ↦ |α i|) Finset.univ := by
  classical
  let d := exists_jordanFrame_spectral_decomp x
  let r₀ := d.choose
  let F₀ := d.choose_spec.choose
  let α₀ := d.choose_spec.choose_spec.choose
  have hx₀ : ∑ i, α₀ i • F₀.idem i = x := d.choose_spec.choose_spec.choose_spec
  have hrange : ∀ t : ℝ, (∃ i : Fin r₀, α₀ i = t) ↔ (∃ j : Fin r, α j = t) := fun t ↦ by
    have hsum := spectral_idempotent_sum_eq
      F₀.idem_isIdempotent F₀.orthogonal F₀.sum_eq_one hx₀
      F.idem_isIdempotent F.orthogonal F.sum_eq_one hx.symm t
    have hempty : ((Finset.univ.filter fun i : Fin r₀ ↦ α₀ i = t) = ∅) ↔
        ((Finset.univ.filter fun j : Fin r ↦ α j = t) = ∅) := by
      rw [← sum_idem_eq_zero_iff_empty F₀, hsum, sum_idem_eq_zero_iff_empty F]
    simp only [Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left] at hempty
    have hnot := not_congr hempty
    push Not at hnot
    exact hnot
  change Finset.fold max 0 (fun i ↦ |α₀ i|) Finset.univ =
    Finset.fold max 0 (fun j ↦ |α j|) Finset.univ
  have hiff : ∀ B : ℝ,
      Finset.fold max 0 (fun i ↦ |α₀ i|) Finset.univ ≤ B ↔
        Finset.fold max 0 (fun j ↦ |α j|) Finset.univ ≤ B := fun B ↦ by
    rw [fold_max_le_iff, fold_max_le_iff]
    refine and_congr_right fun _ ↦ ⟨fun h j _ ↦ ?_, fun h i _ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (hrange (α j)).mpr ⟨j, rfl⟩
      exact hi ▸ h i (Finset.mem_univ i)
    · obtain ⟨j, hj⟩ := (hrange (α₀ i)).mp ⟨i, rfl⟩
      exact hj ▸ h j (Finset.mem_univ j)
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- `maxAbsSpectralVal x` is nonnegative for every `x : J`. -/
theorem maxAbsSpectralVal_nonneg (x : J) : 0 ≤ maxAbsSpectralVal x := by
  rw [maxAbsSpectralVal_def]
  exact ((fold_max_le_iff _ _ _ _).mp le_rfl).1

/-- Every eigenvalue in any Jordan-frame decomposition `x = ∑ i, α i • F.idem i` satisfies
`|α i| ≤ maxAbsSpectralVal x`. -/
theorem abs_le_maxAbsSpectralVal_of_jordanFrame {x : J} {r : ℕ} (F : JordanFrame J r)
    (α : Fin r → ℝ) (hx : x = ∑ i, α i • F.idem i) (i : Fin r) :
    |α i| ≤ maxAbsSpectralVal x := by
  have heq := maxAbsSpectralVal_eq_fold_of_jordanFrame F α hx
  exact ((fold_max_le_iff _ _ _ _).mp heq.symm.le).2 i (Finset.mem_univ i)

/-- `maxAbsSpectralVal 0 = 0`. -/
@[simp]
theorem maxAbsSpectralVal_zero : maxAbsSpectralVal (0 : J) = 0 := by
  obtain ⟨r, ⟨F⟩⟩ := exists_jordanFrame (J := J)
  rw [maxAbsSpectralVal_eq_fold_of_jordanFrame F (fun _ ↦ 0) (by simp)]
  exact le_antisymm ((fold_max_le_iff _ _ _ _).mpr ⟨le_rfl, fun _ _ ↦ by simp⟩)
    ((fold_max_le_iff _ _ _ _).mp le_rfl).1

/-- `maxAbsSpectralVal x = 0` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem maxAbsSpectralVal_eq_zero_iff {x : J} : maxAbsSpectralVal x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ maxAbsSpectralVal_zero⟩
  obtain ⟨r, F, α, hx⟩ := exists_jordanFrame_spectral_decomp x
  have hfold := (maxAbsSpectralVal_eq_fold_of_jordanFrame F α hx.symm).symm.trans h0
  have hα : ∀ i, |α i| ≤ 0 := fun i ↦
    ((fold_max_le_iff _ _ _ _).mp hfold.le).2 i (Finset.mem_univ i)
  rw [← hx]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [abs_nonpos_iff.mp (hα i), zero_smul]

/-- Absolute homogeneity of `maxAbsSpectralVal`:
`maxAbsSpectralVal (c • x) = |c| * maxAbsSpectralVal x`. -/
theorem maxAbsSpectralVal_smul (c : ℝ) (x : J) :
    maxAbsSpectralVal (c • x) = |c| * maxAbsSpectralVal x := by
  obtain ⟨r, F, α, hx⟩ := exists_jordanFrame_spectral_decomp x
  have hcx : c • x = ∑ i, (c * α i) • F.idem i := by
    rw [← hx, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c (α i) (F.idem i)).symm
  rw [maxAbsSpectralVal_eq_fold_of_jordanFrame F (fun i ↦ c * α i) hcx,
    maxAbsSpectralVal_eq_fold_of_jordanFrame F α hx.symm]
  simp_rw [abs_mul]
  exact fold_max_mul_nonneg Finset.univ (abs_nonneg c) (fun i ↦ |α i|)

/-- `maxAbsSpectralVal` is invariant under negation. -/
@[simp]
theorem maxAbsSpectralVal_neg (x : J) : maxAbsSpectralVal (-x) = maxAbsSpectralVal x := by
  rw [← neg_one_smul ℝ x, maxAbsSpectralVal_smul, abs_neg, abs_one, one_mul]

/-- Linear norm bound on `maxAbsSpectralVal`: on any finite-dimensional Euclidean Jordan algebra
`J`, there exists `C > 0` such that `maxAbsSpectralVal x ≤ C * ‖x‖` for all `x : J`. -/
theorem exists_pos_forall_maxAbsSpectralVal_le_mul_norm :
    ∃ C > 0, ∀ x : J, maxAbsSpectralVal x ≤ C * ‖x‖ := by
  obtain ⟨μ, hμ, hnorm_idem⟩ := exists_pos_forall_norm_sq_ge_of_isIdempotentElem (J := J)
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  refine ⟨(Real.sqrt μ)⁻¹, inv_pos.mpr hsqrt_pos, fun x ↦ ?_⟩
  obtain ⟨r, F, α, hx⟩ := exists_jordanFrame_spectral_decomp x
  rw [maxAbsSpectralVal_eq_fold_of_jordanFrame F α hx.symm, fold_max_le_iff]
  refine ⟨by positivity, fun i _ ↦ ?_⟩
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j, α j * α j * ‖F.idem j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hx, jordanFrame_inner_sum_sum]
  have hi_le : (|α i| * Real.sqrt μ) ^ 2 ≤ ‖x‖ ^ 2 := by
    calc (|α i| * Real.sqrt μ) ^ 2
        = α i * α i * μ := by rw [mul_pow, sq_abs, Real.sq_sqrt hμ.le, sq]
      _ ≤ α i * α i * ‖F.idem i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (hnorm_idem _ (F.idem_isIdempotent i) (F.idem_ne_zero i))
            (mul_self_nonneg (α i))
      _ ≤ ∑ j, α j * α j * ‖F.idem j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ α j * α j * ‖F.idem j‖ ^ 2)
            (fun j _ ↦ mul_nonneg (mul_self_nonneg (α j)) (sq_nonneg _))
            (Finset.mem_univ i)
      _ = ‖x‖ ^ 2 := hnorm_sq.symm
  have habs_mul : |α i| * Real.sqrt μ ≤ ‖x‖ := by
    nlinarith [norm_nonneg x, mul_nonneg (abs_nonneg (α i)) hsqrt_pos.le]
  calc |α i| = (Real.sqrt μ)⁻¹ * (|α i| * Real.sqrt μ) := by
        rw [mul_comm (|α i|), inv_mul_cancel_left₀ (ne_of_gt hsqrt_pos)]
    _ ≤ (Real.sqrt μ)⁻¹ * ‖x‖ :=
        mul_le_mul_of_nonneg_left habs_mul (inv_nonneg.mpr hsqrt_pos.le)

/-- Under `IsCanonicalTraceInner J`, `maxAbsSpectralVal x` equals the maximum absolute entry of
the ordered eigenvalue vector `eigvals x`. -/
theorem maxAbsSpectralVal_eq_fold_eigvals [IsCanonicalTraceInner J] (x : J) :
    maxAbsSpectralVal x = Finset.fold max 0 (fun i ↦ |eigvals x i|) Finset.univ := by
  let F := (frames_nonempty x).choose
  have hF : F ∈ frames x := (frames_nonempty x).choose_spec
  have hx : x = ∑ i, eigvals x i • F.idem i := by
    rw [eigvals_eq_diag_of_mem_frames hF, ← Diag_def]
    exact hF.1
  exact maxAbsSpectralVal_eq_fold_of_jordanFrame F (eigvals x) hx

/-- **Uniform negative-eigenvalue separation for compact sets disjoint from the symmetric cone**:
if `S ⊆ J` is compact and disjoint from `symmetricCone J`, there exists `α > 0` such that in every
spectral Jordan-frame decomposition `z = ∑ i, lam i • F.idem i` of any `z ∈ S`, at least one
eigenvalue satisfies `lam i ≤ -α`. -/
theorem exists_pos_neg_eigenvalue_of_isCompact_disjoint_symmetricCone {S : Set J}
    (hS : IsCompact S) (hdisj : ∀ z ∈ S, z ∉ symmetricCone J) :
    ∃ α > 0, ∀ z ∈ S, ∀ (r : ℕ) (F : JordanFrame J r) (lam : Fin r → ℝ),
      z = ∑ i, lam i • F.idem i → ∃ i, lam i ≤ -α := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨1, zero_lt_one, fun _ hz ↦ False.elim hz⟩
  · have hK_ne : (symmetricCone J : Set J).Nonempty := ⟨0, (symmetricCone J).zero_mem⟩
    obtain ⟨z₀, hz₀S, hz₀_min⟩ :=
      hS.exists_isMinOn hSne (Metric.continuous_infDist_pt (symmetricCone J : Set J)).continuousOn
    let δ := Metric.infDist z₀ (symmetricCone J : Set J)
    have hδ_pos : 0 < δ :=
      (isClosed_symmetricCone.notMem_iff_infDist_pos hK_ne).mp (hdisj z₀ hz₀S)
    have h1_ne : (1 : J) ≠ 0 := by
      intro h10
      have hz0 : z₀ = 0 := by rw [← one_mul z₀, h10, zero_mul]
      exact hdisj z₀ hz₀S (hz0 ▸ (symmetricCone J).zero_mem)
    have h1_pos : 0 < ‖(1 : J)‖ := norm_pos_iff.mpr h1_ne
    let α := δ / ‖(1 : J)‖
    refine ⟨α, div_pos hδ_pos h1_pos, fun z hzS r F lam hz ↦ ?_⟩
    by_contra hno
    push Not at hno
    let zPos : J := ∑ i, max (lam i) 0 • F.idem i
    have hzPos_mem : zPos ∈ symmetricCone J :=
      mem_symmetricCone_iff_exists_jordanFrame.mpr
        ⟨r, F, fun i ↦ max (lam i) 0, fun i ↦ le_max_right _ _, rfl⟩
    have hdist_ge : δ ≤ ‖z - zPos‖ := by
      calc δ ≤ Metric.infDist z (symmetricCone J : Set J) := hz₀_min hzS
        _ ≤ dist z zPos := Metric.infDist_le_dist_of_mem hzPos_mem
        _ = ‖z - zPos‖ := dist_eq_norm z zPos
    have hsub : z - zPos = ∑ i, min (lam i) 0 • F.idem i := by
      rw [hz, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
      congr 1
      rcases le_total (lam i) 0 with hi | hi
      · rw [max_eq_right hi, min_eq_left hi, sub_zero]
      · rw [max_eq_left hi, min_eq_right hi, sub_self]
    have hnorm_sq : ‖z - zPos‖ ^ 2 = ∑ i, min (lam i) 0 * min (lam i) 0 * ‖F.idem i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hsub, jordanFrame_inner_sum_sum]
    have hr_ne : (Finset.univ : Finset (Fin r)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum0 : ∑ i : Fin r, ‖F.idem i‖ ^ 2 = 0 := by rw [hempty, Finset.sum_empty]
      rw [sum_norm_sq_idem F] at hsum0
      linarith [sq_pos_of_pos h1_pos]
    have hlt : ‖z - zPos‖ ^ 2 < δ ^ 2 := by
      rw [hnorm_sq]
      calc ∑ i, min (lam i) 0 * min (lam i) 0 * ‖F.idem i‖ ^ 2
          < ∑ i, α ^ 2 * ‖F.idem i‖ ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty hr_ne fun i _ ↦ ?_
            have hm_gt : -α < min (lam i) 0 :=
              lt_min (hno i) (neg_lt_zero.mpr (div_pos hδ_pos h1_pos))
            have hm_le : min (lam i) 0 ≤ 0 := min_le_right _ _
            have hsq_lt : min (lam i) 0 * min (lam i) 0 < α ^ 2 := by nlinarith
            exact mul_lt_mul_of_pos_right hsq_lt
              (sq_pos_of_pos (norm_pos_iff.mpr (F.idem_ne_zero i)))
        _ = α ^ 2 * ∑ i, ‖F.idem i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = α ^ 2 * ‖(1 : J)‖ ^ 2 := by rw [sum_norm_sq_idem]
        _ = δ ^ 2 := by
            dsimp only [α]
            rw [div_pow, div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos h1_pos))]
    nlinarith [hδ_pos]

end SpectralRadiusAndSeparation

/-! ### 3. Concrete models: `DiagJordan r` and real symmetric matrices `SymmMatrix n` -/

namespace DiagJordan

/-- Membership in `symmetricCone (DiagJordan r)` is coordinatewise nonnegativity. -/
theorem mem_symmetricCone_iff {r : ℕ} {x : DiagJordan r} :
    x ∈ symmetricCone (DiagJordan r) ↔ ∀ i, 0 ≤ x.toLp.ofLp i := by
  rw [CommJordan.mem_symmetricCone_iff]
  constructor
  · rintro ⟨u, rfl⟩ i
    rw [mul_toLp_apply]
    exact mul_self_nonneg (u.toLp.ofLp i)
  · intro hx
    refine ⟨⟨WithLp.toLp 2 fun i ↦ Real.sqrt (x.toLp.ofLp i)⟩, ?_⟩
    exact DiagJordan.ext (by ext i; rw [mul_toLp_apply]; exact Real.mul_self_sqrt (hx i))

/-- On `DiagJordan r`, `maxAbsSpectralVal x` is the maximum absolute coordinate of `x`. -/
theorem maxAbsSpectralVal_eq {r : ℕ} (x : DiagJordan r) :
    maxAbsSpectralVal x = Finset.fold max 0 (fun i ↦ |x.toLp.ofLp i|) Finset.univ := by
  have hx : x = ∑ i : Fin r, x.toLp.ofLp i • (stdFrame r).idem i := DiagJordan.ext (by
    ext k
    have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → DiagJordan r),
        (∑ i ∈ s, f i).toLp.ofLp k = ∑ i ∈ s, (f i).toLp.ofLp k := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_toLp, PiLp.add_apply, ih]
    rw [hsum, Finset.sum_eq_single k]
    · change x.toLp.ofLp k = (x.toLp.ofLp k • basisIdem k).toLp.ofLp k
      simp [basisIdem_apply]
    · intro i _ hik
      change (x.toLp.ofLp i • basisIdem i).toLp.ofLp k = 0
      simp [basisIdem_apply, Ne.symm hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim)
  exact maxAbsSpectralVal_eq_fold_of_jordanFrame (stdFrame r) x.toLp.ofLp hx

end DiagJordan

/-- The Euclidean Jordan algebra of real `n × n` symmetric matrices, equipped with the
symmetrized Jordan product `A * B = (1 / 2) • (A B + B A)` and trace inner product
`⟪A, B⟫_ℝ = (A B).trace`. -/
@[ext]
structure SymmMatrix (n : Type*) where
  /-- Underlying `n × n` real matrix. -/
  val : Matrix n n ℝ
  /-- Matrix symmetry witness `valᵀ = val`. -/
  isSymm : val.IsSymm

namespace SymmMatrix

section AlgebraicBasic

variable {n : Type*}

/-- Zero symmetric matrix. -/
instance instZero : Zero (SymmMatrix n) := ⟨⟨0, Matrix.isSymm_zero⟩⟩

/-- Entrywise addition of symmetric matrices. -/
instance instAdd : Add (SymmMatrix n) := ⟨fun A B ↦ ⟨A.val + B.val, A.isSymm.add B.isSymm⟩⟩

/-- Entrywise negation of symmetric matrices. -/
instance instNeg : Neg (SymmMatrix n) := ⟨fun A ↦ ⟨-A.val, A.isSymm.neg⟩⟩

/-- Entrywise subtraction of symmetric matrices. -/
instance instSub : Sub (SymmMatrix n) := ⟨fun A B ↦ ⟨A.val - B.val, A.isSymm.sub B.isSymm⟩⟩

/-- Natural scalar multiplication on `SymmMatrix n`. -/
instance instSMulNat : SMul ℕ (SymmMatrix n) := ⟨fun k A ↦ ⟨k • A.val, A.isSymm.smul k⟩⟩

/-- Integer scalar multiplication on `SymmMatrix n`. -/
instance instSMulInt : SMul ℤ (SymmMatrix n) := ⟨fun k A ↦ ⟨k • A.val, A.isSymm.smul k⟩⟩

/-- Real scalar multiplication on `SymmMatrix n`. -/
instance instSMulReal : SMul ℝ (SymmMatrix n) := ⟨fun c A ↦ ⟨c • A.val, A.isSymm.smul c⟩⟩

@[simp, grind =] theorem zero_val : (0 : SymmMatrix n).val = 0 := rfl

@[simp, grind =] theorem add_val (A B : SymmMatrix n) : (A + B).val = A.val + B.val := rfl

@[simp, grind =] theorem neg_val (A : SymmMatrix n) : (-A).val = -A.val := rfl

@[simp, grind =] theorem sub_val (A B : SymmMatrix n) : (A - B).val = A.val - B.val := rfl

@[simp, grind =] theorem smul_val (c : ℝ) (A : SymmMatrix n) : (c • A).val = c • A.val := rfl

/-- Additive commutative group structure on `SymmMatrix n`. -/
instance instAddCommGroup : AddCommGroup (SymmMatrix n) where
  add_assoc A B C := SymmMatrix.ext (add_assoc A.val B.val C.val)
  zero_add A := SymmMatrix.ext (zero_add A.val)
  add_zero A := SymmMatrix.ext (add_zero A.val)
  nsmul := (· • ·)
  nsmul_zero A := SymmMatrix.ext (zero_nsmul A.val)
  nsmul_succ k A := SymmMatrix.ext (succ_nsmul A.val k)
  zsmul := (· • ·)
  zsmul_zero' A := SymmMatrix.ext (zero_zsmul A.val)
  zsmul_succ' k A := SymmMatrix.ext (SubNegMonoid.zsmul_succ' k A.val)
  zsmul_neg' k A := SymmMatrix.ext (SubNegMonoid.zsmul_neg' k A.val)
  neg_add_cancel A := SymmMatrix.ext (neg_add_cancel A.val)
  sub_eq_add_neg A B := SymmMatrix.ext (sub_eq_add_neg A.val B.val)
  add_comm A B := SymmMatrix.ext (add_comm A.val B.val)

/-- Real vector space structure on `SymmMatrix n`. -/
instance instModuleReal : Module ℝ (SymmMatrix n) where
  one_smul A := SymmMatrix.ext (one_smul ℝ A.val)
  mul_smul a b A := SymmMatrix.ext (mul_smul a b A.val)
  smul_zero a := SymmMatrix.ext (smul_zero a)
  smul_add a A B := SymmMatrix.ext (smul_add a A.val B.val)
  add_smul a b A := SymmMatrix.ext (add_smul a b A.val)
  zero_smul A := SymmMatrix.ext (zero_smul ℝ A.val)

/-- Multiplicative identity matrix in `SymmMatrix n` (defined without `[DecidableEq n]`). -/
noncomputable instance instOne : One (SymmMatrix n) where
  one :=
    ⟨Matrix.of fun i j ↦ @ite ℝ (i = j) (Classical.propDecidable (i = j)) 1 0,
     Matrix.IsSymm.ext fun i j ↦ by
       simp only [Matrix.of_apply]
       by_cases hij : i = j <;> simp [hij, eq_comm]⟩

@[simp, grind =]
theorem one_val [DecidableEq n] : (1 : SymmMatrix n).val = 1 := by
  ext i j
  change (@ite ℝ (i = j) (Classical.propDecidable (i = j)) 1 0) = (1 : Matrix n n ℝ) i j
  simp only [Matrix.one_apply]
  split_ifs <;> rfl

/-- `SymmMatrix n` is finite-dimensional over `ℝ` whenever `[Finite n]`. -/
instance instFiniteDimensional [Finite n] : FiniteDimensional ℝ (SymmMatrix n) :=
  let ι : SymmMatrix n →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := SymmMatrix.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  FiniteDimensional.of_injective ι fun _ _ h ↦ SymmMatrix.ext h

end AlgebraicBasic

section EuclideanJordanStructure

variable {n : Type*} [Fintype n]

/-- Symmetrized Jordan product `A * B = (1 / 2) • (A B + B A)` on `SymmMatrix n`. -/
noncomputable instance instMul : Mul (SymmMatrix n) where
  mul A B :=
    ⟨(1 / 2 : ℝ) • (A.val * B.val + B.val * A.val), by
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, A.isSymm.eq, B.isSymm.eq, add_comm]⟩

@[simp, grind =]
theorem mul_val (A B : SymmMatrix n) :
    (A * B).val = (1 / 2 : ℝ) • (A.val * B.val + B.val * A.val) := rfl

/-- The Jordan square of a symmetric matrix coincides with its associative matrix square. -/
theorem mul_self_val (A : SymmMatrix n) : (A * A).val = A.val * A.val := by
  rw [mul_val, ← two_smul ℝ (A.val * A.val), smul_smul]
  norm_num

/-- Nonassociative commutative ring structure on `SymmMatrix n`. -/
noncomputable instance instNonAssocCommRing : NonAssocCommRing (SymmMatrix n) where
  __ := instAddCommGroup
  mul := (· * ·)
  left_distrib A B C := SymmMatrix.ext (by
    simp only [mul_val, add_val, mul_add, add_mul, smul_add]; abel)
  right_distrib A B C := SymmMatrix.ext (by
    simp only [mul_val, add_val, mul_add, add_mul, smul_add]; abel)
  zero_mul A := SymmMatrix.ext (by simp [mul_val])
  mul_zero A := SymmMatrix.ext (by simp [mul_val])
  one := 1
  one_mul A := SymmMatrix.ext (by
    classical rw [mul_val, one_val, one_mul, mul_one, ← two_smul ℝ A.val, smul_smul]; norm_num)
  mul_one A := SymmMatrix.ext (by
    classical rw [mul_val, one_val, one_mul, mul_one, ← two_smul ℝ A.val, smul_smul]; norm_num)
  mul_comm A B := SymmMatrix.ext (by rw [mul_val, mul_val, add_comm])
  natCast k := k • (1 : SymmMatrix n)
  natCast_zero := zero_nsmul (1 : SymmMatrix n)
  natCast_succ k := succ_nsmul (1 : SymmMatrix n) k
  intCast k := k • (1 : SymmMatrix n)
  intCast_ofNat k := natCast_zsmul (1 : SymmMatrix n) k
  intCast_negSucc k := negSucc_zsmul (1 : SymmMatrix n) k

/-- Trace inner product `⟪A, B⟫_ℝ = (A.val * B.val).trace` on `SymmMatrix n`. -/
instance instInner : Inner ℝ (SymmMatrix n) := ⟨fun A B ↦ (A.val * B.val).trace⟩

@[simp, grind =]
theorem inner_eq (A B : SymmMatrix n) : ⟪A, B⟫_ℝ = (A.val * B.val).trace := rfl

private lemma trace_mul_self_eq_sum_sq (A : SymmMatrix n) :
    (A.val * A.val).trace = ∑ i, ∑ j, A.val i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [A.isSymm.apply i j, sq]

/-- `InnerProductSpace.Core` witnessing positive definiteness of `(A * B).trace` on `SymmMatrix n`.
-/
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core ℝ (SymmMatrix n) where
  inner A B := ⟪A, B⟫_ℝ
  conj_inner_symm A B := by
    simp only [inner_eq, starRingEnd_apply, star_trivial]
    exact Matrix.trace_mul_comm B.val A.val
  re_inner_nonneg A := by
    simp only [inner_eq, RCLike.re_to_real, trace_mul_self_eq_sum_sq]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A.val i j)
  definite A h0 := by
    rw [inner_eq, trace_mul_self_eq_sum_sq] at h0
    refine SymmMatrix.ext (Matrix.ext fun i j ↦ ?_)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (A.val a b)).mp h0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (A.val i b)).mp hi
      j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  add_left A B C := by simp only [inner_eq, add_val, add_mul, Matrix.trace_add]
  smul_left A B r := by
    simp only [inner_eq, smul_val, Matrix.smul_mul, Matrix.trace_smul, starRingEnd_apply,
      star_trivial, smul_eq_mul]

/-- Frobenius-norm `NormedAddCommGroup` structure on `SymmMatrix n` induced by `(A * B).trace`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SymmMatrix n) :=
  (innerProductCore (n := n)).toNormedAddCommGroup

/-- Real inner product space structure on `SymmMatrix n` with `⟪A, B⟫_ℝ = (A.val * B.val).trace`.
-/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (SymmMatrix n) :=
  InnerProductSpace.ofCore (innerProductCore (n := n)).toCore

/-- Scalar multiplication commutes with symmetrized multiplication on `SymmMatrix n`. -/
instance instSMulCommClass : SMulCommClass ℝ (SymmMatrix n) (SymmMatrix n) where
  smul_comm c A B := SymmMatrix.ext (by
    change c • (A * B).val = (A * (c • B)).val
    simp only [mul_val, smul_val, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_comm c])

/-- Scalar tower compatibility on `SymmMatrix n`. -/
instance instIsScalarTower : IsScalarTower ℝ (SymmMatrix n) (SymmMatrix n) where
  smul_assoc c A B := SymmMatrix.ext (by
    change ((c • A) * B).val = c • (A * B).val
    simp only [mul_val, smul_val, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_comm c])

/-- `SymmMatrix n` satisfies the commutative Jordan identity
`(A * B) * (A * A) = A * (B * (A * A))`. -/
instance instIsCommJordan : IsCommJordan (SymmMatrix n) where
  lmul_comm_rmul_rmul A B := SymmMatrix.ext (by
    simp only [mul_val, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, smul_add, smul_smul,
      mul_assoc]
    abel)

/-- `SymmMatrix n` is a Euclidean Jordan algebra over `ℝ`. -/
noncomputable instance instEuclideanJordanAlgebra : EuclideanJordanAlgebra (SymmMatrix n) where
  dist_eq := NormedAddCommGroup.dist_eq
  smul_zero := smul_zero
  smul_add := smul_add
  add_smul := add_smul
  zero_smul := _root_.zero_smul ℝ
  norm_smul_le := norm_smul_le
  norm_sq_eq_re_inner := InnerProductSpace.norm_sq_eq_re_inner
  conj_inner_symm := InnerProductSpace.conj_inner_symm
  add_left := InnerProductSpace.add_left
  smul_left := InnerProductSpace.smul_left
  inner_mul_left A B C := by
    simp only [inner_eq, mul_val, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    have h1 : (A.val * B.val * C.val).trace = (A.val * (B.val * C.val)).trace := by rw [mul_assoc]
    have h2 : (B.val * A.val * C.val).trace = (A.val * (C.val * B.val)).trace := by
      rw [mul_assoc B.val A.val C.val, Matrix.trace_mul_comm B.val (A.val * C.val), mul_assoc]
    rw [h1, h2]

/-- **Symmetric cone of real symmetric matrices**: `A ∈ symmetricCone (SymmMatrix n)` holds if and
only if the underlying matrix `A.1` is positive semidefinite (`A.1.PosSemidef`). -/
theorem mem_symmetricCone_iff {A : SymmMatrix n} :
    A ∈ symmetricCone (SymmMatrix n) ↔ A.val.PosSemidef := by
  rw [CommJordan.mem_symmetricCone_iff]
  constructor
  · rintro ⟨U, rfl⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; exact (U * U).isSymm
    · change 0 ≤ star x ⬝ᵥ ((U * U).val *ᵥ x)
      rw [mul_self_val, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, U.isSymm.eq, star_trivial]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((U.val *ᵥ x) i)
  · intro hA
    classical
    let u := hA.1.eigenvectorUnitary
    let Q : Matrix n n ℝ := (u : Matrix n n ℝ)
    let d : n → ℝ := hA.1.eigenvalues
    let r : n → ℝ := fun i ↦ Real.sqrt (d i)
    let S : Matrix n n ℝ := Q * Matrix.diagonal r * star Q
    have hS_symm : S.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.star_eq_conjTranspose]
      dsimp only [S]
      rw [star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose (Matrix.diagonal r),
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose, mul_assoc]
    refine ⟨⟨S, hS_symm⟩, SymmMatrix.ext ?_⟩
    rw [mul_self_val]
    have hQ : star Q * Q = 1 := Unitary.coe_star_mul_self u
    have hspec : A.val = Q * Matrix.diagonal d * star Q := by
      have hs := hA.1.spectral_theorem
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using hs
    have hrr : (fun i ↦ r i * r i) = d :=
      funext fun i ↦ Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    calc S * S
        = Q * (Matrix.diagonal r * (star Q * Q) * Matrix.diagonal r) * star Q := by
          dsimp only [S]; simp only [mul_assoc]
      _ = Q * (Matrix.diagonal r * Matrix.diagonal r) * star Q := by rw [hQ, mul_one]
      _ = Q * Matrix.diagonal d * star Q := by rw [Matrix.diagonal_mul_diagonal, hrr]
      _ = A.val := hspec.symm

/-- Positive cone witness on `SymmMatrix (Fin 2)`: the `2 × 2` identity matrix lies in
`symmetricCone (SymmMatrix (Fin 2))`. -/
theorem one_fin2_mem_symmetricCone :
    (1 : SymmMatrix (Fin 2)) ∈ symmetricCone (SymmMatrix (Fin 2)) :=
  one_mem_symmetricCone

/-- Negative cone separation witness on `SymmMatrix (Fin 2)`: the indefinite diagonal matrix
`diag(1, -1)` does not belong to `symmetricCone (SymmMatrix (Fin 2))`. -/
theorem diagonal_one_neg_one_notMem_symmetricCone :
    (⟨Matrix.diagonal ![1, -1], Matrix.isSymm_diagonal ![1, -1]⟩ : SymmMatrix (Fin 2)) ∉
      symmetricCone (SymmMatrix (Fin 2)) := by
  rw [mem_symmetricCone_iff]
  intro h
  have h1 : 0 ≤ Matrix.diagonal (![1, -1] : Fin 2 → ℝ) 1 1 := h.diag_nonneg
  norm_num at h1

end EuclideanJordanStructure

end SymmMatrix

end CommJordan
