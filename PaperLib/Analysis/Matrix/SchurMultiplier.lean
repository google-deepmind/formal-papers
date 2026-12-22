module

public import PaperLib.Analysis.Matrix.HadamardProduct

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Schur Multiplier Norm and Compression Theory

For finite rectangular matrices $A \in M_{m \times n}(\mathbb{K})$ over `[RCLike 𝕜]`, this module
develops the Schur multiplier norm `Matrix.schurMultiplierNorm`: the operator norm of the
entrywise (Hadamard) multiplier map $B \mapsto A \odot B$ on $M_{m \times n}(\mathbb{K})$ equipped
with the Euclidean spectral operator norm `Matrix.Norms.L2Operator`.

We establish its universal characterizations, compactness attainment on the spectral unit ball,
norm axioms and Banach-algebra submultiplicativity under $\odot$, transposition and conjugate
transposition invariance, contraction monotonicity under arbitrary (not necessarily injective)
finite submatrix pullbacks `A.submatrix f g`, invariance under real-to-complex scalar extension
`A.map Complex.ofReal`, exact formulas for all-ones, identity, and rank-one outer-product
matrices, and strict `[Nontrivial]` separation witnesses against both the spectral norm and the
entrywise sup norm.

## Main declarations

- `Matrix.schurMultiplierNorm`, `Matrix.schurMultiplierNorm_def`,
  `Matrix.schurMultiplierNorm_nonneg`, `Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm`,
  `Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul`, `Matrix.schurMultiplierNorm_le_iff`,
  `Matrix.schurMultiplierNorm_le_iff_mul`,
  `Matrix.exists_l2_opNorm_le_one_hadamard_eq_schurMultiplierNorm`.
- `Matrix.norm_entry_le_schurMultiplierNorm`, `Matrix.schurMultiplierNorm_zero`,
  `Matrix.schurMultiplierNorm_eq_zero_iff`, `Matrix.schurMultiplierNorm_neg`,
  `Matrix.schurMultiplierNorm_smul`, `Matrix.schurMultiplierNorm_add_le`,
  `Matrix.abs_schurMultiplierNorm_sub_schurMultiplierNorm_le`,
  `Matrix.schurMultiplierNorm_transpose`, `Matrix.schurMultiplierNorm_conjTranspose`,
  `Matrix.schurMultiplierNorm_le_l2_opNorm`, `Matrix.schurMultiplierNorm_hadamard_le`.
- `Matrix.schurMultiplierNorm_submatrix_le`, `Matrix.schurMultiplierNorm_map_ofReal`.
- `Matrix.schurMultiplierNorm_of_const_one`, `Matrix.schurMultiplierNorm_one`,
  `Matrix.schurMultiplierNorm_vecMulVec`, `Matrix.schurMultiplierNorm_vecMulVec_le`.
- `Matrix.schurMultiplierNorm_one_fin_two`,
  `Matrix.schurMultiplierNorm_of_const_one_lt_l2_opNorm`,
  `Matrix.one_lt_schurMultiplierNorm_lowerTriangular_fin_two`.

## References

* Marcel K. Goh, Hamed Hatami, *Block complexity and idempotent Schur multipliers*,
  arXiv:2506.21752 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator InnerProductSpace Kronecker

namespace Matrix

noncomputable section

/-! ### Helper Lemmas -/

section Helpers

private lemma l2_opNorm_le_of_forall {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : EuclideanSpace 𝕜 n, ‖A.toEuclideanLin y‖ ≤ c * ‖y‖) : ‖A‖ ≤ c :=
  l2_opNorm_def A ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

private lemma norm_toEuclideanLin_le_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := A.l2_opNorm_mulVec y

private lemma l2_opNorm_transpose_local {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) : ‖Aᵀ‖ = ‖A‖ := by
  have hmap (M : Matrix m n 𝕜) : ‖M.map star‖ ≤ ‖M‖ := by
    refine l2_opNorm_le_of_forall (norm_nonneg M) fun y ↦ ?_
    let ybar : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun j ↦ star (y.ofLp j))
    have hybar : ‖ybar‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [EuclideanSpace.norm_sq_eq, ybar]
    have hact : ‖(M.map star).toEuclideanLin y‖ = ‖M.toEuclideanLin ybar‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ((M.map star).toEuclideanLin y).ofLp i =
          star ((M.toEuclideanLin ybar).ofLp i) := by
        simp only [toLpLin_apply, mulVec, dotProduct, map_apply, ybar, WithLp.ofLp_toLp, star_sum,
          star_mul, star_star]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcoord, norm_star]
    calc
      ‖(M.map star).toEuclideanLin y‖ = ‖M.toEuclideanLin ybar‖ := hact
      _ ≤ ‖M‖ * ‖ybar‖ := norm_toEuclideanLin_le_l2_opNorm M ybar
      _ = ‖M‖ * ‖y‖ := by rw [hybar]
  have hmap_eq : ‖A.map star‖ = ‖A‖ := le_antisymm (hmap A) (by
    have h2 : (A.map star).map star = A := by ext i j; simp
    simpa only [h2] using hmap (A.map star))
  have htr : Aᵀ = (A.map star)ᴴ := by ext i j; simp
  rw [htr, l2_opNorm_conjTranspose, hmap_eq]

end Helpers

/-! ### Definition, Universal Characterizations, and Attainment -/

section Basic

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The Schur multiplier norm of a finite matrix `A : Matrix m n 𝕜`, defined as the supremum of
`‖A ⊙ B‖` over contractions `B : Matrix m n 𝕜` with `‖B‖ ≤ 1` in `Matrix.Norms.L2Operator`. -/
def schurMultiplierNorm (A : Matrix m n 𝕜) : ℝ :=
  sSup { r : ℝ | ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ r = ‖A ⊙ B‖ }

/-- Definitional expansion of `Matrix.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_def (A : Matrix m n 𝕜) :
    A.schurMultiplierNorm = sSup { r : ℝ | ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ r = ‖A ⊙ B‖ } :=
  rfl

private lemma schurMultiplierSet_nonempty (A : Matrix m n 𝕜) :
    { r : ℝ | ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ r = ‖A ⊙ B‖ }.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

private lemma schurMultiplierSet_bddAbove (A : Matrix m n 𝕜) :
    BddAbove { r : ℝ | ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ r = ‖A ⊙ B‖ } :=
  ⟨‖A‖, by
    rintro _ ⟨B, hB, rfl⟩
    exact (l2_opNorm_hadamard_le A B).trans
      ((mul_le_mul_of_nonneg_left hB (norm_nonneg A)).trans_eq (mul_one _))⟩

/-- The Schur multiplier norm of any matrix is nonnegative. -/
theorem schurMultiplierNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.schurMultiplierNorm :=
  le_csSup (schurMultiplierSet_bddAbove A) ⟨0, by simp, by simp⟩

/-- Unit-ball form of the Schur multiplier bound: if `‖B‖ ≤ 1`, then
`‖A ⊙ B‖ ≤ A.schurMultiplierNorm`. -/
theorem l2_opNorm_hadamard_le_schurMultiplierNorm {A B : Matrix m n 𝕜} (hB : ‖B‖ ≤ 1) :
    ‖A ⊙ B‖ ≤ A.schurMultiplierNorm :=
  le_csSup (schurMultiplierSet_bddAbove A) ⟨B, hB, rfl⟩

/-- Homogeneity form of the Schur multiplier bound: `‖A ⊙ B‖ ≤ A.schurMultiplierNorm * ‖B‖` for
all `A, B : Matrix m n 𝕜`. -/
theorem l2_opNorm_hadamard_le_schurMultiplierNorm_mul (A B : Matrix m n 𝕜) :
    ‖A ⊙ B‖ ≤ A.schurMultiplierNorm * ‖B‖ := by
  by_cases hB : B = 0
  · simp [hB]
  · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
    let c : 𝕜 := ((‖B‖⁻¹ : ℝ) : 𝕜)
    have hcB : ‖c • B‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hB_pos),
        inv_mul_cancel₀ hB_pos.ne']
    have hle : ‖A ⊙ (c • B)‖ ≤ A.schurMultiplierNorm :=
      l2_opNorm_hadamard_le_schurMultiplierNorm hcB
    have hsmul : A ⊙ (c • B) = c • (A ⊙ B) := by ext i j; simp [mul_left_comm]
    rw [hsmul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hB_pos)] at hle
    exact ((inv_mul_le_iff₀ hB_pos).mp hle).trans_eq (mul_comm _ _)

/-- Universal unit-ball characterization of `Matrix.schurMultiplierNorm`:
`A.schurMultiplierNorm ≤ c` iff `‖A ⊙ B‖ ≤ c` for all `B` with `‖B‖ ≤ 1`. -/
theorem schurMultiplierNorm_le_iff (A : Matrix m n 𝕜) {c : ℝ} :
    A.schurMultiplierNorm ≤ c ↔ ∀ B : Matrix m n 𝕜, ‖B‖ ≤ 1 → ‖A ⊙ B‖ ≤ c := by
  refine ⟨fun h B hB ↦ (l2_opNorm_hadamard_le_schurMultiplierNorm hB).trans h, fun h ↦ ?_⟩
  refine csSup_le (schurMultiplierSet_nonempty A) ?_
  rintro _ ⟨B, hB, rfl⟩
  exact h B hB

/-- Universal multiplicative characterization of `Matrix.schurMultiplierNorm`: for `0 ≤ c`,
`A.schurMultiplierNorm ≤ c` iff `‖A ⊙ B‖ ≤ c * ‖B‖` for all `B : Matrix m n 𝕜`. -/
theorem schurMultiplierNorm_le_iff_mul (A : Matrix m n 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    A.schurMultiplierNorm ≤ c ↔ ∀ B : Matrix m n 𝕜, ‖A ⊙ B‖ ≤ c * ‖B‖ := by
  refine ⟨fun h B ↦ (l2_opNorm_hadamard_le_schurMultiplierNorm_mul A B).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg B)), fun h ↦ ?_⟩
  refine (schurMultiplierNorm_le_iff A).mpr fun B hB ↦ ?_
  exact (h B).trans ((mul_le_mul_of_nonneg_left hB hc).trans_eq (mul_one _))

/-- Compactness attainment: every matrix `A : Matrix m n 𝕜` admits a contraction `B` (`‖B‖ ≤ 1`)
attaining `‖A ⊙ B‖ = A.schurMultiplierNorm`. -/
theorem exists_l2_opNorm_le_one_hadamard_eq_schurMultiplierNorm (A : Matrix m n 𝕜) :
    ∃ B : Matrix m n 𝕜, ‖B‖ ≤ 1 ∧ ‖A ⊙ B‖ = A.schurMultiplierNorm := by
  let instNS : NormedSpace ℝ (Matrix m n 𝕜) :=
    { norm_smul_le := fun r B ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r B, norm_smul, RCLike.norm_ofReal,
          Real.norm_eq_abs] }
  let instFin : FiniteDimensional ℝ (Matrix m n 𝕜) := Module.Finite.trans 𝕜 (Matrix m n 𝕜)
  let instProp : ProperSpace (Matrix m n 𝕜) :=
    @FiniteDimensional.proper_real (Matrix m n 𝕜) inferInstance instNS instFin
  have hcomp : IsCompact (Metric.closedBall (0 : Matrix m n 𝕜) 1) :=
    @isCompact_closedBall _ _ instProp 0 1
  have hne : (Metric.closedBall (0 : Matrix m n 𝕜) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let f : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜 :=
    { toFun := fun B ↦ A ⊙ B
      map_add' := fun B₁ B₂ ↦ hadamard_add A B₁ B₂
      map_smul' := fun c B ↦ by ext i j; simp [mul_left_comm] }
  have hf_cont : Continuous fun B : Matrix m n 𝕜 ↦ ‖A ⊙ B‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional f)
  obtain ⟨B, hB_mem, hB_max⟩ := hcomp.exists_isMaxOn hne hf_cont.continuousOn
  have hB1 : ‖B‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hB_mem
  refine ⟨B, hB1, le_antisymm (l2_opNorm_hadamard_le_schurMultiplierNorm hB1) ?_⟩
  refine (schurMultiplierNorm_le_iff A).mpr fun B' hB' ↦ ?_
  exact hB_max (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB')

end Basic

/-! ### Norm Axioms, Adjoint Symmetries, and Hadamard Banach-Algebra Bound -/

section NormAlgebra

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Every entry of a matrix is bounded in norm by its Schur multiplier norm:
`‖A i j‖ ≤ A.schurMultiplierNorm`. -/
theorem norm_entry_le_schurMultiplierNorm (A : Matrix m n 𝕜) (i : m) (j : n) :
    ‖A i j‖ ≤ A.schurMultiplierNorm := by
  classical
  let E : Matrix m n 𝕜 := Matrix.single i j 1
  have hE : ‖E‖ ≤ 1 := by
    refine l2_opNorm_le_of_forall zero_le_one fun y ↦ ?_
    have hEy : ‖E.toEuclideanLin y‖ = ‖y.ofLp j‖ := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ r : m, ‖(E.toEuclideanLin y).ofLp r‖ ^ 2 = ‖y.ofLp j‖ ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp [E, toLpLin_apply, mulVec, dotProduct, single_apply]
        · intro r _ hri
          simp [E, toLpLin_apply, mulVec, dotProduct, hri.symm]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      rw [hsum, Real.sqrt_sq (norm_nonneg _)]
    calc
      ‖E.toEuclideanLin y‖ = ‖y.ofLp j‖ := hEy
      _ ≤ ‖y‖ := PiLp.norm_apply_le y j
      _ = 1 * ‖y‖ := (one_mul _).symm
  have hAE : (A ⊙ E) i j = A i j := by simp [E]
  calc
    ‖A i j‖ = ‖(A ⊙ E) i j‖ := by rw [hAE]
    _ ≤ ‖A ⊙ E‖ := norm_apply_le_l2_opNorm (A ⊙ E) i j
    _ ≤ A.schurMultiplierNorm := l2_opNorm_hadamard_le_schurMultiplierNorm hE

/-- The Schur multiplier norm of the zero matrix is `0`. -/
@[simp] theorem schurMultiplierNorm_zero : (0 : Matrix m n 𝕜).schurMultiplierNorm = 0 :=
  le_antisymm ((schurMultiplierNorm_le_iff _).mpr fun _ _ ↦ by simp)
    (schurMultiplierNorm_nonneg _)

/-- Definiteness of `Matrix.schurMultiplierNorm`: `A.schurMultiplierNorm = 0` iff `A = 0`. -/
@[simp] theorem schurMultiplierNorm_eq_zero_iff (A : Matrix m n 𝕜) :
    A.schurMultiplierNorm = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schurMultiplierNorm_zero⟩
  ext i j
  exact norm_le_zero_iff.mp (h ▸ norm_entry_le_schurMultiplierNorm A i j)

/-- Negation preserves the Schur multiplier norm. -/
@[simp] theorem schurMultiplierNorm_neg (A : Matrix m n 𝕜) :
    (-A).schurMultiplierNorm = A.schurMultiplierNorm := by
  have hneg (X Y : Matrix m n 𝕜) : (-X) ⊙ Y = -(X ⊙ Y) := by ext i j; simp
  refine le_antisymm
    ((schurMultiplierNorm_le_iff _).mpr fun B hB ↦ by
      rw [hneg, norm_neg]; exact l2_opNorm_hadamard_le_schurMultiplierNorm hB)
    ((schurMultiplierNorm_le_iff _).mpr fun B hB ↦ by
      simpa only [hneg, norm_neg] using l2_opNorm_hadamard_le_schurMultiplierNorm (A := -A) hB)

/-- Scalar homogeneity of the Schur multiplier norm over `[RCLike 𝕜]`. -/
@[simp] theorem schurMultiplierNorm_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    (c • A).schurMultiplierNorm = ‖c‖ * A.schurMultiplierNorm := by
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    rw [smul_hadamard, norm_smul]
    exact mul_le_mul_of_nonneg_left (l2_opNorm_hadamard_le_schurMultiplierNorm hB)
      (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
      rw [le_div_iff₀' hc_pos, ← norm_smul, ← smul_hadamard]
      exact l2_opNorm_hadamard_le_schurMultiplierNorm hB

/-- Triangle inequality for `Matrix.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_add_le (A B : Matrix m n 𝕜) :
    (A + B).schurMultiplierNorm ≤ A.schurMultiplierNorm + B.schurMultiplierNorm := by
  refine (schurMultiplierNorm_le_iff _).mpr fun C hC ↦ ?_
  rw [add_hadamard]
  exact (norm_add_le _ _).trans (add_le_add
    (l2_opNorm_hadamard_le_schurMultiplierNorm hC)
    (l2_opNorm_hadamard_le_schurMultiplierNorm hC))

/-- Reverse triangle inequality for `Matrix.schurMultiplierNorm`:
`|A.schurMultiplierNorm - B.schurMultiplierNorm| ≤ (A - B).schurMultiplierNorm`. -/
theorem abs_schurMultiplierNorm_sub_schurMultiplierNorm_le (A B : Matrix m n 𝕜) :
    |A.schurMultiplierNorm - B.schurMultiplierNorm| ≤ (A - B).schurMultiplierNorm := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := schurMultiplierNorm_add_le (A - B) B
    rw [sub_add_cancel] at h
    linarith
  · have h := schurMultiplierNorm_add_le (B - A) A
    rw [sub_add_cancel, show B - A = -(A - B) by abel, schurMultiplierNorm_neg] at h
    linarith

/-- Transposition preserves `Matrix.schurMultiplierNorm`. -/
@[simp] theorem schurMultiplierNorm_transpose [DecidableEq m] (A : Matrix m n 𝕜) :
    Aᵀ.schurMultiplierNorm = A.schurMultiplierNorm := by
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    rw [show Aᵀ ⊙ B = (A ⊙ Bᵀ)ᵀ by ext i j; rfl, l2_opNorm_transpose_local]
    exact l2_opNorm_hadamard_le_schurMultiplierNorm ((l2_opNorm_transpose_local B).symm ▸ hB)
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    rw [show A ⊙ B = (Aᵀ ⊙ Bᵀ)ᵀ by ext i j; rfl, l2_opNorm_transpose_local]
    exact l2_opNorm_hadamard_le_schurMultiplierNorm ((l2_opNorm_transpose_local B).symm ▸ hB)

/-- Conjugate transposition preserves `Matrix.schurMultiplierNorm`. -/
@[simp] theorem schurMultiplierNorm_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) :
    Aᴴ.schurMultiplierNorm = A.schurMultiplierNorm := by
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    rw [show Aᴴ ⊙ B = (A ⊙ Bᴴ)ᴴ by ext i j; simp, l2_opNorm_conjTranspose]
    exact l2_opNorm_hadamard_le_schurMultiplierNorm ((l2_opNorm_conjTranspose B).symm ▸ hB)
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    rw [show A ⊙ B = (Aᴴ ⊙ Bᴴ)ᴴ by ext i j; simp, l2_opNorm_conjTranspose]
    exact l2_opNorm_hadamard_le_schurMultiplierNorm ((l2_opNorm_conjTranspose B).symm ▸ hB)

/-- Comparison with the spectral operator norm: `A.schurMultiplierNorm ≤ ‖A‖`. -/
theorem schurMultiplierNorm_le_l2_opNorm (A : Matrix m n 𝕜) :
    A.schurMultiplierNorm ≤ ‖A‖ :=
  (schurMultiplierNorm_le_iff _).mpr fun B hB ↦
    (l2_opNorm_hadamard_le A B).trans
      ((mul_le_mul_of_nonneg_left hB (norm_nonneg A)).trans_eq (mul_one _))

/-- Submultiplicativity of `Matrix.schurMultiplierNorm` under the Hadamard product:
`(A ⊙ B).schurMultiplierNorm ≤ A.schurMultiplierNorm * B.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_hadamard_le (A B : Matrix m n 𝕜) :
    (A ⊙ B).schurMultiplierNorm ≤ A.schurMultiplierNorm * B.schurMultiplierNorm := by
  refine (schurMultiplierNorm_le_iff _).mpr fun C hC ↦ ?_
  rw [hadamard_assoc]
  exact (l2_opNorm_hadamard_le_schurMultiplierNorm_mul A (B ⊙ C)).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_hadamard_le_schurMultiplierNorm hC)
      A.schurMultiplierNorm_nonneg)

end NormAlgebra

/-! ### Submatrix Compression Monotonicity -/

section SubmatrixCompression

private noncomputable def fiberNormWeights {𝕜 m' m : Type*} [RCLike 𝕜] [Fintype m'] [DecidableEq m]
    (f : m' → m) (x : EuclideanSpace 𝕜 m') : EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 fun i ↦ (Real.sqrt (∑ i' : m', if f i' = i then ‖x.ofLp i'‖ ^ 2 else 0) : 𝕜)

private noncomputable def fiberNormMatrix {𝕜 m' m : Type*} [RCLike 𝕜] [Fintype m'] [DecidableEq m]
    (f : m' → m) (x : EuclideanSpace 𝕜 m') : Matrix m' m 𝕜 :=
  Matrix.of fun i' i ↦
    let α := Real.sqrt (∑ r : m', if f r = i then ‖x.ofLp r‖ ^ 2 else 0)
    if f i' = i ∧ α ≠ 0 then x.ofLp i' / (α : 𝕜) else 0

private lemma norm_fiberNormWeights_eq {𝕜 m' m : Type*} [RCLike 𝕜] [Fintype m'] [Fintype m]
    [DecidableEq m] (f : m' → m) (x : EuclideanSpace 𝕜 m') :
    ‖fiberNormWeights f x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsq (i : m) : ‖(fiberNormWeights f x).ofLp i‖ ^ 2 =
      ∑ i' : m', if f i' = i then ‖x.ofLp i'‖ ^ 2 else 0 := by
    simp only [fiberNormWeights, WithLp.ofLp_toLp, RCLike.norm_ofReal, abs_of_nonneg
      (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  calc
    ∑ i : m, ‖(fiberNormWeights f x).ofLp i‖ ^ 2
      = ∑ i : m, ∑ i' : m', if f i' = i then ‖x.ofLp i'‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ hsq i
    _ = ∑ i' : m', ∑ i : m, if f i' = i then ‖x.ofLp i'‖ ^ 2 else 0 := Finset.sum_comm
    _ = ∑ i' : m', ‖x.ofLp i'‖ ^ 2 :=
        Finset.sum_congr rfl fun i' _ ↦ by simp

private lemma l2_opNorm_fiberNormMatrix_le_one {𝕜 m' m : Type*} [RCLike 𝕜] [Fintype m']
    [Fintype m] [DecidableEq m] (f : m' → m) (x : EuclideanSpace 𝕜 m') :
    ‖fiberNormMatrix f x‖ ≤ 1 := by
  let U : Matrix m' m 𝕜 := fiberNormMatrix f x
  have hUU : Uᴴ * U = Matrix.diagonal fun i : m ↦
      if Real.sqrt (∑ r : m', if f r = i then ‖x.ofLp r‖ ^ 2 else 0) = 0 then (0 : 𝕜) else 1 := by
    ext a b
    rw [Matrix.mul_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      let α := Real.sqrt (∑ r : m', if f r = a then ‖x.ofLp r‖ ^ 2 else 0)
      by_cases hα : α = 0
      · simp [U, fiberNormMatrix, α, hα]
      · change _ = if α = 0 then 0 else 1
        simp only [hα, ↓reduceIte]
        have hsum_eq : ∑ r : m', (if f r = a then ‖x.ofLp r‖ ^ 2 else 0) = α ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)).symm
        have hterm (r : m') :
            Uᴴ a r * U r a =
              ((if f r = a then ‖x.ofLp r‖ ^ 2 else 0 : ℝ) : 𝕜) / ((α : 𝕜) ^ 2) := by
          simp only [conjTranspose_apply, U, fiberNormMatrix, of_apply]
          change (star (if f r = a ∧ α ≠ 0 then x.ofLp r / (α : 𝕜) else 0)) *
              (if f r = a ∧ α ≠ 0 then x.ofLp r / (α : 𝕜) else 0) = _
          simp only [hα, ne_eq, not_false_eq_true, and_true]
          split_ifs with hfa
          · rw [star_div₀, div_mul_div_comm, RCLike.star_def, RCLike.conj_ofReal,
              RCLike.conj_mul, ← RCLike.ofReal_pow, ← sq]
          · simp
        calc
          ∑ r : m', Uᴴ a r * U r a
            = (∑ r : m', ((if f r = a then ‖x.ofLp r‖ ^ 2 else 0 : ℝ) : 𝕜)) / ((α : 𝕜) ^ 2) := by
              simp_rw [hterm, ← Finset.sum_div]
          _ = (((∑ r : m', if f r = a then ‖x.ofLp r‖ ^ 2 else 0 : ℝ) : ℝ) : 𝕜) /
                ((α : 𝕜) ^ 2) := by
              rw [RCLike.ofReal_sum]
          _ = ((α ^ 2 : ℝ) : 𝕜) / ((α : 𝕜) ^ 2) := by rw [hsum_eq]
          _ = 1 := by
              rw [RCLike.ofReal_pow]
              exact div_self (pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hα))
    · rw [Matrix.diagonal_apply_ne _ hab]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [conjTranspose_apply, U, fiberNormMatrix, of_apply]
      split_ifs with ha hb
      · exact absurd (ha.1.symm.trans hb.1) hab
      · simp
      · simp
      · simp
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hUU, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    split_ifs <;> simp
  nlinarith [norm_nonneg U]

private lemma fiberNormWeights_mul_fiberNormMatrix_eq {𝕜 m' m : Type*} [RCLike 𝕜] [Fintype m']
    [Fintype m] [DecidableEq m] (f : m' → m) (x : EuclideanSpace 𝕜 m') (i' : m') :
    ∑ i : m, (fiberNormWeights f x).ofLp i * fiberNormMatrix f x i' i = x.ofLp i' := by
  rw [Finset.sum_eq_single (f i')]
  · let α := Real.sqrt (∑ r : m', if f r = f i' then ‖x.ofLp r‖ ^ 2 else 0)
    have hα_nonneg : 0 ≤ ∑ r : m', if f r = f i' then ‖x.ofLp r‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    by_cases hα : α = 0
    · have hx_sq_le : ‖x.ofLp i'‖ ^ 2 ≤ 0 := by
        have h1 : ‖x.ofLp i'‖ ^ 2 ≤ ∑ r : m', if f r = f i' then ‖x.ofLp r‖ ^ 2 else 0 := by
          simpa only [↓reduceIte] using Finset.single_le_sum
            (f := fun r : m' ↦ if f r = f i' then ‖x.ofLp r‖ ^ 2 else 0)
            (fun r _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i')
        have hsum0 : ∑ r : m', (if f r = f i' then ‖x.ofLp r‖ ^ 2 else 0) = 0 := by
          simpa [α] using congrArg (· ^ 2) hα |>.trans (by simp) |>.symm.trans
            (Real.sq_sqrt hα_nonneg) |>.symm
        exact hsum0 ▸ h1
      have hx0 : x.ofLp i' = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx_sq_le (sq_nonneg _)))
      simp [fiberNormWeights, fiberNormMatrix, α, hα, hx0]
    · simp only [fiberNormWeights, fiberNormMatrix, WithLp.ofLp_toLp, of_apply, α, hα, ne_eq,
        not_false_eq_true, and_self, ↓reduceIte]
      exact mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hα)
  · intro i _ hne
    simp [fiberNormMatrix, Ne.symm hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Submatrix compression monotonicity**: for arbitrary finite index types `m', n'` and arbitrary
(not necessarily injective) pullback maps `f : m' → m` and `g : n' → n`,
`(A.submatrix f g).schurMultiplierNorm ≤ A.schurMultiplierNorm`. -/
theorem schurMultiplierNorm_submatrix_le {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n 𝕜) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).schurMultiplierNorm ≤ A.schurMultiplierNorm := by
  classical
  refine (schurMultiplierNorm_le_iff _).mpr fun B' hB' ↦ ?_
  refine l2_opNorm_le_of_forall A.schurMultiplierNorm_nonneg fun y ↦ ?_
  let M : Matrix m' n' 𝕜 := A.submatrix f g ⊙ B'
  let x : EuclideanSpace 𝕜 m' := M.toEuclideanLin y
  by_cases hx : ‖x‖ = 0
  · change ‖x‖ ≤ _
    rw [hx]
    exact mul_nonneg A.schurMultiplierNorm_nonneg (norm_nonneg y)
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    let αVec : EuclideanSpace 𝕜 m := fiberNormWeights f x
    let βVec : EuclideanSpace 𝕜 n := fiberNormWeights g y
    let U : Matrix m' m 𝕜 := fiberNormMatrix f x
    let V : Matrix n' n 𝕜 := fiberNormMatrix g y
    have hU : ‖U‖ ≤ 1 := l2_opNorm_fiberNormMatrix_le_one f x
    have hV : ‖V‖ ≤ 1 := l2_opNorm_fiberNormMatrix_le_one g y
    let B : Matrix m n 𝕜 := Uᴴ * B' * V
    have hB : ‖B‖ ≤ 1 := by
      calc
        ‖Uᴴ * B' * V‖ ≤ (‖Uᴴ‖ * ‖B'‖) * ‖V‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ (1 * 1) * 1 := by
          rw [l2_opNorm_conjTranspose]
          exact mul_le_mul (mul_le_mul hU hB' (norm_nonneg _) zero_le_one) hV
            (norm_nonneg _) (by norm_num)
        _ = 1 := by ring
    have hV_term (j' : n') :
        ∑ j : n, βVec.ofLp j * V j' j = y.ofLp j' :=
      fiberNormWeights_mul_fiberNormMatrix_eq g y j'
    have hinner_eq : ⟪αVec, (A ⊙ B).toEuclideanLin βVec⟫_𝕜 = ⟪x, M.toEuclideanLin y⟫_𝕜 := by
      have hB_exp (i : m) (j : n) :
          B i j = ∑ i' : m', ∑ j' : n', star (U i' i) * B' i' j' * V j' j := by
        simp only [B, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hLHS : ⟪αVec, (A ⊙ B).toEuclideanLin βVec⟫_𝕜 =
          ∑ i' : m', ∑ j' : n',
            (∑ i : m, star (αVec.ofLp i) * star (U i' i)) * A (f i') (g j') * B' i' j' *
              (∑ j : n, V j' j * βVec.ofLp j) := by
        have hstep1 : ⟪αVec, (A ⊙ B).toEuclideanLin βVec⟫_𝕜 =
            ∑ i' : m', ∑ j' : n', ∑ i : m, ∑ j : n,
              star (αVec.ofLp i) * star (U i' i) * A i j * B' i' j' * V j' j * βVec.ofLp j := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, toLpLin_apply,
            mulVec, dotProduct, hadamard_apply, hB_exp, Finset.mul_sum, Finset.sum_mul]
          calc
            ∑ i : m, ∑ j : n, ∑ i' : m', ∑ j' : n',
                A i j * (star (U i' i) * B' i' j' * V j' j) * βVec.ofLp j * star (αVec.ofLp i)
              = ∑ i : m, ∑ i' : m', ∑ j : n, ∑ j' : n',
                  A i j * (star (U i' i) * B' i' j' * V j' j) * βVec.ofLp j *
                    star (αVec.ofLp i) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i' : m', ∑ i : m, ∑ j : n, ∑ j' : n',
                  A i j * (star (U i' i) * B' i' j' * V j' j) * βVec.ofLp j *
                    star (αVec.ofLp i) := Finset.sum_comm
            _ = ∑ i' : m', ∑ i : m, ∑ j' : n', ∑ j : n,
                  A i j * (star (U i' i) * B' i' j' * V j' j) * βVec.ofLp j *
                    star (αVec.ofLp i) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i' : m', ∑ j' : n', ∑ i : m, ∑ j : n,
                  A i j * (star (U i' i) * B' i' j' * V j' j) * βVec.ofLp j *
                    star (αVec.ofLp i) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ i' : m', ∑ j' : n', ∑ i : m, ∑ j : n,
                  star (αVec.ofLp i) * star (U i' i) * A i j * B' i' j' * V j' j * βVec.ofLp j :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hstep1]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        have hsum_ij :
            (∑ i : m, ∑ j : n,
              star (αVec.ofLp i) * star (U i' i) * A i j * B' i' j' * V j' j * βVec.ofLp j) =
              star (αVec.ofLp (f i')) * star (U i' (f i')) * A (f i') (g j') * B' i' j' *
                V j' (g j') * βVec.ofLp (g j') := by
          rw [Finset.sum_eq_single (f i')]
          · rw [Finset.sum_eq_single (g j')]
            · intro j _ hne
              have : V j' j = 0 := by simp [V, fiberNormMatrix, Ne.symm hne]
              simp [this]
            · exact fun h ↦ absurd (Finset.mem_univ _) h
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have : U i' i = 0 := by simp [U, fiberNormMatrix, Ne.symm hne]
            simp [this]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        have hsum_i :
            (∑ i : m, star (αVec.ofLp i) * star (U i' i)) =
              star (αVec.ofLp (f i')) * star (U i' (f i')) :=
          Finset.sum_eq_single (f i')
            (fun i _ hne ↦ by
              have : U i' i = 0 := by simp [U, fiberNormMatrix, Ne.symm hne]
              simp [this])
            (fun h ↦ absurd (Finset.mem_univ _) h)
        have hsum_j :
            (∑ j : n, V j' j * βVec.ofLp j) = V j' (g j') * βVec.ofLp (g j') :=
          Finset.sum_eq_single (g j')
            (fun j _ hne ↦ by
              have : V j' j = 0 := by simp [V, fiberNormMatrix, Ne.symm hne]
              simp [this])
            (fun h ↦ absurd (Finset.mem_univ _) h)
        rw [hsum_ij, hsum_i, hsum_j]
        ring
      have hU_star (i' : m') :
          (∑ i : m, star (αVec.ofLp i) * star (U i' i)) = star (x.ofLp i') := by
        have hreal (i : m) : star (αVec.ofLp i) = αVec.ofLp i := by
          simp [αVec, fiberNormWeights]
        calc
          ∑ i : m, star (αVec.ofLp i) * star (U i' i)
            = ∑ i : m, star (αVec.ofLp i * U i' i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, hreal i, mul_comm]
          _ = star (∑ i : m, αVec.ofLp i * U i' i) := (star_sum _ _).symm
          _ = star (x.ofLp i') := by rw [fiberNormWeights_mul_fiberNormMatrix_eq f x i']
      rw [hLHS]
      conv_rhs =>
        simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply,
          mulVec, dotProduct, M, hadamard_apply, submatrix_apply, Finset.sum_mul]
        rw [← RCLike.star_def]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [hU_star i', show (∑ j : n, V j' j * βVec.ofLp j) = y.ofLp j' by
        calc
          ∑ j : n, V j' j * βVec.ofLp j = ∑ j : n, βVec.ofLp j * V j' j :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          _ = y.ofLp j' := hV_term j']
      ring
    have hsq : ‖x‖ * ‖x‖ ≤ A.schurMultiplierNorm * ‖y‖ * ‖x‖ := by
      have hself : ‖x‖ * ‖x‖ = ‖⟪x, M.toEuclideanLin y⟫_𝕜‖ := by
        change ‖x‖ * ‖x‖ = ‖⟪x, x⟫_𝕜‖
        rw [← sq, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
          abs_of_nonneg (sq_nonneg _)]
      rw [hself, ← hinner_eq]
      calc
        ‖⟪αVec, (A ⊙ B).toEuclideanLin βVec⟫_𝕜‖ ≤ ‖αVec‖ * ‖(A ⊙ B).toEuclideanLin βVec‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖αVec‖ * (‖A ⊙ B‖ * ‖βVec‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_l2_opNorm (A ⊙ B) βVec)
            (norm_nonneg _)
        _ ≤ ‖x‖ * (A.schurMultiplierNorm * ‖y‖) := by
          rw [norm_fiberNormWeights_eq, norm_fiberNormWeights_eq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (l2_opNorm_hadamard_le_schurMultiplierNorm hB)
              (norm_nonneg _)) (norm_nonneg _)
        _ = A.schurMultiplierNorm * ‖y‖ * ‖x‖ := by ring
    exact le_of_mul_le_mul_right hsq hx_pos

end SubmatrixCompression

/-! ### Real-to-Complex Invariance, Special Matrices, and Separation Witnesses -/

section RealAndSpecial

private def realifyRect {m n : Type*} (C : Matrix m n ℂ) : Matrix (m × Fin 2) (n × Fin 2) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    match a, b with
    | 0, 0 => (C i j).re
    | 0, 1 => -(C i j).im
    | 1, 0 => (C i j).im
    | 1, 1 => (C i j).re

private noncomputable def realifyVec {n : Type*} (y : EuclideanSpace ℂ n) :
    EuclideanSpace ℝ (n × Fin 2) :=
  WithLp.toLp 2 fun p : n × Fin 2 ↦ if p.2 = 0 then (y.ofLp p.1).re else (y.ofLp p.1).im

private noncomputable def unRealifyVec {n : Type*}
    (z : EuclideanSpace ℝ (n × Fin 2)) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun j : n ↦ ⟨z.ofLp (j, 0), z.ofLp (j, 1)⟩

private lemma norm_realifyVec {n : Type*} [Fintype n] (y : EuclideanSpace ℂ n) :
    ‖realifyVec y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [realifyVec, sq]

private lemma norm_unRealifyVec {n : Type*} [Fintype n] (z : EuclideanSpace ℝ (n × Fin 2)) :
    ‖unRealifyVec z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [unRealifyVec, sq]

private lemma realifyVec_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (y : EuclideanSpace ℂ n) :
    realifyVec (C.toEuclideanLin y) = (realifyRect C).toEuclideanLin (realifyVec y) := by
  ext ⟨i, a⟩
  simp only [realifyVec, WithLp.ofLp_toLp, toLpLin_apply, mulVec, dotProduct,
    ← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [Fin.sum_univ_two]
  fin_cases a
  · simp only [↓reduceIte, Fin.isValue, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [realifyRect, Complex.mul_re, sub_eq_add_neg]
  · simp only [Fin.reduceEq, ↓reduceIte, Fin.isValue, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [realifyRect, Complex.mul_im]; ring

private lemma realifyVec_unRealifyVec {n : Type*}
    (z : EuclideanSpace ℝ (n × Fin 2)) : realifyVec (unRealifyVec z) = z := by
  ext ⟨j, a⟩
  fin_cases a <;> simp [realifyVec, unRealifyVec]

private lemma l2_opNorm_realifyRect {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) : ‖realifyRect C‖ = ‖C‖ := by
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_le_of_forall (norm_nonneg C) fun z ↦ ?_
    let y := unRealifyVec z
    have hy : realifyVec y = z := realifyVec_unRealifyVec z
    calc
      ‖(realifyRect C).toEuclideanLin z‖
        = ‖realifyVec (C.toEuclideanLin y)‖ := by rw [← hy, realifyVec_toEuclideanLin]
      _ = ‖C.toEuclideanLin y‖ := norm_realifyVec _
      _ ≤ ‖C‖ * ‖y‖ := norm_toEuclideanLin_le_l2_opNorm C y
      _ = ‖C‖ * ‖z‖ := by rw [norm_unRealifyVec]
  · refine l2_opNorm_le_of_forall (norm_nonneg (realifyRect C)) fun y ↦ ?_
    calc
      ‖C.toEuclideanLin y‖
        = ‖realifyVec (C.toEuclideanLin y)‖ := (norm_realifyVec _).symm
      _ = ‖(realifyRect C).toEuclideanLin (realifyVec y)‖ := by rw [realifyVec_toEuclideanLin]
      _ ≤ ‖realifyRect C‖ * ‖realifyVec y‖ :=
          norm_toEuclideanLin_le_l2_opNorm (realifyRect C) (realifyVec y)
      _ = ‖realifyRect C‖ * ‖y‖ := by rw [norm_realifyVec]

private lemma realifyRect_map_ofReal {m n : Type*} (B : Matrix m n ℝ) :
    realifyRect (B.map Complex.ofReal) = B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [realifyRect]

private lemma realifyRect_hadamard_map_ofReal {m n : Type*} (A : Matrix m n ℝ)
    (B : Matrix m n ℂ) :
    realifyRect ((A.map Complex.ofReal) ⊙ B) =
      (A.submatrix Prod.fst Prod.fst) ⊙ realifyRect B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [realifyRect]

/-- **Real-to-complex invariance**: viewing a real matrix `A : Matrix m n ℝ` as a complex matrix
`A.map Complex.ofReal` preserves its Schur multiplier norm. -/
theorem schurMultiplierNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : (A.map Complex.ofReal).schurMultiplierNorm = A.schurMultiplierNorm := by
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    have hB_re : ‖realifyRect B‖ ≤ 1 := by rwa [l2_opNorm_realifyRect]
    calc
      ‖(A.map Complex.ofReal) ⊙ B‖
        = ‖realifyRect ((A.map Complex.ofReal) ⊙ B)‖ := (l2_opNorm_realifyRect _).symm
      _ = ‖(A.submatrix (Prod.fst : m × Fin 2 → m) (Prod.fst : n × Fin 2 → n)) ⊙
            realifyRect B‖ := by rw [realifyRect_hadamard_map_ofReal]
      _ ≤ (A.submatrix (Prod.fst : m × Fin 2 → m) (Prod.fst : n × Fin 2 → n)).schurMultiplierNorm :=
          l2_opNorm_hadamard_le_schurMultiplierNorm hB_re
      _ ≤ A.schurMultiplierNorm := schurMultiplierNorm_submatrix_le A Prod.fst Prod.fst
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    have hI2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
      simp
    have hB_c : ‖B.map Complex.ofReal‖ = ‖B‖ := by
      rw [← l2_opNorm_realifyRect, realifyRect_map_ofReal, l2_opNorm_kronecker, hI2, mul_one]
    have hmap : (A ⊙ B).map Complex.ofReal = A.map Complex.ofReal ⊙ B.map Complex.ofReal := by
      ext i j; simp
    have hAB_c : ‖(A ⊙ B).map Complex.ofReal‖ = ‖A ⊙ B‖ := by
      rw [← l2_opNorm_realifyRect, realifyRect_map_ofReal, l2_opNorm_kronecker, hI2, mul_one]
    rw [← hAB_c, hmap]
    exact l2_opNorm_hadamard_le_schurMultiplierNorm (hB_c.symm ▸ hB)

/-- On nonempty finite index types `m` and `n`, the all-ones matrix has Schur multiplier norm
equal to `1`. -/
theorem schurMultiplierNorm_of_const_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] :
    (Matrix.of fun (_ : m) (_ : n) ↦ (1 : 𝕜)).schurMultiplierNorm = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    simpa [show (Matrix.of fun (_ : m) (_ : n) ↦ (1 : 𝕜)) ⊙ B = B by ext i j; simp] using hB
  · have h := norm_entry_le_schurMultiplierNorm (Matrix.of fun (_ : m) (_ : n) ↦ (1 : 𝕜)) i₀ j₀
    simpa only [of_apply, norm_one] using h

/-- On a nonempty finite index type `n`, the identity matrix has Schur multiplier norm equal
to `1`. -/
@[simp] theorem schurMultiplierNorm_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] : (1 : Matrix n n 𝕜).schurMultiplierNorm = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    have hdiag : (1 : Matrix n n 𝕜) ⊙ B = Matrix.diagonal B.diag := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, l2_opNorm_diagonal]
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg B)).mpr fun i ↦
      norm_apply_le_l2_opNorm B i i).trans hB
  · have h := norm_entry_le_schurMultiplierNorm (1 : Matrix n n 𝕜) i₀ i₀
    simpa only [Matrix.one_apply_eq, norm_one] using h

/-- Exact Schur multiplier norm of a rank-one outer product `Matrix.vecMulVec u v`:
`(Matrix.vecMulVec u v).schurMultiplierNorm = ‖u‖ * ‖v‖` (using the `Pi` sup norm). -/
theorem schurMultiplierNorm_vecMulVec {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (u : m → 𝕜) (v : n → 𝕜) :
    (Matrix.vecMulVec u v).schurMultiplierNorm = ‖u‖ * ‖v‖ := by
  classical
  refine le_antisymm ?_ ?_
  · refine (schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    have hfac : Matrix.vecMulVec u v ⊙ B = Matrix.diagonal u * B * Matrix.diagonal v := by
      ext i j
      simp only [hadamard_apply, vecMulVec_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      ring
    rw [hfac]
    calc
      ‖Matrix.diagonal u * B * Matrix.diagonal v‖
        ≤ (‖Matrix.diagonal u‖ * ‖B‖) * ‖Matrix.diagonal v‖ :=
          (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ = (‖u‖ * ‖B‖) * ‖v‖ := by rw [l2_opNorm_diagonal, l2_opNorm_diagonal]
      _ ≤ (‖u‖ * 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (norm_nonneg u)) (norm_nonneg v)
      _ = ‖u‖ * ‖v‖ := by ring
  · rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim (Matrix.vecMulVec u v) 0, Subsingleton.elim u 0,
        schurMultiplierNorm_zero, norm_zero, zero_mul]
    rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
    · rw [Subsingleton.elim (Matrix.vecMulVec u v) 0, Subsingleton.elim v 0,
        schurMultiplierNorm_zero, norm_zero, mul_zero]
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun r : m ↦ ‖u r‖)
      ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun s : n ↦ ‖v s‖)
      ⟨j₀, Finset.mem_univ j₀⟩
    have hu_eq : ‖u‖ = ‖u i‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r ↦ hi r (Finset.mem_univ r))
        (norm_le_pi_norm u i)
    have hv_eq : ‖v‖ = ‖v j‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ hj s (Finset.mem_univ s))
        (norm_le_pi_norm v j)
    rw [hu_eq, hv_eq, ← norm_mul]
    simpa [vecMulVec_apply] using
      norm_entry_le_schurMultiplierNorm (Matrix.vecMulVec u v) i j

/-- Upper bound for the Schur multiplier norm of a rank-one outer product:
`(Matrix.vecMulVec u v).schurMultiplierNorm ≤ ‖u‖ * ‖v‖`. -/
theorem schurMultiplierNorm_vecMulVec_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (u : m → 𝕜) (v : n → 𝕜) :
    (Matrix.vecMulVec u v).schurMultiplierNorm ≤ ‖u‖ * ‖v‖ :=
  (schurMultiplierNorm_vecMulVec u v).le

/-! ### Positive and Negative `[Nontrivial]` Witnesses -/

/-- Positive `Fin 2` witness: `(1 : Matrix (Fin 2) (Fin 2) 𝕜).schurMultiplierNorm = 1`. -/
theorem schurMultiplierNorm_one_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    (1 : Matrix (Fin 2) (Fin 2) 𝕜).schurMultiplierNorm = 1 :=
  schurMultiplierNorm_one

/-- Separation witness against the spectral operator norm: on any `[Nontrivial n]` index set,
the all-ones matrix has Schur multiplier norm `1` strictly less than its spectral norm `|n|`. -/
theorem schurMultiplierNorm_of_const_one_lt_l2_opNorm {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Nontrivial n] :
    (Matrix.of fun (_ : n) (_ : n) ↦ (1 : 𝕜)).schurMultiplierNorm = 1 ∧
      (Matrix.of fun (_ : n) (_ : n) ↦ (1 : 𝕜)).schurMultiplierNorm <
        ‖(Matrix.of fun (_ : n) (_ : n) ↦ (1 : 𝕜))‖ := by
  have h1 : (Matrix.of fun (_ : n) (_ : n) ↦ (1 : 𝕜)).schurMultiplierNorm = 1 :=
    schurMultiplierNorm_of_const_one
  refine ⟨h1, ?_⟩
  rw [h1, show (Matrix.of fun (_ : n) (_ : n) ↦ (1 : 𝕜)) = Matrix.of (1 : n → n → 𝕜) by rfl,
    l2_opNorm_of_one]
  exact_mod_cast Fintype.one_lt_card

/-- Negative separation witness against the entrywise sup norm: the $2 \times 2$ lower-triangular
all-ones matrix has entries in `{0, 1}` (entrywise sup norm `1`), yet its Schur multiplier norm
is strictly greater than `1`. -/
theorem one_lt_schurMultiplierNorm_lowerTriangular_fin_two :
    1 < (!![(1 : ℝ), 0; 1, 1]).schurMultiplierNorm := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 1; 1, -1]
  have hB_orth : Bᴴ * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [B, mul_comm, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have hB_le : ‖B‖ ≤ 1 := by
    have hsq : ‖B‖ * ‖B‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hB_orth]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg B]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hx_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]; norm_num
  have hABx_sq : ‖(A ⊙ B).toEuclideanLin x‖ ^ 2 = 5 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, A, B, x, hadamard_apply,
      Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, WithLp.ofLp_toLp,
      Real.norm_eq_abs, sq_abs]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [inv_pow, hs]
    norm_num
  have h_gt_sq : ‖x‖ ^ 2 < ‖(A ⊙ B).toEuclideanLin x‖ ^ 2 := by
    rw [hx_sq, hABx_sq]; norm_num
  have h_gt : ‖x‖ < ‖(A ⊙ B).toEuclideanLin x‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h_gt_sq
  have h_op : 1 < ‖A ⊙ B‖ := by
    have hx_pos : 0 < ‖x‖ := by
      by_contra! hle
      have hx0 : ‖x‖ = 0 := le_antisymm hle (norm_nonneg x)
      linarith [show ‖x‖ ^ 2 = 0 by rw [hx0]; ring]
    have hle := norm_toEuclideanLin_le_l2_opNorm (A ⊙ B) x
    nlinarith
  exact h_op.trans_le (l2_opNorm_hadamard_le_schurMultiplierNorm hB_le)

end RealAndSpecial

end

end Matrix
