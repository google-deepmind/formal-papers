module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.Matrix

/-!
# SDP Covariance Matrix Existence with Diagonal-Dominance Constraints

This module proves the Bansal--Jiang semidefinite programming (SDP) covariance matrix existence
theorem under standard Lean axioms, combining spectral truncation on positive semidefinite dual
multipliers, orthogonal projection matrices on `EuclideanSpace ℝ ι`, and Hahn--Banach separation
in finite-dimensional product spaces.

1. **Positive semidefinite Cauchy--Schwarz and spectral bad-subspace bound
   (`Discrepancy.posSemidef_sq_entry_le_mul_diag`,
   `Discrepancy.exists_badSubspace_psd_bound`,
   `Discrepancy.exists_pullback_badSubspace_psd_bound`)**: every real positive semidefinite
   matrix satisfies $X_{i,j}^2 \le X_{i,i} X_{j,j}$; normalizing $X$ by $\sqrt{X_{i,i}}$ and
   isolating eigenvectors with eigenvalue $> c$ yields a bad subspace of dimension at most
   $|\tau| / c$ whose orthogonal complement satisfies the quadratic diagonal-dominance bound
   $y^\top (c\,\mathrm{diag}(X) - X) y \ge 0$, together with linear pullbacks along arbitrary
   matrices $E : \mathbb{R}^{\tau \times \iota}$.
2. **Orthogonal projection matrices (`Discrepancy.projMatrix`)**: symmetry, rank-one
   orthonormal expansion, quadratic norm identity, positive semidefiniteness of $P_S$ and
   $I - P_S = P_{S^\perp}$, trace equal to $\dim_{\mathbb{R}} S$, and kernel membership on
   $S^\perp$.
3. **Bansal--Jiang SDP matrix existence (`Discrepancy.exists_psdMatrix_diag_dom`)**: given a
   forbidden subspace $W \subseteq \mathbb{R}^\iota$ of dimension at most $\delta |\iota|$, real
   parameter $\kappa_0$, and positive thresholds $\eta, \alpha_l$ satisfying the budget
   $\eta^{-1} + \kappa_0 + \sum_l |\kappa_l| / (|\iota| \alpha_l) < 1 - \delta$, there exists
   $U \succeq 0$ with $I - U \succeq 0$, $\mathrm{tr}(U) \ge \kappa_0 |\iota|$, $U w = 0$ on $W$,
   $\eta\,\mathrm{diag}(U) - U \succeq 0$, and
   $\alpha_l\,\mathrm{diag}(E_l U E_l^\top) - E_l U E_l^\top \succeq 0$ for all $l$.
4. **Sharpness and non-vacuity (`Discrepancy.trace_le_card_sub_finrank_of_annihilates`,
   `Discrepancy.not_exists_psdMatrix_diag_dom_top`,
   `Discrepancy.exists_psdMatrix_diag_dom_nonvacuous_witness`)**: upper bound
   $\mathrm{tr}(U) \le |\iota| - \dim W$, impossibility when $W = \top$, and an explicit
   non-vacuous witness on $\mathrm{Fin}\,10$.

## Main declarations

- `Discrepancy.posSemidef_sq_entry_le_mul_diag`: Cauchy--Schwarz entry bound for real PSD matrices.
- `Discrepancy.exists_badSubspace_psd_bound`: spectral bad-subspace bound for normalized PSD
  matrices.
- `Discrepancy.exists_pullback_badSubspace_psd_bound`: pullback of the spectral bad-subspace bound
  along a linear map $E : \mathbb{R}^{\tau \times \iota}$.
- `Discrepancy.projMatrix`: matrix representation of the orthogonal projection onto a submodule of
  `EuclideanSpace ℝ ι`.
- `Discrepancy.exists_psdMatrix_diag_dom`: main Bansal--Jiang SDP covariance matrix existence
  theorem.
- `Discrepancy.trace_le_card_sub_finrank_of_annihilates`,
  `Discrepancy.not_exists_psdMatrix_diag_dom_top`,
  `Discrepancy.exists_psdMatrix_diag_dom_nonvacuous_witness`: trace sharpness bound, `W = ⊤`
  impossibility, and concrete non-vacuity witness.

## References

* Dylan J. Altschuler, *Improved Algorithms for Beck--Fiala with Bounded Sets*, arXiv:2609.19714
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Discrepancy

open Matrix WithLp
open scoped InnerProductSpace

/-! ### Section 1: Spectral Bad-Subspace Lemma for PSD Matrices -/

section SpectralBadSubspace

/-- Every entry of a real positive semidefinite matrix satisfies the $2 \times 2$ Cauchy--Schwarz
bound $X_{i,j}^2 \le X_{i,i} X_{j,j}$. -/
theorem posSemidef_sq_entry_le_mul_diag {τ : Type*} [Finite τ]
    {X : Matrix τ τ ℝ} (hX : X.PosSemidef) (i j : τ) :
    (X i j) ^ 2 ≤ X i i * X j j := by
  classical
  have := Fintype.ofFinite τ
  have hsym : X j i = X i j := by simpa using congrFun (congrFun hX.isHermitian.eq i) j
  have hquad (a b : ℝ) : 0 ≤ a ^ 2 * X i i + 2 * a * b * X i j + b ^ 2 * X j j := by
    let x : τ → ℝ := a • Pi.single i 1 + b • Pi.single j 1
    have hx := hX.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at hx
    have hmul : X *ᵥ x = a • (fun p ↦ X p i) + b • (fun p ↦ X p j) := by
      ext p
      simp [x, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single]
    have hsingle (k l : τ) : (Pi.single k (1 : ℝ)) ⬝ᵥ (fun p ↦ X p l) = X k l := by
      simp [dotProduct, Pi.single_apply]
    have hdot : x ⬝ᵥ (X *ᵥ x) = a ^ 2 * X i i + 2 * a * b * X i j + b ^ 2 * X j j := by
      rw [hmul]
      simp only [x, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hsingle, hsym]
      ring
    linarith
  by_cases hjj : X j j = 0
  · by_cases hij : X i j = 0
    · simp [hij, hjj]
    · exfalso
      have h1 := hquad 1 (-(X i i + 1) / (2 * X i j))
      rw [hjj] at h1
      have hcalc : (1 : ℝ) ^ 2 * X i i + 2 * 1 * (-(X i i + 1) / (2 * X i j)) * X i j +
          (-(X i i + 1) / (2 * X i j)) ^ 2 * 0 = -1 := by
        field_simp [hij]
        ring
      linarith
  · have hjj_pos : 0 < X j j := lt_of_le_of_ne hX.diag_nonneg (Ne.symm hjj)
    have h1 := hquad (X j j) (-X i j)
    have hcalc : X j j ^ 2 * X i i + 2 * X j j * (-X i j) * X i j + (-X i j) ^ 2 * X j j =
        X j j * (X i i * X j j - (X i j) ^ 2) := by ring
    rw [hcalc] at h1
    have hdiff : 0 ≤ X i i * X j j - (X i j) ^ 2 :=
      nonneg_of_mul_nonneg_right h1 hjj_pos
    linarith

/-- Given a real positive semidefinite matrix $X : \mathbb{R}^{\tau \times \tau}$ and threshold
$c > 0$, there exists a subspace $V \subseteq \mathbb{R}^\tau$ of dimension at most $|\tau| / c$
such that every vector $y$ whose diagonal-rescaled lift $(\sqrt{X_{i,i}} y_i)_i$ lies in
$V^\perp$ satisfies $0 \le y^\top (c\,\mathrm{diag}(X) - X) y$. -/
theorem exists_badSubspace_psd_bound {τ : Type*} [Fintype τ] [DecidableEq τ]
    {X : Matrix τ τ ℝ} (hX : X.PosSemidef) {c : ℝ} (hc : 0 < c) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ τ),
      (Module.finrank ℝ V : ℝ) ≤ (Fintype.card τ : ℝ) / c ∧
      ∀ y : τ → ℝ,
        WithLp.toLp 2 (fun i ↦ √(X i i) * y i) ∈ Vᗮ →
        0 ≤ y ⬝ᵥ ((c • Matrix.diagonal X.diag - X) *ᵥ y) := by
  let Xnorm : Matrix τ τ ℝ := Matrix.of fun i j ↦
    if X i i = 0 ∨ X j j = 0 then 0 else X i j / (√(X i i) * √(X j j))
  have hXnorm_herm : Xnorm.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Xnorm, Matrix.of_apply]
    have hij : X j i = X i j := by simpa using congrFun (congrFun hX.isHermitian.eq i) j
    by_cases hi : X i i = 0 <;> by_cases hj : X j j = 0 <;>
      simp [hi, hj, hij, mul_comm]
  have hXnorm_psd : Xnorm.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hXnorm_herm fun z ↦ ?_
    let z' : τ → ℝ := fun i ↦ if X i i = 0 then 0 else z i / √(X i i)
    have hsum : z ⬝ᵥ (Xnorm *ᵥ z) = z' ⬝ᵥ (X *ᵥ z') := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : X i i = 0 <;> by_cases hj : X j j = 0 <;>
        simp [Xnorm, z', hi, hj]
      ring
    simpa [star_trivial, hsum] using hX.dotProduct_mulVec_nonneg z'
  have hXnorm_diag (i : τ) : Xnorm i i ≤ 1 := by
    by_cases hi : X i i = 0
    · simp [Xnorm, hi]
    · have hi_pos : 0 < X i i := lt_of_le_of_ne hX.diag_nonneg (Ne.symm hi)
      have hsq : √(X i i) * √(X i i) = X i i := Real.mul_self_sqrt hi_pos.le
      simp [Xnorm, hi, hsq]
  have hX_eq (i j : τ) : X i j = √(X i i) * Xnorm i j * √(X j j) := by
    by_cases hi : X i i = 0
    · have hsq := posSemidef_sq_entry_le_mul_diag hX i j
      rw [hi, zero_mul] at hsq
      have hij : X i j = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      simp [Xnorm, hi, hij]
    · by_cases hj : X j j = 0
      · have hsq := posSemidef_sq_entry_le_mul_diag hX i j
        rw [hj, mul_zero] at hsq
        have hij : X i j = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
        simp [Xnorm, hj, hij]
      · have hsi : √(X i i) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne hX.diag_nonneg (Ne.symm hi))).ne'
        have hsj : √(X j j) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne hX.diag_nonneg (Ne.symm hj))).ne'
        simp only [Xnorm, Matrix.of_apply, hi, hj, or_self, ↓reduceIte]
        field_simp [hsi, hsj]
  let b := hXnorm_herm.eigenvectorBasis
  let bad : Finset τ := Finset.univ.filter fun k ↦ c < hXnorm_herm.eigenvalues k
  let V : Submodule ℝ (EuclideanSpace ℝ τ) :=
    Submodule.span ℝ (Set.range fun k : bad ↦ (b k : EuclideanSpace ℝ τ))
  have hV_le_card : Module.finrank ℝ V ≤ bad.card :=
    (finrank_range_le_card _).trans_eq (Fintype.card_coe bad)
  have hcard_mul_c : (bad.card : ℝ) * c ≤ Fintype.card τ := by
    calc (bad.card : ℝ) * c
      _ = ∑ _k ∈ bad, c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ bad, hXnorm_herm.eigenvalues k :=
          Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      _ ≤ ∑ k : τ, hXnorm_herm.eigenvalues k :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦ hXnorm_psd.eigenvalues_nonneg k
      _ = Xnorm.trace := hXnorm_herm.trace_eq_sum_eigenvalues.symm
      _ ≤ Fintype.card τ := by
          calc Xnorm.trace = ∑ i : τ, Xnorm i i := rfl
            _ ≤ ∑ _i : τ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hXnorm_diag i
            _ = Fintype.card τ := by simp
  have hV_dim : (Module.finrank ℝ V : ℝ) ≤ (Fintype.card τ : ℝ) / c := by
    refine (le_div_iff₀ hc).mpr ?_
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hV_le_card) hc.le).trans hcard_mul_c
  refine ⟨V, hV_dim, fun y hy ↦ ?_⟩
  let yS : EuclideanSpace ℝ τ := WithLp.toLp 2 (fun i ↦ √(X i i) * y i)
  have hy_mem : yS ∈ Vᗮ := hy
  have hquad_eq : y ⬝ᵥ (X *ᵥ y) =
      ∑ k : τ, hXnorm_herm.eigenvalues k * ⟪b k, yS⟫_ℝ ^ 2 := by
    have h1 : y ⬝ᵥ (X *ᵥ y) = yS.ofLp ⬝ᵥ (Xnorm *ᵥ yS.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, yS]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX_eq i j]
      ring
    have h2 : yS.ofLp ⬝ᵥ (Xnorm *ᵥ yS.ofLp) = ⟪yS, Matrix.toLpLin 2 2 Xnorm yS⟫_ℝ := by
      simp only [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply,
        starRingEnd_apply, star_trivial]
      refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h3 : Matrix.toLpLin 2 2 Xnorm yS =
        ∑ k : τ, (hXnorm_herm.eigenvalues k * ⟪b k, yS⟫_ℝ) • b k := by
      calc Matrix.toLpLin 2 2 Xnorm yS
        _ = Matrix.toLpLin 2 2 Xnorm (∑ k : τ, ⟪b k, yS⟫_ℝ • b k) := by rw [b.sum_repr' yS]
        _ = ∑ k : τ, ⟪b k, yS⟫_ℝ • Matrix.toLpLin 2 2 Xnorm (b k) := by
            simp only [map_sum, map_smul]
        _ = ∑ k : τ, ⟪b k, yS⟫_ℝ • (hXnorm_herm.eigenvalues k • b k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hbk : Matrix.toLpLin 2 2 Xnorm (b k) = hXnorm_herm.eigenvalues k • b k := by
              apply WithLp.ofLp_injective 2
              simpa [Matrix.toLpLin_apply] using hXnorm_herm.mulVec_eigenvectorBasis k
            rw [hbk]
        _ = ∑ k : τ, (hXnorm_herm.eigenvalues k * ⟪b k, yS⟫_ℝ) • b k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_smul, mul_comm]
    rw [h1, h2, h3, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, real_inner_comm yS (b k), sq]
    ring
  have hnorm_eq : ∑ i : τ, X i i * (y i) ^ 2 = ∑ k : τ, ⟪b k, yS⟫_ℝ ^ 2 := by
    rw [b.sum_sq_inner_right yS, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [yS]
    rw [mul_pow, Real.sq_sqrt hX.diag_nonneg]
  have hle : y ⬝ᵥ (X *ᵥ y) ≤ c * ∑ i : τ, X i i * (y i) ^ 2 := by
    rw [hquad_eq, hnorm_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k ∈ bad
    · have hbk_mem : b k ∈ V := Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      have hzero : ⟪b k, yS⟫_ℝ = 0 := hy_mem (b k) hbk_mem
      simp [hzero]
    · have heig_le : hXnorm_herm.eigenvalues k ≤ c := by
        simpa [bad, Finset.mem_filter, not_lt] using hk
      exact mul_le_mul_of_nonneg_right heig_le (sq_nonneg _)
  have hsub : y ⬝ᵥ ((c • Matrix.diagonal X.diag - X) *ᵥ y) =
      c * ∑ i : τ, X i i * (y i) ^ 2 - y ⬝ᵥ (X *ᵥ y) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
      dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.diag_apply]
      ring
  linarith

/-- Pulling back the spectral bad-subspace bound along a matrix $E : \mathbb{R}^{\tau \times \iota}$
yields a subspace $K \subseteq \mathbb{R}^\iota$ with $\dim_{\mathbb{R}} K \le |\tau| / c$ such
that every vector $y \in K^\perp$ satisfies
$0 \le (E y)^\top (c\,\mathrm{diag}(X) - X) (E y)$. -/
theorem exists_pullback_badSubspace_psd_bound {τ ι : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype ι] (E : Matrix τ ι ℝ) {X : Matrix τ τ ℝ} (hX : X.PosSemidef)
    {c : ℝ} (hc : 0 < c) :
    ∃ K : Submodule ℝ (EuclideanSpace ℝ ι),
      (Module.finrank ℝ K : ℝ) ≤ (Fintype.card τ : ℝ) / c ∧
      ∀ y : ι → ℝ,
        WithLp.toLp 2 y ∈ Kᗮ →
        0 ≤ (E *ᵥ y) ⬝ᵥ ((c • Matrix.diagonal X.diag - X) *ᵥ (E *ᵥ y)) := by
  obtain ⟨V, hV_dim, hV_bound⟩ := exists_badSubspace_psd_bound hX hc
  let T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ τ :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ √(X i i) * (E *ᵥ x.ofLp) i)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        simp [Matrix.mulVec_add, mul_add]
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective 2
        ext i
        simp [Matrix.mulVec_smul, mul_left_comm] }
  let P : EuclideanSpace ℝ ι →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap.comp T
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := (Vᗮ.comap T)ᗮ
  have hker : LinearMap.ker P = Vᗮ.comap T := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, P, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hx v hv
      have hproj : V.starProjection (T x) = 0 := by
        rw [← Submodule.coe_orthogonalProjectionOnto_apply, hx]
        rfl
      have := V.starProjection_inner_eq_zero (T x) v hv
      rwa [hproj, sub_zero, real_inner_comm] at this
    · intro hx
      have hzero : V.starProjection (T x) = 0 := by
        refine V.eq_starProjection_of_mem_of_inner_eq_zero V.zero_mem fun w hw ↦ ?_
        rw [sub_zero, real_inner_comm]
        exact hx w hw
      ext1
      exact hzero
  have hfinrank_K : Module.finrank ℝ K ≤ Module.finrank ℝ V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker P
    have h2 : Module.finrank ℝ K + Module.finrank ℝ (Vᗮ.comap T) =
        Module.finrank ℝ (EuclideanSpace ℝ ι) := by
      rw [add_comm]
      exact (Vᗮ.comap T).finrank_add_finrank_orthogonal
    rw [hker] at h1
    have hrange : Module.finrank ℝ (LinearMap.range P) ≤ Module.finrank ℝ V :=
      Submodule.finrank_le (LinearMap.range P)
    omega
  refine ⟨K, (Nat.cast_le.mpr hfinrank_K).trans hV_dim, fun y hy ↦ ?_⟩
  have hy_mem : WithLp.toLp 2 y ∈ (Vᗮ.comap T) := by
    simpa [K, Submodule.orthogonal_orthogonal] using hy
  exact hV_bound (E *ᵥ y) hy_mem

end SpectralBadSubspace

/-! ### Section 2: Orthogonal Projection Matrices on Euclidean Space -/

section ProjMatrix

/-- Matrix representation of the orthogonal projection onto a submodule
$S \subseteq \mathbb{R}^\iota$ with respect to the standard orthonormal basis of
`EuclideanSpace ℝ ι`. -/
noncomputable def projMatrix {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ⟪S.starProjection (EuclideanSpace.basisFun ι ℝ j),
      EuclideanSpace.basisFun ι ℝ i⟫_ℝ

/-- Definitional formula for `Discrepancy.projMatrix`. -/
theorem projMatrix_def {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    projMatrix S = Matrix.of fun i j ↦
      ⟪S.starProjection (EuclideanSpace.basisFun ι ℝ j),
        EuclideanSpace.basisFun ι ℝ i⟫_ℝ := by rfl

/-- Entrywise evaluation of `Discrepancy.projMatrix`. -/
@[simp, grind =]
theorem projMatrix_apply {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    projMatrix S i j =
      ⟪S.starProjection (EuclideanSpace.basisFun ι ℝ j),
        EuclideanSpace.basisFun ι ℝ i⟫_ℝ := by rfl

/-- The orthogonal projection matrix `Discrepancy.projMatrix S` is symmetric (Hermitian). -/
theorem isHermitian_projMatrix {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : (projMatrix S).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, projMatrix_apply]
  have h1 := S.starProjection_inner_eq_zero (EuclideanSpace.basisFun ι ℝ i)
    (S.starProjection (EuclideanSpace.basisFun ι ℝ j)) (S.starProjection_apply_mem _)
  have h2 := S.starProjection_inner_eq_zero (EuclideanSpace.basisFun ι ℝ j)
    (S.starProjection (EuclideanSpace.basisFun ι ℝ i)) (S.starProjection_apply_mem _)
  rw [inner_sub_left] at h1 h2
  linarith [real_inner_comm (S.starProjection (EuclideanSpace.basisFun ι ℝ i))
    (EuclideanSpace.basisFun ι ℝ j),
    real_inner_comm (S.starProjection (EuclideanSpace.basisFun ι ℝ j))
    (EuclideanSpace.basisFun ι ℝ i),
    real_inner_comm (S.starProjection (EuclideanSpace.basisFun ι ℝ j))
    (S.starProjection (EuclideanSpace.basisFun ι ℝ i))]

/-- Action of `Discrepancy.projMatrix S` on a vector `y : ι → ℝ` coincides with
`S.starProjection`. -/
theorem projMatrix_mulVec {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    WithLp.toLp 2 (projMatrix S *ᵥ x.ofLp) = S.starProjection x := by
  apply WithLp.ofLp_injective 2
  ext i
  have hx : x = ∑ j : ι, x.ofLp j • EuclideanSpace.basisFun ι ℝ j := by
    have hr := (EuclideanSpace.basisFun ι ℝ).sum_repr' x
    simpa [EuclideanSpace.basisFun_inner] using hr.symm
  calc (projMatrix S *ᵥ x.ofLp) i
    _ = ∑ j : ι, projMatrix S i j * x.ofLp j := rfl
    _ = ∑ j : ι, ⟪(x.ofLp j) • S.starProjection (EuclideanSpace.basisFun ι ℝ j),
          EuclideanSpace.basisFun ι ℝ i⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [projMatrix_apply, inner_smul_left, RCLike.conj_to_real, mul_comm]
    _ = ⟪S.starProjection (∑ j : ι, x.ofLp j • EuclideanSpace.basisFun ι ℝ j),
          EuclideanSpace.basisFun ι ℝ i⟫_ℝ := by
        simp only [map_sum, map_smul, sum_inner]
    _ = ⟪S.starProjection x, EuclideanSpace.basisFun ι ℝ i⟫_ℝ := by rw [← hx]
    _ = (S.starProjection x).ofLp i := by
        simp [EuclideanSpace.inner_basisFun_real]

/-- The quadratic form of `Discrepancy.projMatrix S` is $x^\top P_S x = \|P_S x\|^2$. -/
theorem dotProduct_projMatrix_mulVec {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ (projMatrix S *ᵥ x.ofLp) = ‖S.starProjection x‖ ^ 2 := by
  have h1 : x.ofLp ⬝ᵥ (projMatrix S *ᵥ x.ofLp) = ⟪x, S.starProjection x⟫_ℝ := by
    have hmul : projMatrix S *ᵥ x.ofLp = (S.starProjection x).ofLp := by
      simpa using congrArg WithLp.ofLp (projMatrix_mulVec S x)
    rw [hmul]
    simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have horth : ⟪x - S.starProjection x, S.starProjection x⟫_ℝ = 0 :=
    S.starProjection_inner_eq_zero x (S.starProjection x) (S.starProjection_apply_mem x)
  rw [h1, ← real_inner_self_eq_norm_sq (S.starProjection x)]
  have hsplit : x = (x - S.starProjection x) + S.starProjection x := (sub_add_cancel _ _).symm
  calc ⟪x, S.starProjection x⟫_ℝ
    _ = ⟪(x - S.starProjection x) + S.starProjection x, S.starProjection x⟫_ℝ := by
        nth_rw 1 [hsplit]
    _ = ⟪x - S.starProjection x, S.starProjection x⟫_ℝ +
          ⟪S.starProjection x, S.starProjection x⟫_ℝ := inner_add_left _ _ _
    _ = ⟪S.starProjection x, S.starProjection x⟫_ℝ := by rw [horth, zero_add]

/-- Every orthogonal projection matrix `Discrepancy.projMatrix S` is positive semidefinite. -/
theorem posSemidef_projMatrix {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : (projMatrix S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_projMatrix S) fun y ↦ ?_
  simpa [star_trivial] using
    (dotProduct_projMatrix_mulVec S (WithLp.toLp 2 y)).symm ▸ sq_nonneg _

/-- Complement identity $I - P_S = P_{S^\perp}$. -/
theorem one_sub_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    1 - projMatrix S = projMatrix Sᗮ := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, projMatrix_apply,
    Submodule.starProjection_orthogonal_val, inner_sub_left]
  congr 1
  split_ifs with hij
  · subst hij
    simp
  · rw [eq_comm]
    simpa [hij] using (EuclideanSpace.basisFun ι ℝ).orthonormal.2 (Ne.symm hij)

/-- The matrix $I - P_S$ is positive semidefinite for every submodule $S$. -/
theorem posSemidef_one_sub_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : (1 - projMatrix S).PosSemidef := by
  rw [one_sub_projMatrix S]
  exact posSemidef_projMatrix Sᗮ

/-- Rank-one decomposition of `Discrepancy.projMatrix S` with respect to
`stdOrthonormalBasis ℝ S`. -/
theorem projMatrix_eq_sum_vecMulVec {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    projMatrix S =
      ∑ k : Fin (Module.finrank ℝ S),
        Matrix.vecMulVec
          ((stdOrthonormalBasis ℝ S k : EuclideanSpace ℝ ι).ofLp)
          ((stdOrthonormalBasis ℝ S k : EuclideanSpace ℝ ι).ofLp) := by
  let b := stdOrthonormalBasis ℝ S
  ext i j
  have hproj : S.starProjection (EuclideanSpace.basisFun ι ℝ j) =
      ∑ k : Fin (Module.finrank ℝ S),
        ⟪(b k : EuclideanSpace ℝ ι), EuclideanSpace.basisFun ι ℝ j⟫_ℝ •
          (b k : EuclideanSpace ℝ ι) := by
    have hs := congrArg (fun v : S ↦ (v : EuclideanSpace ℝ ι))
      (b.orthogonalProjectionOnto_apply_eq_sum (EuclideanSpace.basisFun ι ℝ j))
    rw [Submodule.starProjection_apply]
    simpa only [Submodule.coe_sum, SetLike.val_smul] using hs
  simp only [projMatrix_apply, hproj, sum_inner, inner_smul_left, RCLike.conj_to_real,
    Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hi : ⟪(b k : EuclideanSpace ℝ ι), EuclideanSpace.basisFun ι ℝ i⟫_ℝ =
      (b k : EuclideanSpace ℝ ι).ofLp i :=
    EuclideanSpace.inner_basisFun_real ι (b k : EuclideanSpace ℝ ι) i
  have hj : ⟪(b k : EuclideanSpace ℝ ι), EuclideanSpace.basisFun ι ℝ j⟫_ℝ =
      (b k : EuclideanSpace ℝ ι).ofLp j :=
    EuclideanSpace.inner_basisFun_real ι (b k : EuclideanSpace ℝ ι) j
  rw [hi, hj, mul_comm]

/-- The trace of `Discrepancy.projMatrix S` equals the dimension `Module.finrank ℝ S`. -/
theorem trace_projMatrix {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (projMatrix S).trace = (Module.finrank ℝ S : ℝ) := by
  let b := stdOrthonormalBasis ℝ S
  rw [projMatrix_eq_sum_vecMulVec S, Matrix.trace_sum]
  calc ∑ k : Fin (Module.finrank ℝ S),
        (Matrix.vecMulVec (b k : EuclideanSpace ℝ ι).ofLp (b k : EuclideanSpace ℝ ι).ofLp).trace
    _ = ∑ k : Fin (Module.finrank ℝ S), ‖(b k : EuclideanSpace ℝ ι)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sq]
    _ = ∑ _k : Fin (Module.finrank ℝ S), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnorm : ‖(b k : EuclideanSpace ℝ ι)‖ = 1 := by
          rw [Submodule.norm_coe]
          exact b.orthonormal.1 k
        rw [hnorm, one_pow]
    _ = Module.finrank ℝ S := by simp

/-- Every vector in $S^\perp$ lies in the kernel of `Discrepancy.projMatrix S`. -/
theorem projMatrix_mulVec_eq_zero_of_mem_orthogonal {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) {w : EuclideanSpace ℝ ι} (hw : w ∈ Sᗮ) :
    projMatrix S *ᵥ w.ofLp = 0 := by
  have hstar : S.starProjection w = 0 := by
    refine S.eq_starProjection_of_mem_of_inner_eq_zero S.zero_mem fun v hv ↦ ?_
    rw [sub_zero, real_inner_comm]
    exact hw v hv
  have hvec := congrArg WithLp.ofLp (projMatrix_mulVec S w)
  simpa [hstar] using hvec

end ProjMatrix

/-! ### Section 3: Trace Pairing Helpers and Bansal--Jiang SDP Existence -/

section Existence

private lemma trace_mul_vecMulVec {τ : Type*} [Fintype τ]
    (X : Matrix τ τ ℝ) (y : τ → ℝ) :
    (X * Matrix.vecMulVec y y).trace = y ⬝ᵥ (X *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma trace_mul_diagonal {τ : Type*} [Fintype τ] [DecidableEq τ]
    (X : Matrix τ τ ℝ) (d : τ → ℝ) :
    (X * Matrix.diagonal d).trace = ∑ i : τ, X i i * d i := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

private lemma mul_vecMulVec_mul_transpose {τ ι : Type*} [Fintype ι]
    (E : Matrix τ ι ℝ) (u : ι → ℝ) :
    E * Matrix.vecMulVec u u * Eᵀ = Matrix.vecMulVec (E *ᵥ u) (E *ᵥ u) := by
  ext i j
  calc (E * Matrix.vecMulVec u u * Eᵀ) i j
    _ = ∑ b : ι, (∑ a : ι, E i a * (u a * u b)) * E j b := by
        simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
    _ = ∑ a : ι, ∑ b : ι, (E i a * u a) * (E j b * u b) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = Matrix.vecMulVec (E *ᵥ u) (E *ᵥ u) i j := by
        rw [Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
          Finset.sum_mul]
        simp_rw [Finset.mul_sum]

private lemma trace_mul_diag_dom_of_sum_vecMulVec {τ ι σ : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype ι] [Fintype σ] (E : Matrix τ ι ℝ) (X : Matrix τ τ ℝ) (c : ℝ)
    (u : σ → ι → ℝ) (U : Matrix ι ι ℝ)
    (hU : U = ∑ k : σ, Matrix.vecMulVec (u k) (u k)) :
    (X * (c • Matrix.diagonal (E * U * Eᵀ).diag - E * U * Eᵀ)).trace =
      ∑ k : σ, (E *ᵥ u k) ⬝ᵥ ((c • Matrix.diagonal X.diag - X) *ᵥ (E *ᵥ u k)) := by
  have hEUE : E * U * Eᵀ = ∑ k : σ, Matrix.vecMulVec (E *ᵥ u k) (E *ᵥ u k) := by
    rw [hU]
    simp only [Matrix.mul_sum, Matrix.sum_mul, mul_vecMulVec_mul_transpose]
  have hdiag : (E * U * Eᵀ).diag = fun i ↦ ∑ k : σ, (E *ᵥ u k) i ^ 2 := by
    ext i
    rw [hEUE]
    simp [Matrix.diag, Matrix.sum_apply, Matrix.vecMulVec_apply, sq]
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    trace_mul_diagonal, hdiag, hEUE, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [trace_mul_vecMulVec]
  have h1 : c • ∑ i : τ, X i i * ∑ k : σ, (E *ᵥ u k) i ^ 2 =
      ∑ k : σ, c * ∑ i : τ, X i i * (E *ᵥ u k) i ^ 2 := by
    rw [smul_eq_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
    dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.diag_apply]
    ring

private lemma finrank_iSup_le_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] {γ : Type*} [Fintype γ] (K : γ → Submodule ℝ E) :
    Module.finrank ℝ (⨆ l : γ, K l : Submodule ℝ E) ≤ ∑ l : γ, Module.finrank ℝ (K l) := by
  classical
  have hiSup : (⨆ l : γ, K l) = Finset.univ.sup K :=
    le_antisymm (iSup_le fun l ↦ Finset.le_sup (Finset.mem_univ l))
      (Finset.sup_le fun l _ ↦ le_iSup K l)
  rw [hiSup]
  refine Finset.induction_on (Finset.univ : Finset γ) (by simp) fun l s hls ih ↦ ?_
  rw [Finset.sup_insert, Finset.sum_insert hls]
  have hsub := Submodule.finrank_sup_add_finrank_inf_eq (K l) (s.sup K)
  omega

/-- **Bansal--Jiang SDP Covariance Matrix Existence Theorem**: given an ambient finite index set
`ι` with `1 ≤ Fintype.card ι`, a forbidden subspace $W \subseteq \mathbb{R}^\iota$ with
$\dim_{\mathbb{R}} W \le \delta |\iota|$, constraint matrices $E_l : \mathbb{R}^{\kappa_l \times
\iota}$, real scalars $\delta, \kappa_0$, and positive scalars $\eta, \alpha_l$ satisfying
$\eta^{-1} + \kappa_0 + \sum_l |\kappa_l| / (|\iota| \alpha_l) < 1 - \delta$, there exists a
positive semidefinite matrix $U \in \mathbb{R}^{\iota \times \iota}$ with $I - U \succeq 0$,
$\mathrm{tr}(U) \ge \kappa_0 |\iota|$, $U w = 0$ for all $w \in W$,
$\eta\,\mathrm{diag}(U) - U \succeq 0$, and
$\alpha_l\,\mathrm{diag}(E_l U E_l^\top) - E_l U E_l^\top \succeq 0$ for every $l \in \gamma$. -/
theorem exists_psdMatrix_diag_dom {ι γ : Type*} {κ : γ → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype γ]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (hh : 1 ≤ Fintype.card ι)
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (E : ∀ l : γ, Matrix (κ l) ι ℝ)
    (δ κ₀ η : ℝ) (α : γ → ℝ)
    (hW : (Module.finrank ℝ W : ℝ) ≤ δ * (Fintype.card ι : ℝ))
    (hη : 0 < η) (hα : ∀ l, 0 < α l)
    (hbudget : η⁻¹ + κ₀ + ∑ l : γ, (Fintype.card (κ l) : ℝ) / ((Fintype.card ι : ℝ) * α l) <
      1 - δ) :
    ∃ U : Matrix ι ι ℝ,
      U.PosSemidef ∧
      (1 - U).PosSemidef ∧
      κ₀ * (Fintype.card ι : ℝ) ≤ U.trace ∧
      (∀ w ∈ W, U *ᵥ w.ofLp = 0) ∧
      (η • Matrix.diagonal U.diag - U).PosSemidef ∧
      ∀ l : γ, (α l • Matrix.diagonal (E l * U * (E l)ᵀ).diag - E l * U * (E l)ᵀ).PosSemidef := by
  classical
  have hh_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hh
  have hh_ne : (Fintype.card ι : ℝ) ≠ 0 := hh_pos.ne'
  let 𝒰 : Set (Matrix ι ι ℝ) :=
    { U | U.PosSemidef ∧ (1 - U).PosSemidef ∧
      κ₀ * (Fintype.card ι : ℝ) ≤ U.trace ∧ ∀ w ∈ W, U *ᵥ w.ofLp = 0 }
  have h𝒰_closed : IsClosed 𝒰 := by
    have h𝒰_eq : 𝒰 =
        {U : Matrix ι ι ℝ | U.PosSemidef} ∩
        ((fun U : Matrix ι ι ℝ ↦ 1 - U) ⁻¹' {A : Matrix ι ι ℝ | A.PosSemidef}) ∩
        {U : Matrix ι ι ℝ | κ₀ * (Fintype.card ι : ℝ) ≤ U.trace} ∩
        ⋂ w ∈ W, {U : Matrix ι ι ℝ | U *ᵥ w.ofLp = 0} := by
      ext U
      simp only [𝒰, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
        and_assoc]
    rw [h𝒰_eq]
    refine (((isClosed_setOfPred_posSemidef.inter
      (isClosed_setOfPred_posSemidef.preimage
        ((continuous_const : Continuous fun _ : Matrix ι ι ℝ ↦ (1 : Matrix ι ι ℝ)).sub
          continuous_id))).inter
      (isClosed_le continuous_const continuous_id.matrix_trace)).inter ?_)
    exact isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const
  have h𝒰_subset : 𝒰 ⊆ (Set.Icc (-1 : ℝ) 1).matrix := by
    rintro U ⟨hU_psd, h1U_psd, _⟩ i j
    have hi0 : 0 ≤ U i i := hU_psd.diag_nonneg
    have hi1 : U i i ≤ 1 := by simpa using h1U_psd.diag_nonneg (i := i)
    have hj0 : 0 ≤ U j j := hU_psd.diag_nonneg
    have hj1 : U j j ≤ 1 := by simpa using h1U_psd.diag_nonneg (i := j)
    have hsq : (U i j) ^ 2 ≤ 1 := by
      calc (U i j) ^ 2 ≤ U i i * U j j := posSemidef_sq_entry_le_mul_diag hU_psd i j
        _ ≤ 1 * 1 := mul_le_mul hi1 hj1 hj0 zero_le_one
        _ = 1 := one_mul 1
    exact Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  have h𝒰_compact : IsCompact 𝒰 :=
    (isCompact_Icc.matrix).of_isClosed_subset h𝒰_closed h𝒰_subset
  have h𝒰_convex : Convex ℝ 𝒰 := by
    rintro U₁ ⟨h1a, h1b, h1c, h1d⟩ U₂ ⟨h2a, h2b, h2c, h2d⟩ a b ha hb hab
    refine ⟨(h1a.smul ha).add (h2a.smul hb), ?_, ?_, ?_⟩
    · have heq : 1 - (a • U₁ + b • U₂) = a • (1 - U₁) + b • (1 - U₂) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply]
        have h1' : (if i = j then (1 : ℝ) else 0) =
            a * (if i = j then (1 : ℝ) else 0) + b * (if i = j then (1 : ℝ) else 0) := by
          calc (if i = j then (1 : ℝ) else 0)
            _ = (a + b) * (if i = j then (1 : ℝ) else 0) := by rw [hab, one_mul]
            _ = _ := by ring
        linarith
      rw [heq]
      exact (h1b.smul ha).add (h2b.smul hb)
    · simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hc1 := mul_le_mul_of_nonneg_left h1c ha
      have hc2 := mul_le_mul_of_nonneg_left h2c hb
      have hsum : (a + b) * (κ₀ * (Fintype.card ι : ℝ)) =
          a * (κ₀ * (Fintype.card ι : ℝ)) + b * (κ₀ * (Fintype.card ι : ℝ)) := by ring
      rw [hab, one_mul] at hsum
      linarith
    · intro w hw
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, h1d w hw, h2d w hw, smul_zero, add_zero]
  let L₀ : Matrix ι ι ℝ →ₗ[ℝ] (Matrix ι ι ℝ × (∀ l : γ, Matrix (κ l) (κ l) ℝ)) :=
    { toFun := fun U ↦
        (η • Matrix.diagonal U.diag - U,
         fun l ↦ α l • Matrix.diagonal (E l * U * (E l)ᵀ).diag - E l * U * (E l)ᵀ)
      map_add' := fun U V ↦ by
        apply Prod.ext
        · ext i j
          simp only [Prod.fst_add, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, Matrix.diagonal_apply, Matrix.diag_apply]
          split_ifs <;> ring
        · ext l i j
          simp only [Prod.snd_add, Pi.add_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.diag_apply,
            Matrix.mul_add, Matrix.add_mul]
          split_ifs <;> ring
      map_smul' := fun r U ↦ by
        apply Prod.ext
        · ext i j
          simp only [RingHom.id_apply, Prod.smul_fst, Matrix.smul_apply, Matrix.sub_apply,
            smul_eq_mul, Matrix.diagonal_apply, Matrix.diag_apply]
          split_ifs <;> ring
        · ext l i j
          simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply,
            Matrix.sub_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.diag_apply,
            Matrix.mul_smul, Matrix.smul_mul]
          split_ifs <;> ring }
  have hL_cont : Continuous L₀ := by
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun l ↦ by fun_prop)
  let L : Matrix ι ι ℝ →L[ℝ] (Matrix ι ι ℝ × (∀ l : γ, Matrix (κ l) (κ l) ℝ)) := ⟨L₀, hL_cont⟩
  let A : Set (Matrix ι ι ℝ × (∀ l : γ, Matrix (κ l) (κ l) ℝ)) := L '' 𝒰
  let B : Set (Matrix ι ι ℝ × (∀ l : γ, Matrix (κ l) (κ l) ℝ)) :=
    { p | p.1.PosSemidef ∧ ∀ l : γ, (p.2 l).PosSemidef }
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨U, hU, rfl⟩ ⟨hB1, hB2⟩
    obtain ⟨l, hl⟩ := hnone U hU.1 hU.2.1 hU.2.2.1 hU.2.2.2 hB1
    exact hl (hB2 l)
  have hA_compact : IsCompact A := h𝒰_compact.image L.continuous
  have hA_convex : Convex ℝ A := h𝒰_convex.linear_image L.toLinearMap
  have hB_closed : IsClosed B := by
    have hBeq : B = Prod.fst ⁻¹' {A : Matrix ι ι ℝ | A.PosSemidef} ∩
        ⋂ l : γ, (fun p : Matrix ι ι ℝ × (∀ l : γ, Matrix (κ l) (κ l) ℝ) ↦ p.2 l) ⁻¹'
          {A : Matrix (κ l) (κ l) ℝ | A.PosSemidef} := by
      ext p
      simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    rw [hBeq]
    refine (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter ?_
    exact isClosed_iInter fun l ↦
      isClosed_setOfPred_posSemidef.preimage ((continuous_apply l).comp continuous_snd)
  have hB_convex : Convex ℝ B := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb _
    exact ⟨(hp1.smul ha).add (hq1.smul hb), fun l ↦ ((hp2 l).smul ha).add ((hq2 l).smul hb)⟩
  have hB_zero : (0 : Matrix ι ι ℝ × (∀ l : γ, Matrix (κ l) (κ l) ℝ)) ∈ B :=
    ⟨Matrix.PosSemidef.zero, fun _ ↦ Matrix.PosSemidef.zero⟩
  have hB_smul {p : Matrix ι ι ℝ × (∀ l : γ, Matrix (κ l) (κ l) ℝ)}
      (hp : p ∈ B) {t : ℝ} (ht : 0 ≤ t) : t • p ∈ B :=
    ⟨hp.1.smul ht, fun l ↦ (hp.2 l).smul ht⟩
  let instLC₁ : LocallyConvexSpace ℝ (Matrix ι ι ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (ι → ι → ℝ))
  let instLC₂ (l : γ) : LocallyConvexSpace ℝ (Matrix (κ l) (κ l) ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (κ l → κ l → ℝ))
  obtain ⟨f, u, v, hfA, huv, hfB⟩ :=
    geometric_hahn_banach_compact_closed hA_convex hA_compact hB_convex hB_closed hdisj
  have hv_neg : v < 0 := by simpa using hfB 0 hB_zero
  have hfA_neg : ∀ a ∈ A, f a < 0 := fun a ha ↦ (hfA a ha).trans (huv.trans hv_neg)
  have hfB_nonneg : ∀ b ∈ B, 0 ≤ f b := by
    intro b hb
    by_contra hneg
    have hfb : f b < 0 := lt_of_not_ge hneg
    have ht_pos : 0 < (v - 1) / f b := div_pos_of_neg_of_neg (by linarith) hfb
    have h1 := hfB (((v - 1) / f b) • b) (hB_smul hb ht_pos.le)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfb.ne] at h1
    linarith
  let X₀ : Matrix ι ι ℝ := Matrix.of fun i j ↦
    (f (Matrix.single i j 1, 0) + f (Matrix.single j i 1, 0)) / 2
  let X : ∀ l : γ, Matrix (κ l) (κ l) ℝ := fun l ↦ Matrix.of fun i j ↦
    (f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) +
      f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ))) / 2
  have hX₀_herm : X₀.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, X₀, Matrix.of_apply, add_comm]
  have hX₀_psd : X₀.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX₀_herm fun z ↦ ?_
    have hmem : (Matrix.vecMulVec z z, (0 : ∀ l : γ, Matrix (κ l) (κ l) ℝ)) ∈ B :=
      ⟨by simpa using Matrix.posSemidef_vecMulVec_self_star z, fun _ ↦ Matrix.PosSemidef.zero⟩
    have hdecomp : (Matrix.vecMulVec z z, (0 : ∀ l : γ, Matrix (κ l) (κ l) ℝ)) =
        ∑ i : ι, ∑ j : ι, (z i * z j) • (Matrix.single i j (1 : ℝ), 0) := by
      apply Prod.ext
      · ext p q
        simp only [Prod.fst_sum, Matrix.sum_apply, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro b _ hbq
            simp [hbq]
          · intro hq
            exact absurd (Finset.mem_univ q) hq
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hap]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      · simp [Prod.snd_sum]
    have hval : f (Matrix.vecMulVec z z, 0) = z ⬝ᵥ (X₀ *ᵥ z) := by
      rw [hdecomp, map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      have hsym_sum : ∑ i : ι, ∑ j : ι, z i * z j * f (Matrix.single i j 1, 0) =
          ∑ i : ι, ∑ j : ι, z i * z j * f (Matrix.single j i 1, 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h1 : ∑ i : ι, ∑ j : ι, z i * z j * f (Matrix.single i j 1, 0) =
          ∑ i : ι, ∑ j : ι, z i * z j *
            ((f (Matrix.single i j 1, 0) + f (Matrix.single j i 1, 0)) / 2) := by
        linarith [show ∑ i : ι, ∑ j : ι, z i * z j *
            ((f (Matrix.single i j 1, 0) + f (Matrix.single j i 1, 0)) / 2) =
            (∑ i : ι, ∑ j : ι, z i * z j * f (Matrix.single i j 1, 0) +
             ∑ i : ι, ∑ j : ι, z i * z j * f (Matrix.single j i 1, 0)) / 2 by
          simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, X₀, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simpa [star_trivial, hval] using hfB_nonneg _ hmem
  have hX_herm (l : γ) : (X l).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, X, Matrix.of_apply, add_comm]
  have hX_psd (l : γ) : (X l).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hX_herm l) fun z ↦ ?_
    have hmem : ((0 : Matrix ι ι ℝ), Pi.single l (Matrix.vecMulVec z z)) ∈ B := by
      refine ⟨Matrix.PosSemidef.zero, fun l' ↦ ?_⟩
      by_cases hl : l' = l
      · subst hl
        simpa using Matrix.posSemidef_vecMulVec_self_star z
      · simp [Pi.single_eq_of_ne hl, Matrix.PosSemidef.zero]
    have hdecomp : ((0 : Matrix ι ι ℝ), Pi.single l (Matrix.vecMulVec z z)) =
        ∑ i : κ l, ∑ j : κ l,
          (z i * z j) • (0, (Pi.single l (Matrix.single i j (1 : ℝ)) :
            ∀ l', Matrix (κ l') (κ l') ℝ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext l' p q
        simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hl : l' = l
        · subst hl
          simp only [Pi.single_eq_same, Matrix.vecMulVec_apply]
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · simp
            · intro b _ hbq
              simp [hbq]
            · intro hq
              exact absurd (Finset.mem_univ q) hq
          · intro a _ hap
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [hap]
          · intro hp
            exact absurd (Finset.mem_univ p) hp
        · simp [Pi.single_eq_of_ne hl]
    have hval : f (0, Pi.single l (Matrix.vecMulVec z z)) = z ⬝ᵥ ((X l) *ᵥ z) := by
      rw [hdecomp, map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      have hsym_sum :
          ∑ i : κ l, ∑ j : κ l, z i * z j *
            f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) =
          ∑ i : κ l, ∑ j : κ l, z i * z j *
            f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h1 :
          ∑ i : κ l, ∑ j : κ l, z i * z j *
            f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) =
          ∑ i : κ l, ∑ j : κ l, z i * z j *
            ((f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) +
              f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ))) / 2) := by
        linarith [show
            ∑ i : κ l, ∑ j : κ l, z i * z j *
              ((f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) +
                f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ))) / 2) =
            (∑ i : κ l, ∑ j : κ l, z i * z j *
              f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) +
             ∑ i : κ l, ∑ j : κ l, z i * z j *
              f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ))) / 2 by
          simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, X, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simpa [star_trivial, hval] using hfB_nonneg _ hmem
  have hf_trace (M₀ : Matrix ι ι ℝ) (M₁ : ∀ l : γ, Matrix (κ l) (κ l) ℝ)
      (hM₀ : M₀.IsHermitian) (hM₁ : ∀ l, (M₁ l).IsHermitian) :
      f (M₀, M₁) = (X₀ * M₀).trace + ∑ l : γ, (X l * M₁ l).trace := by
    have hM₀_sym (i j : ι) : M₀ i j = M₀ j i := by
      simpa using congrFun (congrFun hM₀.eq j) i
    have hM₁_sym (l : γ) (i j : κ l) : M₁ l i j = M₁ l j i := by
      simpa using congrFun (congrFun (hM₁ l).eq j) i
    have hsplit : (M₀, M₁) =
        (∑ i : ι, ∑ j : ι, M₀ i j • (Matrix.single i j (1 : ℝ), 0)) +
        ∑ l : γ, ∑ i : κ l, ∑ j : κ l,
          M₁ l i j • (0, (Pi.single l (Matrix.single i j (1 : ℝ)) :
            ∀ l', Matrix (κ l') (κ l') ℝ)) := by
      apply Prod.ext
      · ext p q
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Matrix.add_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro b _ hbq
            simp [hbq]
          · intro hq
            exact absurd (Finset.mem_univ q) hq
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hap]
        · intro hp
          exact absurd (Finset.mem_univ p) hp
      · ext l' p q
        simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
          Pi.zero_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single l']
        · simp only [Pi.single_eq_same]
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · simp
            · intro b _ hbq
              simp [hbq]
            · intro hq
              exact absurd (Finset.mem_univ q) hq
          · intro a _ hap
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [hap]
          · intro hp
            exact absurd (Finset.mem_univ p) hp
        · intro l _ hl
          refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Pi.single_eq_of_ne hl.symm]
        · intro hl'
          exact absurd (Finset.mem_univ l') hl'
    rw [hsplit, map_add, map_sum, map_sum]
    congr 1
    · simp_rw [map_sum, map_smul, smul_eq_mul]
      have hswap : ∑ i : ι, ∑ j : ι, M₀ i j * f (Matrix.single i j 1, 0) =
          ∑ i : ι, ∑ j : ι, M₀ i j * f (Matrix.single j i 1, 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM₀_sym i j]
      have havg : ∑ i : ι, ∑ j : ι, M₀ i j * f (Matrix.single i j 1, 0) =
          ∑ i : ι, ∑ j : ι, M₀ i j *
            ((f (Matrix.single i j 1, 0) + f (Matrix.single j i 1, 0)) / 2) := by
        linarith [show ∑ i : ι, ∑ j : ι, M₀ i j *
            ((f (Matrix.single i j 1, 0) + f (Matrix.single j i 1, 0)) / 2) =
            (∑ i : ι, ∑ j : ι, M₀ i j * f (Matrix.single i j 1, 0) +
             ∑ i : ι, ∑ j : ι, M₀ i j * f (Matrix.single j i 1, 0)) / 2 by
          simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]]
      rw [havg]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X₀, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM₀_sym j i, mul_comm]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [map_sum, map_smul, smul_eq_mul]
      have hswap :
          ∑ i : κ l, ∑ j : κ l, M₁ l i j *
            f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) =
          ∑ i : κ l, ∑ j : κ l, M₁ l i j *
            f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM₁_sym l i j]
      have havg :
          ∑ i : κ l, ∑ j : κ l, M₁ l i j *
            f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) =
          ∑ i : κ l, ∑ j : κ l, M₁ l i j *
            ((f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) +
              f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ))) / 2) := by
        linarith [show
            ∑ i : κ l, ∑ j : κ l, M₁ l i j *
              ((f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) +
                f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ))) / 2) =
            (∑ i : κ l, ∑ j : κ l, M₁ l i j *
              f (0, (Pi.single l (Matrix.single i j 1) : ∀ l', Matrix (κ l') (κ l') ℝ)) +
             ∑ i : κ l, ∑ j : κ l, M₁ l i j *
              f (0, (Pi.single l (Matrix.single j i 1) : ∀ l', Matrix (κ l') (κ l') ℝ))) / 2 by
          simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]]
      rw [havg]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM₁_sym l j i, mul_comm]
  obtain ⟨K₀, hK₀_dim, hK₀_bound⟩ :=
    exists_pullback_badSubspace_psd_bound (1 : Matrix ι ι ℝ) hX₀_psd hη
  have hK_exists : ∀ l : γ, ∃ K : Submodule ℝ (EuclideanSpace ℝ ι),
      (Module.finrank ℝ K : ℝ) ≤ (Fintype.card (κ l) : ℝ) / α l ∧
      ∀ y : ι → ℝ, WithLp.toLp 2 y ∈ Kᗮ →
        0 ≤ (E l *ᵥ y) ⬝ᵥ ((α l • Matrix.diagonal (X l).diag - X l) *ᵥ (E l *ᵥ y)) :=
    fun l ↦ exists_pullback_badSubspace_psd_bound (E l) (hX_psd l) (hα l)
  choose K hK_dim hK_bound using hK_exists
  let Bbad : Submodule ℝ (EuclideanSpace ℝ ι) := W ⊔ K₀ ⊔ (⨆ l : γ, K l)
  let S : Submodule ℝ (EuclideanSpace ℝ ι) := Bbadᗮ
  have hBbad_dim : (Module.finrank ℝ Bbad : ℝ) ≤
      (Module.finrank ℝ W : ℝ) + (Module.finrank ℝ K₀ : ℝ) +
        ∑ l : γ, (Module.finrank ℝ (K l) : ℝ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ K₀) (⨆ l : γ, K l)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq W K₀
    have h3 := finrank_iSup_le_sum K
    have hle : Module.finrank ℝ Bbad ≤
        Module.finrank ℝ W + Module.finrank ℝ K₀ + ∑ l : γ, Module.finrank ℝ (K l) := by
      dsimp [Bbad]; omega
    exact_mod_cast hle
  have hbudget_scaled : (Fintype.card ι : ℝ) * η⁻¹ + κ₀ * (Fintype.card ι : ℝ) +
      ∑ l : γ, (Fintype.card (κ l) : ℝ) / α l < (1 - δ) * (Fintype.card ι : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hbudget hh_pos
    rw [add_mul, add_mul, Finset.sum_mul] at hmul
    refine lt_of_eq_of_lt ?_ hmul
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hαne : α l ≠ 0 := (hα l).ne'
      field_simp [hh_ne, hαne]
  have hBbad_lt : (Module.finrank ℝ Bbad : ℝ) <
      (Fintype.card ι : ℝ) - κ₀ * (Fintype.card ι : ℝ) := by
    have hsum_le : (Module.finrank ℝ Bbad : ℝ) ≤
        δ * (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) / η +
          ∑ l : γ, (Fintype.card (κ l) : ℝ) / α l := by
      refine hBbad_dim.trans (add_le_add (add_le_add hW ?_) (Finset.sum_le_sum fun l _ ↦ hK_dim l))
      simpa using hK₀_dim
    rw [div_eq_mul_inv] at hsum_le
    linarith
  have hS_dim : κ₀ * (Fintype.card ι : ℝ) ≤ (Module.finrank ℝ S : ℝ) := by
    have hsum : Module.finrank ℝ Bbad + Module.finrank ℝ S = Fintype.card ι := by
      simpa [finrank_euclideanSpace] using Bbad.finrank_add_finrank_orthogonal
    have hsum_real : (Module.finrank ℝ Bbad : ℝ) + (Module.finrank ℝ S : ℝ) = Fintype.card ι := by
      exact_mod_cast hsum
    linarith
  let U : Matrix ι ι ℝ := projMatrix S
  have hU_mem : U ∈ 𝒰 := by
    refine ⟨posSemidef_projMatrix S, posSemidef_one_sub_projMatrix S, ?_, ?_⟩
    · simpa [U, trace_projMatrix S] using hS_dim
    · intro w hw
      have hw_bad : w ∈ Bbad :=
        Submodule.mem_sup_left (Submodule.mem_sup_left hw)
      have hw_orth : w ∈ Sᗮ := Bbad.le_orthogonal_orthogonal hw_bad
      exact projMatrix_mulVec_eq_zero_of_mem_orthogonal S hw_orth
  have hLU_neg : f (L U) < 0 := hfA_neg (L U) ⟨U, hU_mem, rfl⟩
  have hLU_sym₀ : (η • Matrix.diagonal U.diag - U).IsHermitian := by
    have hd : (η • Matrix.diagonal U.diag).IsHermitian :=
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)).smul
        (IsSelfAdjoint.all _)
    exact hd.sub (isHermitian_projMatrix S)
  have hLU_sym₁ (l : γ) :
      (α l • Matrix.diagonal (E l * U * (E l)ᵀ).diag - E l * U * (E l)ᵀ).IsHermitian := by
    have hEUE : (E l * U * (E l)ᵀ).PosSemidef := by
      simpa using (posSemidef_projMatrix S).mul_mul_conjTranspose_same (E l)
    have hd : (α l • Matrix.diagonal (E l * U * (E l)ᵀ).diag).IsHermitian :=
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)).smul
        (IsSelfAdjoint.all _)
    exact hd.sub hEUE.isHermitian
  have hLU_trace : f (L U) =
      (X₀ * (η • Matrix.diagonal U.diag - U)).trace +
        ∑ l : γ, (X l * (α l • Matrix.diagonal (E l * U * (E l)ᵀ).diag -
          E l * U * (E l)ᵀ)).trace := by
    simpa [L, L₀] using hf_trace _ _ hLU_sym₀ hLU_sym₁
  let bS := stdOrthonormalBasis ℝ S
  have hU_sum : U = ∑ k : Fin (Module.finrank ℝ S),
      Matrix.vecMulVec (bS k : EuclideanSpace ℝ ι).ofLp (bS k : EuclideanSpace ℝ ι).ofLp :=
    projMatrix_eq_sum_vecMulVec S
  have htr₀_nonneg : 0 ≤ (X₀ * (η • Matrix.diagonal U.diag - U)).trace := by
    have htr := trace_mul_diag_dom_of_sum_vecMulVec (1 : Matrix ι ι ℝ) X₀ η
      (fun k ↦ (bS k : EuclideanSpace ℝ ι).ofLp) U hU_sum
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec] at htr
    rw [htr]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hbk_S : (bS k : EuclideanSpace ℝ ι) ∈ S := (bS k).property
    have hle : S ≤ K₀ᗮ := Submodule.orthogonal_le
      (le_trans le_sup_right le_sup_left)
    have hmem : WithLp.toLp 2 (bS k : EuclideanSpace ℝ ι).ofLp ∈ K₀ᗮ := by
      simpa using hle hbk_S
    simpa only [Matrix.one_mulVec] using hK₀_bound (bS k : EuclideanSpace ℝ ι).ofLp hmem
  have htr_nonneg (l : γ) :
      0 ≤ (X l * (α l • Matrix.diagonal (E l * U * (E l)ᵀ).diag - E l * U * (E l)ᵀ)).trace := by
    rw [trace_mul_diag_dom_of_sum_vecMulVec (E l) (X l) (α l)
      (fun k ↦ (bS k : EuclideanSpace ℝ ι).ofLp) U hU_sum]
    refine Finset.sum_nonneg fun k _ ↦ hK_bound l (bS k : EuclideanSpace ℝ ι).ofLp ?_
    have hbk_S : (bS k : EuclideanSpace ℝ ι) ∈ S := (bS k).property
    have hle : S ≤ (K l)ᗮ := Submodule.orthogonal_le
      (le_trans (le_iSup K l) le_sup_right)
    simpa using hle hbk_S
  have hLU_nonneg : 0 ≤ f (L U) := by
    rw [hLU_trace]
    exact add_nonneg htr₀_nonneg (Finset.sum_nonneg fun l _ ↦ htr_nonneg l)
  linarith

end Existence

/-! ### Section 4: Sharpness Bounds and Non-Vacuity Witnesses -/

section SharpnessAndWitnesses

/-- Any matrix $U \preceq I$ annihilating a subspace $W$ satisfies
$\mathrm{tr}(U) \le |\iota| - \dim_{\mathbb{R}} W$. -/
theorem trace_le_card_sub_finrank_of_annihilates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) {U : Matrix ι ι ℝ}
    (h1U : (1 - U).PosSemidef) (hW : ∀ w ∈ W, U *ᵥ w.ofLp = 0) :
    U.trace ≤ (Fintype.card ι : ℝ) - (Module.finrank ℝ W : ℝ) := by
  let P_W := projMatrix W
  let P_W_orth := projMatrix Wᗮ
  have hsum_P : P_W + P_W_orth = 1 := by
    dsimp [P_W, P_W_orth]
    rw [← one_sub_projMatrix W]
    abel
  have htr_split : U.trace = (U * P_W).trace + (U * P_W_orth).trace := by
    calc U.trace = (U * 1).trace := by rw [Matrix.mul_one]
      _ = (U * (P_W + P_W_orth)).trace := by rw [hsum_P]
      _ = (U * P_W).trace + (U * P_W_orth).trace := by rw [Matrix.mul_add, Matrix.trace_add]
  have htr_W : (U * P_W).trace = 0 := by
    let bW := stdOrthonormalBasis ℝ W
    rw [show P_W = ∑ k : Fin (Module.finrank ℝ W),
        Matrix.vecMulVec (bW k : EuclideanSpace ℝ ι).ofLp (bW k : EuclideanSpace ℝ ι).ofLp
      from projMatrix_eq_sum_vecMulVec W, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [trace_mul_vecMulVec, hW (bW k : EuclideanSpace ℝ ι) (bW k).property, dotProduct_zero]
  have htr_orth : (U * P_W_orth).trace ≤ (Module.finrank ℝ Wᗮ : ℝ) := by
    let bO := stdOrthonormalBasis ℝ Wᗮ
    rw [show P_W_orth = ∑ k : Fin (Module.finrank ℝ Wᗮ),
        Matrix.vecMulVec (bO k : EuclideanSpace ℝ ι).ofLp (bO k : EuclideanSpace ℝ ι).ofLp
      from projMatrix_eq_sum_vecMulVec Wᗮ, Matrix.mul_sum, Matrix.trace_sum]
    calc ∑ k : Fin (Module.finrank ℝ Wᗮ),
          (U * Matrix.vecMulVec (bO k : EuclideanSpace ℝ ι).ofLp
            (bO k : EuclideanSpace ℝ ι).ofLp).trace
      _ = ∑ k : Fin (Module.finrank ℝ Wᗮ),
            (bO k : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (U *ᵥ (bO k : EuclideanSpace ℝ ι).ofLp) := by
          refine Finset.sum_congr rfl fun k _ ↦ trace_mul_vecMulVec _ _
      _ ≤ ∑ _k : Fin (Module.finrank ℝ Wᗮ), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let v := (bO k : EuclideanSpace ℝ ι).ofLp
          have hv_psd := h1U.dotProduct_mulVec_nonneg v
          simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hv_psd
          have hnorm : v ⬝ᵥ v = 1 := by
            have h1 : ‖(bO k : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by
              have h0 : ‖(bO k : EuclideanSpace ℝ ι)‖ = 1 := by
                rw [Submodule.norm_coe]
                exact bO.orthonormal.1 k
              rw [h0, one_pow]
            rw [EuclideanSpace.real_norm_sq_eq] at h1
            simpa [v, dotProduct, sq] using h1
          linarith
      _ = Module.finrank ℝ Wᗮ := by simp
  have hdim : (Module.finrank ℝ Wᗮ : ℝ) = (Fintype.card ι : ℝ) - (Module.finrank ℝ W : ℝ) := by
    have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = Fintype.card ι := by
      simpa [finrank_euclideanSpace] using W.finrank_add_finrank_orthogonal
    have hsum_real : (Module.finrank ℝ W : ℝ) + (Module.finrank ℝ Wᗮ : ℝ) = Fintype.card ι := by
      exact_mod_cast hsum
    linarith
  linarith

/-- Sharpness witness: when `W = ⊤` on a nonempty finite index type `ι` and `0 < κ₀`, no matrix
`U` can simultaneously satisfy `κ₀ * |ι| ≤ U.trace` and `∀ w ∈ ⊤, U *ᵥ w.ofLp = 0`. -/
theorem not_exists_psdMatrix_diag_dom_top {ι : Type*} [Fintype ι]
    (hh : 1 ≤ Fintype.card ι) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ¬ ∃ U : Matrix ι ι ℝ,
        κ₀ * (Fintype.card ι : ℝ) ≤ U.trace ∧
        ∀ w ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)), U *ᵥ w.ofLp = 0 := by
  classical
  rintro ⟨U, htr, hW⟩
  have hU0 : U = 0 := by
    ext i j
    have hj : U *ᵥ (Pi.single j (1 : ℝ)) = 0 :=
      hW (WithLp.toLp 2 (Pi.single j 1)) Submodule.mem_top
    simpa [Matrix.mulVec_single_one] using congrFun hj i
  have hh_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hh
  have hpos : 0 < κ₀ * (Fintype.card ι : ℝ) := mul_pos hκ₀ hh_pos
  rw [hU0, Matrix.trace_zero] at htr
  linarith

/-- Non-vacuity witness: on `ι = Fin 10`, `W = ⊥`, `η = 6`, `κ₀ = 1/6`, and a single
all-ones linear constraint `E₀ : Matrix (Fin 1) (Fin 10) ℝ` with `α₀ = 1`, the budget
hypotheses of `Discrepancy.exists_psdMatrix_diag_dom` hold and yield a nontrivial PSD matrix `U`
satisfying all diagonal-dominance bounds and `10 / 6 ≤ U.trace`. -/
theorem exists_psdMatrix_diag_dom_nonvacuous_witness :
    ∃ U : Matrix (Fin 10) (Fin 10) ℝ,
      U.PosSemidef ∧
      (1 - U).PosSemidef ∧
      (1 / 6 : ℝ) * 10 ≤ U.trace ∧
      ((6 : ℝ) • Matrix.diagonal U.diag - U).PosSemidef ∧
      ((1 : ℝ) • Matrix.diagonal
        ((Matrix.of fun (_ : Fin 1) (_ : Fin 10) ↦ (1 : ℝ)) * U *
          (Matrix.of fun (_ : Fin 1) (_ : Fin 10) ↦ (1 : ℝ))ᵀ).diag -
        (Matrix.of fun (_ : Fin 1) (_ : Fin 10) ↦ (1 : ℝ)) * U *
          (Matrix.of fun (_ : Fin 1) (_ : Fin 10) ↦ (1 : ℝ))ᵀ).PosSemidef := by
  let E : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 10) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
  obtain ⟨U, hU1, hU2, hU3, _, hU5, hU6⟩ :=
    exists_psdMatrix_diag_dom (ι := Fin 10) (γ := Fin 1) (κ := fun _ ↦ Fin 1)
      (by decide) ⊥ E 0 (1 / 6) 6 (fun _ ↦ 1)
      (by simp) (by norm_num) (fun _ ↦ by norm_num) (by norm_num)
  refine ⟨U, hU1, hU2, ?_, hU5, hU6 0⟩
  simpa using hU3

end SharpnessAndWitnesses

end Discrepancy
