module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Spectral
public import PaperLib.Topology.MetricSpace.ClusterLimit

/-!
# Restarted Arnoldi Projection Polynomials, Grade Preservation, and Cluster Limits

Develops the monic Arnoldi projection polynomial $P_s(X; v)$, normalized Arnoldi map
$T_A(v) = \|P_s(A; v) v\|_2^{-1} P_s(A; v) v$, local continuity and Gram normal equations,
grade preservation under real symmetric matrices, and the Faber--Liesen--Tichý structural facts
(F1), (F2), and (F3) for the iterated restarted Arnoldi sequence $v_{k+1} = T_A(v_k)$:

1. **Arnoldi projection polynomial and map**: `Matrix.arnoldiResidualVec`,
   `Matrix.arnoldiPoly`, `Matrix.arnoldiMap`, and `Matrix.arnoldiDoublePoly`, with monicity,
   exact degree $s$, minimal-norm optimality over monic degree-$s$ polynomials, Gram normal
   equations, local continuity on $\{v : s \le m(A, v)\}$ (and continuity of `arnoldiMap` on
   $\{v : s + 1 \le m(A, v)\}$), and grade preservation for real symmetric $A$
   ($s + 1 \le m(A, T_A(v))$ and $m(A, T_A(v)) \le m(A, v)$).
2. **Iterated restarted Arnoldi sequence and Facts (F1)--(F3)**: `Matrix.restartedArnoldiSeq`,
   `Matrix.restartedArnoldiPoly`, and `Matrix.restartedArnoldiResidualSq`, establishing positivity,
   monotonicity, and convergence $H_k \uparrow H > 0$ (F1); period-two locking when $H_{k+1} = H_k$
   (F2); and for parity subsequences $(v_{2j+r})_j$, the inner-product identity
   $\langle v_{k+2}, v_k \rangle = \sqrt{H_k / H_{k+1}}$, vanishing step distance
   $d(v_{k+2}, v_k) \to 0$, compactness and connectedness of the parity cluster sets, the cluster
   point invariants $T_A^2(v_*) = v_*$, $(Q_{2s}(A; v_*) - H I) v_* = 0$, and
   $s + 1 \le m(A, v_*) \le 2 s$ (F3), plus odd-subsequence convergence from even-subsequence
   convergence.
3. **Concrete `Fin 3` witnesses**: explicit $3 \times 3$ diagonal witnesses separating genuine
   period-two oscillation at $s = 2$ with grade $3$ from immediate collapse at grade $2 < 3$.

## Main declarations

- `Matrix.arnoldiResidualVec`, `Matrix.arnoldiResidualVec_def`,
  `Matrix.arnoldiResidualVec_zero_step`, `Matrix.arnoldiResidualVec_zero_vec`,
  `Matrix.arnoldiPoly`, `Matrix.arnoldiPoly_monic`, `Matrix.arnoldiPoly_natDegree`,
  `Matrix.arnoldiPoly_zero_step`, `Matrix.arnoldiPoly_zero_vec`,
  `Matrix.aeval_arnoldiPoly_eq_arnoldiResidualVec`, `Matrix.inner_aeval_arnoldiPoly_eq_zero`,
  `Matrix.arnoldiPoly_orthog_degreeLT`, `Matrix.arnoldiPoly_eq_of_orthog`,
  `Matrix.norm_arnoldiResidualVec_le_of_monic`, `Matrix.norm_arnoldiResidualVec_le_opNorm_pow`,
  `Matrix.arnoldiResidualVec_ne_zero_of_succ_le`, `Matrix.arnoldiPoly_coeff_gram_eq`,
  `Matrix.continuousAt_arnoldiPoly_coeff`, `Matrix.continuousAt_arnoldiPoly_eval`,
  `Matrix.continuousAt_aeval_arnoldiPoly`, `Matrix.continuousAt_arnoldiResidualVec`,
  `Matrix.arnoldiMap`, `Matrix.arnoldiMap_def`, `Matrix.arnoldiMap_zero`,
  `Matrix.arnoldiMap_eq_smul_aeval`, `Matrix.norm_arnoldiMap_eq_one_of_succ_le`,
  `Matrix.continuousAt_arnoldiMap`, `Matrix.IsHermitian.succ_le_krylovBreakdownIdx_arnoldiMap`,
  `Matrix.IsHermitian.krylovBreakdownIdx_arnoldiMap_le`,
  `Matrix.arnoldiDoublePoly`, `Matrix.arnoldiDoublePoly_def`,
  `Matrix.arnoldiDoublePoly_monic`, `Matrix.arnoldiDoublePoly_natDegree`.
- `Matrix.restartedArnoldiSeq`, `Matrix.restartedArnoldiSeq_def`,
  `Matrix.restartedArnoldiSeq_zero`, `Matrix.restartedArnoldiSeq_succ`,
  `Matrix.restartedArnoldiSeq_succ_eq_smul`, `Matrix.restartedArnoldiPoly`,
  `Matrix.restartedArnoldiPoly_def`, `Matrix.restartedArnoldiResidualSq`,
  `Matrix.restartedArnoldiResidualSq_def`, `Matrix.restartedArnoldiResidualSq_eq_krylovPolyInner`,
  `Matrix.IsHermitian.succ_le_krylovBreakdownIdx_restartedArnoldiSeq`,
  `Matrix.IsHermitian.norm_restartedArnoldiSeq_eq_one`,
  `Matrix.IsHermitian.restartedArnoldiResidualSq_pos`,
  `Matrix.IsHermitian.restartedArnoldiResidualSq_le_succ`,
  `Matrix.IsHermitian.restartedArnoldiResidualSq_mono`,
  `Matrix.IsHermitian.restartedArnoldiResidualSq_le_opNorm_pow`,
  `Matrix.IsHermitian.exists_tendsto_restartedArnoldiResidualSq`,
  `Matrix.IsHermitian.restartedArnoldiSeq_add_two_eq_of_residualSq_eq`,
  `Matrix.IsHermitian.restartedArnoldiSeq_periodic_of_residualSq_eq`,
  `Matrix.IsHermitian.tendsto_restartedArnoldiSeq_of_residualSq_eq`,
  `Matrix.IsHermitian.inner_restartedArnoldiSeq_add_two_eq`,
  `Matrix.IsHermitian.tendsto_dist_restartedArnoldiSeq_add_two`,
  `Matrix.IsHermitian.isConnected_mapClusterPt_even_restartedArnoldiSeq`,
  `Matrix.IsHermitian.isConnected_mapClusterPt_odd_restartedArnoldiSeq`,
  `Matrix.IsHermitian.isCompact_mapClusterPt_restartedArnoldiSeq`,
  `Matrix.IsHermitian.restartedArnoldi_clusterPt_spec`,
  `Matrix.IsHermitian.tendsto_odd_of_tendsto_even_restartedArnoldiSeq`.
- `Matrix.exists_restartedArnoldi_fin_three_witness`.

## References

* Vance Faber, Jarek Liesen, Jörg Liesen, Petr Tichý, *On the cyclic limiting behavior of the
  restarted Arnoldi algorithm for real symmetric matrices with restart length $s=2$*,
  arXiv:2610.16492 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial Topology

namespace Matrix

open scoped Matrix InnerProductSpace

/-! ### 1. Arnoldi projection polynomial, residual vector, and normalized Arnoldi map -/

section ArnoldiPolyAndMap
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $s$-step Arnoldi orthogonal projection residual vector
$(I - P_{\mathcal{K}_s(A, v)})(A^s v)$. -/
noncomputable def arnoldiResidualVec (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  (A.toEuclideanLin ^ s) v -
    (Module.End.krylovSubspace A.toEuclideanLin v s).starProjection ((A.toEuclideanLin ^ s) v)

/-- Definitional expansion of `Matrix.arnoldiResidualVec`. -/
theorem arnoldiResidualVec_def (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    A.arnoldiResidualVec s v = (A.toEuclideanLin ^ s) v -
      (Module.End.krylovSubspace A.toEuclideanLin v s).starProjection
        ((A.toEuclideanLin ^ s) v) := by
  rfl

/-- At `s = 0`, the Arnoldi residual vector equals `v`. -/
@[simp, grind =] theorem arnoldiResidualVec_zero_step (A : Matrix I I ℝ)
    (v : EuclideanSpace ℝ I) : A.arnoldiResidualVec 0 v = v := by
  simp [arnoldiResidualVec_def, Submodule.starProjection_bot]

/-- At `v = 0`, the Arnoldi residual vector vanishes. -/
@[simp, grind =] theorem arnoldiResidualVec_zero_vec (A : Matrix I I ℝ) (s : ℕ) :
    A.arnoldiResidualVec s 0 = 0 := by
  simp [arnoldiResidualVec_def]

/-- The monic degree-$s$ Arnoldi projection polynomial $P_s(X; v) = X^s - r$, where
$r \in \mathbb{R}[X]_{< s}$ represents the orthogonal projection of $A^s v$ onto
$\mathcal{K}_s(A, v)$ (chosen to be $0$ whenever the projection vanishes). -/
noncomputable def arnoldiPoly (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) : ℝ[X] :=
  let K : Submodule ℝ (EuclideanSpace ℝ I) := Module.End.krylovSubspace A.toEuclideanLin v s
  let proj : EuclideanSpace ℝ I := K.starProjection ((A.toEuclideanLin ^ s) v)
  let r : ℝ[X] :=
    if proj = 0 then 0
    else Classical.choose (Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp
      (Submodule.starProjection_apply_mem K ((A.toEuclideanLin ^ s) v)))
  Polynomial.X ^ s - r

private lemma arnoldiPoly_def (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    A.arnoldiPoly s v = Polynomial.X ^ s -
      (if (Module.End.krylovSubspace A.toEuclideanLin v s).starProjection
          ((A.toEuclideanLin ^ s) v) = 0
        then 0
        else Classical.choose (Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp
          (Submodule.starProjection_apply_mem
            (Module.End.krylovSubspace A.toEuclideanLin v s)
            ((A.toEuclideanLin ^ s) v)))) := by
  rfl

private lemma arnoldiPoly_remainder_spec (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    let r := Polynomial.X ^ s - A.arnoldiPoly s v
    r ∈ Polynomial.degreeLT ℝ s ∧
      aeval A.toEuclideanLin r v =
        (Module.End.krylovSubspace A.toEuclideanLin v s).starProjection
          ((A.toEuclideanLin ^ s) v) := by
  classical
  rw [arnoldiPoly_def]
  set K : Submodule ℝ (EuclideanSpace ℝ I) := Module.End.krylovSubspace A.toEuclideanLin v s
  set proj : EuclideanSpace ℝ I := K.starProjection ((A.toEuclideanLin ^ s) v)
  by_cases hproj : proj = 0
  · simp [proj, K, hproj]
  · have hchoose := Classical.choose_spec (Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp
      (Submodule.starProjection_apply_mem K ((A.toEuclideanLin ^ s) v)))
    simpa [K, proj, hproj, sub_sub_cancel] using hchoose

private lemma sub_X_pow_mem_degreeLT_of_monic {p : ℝ[X]} {s : ℕ} (hp : p.Monic)
    (hdeg : p.natDegree = s) : p - Polynomial.X ^ s ∈ Polynomial.degreeLT ℝ s := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : p - Polynomial.X ^ s = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0]
    refine Nat.cast_lt.mpr (Nat.lt_of_le_of_ne ?_ ?_)
    · refine Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_sub_le p (X ^ s)).trans ?_)
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdeg, Polynomial.degree_X_pow]
      exact max_le le_rfl le_rfl
    · intro heq
      have hcoeff : (p - Polynomial.X ^ s).coeff s = 0 := by
        rw [Polynomial.coeff_sub, ← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff,
          Polynomial.coeff_X_pow_self, sub_self]
      have hlead : (p - Polynomial.X ^ s).coeff (p - Polynomial.X ^ s).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [heq] at hlead
      exact hlead hcoeff

/-- `A.arnoldiPoly s v` is always monic. -/
theorem arnoldiPoly_monic (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    (A.arnoldiPoly s v).Monic := by
  have hr := (arnoldiPoly_remainder_spec A s v).1
  set r := Polynomial.X ^ s - A.arnoldiPoly s v
  have hsub : A.arnoldiPoly s v = Polynomial.X ^ s - r := by simp [r]
  have hlt : r.degree < (Polynomial.X ^ s : ℝ[X]).degree := by
    rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp hr
  rw [hsub, Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hlt]
  exact Polynomial.monic_X_pow s

/-- `A.arnoldiPoly s v` always has `natDegree = s`. -/
@[simp] theorem arnoldiPoly_natDegree (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    (A.arnoldiPoly s v).natDegree = s := by
  have hr := (arnoldiPoly_remainder_spec A s v).1
  set r := Polynomial.X ^ s - A.arnoldiPoly s v
  have hsub : A.arnoldiPoly s v = Polynomial.X ^ s - r := by simp [r]
  have hlt : r.degree < (Polynomial.X ^ s : ℝ[X]).degree := by
    rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp hr
  rw [hsub]
  have hdeg_eq : (Polynomial.X ^ s - r).degree = (Polynomial.X ^ s : ℝ[X]).degree :=
    Polynomial.degree_sub_eq_left_of_degree_lt hlt
  exact (Polynomial.natDegree_eq_of_degree_eq hdeg_eq).trans (Polynomial.natDegree_X_pow s)

/-- At `s = 0`, the Arnoldi projection polynomial equals `1`. -/
@[simp] theorem arnoldiPoly_zero_step (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    A.arnoldiPoly 0 v = 1 := by
  simp [arnoldiPoly_def, Submodule.starProjection_bot]

/-- At `v = 0`, the Arnoldi projection polynomial equals `X ^ s`. -/
@[simp] theorem arnoldiPoly_zero_vec (A : Matrix I I ℝ) (s : ℕ) :
    A.arnoldiPoly s 0 = Polynomial.X ^ s := by
  simp [arnoldiPoly_def]

/-- Evaluating `A.arnoldiPoly s v` at `A` on `v` produces `A.arnoldiResidualVec s v`. -/
theorem aeval_arnoldiPoly_eq_arnoldiResidualVec (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) :
    aeval A.toEuclideanLin (A.arnoldiPoly s v) v = A.arnoldiResidualVec s v := by
  have hr := (arnoldiPoly_remainder_spec A s v).2
  set r := Polynomial.X ^ s - A.arnoldiPoly s v
  have hpoly : A.arnoldiPoly s v = Polynomial.X ^ s - r := by simp [r]
  rw [hpoly, map_sub, LinearMap.sub_apply, aeval_X_pow, hr, arnoldiResidualVec_def]

/-- `aeval A.toEuclideanLin (A.arnoldiPoly s v) v` is orthogonal to `krylovSubspace A v s`. -/
theorem inner_aeval_arnoldiPoly_eq_zero (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I)
    {w : EuclideanSpace ℝ I} (hw : w ∈ Module.End.krylovSubspace A.toEuclideanLin v s) :
    ⟪aeval A.toEuclideanLin (A.arnoldiPoly s v) v, w⟫_ℝ = 0 := by
  rw [aeval_arnoldiPoly_eq_arnoldiResidualVec, arnoldiResidualVec_def]
  exact Submodule.starProjection_inner_eq_zero _ w hw

/-- `A.arnoldiPoly s v` is orthogonal to every polynomial of degree `< s` in `krylovPolyInner`. -/
theorem arnoldiPoly_orthog_degreeLT (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ s) :
    A.krylovPolyInner v (A.arnoldiPoly s v) q = 0 := by
  rw [krylovPolyInner_def]
  exact inner_aeval_arnoldiPoly_eq_zero A s v
    (Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩)

/-- Uniqueness of the Arnoldi projection polynomial when `s ≤ A.krylovBreakdownIdx v`. -/
theorem arnoldiPoly_eq_of_orthog {A : Matrix I I ℝ} {s : ℕ} {v : EuclideanSpace ℝ I}
    (hs : s ≤ A.krylovBreakdownIdx v) {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = s)
    (horth : ∀ q ∈ Polynomial.degreeLT ℝ s, A.krylovPolyInner v p q = 0) :
    A.arnoldiPoly s v = p := by
  let d : ℝ[X] := p - A.arnoldiPoly s v
  have hd_mem : d ∈ Polynomial.degreeLT ℝ s := by
    have h1 := sub_X_pow_mem_degreeLT_of_monic hp hdeg
    have h2 := (arnoldiPoly_remainder_spec A s v).1
    simpa [d, sub_add_sub_cancel] using Submodule.add_mem (Polynomial.degreeLT ℝ s) h1 h2
  have hd_inner : A.krylovPolyInner v d d = 0 := by
    nth_rw 1 [show d = p - A.arnoldiPoly s v from rfl]
    rw [sub_eq_add_neg, krylovPolyInner_add_left, krylovPolyInner_neg_left, horth d hd_mem,
      arnoldiPoly_orthog_degreeLT A s v hd_mem, neg_zero, add_zero]
  rw [krylovPolyInner_self_eq_norm_sq, sq_eq_zero_iff] at hd_inner
  have hd_norm0 : aeval A.toEuclideanLin d v = 0 := norm_eq_zero.mp (by simpa using hd_inner)
  have hd0 : d = 0 :=
    (le_krylovBreakdownIdx_iff_forall_aeval_ne_zero A v s).mp hs d hd_mem hd_norm0
  exact (sub_eq_zero.mp hd0).symm

/-- Minimal residual optimality of `A.arnoldiResidualVec s v` over all monic degree-`s`
polynomials. -/
theorem norm_arnoldiResidualVec_le_of_monic (A : Matrix I I ℝ) {s : ℕ} (v : EuclideanSpace ℝ I)
    {q : ℝ[X]} (hq : q.Monic) (hdeg : q.natDegree = s) :
    ‖A.arnoldiResidualVec s v‖ ≤ ‖aeval A.toEuclideanLin q v‖ := by
  let K := Module.End.krylovSubspace A.toEuclideanLin v s
  let w : EuclideanSpace ℝ I := -(aeval A.toEuclideanLin (q - Polynomial.X ^ s) v)
  have hw_mem : w ∈ K := by
    refine Submodule.neg_mem K ?_
    exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr
      ⟨q - Polynomial.X ^ s, sub_X_pow_mem_degreeLT_of_monic hq hdeg, rfl⟩
  have hdecomp : aeval A.toEuclideanLin q v =
      A.arnoldiResidualVec s v + (K.starProjection ((A.toEuclideanLin ^ s) v) - w) := by
    have hq_eq : q = Polynomial.X ^ s + (q - Polynomial.X ^ s) := by ring
    conv_lhs => rw [hq_eq, map_add, LinearMap.add_apply, aeval_X_pow]
    rw [arnoldiResidualVec_def]
    simp only [w]
    abel
  have horth :
      ⟪A.arnoldiResidualVec s v, K.starProjection ((A.toEuclideanLin ^ s) v) - w⟫_ℝ = 0 := by
    rw [arnoldiResidualVec_def]
    exact Submodule.starProjection_inner_eq_zero _ _
      (Submodule.sub_mem K (Submodule.starProjection_apply_mem K _) hw_mem)
  have hsq : ‖aeval A.toEuclideanLin q v‖ ^ 2 = ‖A.arnoldiResidualVec s v‖ ^ 2 +
      ‖K.starProjection ((A.toEuclideanLin ^ s) v) - w‖ ^ 2 := by
    rw [hdecomp, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (aeval A.toEuclideanLin q v))]
  exact Real.sqrt_le_sqrt (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _))

open scoped Matrix.Norms.L2Operator in
/-- Operator-norm bound `‖A.arnoldiResidualVec s v‖ ≤ ‖A‖ ^ s * ‖v‖`. -/
theorem norm_arnoldiResidualVec_le_opNorm_pow (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) :
    ‖A.arnoldiResidualVec s v‖ ≤ ‖A‖ ^ s * ‖v‖ := by
  have hmin := norm_arnoldiResidualVec_le_of_monic A v (Polynomial.monic_X_pow s)
    (Polynomial.natDegree_X_pow s)
  rw [aeval_X_pow] at hmin
  have hpow : ∀ k : ℕ, ‖(A.toEuclideanLin ^ k) v‖ ≤ ‖A‖ ^ k * ‖v‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, pow_succ', mul_assoc]
      exact (A.l2_opNorm_mulVec _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  exact hmin.trans (hpow s)

/-- Before breakdown (`s + 1 ≤ A.krylovBreakdownIdx v`), the Arnoldi residual vector is
nonzero. -/
theorem arnoldiResidualVec_ne_zero_of_succ_le {A : Matrix I I ℝ} {s : ℕ}
    {v : EuclideanSpace ℝ I} (hs : s + 1 ≤ A.krylovBreakdownIdx v) :
    A.arnoldiResidualVec s v ≠ 0 := by
  intro h0
  rw [← aeval_arnoldiPoly_eq_arnoldiResidualVec] at h0
  have hle := (krylovBreakdownIdx_le_of_aeval_eq_zero A v
    (A.arnoldiPoly_monic s v).ne_zero h0).trans_eq (A.arnoldiPoly_natDegree s v)
  omega

private lemma eq_sum_fin_of_mem_degreeLT_real {p : ℝ[X]} {k : ℕ}
    (hp : p ∈ Polynomial.degreeLT ℝ k) :
    p = ∑ j : Fin k, Polynomial.C (p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
  have hsum_range : (∑ j : Fin k, Polynomial.C (p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ)) =
      ∑ j ∈ Finset.range k, Polynomial.C (p.coeff j) * Polynomial.X ^ j :=
    Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (p.coeff j) * Polynomial.X ^ j) k
  rw [hsum_range]
  rcases eq_or_ne p 0 with rfl | hne
  · simp
  · have hdeg : (p.natDegree : WithBot ℕ) < k := by
      rw [← Polynomial.degree_eq_natDegree hne]
      exact Polynomial.mem_degreeLT.mp hp
    have h := Polynomial.as_sum_range' p k (Nat.cast_lt.mp hdeg)
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at h
    exact h

/-- Normal equations satisfied by the low-degree coefficients of `A.arnoldiPoly s v` against
the order-`s` Krylov Gram matrix `A.krylovGram s v`. -/
theorem arnoldiPoly_coeff_gram_eq (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    (A.krylovGram s v) *ᵥ (fun j : Fin s ↦ (A.arnoldiPoly s v).coeff (j : ℕ)) =
      -fun i : Fin s ↦ ⟪(A.toEuclideanLin ^ (i : ℕ)) v, (A.toEuclideanLin ^ s) v⟫_ℝ := by
  let p := A.arnoldiPoly s v
  have hp_sub : p - Polynomial.X ^ s ∈ Polynomial.degreeLT ℝ s :=
    sub_X_pow_mem_degreeLT_of_monic (A.arnoldiPoly_monic s v) (A.arnoldiPoly_natDegree s v)
  have hp_repr : p = Polynomial.X ^ s +
      ∑ j : Fin s, Polynomial.C (p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
    have hsum := eq_sum_fin_of_mem_degreeLT_real hp_sub
    have hcongr : ∑ j : Fin s, Polynomial.C ((p - Polynomial.X ^ s).coeff (j : ℕ)) *
          Polynomial.X ^ (j : ℕ) =
        ∑ j : Fin s, Polynomial.C (p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (fun h ↦ j.isLt.ne h),
        sub_zero]
    rw [← hcongr, ← hsum]
    ring
  ext i
  have horth : ⟪(A.toEuclideanLin ^ (i : ℕ)) v, aeval A.toEuclideanLin p v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_aeval_arnoldiPoly_eq_zero A s v
      (Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin v i.isLt)
  have haeval : aeval A.toEuclideanLin p v = (A.toEuclideanLin ^ s) v +
      ∑ j : Fin s, p.coeff (j : ℕ) • (A.toEuclideanLin ^ (j : ℕ)) v := by
    conv_lhs => rw [hp_repr]
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X_pow, LinearMap.add_apply,
      LinearMap.sum_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
  rw [haeval, inner_add_right, inner_sum] at horth
  simp only [inner_smul_right] at horth
  simp only [mulVec, dotProduct, krylovGram_apply, Pi.neg_apply]
  have hcomm : ∑ j : Fin s, ⟪(A.toEuclideanLin ^ (i : ℕ)) v,
      (A.toEuclideanLin ^ (j : ℕ)) v⟫_ℝ * p.coeff (j : ℕ) =
      ∑ j : Fin s, p.coeff (j : ℕ) *
        ⟪(A.toEuclideanLin ^ (i : ℕ)) v, (A.toEuclideanLin ^ (j : ℕ)) v⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcomm]
  linarith

/-- Continuity of the `j`-th coefficient of `A.arnoldiPoly s` at any vector `v` with
`s ≤ A.krylovBreakdownIdx v`. -/
theorem continuousAt_arnoldiPoly_coeff (A : Matrix I I ℝ) {s : ℕ} {v : EuclideanSpace ℝ I}
    (hs : s ≤ A.krylovBreakdownIdx v) (j : ℕ) :
    ContinuousAt (fun u ↦ (A.arnoldiPoly s u).coeff j) v := by
  by_cases hj : j < s
  · let jFin : Fin s := ⟨j, hj⟩
    let G : EuclideanSpace ℝ I → Matrix (Fin s) (Fin s) ℝ := A.krylovGram s
    let rhs : EuclideanSpace ℝ I → Fin s → ℝ :=
      fun u i ↦ -⟪(A.toEuclideanLin ^ (i : ℕ)) u, (A.toEuclideanLin ^ s) u⟫_ℝ
    have hG_pd : (G v).PosDef :=
      (posDef_krylovGram_iff_le_krylovBreakdownIdx A s v).mpr hs
    have hdet_ne : (G v).det ≠ 0 := hG_pd.det_pos.ne'
    have hG_cont : Continuous G := A.continuous_krylovGram s
    have hdet_cont : Continuous (fun u ↦ (G u).det) := hG_cont.matrix_det
    have hring_inv : ContinuousAt Ring.inverse (G v).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet_ne
    have hinv_cont : ContinuousAt (fun u ↦ (G u)⁻¹) v :=
      (continuousAt_matrix_inv (G v) hring_inv).comp hG_cont.continuousAt
    have hrhs_cont : Continuous rhs := by
      refine continuous_pi fun i ↦ ?_
      have hpow (m : ℕ) : Continuous (fun u : EuclideanSpace ℝ I ↦ (A.toEuclideanLin ^ m) u) :=
        LinearMap.continuous_of_finiteDimensional (A.toEuclideanLin ^ m)
      exact ((hpow i).inner (hpow s)).neg
    have hsol_cont : ContinuousAt (fun u ↦ ((G u)⁻¹ *ᵥ rhs u) jFin) v := by
      simp only [mulVec, dotProduct]
      refine tendsto_finsetSum _ fun l _ ↦ ContinuousAt.mul ?_ ?_
      · exact ((continuous_apply l).comp (continuous_apply jFin)).continuousAt.comp hinv_cont
      · exact (continuous_apply l).continuousAt.comp hrhs_cont.continuousAt
    have hev : ∀ᶠ u in 𝓝 v, ((G u)⁻¹ *ᵥ rhs u) jFin = (A.arnoldiPoly s u).coeff j := by
      filter_upwards [hdet_cont.continuousAt.eventually_ne hdet_ne] with u hu_det
      have hu_unit : IsUnit (G u).det := isUnit_iff_ne_zero.mpr hu_det
      have hgram := A.arnoldiPoly_coeff_gram_eq s u
      have hmul : (G u)⁻¹ *ᵥ (G u *ᵥ (fun l : Fin s ↦ (A.arnoldiPoly s u).coeff (l : ℕ))) =
          (G u)⁻¹ *ᵥ rhs u := congr_arg ((G u)⁻¹ *ᵥ ·) hgram
      rw [mulVec_mulVec, nonsing_inv_mul (G u) hu_unit, one_mulVec] at hmul
      exact (congr_fun hmul jFin).symm
    exact hsol_cont.congr hev
  · rcases eq_or_lt_of_le (Nat.le_of_not_lt hj) with hjs | hlt
    · subst hjs
      have hconst : (fun u ↦ (A.arnoldiPoly s u).coeff s) = fun _ ↦ (1 : ℝ) := by
        ext u
        nth_rw 2 [← A.arnoldiPoly_natDegree s u]
        rw [Polynomial.coeff_natDegree]
        exact (A.arnoldiPoly_monic s u).leadingCoeff
      rw [hconst]
      exact continuousAt_const
    · have hconst : (fun u ↦ (A.arnoldiPoly s u).coeff j) = fun _ ↦ (0 : ℝ) := by
        ext u
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (by simpa [A.arnoldiPoly_natDegree] using hlt)
      rw [hconst]
      exact continuousAt_const

/-- Continuity of `u ↦ (A.arnoldiPoly s u).eval x` at `v` when `s ≤ A.krylovBreakdownIdx v`. -/
theorem continuousAt_arnoldiPoly_eval (A : Matrix I I ℝ) {s : ℕ} {v : EuclideanSpace ℝ I}
    (hs : s ≤ A.krylovBreakdownIdx v) (x : ℝ) :
    ContinuousAt (fun u ↦ (A.arnoldiPoly s u).eval x) v := by
  have heq : (fun u ↦ (A.arnoldiPoly s u).eval x) =
      fun u ↦ ∑ j ∈ Finset.range (s + 1), (A.arnoldiPoly s u).coeff j * x ^ j := by
    ext u
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_eq_of_lt (A.arnoldiPoly_natDegree s u) (Nat.lt_succ_self s)), Nat.succ_eq_add_one]
  rw [heq]
  exact tendsto_finsetSum _ fun j _ ↦
    (A.continuousAt_arnoldiPoly_coeff hs j).mul continuousAt_const

/-- Continuity of `u ↦ aeval A.toEuclideanLin (A.arnoldiPoly s u) u` at `v` when
`s ≤ A.krylovBreakdownIdx v`. -/
theorem continuousAt_aeval_arnoldiPoly (A : Matrix I I ℝ) {s : ℕ} {v : EuclideanSpace ℝ I}
    (hs : s ≤ A.krylovBreakdownIdx v) :
    ContinuousAt (fun u ↦ aeval A.toEuclideanLin (A.arnoldiPoly s u) u) v := by
  have heq : (fun u ↦ aeval A.toEuclideanLin (A.arnoldiPoly s u) u) =
      fun u ↦ ∑ j ∈ Finset.range (s + 1),
        (A.arnoldiPoly s u).coeff j • (A.toEuclideanLin ^ j) u := by
    ext u
    conv_lhs =>
      rw [Polynomial.as_sum_range' (A.arnoldiPoly s u) (s + 1)
        (by simp [A.arnoldiPoly_natDegree])]
    simp [map_sum, aeval_monomial, Algebra.algebraMap_eq_smul_one]
  rw [heq]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hpow : Continuous (fun u : EuclideanSpace ℝ I ↦ (A.toEuclideanLin ^ j) u) :=
    LinearMap.continuous_of_finiteDimensional (A.toEuclideanLin ^ j)
  exact (A.continuousAt_arnoldiPoly_coeff hs j).smul hpow.continuousAt

/-- Continuity of `u ↦ A.arnoldiResidualVec s u` at `v` when `s ≤ A.krylovBreakdownIdx v`. -/
theorem continuousAt_arnoldiResidualVec (A : Matrix I I ℝ) {s : ℕ} {v : EuclideanSpace ℝ I}
    (hs : s ≤ A.krylovBreakdownIdx v) :
    ContinuousAt (fun u ↦ A.arnoldiResidualVec s u) v := by
  simpa only [aeval_arnoldiPoly_eq_arnoldiResidualVec] using A.continuousAt_aeval_arnoldiPoly hs

/-- The normalized $s$-step Arnoldi map $T_A(v) = \|r_s(v)\|_2^{-1} r_s(v)$. -/
noncomputable def arnoldiMap (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I :=
  ‖A.arnoldiResidualVec s v‖⁻¹ • A.arnoldiResidualVec s v

/-- Definitional expansion of `Matrix.arnoldiMap`. -/
theorem arnoldiMap_def (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    A.arnoldiMap s v = ‖A.arnoldiResidualVec s v‖⁻¹ • A.arnoldiResidualVec s v := by
  rfl

/-- At `v = 0`, `A.arnoldiMap s 0 = 0`. -/
@[simp, grind =] theorem arnoldiMap_zero (A : Matrix I I ℝ) (s : ℕ) :
    A.arnoldiMap s 0 = 0 := by
  simp [arnoldiMap_def]

/-- Polynomial action formula for `A.arnoldiMap s v`. -/
theorem arnoldiMap_eq_smul_aeval (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    A.arnoldiMap s v =
      ‖A.arnoldiResidualVec s v‖⁻¹ • aeval A.toEuclideanLin (A.arnoldiPoly s v) v := by
  rw [arnoldiMap_def, aeval_arnoldiPoly_eq_arnoldiResidualVec]

/-- When `s + 1 ≤ A.krylovBreakdownIdx v`, `A.arnoldiMap s v` has unit Euclidean norm. -/
theorem norm_arnoldiMap_eq_one_of_succ_le {A : Matrix I I ℝ} {s : ℕ} {v : EuclideanSpace ℝ I}
    (hs : s + 1 ≤ A.krylovBreakdownIdx v) :
    ‖A.arnoldiMap s v‖ = 1 := by
  have hne : ‖A.arnoldiResidualVec s v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (arnoldiResidualVec_ne_zero_of_succ_le hs)
  rw [arnoldiMap_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]

/-- Continuity of `A.arnoldiMap s` at any vector `v` with `s + 1 ≤ A.krylovBreakdownIdx v`. -/
theorem continuousAt_arnoldiMap (A : Matrix I I ℝ) {s : ℕ} {v : EuclideanSpace ℝ I}
    (hs : s + 1 ≤ A.krylovBreakdownIdx v) :
    ContinuousAt (A.arnoldiMap s) v := by
  have hres := A.continuousAt_arnoldiResidualVec (Nat.le_of_succ_le hs)
  have hne : ‖A.arnoldiResidualVec s v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (arnoldiResidualVec_ne_zero_of_succ_le hs)
  change ContinuousAt (fun u ↦ ‖A.arnoldiResidualVec s u‖⁻¹ • A.arnoldiResidualVec s u) v
  exact (hres.norm.inv₀ hne).smul hres

/-- For real symmetric `A` and `1 ≤ s`, the Arnoldi map preserves the Krylov grade lower bound
`s + 1 ≤ m(A, v)`. -/
theorem IsHermitian.succ_le_krylovBreakdownIdx_arnoldiMap {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v : EuclideanSpace ℝ I} (hv : s + 1 ≤ A.krylovBreakdownIdx v) :
    s + 1 ≤ A.krylovBreakdownIdx (A.arnoldiMap s v) := by
  classical
  have hne_vec : A.arnoldiResidualVec s v ≠ 0 := arnoldiResidualVec_ne_zero_of_succ_le hv
  have hne_c : ‖A.arnoldiResidualVec s v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne_vec)
  rw [arnoldiMap_eq_smul_aeval, krylovBreakdownIdx_smul_of_ne_zero _ _ hne_c,
    hA.krylovBreakdownIdx_eq_card_activeEigenvalues]
  let p := A.arnoldiPoly s v
  let T := hA.activeEigenvalues (aeval A.toEuclideanLin p v)
  change s + 1 ≤ T.card
  by_contra! hle
  have hle' : T.card ≤ s := Nat.lt_succ_iff.mp hle
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
    have hcard0 : A.krylovBreakdownIdx (aeval A.toEuclideanLin p v) = 0 := by
      rw [hA.krylovBreakdownIdx_eq_card_activeEigenvalues]
      dsimp only [T] at hT_empty
      rw [hT_empty, Finset.card_empty]
    have hzero : aeval A.toEuclideanLin p v = 0 := (krylovBreakdownIdx_eq_zero_iff A _).mp hcard0
    rw [aeval_arnoldiPoly_eq_arnoldiResidualVec] at hzero
    exact hne_vec hzero
  obtain ⟨ν, hν⟩ := hT_ne
  let T' := T.erase ν
  let r : ℝ[X] := ∏ μ ∈ T', (Polynomial.X - Polynomial.C μ)
  have hr_monic : r.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hr_deg : r.natDegree = T'.card := by
    simp [r]
  have hT'_lt : T'.card < s := by
    have hcard_erase : T'.card = T.card - 1 := Finset.card_erase_of_mem hν
    omega
  have hr_mem : r ∈ Polynomial.degreeLT ℝ s := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hr_monic.ne_zero, hr_deg]
    exact Nat.cast_lt.mpr hT'_lt
  have horth : A.krylovPolyInner v p r = 0 := A.arnoldiPoly_orthog_degreeLT s v hr_mem
  rw [krylovPolyInner_def, hA.inner_aeval_toEuclideanLin_eq_sum] at horth
  have hν_act : ν ∈ hA.activeEigenvalues v ∧ p.eval ν ≠ 0 :=
    (hA.mem_activeEigenvalues_aeval_iff p v ν).mp hν
  have hsum : ∑ μ ∈ hA.spectrumFinset, p.eval μ * r.eval μ * ‖hA.eigenProjection μ v‖ ^ 2 =
      p.eval ν * r.eval ν * ‖hA.eigenProjection ν v‖ ^ 2 := by
    refine Finset.sum_eq_single ν (fun μ _ hμν ↦ ?_) (fun hnot ↦ ?_)
    · by_cases hμT : μ ∈ T
      · have hμT' : μ ∈ T' := Finset.mem_erase.mpr ⟨hμν, hμT⟩
        have hr0 : r.eval μ = 0 := by
          dsimp only [r]
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hμT' (by simp)
        simp [hr0]
      · have hμ_act : ¬ (μ ∈ hA.activeEigenvalues v ∧ p.eval μ ≠ 0) := fun h ↦
          hμT ((hA.mem_activeEigenvalues_aeval_iff p v μ).mpr h)
        by_cases hproj : hA.eigenProjection μ v = 0
        · simp [hproj]
        · have hp0 : p.eval μ = 0 := by
            by_contra hpne
            exact hμ_act ⟨(hA.mem_activeEigenvalues_iff v μ).mpr hproj, hpne⟩
          simp [hp0]
    · exact absurd (hA.activeEigenvalues_subset_spectrumFinset v hν_act.1) hnot
  rw [hsum] at horth
  have hrν : r.eval ν ≠ 0 := by
    dsimp only [r]
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro μ hμ
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact (Finset.mem_erase.mp hμ).1.symm
  have hprojν : ‖hA.eigenProjection ν v‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr ((hA.mem_activeEigenvalues_iff v ν).mp hν_act.1))
  exact mul_ne_zero (mul_ne_zero hν_act.2 hrν) hprojν horth

/-- For real symmetric `A`, the Arnoldi map never increases the Krylov breakdown index. -/
theorem IsHermitian.krylovBreakdownIdx_arnoldiMap_le {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (s : ℕ) (v : EuclideanSpace ℝ I) :
    A.krylovBreakdownIdx (A.arnoldiMap s v) ≤ A.krylovBreakdownIdx v := by
  by_cases hc : ‖A.arnoldiResidualVec s v‖⁻¹ = 0
  · simp [arnoldiMap_eq_smul_aeval, hc, (krylovBreakdownIdx_eq_zero_iff A 0).mpr rfl]
  · rw [arnoldiMap_eq_smul_aeval, krylovBreakdownIdx_smul_of_ne_zero _ _ hc,
      hA.krylovBreakdownIdx_eq_card_activeEigenvalues,
      hA.krylovBreakdownIdx_eq_card_activeEigenvalues]
    exact Finset.card_le_card (hA.activeEigenvalues_aeval_subset _ _)

/-- The two-step Arnoldi product polynomial $Q_{2s}(X; v) = P_s(X; T_A(v)) P_s(X; v)$. -/
noncomputable def arnoldiDoublePoly (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) : ℝ[X] :=
  A.arnoldiPoly s (A.arnoldiMap s v) * A.arnoldiPoly s v

/-- Definitional expansion of `Matrix.arnoldiDoublePoly`. -/
theorem arnoldiDoublePoly_def (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    A.arnoldiDoublePoly s v = A.arnoldiPoly s (A.arnoldiMap s v) * A.arnoldiPoly s v := by
  rfl

/-- `A.arnoldiDoublePoly s v` is always monic. -/
theorem arnoldiDoublePoly_monic (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    (A.arnoldiDoublePoly s v).Monic :=
  (A.arnoldiPoly_monic s (A.arnoldiMap s v)).mul (A.arnoldiPoly_monic s v)

/-- `A.arnoldiDoublePoly s v` always has `natDegree = 2 * s`. -/
theorem arnoldiDoublePoly_natDegree (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    (A.arnoldiDoublePoly s v).natDegree = 2 * s := by
  rw [arnoldiDoublePoly_def,
    (A.arnoldiPoly_monic s (A.arnoldiMap s v)).natDegree_mul' (A.arnoldiPoly_monic s v).ne_zero,
    A.arnoldiPoly_natDegree, A.arnoldiPoly_natDegree, two_mul]

end ArnoldiPolyAndMap

/-! ### 2. Iterated Restarted Arnoldi Sequence and Facts (F1), (F2), (F3) -/

section RestartedArnoldiSeqDefs
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $k$-th vector $v_k = T_A^k(v_0)$ of the restarted Arnoldi iteration. -/
noncomputable def restartedArnoldiSeq (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) : EuclideanSpace ℝ I :=
  (A.arnoldiMap s)^[k] v₀

/-- Definitional expansion of `Matrix.restartedArnoldiSeq`. -/
theorem restartedArnoldiSeq_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    A.restartedArnoldiSeq s v₀ k = (A.arnoldiMap s)^[k] v₀ := by
  rfl

/-- Step `0` of `Matrix.restartedArnoldiSeq` equals `v₀`. -/
@[simp] theorem restartedArnoldiSeq_zero (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) :
    A.restartedArnoldiSeq s v₀ 0 = v₀ := by
  rfl

/-- Step `k + 1` of `Matrix.restartedArnoldiSeq` applies `A.arnoldiMap s`. -/
@[simp] theorem restartedArnoldiSeq_succ (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    A.restartedArnoldiSeq s v₀ (k + 1) = A.arnoldiMap s (A.restartedArnoldiSeq s v₀ k) :=
  Function.iterate_succ_apply' (A.arnoldiMap s) k v₀

/-- The $s$-step Arnoldi projection polynomial $p_k = P_s(\cdot; v_k)$ at step $k$. -/
noncomputable def restartedArnoldiPoly (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) : ℝ[X] :=
  A.arnoldiPoly s (A.restartedArnoldiSeq s v₀ k)

/-- Definitional expansion of `Matrix.restartedArnoldiPoly`. -/
theorem restartedArnoldiPoly_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    A.restartedArnoldiPoly s v₀ k = A.arnoldiPoly s (A.restartedArnoldiSeq s v₀ k) := by
  rfl

/-- The squared Arnoldi residual norm $H_k = \|P_s(A; v_k) v_k\|_2^2$ at step $k$. -/
noncomputable def restartedArnoldiResidualSq (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  ‖A.arnoldiResidualVec s (A.restartedArnoldiSeq s v₀ k)‖ ^ 2

/-- Definitional expansion of `Matrix.restartedArnoldiResidualSq`. -/
theorem restartedArnoldiResidualSq_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    A.restartedArnoldiResidualSq s v₀ k =
      ‖A.arnoldiResidualVec s (A.restartedArnoldiSeq s v₀ k)‖ ^ 2 := by
  rfl

/-- Polynomial-inner-product representation of `Matrix.restartedArnoldiResidualSq`. -/
theorem restartedArnoldiResidualSq_eq_krylovPolyInner (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    A.restartedArnoldiResidualSq s v₀ k =
      A.krylovPolyInner (A.restartedArnoldiSeq s v₀ k)
        (A.restartedArnoldiPoly s v₀ k) (A.restartedArnoldiPoly s v₀ k) := by
  rw [restartedArnoldiResidualSq_def, restartedArnoldiPoly_def,
    krylovPolyInner_self_eq_norm_sq, aeval_arnoldiPoly_eq_arnoldiResidualVec]
  simp

/-- Explicit scalar-normalized formula for `A.restartedArnoldiSeq s v₀ (k + 1)`. -/
theorem restartedArnoldiSeq_succ_eq_smul (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    A.restartedArnoldiSeq s v₀ (k + 1) =
      (Real.sqrt (A.restartedArnoldiResidualSq s v₀ k))⁻¹ •
        aeval A.toEuclideanLin (A.restartedArnoldiPoly s v₀ k)
          (A.restartedArnoldiSeq s v₀ k) := by
  rw [restartedArnoldiSeq_succ, arnoldiMap_eq_smul_aeval, restartedArnoldiResidualSq_def,
    Real.sqrt_sq (norm_nonneg _), restartedArnoldiPoly_def]

end RestartedArnoldiSeqDefs

section RestartedArnoldiFLT
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every iterate of the restarted Arnoldi sequence maintains grade `≥ s + 1`. -/
theorem IsHermitian.succ_le_krylovBreakdownIdx_restartedArnoldiSeq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I}
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) :
    s + 1 ≤ A.krylovBreakdownIdx (A.restartedArnoldiSeq s v₀ k) := by
  induction k with
  | zero => simpa using hv₀_grade
  | succ k ih =>
    rw [restartedArnoldiSeq_succ]
    exact hA.succ_le_krylovBreakdownIdx_arnoldiMap hs ih

/-- Every squared residual `H_k = A.restartedArnoldiResidualSq s v₀ k` is strictly positive. -/
theorem IsHermitian.restartedArnoldiResidualSq_pos {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I}
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) :
    0 < A.restartedArnoldiResidualSq s v₀ k := by
  rw [restartedArnoldiResidualSq_def]
  exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr (arnoldiResidualVec_ne_zero_of_succ_le
    (hA.succ_le_krylovBreakdownIdx_restartedArnoldiSeq hs hv₀_grade k)))

/-- Every iterate of the restarted Arnoldi sequence has unit Euclidean norm. -/
theorem IsHermitian.norm_restartedArnoldiSeq_eq_one {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) :
    ‖A.restartedArnoldiSeq s v₀ k‖ = 1 := by
  cases k with
  | zero => simpa using hv₀_norm
  | succ k =>
    rw [restartedArnoldiSeq_succ]
    exact norm_arnoldiMap_eq_one_of_succ_le
      (hA.succ_le_krylovBreakdownIdx_restartedArnoldiSeq hs hv₀_grade k)

/-- Fact (F3) inner-product identity: $\langle v_{k+2}, v_k \rangle = \sqrt{H_k / H_{k+1}}$. -/
theorem IsHermitian.inner_restartedArnoldiSeq_add_two_eq {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I}
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) :
    ⟪A.restartedArnoldiSeq s v₀ (k + 2), A.restartedArnoldiSeq s v₀ k⟫_ℝ =
      Real.sqrt (A.restartedArnoldiResidualSq s v₀ k /
        A.restartedArnoldiResidualSq s v₀ (k + 1)) := by
  let v := A.restartedArnoldiSeq s v₀
  let p := A.restartedArnoldiPoly s v₀
  let H := A.restartedArnoldiResidualSq s v₀
  have hHk : 0 < H k := hA.restartedArnoldiResidualSq_pos hs hv₀_grade k
  have hdiff_mem : p (k + 1) - p k ∈ Polynomial.degreeLT ℝ s := by
    have h1 := sub_X_pow_mem_degreeLT_of_monic (A.arnoldiPoly_monic s (v (k + 1)))
      (A.arnoldiPoly_natDegree s (v (k + 1)))
    have h2 := sub_X_pow_mem_degreeLT_of_monic (A.arnoldiPoly_monic s (v k))
      (A.arnoldiPoly_natDegree s (v k))
    simpa [p, v, restartedArnoldiPoly_def] using Submodule.sub_mem (Polynomial.degreeLT ℝ s) h1 h2
  have horth_diff : A.krylovPolyInner (v k) (p k) (p (k + 1) - p k) = 0 :=
    A.arnoldiPoly_orthog_degreeLT s (v k) hdiff_mem
  have hinner_pk : ⟪aeval A.toEuclideanLin (p k) (v k),
      aeval A.toEuclideanLin (p (k + 1)) (v k)⟫_ℝ = H k := by
    have hsub_eq : A.krylovPolyInner (v k) (p k) (p (k + 1)) -
        A.krylovPolyInner (v k) (p k) (p k) = 0 := by
      simpa [krylovPolyInner_def, map_sub, inner_sub_right] using horth_diff
    rw [sub_eq_zero, ← A.restartedArnoldiResidualSq_eq_krylovPolyInner s v₀ k] at hsub_eq
    simpa [krylovPolyInner_def, p, v, H] using hsub_eq
  have hvk1 : v (k + 1) = (Real.sqrt (H k))⁻¹ • aeval A.toEuclideanLin (p k) (v k) :=
    A.restartedArnoldiSeq_succ_eq_smul s v₀ k
  have hvk2 : v (k + 2) = (Real.sqrt (H (k + 1)))⁻¹ •
      aeval A.toEuclideanLin (p (k + 1)) (v (k + 1)) :=
    A.restartedArnoldiSeq_succ_eq_smul s v₀ (k + 1)
  have hsymm : ⟪aeval A.toEuclideanLin (p (k + 1)) (v (k + 1)), v k⟫_ℝ =
      ⟪v (k + 1), aeval A.toEuclideanLin (p (k + 1)) (v k)⟫_ℝ := by
    have hinner1 : ⟪aeval A.toEuclideanLin (p (k + 1)) (aeval A.toEuclideanLin (p k) (v k)),
        v k⟫_ℝ = ⟪aeval A.toEuclideanLin (p k) (v k),
        aeval A.toEuclideanLin (p (k + 1)) (v k)⟫_ℝ := by
      have h1 := hA.krylovPolyInner_mul_left (v k) (p k) (p (k + 1)) 1
      rw [mul_comm (p k) (p (k + 1)), mul_one] at h1
      simpa [krylovPolyInner_def, map_mul, Module.End.mul_eq_comp] using h1
    rw [hvk1, map_smul, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial, hinner1]
  have hstep1 : ⟪v (k + 2), v k⟫_ℝ =
      (Real.sqrt (H (k + 1)))⁻¹ * ((Real.sqrt (H k))⁻¹ * H k) := by
    rw [hvk2, inner_smul_left, starRingEnd_apply, star_trivial, hsymm, hvk1, inner_smul_left,
      starRingEnd_apply, star_trivial, hinner_pk]
  have hsqrt_k : (Real.sqrt (H k))⁻¹ * H k = Real.sqrt (H k) := by
    have hs_pos : Real.sqrt (H k) ≠ 0 := (Real.sqrt_pos.mpr hHk).ne'
    calc
      (Real.sqrt (H k))⁻¹ * H k
          = (Real.sqrt (H k))⁻¹ * (Real.sqrt (H k) * Real.sqrt (H k)) := by
            rw [Real.mul_self_sqrt hHk.le]
      _ = Real.sqrt (H k) := by field_simp [hs_pos]
  rw [hstep1, hsqrt_k, ← div_eq_inv_mul, Real.sqrt_div hHk.le]

/-- Fact (F1) step monotonicity: $H_k \le H_{k+1}$ for every $k \in \mathbb{N}$. -/
theorem IsHermitian.restartedArnoldiResidualSq_le_succ {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) :
    A.restartedArnoldiResidualSq s v₀ k ≤ A.restartedArnoldiResidualSq s v₀ (k + 1) := by
  have hHk1 : 0 < A.restartedArnoldiResidualSq s v₀ (k + 1) :=
    hA.restartedArnoldiResidualSq_pos hs hv₀_grade (k + 1)
  have hinner := hA.inner_restartedArnoldiSeq_add_two_eq hs hv₀_grade k
  have hcs : ⟪A.restartedArnoldiSeq s v₀ (k + 2), A.restartedArnoldiSeq s v₀ k⟫_ℝ ≤ 1 := by
    have hnorm2 := hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade (k + 2)
    have hnorm0 := hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade k
    have hle := real_inner_le_norm (A.restartedArnoldiSeq s v₀ (k + 2))
      (A.restartedArnoldiSeq s v₀ k)
    rwa [hnorm2, hnorm0, mul_one] at hle
  rw [hinner, Real.sqrt_le_one] at hcs
  exact (div_le_one hHk1).mp hcs

/-- Fact (F1) global monotonicity of `k ↦ A.restartedArnoldiResidualSq s v₀ k`. -/
theorem IsHermitian.restartedArnoldiResidualSq_mono {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) :
    Monotone (A.restartedArnoldiResidualSq s v₀) :=
  monotone_nat_of_le_succ (hA.restartedArnoldiResidualSq_le_succ hs hv₀_norm hv₀_grade)

open scoped Matrix.Norms.L2Operator in
/-- Fact (F1) uniform upper bound: $H_k \le \|A\|_{2 \to 2}^{2s}$. -/
theorem IsHermitian.restartedArnoldiResidualSq_le_opNorm_pow {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) :
    A.restartedArnoldiResidualSq s v₀ k ≤ ‖A‖ ^ (2 * s) := by
  rw [restartedArnoldiResidualSq_def]
  have hle := A.norm_arnoldiResidualVec_le_opNorm_pow s (A.restartedArnoldiSeq s v₀ k)
  rw [hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade k, mul_one] at hle
  have hsq : ‖A.arnoldiResidualVec s (A.restartedArnoldiSeq s v₀ k)‖ ^ 2 ≤ (‖A‖ ^ s) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hle)
  exact hsq.trans_eq (by rw [← pow_mul, mul_comm s 2])

/-- Fact (F1) convergence: `H_k` increases to a strictly positive limit `H > 0`. -/
theorem IsHermitian.exists_tendsto_restartedArnoldiResidualSq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) :
    ∃ H > 0, Tendsto (A.restartedArnoldiResidualSq s v₀) atTop (𝓝 H) ∧
      ∀ k : ℕ, A.restartedArnoldiResidualSq s v₀ k ≤ H := by
  open scoped Matrix.Norms.L2Operator in
  have hbdd : BddAbove (Set.range (A.restartedArnoldiResidualSq s v₀)) :=
    ⟨‖A‖ ^ (2 * s), by rintro _ ⟨k, rfl⟩; exact
      hA.restartedArnoldiResidualSq_le_opNorm_pow hs hv₀_norm hv₀_grade k⟩
  let H : ℝ := ⨆ k : ℕ, A.restartedArnoldiResidualSq s v₀ k
  have hle : ∀ k : ℕ, A.restartedArnoldiResidualSq s v₀ k ≤ H := fun k ↦ le_ciSup hbdd k
  have hH_pos : 0 < H :=
    (hA.restartedArnoldiResidualSq_pos hs hv₀_grade 0).trans_le (hle 0)
  exact ⟨H, hH_pos,
    tendsto_atTop_ciSup (hA.restartedArnoldiResidualSq_mono hs hv₀_norm hv₀_grade) hbdd, hle⟩

/-- Fact (F2) step locking: if $H_{k+1} = H_k$, then $v_{k+2} = v_k$. -/
theorem IsHermitian.restartedArnoldiSeq_add_two_eq_of_residualSq_eq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) {k : ℕ}
    (heq : A.restartedArnoldiResidualSq s v₀ (k + 1) = A.restartedArnoldiResidualSq s v₀ k) :
    A.restartedArnoldiSeq s v₀ (k + 2) = A.restartedArnoldiSeq s v₀ k := by
  have hHk : 0 < A.restartedArnoldiResidualSq s v₀ k :=
    hA.restartedArnoldiResidualSq_pos hs hv₀_grade k
  have hinner := hA.inner_restartedArnoldiSeq_add_two_eq hs hv₀_grade k
  rw [heq, div_self hHk.ne', Real.sqrt_one] at hinner
  have hnorm2 := hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade (k + 2)
  have hnorm0 := hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade k
  have hsq : ‖A.restartedArnoldiSeq s v₀ (k + 2) - A.restartedArnoldiSeq s v₀ k‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm2, hnorm0, hinner]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Fact (F2) tail periodicity: if $H_{k+1} = H_k$, then $v_{m+2} = v_m$ for all $m \ge k$. -/
theorem IsHermitian.restartedArnoldiSeq_periodic_of_residualSq_eq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) {k : ℕ}
    (heq : A.restartedArnoldiResidualSq s v₀ (k + 1) = A.restartedArnoldiResidualSq s v₀ k)
    {m : ℕ} (hm : k ≤ m) :
    A.restartedArnoldiSeq s v₀ (m + 2) = A.restartedArnoldiSeq s v₀ m := by
  induction m, hm using Nat.le_induction with
  | base => exact hA.restartedArnoldiSeq_add_two_eq_of_residualSq_eq hs hv₀_norm hv₀_grade heq
  | succ m _ ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, restartedArnoldiSeq_succ,
      restartedArnoldiSeq_succ (k := m), ih]

/-- Fact (F2) convergence: if $H_{k+1} = H_k$ for some $k$, both parity subsequences $(v_{2j})$
and $(v_{2j+1})$ are eventually constant and hence convergent. -/
theorem IsHermitian.tendsto_restartedArnoldiSeq_of_residualSq_eq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀)
    (hex : ∃ k : ℕ, A.restartedArnoldiResidualSq s v₀ (k + 1) =
      A.restartedArnoldiResidualSq s v₀ k) :
    (∃ u₀ : EuclideanSpace ℝ I,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j)) atTop (𝓝 u₀)) ∧
      (∃ u₁ : EuclideanSpace ℝ I,
        Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + 1)) atTop (𝓝 u₁)) := by
  obtain ⟨k, heq⟩ := hex
  have hper : ∀ m ≥ k, ∀ n : ℕ,
      A.restartedArnoldiSeq s v₀ (m + 2 * n) = A.restartedArnoldiSeq s v₀ m := by
    intro m hm n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,
        hA.restartedArnoldiSeq_periodic_of_residualSq_eq hs hv₀_norm hv₀_grade heq
          (hm.trans (Nat.le_add_right m _)),
        ih]
  refine ⟨⟨A.restartedArnoldiSeq s v₀ (2 * k), ?_⟩,
    ⟨A.restartedArnoldiSeq s v₀ (2 * k + 1), ?_⟩⟩
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun j hj ↦ ?_⟩)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    change A.restartedArnoldiSeq s v₀ (2 * k) = A.restartedArnoldiSeq s v₀ (2 * (k + n))
    rw [Nat.mul_add, hper (2 * k) (by omega) n]
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun j hj ↦ ?_⟩)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    change A.restartedArnoldiSeq s v₀ (2 * k + 1) =
      A.restartedArnoldiSeq s v₀ (2 * (k + n) + 1)
    rw [show 2 * (k + n) + 1 = (2 * k + 1) + 2 * n by ring, hper (2 * k + 1) (by omega) n]

/-- Fact (F3) vanishing two-step distance: $\mathrm{dist}(v_{k+2}, v_k) \to 0$ as $k \to \infty$. -/
theorem IsHermitian.tendsto_dist_restartedArnoldiSeq_add_two {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) :
    Tendsto (fun k : ℕ ↦ dist (A.restartedArnoldiSeq s v₀ (k + 2))
      (A.restartedArnoldiSeq s v₀ k)) atTop (𝓝 0) := by
  obtain ⟨H, hH_pos, hH_lim, _⟩ :=
    hA.exists_tendsto_restartedArnoldiResidualSq hs hv₀_norm hv₀_grade
  have hdist_eq : (fun k : ℕ ↦ dist (A.restartedArnoldiSeq s v₀ (k + 2))
      (A.restartedArnoldiSeq s v₀ k)) =
      fun k : ℕ ↦ Real.sqrt (2 - 2 * Real.sqrt
        (A.restartedArnoldiResidualSq s v₀ k /
          A.restartedArnoldiResidualSq s v₀ (k + 1))) := by
    ext k
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
      hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade (k + 2),
      hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade k,
      hA.inner_restartedArnoldiSeq_add_two_eq hs hv₀_grade k]
    ring_nf
  rw [hdist_eq]
  have hH_shift : Tendsto (fun k : ℕ ↦ A.restartedArnoldiResidualSq s v₀ (k + 1))
      atTop (𝓝 H) := hH_lim.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun k : ℕ ↦ A.restartedArnoldiResidualSq s v₀ k /
      A.restartedArnoldiResidualSq s v₀ (k + 1)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ A.restartedArnoldiResidualSq s v₀ k /
        A.restartedArnoldiResidualSq s v₀ (k + 1)) atTop (𝓝 (H / H)) :=
      hH_lim.div hH_shift hH_pos.ne'
    simpa [div_self hH_pos.ne'] using hdiv
  have hlim : Tendsto (fun k : ℕ ↦ Real.sqrt (2 - 2 * Real.sqrt
      (A.restartedArnoldiResidualSq s v₀ k /
        A.restartedArnoldiResidualSq s v₀ (k + 1)))) atTop
      (𝓝 (Real.sqrt (2 - 2 * Real.sqrt 1))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hratio.sqrt)).sqrt
  simpa using hlim

private lemma tendsto_two_mul_add (r : ℕ) :
    Tendsto (fun j : ℕ ↦ 2 * j + r) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩

private lemma isConnected_mapClusterPt_restartedArnoldiSeq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (r : ℕ) :
    IsConnected {x : EuclideanSpace ℝ I |
      MapClusterPt x atTop (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + r))} := by
  refine Filter.isConnected_setOf_mapClusterPt_atTop (isCompact_sphere (0 : EuclideanSpace ℝ I) 1)
    (Eventually.of_forall fun j ↦ ?_) ?_
  · rw [Metric.mem_sphere, dist_zero_right]
    exact hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade (2 * j + r)
  · have hstep := (hA.tendsto_dist_restartedArnoldiSeq_add_two hs hv₀_norm hv₀_grade).comp
      (tendsto_two_mul_add r)
    refine hstep.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show 2 * (j + 1) + r = (2 * j + r) + 2 by ring]

/-- Fact (F3) connectedness of the cluster set of the even subsequence $(v_{2j})$. -/
theorem IsHermitian.isConnected_mapClusterPt_even_restartedArnoldiSeq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) :
    IsConnected {x : EuclideanSpace ℝ I |
      MapClusterPt x atTop (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j))} := by
  simpa using isConnected_mapClusterPt_restartedArnoldiSeq hA hs hv₀_norm hv₀_grade 0

/-- Fact (F3) connectedness of the cluster set of the odd subsequence $(v_{2j+1})$. -/
theorem IsHermitian.isConnected_mapClusterPt_odd_restartedArnoldiSeq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) :
    IsConnected {x : EuclideanSpace ℝ I |
      MapClusterPt x atTop (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + 1))} :=
  isConnected_mapClusterPt_restartedArnoldiSeq hA hs hv₀_norm hv₀_grade 1

/-- Fact (F3) compactness of the cluster set of $(v_{2j+r})$ for any phase shift `r : ℕ`. -/
theorem IsHermitian.isCompact_mapClusterPt_restartedArnoldiSeq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (r : ℕ) :
    IsCompact {x : EuclideanSpace ℝ I |
      MapClusterPt x atTop (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + r))} :=
  Filter.isCompact_setOf_mapClusterPt_atTop (isCompact_sphere (0 : EuclideanSpace ℝ I) 1)
    (Eventually.of_forall fun j ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade (2 * j + r))

private lemma eq_of_tendsto_of_mapClusterPt {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℕ → X} {a b : X} (ha : Tendsto f atTop (𝓝 a)) (hb : MapClusterPt b atTop f) :
    b = a := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hbU, haV, hdisj⟩ := t2_separation hne
  have hfreq : ∃ᶠ n in atTop, f n ∈ U :=
    mapClusterPt_iff_frequently.mp hb U (hU.mem_nhds hbU)
  have hev : ∀ᶠ n in atTop, f n ∈ V := ha.eventually (hV.mem_nhds haV)
  obtain ⟨n, hnU, hnV⟩ := (hfreq.and_eventually hev).exists
  exact Set.disjoint_left.mp hdisj hnU hnV

private lemma restartedArnoldi_clusterPt_grade {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (r : ℕ) {vStar : EuclideanSpace ℝ I}
    (hvStar : MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + r))) :
    s + 1 ≤ A.krylovBreakdownIdx vStar := by
  by_contra! hlt
  have hm_le : A.krylovBreakdownIdx vStar ≤ s := Nat.lt_succ_iff.mp hlt
  let S := hA.activeEigenvalues vStar
  have hS_card : S.card = A.krylovBreakdownIdx vStar :=
    (hA.krylovBreakdownIdx_eq_card_activeEigenvalues vStar).symm
  let q₀ : ℝ[X] := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hq₀_monic : q₀.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hq₀_deg : q₀.natDegree = S.card := by simp [q₀]
  have hq₀_eval : aeval A.toEuclideanLin q₀ vStar = 0 := by
    rw [hA.aeval_toEuclideanLin_eq_sum_eigenProjection]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases hμ : μ ∈ S
    · have hqμ : q₀.eval μ = 0 := by
        dsimp only [q₀]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hμ (by simp)
      rw [hqμ, zero_smul]
    · have hproj0 : hA.eigenProjection μ vStar = 0 := by
        by_contra hne; exact hμ ((hA.mem_activeEigenvalues_iff vStar μ).mpr hne)
      rw [hproj0, smul_zero]
  let q : ℝ[X] := Polynomial.X ^ (s - A.krylovBreakdownIdx vStar) * q₀
  have hq_monic : q.Monic := (Polynomial.monic_X_pow _).mul hq₀_monic
  have hq_deg : q.natDegree = s := by
    rw [Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_pow _) hq₀_monic.ne_zero,
      Polynomial.natDegree_X_pow, hq₀_deg, hS_card]
    omega
  have hq_eval : aeval A.toEuclideanLin q vStar = 0 := by
    rw [show q = Polynomial.X ^ (s - A.krylovBreakdownIdx vStar) * q₀ from rfl, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_apply, hq₀_eval, map_zero]
  have hH₀_pos : 0 < A.restartedArnoldiResidualSq s v₀ 0 :=
    hA.restartedArnoldiResidualSq_pos hs hv₀_grade 0
  have hcont_q : Continuous (fun w : EuclideanSpace ℝ I ↦ ‖aeval A.toEuclideanLin q w‖ ^ 2) :=
    ((LinearMap.continuous_of_finiteDimensional (aeval A.toEuclideanLin q)).norm).pow 2
  have hopen : {w : EuclideanSpace ℝ I | ‖aeval A.toEuclideanLin q w‖ ^ 2 <
      A.restartedArnoldiResidualSq s v₀ 0} ∈ 𝓝 vStar :=
    (hcont_q.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp [hq_eval, hH₀_pos])
  obtain ⟨j, hj⟩ := (mapClusterPt_iff_frequently.mp hvStar _ hopen).exists
  have hle_j := A.norm_arnoldiResidualVec_le_of_monic
    (A.restartedArnoldiSeq s v₀ (2 * j + r)) hq_monic hq_deg
  have hsq_j : A.restartedArnoldiResidualSq s v₀ (2 * j + r) ≤
      ‖aeval A.toEuclideanLin q (A.restartedArnoldiSeq s v₀ (2 * j + r))‖ ^ 2 := by
    rw [restartedArnoldiResidualSq_def]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact hle_j)
  have hmono := hA.restartedArnoldiResidualSq_mono hs hv₀_norm hv₀_grade (Nat.zero_le (2 * j + r))
  rw [Set.mem_ofPred_eq] at hj
  linarith [hj, hsq_j, hmono]

/-- Fact (F3) cluster-point characterization ([FLT, Theorems 3 and 5]): every cluster point
`vStar` of `(v_{2j + r})` satisfies `‖vStar‖ = 1`, `s + 1 ≤ A.krylovBreakdownIdx vStar`,
`(A.arnoldiMap s)^[2] vStar = vStar`,
`aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar - Polynomial.C H) vStar = 0`, and
`A.krylovBreakdownIdx vStar ≤ 2 * s`. -/
theorem IsHermitian.restartedArnoldi_clusterPt_spec {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) (r : ℕ) {vStar : EuclideanSpace ℝ I}
    (hvStar : MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + r)))
    {H : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq s v₀) atTop (𝓝 H)) :
    ‖vStar‖ = 1 ∧ s + 1 ≤ A.krylovBreakdownIdx vStar ∧
      (A.arnoldiMap s)^[2] vStar = vStar ∧
      aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar - Polynomial.C H) vStar = 0 ∧
      A.krylovBreakdownIdx vStar ≤ 2 * s := by
  let u : ℕ → EuclideanSpace ℝ I := fun j ↦ A.restartedArnoldiSeq s v₀ (2 * j + r)
  have hvStar_norm : ‖vStar‖ = 1 := by
    have hmem : vStar ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 :=
      Metric.isClosed_sphere.mem_of_mapClusterPt hvStar (Eventually.of_forall fun j ↦ by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hA.norm_restartedArnoldiSeq_eq_one hs hv₀_norm hv₀_grade (2 * j + r))
    rwa [Metric.mem_sphere, dist_zero_right] at hmem
  have hvStar_grade : s + 1 ≤ A.krylovBreakdownIdx vStar :=
    restartedArnoldi_clusterPt_grade hA hs hv₀_norm hv₀_grade r hvStar
  have hwStar_grade : s + 1 ≤ A.krylovBreakdownIdx (A.arnoldiMap s vStar) :=
    hA.succ_le_krylovBreakdownIdx_arnoldiMap hs hvStar_grade
  have hT_cont : ContinuousAt (fun w ↦ (A.arnoldiMap s)^[2] w) vStar := by
    change ContinuousAt (A.arnoldiMap s ∘ A.arnoldiMap s) vStar
    exact (A.continuousAt_arnoldiMap hwStar_grade).comp (A.continuousAt_arnoldiMap hvStar_grade)
  have hdist_u : Tendsto (fun j : ℕ ↦ dist ((A.arnoldiMap s)^[2] (u j)) (u j)) atTop (𝓝 0) := by
    have hstep := (hA.tendsto_dist_restartedArnoldiSeq_add_two hs hv₀_norm hv₀_grade).comp
      (tendsto_two_mul_add r)
    refine hstep.congr fun j ↦ ?_
    dsimp only [u, Function.comp_apply]
    rw [restartedArnoldiSeq_def, Nat.add_comm (2 * j + r) 2, Function.iterate_add_apply]
    nth_rw 2 [← restartedArnoldiSeq_def]
  have hfix : (A.arnoldiMap s)^[2] vStar = vStar :=
    Filter.eq_of_mapClusterPt_of_tendsto_dist hvStar hdist_u hT_cont
  have hres_sq_vStar : ‖A.arnoldiResidualVec s vStar‖ ^ 2 = H := by
    have hcont_res : ContinuousAt (fun w : EuclideanSpace ℝ I ↦ ‖A.arnoldiResidualVec s w‖ ^ 2)
        vStar := ((A.continuousAt_arnoldiResidualVec (Nat.le_of_succ_le hvStar_grade)).norm).pow 2
    have hclust_res : MapClusterPt (‖A.arnoldiResidualVec s vStar‖ ^ 2) atTop
        (fun j : ℕ ↦ A.restartedArnoldiResidualSq s v₀ (2 * j + r)) :=
      Filter.mapClusterPt_comp_of_continuousAt hvStar hcont_res
    exact eq_of_tendsto_of_mapClusterPt (hH.comp (tendsto_two_mul_add r)) hclust_res
  have hwStar_clust : MapClusterPt (A.arnoldiMap s vStar) atTop
      (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + (r + 1))) := by
    have hmap := Filter.mapClusterPt_comp_of_continuousAt hvStar
      (A.continuousAt_arnoldiMap hvStar_grade)
    simpa [u, ← restartedArnoldiSeq_succ, Nat.add_assoc] using hmap
  have hres_sq_wStar : ‖A.arnoldiResidualVec s (A.arnoldiMap s vStar)‖ ^ 2 = H := by
    have hcont_res : ContinuousAt (fun w : EuclideanSpace ℝ I ↦ ‖A.arnoldiResidualVec s w‖ ^ 2)
        (A.arnoldiMap s vStar) :=
      ((A.continuousAt_arnoldiResidualVec (Nat.le_of_succ_le hwStar_grade)).norm).pow 2
    have hclust_res : MapClusterPt (‖A.arnoldiResidualVec s (A.arnoldiMap s vStar)‖ ^ 2) atTop
        (fun j : ℕ ↦ A.restartedArnoldiResidualSq s v₀ (2 * j + (r + 1))) :=
      Filter.mapClusterPt_comp_of_continuousAt hwStar_clust hcont_res
    exact eq_of_tendsto_of_mapClusterPt (hH.comp (tendsto_two_mul_add (r + 1))) hclust_res
  have hH_pos : 0 < H := by
    rw [← hres_sq_vStar]
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr (arnoldiResidualVec_ne_zero_of_succ_le hvStar_grade))
  have hnorm_vStar : ‖A.arnoldiResidualVec s vStar‖ = Real.sqrt H := by
    rw [← hres_sq_vStar, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_wStar : ‖A.arnoldiResidualVec s (A.arnoldiMap s vStar)‖ = Real.sqrt H := by
    rw [← hres_sq_wStar, Real.sqrt_sq (norm_nonneg _)]
  have hdouble_eq : aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar) vStar = H • vStar := by
    have hiter2 : A.arnoldiMap s (A.arnoldiMap s vStar) = vStar := by
      simpa [Function.iterate_succ_apply'] using hfix
    have hstep1 : A.arnoldiMap s vStar =
        (Real.sqrt H)⁻¹ • aeval A.toEuclideanLin (A.arnoldiPoly s vStar) vStar := by
      rw [arnoldiMap_eq_smul_aeval, hnorm_vStar]
    have hstep2 : vStar =
        (Real.sqrt H)⁻¹ • aeval A.toEuclideanLin
          (A.arnoldiPoly s (A.arnoldiMap s vStar)) (A.arnoldiMap s vStar) := by
      conv_lhs => rw [← hiter2]
      rw [arnoldiMap_eq_smul_aeval, hnorm_wStar]
    have hdouble_smul :
        vStar = H⁻¹ • aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar) vStar := by
      calc
        vStar = (Real.sqrt H)⁻¹ • aeval A.toEuclideanLin
            (A.arnoldiPoly s (A.arnoldiMap s vStar))
            ((Real.sqrt H)⁻¹ • aeval A.toEuclideanLin (A.arnoldiPoly s vStar) vStar) := by
          rw [← hstep1]; exact hstep2
        _ = ((Real.sqrt H)⁻¹ * (Real.sqrt H)⁻¹) •
            aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar) vStar := by
          rw [map_smul, smul_smul, arnoldiDoublePoly_def, map_mul, Module.End.mul_eq_comp,
            LinearMap.comp_apply]
        _ = H⁻¹ • aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar) vStar := by
          rw [← mul_inv, Real.mul_self_sqrt hH_pos.le]
    calc
      aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar) vStar
          = H • (H⁻¹ • aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar) vStar) := by
            rw [smul_smul, mul_inv_cancel₀ hH_pos.ne', one_smul]
      _ = H • vStar := by rw [← hdouble_smul]
  have hQ_eval :
      aeval A.toEuclideanLin (A.arnoldiDoublePoly s vStar - Polynomial.C H) vStar = 0 := by
    rw [map_sub, LinearMap.sub_apply, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, hdouble_eq, sub_self]
  have hQ_lt : (Polynomial.C H).degree < (A.arnoldiDoublePoly s vStar).degree := by
    rw [Polynomial.degree_eq_natDegree (A.arnoldiDoublePoly_monic s vStar).ne_zero,
      A.arnoldiDoublePoly_natDegree]
    have h0_lt : (0 : WithBot ℕ) < ((2 * s : ℕ) : WithBot ℕ) := by
      rw [← Nat.cast_zero]
      exact Nat.cast_lt.mpr (by omega)
    exact Polynomial.degree_C_le.trans_lt h0_lt
  have hQ_monic : (A.arnoldiDoublePoly s vStar - Polynomial.C H).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hQ_lt]
    exact A.arnoldiDoublePoly_monic s vStar
  have hQ_deg : (A.arnoldiDoublePoly s vStar - Polynomial.C H).natDegree = 2 * s := by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_sub_eq_left_of_degree_lt hQ_lt),
      A.arnoldiDoublePoly_natDegree]
  have hle_2s : A.krylovBreakdownIdx vStar ≤ 2 * s :=
    (krylovBreakdownIdx_le_of_aeval_eq_zero A vStar hQ_monic.ne_zero hQ_eval).trans_eq hQ_deg
  exact ⟨hvStar_norm, hvStar_grade, hfix, hQ_eval, hle_2s⟩

/-- Fact (F3) odd convergence from even convergence: if $(v_{2j})$ converges to `vStar`, then
$(v_{2j+1})$ converges to `A.arnoldiMap s vStar`. -/
theorem IsHermitian.tendsto_odd_of_tendsto_even_restartedArnoldiSeq {A : Matrix I I ℝ}
    (hA : A.IsHermitian) {s : ℕ} (hs : 1 ≤ s) {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ A.krylovBreakdownIdx v₀) {vStar : EuclideanSpace ℝ I}
    (heven : Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j)) atTop (𝓝 vStar)) :
    Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + 1)) atTop
      (𝓝 (A.arnoldiMap s vStar)) := by
  obtain ⟨H, -, hH, -⟩ :=
    hA.exists_tendsto_restartedArnoldiResidualSq hs hv₀_norm hv₀_grade
  have hclust : MapClusterPt vStar atTop
      (fun j : ℕ ↦ A.restartedArnoldiSeq s v₀ (2 * j + 0)) := by
    simpa using heven.mapClusterPt
  have hvStar_grade : s + 1 ≤ A.krylovBreakdownIdx vStar :=
    (hA.restartedArnoldi_clusterPt_spec hs hv₀_norm hv₀_grade 0 hclust hH).2.1
  have hcont := (A.continuousAt_arnoldiMap hvStar_grade).tendsto.comp heven
  simpa [Function.comp_def, restartedArnoldiSeq_succ] using hcont

end RestartedArnoldiFLT

/-! ### 3. Concrete `Fin 3` non-vacuity and sharpness witnesses -/

section FinThreeWitness

private lemma aeval_diagonal_apply_real {n : ℕ} (d : Fin n → ℝ) (p : ℝ[X])
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (aeval (Matrix.diagonal d).toEuclideanLin p v) i = p.eval (d i) * v i := by
  have hpow : ∀ k : ℕ, ((Matrix.diagonal d).toEuclideanLin ^ k) v i = d i ^ k * v i := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      simp [toEuclideanLin, toLpLin_apply, mulVec_diagonal, ih]
      ring
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, add_mul]
  | monomial k c =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, one_mul, hpow k]
    ring

private lemma fin3_witness_step {σ : ℝ} (hσ : σ ^ 2 = 1) :
    let d₁ : Fin 3 → ℝ := ![-1, 0, 1]
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d₁
    let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ![1 / 2, t * Real.sqrt (1 / 2), 1 / 2]
    ‖u σ‖ = 1 ∧ A₁.krylovBreakdownIdx (u σ) = 3 ∧
      A₁.arnoldiPoly 2 (u σ) = Polynomial.X ^ 2 - Polynomial.C (1 / 2) ∧
      ‖A₁.arnoldiResidualVec 2 (u σ)‖ = 1 / 2 ∧
      A₁.arnoldiMap 2 (u σ) = u (-σ) := by
  intro d₁ A₁ u
  have hsqrt_sq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hσ_ne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hnorm_u : ‖u σ‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_three]
    have hval : (1 / 2 : ℝ) * (1 / 2) +
        (σ * Real.sqrt (1 / 2)) * (σ * Real.sqrt (1 / 2)) + (1 / 2) * (1 / 2) = 1 := by
      nlinarith [hσ, hsqrt_sq]
    simp only [RCLike.inner_apply, conj_trivial, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hval, Real.sqrt_one]
  have hgrade : A₁.krylovBreakdownIdx (u σ) = 3 := by
    refine le_antisymm ((krylovBreakdownIdx_le_card A₁ (u σ)).trans (by simp)) ?_
    rw [le_krylovBreakdownIdx_iff_forall_aeval_ne_zero]
    intro q hq hqv
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hqv
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hqv
    have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hqv
    simp only [A₁, d₁, aeval_diagonal_apply_real, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, u] at h0 h1 h2
    have hq0 : q.eval (-1) = 0 := (mul_eq_zero.mp h0).resolve_right (by norm_num)
    have hq1 : q.eval 0 = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hσ_ne hsqrt_pos.ne')
    have hq2 : q.eval 1 = 0 := (mul_eq_zero.mp h2).resolve_right (by norm_num)
    have hrepr : q = ∑ j : Fin 3, Polynomial.C (q.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) :=
      eq_sum_fin_of_mem_degreeLT_real hq
    rw [Fin.sum_univ_three] at hrepr
    have heval (x : ℝ) : q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 := by
      conv_lhs => rw [hrepr]; simp [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have e0 := heval (-1); have e1 := heval 0; have e2 := heval 1
    have hc0 : q.coeff 0 = 0 := by linarith
    have hc1 : q.coeff 1 = 0 := by linarith
    have hc2 : q.coeff 2 = 0 := by linarith
    rw [hrepr]; simp [hc0, hc1, hc2]
  let p : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (1 / 2)
  have hp_monic : p.Monic := by
    have hlt : (Polynomial.C (1 / 2 : ℝ)).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by norm_num)
    rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hlt]
    exact Polynomial.monic_X_pow 2
  have hp_deg : p.natDegree = 2 := by
    have hlt : (Polynomial.C (1 / 2 : ℝ)).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by norm_num)
    exact (Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_sub_eq_left_of_degree_lt hlt)).trans (Polynomial.natDegree_X_pow 2)
  have hp_poly : A₁.arnoldiPoly 2 (u σ) = p := by
    refine A₁.arnoldiPoly_eq_of_orthog (by omega) hp_monic hp_deg fun q hq ↦ ?_
    have hrepr : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
      have hsum := eq_sum_fin_of_mem_degreeLT_real hq
      rw [Fin.sum_univ_two] at hsum
      simpa using hsum
    rw [hrepr, krylovPolyInner_add_right, krylovPolyInner_def, krylovPolyInner_def,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [A₁]
    simp_rw [aeval_diagonal_apply_real]
    simp only [RCLike.inner_apply, conj_trivial, d₁, p, u, eval_sub, eval_pow, eval_X, eval_C,
      eval_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring_nf
    rw [hσ, hsqrt_sq]
    ring
  have hres_eq : A₁.arnoldiResidualVec 2 (u σ) = (1 / 2 : ℝ) • u (-σ) := by
    rw [← aeval_arnoldiPoly_eq_arnoldiResidualVec, hp_poly]
    apply WithLp.ofLp_injective 2
    ext i
    change (aeval (Matrix.diagonal d₁).toEuclideanLin p (u σ)) i = ((1 / 2 : ℝ) • u (-σ)) i
    rw [aeval_diagonal_apply_real]
    fin_cases i <;> simp [p, d₁, u] <;> ring
  have hnorm_u_neg : ‖u (-σ)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_three]
    have hval : (1 / 2 : ℝ) * (1 / 2) +
        (-σ * Real.sqrt (1 / 2)) * (-σ * Real.sqrt (1 / 2)) + (1 / 2) * (1 / 2) = 1 := by
      nlinarith [hσ, hsqrt_sq]
    simp only [RCLike.inner_apply, conj_trivial, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hval, Real.sqrt_one]
  have hnorm_res : ‖A₁.arnoldiResidualVec 2 (u σ)‖ = 1 / 2 := by
    rw [hres_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_u_neg, mul_one]
  have hmap : A₁.arnoldiMap 2 (u σ) = u (-σ) := by
    rw [arnoldiMap_def, hnorm_res, hres_eq, smul_smul]
    norm_num
  exact ⟨hnorm_u, hgrade, hp_poly, hnorm_res, hmap⟩

/-- Concrete `Fin 3` non-vacuity and sharpness witnesses for restarted Arnoldi at `s = 2`:
`A₁ = diag(-1, 0, 1)` with `v₁ = (1/2, 1/√2, 1/2)` attains full grade `3`, positive residual
`H₀ = 1/4`, and genuine period-`2` oscillation (`v₁ ≠ v₀` and `v_{k+2} = v_k` for all `k`),
whereas `A₂ = diag(1, 1, 3)` with unit vector `v₂ = (1/√3, 1/√3, 1/√3)` has grade `2 < 3` and
collapses identically at step `2`. -/
theorem exists_restartedArnoldi_fin_three_witness :
    ∃ (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      ‖v₁‖ = 1 ∧ A₁.krylovBreakdownIdx v₁ = 3 ∧
      0 < A₁.restartedArnoldiResidualSq 2 v₁ 0 ∧
      A₁.restartedArnoldiSeq 2 v₁ 1 ≠ v₁ ∧
      (∀ k : ℕ, A₁.restartedArnoldiSeq 2 v₁ (k + 2) = A₁.restartedArnoldiSeq 2 v₁ k) ∧
      ‖v₂‖ = 1 ∧ A₂.krylovBreakdownIdx v₂ = 2 ∧
      A₂.arnoldiResidualVec 2 v₂ = 0 ∧ A₂.arnoldiMap 2 v₂ = 0 := by
  let d₁ : Fin 3 → ℝ := ![-1, 0, 1]
  let d₂ : Fin 3 → ℝ := ![1, 1, 3]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d₁
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d₂
  let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ WithLp.toLp 2 ![1 / 2, t * Real.sqrt (1 / 2), 1 / 2]
  let v₁ : EuclideanSpace ℝ (Fin 3) := u 1
  let v₂ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  have hA₁ : A₁.IsHermitian := isHermitian_diagonal_of_self_adjoint d₁ (by ext i; simp)
  have hA₂ : A₂.IsHermitian := isHermitian_diagonal_of_self_adjoint d₂ (by ext i; simp)
  obtain ⟨hv₁_norm, hv₁_grade, -, hres₁, hmap_pos⟩ := fin3_witness_step (σ := 1) (by norm_num)
  obtain ⟨-, -, -, -, hmap_neg⟩ := fin3_witness_step (σ := -1) (by norm_num)
  have hH₀ : 0 < A₁.restartedArnoldiResidualSq 2 v₁ 0 := by
    rw [restartedArnoldiResidualSq_def, restartedArnoldiSeq_zero]
    simpa [v₁, u] using (by rw [hres₁]; norm_num : 0 < ‖A₁.arnoldiResidualVec 2 (u 1)‖ ^ 2)
  have hv₁_ne : A₁.restartedArnoldiSeq 2 v₁ 1 ≠ v₁ := by
    rw [restartedArnoldiSeq_succ, restartedArnoldiSeq_zero]
    change A₁.arnoldiMap 2 (u 1) ≠ u 1
    rw [hmap_pos]
    intro h
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h
    dsimp only [u, WithLp.ofLp_toLp] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hper : ∀ k : ℕ, A₁.restartedArnoldiSeq 2 v₁ (k + 2) = A₁.restartedArnoldiSeq 2 v₁ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, restartedArnoldiSeq_succ, restartedArnoldiSeq_zero]
      change A₁.arnoldiMap 2 (A₁.arnoldiMap 2 (u 1)) = u 1
      rw [hmap_pos, hmap_neg, neg_neg]
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by ring, restartedArnoldiSeq_succ,
        restartedArnoldiSeq_succ (k := k), ih]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv₂_norm : ‖v₂‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_three]
    have hval : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) +
        (1 / Real.sqrt 3) * (1 / Real.sqrt 3) +
        (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 := by
      field_simp [hsqrt3_pos.ne']
      linarith [hsqrt3_sq]
    simp only [RCLike.inner_apply, conj_trivial, v₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hval, Real.sqrt_one]
  let q₂ : ℝ[X] := (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3)
  have hq₂_monic : q₂.Monic :=
    (Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 3)
  have hq₂_deg : q₂.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 3),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hq₂_eval : aeval A₂.toEuclideanLin q₂ v₂ = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [A₂, WithLp.ofLp_zero, Pi.zero_apply]
    change (aeval (Matrix.diagonal d₂).toEuclideanLin q₂ v₂) i = 0
    rw [aeval_diagonal_apply_real]
    fin_cases i <;> simp [q₂, d₂]
  have hgrade₂_le : A₂.krylovBreakdownIdx v₂ ≤ 2 :=
    (krylovBreakdownIdx_le_of_aeval_eq_zero A₂ v₂ hq₂_monic.ne_zero hq₂_eval).trans_eq hq₂_deg
  have hgrade₂_ge : 2 ≤ A₂.krylovBreakdownIdx v₂ := by
    rw [le_krylovBreakdownIdx_iff_forall_aeval_ne_zero]
    intro p hp hpv
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hpv
    have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hpv
    simp only [A₂, d₂, aeval_diagonal_apply_real, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, v₂] at h0 h2
    have hp0 : p.eval 1 = 0 := (mul_eq_zero.mp h0).resolve_right (one_div_ne_zero hsqrt3_pos.ne')
    have hp2 : p.eval 3 = 0 := (mul_eq_zero.mp h2).resolve_right (one_div_ne_zero hsqrt3_pos.ne')
    have hrepr : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
      have hsum := eq_sum_fin_of_mem_degreeLT_real hp
      rw [Fin.sum_univ_two] at hsum
      simpa using hsum
    have heval (x : ℝ) : p.eval x = p.coeff 0 + p.coeff 1 * x := by
      conv_lhs => rw [hrepr]; simp [eval_add, eval_mul, eval_C, eval_X]
    have e0 := heval 1; have e2 := heval 3
    have hc0 : p.coeff 0 = 0 := by linarith
    have hc1 : p.coeff 1 = 0 := by linarith
    rw [hrepr]; simp [hc0, hc1]
  have hgrade₂ : A₂.krylovBreakdownIdx v₂ = 2 := le_antisymm hgrade₂_le hgrade₂_ge
  have hres₂ : A₂.arnoldiResidualVec 2 v₂ = 0 := by
    have hle := A₂.norm_arnoldiResidualVec_le_of_monic v₂ hq₂_monic hq₂_deg
    rw [hq₂_eval, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hmap₂ : A₂.arnoldiMap 2 v₂ = 0 := by
    rw [arnoldiMap_def, hres₂, smul_zero]
  exact ⟨A₁, A₂, v₁, v₂, hA₁, hA₂, hv₁_norm, hv₁_grade, hH₀, hv₁_ne, hper, hv₂_norm, hgrade₂,
    hres₂, hmap₂⟩

end FinThreeWitness

end Matrix
