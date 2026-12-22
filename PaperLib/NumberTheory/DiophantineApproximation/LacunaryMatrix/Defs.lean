module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lacunary Operator and Matrix Sequences and Avoidance Sets

This module defines lacunary sequences of bounded linear operators (`PaperLib.Real.IsLacunaryOpSeq`)
and real $m \times n$ matrices (`PaperLib.Matrix.IsLacunaryMatrixSeq`), together with their
avoidance sets $\widetilde{E}(M, Z) = \{x : \inf_{k \ge 0} \mathrm{infEdist}(M_k x, Z_k) > 0\}$
(`PaperLib.Real.lacunaryAvoidanceSet`, `PaperLib.Matrix.lacunaryAvoidanceSet`) and basic structural
API lemmas.

## Main definitions

- `PaperLib.Real.IsLacunaryOpSeq`: lacunarity of a sequence of continuous linear maps
  $M_k : E \to_L F$ ($\|M_0\| > 0$ and $\exists r > 1$, $r \|M_k\| \le \|M_{k+1}\|$).
- `PaperLib.Real.lacunaryAvoidanceSet`: avoidance set $\widetilde{E}(M, Z)$ formulated via
  `Metric.infEDist`.
- `PaperLib.Matrix.euclideanCLM`: rectangular Euclidean continuous linear map associated to a real
  $m \times n$ matrix.
- `PaperLib.Matrix.IsLacunaryMatrixSeq`, `PaperLib.Matrix.lacunaryAvoidanceSet`: matrix-level
  lacunarity and avoidance sets on `EuclideanSpace ℝ (Fin n)`.

## Main results

- `PaperLib.Real.IsLacunaryOpSeq.pos`, `PaperLib.Real.IsLacunaryOpSeq.ratio_pow_le`,
  `PaperLib.Real.IsLacunaryOpSeq.strictMono_norm`,
  `PaperLib.Real.IsLacunaryOpSeq.tendsto_norm_atTop`: positivity, exponential growth, strict
  monotonicity, and divergence of operator norms.
- `PaperLib.Real.mem_lacunaryAvoidanceSet_iff_exists_pos`,
  `PaperLib.Real.mem_lacunaryAvoidanceSet_iff_iInf_infDist_pos`: characterizations via uniform
  positive separation and real `Metric.infDist`.
- `PaperLib.Matrix.norm_euclideanCLM`, `PaperLib.Matrix.norm_euclideanCLM_row`: operator norm
  identification and exact norm computation on $1 \times n$ row matrices.

## References

- Ryan Broderick, Lior Fishman, and Dmitry Kleinbock, *Schmidt's game, fractals, and orbits of
  toral endomorphisms*, Ergodic Theory and Dynamical Systems **31** (2011), no. 4, 1095–1107.
  DOI: `10.1017/S0143385710000374`.
- Wolfgang M. Schmidt, *Diophantine Approximations and Diophantine Equations*, Lecture Notes in
  Mathematics **1467**, Springer, 1991. DOI: `10.1007/BFb0098246`.
* Nabh Singh, *Proof of the Finiteness of the Chromatic Number of Two-Dimensional Lacunary
  Distance Graphs*, arXiv:2606.22539 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace PaperLib.Real

section LacunaryOpSeq

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A sequence of bounded linear operators `M : ℕ → E →L[ℝ] F` is *lacunary* if `0 < ‖M 0‖`
and there exists `r > 1` with `r * ‖M k‖ ≤ ‖M (k + 1)‖` for all `k`. -/
@[expose] def IsLacunaryOpSeq (M : ℕ → E →L[ℝ] F) : Prop :=
  0 < ‖M 0‖ ∧ ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r * ‖M k‖ ≤ ‖M (k + 1)‖

/-- Definitional unfolding of `PaperLib.Real.IsLacunaryOpSeq`. -/
theorem isLacunaryOpSeq_def (M : ℕ → E →L[ℝ] F) :
    IsLacunaryOpSeq M =
      (0 < ‖M 0‖ ∧ ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r * ‖M k‖ ≤ ‖M (k + 1)‖) := rfl

/-- Characterization of `PaperLib.Real.IsLacunaryOpSeq`. -/
@[grind =]
theorem isLacunaryOpSeq_iff {M : ℕ → E →L[ℝ] F} :
    IsLacunaryOpSeq M ↔ 0 < ‖M 0‖ ∧ ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r * ‖M k‖ ≤ ‖M (k + 1)‖ :=
  Iff.rfl

/-- The initial operator norm of a lacunary sequence is strictly positive. -/
theorem IsLacunaryOpSeq.norm_zero_pos {M : ℕ → E →L[ℝ] F} (hM : IsLacunaryOpSeq M) :
    0 < ‖M 0‖ := hM.1

/-- Inductive ratio bound `r ^ j * ‖M k‖ ≤ ‖M (k + j)‖` for a lacunary operator sequence. -/
theorem IsLacunaryOpSeq.pow_mul_le {M : ℕ → E →L[ℝ] F} {r : ℝ}
    (hr : 1 < r) (hstep : ∀ k : ℕ, r * ‖M k‖ ≤ ‖M (k + 1)‖) (k j : ℕ) :
    r ^ j * ‖M k‖ ≤ ‖M (k + j)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hstep (k + j))

/-- Exponential lower bound `r ^ k * ‖M 0‖ ≤ ‖M k‖` from `k = 0`. -/
theorem IsLacunaryOpSeq.ratio_pow_le {M : ℕ → E →L[ℝ] F} (hM : IsLacunaryOpSeq M) :
    ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r ^ k * ‖M 0‖ ≤ ‖M k‖ := by
  rcases hM.2 with ⟨r, hr, hstep⟩
  refine ⟨r, hr, fun k ↦ ?_⟩
  simpa using IsLacunaryOpSeq.pow_mul_le hr hstep 0 k

/-- Every operator in a lacunary sequence has strictly positive operator norm. -/
theorem IsLacunaryOpSeq.pos {M : ℕ → E →L[ℝ] F} (hM : IsLacunaryOpSeq M) (k : ℕ) :
    0 < ‖M k‖ := by
  rcases hM.ratio_pow_le with ⟨r, hr, hk⟩
  have h0 : 0 < ‖M 0‖ := hM.1
  have hrp : 0 < r ^ k := pow_pos (by linarith) k
  exact (mul_pos hrp h0).trans_le (hk k)

/-- Every operator in a lacunary sequence is nonzero. -/
theorem IsLacunaryOpSeq.ne_zero {M : ℕ → E →L[ℝ] F} (hM : IsLacunaryOpSeq M) (k : ℕ) :
    M k ≠ 0 := norm_pos_iff.mp (hM.pos k)

/-- The sequence of operator norms of a lacunary operator sequence is strictly increasing. -/
theorem IsLacunaryOpSeq.strictMono_norm {M : ℕ → E →L[ℝ] F} (hM : IsLacunaryOpSeq M) :
    StrictMono (fun k ↦ ‖M k‖) := by
  rcases hM.2 with ⟨r, hr, hstep⟩
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hkpos : 0 < ‖M k‖ := hM.pos k
  have hlt : ‖M k‖ < r * ‖M k‖ := lt_mul_of_one_lt_left hkpos hr
  exact hlt.trans_le (hstep k)

/-- The operator norms of a lacunary operator sequence tend to `+∞`. -/
theorem IsLacunaryOpSeq.tendsto_norm_atTop {M : ℕ → E →L[ℝ] F} (hM : IsLacunaryOpSeq M) :
    Tendsto (fun k ↦ ‖M k‖) atTop atTop := by
  rcases hM.ratio_pow_le with ⟨r, hr, hpow⟩
  have ht : Tendsto (fun k : ℕ ↦ r ^ k * ‖M 0‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hM.1
  exact tendsto_atTop_mono hpow ht

end LacunaryOpSeq

section AvoidanceSet

variable {E F : Type*} [PseudoMetricSpace F]

/-- The avoidance set $\widetilde{E}(M, Z) = \{x \in E : \inf_{k \ge 0} \mathrm{infEDist}(M_k x,
Z_k) > 0\}$, formulated using `Metric.infEDist` so empty `Z k` naturally contribute `⊤`. -/
@[expose] def lacunaryAvoidanceSet (M : ℕ → E → F) (Z : ℕ → Set F) : Set E :=
  {x : E | 0 < ⨅ k : ℕ, Metric.infEDist (M k x) (Z k)}

/-- Definitional unfolding of `PaperLib.Real.lacunaryAvoidanceSet`. -/
theorem lacunaryAvoidanceSet_def (M : ℕ → E → F) (Z : ℕ → Set F) :
    lacunaryAvoidanceSet M Z = {x : E | 0 < ⨅ k : ℕ, Metric.infEDist (M k x) (Z k)} := rfl

/-- Membership characterization of `PaperLib.Real.lacunaryAvoidanceSet`. -/
@[simp, grind =]
theorem mem_lacunaryAvoidanceSet_iff {M : ℕ → E → F} {Z : ℕ → Set F} {x : E} :
    x ∈ lacunaryAvoidanceSet M Z ↔ 0 < ⨅ k : ℕ, Metric.infEDist (M k x) (Z k) := Iff.rfl

/-- Characterization of `PaperLib.Real.lacunaryAvoidanceSet` by a uniform positive lower bound
`δ ≤ dist (M k x) z` across all `k` and `z ∈ Z k`. -/
theorem mem_lacunaryAvoidanceSet_iff_exists_pos {M : ℕ → E → F} {Z : ℕ → Set F} {x : E} :
    x ∈ lacunaryAvoidanceSet M Z ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∀ z ∈ Z k, δ ≤ dist (M k x) z := by
  rw [mem_lacunaryAvoidanceSet_iff, lt_iInf_iff]
  constructor
  · rintro ⟨ε, hε0, hε⟩
    obtain ⟨δ, -, hδ0, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hε0 zero_lt_one)
    have hδpos : 0 < δ := by
      have : (0 : ℝ≥0∞) < ENNReal.ofReal δ := hδ0
      simpa using this
    refine ⟨δ, hδpos, fun k z hz ↦ ?_⟩
    have hle : ENNReal.ofReal δ ≤ edist (M k x) z :=
      (hδε.le.trans (min_le_left _ _)).trans ((hε k).trans (Metric.infEDist_le_edist_of_mem hz))
    rw [edist_dist] at hle
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle
  · rintro ⟨δ, hδ, hdist⟩
    refine ⟨ENNReal.ofReal δ, by simpa using hδ, fun k ↦ ?_⟩
    refine le_iInf fun z ↦ le_iInf fun hz ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hdist k z hz)

/-- When every `Z k` is nonempty, membership in `PaperLib.Real.lacunaryAvoidanceSet` is equivalent
to `0 < ⨅ k, Metric.infDist (M k x) (Z k)` in `ℝ`. -/
theorem mem_lacunaryAvoidanceSet_iff_iInf_infDist_pos {M : ℕ → E → F} {Z : ℕ → Set F}
    (hZ : ∀ k : ℕ, (Z k).Nonempty) {x : E} :
    x ∈ lacunaryAvoidanceSet M Z ↔ 0 < ⨅ k : ℕ, Metric.infDist (M k x) (Z k) := by
  rw [mem_lacunaryAvoidanceSet_iff_exists_pos]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine lt_of_lt_of_le hδ (le_ciInf fun k ↦ ?_)
    exact (Metric.le_infDist (hZ k)).mpr (h k)
  · intro h
    have hbdd : BddBelow (Set.range fun k ↦ Metric.infDist (M k x) (Z k)) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ Metric.infDist_nonneg⟩
    refine ⟨⨅ k : ℕ, Metric.infDist (M k x) (Z k), h, fun k z hz ↦ ?_⟩
    exact (ciInf_le hbdd k).trans (Metric.infDist_le_dist_of_mem hz)

end AvoidanceSet

end PaperLib.Real

namespace PaperLib.Matrix

section RectangularCLM

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The continuous linear map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` induced by an
`m × n` real matrix. -/
noncomputable def euclideanCLM (A : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A

/-- Definitional unfolding of `PaperLib.Matrix.euclideanCLM`. -/
theorem euclideanCLM_def (A : Matrix m n ℝ) :
    euclideanCLM A =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap A := by rfl

/-- Evaluation of `PaperLib.Matrix.euclideanCLM A` on a vector `x : EuclideanSpace ℝ n`. -/
@[simp, grind =]
theorem euclideanCLM_apply (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    euclideanCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl

/-- Coordinate-wise evaluation of `PaperLib.Matrix.euclideanCLM A x`. -/
theorem euclideanCLM_apply_coord (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (euclideanCLM A x) i = ∑ j : n, A i j * x j := by rfl

/-- The operator norm of `PaperLib.Matrix.euclideanCLM A` equals the `L²`-operator norm `‖A‖`. -/
@[simp, grind =]
theorem norm_euclideanCLM (A : Matrix m n ℝ) : ‖euclideanCLM A‖ = ‖A‖ := by
  exact (Matrix.l2_opNorm_def A).symm

/-- The `L²`-operator norm of a `1 × n` row matrix equals the Euclidean norm of its row
vector. -/
theorem norm_euclideanCLM_row (v : n → ℝ) :
    ‖euclideanCLM (Matrix.of (fun (_ : Fin 1) ↦ v))‖ = ‖WithLp.toLp 2 v‖ := by
  set A : Matrix (Fin 1) n ℝ := Matrix.of (fun _ ↦ v)
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hle : ‖euclideanCLM A‖ ≤ ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun x ↦ ?_
    have hnorm : ‖euclideanCLM A x‖ = |⟪u, x⟫| := by
      have hcoord : euclideanCLM A x = WithLp.toLp 2 (fun _ : Fin 1 ↦ ⟪u, x⟫) := by
        ext i
        fin_cases i
        simp [A, u, Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          mul_comm]
      rw [hcoord, EuclideanSpace.norm_eq]
      simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    exact abs_real_inner_le_norm u x
  have hge : ‖u‖ ≤ ‖euclideanCLM A‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have heval : ‖euclideanCLM A u‖ = ‖u‖ * ‖u‖ := by
        have hcoord : euclideanCLM A u = WithLp.toLp 2 (fun _ : Fin 1 ↦ ‖u‖ ^ 2) := by
          ext i
          fin_cases i
          have hsq : ∑ j : n, v j * v j = ‖u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [u, sq]
          simpa [A, u, Matrix.mulVec, dotProduct] using hsq
        rw [hcoord, EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
        rw [← sq, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl, Real.sqrt_eq_iff_eq_sq (by positivity)
          (by positivity)]
        ring
      have hle_op := (euclideanCLM A).le_opNorm u
      rw [heval] at hle_op
      exact (mul_le_mul_iff_left₀ hnorm_u).mp hle_op
  exact le_antisymm hle hge

end RectangularCLM

section LacunaryMatrixSeq

variable {m n : ℕ}

/-- A sequence `M : ℕ → Matrix (Fin m) (Fin n) ℝ` is *lacunary* if `0 < ‖M 0‖` in the
`L²`-operator norm and `∃ r > 1` such that `r * ‖M k‖ ≤ ‖M (k + 1)‖` for all `k`. -/
@[expose] def IsLacunaryMatrixSeq (M : ℕ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  PaperLib.Real.IsLacunaryOpSeq (fun k ↦ euclideanCLM (M k))

/-- Definitional unfolding of `PaperLib.Matrix.IsLacunaryMatrixSeq`. -/
theorem isLacunaryMatrixSeq_def (M : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsLacunaryMatrixSeq M = PaperLib.Real.IsLacunaryOpSeq (fun k ↦ euclideanCLM (M k)) := rfl

/-- Characterization of `PaperLib.Matrix.IsLacunaryMatrixSeq` in terms of `L²`-operator norms
`‖M k‖`. -/
@[grind =]
theorem isLacunaryMatrixSeq_iff {M : ℕ → Matrix (Fin m) (Fin n) ℝ} :
    IsLacunaryMatrixSeq M ↔ 0 < ‖M 0‖ ∧ ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r * ‖M k‖ ≤ ‖M (k + 1)‖ := by
  simp [IsLacunaryMatrixSeq, PaperLib.Real.isLacunaryOpSeq_iff]

/-- The matrix avoidance set $\widetilde{E}(M, Z)$ in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def lacunaryAvoidanceSet (M : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (Z : ℕ → Set (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin n)) :=
  PaperLib.Real.lacunaryAvoidanceSet (fun k x ↦ euclideanCLM (M k) x) Z

/-- Definitional unfolding of `PaperLib.Matrix.lacunaryAvoidanceSet`. -/
theorem lacunaryAvoidanceSet_def (M : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (Z : ℕ → Set (EuclideanSpace ℝ (Fin m))) :
    lacunaryAvoidanceSet M Z =
      PaperLib.Real.lacunaryAvoidanceSet (fun k x ↦ euclideanCLM (M k) x) Z := rfl

/-- Membership characterization of `PaperLib.Matrix.lacunaryAvoidanceSet`. -/
@[simp, grind =]
theorem mem_lacunaryAvoidanceSet_iff {M : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {Z : ℕ → Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lacunaryAvoidanceSet M Z ↔
      0 < ⨅ k : ℕ, Metric.infEDist (euclideanCLM (M k) x) (Z k) := Iff.rfl

end LacunaryMatrixSeq

end PaperLib.Matrix
