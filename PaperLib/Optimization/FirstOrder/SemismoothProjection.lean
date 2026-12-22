module

public import Mathlib.Basic.Real.Sign
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus

/-!
# Generalized Jacobians and Strong Semismoothness of Concrete Metric Projections

Explicit generalized Jacobians, symmetry and PSD (`0 ≤ ⟪M v, v⟫ ≤ ‖v‖ ^ 2`) bounds, and
strong semismoothness for Euclidean metric projections onto signed cones, boxes,
$\ell_\infty$-balls, and Euclidean $\ell_2$ closed balls, together with rank-one and diagonal
operator primitives.

## Main declarations

- Operator primitives: `Optimization.rankOneCLM`, `Optimization.realSign` (factored onto
  `Real.sign`), `Optimization.diagCLM`, `Optimization.signDiagCLM`, with symmetry, operator-norm
  bounds, and continuity.
- Signed cones, boxes, and $\ell_\infty$-balls: `Optimization.projSignedCone`,
  `Optimization.projSignedConeJacobian`, `Optimization.isStronglySemismoothWrtAt_projSignedCone`,
  `Optimization.projBox`, `Optimization.projBoxJacobian`,
  `Optimization.isStronglySemismoothWrtAt_projBox`, `Optimization.projLinfBall`,
  `Optimization.projLinfBallJacobian`, `Optimization.isStronglySemismoothWrtAt_projLinfBall`.
- Euclidean $\ell_2$ closed ball: `Optimization.projClosedBallJacobian`,
  `Optimization.projClosedBallJacobian_symm_psd`,
  `Optimization.isCompactUSCAt_projClosedBallJacobian`,
  `Optimization.hasRightDirDerivAt_projClosedBall`,
  `Optimization.isStronglySemismoothWrtAt_projClosedBall`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise RealInnerProductSpace

namespace Optimization

section ConcreteProjections

section InnerOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rank-one operator `v ↦ ⟪y, v⟫ • x` on a real inner product space `H`. -/
@[expose] noncomputable def rankOneCLM (x y : H) : H →L[ℝ] H := (innerSL ℝ y).smulRight x

theorem rankOneCLM_def (x y : H) : rankOneCLM x y = (innerSL ℝ y).smulRight x := rfl

@[simp, grind =] theorem rankOneCLM_apply (x y v : H) : rankOneCLM x y v = ⟪y, v⟫ • x := rfl

theorem rankOneCLM_symm (x v w : H) : ⟪rankOneCLM x x v, w⟫ = ⟪v, rankOneCLM x x w⟫ := by
  simp only [rankOneCLM_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm v x]
  ring

theorem rankOneCLM_nonneg (x v : H) : 0 ≤ ⟪rankOneCLM x x v, v⟫ := by
  simp only [rankOneCLM_apply, real_inner_smul_left]
  exact mul_self_nonneg _

theorem rankOneCLM_le_norm_sq (x v : H) :
    ⟪rankOneCLM x x v, v⟫ ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [rankOneCLM_apply, real_inner_smul_left, ← sq]
  calc ⟪x, v⟫ ^ 2 = |⟪x, v⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖x‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
    _ = ‖x‖ ^ 2 * ‖v‖ ^ 2 := by ring

theorem norm_rankOneCLM_le (x y : H) : ‖rankOneCLM x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [rankOneCLM_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪y, v⟫| * ‖x‖ ≤ (‖y‖ * ‖v‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y v) (norm_nonneg _)
    _ = ‖x‖ * ‖y‖ * ‖v‖ := by ring

theorem continuous_rankOneCLM : Continuous (fun p : H × H ↦ rankOneCLM p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ ↦
    Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  let B := ‖x₀‖ + ‖y₀‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (ε / (2 * B)), lt_min one_pos (div_pos hε (by positivity)),
    fun ⟨x, y⟩ hxy ↦ ?_⟩
  have hx : ‖x - x₀‖ < min 1 (ε / (2 * B)) :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hxy)
  have hy : ‖y - y₀‖ < min 1 (ε / (2 * B)) :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hxy)
  have hx1 : ‖x‖ ≤ B := by
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := add_le_add (hx.le.trans (min_le_left _ _)) le_rfl
      _ ≤ B := by dsimp [B]; linarith [norm_nonneg y₀]
  have hsub : rankOneCLM x y - rankOneCLM x₀ y₀ =
      rankOneCLM (x - x₀) y₀ + rankOneCLM x (y - y₀) := by
    ext v; simp [smul_sub, sub_smul, inner_sub_left]
  rw [dist_eq_norm, hsub]
  have h1 : ‖x - x₀‖ * ‖y₀‖ < (ε / (2 * B)) * B := by
    have hlt := hx.trans_le (min_le_right _ _)
    have hy0_lt : ‖y₀‖ < B := by dsimp [B]; linarith [norm_nonneg x₀]
    nlinarith [norm_nonneg (x - x₀), norm_nonneg y₀, div_pos hε (mul_pos two_pos hB)]
  have h2 : ‖x‖ * ‖y - y₀‖ ≤ B * (ε / (2 * B)) :=
    mul_le_mul hx1 (hy.le.trans (min_le_right _ _)) (norm_nonneg _) hB.le
  calc ‖rankOneCLM (x - x₀) y₀ + rankOneCLM x (y - y₀)‖
      ≤ ‖rankOneCLM (x - x₀) y₀‖ + ‖rankOneCLM x (y - y₀)‖ := norm_add_le _ _
    _ ≤ ‖x - x₀‖ * ‖y₀‖ + ‖x‖ * ‖y - y₀‖ :=
        add_le_add (norm_rankOneCLM_le _ _) (norm_rankOneCLM_le _ _)
    _ < (ε / (2 * B)) * B + B * (ε / (2 * B)) := by linarith
    _ = ε := by field_simp [hB.ne']; ring

end InnerOperators

section CoordinateMaps

/-- Real sign function, factored onto Mathlib's `Real.sign`. -/
@[expose] noncomputable def realSign (t : ℝ) : ℝ := Real.sign t

theorem realSign_def (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [realSign, Real.sign_of_neg h, h.not_gt, h]
  · simp [realSign]
  · simp [realSign, Real.sign_of_pos h, h]

@[simp, grind =] theorem realSign_apply (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 :=
  realSign_def t

theorem abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [realSign, h]

theorem realSign_mul_self (t : ℝ) : realSign t * t = |t| := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [realSign, Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [realSign]
  · rw [realSign, Real.sign_of_pos h, abs_of_pos h]; ring

theorem realSign_sq_of_ne_zero {t : ℝ} (ht : t ≠ 0) : realSign t ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero t ht with h | h <;> simp [realSign, h]

theorem abs_realSign_of_ne_zero {t : ℝ} (ht : t ≠ 0) : |realSign t| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero t ht with h | h <;> simp [realSign, h]

theorem realSign_mul_abs (t : ℝ) : realSign t * |t| = t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [realSign, Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [realSign]
  · rw [realSign, Real.sign_of_pos h, abs_of_pos h]; ring

variable {d : Type*} [Fintype d]

/-- Diagonal linear operator on `EuclideanSpace ℝ d` multiplying coordinate `i` by `q i`. -/
@[expose] noncomputable def diagCLM (q : d → ℝ) :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  piLpBlockDiagCLM (fun i ↦ q i • ContinuousLinearMap.id ℝ ℝ)

theorem diagCLM_def (q : d → ℝ) :
    diagCLM q = piLpBlockDiagCLM (fun i ↦ q i • ContinuousLinearMap.id ℝ ℝ) := rfl

@[simp, grind =] theorem diagCLM_apply (q : d → ℝ) (v : EuclideanSpace ℝ d) (i : d) :
    diagCLM q v i = q i * v i := rfl

theorem diagCLM_symm (q : d → ℝ) (v w : EuclideanSpace ℝ d) :
    ⟪diagCLM q v, w⟫ = ⟪v, diagCLM q w⟫ := by
  simp only [PiLp.inner_apply, diagCLM_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem diagCLM_inner_nonneg_le_sq {q : d → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (v : EuclideanSpace ℝ d) :
    0 ≤ ⟪diagCLM q v, v⟫ ∧ ⟪diagCLM q v, v⟫ ≤ ‖v‖ ^ 2 := by
  simp only [PiLp.inner_apply, diagCLM_apply, RCLike.inner_apply, conj_trivial,
    EuclideanSpace.real_norm_sq_eq]
  exact ⟨Finset.sum_nonneg fun i _ ↦ by nlinarith [(hq i).1, sq_nonneg (v i)],
    Finset.sum_le_sum fun i _ ↦ by nlinarith [(hq i).2, sq_nonneg (v i)]⟩

/-- Sign diagonal operator `P_x = Diag(sign x)` on `EuclideanSpace ℝ d`. -/
@[expose] noncomputable def signDiagCLM (x : EuclideanSpace ℝ d) :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  diagCLM (fun i ↦ Real.sign (x i))

@[simp, grind =] theorem signDiagCLM_apply (x v : EuclideanSpace ℝ d) (i : d) :
    signDiagCLM x v i = realSign (x i) * v i := rfl

theorem signDiagCLM_symm (x v w : EuclideanSpace ℝ d) :
    ⟪signDiagCLM x v, w⟫ = ⟪v, signDiagCLM x w⟫ := diagCLM_symm _ v w

theorem norm_signDiagCLM_le (x : EuclideanSpace ℝ d) : ‖signDiagCLM x‖ ≤ 1 :=
  norm_blockDiagCLM_le _ zero_le_one fun i ↦ by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    rcases Real.sign_apply_eq (x i) with h | h | h <;> simp [h]

private theorem isStronglySemismoothWrtAt_coord_pw
    (g : d → ℝ → ℝ) (𝓜_i : d → ℝ → Set (ℝ →L[ℝ] ℝ))
    (h1d : ∀ i y, IsStronglySemismoothWrtAt (g i) (𝓜_i i) y) (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt (fun y : EuclideanSpace ℝ d ↦ WithLp.toLp 2 fun i ↦ g i (y i))
      (fun y ↦ {T | ∃ q : d → ℝ,
        (∀ i, q i • ContinuousLinearMap.id ℝ ℝ ∈ 𝓜_i i (y i)) ∧
        diagCLM q = T}) x := by
  have hb := isStronglySemismoothWrtAt_blockDiag (ι := d) (E := ℝ) (F := ℝ)
    (G := g) (𝓜 := 𝓜_i) (fun i ↦ h1d i (x i))
  have hset : blockDiagSet 𝓜_i = fun y ↦
      {T | ∃ q : d → ℝ, (∀ i, q i • ContinuousLinearMap.id ℝ ℝ ∈ 𝓜_i i (y i)) ∧
        diagCLM q = T} := by
    ext y T; simp only [mem_blockDiagSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M, hM, rfl⟩
      have heq (i : d) : (M i 1) • ContinuousLinearMap.id ℝ ℝ = M i := by
        ext; simp
      exact ⟨fun i ↦ M i 1, fun i ↦ (heq i).symm ▸ hM i,
        congrArg piLpBlockDiagCLM (funext heq)⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, hq, rfl⟩
  rwa [hset] at hb

end CoordinateMaps

section ScalarAndBoxCones

private theorem strong_semismooth_max0 :
    ∀ x : ℝ, IsStronglySemismoothWrtAt (fun t : ℝ ↦ max 0 t)
      (fun t ↦ {T | ∃ q ∈ (if t < 0 then ({0} : Set ℝ) else if t = 0 then Icc 0 1 else {1}),
        q • ContinuousLinearMap.id ℝ ℝ = T}) x := by
  intro x
  let P : Fin 2 → Set ℝ := ![Iic 0, Ici 0]
  let A : Fin 2 → ℝ →L[ℝ] ℝ := ![0, ContinuousLinearMap.id ℝ ℝ]
  let b : Fin 2 → ℝ := ![0, 0]
  have hPc : ∀ i, IsClosed (P i) := fun i ↦ by
    fin_cases i <;> [exact isClosed_Iic; exact isClosed_Ici]
  have hPv : ∀ i, Convex ℝ (P i) := fun i ↦ by
    fin_cases i <;> [exact convex_Iic 0; exact convex_Ici 0]
  have hPu : ⋃ i, P i = Set.univ := by
    ext t; simp only [mem_iUnion, Fin.exists_fin_two, P, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total t 0
  have hG : ∀ i, ∀ y ∈ P i, max (0 : ℝ) y = A i y + b i := fun i y hy ↦ by
    fin_cases i
    · simpa [A, b] using max_eq_left hy
    · simpa [A, b] using max_eq_right hy
  have hcont : Continuous (fun t : ℝ ↦ max (0 : ℝ) t) := continuous_const.max continuous_id
  have hdir := hasRightDirDerivAt_of_piecewiseAffine_convex hPc hPv hPu A b hG x
  refine isStronglySemismoothWrtAt_of_piecewiseAffine hcont hPc hPu A b hG hdir
    (isCompactUSCAt_of_closed_graph (.of_forall fun y ↦ ?_) (B := 1)
      (.of_forall fun y T hT ↦ ?_) fun z Ms M hz hMs hM ↦ ?_)
    (.of_forall fun y T hT ↦ ?_)
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact ⟨0, 0, by simp [hy], zero_smul _ _⟩
    · exact ⟨0, 0, by simp, zero_smul _ _⟩
    · exact ⟨_, 1, by simp [hy.ne', hy.not_gt], rfl⟩
  · rcases hT with ⟨q, hq, rfl⟩
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    split_ifs at hq <;> simp only [mem_singleton_iff, mem_Icc] at hq
    · simp [hq]
    · exact abs_le.2 ⟨by linarith [hq.1], hq.2⟩
    · simp [hq]
  · have hqlim : Tendsto (fun n ↦ Ms n 1) atTop (𝓝 (M 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ 1).continuous.tendsto _ |>.comp hM
    have hM_eq : M = (M 1) • ContinuousLinearMap.id ℝ ℝ := by ext; simp
    rw [hM_eq]; refine ⟨M 1, ?_, rfl⟩
    have hbd : ∀ n, Ms n 1 ∈ Icc (0 : ℝ) 1 := fun n ↦ by
      obtain ⟨q, hq, hqe⟩ := hMs n
      have hval : Ms n 1 = q := by rw [← hqe]; simp
      rw [hval]; split_ifs at hq <;> simp only [mem_singleton_iff, mem_Icc] at hq
      · simp [hq]
      · exact hq
      · simp [hq]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : ∀ᶠ n in atTop, Ms n 1 = 0 :=
        (hz.eventually (Iio_mem_nhds hx)).mono fun n hn ↦ by
          obtain ⟨q, hq, hqe⟩ := hMs n; rw [← hqe]; simp [hn] at hq; simp [hq]
      rw [ite_eq_left_iff.2 fun h ↦ absurd hx h]
      exact tendsto_nhds_unique hqlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · simp [isClosed_Icc.mem_of_tendsto hqlim (.of_forall hbd)]
    · have hev : ∀ᶠ n in atTop, Ms n 1 = 1 :=
        (hz.eventually (Ioi_mem_nhds hx)).mono fun n hn ↦ by
          obtain ⟨q, hq, hqe⟩ := hMs n; rw [← hqe]; simp [hn.ne', hn.not_gt] at hq; simp [hq]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hx.not_gt,
        ite_eq_right_iff.2 fun h ↦ absurd h hx.ne']
      exact tendsto_nhds_unique hqlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · rcases hT with ⟨q, hq, rfl⟩
    have hqIcc : q ∈ Icc (0 : ℝ) 1 := by
      split_ifs at hq <;> simp only [mem_singleton_iff, mem_Icc] at hq
      · simp [hq]
      · exact hq
      · simp [hq]
    have h01 : q • ContinuousLinearMap.id ℝ ℝ = (1 - q) • A 0 + q • A 1 := by simp [A]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hq0 : q = 0 := by simpa [hy] using hq
      subst hq0; exact subset_convexHull _ _ ⟨0, hy.le, (zero_smul _ _).symm⟩
    · rw [h01]
      have h0in : A 0 ∈ {T | ∃ i : Fin 2, (0 : ℝ) ∈ P i ∧ A i = T} :=
        ⟨0, by simp [P], rfl⟩
      have h1in : A 1 ∈ {T | ∃ i : Fin 2, (0 : ℝ) ∈ P i ∧ A i = T} :=
        ⟨1, by simp [P], rfl⟩
      exact convex_convexHull _ _ (subset_convexHull _ _ h0in) (subset_convexHull _ _ h1in)
        (sub_nonneg.2 hqIcc.2) hqIcc.1 (sub_add_cancel _ _)
    · have hq1 : q = 1 := by simpa [hy.ne', hy.not_gt] using hq
      subst hq1; exact subset_convexHull _ _ ⟨1, hy.le, (one_smul _ _).symm⟩

private theorem strong_semismooth_min0 :
    ∀ x : ℝ, IsStronglySemismoothWrtAt (fun t : ℝ ↦ min 0 t)
      (fun t ↦ {T | ∃ q ∈ (if 0 < t then ({0} : Set ℝ) else if t = 0 then Icc 0 1 else {1}),
        q • ContinuousLinearMap.id ℝ ℝ = T}) x := by
  intro x
  have hmax := strong_semismooth_max0 ((-ContinuousLinearMap.id ℝ ℝ) x + 0)
  have hcomp :=
    hmax.comp_affine (-ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ) 0
  have hfun : (fun y : ℝ ↦ (-ContinuousLinearMap.id ℝ ℝ)
      (max 0 ((-ContinuousLinearMap.id ℝ ℝ) y + 0))) = fun y ↦ min 0 y := by
    ext y; simp only [neg_apply, ContinuousLinearMap.id_apply, add_zero]
    rcases le_total y 0 with h | h
    · rw [min_eq_right h, max_eq_right (neg_nonneg.2 h), neg_neg]
    · rw [min_eq_left h, max_eq_left (neg_nonpos.2 h), neg_zero]
  have hset : (fun y : ℝ ↦
      (fun M ↦ (-ContinuousLinearMap.id ℝ ℝ).comp
        (M.comp (-ContinuousLinearMap.id ℝ ℝ))) ''
        {T | ∃ q ∈ (if (-ContinuousLinearMap.id ℝ ℝ) y + 0 < 0 then ({0} : Set ℝ)
          else if (-ContinuousLinearMap.id ℝ ℝ) y + 0 = 0 then Icc 0 1 else {1}),
          q • ContinuousLinearMap.id ℝ ℝ = T}) =
      fun y ↦ {T | ∃ q ∈ (if 0 < y then ({0} : Set ℝ) else if y = 0 then Icc 0 1 else {1}),
        q • ContinuousLinearMap.id ℝ ℝ = T} := by
    ext y T; simp only [neg_apply, ContinuousLinearMap.id_apply, add_zero,
      neg_lt_zero, neg_eq_zero, mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, by ext; simp⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q • ContinuousLinearMap.id ℝ ℝ, ⟨q, hq, rfl⟩, by ext; simp⟩
  rwa [hfun, hset] at hcomp

private theorem strong_semismooth_projIcc {l u : ℝ} (hlu : l ≤ u) (x : ℝ) :
    IsStronglySemismoothWrtAt (fun t : ℝ ↦ max l (min u t))
      (fun t ↦ {T | ∃ q ∈ (if t < l ∨ u < t then ({0} : Set ℝ)
        else if t = l ∨ t = u then Icc 0 1 else {1}),
        q • ContinuousLinearMap.id ℝ ℝ = T}) x := by
  let P : Fin 3 → Set ℝ := ![Iic l, Icc l u, Ici u]
  let A : Fin 3 → ℝ →L[ℝ] ℝ := ![0, ContinuousLinearMap.id ℝ ℝ, 0]
  let b : Fin 3 → ℝ := ![l, 0, u]
  have hPc : ∀ i, IsClosed (P i) := fun i ↦ by
    fin_cases i
    · exact isClosed_Iic
    · exact isClosed_Icc
    · exact isClosed_Ici
  have hPv : ∀ i, Convex ℝ (P i) := fun i ↦ by
    fin_cases i
    · exact convex_Iic l
    · exact convex_Icc l u
    · exact convex_Ici u
  have hPu : ⋃ i, P i = Set.univ := by
    ext t; simp only [mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      P, Matrix.cons_val_zero, Matrix.cons_val_succ, mem_Iic, mem_Icc,
      mem_Ici, mem_univ, iff_true]
    rcases le_total t l with h | h
    · exact Or.inl h
    · rcases le_total t u with h2 | h2
      · exact Or.inr (Or.inl ⟨h, h2⟩)
      · exact Or.inr (Or.inr h2)
  have hG : ∀ i, ∀ y ∈ P i, max l (min u y) = A i y + b i := fun i y hy ↦ by
    fin_cases i
    · have hy' : y ≤ l := hy
      simp [A, b, min_eq_right (hy'.trans hlu), max_eq_left hy']
    · have hy' : l ≤ y ∧ y ≤ u := hy
      simp [A, b, min_eq_right hy'.2, max_eq_right hy'.1]
    · have hy' : u ≤ y := hy
      simp [A, b, min_eq_left hy', max_eq_right hlu]
  have hcont : Continuous (fun t : ℝ ↦ max l (min u t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine isStronglySemismoothWrtAt_of_piecewiseAffine hcont hPc hPu A b hG
    (hasRightDirDerivAt_of_piecewiseAffine_convex hPc hPv hPu A b hG x)
    (isCompactUSCAt_of_closed_graph (.of_forall fun y ↦ ?_) (B := 1)
      (.of_forall fun y T hT ↦ ?_) fun z Ms M hz hMs hM ↦ ?_)
    (.of_forall fun y T hT ↦ ?_)
  · by_cases h1 : y < l ∨ u < y
    · exact ⟨0, 0, by simp [h1], zero_smul _ _⟩
    · by_cases h2 : y = l ∨ y = u
      · exact ⟨0, 0, by simp [h1, h2], zero_smul _ _⟩
      · exact ⟨_, 1, by simp [h1, h2], rfl⟩
  · rcases hT with ⟨q, hq, rfl⟩
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    split_ifs at hq <;> simp only [mem_singleton_iff, mem_Icc] at hq
    · simp [hq]
    · exact abs_le.2 ⟨by linarith [hq.1], hq.2⟩
    · simp [hq]
  · have hqlim : Tendsto (fun n ↦ Ms n 1) atTop (𝓝 (M 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.tendsto _).comp hM
    have hM_eq : M = (M 1) • ContinuousLinearMap.id ℝ ℝ := by ext; simp
    rw [hM_eq]; refine ⟨M 1, ?_, rfl⟩
    have hbd (n : ℕ) : Ms n 1 ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨q, hq, hqe⟩ := hMs n; rw [show Ms n 1 = q by rw [← hqe]; simp]
      split_ifs at hq <;> simp only [mem_singleton_iff, mem_Icc] at hq
      · simp [hq]
      · exact hq
      · simp [hq]
    by_cases h1 : x < l ∨ u < x
    · have ho : IsOpen {y : ℝ | y < l ∨ u < y} := isOpen_Iio.union isOpen_Ioi
      have hev : ∀ᶠ n in atTop, Ms n 1 = 0 :=
        (hz.eventually (ho.mem_nhds h1)).mono fun n hn ↦ by
          obtain ⟨q, hq, hqe⟩ := hMs n; rw [← hqe]; simp [hn] at hq; simp [hq]
      rw [ite_eq_left_iff.2 fun h ↦ absurd h1 h]
      exact tendsto_nhds_unique hqlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · by_cases h2 : x = l ∨ x = u
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_left_iff.2 fun h ↦ absurd h2 h]
        exact isClosed_Icc.mem_of_tendsto hqlim (.of_forall hbd)
      · have hxIoo : x ∈ Ioo l u := ⟨lt_of_le_of_ne (not_lt.1 fun h ↦ h1 (Or.inl h))
          (Ne.symm fun h ↦ h2 (Or.inl h)), lt_of_le_of_ne (not_lt.1 fun h ↦ h1 (Or.inr h))
          (fun h ↦ h2 (Or.inr h))⟩
        have hev : ∀ᶠ n in atTop, Ms n 1 = 1 :=
          (hz.eventually (Ioo_mem_nhds hxIoo.1 hxIoo.2)).mono fun n hn ↦ by
            obtain ⟨q, hq, hqe⟩ := hMs n; rw [← hqe]
            simp [hn.1.not_gt, hn.2.not_gt, hn.1.ne', hn.2.ne] at hq; simp [hq]
        rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_right_iff.2 fun h ↦ absurd h h2]
        exact tendsto_nhds_unique hqlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · rcases hT with ⟨q, hq, rfl⟩
    by_cases h1 : y < l ∨ u < y
    · have hq0 : q = 0 := by simpa [h1] using hq
      subst hq0
      rcases h1 with hyl | hyu
      · exact subset_convexHull _ _ ⟨(0 : Fin 3), hyl.le, (zero_smul _ _).symm⟩
      · exact subset_convexHull _ _ ⟨(2 : Fin 3), hyu.le, (zero_smul _ _).symm⟩
    · have hyl : l ≤ y := not_lt.1 fun h ↦ h1 (Or.inl h)
      have hyu : y ≤ u := not_lt.1 fun h ↦ h1 (Or.inr h)
      by_cases h2 : y = l ∨ y = u
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1,
          ite_eq_left_iff.2 fun h ↦ absurd h2 h] at hq
        have h0in : (0 : ℝ →L[ℝ] ℝ) ∈ {T | ∃ i : Fin 3, y ∈ P i ∧ A i = T} :=
          h2.elim (fun hl ↦ ⟨(0 : Fin 3), hl.le, rfl⟩)
            (fun hu ↦ ⟨(2 : Fin 3), hu.ge, rfl⟩)
        have h1in : ContinuousLinearMap.id ℝ ℝ ∈ {T | ∃ i : Fin 3, y ∈ P i ∧ A i = T} :=
          ⟨(1 : Fin 3), ⟨hyl, hyu⟩, rfl⟩
        have hcomb : q • ContinuousLinearMap.id ℝ ℝ =
            (1 - q) • (0 : ℝ →L[ℝ] ℝ) + q • ContinuousLinearMap.id ℝ ℝ := by simp
        rw [hcomb]
        exact convex_convexHull _ _ (subset_convexHull _ _ h0in) (subset_convexHull _ _ h1in)
          (sub_nonneg.2 hq.2) hq.1 (sub_add_cancel _ _)
      · have hq1 : q = 1 := by simpa [h1, h2] using hq
        subst hq1
        exact subset_convexHull _ _ ⟨(1 : Fin 3), ⟨hyl, hyu⟩, (one_smul _ _).symm⟩

section SignedConeBoxLinf

variable {d : Type*} [Fintype d]

/-- Metric projection onto the signed cone
`{x | (∀ i ∈ K₁, 0 ≤ x i) ∧ (∀ i ∈ K₂, x i ≤ 0)}`. -/
@[expose] noncomputable def projSignedCone (K₁ K₂ : Finset d) (x : EuclideanSpace ℝ d) :
    EuclideanSpace ℝ d := by
  classical
  exact WithLp.toLp 2 fun i ↦
    if i ∈ K₁ ∧ i ∈ K₂ then 0 else if i ∈ K₁ then max 0 (x i)
    else if i ∈ K₂ then min 0 (x i) else x i

omit [Fintype d] in
@[simp, grind =] theorem projSignedCone_apply (K₁ K₂ : Finset d) (x : EuclideanSpace ℝ d)
    (i : d) :
    projSignedCone K₁ K₂ x i = by
      classical exact if i ∈ K₁ ∧ i ∈ K₂ then 0 else if i ∈ K₁ then max 0 (x i)
        else if i ∈ K₂ then min 0 (x i) else x i := rfl

/-- Generalized Jacobian of `projSignedCone K₁ K₂`. -/
@[expose] noncomputable def projSignedConeJacobian (K₁ K₂ : Finset d)
    (x : EuclideanSpace ℝ d) :
    Set (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) := by
  classical
  exact {T | ∃ q : d → ℝ, (∀ i, q i ∈
    if i ∈ K₁ ∧ i ∈ K₂ then ({0} : Set ℝ)
    else if i ∈ K₁ then (if x i < 0 then {0} else if x i = 0 then Icc 0 1 else {1})
    else if i ∈ K₂ then (if 0 < x i then {0} else if x i = 0 then Icc 0 1 else {1})
    else {1}) ∧ diagCLM q = T}

theorem projSignedConeJacobian_symm_psd {K₁ K₂ : Finset d} {x : EuclideanSpace ℝ d}
    {M : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d}
    (hM : M ∈ projSignedConeJacobian K₁ K₂ x) (v w : EuclideanSpace ℝ d) :
    ⟪M v, w⟫ = ⟪v, M w⟫ ∧ 0 ≤ ⟪M v, v⟫ ∧ ⟪M v, v⟫ ≤ ‖v‖ ^ 2 := by
  classical
  obtain ⟨q, hq, rfl⟩ := hM
  refine ⟨diagCLM_symm q v w, diagCLM_inner_nonneg_le_sq (fun i ↦ ?_) v⟩
  have hqi := hq i
  split_ifs at hqi <;> simp only [mem_singleton_iff, mem_Icc] at hqi <;> simp_all

/-- Strong semismoothness of `projSignedCone` wrt `projSignedConeJacobian`. -/
theorem isStronglySemismoothWrtAt_projSignedCone (K₁ K₂ : Finset d) (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt (projSignedCone K₁ K₂) (projSignedConeJacobian K₁ K₂) x := by
  classical
  let g (i : d) (t : ℝ) : ℝ :=
    if i ∈ K₁ ∧ i ∈ K₂ then 0 else if i ∈ K₁ then max 0 t
    else if i ∈ K₂ then min 0 t else t
  let 𝓜_i (i : d) (t : ℝ) : Set (ℝ →L[ℝ] ℝ) := {T | ∃ q ∈
    (if i ∈ K₁ ∧ i ∈ K₂ then ({0} : Set ℝ)
      else if i ∈ K₁ then (if t < 0 then {0} else if t = 0 then Icc 0 1 else {1})
      else if i ∈ K₂ then (if 0 < t then {0} else if t = 0 then Icc 0 1 else {1})
      else {1}), q • ContinuousLinearMap.id ℝ ℝ = T}
  have h1d (i : d) (y : ℝ) : IsStronglySemismoothWrtAt (g i) (𝓜_i i) y := by
    by_cases h1 : i ∈ K₁
    · by_cases h2 : i ∈ K₂
      · have hg : g i = fun t ↦ (0 : ℝ →L[ℝ] ℝ) t + 0 := by ext t; simp [g, h1, h2]
        have hM : 𝓜_i i = fun _ ↦ {(0 : ℝ →L[ℝ] ℝ)} := by
          ext t T; simp [𝓜_i, h1, h2]
        rw [hg, hM]; exact isStronglySemismoothWrtAt_affine 0 0 y
      · have hg : g i = fun t ↦ max 0 t := by ext t; simp [g, h1, h2]
        have hM : 𝓜_i i = fun t ↦ {T | ∃ q ∈ (if t < 0 then ({0} : Set ℝ)
            else if t = 0 then Icc 0 1 else {1}), q • ContinuousLinearMap.id ℝ ℝ = T} := by
          ext t T; simp [𝓜_i, h1, h2]
        rw [hg, hM]; exact strong_semismooth_max0 y
    · by_cases h2 : i ∈ K₂
      · have hg : g i = fun t ↦ min 0 t := by ext t; simp [g, h1, h2]
        have hM : 𝓜_i i = fun t ↦ {T | ∃ q ∈ (if 0 < t then ({0} : Set ℝ)
            else if t = 0 then Icc 0 1 else {1}), q • ContinuousLinearMap.id ℝ ℝ = T} := by
          ext t T; simp [𝓜_i, h1, h2]
        rw [hg, hM]; exact strong_semismooth_min0 y
      · have hg : g i = fun t ↦ (ContinuousLinearMap.id ℝ ℝ) t + 0 := by
          ext t; simp [g, h1, h2]
        have hM : 𝓜_i i = fun _ ↦ {ContinuousLinearMap.id ℝ ℝ} := by
          ext t T; simp [𝓜_i, h1, h2]
        rw [hg, hM]; exact isStronglySemismoothWrtAt_affine (ContinuousLinearMap.id ℝ ℝ) 0 y
  have hres := isStronglySemismoothWrtAt_coord_pw g 𝓜_i h1d x
  have hfun : (fun y : EuclideanSpace ℝ d ↦ WithLp.toLp 2 fun i ↦ g i (y i)) =
      projSignedCone K₁ K₂ := by ext y i; simp [projSignedCone, g]
  have hM_eq : (fun y ↦ {T | ∃ q : d → ℝ,
      (∀ i, q i • ContinuousLinearMap.id ℝ ℝ ∈ 𝓜_i i (y i)) ∧ diagCLM q = T}) =
      projSignedConeJacobian K₁ K₂ := by
    ext y M; simp only [projSignedConeJacobian, Set.mem_ofPred_eq]
    refine exists_congr fun q ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
    exact ⟨fun ⟨q', hq', hqq⟩ ↦
        (by simpa using congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) hqq : q' = q i) ▸ hq',
      fun hq ↦ ⟨q i, hq, rfl⟩⟩
  rwa [hfun, hM_eq] at hres

/-- Box projection `max (L i) (min (U i) (x i))` on `EuclideanSpace ℝ d`. -/
@[expose] noncomputable def projBox (L U : d → ℝ) (x : EuclideanSpace ℝ d) :
    EuclideanSpace ℝ d :=
  WithLp.toLp 2 fun i ↦ max (L i) (min (U i) (x i))

omit [Fintype d] in
@[simp, grind =] theorem projBox_apply (L U : d → ℝ) (x : EuclideanSpace ℝ d) (i : d) :
    projBox L U x i = max (L i) (min (U i) (x i)) := rfl

/-- Generalized Jacobian of `projBox L U`. -/
@[expose] noncomputable def projBoxJacobian (L U : d → ℝ) (x : EuclideanSpace ℝ d) :
    Set (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) :=
  {T | ∃ q : d → ℝ, (∀ i, q i ∈
    if x i < L i ∨ U i < x i then ({0} : Set ℝ)
    else if x i = L i ∨ x i = U i then Icc 0 1 else {1}) ∧ diagCLM q = T}

theorem projBoxJacobian_symm_psd {L U : d → ℝ} {x : EuclideanSpace ℝ d}
    {M : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d} (hM : M ∈ projBoxJacobian L U x)
    (v w : EuclideanSpace ℝ d) :
    ⟪M v, w⟫ = ⟪v, M w⟫ ∧ 0 ≤ ⟪M v, v⟫ ∧ ⟪M v, v⟫ ≤ ‖v‖ ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hM
  refine ⟨diagCLM_symm q v w, diagCLM_inner_nonneg_le_sq (fun i ↦ ?_) v⟩
  have hqi := hq i; split_ifs at hqi <;> simp only [mem_singleton_iff, mem_Icc] at hqi <;> simp_all

/-- Strong semismoothness of `projBox` wrt `projBoxJacobian` for `L ≤ U`. -/
theorem isStronglySemismoothWrtAt_projBox {L U : d → ℝ} (hLU : ∀ i, L i ≤ U i)
    (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt (projBox L U) (projBoxJacobian L U) x := by
  let 𝓜_i (i : d) (t : ℝ) : Set (ℝ →L[ℝ] ℝ) := {T | ∃ q ∈
    (if t < L i ∨ U i < t then ({0} : Set ℝ)
      else if t = L i ∨ t = U i then Icc 0 1 else {1}), q • ContinuousLinearMap.id ℝ ℝ = T}
  have hres := isStronglySemismoothWrtAt_coord_pw (fun i t ↦ max (L i) (min (U i) t)) 𝓜_i
    (fun i y ↦ strong_semismooth_projIcc (hLU i) y) x
  have hfun :
      (fun y : EuclideanSpace ℝ d ↦ WithLp.toLp 2 fun i ↦ max (L i) (min (U i) (y i))) =
      projBox L U := rfl
  have hM_eq : (fun y ↦ {T | ∃ q : d → ℝ,
      (∀ i, q i • ContinuousLinearMap.id ℝ ℝ ∈ 𝓜_i i (y i)) ∧ diagCLM q = T}) =
      projBoxJacobian L U := by
    ext y M; simp only [projBoxJacobian, Set.mem_ofPred_eq]
    refine exists_congr fun q ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
    exact ⟨fun ⟨q', hq', hqq⟩ ↦
        (by simpa using congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) hqq : q' = q i) ▸ hq',
      fun hq ↦ ⟨q i, hq, rfl⟩⟩
  rwa [hfun, hM_eq] at hres

/-- `ℓ_∞`-ball projection `{x | ∀ i, |x i| ≤ L}` for `0 ≤ L`. -/
@[expose] noncomputable def projLinfBall (L : ℝ) (x : EuclideanSpace ℝ d) :
    EuclideanSpace ℝ d :=
  projBox (fun _ ↦ -L) (fun _ ↦ L) x

/-- Generalized Jacobian of `projLinfBall L`. -/
@[expose] noncomputable def projLinfBallJacobian (L : ℝ) (x : EuclideanSpace ℝ d) :
    Set (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) :=
  {T | ∃ q : d → ℝ, (∀ i, q i ∈
    if L < |x i| then ({0} : Set ℝ) else if |x i| = L then Icc 0 1 else {1}) ∧ diagCLM q = T}

theorem projLinfBallJacobian_eq_projBoxJacobian {L : ℝ} (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ d) :
    projLinfBallJacobian L x = projBoxJacobian (fun _ ↦ -L) (fun _ ↦ L) x := by
  ext M; simp only [projLinfBallJacobian, projBoxJacobian, Set.mem_ofPred_eq]
  refine exists_congr fun q ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  have h1 : (L < |x i|) ↔ (x i < -L ∨ L < x i) := by rw [lt_abs, lt_neg, or_comm]
  have h2 : (|x i| = L) ↔ (x i = -L ∨ x i = L) := (abs_eq hL).trans or_comm
  simp only [h1, h2]

theorem projLinfBallJacobian_symm_psd {L : ℝ} (hL : 0 ≤ L) {x : EuclideanSpace ℝ d}
    {M : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d} (hM : M ∈ projLinfBallJacobian L x)
    (v w : EuclideanSpace ℝ d) :
    ⟪M v, w⟫ = ⟪v, M w⟫ ∧ 0 ≤ ⟪M v, v⟫ ∧ ⟪M v, v⟫ ≤ ‖v‖ ^ 2 := by
  rw [projLinfBallJacobian_eq_projBoxJacobian hL] at hM
  exact projBoxJacobian_symm_psd hM v w

theorem isStronglySemismoothWrtAt_projLinfBall {L : ℝ} (hL : 0 ≤ L) (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt (projLinfBall L) (projLinfBallJacobian L) x := by
  have h1 := isStronglySemismoothWrtAt_projBox (d := d) (L := fun _ ↦ -L) (U := fun _ ↦ L)
    (fun _ ↦ by linarith) x
  have hfun : projBox (d := d) (fun _ ↦ -L) (fun _ ↦ L) = projLinfBall L := rfl
  have hJ : projBoxJacobian (d := d) (fun _ ↦ -L) (fun _ ↦ L) = projLinfBallJacobian L :=
    funext fun y ↦ (projLinfBallJacobian_eq_projBoxJacobian hL y).symm
  rwa [hfun, hJ] at h1

end SignedConeBoxLinf

end ScalarAndBoxCones

section ClosedBallProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-branch generalized Jacobian of the Euclidean closed-ball projection
`TauCeti.projClosedBall 0 L` (`L > 0`). -/
@[expose] noncomputable def projClosedBallJacobian (L : ℝ) (x : H) : Set (H →L[ℝ] H) :=
  if ‖x‖ < L then {ContinuousLinearMap.id ℝ H}
  else if ‖x‖ = L then
    {ContinuousLinearMap.id ℝ H - (t / L ^ 2) • rankOneCLM x x | t ∈ Icc (0 : ℝ) 1}
  else
    {(L / ‖x‖) • (ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • rankOneCLM x x)}

theorem projClosedBallJacobian_symm_psd {L : ℝ} (hL : 0 < L) {x : H}
    {M : H →L[ℝ] H} (hM : M ∈ projClosedBallJacobian L x) (v w : H) :
    ⟪M v, w⟫ = ⟪v, M w⟫ ∧ 0 ≤ ⟪M v, v⟫ ∧ ⟪M v, v⟫ ≤ ‖v‖ ^ 2 := by
  dsimp only [projClosedBallJacobian] at hM
  split_ifs at hM with hlt heq
  · rw [mem_singleton_iff.1 hM]
    exact ⟨rfl, real_inner_self_nonneg, by simp⟩
  · obtain ⟨t, ht, rfl⟩ := hM
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        rankOneCLM_symm]
    · simp only [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
        rankOneCLM_apply, ← sq]
      have hcs : ⟪x, v⟫ ^ 2 ≤ L ^ 2 * ‖v‖ ^ 2 := by
        have h := rankOneCLM_le_norm_sq x v
        simp only [rankOneCLM_apply, real_inner_smul_left, ← sq, heq] at h; exact h
      have hsub : (t / L ^ 2) * ⟪x, v⟫ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
        calc (t / L ^ 2) * ⟪x, v⟫ ^ 2 ≤ (t / L ^ 2) * (L ^ 2 * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (div_nonneg ht.1 (sq_nonneg L))
          _ = t * ‖v‖ ^ 2 := by field_simp [hL.ne']
          _ ≤ 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)
      linarith
    · simp only [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
      linarith [mul_nonneg (div_nonneg ht.1 (sq_nonneg L)) (rankOneCLM_nonneg x v)]
  · rw [mem_singleton_iff.1 hM]
    have hxL : L < ‖x‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
    have hx0 : 0 < ‖x‖ := hL.trans hxL
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right]
    refine ⟨?_, ?_, ?_⟩
    · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        rankOneCLM_symm]
    · refine mul_nonneg (div_pos hL hx0).le ?_
      simp only [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
        rankOneCLM_apply, ← sq]
      have hcs := rankOneCLM_le_norm_sq x v
      simp only [rankOneCLM_apply, real_inner_smul_left, ← sq] at hcs
      have h1 : (1 / ‖x‖ ^ 2) * ⟪x, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
        calc (1 / ‖x‖ ^ 2) * ⟪x, v⟫ ^ 2
            ≤ (1 / ‖x‖ ^ 2) * (‖x‖ ^ 2 * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = ‖v‖ ^ 2 := by field_simp [hx0.ne']
      linarith
    · simp only [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
      have h1 : ‖v‖ ^ 2 - (1 / ‖x‖ ^ 2) * ⟪rankOneCLM x x v, v⟫ ≤ ‖v‖ ^ 2 := by
        linarith [mul_nonneg (by positivity : 0 ≤ 1 / ‖x‖ ^ 2) (rankOneCLM_nonneg x v)]
      calc (L / ‖x‖) * (‖v‖ ^ 2 - (1 / ‖x‖ ^ 2) * ⟪rankOneCLM x x v, v⟫)
          ≤ (L / ‖x‖) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (div_pos hL hx0).le
        _ ≤ 1 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((div_le_one hx0).2 hxL.le) (sq_nonneg _)
        _ = ‖v‖ ^ 2 := one_mul _

private lemma norm_le_one_of_mem_projClosedBallJacobian {L : ℝ} (hL : 0 < L) {y : H}
    {M : H →L[ℝ] H} (hM : M ∈ projClosedBallJacobian L y) : ‖M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  dsimp only [projClosedBallJacobian] at hM; split_ifs at hM with hlt heq
  · rw [mem_singleton_iff.1 hM]; simp
  · obtain ⟨t, ht, rfl⟩ := hM
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, rankOneCLM_apply]
    set u := (t / L ^ 2) • (⟪y, v⟫ • y)
    have hinner : ⟪v, u⟫ = (t / L ^ 2) * ⟪y, v⟫ ^ 2 := by
      simp [u, real_inner_smul_right, real_inner_comm v y, sq]
    have hunorm : ‖u‖ ^ 2 = (t ^ 2 / L ^ 2) * ⟪y, v⟫ ^ 2 := by
      simp only [u, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, heq]; field_simp [hL.ne']
    have hle : ‖v - u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, hinner, hunorm]
      have hcomp : t ^ 2 / L ^ 2 ≤ 2 * (t / L ^ 2) := by
        rw [show 2 * (t / L ^ 2) = (2 * t) / L ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by nlinarith [ht.1, ht.2]) (sq_nonneg L)
      nlinarith [sq_nonneg ⟪y, v⟫]
    simpa [one_mul] using le_of_sq_le_sq hle (norm_nonneg _)
  · rw [mem_singleton_iff.1 hM]
    have hyL : L < ‖y‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
    have hy0 : 0 < ‖y‖ := hL.trans hyL
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, rankOneCLM_apply]
    have horth : ‖v - (1 / ‖y‖ ^ 2) • (⟪y, v⟫ • y)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real]
      have hin :
          ⟪v, (1 / ‖y‖ ^ 2) • (⟪y, v⟫ • y)⟫ =
            (1 / ‖y‖ ^ 2) * ⟪y, v⟫ ^ 2 := by
        simp [real_inner_smul_right, real_inner_comm v y, sq]
      have hnm :
          ‖(1 / ‖y‖ ^ 2) • (⟪y, v⟫ • y)‖ ^ 2 =
            (1 / ‖y‖ ^ 2) * ⟪y, v⟫ ^ 2 := by
        simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp [hy0.ne']
      rw [hin, hnm]; nlinarith [div_nonneg (sq_nonneg ⟪y, v⟫) (sq_nonneg ‖y‖)]
    rw [norm_smul, Real.norm_of_nonneg (div_pos hL hy0).le, one_mul]
    calc (L / ‖y‖) * ‖v - (1 / ‖y‖ ^ 2) • (⟪y, v⟫ • y)‖
        ≤ 1 * ‖v‖ := mul_le_mul ((div_le_one hy0).2 hyL.le)
            (le_of_sq_le_sq horth (norm_nonneg _)) (norm_nonneg _) zero_le_one
      _ = ‖v‖ := one_mul _

private lemma closed_graph_projClosedBallJacobian_eq {L : ℝ} (hL : 0 < L)
    {x : H} (hx : ‖x‖ = L) {z : ℕ → H} {Ms : ℕ → H →L[ℝ] H} {M : H →L[ℝ] H}
    (hz : Tendsto z atTop (𝓝 x)) (hMs : ∀ n, Ms n ∈ projClosedBallJacobian L (z n))
    (hM : Tendsto Ms atTop (𝓝 M)) : M ∈ projClosedBallJacobian L x := by
  classical
  by_cases hzero : ∀ᶠ n in atTop, ‖z n‖ < L
  · have hev : ∀ᶠ n in atTop, ‖z n‖ < L := hzero
    have hev' : ∀ᶠ n in atTop, Ms n = ContinuousLinearMap.id ℝ H := hev.mono fun n hn ↦ by
      have := hMs n; dsimp only [projClosedBallJacobian] at this
      simp only [hn, ↓reduceIte, mem_singleton_iff] at this; exact this
    have hMeq : M = ContinuousLinearMap.id ℝ H :=
      tendsto_nhds_unique hM (tendsto_const_nhds.congr' (hev'.mono fun _ h ↦ h.symm))
    dsimp only [projClosedBallJacobian]
    simp only [hx, lt_irrefl, ↓reduceIte]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hMeq.symm⟩
  · have hinf : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, L ≤ ‖z (φ k)‖ :=
      Nat.exists_strictMono_subsequence (P := fun n ↦ L ≤ ‖z n‖) fun N ↦ by
        by_contra hall; push Not at hall
        exact hzero (eventually_atTop.2 ⟨N + 1, fun n hn ↦ hall n hn⟩)
    obtain ⟨φ, hφ, hφ_ge⟩ := hinf
    have hts (k : ℕ) : ∃ t ∈ Icc (0 : ℝ) 1,
        Ms (φ k) = (L / ‖z (φ k)‖) •
          (ContinuousLinearMap.id ℝ H -
            (t / ‖z (φ k)‖ ^ 2) • rankOneCLM (z (φ k)) (z (φ k))) := by
      have hmk := hMs (φ k); dsimp only [projClosedBallJacobian] at hmk
      simp only [not_lt.2 (hφ_ge k), ↓reduceIte] at hmk
      split_ifs at hmk with heqk
      · obtain ⟨t, ht, hteq⟩ := hmk
        exact ⟨t, ht, by rw [heqk, div_self hL.ne', one_smul, ← hteq]⟩
      · rw [mem_singleton_iff] at hmk; exact ⟨1, ⟨zero_le_one, le_rfl⟩, hmk⟩
    choose ts hts_mem hts_eq using hts
    obtain ⟨t₀, ht₀, ψ, hψ, ht_lim⟩ := isCompact_Icc.tendsto_subseq hts_mem
    have hz_sub : Tendsto (fun k ↦ z (φ (ψ k))) atTop (𝓝 x) :=
      hz.comp (hφ.comp hψ).tendsto_atTop
    have hnorm_sub : Tendsto (fun k ↦ ‖z (φ (ψ k))‖) atTop (𝓝 L) := by
      simpa [hx] using hz_sub.norm
    have hrk : Tendsto (fun k ↦ rankOneCLM (z (φ (ψ k))) (z (φ (ψ k)))) atTop
        (𝓝 (rankOneCLM x x)) :=
      (continuous_rankOneCLM.tendsto (x, x)).comp (hz_sub.prodMk_nhds hz_sub)
    have hs1 : Tendsto (fun k ↦ L / ‖z (φ (ψ k))‖) atTop (𝓝 (L / L)) :=
      tendsto_const_nhds.div hnorm_sub hL.ne'
    have hs2 :
        Tendsto (fun k ↦ ts (ψ k) / ‖z (φ (ψ k))‖ ^ 2) atTop (𝓝 (t₀ / L ^ 2)) :=
      ht_lim.div (hnorm_sub.pow 2) (pow_ne_zero 2 hL.ne')
    have hfull : Tendsto (fun k ↦ (L / ‖z (φ (ψ k))‖) •
        (ContinuousLinearMap.id ℝ H -
          (ts (ψ k) / ‖z (φ (ψ k))‖ ^ 2) •
            rankOneCLM (z (φ (ψ k))) (z (φ (ψ k))))) atTop
        (𝓝 ((L / L) • (ContinuousLinearMap.id ℝ H - (t₀ / L ^ 2) • rankOneCLM x x))) :=
      hs1.smul (tendsto_const_nhds.sub (hs2.smul hrk))
    rw [div_self hL.ne', one_smul] at hfull
    have hlim2 : Tendsto (fun k ↦ Ms (φ (ψ k))) atTop
        (𝓝 (ContinuousLinearMap.id ℝ H - (t₀ / L ^ 2) • rankOneCLM x x)) :=
      hfull.congr fun k ↦ (hts_eq (ψ k)).symm
    have hMeq : M = ContinuousLinearMap.id ℝ H - (t₀ / L ^ 2) • rankOneCLM x x :=
      tendsto_nhds_unique (hM.comp (hφ.comp hψ).tendsto_atTop) hlim2
    dsimp only [projClosedBallJacobian]
    simp only [hx, lt_irrefl, ↓reduceIte]
    exact ⟨t₀, ht₀, hMeq.symm⟩

private lemma closed_graph_projClosedBallJacobian_gt {L : ℝ} (hL : 0 < L)
    {x : H} (hx : L < ‖x‖) {z : ℕ → H} {Ms : ℕ → H →L[ℝ] H} {M : H →L[ℝ] H}
    (hz : Tendsto z atTop (𝓝 x)) (hMs : ∀ n, Ms n ∈ projClosedBallJacobian L (z n))
    (hM : Tendsto Ms atTop (𝓝 M)) : M ∈ projClosedBallJacobian L x := by
  have hev : ∀ᶠ n in atTop, L < ‖z n‖ := hz.norm.eventually (Ioi_mem_nhds hx)
  have hx0 : ‖x‖ ≠ 0 := (hL.trans hx).ne'
  have hnorm : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 ‖x‖) := hz.norm
  have hrk : Tendsto (fun n ↦ rankOneCLM (z n) (z n)) atTop (𝓝 (rankOneCLM x x)) :=
    (continuous_rankOneCLM.tendsto (x, x)).comp (hz.prodMk_nhds hz)
  have hs1 : Tendsto (fun n ↦ L / ‖z n‖) atTop (𝓝 (L / ‖x‖)) :=
    tendsto_const_nhds.div hnorm hx0
  have hs2 : Tendsto (fun n ↦ 1 / ‖z n‖ ^ 2) atTop (𝓝 (1 / ‖x‖ ^ 2)) :=
    tendsto_const_nhds.div (hnorm.pow 2) (pow_ne_zero 2 hx0)
  have hsub : Tendsto (fun n ↦
      ContinuousLinearMap.id ℝ H - (1 / ‖z n‖ ^ 2) • rankOneCLM (z n) (z n)) atTop
      (𝓝 (ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • rankOneCLM x x)) :=
    tendsto_const_nhds.sub (hs2.smul hrk)
  have hlim2 : Tendsto (fun n ↦ (L / ‖z n‖) •
      (ContinuousLinearMap.id ℝ H - (1 / ‖z n‖ ^ 2) • rankOneCLM (z n) (z n))) atTop
      (𝓝 ((L / ‖x‖) •
        (ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • rankOneCLM x x))) :=
    hs1.smul hsub
  have hev_eq : ∀ᶠ n in atTop,
      Ms n = (L / ‖z n‖) •
        (ContinuousLinearMap.id ℝ H - (1 / ‖z n‖ ^ 2) • rankOneCLM (z n) (z n)) :=
    hev.mono fun n hn ↦ by
      have hmk := hMs n; dsimp only [projClosedBallJacobian] at hmk
      simp only [hn.not_gt, hn.ne', ↓reduceIte, mem_singleton_iff] at hmk; exact hmk
  have hMeq : M = (L / ‖x‖) •
      (ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • rankOneCLM x x) :=
    tendsto_nhds_unique hM (hlim2.congr' (hev_eq.mono fun _ h ↦ h.symm))
  dsimp only [projClosedBallJacobian]
  simp only [hx.not_gt, hx.ne', ↓reduceIte, mem_singleton_iff]
  exact hMeq

/-- Compactness and upper semicontinuity of `projClosedBallJacobian L` (`L > 0`) in finite
dimensions. -/
theorem isCompactUSCAt_projClosedBallJacobian [FiniteDimensional ℝ H] {L : ℝ} (hL : 0 < L)
    (x : H) : IsCompactUSCAt (projClosedBallJacobian L) x := by
  refine isCompactUSCAt_of_closed_graph (.of_forall fun y ↦ ?_) (B := 1)
    (.of_forall fun _ _ hM ↦ norm_le_one_of_mem_projClosedBallJacobian hL hM)
    fun z Ms M hz hMs hM ↦ ?_
  · dsimp only [projClosedBallJacobian]; split_ifs
    · exact ⟨_, mem_singleton _⟩
    · exact ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    · exact ⟨_, mem_singleton _⟩
  · rcases lt_trichotomy ‖x‖ L with hx | hx | hx
    · have hev : ∀ᶠ n in atTop, Ms n = ContinuousLinearMap.id ℝ H :=
        (hz.norm.eventually (Iio_mem_nhds hx)).mono fun n hn ↦ by
          have := hMs n; dsimp only [projClosedBallJacobian] at this
          simp only [hn, ↓reduceIte, mem_singleton_iff] at this; exact this
      have hMeq : M = ContinuousLinearMap.id ℝ H :=
        tendsto_nhds_unique hM (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      simp [projClosedBallJacobian, hx, hMeq]
    · exact closed_graph_projClosedBallJacobian_eq hL hx hz hMs hM
    · exact closed_graph_projClosedBallJacobian_gt hL hx hz hMs hM

private lemma projClosedBall_quad_bnd {L : ℝ} (hL : 0 < L) {y h : H} (hy : L ≤ ‖y‖)
    (hL2 : L / 2 ≤ ‖y + h‖) :
    ‖(L / ‖y + h‖ - L / ‖y‖) • (y + h) -
        (-(L / ‖y + h‖ ^ 3) * ⟪y + h, h⟫) • (y + h)‖ ≤
      (6 * L / (L / 2) ^ 2) * ‖h‖ ^ 2 := by
  set z := y + h
  have hz0 : 0 < ‖z‖ := (half_pos hL).trans_le hL2
  have hy0 : 0 < ‖y‖ := hL.trans_le hy
  have hyz : 0 < ‖y‖ + ‖z‖ := add_pos hy0 hz0
  have hdiff_sq : ‖y‖ ^ 2 - ‖z‖ ^ 2 = -2 * ⟪z, h⟫ + ‖h‖ ^ 2 := by
    have : y = z - h := by simp [z]
    rw [this, norm_sub_sq_real]; ring
  have hdiff_norm : ‖y‖ - ‖z‖ = (-2 * ⟪z, h⟫ + ‖h‖ ^ 2) / (‖y‖ + ‖z‖) := by
    rw [eq_div_iff hyz.ne']; linarith
  have hid : L / ‖z‖ - L / ‖y‖ + (L / ‖z‖ ^ 3) * ⟪z, h⟫ =
      (L * (‖z‖ ^ 2 * ‖h‖ ^ 2 +
          ⟪z, h⟫ * ((‖y‖ - ‖z‖) * (2 * ‖z‖ + ‖y‖)))) /
        (‖y‖ * ‖z‖ ^ 3 * (‖y‖ + ‖z‖)) := by
    have hdiv : L / ‖z‖ - L / ‖y‖ = L * (‖y‖ - ‖z‖) / (‖y‖ * ‖z‖) := by
      field_simp [hy0.ne', hz0.ne']
    calc L / ‖z‖ - L / ‖y‖ + (L / ‖z‖ ^ 3) * ⟪z, h⟫
        = L * ((-2 * ⟪z, h⟫ + ‖h‖ ^ 2) / (‖y‖ + ‖z‖)) / (‖y‖ * ‖z‖) +
            (L / ‖z‖ ^ 3) * ⟪z, h⟫ := by
            rw [hdiv, hdiff_norm]
      _ = (L * (‖z‖ ^ 2 * ‖h‖ ^ 2 +
            ⟪z, h⟫ * ((‖y‖ - ‖z‖) * (2 * ‖z‖ + ‖y‖)))) /
            (‖y‖ * ‖z‖ ^ 3 * (‖y‖ + ‖z‖)) := by
            field_simp [hy0.ne', hz0.ne', hyz.ne']; ring
  have hnd : |‖y‖ - ‖z‖| ≤ ‖h‖ := by
    simpa [z, add_sub_cancel_left, norm_sub_rev] using abs_norm_sub_norm_le y z
  have hcs : |⟪z, h⟫| ≤ ‖z‖ * ‖h‖ := abs_real_inner_le_norm z h
  have hb1 :
      |‖z‖ ^ 2 * ‖h‖ ^ 2 + ⟪z, h⟫ * ((‖y‖ - ‖z‖) * (2 * ‖z‖ + ‖y‖))| ≤
      ‖z‖ ^ 2 * ‖h‖ ^ 2 + ‖z‖ * ‖h‖ * (‖h‖ * (2 * ‖z‖ + ‖y‖)) := by
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (by positivity)]) ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖ + ‖y‖)]
    exact mul_le_mul hcs (mul_le_mul_of_nonneg_right hnd (by positivity)) (by positivity)
      (by positivity)
  have hb2 : ‖z‖ ^ 2 * ‖h‖ ^ 2 + ‖z‖ * ‖h‖ * (‖h‖ * (2 * ‖z‖ + ‖y‖)) ≤
      3 * ‖z‖ * (‖y‖ + ‖z‖) * ‖h‖ ^ 2 := by
    have hnn : 0 ≤ ‖y‖ * ‖z‖ * ‖h‖ ^ 2 := by positivity
    linarith [show 3 * ‖z‖ * (‖y‖ + ‖z‖) * ‖h‖ ^ 2 -
        (‖z‖ ^ 2 * ‖h‖ ^ 2 + ‖z‖ * ‖h‖ * (‖h‖ * (2 * ‖z‖ + ‖y‖))) =
        2 * (‖y‖ * ‖z‖ * ‖h‖ ^ 2) by ring]
  have hvec : (L / ‖z‖ - L / ‖y‖) • z - (-(L / ‖z‖ ^ 3) * ⟪z, h⟫) • z =
      (L / ‖z‖ - L / ‖y‖ + (L / ‖z‖ ^ 3) * ⟪z, h⟫) • z := by
    rw [← sub_smul]; congr 1; ring
  rw [hvec, norm_smul, Real.norm_eq_abs, hid, abs_div, abs_mul, abs_of_pos hL,
    abs_of_pos (mul_pos (mul_pos hy0 (pow_pos hz0 3)) hyz)]
  have hle1 :
      L * |‖z‖ ^ 2 * ‖h‖ ^ 2 +
          ⟪z, h⟫ * ((‖y‖ - ‖z‖) * (2 * ‖z‖ + ‖y‖))| /
      (‖y‖ * ‖z‖ ^ 3 * (‖y‖ + ‖z‖)) * ‖z‖ ≤
      L * (3 * ‖z‖ * (‖y‖ + ‖z‖) * ‖h‖ ^ 2) /
        (‖y‖ * ‖z‖ ^ 3 * (‖y‖ + ‖z‖)) * ‖z‖ := by
    gcongr; exact hb1.trans hb2
  have hsimp :
      L * (3 * ‖z‖ * (‖y‖ + ‖z‖) * ‖h‖ ^ 2) /
        (‖y‖ * ‖z‖ ^ 3 * (‖y‖ + ‖z‖)) * ‖z‖ =
      (3 * L / (‖y‖ * ‖z‖)) * ‖h‖ ^ 2 := by
    field_simp [hy0.ne', hz0.ne', hyz.ne']
  have hle2 : 3 * L / (‖y‖ * ‖z‖) ≤ 6 * L / (L / 2) ^ 2 := by
    have hyz_ge : (L / 2) ^ 2 ≤ ‖y‖ * ‖z‖ := by nlinarith [hy, hL2, hL]
    calc 3 * L / (‖y‖ * ‖z‖) ≤ 3 * L / (L / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (half_pos hL)) hyz_ge
      _ ≤ 6 * L / (L / 2) ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  exact hle1.trans (hsimp ▸ mul_le_mul_of_nonneg_right hle2 (sq_nonneg _))

/-- Right directional derivative of `TauCeti.projClosedBall 0 L` (`L > 0`). -/
theorem hasRightDirDerivAt_projClosedBall {L : ℝ} (hL : 0 < L) (x : H) :
    ∃ D, HasRightDirDerivAt (TauCeti.projClosedBall 0 L) D x := by
  have hline (v : H) :
      Tendsto (fun t : ℝ ↦ ‖x + t • v‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖x‖) := by
    have hc : Tendsto (fun t : ℝ ↦ ‖x + t • v‖) (𝓝 (0 : ℝ))
        (𝓝 ‖x + (0 : ℝ) • v‖) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).norm).tendsto (0 : ℝ)
    simpa using hc.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy ‖x‖ L with hx | hx | hx
  · refine ⟨id, fun v ↦ tendsto_nhds_of_eventually_eq ?_⟩
    filter_upwards [self_mem_nhdsWithin, (hline v).eventually (Iio_mem_nhds hx)] with t
      (ht0 : 0 < t) hnt
    rw [TauCeti.projClosedBall_of_norm_sub_le (by simpa using hnt.le),
      TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx.le), add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]; rfl
  · refine ⟨fun v ↦ v - (max 0 ⟪x, v⟫ / L ^ 2) • x, fun v ↦ ?_⟩
    dsimp only
    by_cases hneg : ⟪x, v⟫ < 0
    · rw [max_eq_left hneg.le, zero_div, zero_smul, sub_zero]
      refine tendsto_nhds_of_eventually_eq ?_
      rcases eq_or_ne v 0 with rfl | hv0
      · simp at hneg
      · have hδ : (0 : ℝ) < (-2 * ⟪x, v⟫) / ‖v‖ ^ 2 :=
          div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.2 hv0))
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        have hsq : ‖x + t • v‖ ^ 2 < L ^ 2 := by
          rw [norm_add_sq_real, hx, real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg ht.1.le, mul_pow]
          have h1 : t * ‖v‖ ^ 2 < -2 * ⟪x, v⟫ :=
            (lt_div_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hv0))).1 ht.2
          nlinarith [ht.1]
        have hnorm : ‖x + t • v‖ < L := lt_of_pow_lt_pow_left₀ 2 hL.le hsq
        rw [TauCeti.projClosedBall_of_norm_sub_le (by simpa using hnorm.le),
          TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx.le), add_sub_cancel_left,
          smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
    · have hxv : 0 ≤ ⟪x, v⟫ := not_lt.1 hneg
      rw [max_eq_right hxv]
      have hgt :
          ∀ᶠ t : ℝ in 𝓝[>] 0, L < ‖x + t • v‖ ∨ (⟪x, v⟫ = 0 ∧ v = 0) := by
        by_cases hv0 : v = 0
        · exact .of_forall fun _ ↦ Or.inr ⟨by simp [hv0], hv0⟩
        · filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
          left; refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
          rw [norm_add_sq_real, hx, real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg ht0.le, mul_pow]
          have hv2 : 0 < t ^ 2 * ‖v‖ ^ 2 :=
            mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos (norm_pos_iff.2 hv0))
          nlinarith [mul_nonneg ht0.le hxv]
      have hnx : Tendsto (fun t : ℝ ↦ ‖x + t • v‖) (𝓝[>] 0) (𝓝 L) := hx ▸ hline v
      have hquot : Tendsto (fun t : ℝ ↦ (‖x + t • v‖ - L) / t) (𝓝[>] 0)
          (𝓝 (⟪x, v⟫ / L)) := by
        have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, (‖x + t • v‖ - L) / t =
            (2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) / (‖x + t • v‖ + L) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
          have hdiff : (‖x + t • v‖ - L) * (‖x + t • v‖ + L) =
              t * (2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) := by
            have hsq := norm_add_sq_real x (t • v)
            rw [hx, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hsq
            linarith
          have hden : ‖x + t • v‖ + L ≠ 0 :=
            (add_pos_of_nonneg_of_pos (norm_nonneg _) hL).ne'
          rw [div_eq_div_iff ht0.ne' hden]; linarith
        have hlim0 :
            Tendsto (fun t : ℝ ↦ (2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) / (‖x + t • v‖ + L))
            (𝓝[>] 0) (𝓝 ((2 * ⟪x, v⟫ + 0 * ‖v‖ ^ 2) / (L + L))) :=
          (tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)).div
            (hnx.add tendsto_const_nhds) (by linarith)
        refine (hlim0.congr' (heq.mono fun _ h ↦ h.symm)).trans ?_
        rw [zero_mul, add_zero, show (2 * ⟪x, v⟫) / (L + L) = ⟪x, v⟫ / L by ring]
      have hcoeff : Tendsto (fun t : ℝ ↦ (1 - L / ‖x + t • v‖) / t) (𝓝[>] 0)
          (𝓝 (⟪x, v⟫ / L ^ 2)) := by
        have h1 := hquot.div hnx hL.ne'
        have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
            (1 - L / ‖x + t • v‖) / t =
              ((‖x + t • v‖ - L) / t) / ‖x + t • v‖ := by
          filter_upwards [hnx.eventually (Ioi_mem_nhds (half_lt_self hL))] with t ht
          field_simp [((half_pos hL).trans ht).ne']
        refine (h1.congr' (heq.mono fun _ h ↦ h.symm)).trans ?_
        rw [div_div, ← sq]
      have h2 : Tendsto (fun t : ℝ ↦ L / ‖x + t • v‖ - 1) (𝓝[>] 0) (𝓝 0) := by
        have hsub : Tendsto (fun t : ℝ ↦ L / ‖x + t • v‖ - (1 : ℝ)) (𝓝[>] 0)
            (𝓝 (L / L - 1)) :=
          (tendsto_const_nhds.div hnx hL.ne').sub tendsto_const_nhds
        rwa [div_self hL.ne', sub_self] at hsub
      have hlim : Tendsto (fun t : ℝ ↦
          v - ((1 - L / ‖x + t • v‖) / t) • x +
            (L / ‖x + t • v‖ - 1) • v) (𝓝[>] 0)
          (𝓝 (v - (⟪x, v⟫ / L ^ 2) • x)) := by
        simpa using (tendsto_const_nhds.sub (hcoeff.smul_const x)).add (h2.smul_const v)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hgt] with t (ht0 : 0 < t) hcase
      rcases hcase with hlt | ⟨_, rfl⟩
      · rw [TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hlt),
          TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx.le)]
        simp only [zero_add, sub_zero]
        have h1 : (L / ‖x + t • v‖) • (x + t • v) - x =
            (L / ‖x + t • v‖ - 1) • x + (L / ‖x + t • v‖) • (t • v) := by
          rw [smul_add, sub_smul, one_smul]; abel
        rw [h1, smul_add, smul_smul, smul_smul, smul_smul]
        have hc1 : t⁻¹ * (L / ‖x + t • v‖ - 1) = -((1 - L / ‖x + t • v‖) / t) := by
          field_simp [ht0.ne']; ring
        have hc2 : t⁻¹ * (L / ‖x + t • v‖) * t = L / ‖x + t • v‖ := by
          field_simp [ht0.ne']
        rw [hc1, hc2, neg_smul, sub_smul, one_smul]; module
      · have hle0 : ‖x + t • (0 : H) - 0‖ ≤ L := by simpa using hx.le
        have hle1 : ‖x - 0‖ ≤ L := by simpa using hx.le
        rw [TauCeti.projClosedBall_of_norm_sub_le hle0, TauCeti.projClosedBall_of_norm_sub_le hle1]
        simp [hx, div_self hL.ne']
  · have hx0 : 0 < ‖x‖ := hL.trans hx
    let A : H →L[ℝ] H :=
      (L / ‖x‖) • (ContinuousLinearMap.id ℝ H - (1 / ‖x‖ ^ 2) • rankOneCLM x x)
    refine ⟨A, fun v ↦ ?_⟩
    have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, L < ‖x + t • v‖ :=
      (hline v).eventually (Ioi_mem_nhds hx)
    have hlim : Tendsto (fun t : ℝ ↦ (L / ‖x + t • v‖) • v -
        ((L / ‖x + t • v‖ - L / ‖x‖) / t) • (-x)) (𝓝[>] 0) (𝓝 (A v)) := by
      have hquot : Tendsto (fun t : ℝ ↦ (‖x + t • v‖ - ‖x‖) / t) (𝓝[>] 0)
          (𝓝 (⟪x, v⟫ / ‖x‖)) := by
        have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, (‖x + t • v‖ - ‖x‖) / t =
            (2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) / (‖x + t • v‖ + ‖x‖) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
          have hsq := norm_add_sq_real x (t • v)
          rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hsq
          have hden : ‖x + t • v‖ + ‖x‖ ≠ 0 :=
            (add_pos_of_nonneg_of_pos (norm_nonneg _) hx0).ne'
          rw [div_eq_div_iff ht0.ne' hden]; linarith
        have hlim0 : Tendsto
            (fun t : ℝ ↦ (2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) / (‖x + t • v‖ + ‖x‖))
            (𝓝[>] 0) (𝓝 ((2 * ⟪x, v⟫ + 0 * ‖v‖ ^ 2) / (‖x‖ + ‖x‖))) :=
          ((tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const
            (‖v‖ ^ 2))).div ((hline v).add tendsto_const_nhds)
              (by linarith : ‖x‖ + ‖x‖ ≠ 0))
        refine (hlim0.congr' (heq.mono fun _ h ↦ h.symm)).trans ?_
        rw [zero_mul, add_zero,
          show (2 * ⟪x, v⟫) / (‖x‖ + ‖x‖) = ⟪x, v⟫ / ‖x‖ by ring]
      have hcoeff : Tendsto (fun t : ℝ ↦ (L / ‖x + t • v‖ - L / ‖x‖) / t) (𝓝[>] 0)
          (𝓝 (-(L * ⟪x, v⟫ / ‖x‖ ^ 3))) := by
        have h1 : Tendsto
            (fun t : ℝ ↦
              -(L * ((‖x + t • v‖ - ‖x‖) / t) / (‖x‖ * ‖x + t • v‖)))
            (𝓝[>] 0) (𝓝 (-(L * (⟪x, v⟫ / ‖x‖) / (‖x‖ * ‖x‖)))) :=
          ((tendsto_const_nhds.mul hquot).div (tendsto_const_nhds.mul (hline v))
            (mul_pos hx0 hx0).ne').neg
        have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, (L / ‖x + t • v‖ - L / ‖x‖) / t =
            -(L * ((‖x + t • v‖ - ‖x‖) / t) / (‖x‖ * ‖x + t • v‖)) := by
          filter_upwards [self_mem_nhdsWithin, hgt] with t (ht0 : 0 < t) ht
          field_simp [ht0.ne', hx0.ne', (hL.trans ht).ne']; ring
        refine (h1.congr' (heq.mono fun _ h ↦ h.symm)).trans ?_
        have hc : -(L * (⟪x, v⟫ / ‖x‖) / (‖x‖ * ‖x‖)) =
            -(L * ⟪x, v⟫ / ‖x‖ ^ 3) := by
          field_simp [hx0.ne']
        rw [hc]
      have hcomb := (((tendsto_const_nhds (x := L)).div (hline v) hx0.ne').smul_const v).sub
        (hcoeff.smul_const (-x))
      refine hcomb.trans ?_
      have heqA : (L / ‖x‖) • v - (-(L * ⟪x, v⟫ / ‖x‖ ^ 3)) • (-x) = A v := by
        simp only [A, smul_apply, sub_apply, ContinuousLinearMap.id_apply, rankOneCLM_apply]
        rw [smul_sub, smul_smul, smul_smul, smul_neg, neg_smul, neg_neg, sub_eq_add_neg,
          sub_eq_add_neg, ← neg_smul, ← neg_smul]
        congr 2; field_simp [hx0.ne']
      rw [heqA]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hgt] with t (ht0 : 0 < t) ht
    rw [TauCeti.projClosedBall_of_lt_norm_sub (by simpa using ht),
      TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hx)]
    simp only [zero_add, sub_zero]
    have h1 : (L / ‖x + t • v‖) • (x + t • v) - (L / ‖x‖) • x =
        (L / ‖x + t • v‖) • (t • v) + (L / ‖x + t • v‖ - L / ‖x‖) • x := by
      rw [smul_add, sub_smul]; abel
    rw [h1, smul_add, smul_smul, smul_smul, smul_smul]
    have hc1 : t⁻¹ * (L / ‖x + t • v‖) * t = L / ‖x + t • v‖ := by
      field_simp [ht0.ne']
    have hc2 : t⁻¹ * (L / ‖x + t • v‖ - L / ‖x‖) =
        (L / ‖x + t • v‖ - L / ‖x‖) / t := by
      ring
    rw [hc1, hc2, smul_neg, sub_neg_eq_add]

/-- Strong semismoothness of `TauCeti.projClosedBall 0 L` (`L > 0`) wrt
`projClosedBallJacobian L`. -/
theorem isStronglySemismoothWrtAt_projClosedBall [FiniteDimensional ℝ H] {L : ℝ} (hL : 0 < L)
    (x : H) :
    IsStronglySemismoothWrtAt (TauCeti.projClosedBall 0 L) (projClosedBallJacobian L) x := by
  refine ⟨⟨1, univ, univ_mem, LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun y z ↦ by
        simpa [dist_eq_norm] using
          TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 hL.le y z)⟩,
    isCompactUSCAt_projClosedBallJacobian hL x, hasRightDirDerivAt_projClosedBall hL x, ?_⟩
  have hshift : Tendsto (fun h : H ↦ ‖x + h‖) (𝓝 (0 : H)) (𝓝 ‖x‖) := by
    simpa using ((continuous_const.add continuous_id).norm).tendsto (0 : H)
  have hrem_bnd (y h : H) (hy : L ≤ ‖y‖) (hyh : L < ‖y + h‖) :
      ‖(L / ‖y‖ - L / ‖y + h‖) • h‖ ≤ (L / (L / 2) ^ 2) * ‖h‖ ^ 2 := by
    have hy0 : 0 < ‖y‖ := hL.trans_le hy
    have hyh0 : 0 < ‖y + h‖ := hL.trans hyh
    have hnd : |‖y + h‖ - ‖y‖| ≤ ‖h‖ := by
      simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (y + h) y
    rw [norm_smul, Real.norm_eq_abs,
      show L / ‖y‖ - L / ‖y + h‖ = L * (‖y + h‖ - ‖y‖) / (‖y‖ * ‖y + h‖) by
        field_simp [hy0.ne', hyh0.ne'],
      abs_div, abs_mul, abs_of_pos hL, abs_of_pos (mul_pos hy0 hyh0)]
    have hden : (L / 2) ^ 2 ≤ ‖y‖ * ‖y + h‖ := by nlinarith [hy, hyh, hL]
    calc L * |‖y + h‖ - ‖y‖| / (‖y‖ * ‖y + h‖) * ‖h‖
        ≤ L * ‖h‖ / (L / 2) ^ 2 * ‖h‖ := by gcongr
      _ = L / (L / 2) ^ 2 * ‖h‖ ^ 2 := by ring
  rcases lt_trichotomy ‖x‖ L with hx | hx | hx
  · refine ⟨0, le_rfl, (hshift.eventually (Iio_mem_nhds hx)).mono fun h hh M hM ↦ ?_⟩
    dsimp only [projClosedBallJacobian] at hM
    simp only [hh, ↓reduceIte, mem_singleton_iff] at hM; subst hM
    rw [TauCeti.projClosedBall_of_norm_sub_le (by simpa using hh.le),
      TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx.le)]; simp
  · refine ⟨max (1 / (2 * L)) (7 * L / (L / 2) ^ 2), by positivity,
      ((hx ▸ hshift).eventually (Ici_mem_nhds (half_lt_self hL))).mono fun h hh M hM ↦ ?_⟩
    dsimp only [projClosedBallJacobian] at hM
    split_ifs at hM with hlt heq
    · rw [mem_singleton_iff.1 hM, TauCeti.projClosedBall_of_norm_sub_le (by simpa using hlt.le),
        TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx.le)]
      simp only [add_sub_cancel_left, ContinuousLinearMap.id_apply, sub_self, norm_zero]
      positivity
    · obtain ⟨t, ht, rfl⟩ := hM
      rw [TauCeti.projClosedBall_of_norm_sub_le (by simpa using heq.le),
        TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx.le)]
      have hdot : 2 * ⟪x + h, h⟫ = ‖h‖ ^ 2 := by
        have hsq : ‖x‖ ^ 2 = ‖(x + h) - h‖ ^ 2 := by simp
        rw [norm_sub_sq_real, hx, heq] at hsq; linarith
      have hdiff : x + h - x -
          (ContinuousLinearMap.id ℝ H - (t / L ^ 2) • rankOneCLM (x + h) (x + h)) h =
          ((t / L ^ 2) * ⟪x + h, h⟫) • (x + h) := by
        simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, rankOneCLM_apply]
        rw [smul_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, heq, abs_mul,
        abs_of_nonneg (div_nonneg ht.1 (sq_nonneg L)),
        show ⟪x + h, h⟫ = ‖h‖ ^ 2 / 2 by linarith, abs_of_nonneg (by positivity)]
      calc (t / L ^ 2) * (‖h‖ ^ 2 / 2) * L = t * (1 / (2 * L)) * ‖h‖ ^ 2 := by
            field_simp [hL.ne']
        _ ≤ 1 * (1 / (2 * L)) * ‖h‖ ^ 2 := by gcongr; exact ht.2
        _ = (1 / (2 * L)) * ‖h‖ ^ 2 := by rw [one_mul]
        _ ≤ max (1 / (2 * L)) (7 * L / (L / 2) ^ 2) * ‖h‖ ^ 2 := by
            gcongr; exact le_max_left _ _
    · rw [mem_singleton_iff.1 hM]
      have hgt : L < ‖x + h‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      rw [TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hgt),
        TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx.le)]
      simp only [zero_add, sub_zero]
      have hdiff : (L / ‖x + h‖) • (x + h) - x -
          ((L / ‖x + h‖) • (ContinuousLinearMap.id ℝ H -
            (1 / ‖x + h‖ ^ 2) • rankOneCLM (x + h) (x + h))) h =
          ((L / ‖x + h‖ - L / ‖x‖) • (x + h) -
            (-(L / ‖x + h‖ ^ 3) * ⟪x + h, h⟫) • (x + h)) +
          (L / ‖x‖ - L / ‖x + h‖) • h := by
        simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
          rankOneCLM_apply, hx, div_self hL.ne']
        rw [smul_sub, smul_smul, smul_smul]
        have hc : L / ‖x + h‖ * (1 / ‖x + h‖ ^ 2) * ⟪x + h, h⟫ =
            (L / ‖x + h‖ ^ 3) * ⟪x + h, h⟫ := by ring
        rw [hc, neg_mul, neg_smul, sub_neg_eq_add, sub_smul, sub_smul, one_smul]; module
      rw [hdiff]
      calc ‖((L / ‖x + h‖ - L / ‖x‖) • (x + h) -
                (-(L / ‖x + h‖ ^ 3) * ⟪x + h, h⟫) • (x + h)) +
              (L / ‖x‖ - L / ‖x + h‖) • h‖
          ≤ (6 * L / (L / 2) ^ 2) * ‖h‖ ^ 2 + (L / (L / 2) ^ 2) * ‖h‖ ^ 2 :=
              (norm_add_le _ _).trans (add_le_add (projClosedBall_quad_bnd hL hx.ge hh)
                (hrem_bnd x h hx.ge hgt))
        _ = (7 * L / (L / 2) ^ 2) * ‖h‖ ^ 2 := by ring
        _ ≤ max (1 / (2 * L)) (7 * L / (L / 2) ^ 2) * ‖h‖ ^ 2 := by
            gcongr; exact le_max_right _ _
  · refine ⟨7 * L / (L / 2) ^ 2, by positivity,
      (hshift.eventually (Ioi_mem_nhds hx)).mono fun h hh M hM ↦ ?_⟩
    dsimp only [projClosedBallJacobian] at hM
    simp only [hh.not_gt, hh.ne', ↓reduceIte, mem_singleton_iff] at hM; subst hM
    rw [TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hh),
      TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hx)]
    simp only [zero_add, sub_zero]
    have hdiff : (L / ‖x + h‖) • (x + h) - (L / ‖x‖) • x -
        ((L / ‖x + h‖) • (ContinuousLinearMap.id ℝ H -
          (1 / ‖x + h‖ ^ 2) • rankOneCLM (x + h) (x + h))) h =
        ((L / ‖x + h‖ - L / ‖x‖) • (x + h) -
          (-(L / ‖x + h‖ ^ 3) * ⟪x + h, h⟫) • (x + h)) +
        (L / ‖x‖ - L / ‖x + h‖) • h := by
      simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, rankOneCLM_apply]
      rw [smul_sub, smul_smul, smul_smul]
      have hc : L / ‖x + h‖ * (1 / ‖x + h‖ ^ 2) * ⟪x + h, h⟫ =
          (L / ‖x + h‖ ^ 3) * ⟪x + h, h⟫ := by ring
      rw [hc, neg_mul, neg_smul, sub_neg_eq_add, sub_smul, sub_smul]; module
    rw [hdiff]
    calc ‖((L / ‖x + h‖ - L / ‖x‖) • (x + h) -
              (-(L / ‖x + h‖ ^ 3) * ⟪x + h, h⟫) • (x + h)) +
            (L / ‖x‖ - L / ‖x + h‖) • h‖
        ≤ (6 * L / (L / 2) ^ 2) * ‖h‖ ^ 2 + (L / (L / 2) ^ 2) * ‖h‖ ^ 2 :=
            (norm_add_le _ _).trans (add_le_add
              (projClosedBall_quad_bnd hL hx.le (by linarith [hh])) (hrem_bnd x h hx.le hh))
      _ = (7 * L / (L / 2) ^ 2) * ‖h‖ ^ 2 := by ring

end ClosedBallProjection

end ConcreteProjections

end Optimization
