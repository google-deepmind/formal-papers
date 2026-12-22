module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SimilarityMatrix
public import PaperLib.Analysis.CompletelyMonotone.Schoenberg

import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup

/-!
# Small-Scale Asymptotics of Metric Magnitude, Cayley--Menger Determinants, and Excess Matrices

This module develops the small-scale ($t \to 0^+$, i.e., $q = \mathrm{e}^{-t} \to 1^-$) asymptotics
of Leinster's metric magnitude $\mathrm{Mag}(t X) = \mathrm{Mag}(X; \mathrm{e}^{-t})$ on finite
pseudo-metric and metric spaces:

1. **Guarded small-scale magnitude limits**:
   `PaperLib.MagnitudeHomology.HasSmallScaleMagnitudeLimit`,
   `PaperLib.MagnitudeHomology.AdmitsSmallScaleMagnitudeLimit`, and
   `PaperLib.MagnitudeHomology.smallScaleMagnitudeLimit` (guarded by explicit existence hypotheses).
2. **Distance, Cayley--Menger, and basepoint excess matrices**:
   `PaperLib.MagnitudeHomology.distanceMatrix` ($D_X$),
   `PaperLib.MagnitudeHomology.roffYoshinagaInvariant` ($F_X$),
   `PaperLib.MagnitudeHomology.cayleyMengerMatrix` ($\mathrm{CM}_X$), and
   `PaperLib.MagnitudeHomology.basepointExcessMatrix` ($E^{(x_0)}_X$), with Gomi's block-congruence
   identities $\det(\mathrm{CM}_X) = -\langle \mathbf{1}, \mathrm{adj}(D_X)\mathbf{1}\rangle
   = (-1)^{|X|} \det(E^{(x_0)}_X)$ and $F_X = \det(E^{(x_0)}_X)$.
3. **Large-scale diagonal dominance and small-scale analytic invertibility**: on every finite metric
   space, $Z_{\mathrm{e}^{-t}}$ satisfies strict diagonal dominance for $t > T_0$ and—by isolated
   zeros of $t \mapsto \det(Z_{\mathrm{e}^{-t}})$—is invertible on $(0, t_0)$.
4. **Conditionally negative-definite (negative-type) lower bound**: Schoenberg's characterization
   $d \text{ conditionally negative definite} \iff \forall t > 0,\, Z_{\mathrm{e}^{-t}} \succeq 0$,
   the positive-semidefinite weighting bound $\sum_{x \in X} w(x) \ge 1$ on nonempty spaces, and
   $L \ge 1$ for nonempty finite metric spaces of negative type.
5. **Roff--Yoshinaga / Gomi small-scale limit theorem and separating witnesses**: whenever a finite
   pseudo-metric space admits $x_0 \in X$ with $\det(E^{(x_0)}_X) \neq 0$ (or $F_X \neq 0$),
   $\lim_{t \to 0^+} \mathrm{Mag}(X; \mathrm{e}^{-t}) = 1$; separating witnesses on `TwoPointInt`,
   `Empty`, and `FirstCoordIntPair`.

## Main definitions

* `PaperLib.MagnitudeHomology.HasSmallScaleMagnitudeLimit`,
  `PaperLib.MagnitudeHomology.AdmitsSmallScaleMagnitudeLimit`,
  `PaperLib.MagnitudeHomology.smallScaleMagnitudeLimit`: small-scale magnitude limit predicate,
  existence predicate, and guarded limit value.
* `PaperLib.MagnitudeHomology.distanceMatrix`, `PaperLib.MagnitudeHomology.roffYoshinagaInvariant`,
  `PaperLib.MagnitudeHomology.cayleyMengerMatrix`,
  `PaperLib.MagnitudeHomology.basepointExcessMatrix`: distance matrix, Roff--Yoshinaga invariant,
  bordered Cayley--Menger matrix, and Gomi's basepoint excess matrix.

## Main results

* `PaperLib.MagnitudeHomology.det_cayleyMengerMatrix_eq_neg_dotProduct_adjugate`,
  `PaperLib.MagnitudeHomology.det_cayleyMengerMatrix_eq_neg_one_pow_mul_det_basepointExcessMatrix`,
  `PaperLib.MagnitudeHomology.roffYoshinagaInvariant_eq_det_basepointExcessMatrix`: block-congruence
  and basepoint-independence determinant identities.
* `PaperLib.MagnitudeHomology.exists_pos_isStrictlyDiagDominantScale_exp_of_gt`,
  `PaperLib.MagnitudeHomology.exists_pos_isUnit_similarityMatrix_exp`: large-scale diagonal
  dominance and small-scale analytic invertibility of $Z_{\mathrm{e}^{-t}}$ on finite metric spaces.
* `PaperLib.MagnitudeHomology.isConditionallyNegDef_dist_iff_posSemidef_similarityMatrix_exp`,
  `PaperLib.MagnitudeHomology.one_le_metricMagnitude_of_posSemidef`,
  `PaperLib.MagnitudeHomology.one_le_smallScaleMagnitudeLimit_of_isConditionallyNegDef`: Schoenberg
  bridge and negative-type small-scale lower bound $L \ge 1$.
* `PaperLib.MagnitudeHomology.hasSmallScaleMagnitudeLimit_one_of_det_basepointExcessMatrix_ne_zero`
  and
  `PaperLib.MagnitudeHomology.hasSmallScaleMagnitudeLimit_one_of_roffYoshinagaInvariant_ne_zero`:
  Roff--Yoshinaga / Gomi small-scale limit $\mathrm{SSL}(X) = 1$.

## References

* T. Leinster, *The magnitude of metric spaces*, Documenta Mathematica 18 (2013), 857--905,
  DOI `10.4171/dm/415`.
* M. W. Meckes, *Positive definite metric spaces*, Positivity 17 (2013), 733--757,
  DOI `10.1007/s11117-012-0202-8`.
* I. J. Schoenberg, *Metric spaces and positive definite functions*, Transactions of the American
  Mathematical Society 44 (1938), 522--536, DOI `10.1090/s0002-9947-1938-1501980-0`.
* L. Liberti, C. Lavor, N. Maculan, and A. Mucherino, *Euclidean distance geometry and
  applications*, SIAM Review 56 (2014), 3--69, DOI `10.1137/120875909`.
* Tsubasa Kamiyama, *Small-Scale Magnitude Below One for Cyclic Two-Chunk Finite Metric Spaces*,
  arXiv:2606.00707 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set
open scoped Topology

namespace PaperLib.MagnitudeHomology

/-! ### 1. Small-scale magnitude limit predicates and guarded limit value -/

section SmallScaleLimitDefs

variable (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X]

/-- A finite pseudo-metric space $X$ *has small-scale magnitude limit* $L \in \mathbb{R}$ if
$\lim_{t \to 0^+} \mathrm{Mag}(X; \mathrm{e}^{-t}) = L$. -/
def HasSmallScaleMagnitudeLimit (L : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ metricMagnitude X (Real.exp (-t))) (𝓝[>] 0) (𝓝 L)

lemma hasSmallScaleMagnitudeLimit_def (L : ℝ) :
    HasSmallScaleMagnitudeLimit X L =
      Tendsto (fun t : ℝ ↦ metricMagnitude X (Real.exp (-t))) (𝓝[>] 0) (𝓝 L) := by rfl

/-- A finite pseudo-metric space $X$ *admits a small-scale magnitude limit* if there exists
$L \in \mathbb{R}$ such that `HasSmallScaleMagnitudeLimit X L`. -/
def AdmitsSmallScaleMagnitudeLimit : Prop := ∃ L : ℝ, HasSmallScaleMagnitudeLimit X L

lemma admitsSmallScaleMagnitudeLimit_def :
    AdmitsSmallScaleMagnitudeLimit X = ∃ L : ℝ, HasSmallScaleMagnitudeLimit X L := by rfl

/-- The small-scale magnitude limit $\mathrm{SSL}(X) := \lim_{t \to 0^+} \mathrm{Mag}(X;
\mathrm{e}^{-t})$ of a finite pseudo-metric space $X$, meaningful whenever
`AdmitsSmallScaleMagnitudeLimit X` holds. -/
noncomputable def smallScaleMagnitudeLimit : ℝ :=
  limUnder (𝓝[>] 0) (fun t : ℝ ↦ metricMagnitude X (Real.exp (-t)))

lemma smallScaleMagnitudeLimit_def :
    smallScaleMagnitudeLimit X =
      limUnder (𝓝[>] 0) (fun t : ℝ ↦ metricMagnitude X (Real.exp (-t))) := by rfl

variable {X}

@[simp, grind =]
lemma hasSmallScaleMagnitudeLimit_iff {L : ℝ} :
    HasSmallScaleMagnitudeLimit X L ↔
      Tendsto (fun t : ℝ ↦ metricMagnitude X (Real.exp (-t))) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- Uniqueness of the small-scale magnitude limit of a finite pseudo-metric space $X$. -/
theorem HasSmallScaleMagnitudeLimit.unique {L₁ L₂ : ℝ} (h₁ : HasSmallScaleMagnitudeLimit X L₁)
    (h₂ : HasSmallScaleMagnitudeLimit X L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

@[grind =]
lemma admitsSmallScaleMagnitudeLimit_iff :
    AdmitsSmallScaleMagnitudeLimit X ↔ ∃ L : ℝ, HasSmallScaleMagnitudeLimit X L := Iff.rfl

/-- Any witness `HasSmallScaleMagnitudeLimit X L` certifies `AdmitsSmallScaleMagnitudeLimit X`. -/
theorem HasSmallScaleMagnitudeLimit.admitsSmallScaleMagnitudeLimit {L : ℝ}
    (h : HasSmallScaleMagnitudeLimit X L) : AdmitsSmallScaleMagnitudeLimit X := ⟨L, h⟩

/-- When `HasSmallScaleMagnitudeLimit X L` holds, `smallScaleMagnitudeLimit X = L`. -/
theorem HasSmallScaleMagnitudeLimit.smallScaleMagnitudeLimit_eq {L : ℝ}
    (h : HasSmallScaleMagnitudeLimit X L) : smallScaleMagnitudeLimit X = L := by
  exact h.limUnder_eq

/-- When `AdmitsSmallScaleMagnitudeLimit X` holds, `smallScaleMagnitudeLimit X` is the small-scale
magnitude limit of $X$. -/
theorem AdmitsSmallScaleMagnitudeLimit.hasSmallScaleMagnitudeLimit
    (h : AdmitsSmallScaleMagnitudeLimit X) :
    HasSmallScaleMagnitudeLimit X (smallScaleMagnitudeLimit X) := by
  obtain ⟨L, hL⟩ := h; rwa [hL.smallScaleMagnitudeLimit_eq]

end SmallScaleLimitDefs

/-! ### 2. Distance, Roff--Yoshinaga, Cayley--Menger, and basepoint excess matrices -/

section MatrixDefs

variable (X : Type*) [PseudoMetricSpace X]

/-- The real distance matrix $D_X = (d(x, y))_{x, y \in X}$ of a pseudo-metric space $X$. -/
noncomputable def distanceMatrix : Matrix X X ℝ := Matrix.of fun x y ↦ dist x y

lemma distanceMatrix_def : distanceMatrix X = Matrix.of fun x y ↦ dist x y := by rfl

@[simp, grind =]
lemma distanceMatrix_apply (x y : X) : distanceMatrix X x y = dist x y := by rfl

@[simp]
theorem distanceMatrix_diag : (distanceMatrix X).diag = 0 := by ext x; simp

/-- The distance matrix $D_X$ of any pseudo-metric space $X$ is symmetric. -/
theorem isSymm_distanceMatrix : (distanceMatrix X).IsSymm := by
  ext x y; simp [Matrix.transpose_apply, dist_comm]

@[simp]
lemma transpose_distanceMatrix : (distanceMatrix X)ᵀ = distanceMatrix X :=
  (isSymm_distanceMatrix X).eq

/-- The Roff--Yoshinaga invariant $F_X := (-1)^{|X| - 1} \langle \mathbf{1},
\mathrm{adj}(D_X)\mathbf{1}\rangle$ of a finite pseudo-metric space $X$. -/
noncomputable def roffYoshinagaInvariant [Fintype X] [DecidableEq X] : ℝ :=
  (-1 : ℝ) ^ ((Fintype.card X : ℤ) - 1) * (1 ⬝ᵥ ((distanceMatrix X).adjugate *ᵥ 1))

lemma roffYoshinagaInvariant_def [Fintype X] [DecidableEq X] :
    roffYoshinagaInvariant X =
      (-1 : ℝ) ^ ((Fintype.card X : ℤ) - 1) * (1 ⬝ᵥ ((distanceMatrix X).adjugate *ᵥ 1)) := by
  rfl

/-- On a nonempty finite pseudo-metric space $X$, the integer-power sign in
`roffYoshinagaInvariant X` agrees with the natural-number power $(-1)^{|X| - 1}$. -/
theorem roffYoshinagaInvariant_of_nonempty [Fintype X] [DecidableEq X] [Nonempty X] :
    roffYoshinagaInvariant X =
      (-1 : ℝ) ^ (Fintype.card X - 1) * (1 ⬝ᵥ ((distanceMatrix X).adjugate *ᵥ 1)) := by
  have hpos : 1 ≤ Fintype.card X := Fintype.card_pos
  have hexp : ((Fintype.card X : ℤ) - 1) = ((Fintype.card X - 1 : ℕ) : ℤ) := by omega
  rw [roffYoshinagaInvariant_def, hexp, zpow_natCast]

/-- The bordered Cayley--Menger matrix
$\mathrm{CM}_X = \begin{pmatrix} 0 & \mathbf{1}^{\mathsf{T}} \\ \mathbf{1} & D_X \end{pmatrix}$
indexed by `Unit ⊕ X`. -/
noncomputable def cayleyMengerMatrix : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateRow Unit 1) (Matrix.replicateCol Unit 1) (distanceMatrix X)

lemma cayleyMengerMatrix_def :
    cayleyMengerMatrix X =
      Matrix.fromBlocks 0 (Matrix.replicateRow Unit 1) (Matrix.replicateCol Unit 1)
        (distanceMatrix X) := by rfl

@[simp, grind =]
lemma cayleyMengerMatrix_apply_inl_inl (u v : Unit) :
    cayleyMengerMatrix X (Sum.inl u) (Sum.inl v) = 0 := by rfl

@[simp, grind =]
lemma cayleyMengerMatrix_apply_inl_inr (u : Unit) (y : X) :
    cayleyMengerMatrix X (Sum.inl u) (Sum.inr y) = 1 := by rfl

@[simp, grind =]
lemma cayleyMengerMatrix_apply_inr_inl (x : X) (v : Unit) :
    cayleyMengerMatrix X (Sum.inr x) (Sum.inl v) = 1 := by rfl

@[simp, grind =]
lemma cayleyMengerMatrix_apply_inr_inr (x y : X) :
    cayleyMengerMatrix X (Sum.inr x) (Sum.inr y) = dist x y := by rfl

/-- The bordered Cayley--Menger matrix $\mathrm{CM}_X$ is symmetric. -/
theorem isSymm_cayleyMengerMatrix : (cayleyMengerMatrix X).IsSymm := by
  ext (u | x) (v | y) <;> simp [Matrix.transpose_apply, dist_comm]

@[simp]
lemma transpose_cayleyMengerMatrix : (cayleyMengerMatrix X)ᵀ = cayleyMengerMatrix X :=
  (isSymm_cayleyMengerMatrix X).eq

/-- Gomi's $(|X| - 1) \times (|X| - 1)$ basepoint excess matrix
$E^{(x_0)}_X(x, y) := d(x, x_0) + d(y, x_0) - d(x, y)$ on $\{x \in X \mid x \neq x_0\}$. -/
noncomputable def basepointExcessMatrix (x₀ : X) :
    Matrix {x : X // x ≠ x₀} {x : X // x ≠ x₀} ℝ :=
  Matrix.of fun x y ↦ dist x.val x₀ + dist y.val x₀ - dist x.val y.val

lemma basepointExcessMatrix_def (x₀ : X) :
    basepointExcessMatrix X x₀ =
      Matrix.of fun x y ↦ dist x.val x₀ + dist y.val x₀ - dist x.val y.val := by rfl

@[simp, grind =]
lemma basepointExcessMatrix_apply (x₀ : X) (x y : {x : X // x ≠ x₀}) :
    basepointExcessMatrix X x₀ x y = dist x.val x₀ + dist y.val x₀ - dist x.val y.val := by rfl

lemma basepointExcessMatrix_apply_self (x₀ : X) (x : {x : X // x ≠ x₀}) :
    basepointExcessMatrix X x₀ x x = 2 * dist x.val x₀ := by simp [two_mul]

/-- The basepoint excess matrix $E^{(x_0)}_X$ is symmetric. -/
theorem isSymm_basepointExcessMatrix (x₀ : X) : (basepointExcessMatrix X x₀).IsSymm := by
  ext x y; simp [Matrix.transpose_apply, dist_comm]; ring

@[simp]
lemma transpose_basepointExcessMatrix (x₀ : X) :
    (basepointExcessMatrix X x₀)ᵀ = basepointExcessMatrix X x₀ :=
  (isSymm_basepointExcessMatrix X x₀).eq

/-- By the triangle inequality, every entry of `basepointExcessMatrix X x₀` is nonnegative. -/
theorem basepointExcessMatrix_nonneg (x₀ : X) (x y : {x : X // x ≠ x₀}) :
    0 ≤ basepointExcessMatrix X x₀ x y := by
  rw [basepointExcessMatrix_apply, sub_nonneg, dist_comm y.val x₀]
  exact dist_triangle x.val x₀ y.val

end MatrixDefs

/-! ### 3. Large-scale diagonal dominance and small-scale analytic invertibility -/

section EventualInvertibility

/-- On any finite metric space $X$, there exists a threshold $T_0 > 0$ such that for all $t > T_0$,
the rescaled similarity matrix $Z_{\mathrm{e}^{-t}}$ satisfies strict diagonal dominance. -/
theorem exists_pos_isStrictlyDiagDominantScale_exp_of_gt (X : Type*) [MetricSpace X] [Fintype X]
    [DecidableEq X] :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ < t → IsStrictlyDiagDominantScale X (Real.exp (-t)) := by
  obtain ⟨q₀, hq₀_pos, hq₀_le, hdom⟩ := exists_pos_isStrictlyDiagDominantScale X
  let T₀ : ℝ := 1 - Real.log q₀
  have hlog_nonpos : Real.log q₀ ≤ 0 := Real.log_nonpos hq₀_pos.le hq₀_le
  refine ⟨T₀, by linarith, fun t ht ↦ hdom (Real.exp (-t)) (Real.exp_pos _) ?_⟩
  rw [← Real.exp_log hq₀_pos]
  exact Real.exp_lt_exp.mpr (by dsimp [T₀] at ht; linarith)

/-- Entries of the rescaled similarity matrix $Z_{\mathrm{e}^{-t}}$ rewrite as
$\mathrm{e}^{-t d(x, y)}$. -/
theorem similarityMatrix_exp_neg_apply (X : Type*) [PseudoMetricSpace X] (t : ℝ) (x y : X) :
    similarityMatrix X (Real.exp (-t)) x y = Real.exp (-(t * dist x y)) := by
  rw [similarityMatrix_apply, ← Real.exp_mul, neg_mul]

private lemma analyticOnNhd_det_similarityMatrix_exp (X : Type*) [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (similarityMatrix X (Real.exp (-t))).det) univ := by
  have heq : (fun t : ℝ ↦ (similarityMatrix X (Real.exp (-t))).det) =
      ∑ σ : Equiv.Perm X, fun t : ℝ ↦
        (Equiv.Perm.sign σ : ℝ) * (∏ x : X, fun s : ℝ ↦ Real.exp (-(s * dist (σ x) x))) t := by
    funext t
    rw [Matrix.det_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_apply]
    simp_rw [similarityMatrix_exp_neg_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine Finset.analyticOnNhd_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul ?_
  exact Finset.analyticOnNhd_prod Finset.univ fun x _ ↦
    ((analyticOnNhd_id.mul analyticOnNhd_const).neg).rexp

/-- On any finite metric space $X$, there exists $t_0 > 0$ such that the rescaled similarity matrix
$Z_{\mathrm{e}^{-t}}$ is invertible for every $t \in (0, t_0)$. -/
theorem exists_pos_isUnit_similarityMatrix_exp (X : Type*) [MetricSpace X] [Fintype X]
    [DecidableEq X] :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → IsUnit (similarityMatrix X (Real.exp (-t))) := by
  obtain ⟨T₀, _, hdom⟩ := exists_pos_isStrictlyDiagDominantScale_exp_of_gt X
  let f : ℝ → ℝ := fun t ↦ (similarityMatrix X (Real.exp (-t))).det
  have hf_anal : AnalyticOnNhd ℝ f univ := analyticOnNhd_det_similarityMatrix_exp X
  have hf_ne : f (T₀ + 1) ≠ 0 := by
    have hu : IsUnit (similarityMatrix X (Real.exp (-(T₀ + 1)))) :=
      (hdom (T₀ + 1) (by linarith)).isUnit_similarityMatrix
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hpunct : ∀ᶠ t : ℝ in 𝓝[≠] 0, f t ≠ 0 := by
    rcases (hf_anal 0 (mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hall := hf_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ 0) hzero
      exact hf_ne (hall (mem_univ (T₀ + 1)))
    · exact hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpunct
  obtain ⟨t₀, ht₀, hball⟩ := hpunct
  refine ⟨t₀, ht₀, fun t ht_pos ht_lt ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hball (by rwa [Real.dist_0_eq_abs, abs_of_pos ht_pos]) ht_pos.ne'

end EventualInvertibility

/-! ### 4. Conditionally negative-definite metrics and small-scale lower bound -/

section ConditionallyNegDefBound

/-- Schoenberg's exponential characterization for pseudo-metric similarity matrices: the distance
kernel `dist : X → X → ℝ` is conditionally negative definite if and only if
`similarityMatrix X (Real.exp (-t))` is positive semidefinite for every $t > 0$. -/
theorem isConditionallyNegDef_dist_iff_posSemidef_similarityMatrix_exp {X : Type*}
    [PseudoMetricSpace X] :
    TauCeti.IsConditionallyNegDef (dist : X → X → ℝ) ↔
      ∀ t : ℝ, 0 < t → (similarityMatrix X (Real.exp (-t))).PosSemidef := by
  rw [TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_pos]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  have heq : (fun x y : X ↦ Real.exp (-(t * dist x y))) = similarityMatrix X (Real.exp (-t)) := by
    ext x y; exact (similarityMatrix_exp_neg_apply X t x y).symm
  rw [heq]

/-- If `dist : X → X → ℝ` is conditionally negative definite on a pseudo-metric space $X$, then
`similarityMatrix X (Real.exp (-t))` is positive semidefinite for every $t \ge 0$. -/
theorem posSemidef_similarityMatrix_exp_of_isConditionallyNegDef {X : Type*}
    [PseudoMetricSpace X] (hcnd : TauCeti.IsConditionallyNegDef (dist : X → X → ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    (similarityMatrix X (Real.exp (-t))).PosSemidef := by
  have h := hcnd.posSemidef_real_exp_of_nonneg ht
  have heq : (fun x y : X ↦ Real.exp (-(t * dist x y))) = similarityMatrix X (Real.exp (-t)) := by
    ext x y; exact (similarityMatrix_exp_neg_apply X t x y).symm
  exact heq ▸ h

/-- On any nonempty finite pseudo-metric space $X$, if Leinster's similarity matrix $Z_q$ is
positive semidefinite and $w$ is a weighting at scale $q$, then $\sum_{x \in X} w(x) \ge 1$. -/
theorem one_le_sum_of_posSemidef_of_isWeightingVector {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [Nonempty X] {q : ℝ} (hpsd : (similarityMatrix X q).PosSemidef) {w : X → ℝ}
    (hw : IsWeightingVector q w) :
    1 ≤ ∑ x : X, w x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let Z : Matrix X X ℝ := similarityMatrix X q
  let δ : X → ℝ := Pi.single x₀ 1
  have hnonneg : 0 ≤ (w - δ) ⬝ᵥ (Z *ᵥ (w - δ)) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (w - δ)
  have hZw : Z *ᵥ w = 1 := isWeightingVector_iff.mp hw
  have hw1 : w ⬝ᵥ (1 : X → ℝ) = ∑ x : X, w x := by simp [dotProduct]
  have hδ1 : δ ⬝ᵥ (1 : X → ℝ) = 1 := by simp [δ]
  have hwZδ : w ⬝ᵥ (Z *ᵥ δ) = 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_similarityMatrix, hZw]; simp [δ]
  have hδZδ : δ ⬝ᵥ (Z *ᵥ δ) = 1 := by simp [δ, Z]
  have hexpand : (w - δ) ⬝ᵥ (Z *ᵥ (w - δ)) = (∑ x : X, w x) - 1 := by
    rw [mulVec_sub, hZw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hw1, hδ1, hwZδ, hδZδ]
    ring
  linarith

/-- On any nonempty finite pseudo-metric space $X$, if $Z_q$ is invertible and positive
semidefinite, then $\mathrm{Mag}(X; q) \ge 1$. -/
theorem one_le_metricMagnitude_of_posSemidef {X : Type*} [PseudoMetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] {q : ℝ} (hu : IsUnit (similarityMatrix X q))
    (hpsd : (similarityMatrix X q).PosSemidef) :
    1 ≤ metricMagnitude X q := by
  rw [metricMagnitude_eq_sum_of_isWeightingVector hu (isWeightingVector_inv_mulVec_one hu)]
  exact one_le_sum_of_posSemidef_of_isWeightingVector hpsd (isWeightingVector_inv_mulVec_one hu)

/-- On any nonempty finite pseudo-metric space $X$ with conditionally negative-definite distance,
$\mathrm{Mag}(X; \mathrm{e}^{-t}) \ge 1$ for every $t \ge 0$ at which $Z_{\mathrm{e}^{-t}}$ is
invertible. -/
theorem one_le_metricMagnitude_exp_of_isConditionallyNegDef {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [DecidableEq X] [Nonempty X]
    (hcnd : TauCeti.IsConditionallyNegDef (dist : X → X → ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (hu : IsUnit (similarityMatrix X (Real.exp (-t)))) :
    1 ≤ metricMagnitude X (Real.exp (-t)) :=
  one_le_metricMagnitude_of_posSemidef hu
    (posSemidef_similarityMatrix_exp_of_isConditionallyNegDef hcnd ht)

/-- If $X$ is a nonempty finite metric space whose distance kernel is conditionally negative
definite and `HasSmallScaleMagnitudeLimit X L` holds, then $1 \le L$. -/
theorem one_le_of_isConditionallyNegDef_of_hasSmallScaleMagnitudeLimit {X : Type*} [MetricSpace X]
    [Fintype X] [DecidableEq X] [Nonempty X]
    (hcnd : TauCeti.IsConditionallyNegDef (dist : X → X → ℝ)) {L : ℝ}
    (hlim : HasSmallScaleMagnitudeLimit X L) :
    1 ≤ L := by
  obtain ⟨t₀, ht₀, hunit⟩ := exists_pos_isUnit_similarityMatrix_exp X
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  exact one_le_metricMagnitude_exp_of_isConditionallyNegDef hcnd ht.1.le (hunit t ht.1 ht.2)

/-- If $X$ is a nonempty finite metric space whose distance kernel is conditionally negative
definite and `AdmitsSmallScaleMagnitudeLimit X` holds, then $1 \le \mathrm{SSL}(X)$. -/
theorem one_le_smallScaleMagnitudeLimit_of_isConditionallyNegDef {X : Type*} [MetricSpace X]
    [Fintype X] [DecidableEq X] [Nonempty X]
    (hcnd : TauCeti.IsConditionallyNegDef (dist : X → X → ℝ))
    (hadm : AdmitsSmallScaleMagnitudeLimit X) :
    1 ≤ smallScaleMagnitudeLimit X :=
  one_le_of_isConditionallyNegDef_of_hasSmallScaleMagnitudeLimit hcnd
    hadm.hasSmallScaleMagnitudeLimit

end ConditionallyNegDefBound

/-! ### 5. Cayley--Menger determinant and Gomi's basepoint excess congruence -/

section CayleyMengerAndExcess

private def equivSubNeSumUnit {ι : Type*} [DecidableEq ι] (v₀ : ι) :
    {x : ι // x ≠ v₀} ⊕ Unit ≃ ι where
  toFun := Sum.elim Subtype.val fun _ ↦ v₀
  invFun x := if hx : x = v₀ then Sum.inr () else Sum.inl ⟨x, hx⟩
  left_inv s := by cases s with | inl x => simp [x.property] | inr _ => simp
  right_inv x := by by_cases hx : x = v₀ <;> simp [hx]

private lemma card_eq_card_sub_ne_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v₀ : ι) :
    Fintype.card ι = Fintype.card {x : ι // x ≠ v₀} + 1 := by
  rw [← Fintype.card_congr (equivSubNeSumUnit v₀), Fintype.card_sum,
    Fintype.card_unique (α := Unit)]

private def equivFinTwoSumSubNe {ι : Type*} [DecidableEq ι] (v₀ : ι) :
    Fin 2 ⊕ {x : ι // x ≠ v₀} ≃ Unit ⊕ ι where
  toFun
    | Sum.inl 0 => Sum.inl ()
    | Sum.inl 1 => Sum.inr v₀
    | Sum.inr y => Sum.inr y.val
  invFun
    | Sum.inl () => Sum.inl 0
    | Sum.inr x => if hx : x = v₀ then Sum.inl 1 else Sum.inr ⟨x, hx⟩
  left_inv s := by rcases s with i | y <;> [fin_cases i <;> simp; simp [y.property]]
  right_inv s := by
    rcases s with ⟨⟩ | x
    · rfl
    · by_cases hx : x = v₀ <;> [subst hx; skip] <;> simp [*]

variable (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X]

/-- Bordered determinant identity for the Cayley--Menger matrix:
$\det(\mathrm{CM}_X) = -\langle \mathbf{1}, \mathrm{adj}(D_X)\mathbf{1}\rangle$. -/
theorem det_cayleyMengerMatrix_eq_neg_dotProduct_adjugate :
    (cayleyMengerMatrix X).det = -(1 ⬝ᵥ ((distanceMatrix X).adjugate *ᵥ 1)) := by
  let e : X ⊕ Unit ≃ Unit ⊕ X := Equiv.sumComm X Unit
  rw [← Matrix.det_submatrix_equiv_self e (cayleyMengerMatrix X)]
  have hsub : (cayleyMengerMatrix X).submatrix e e =
      Matrix.fromBlocks (distanceMatrix X) (Matrix.replicateCol Unit 1)
        (Matrix.replicateRow Unit 1) (Matrix.of fun _ _ ↦ (0 : ℝ)) := by
    ext (x | ⟨⟩) (y | ⟨⟩) <;> rfl
  rw [hsub, Matrix.det_fromBlocks_border]; ring

/-- Gomi's block-congruence determinant identity: for every finite pseudo-metric space $X$ and
basepoint $x_0 \in X$, $\det(\mathrm{CM}_X) = (-1)^{|X|} \det(E^{(x_0)}_X)$. -/
theorem det_cayleyMengerMatrix_eq_neg_one_pow_mul_det_basepointExcessMatrix (x₀ : X) :
    (cayleyMengerMatrix X).det = (-1 : ℝ) ^ Fintype.card X * (basepointExcessMatrix X x₀).det := by
  let ι := {x : X // x ≠ x₀}
  let e : Fin 2 ⊕ ι ≃ Unit ⊕ X := equivFinTwoSumSubNe x₀
  let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let A₁₂ : Matrix (Fin 2) ι ℝ := Matrix.of fun i y ↦ if i = 0 then 1 else dist y.val x₀
  let Dι : Matrix ι ι ℝ := Matrix.of fun x y ↦ dist x.val y.val
  let B : Matrix (Fin 2) ι ℝ := Matrix.of fun i y ↦ if i = 0 then -dist y.val x₀ else -1
  let Q : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ := Matrix.fromBlocks 1 B 0 1
  have hsub : (cayleyMengerMatrix X).submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ Dι := by
    ext (i | x) (j | y)
    · fin_cases i <;> fin_cases j <;> simp [e, equivFinTwoSumSubNe, A₁₁]
    · fin_cases i <;> [rfl; simp [e, equivFinTwoSumSubNe, A₁₂, dist_comm]]
    · fin_cases j <;> [rfl; simp [e, equivFinTwoSumSubNe, A₁₂]]
    · rfl
  have hA₁₁B : A₁₁ * B + A₁₂ = 0 := by
    ext i y; fin_cases i <;> simp [A₁₁, B, A₁₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA₁₁ : Bᵀ * A₁₁ + A₁₂ᵀ = 0 := by
    have hA₁₁_symm : A₁₁ᵀ = A₁₁ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have ht := congrArg Matrix.transpose hA₁₁B
    rwa [Matrix.transpose_add, Matrix.transpose_mul, hA₁₁_symm, Matrix.transpose_zero] at ht
  have h22 : Bᵀ * A₁₂ + Dι = -basepointExcessMatrix X x₀ := by
    ext x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      B, A₁₂, Dι, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.neg_apply,
      basepointExcessMatrix_apply]
    ring
  have hcong : Qᵀ * ((cayleyMengerMatrix X).submatrix e e) * Q =
      Matrix.fromBlocks A₁₁ 0 0 (-basepointExcessMatrix X x₀) := by
    have hQT : Qᵀ = Matrix.fromBlocks 1 0 Bᵀ 1 := by simp [Q, Matrix.fromBlocks_transpose]
    rw [hQT, hsub, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, hA₁₁B, hBA₁₁, h22]
  have hQdet : Q.det = 1 := by simp [Q]
  have hA₁₁det : A₁₁.det = -1 := by simp [A₁₁, Matrix.det_fin_two]
  have hdet_cong := congrArg Matrix.det hcong
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQdet, one_mul, mul_one,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, hA₁₁det,
    show -basepointExcessMatrix X x₀ = (-1 : ℝ) • basepointExcessMatrix X x₀ by simp,
    Matrix.det_smul] at hdet_cong
  rw [hdet_cong, card_eq_card_sub_ne_add_one x₀, pow_succ]; ring

/-- Basepoint-independence of the excess determinant: for every finite pseudo-metric space $X$ and
every $x_0 \in X$, $F_X = \det(E^{(x_0)}_X)$. -/
theorem roffYoshinagaInvariant_eq_det_basepointExcessMatrix (x₀ : X) :
    roffYoshinagaInvariant X = (basepointExcessMatrix X x₀).det := by
  have : Nonempty X := ⟨x₀⟩
  have hcm1 := det_cayleyMengerMatrix_eq_neg_dotProduct_adjugate X
  have hcm2 := det_cayleyMengerMatrix_eq_neg_one_pow_mul_det_basepointExcessMatrix X x₀
  have hdot : 1 ⬝ᵥ ((distanceMatrix X).adjugate *ᵥ 1) =
      -((-1 : ℝ) ^ Fintype.card X * (basepointExcessMatrix X x₀).det) := by linarith
  rw [roffYoshinagaInvariant_of_nonempty, hdot, card_eq_card_sub_ne_add_one x₀,
    Nat.add_sub_cancel, pow_succ]
  have hsq : (-1 : ℝ) ^ Fintype.card {x : X // x ≠ x₀} *
      (-1 : ℝ) ^ Fintype.card {x : X // x ≠ x₀} = 1 := by rw [← mul_pow]; norm_num
  linear_combination (basepointExcessMatrix X x₀).det * hsq

end CayleyMengerAndExcess

/-! ### 6. Roff--Yoshinaga / Gomi small-scale magnitude limit theorem -/

section NondegenerateExcessLimit

private lemma one_dotProduct_adjugate_mulVec_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) :
    1 ⬝ᵥ (M.adjugate *ᵥ 1) = M.det - (M - Matrix.of fun _ _ ↦ 1).det := by
  let ones : Matrix ι ι R := Matrix.of fun _ _ ↦ 1
  let B : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
    Matrix.fromBlocks M (Matrix.replicateCol Unit 1) (Matrix.replicateRow Unit 1)
      (Matrix.of fun _ _ ↦ 1)
  let Q : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R :=
    Matrix.fromBlocks 1 0 (-Matrix.replicateRow Unit 1) 1
  have hBdet : B.det = M.det - 1 ⬝ᵥ (M.adjugate *ᵥ 1) := by
    simpa only [mul_one] using Matrix.det_fromBlocks_border M 1 1 1
  have hQdet : Q.det = 1 := by simp [Q]
  have hBQ : B * Q = Matrix.fromBlocks (M - ones) (Matrix.replicateCol Unit 1) 0 1 := by
    dsimp only [B, Q]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero]
    ext (x | ⟨⟩) (y | ⟨⟩) <;> simp [ones, sub_eq_add_neg, Matrix.mul_apply]
  have hBQdet : (B * Q).det = (M - ones).det := by
    rw [hBQ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [Matrix.det_mul, hQdet, mul_one, hBdet] at hBQdet
  exact eq_sub_of_add_eq (by linear_combination -hBQdet)

private lemma sum_inv_eq_det_sub_det_div_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (∑ x : ι, ∑ y : ι, M⁻¹ x y) = (M.det - (M - Matrix.of fun _ _ ↦ 1).det) / M.det := by
  have hsum : (∑ x : ι, ∑ y : ι, M⁻¹ x y) = 1 ⬝ᵥ (M⁻¹ *ᵥ 1) := by simp [dotProduct, mulVec]
  rw [hsum, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, one_dotProduct_adjugate_mulVec_one, div_eq_inv_mul]

private lemma shear_congruence_fromBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N₁₁ : Matrix ι ι ℝ) (u : ι → ℝ) (c : ℝ) :
    let P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
      Matrix.fromBlocks 1 0 (-Matrix.replicateRow Unit 1) 1
    Pᵀ * Matrix.fromBlocks N₁₁ (Matrix.replicateCol Unit u) (Matrix.replicateRow Unit u)
        (Matrix.of fun _ _ ↦ c) * P =
      Matrix.fromBlocks (Matrix.of fun x y ↦ N₁₁ x y - u x - u y + c)
        (Matrix.replicateCol Unit (fun x ↦ u x - c))
        (Matrix.replicateRow Unit (fun y ↦ u y - c))
        (Matrix.of fun _ _ ↦ c) := by
  intro P
  have hPT : Pᵀ = Matrix.fromBlocks 1 (-Matrix.replicateCol Unit 1) 0 1 := by
    simp [P, Matrix.fromBlocks_transpose]
  rw [hPT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add]
  ext (x | ⟨⟩) (y | ⟨⟩)
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.neg_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.one_apply,
      Matrix.of_apply]
    ring
  · simp [Matrix.mul_apply, sub_eq_add_neg]
  · simp [Matrix.mul_apply, sub_eq_add_neg]
  · simp

private lemma tendsto_exp_neg_mul_sub_one_div_zero_right (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.exp (-(t * a)) - 1) / t) (𝓝[>] 0) (𝓝 (-a)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * a))) (-a) 0 := by
    simpa using ((hasDerivAt_mul_const a).neg).exp (x := 0)
  simpa only [zero_add, Real.exp_zero, neg_zero, zero_mul, smul_eq_mul, inv_mul_eq_div] using
    hd.tendsto_slope_zero_right

private noncomputable def scaledBasepointVec {X : Type*} [PseudoMetricSpace X] (x₀ : X) (t : ℝ)
    (x : {x : X // x ≠ x₀}) : ℝ :=
  (Real.exp (-(t * dist x.val x₀)) - 1) / t

private noncomputable def scaledExcessMatrix {X : Type*} [PseudoMetricSpace X] (x₀ : X) (t : ℝ) :
    Matrix {x : X // x ≠ x₀} {x : X // x ≠ x₀} ℝ :=
  Matrix.of fun x y ↦
    (Real.exp (-(t * dist x.val y.val)) - 1) / t - scaledBasepointVec x₀ t x -
      scaledBasepointVec x₀ t y

variable {X : Type*} [PseudoMetricSpace X] [Fintype X] [DecidableEq X]

private lemma basepoint_det_and_magnitude_ratio (x₀ : X) [Nonempty {x : X // x ≠ x₀}] {t : ℝ}
    (ht : t ≠ 0) :
    let v := scaledBasepointVec x₀ t
    let A := scaledExcessMatrix x₀ t
    let ones : Matrix X X ℝ := Matrix.of fun _ _ ↦ 1
    let Z : Matrix X X ℝ := similarityMatrix X (Real.exp (-t))
    Z.det = t ^ Fintype.card {x : X // x ≠ x₀} * (A.det - t * (v ⬝ᵥ (A.adjugate *ᵥ v))) ∧
      Z.det - (Z - ones).det = t ^ Fintype.card {x : X // x ≠ x₀} * A.det := by
  intro v A ones Z
  let ι := {x : X // x ≠ x₀}
  let e : ι ⊕ Unit ≃ X := equivSubNeSumUnit x₀
  let P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    Matrix.fromBlocks 1 0 (-Matrix.replicateRow Unit 1) 1
  have hPdet : P.det = 1 := by simp [P]
  have ht_mul_v (x : ι) : t * v x = Z x.val x₀ - 1 := by
    change t * ((Real.exp (-(t * dist x.val x₀)) - 1) / t) =
      similarityMatrix X (Real.exp (-t)) x.val x₀ - 1
    rw [similarityMatrix_exp_neg_apply]; exact mul_div_cancel₀ _ ht
  have ht_mul_A (x y : ι) : t * A x y = Z x.val y.val - Z x.val x₀ - Z y.val x₀ + 1 := by
    have hxy : t * ((Real.exp (-(t * dist x.val y.val)) - 1) / t) = Z x.val y.val - 1 := by
      change _ = similarityMatrix X (Real.exp (-t)) x.val y.val - 1
      rw [similarityMatrix_exp_neg_apply]; exact mul_div_cancel₀ _ ht
    have hexp : t * A x y =
        t * ((Real.exp (-(t * dist x.val y.val)) - 1) / t) - t * v x - t * v y := by
      dsimp only [A, scaledExcessMatrix, v]; rw [Matrix.of_apply]; ring
    rw [hexp, hxy, ht_mul_v x, ht_mul_v y]; ring
  have hZ_sub : Z.submatrix e e =
      Matrix.fromBlocks (Matrix.of fun x y : ι ↦ Z x.val y.val)
        (Matrix.replicateCol Unit fun x : ι ↦ Z x.val x₀)
        (Matrix.replicateRow Unit fun y : ι ↦ Z y.val x₀)
        (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
    ext (x | ⟨⟩) (y | ⟨⟩) <;> [rfl; rfl; simp [e, equivSubNeSumUnit, Z, dist_comm];
      simp [e, equivSubNeSumUnit, Z]]
  have hZones_sub : (Z - ones).submatrix e e =
      Matrix.fromBlocks (Matrix.of fun x y : ι ↦ Z x.val y.val - 1)
        (Matrix.replicateCol Unit fun x : ι ↦ Z x.val x₀ - 1)
        (Matrix.replicateRow Unit fun y : ι ↦ Z y.val x₀ - 1)
        (Matrix.of fun _ _ ↦ (0 : ℝ)) := by
    ext (x | ⟨⟩) (y | ⟨⟩) <;> [rfl; rfl; simp [e, equivSubNeSumUnit, Z, ones, dist_comm];
      simp [e, equivSubNeSumUnit, Z, ones]]
  have hZ_cong : Pᵀ * Z.submatrix e e * P =
      Matrix.fromBlocks (t • A) (Matrix.replicateCol Unit (t • v))
        (Matrix.replicateRow Unit (t • v)) (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
    rw [hZ_sub, shear_congruence_fromBlocks]
    ext (x | ⟨⟩) (y | ⟨⟩) <;> [simp [ht_mul_A]; simp [ht_mul_v]; simp [ht_mul_v]; rfl]
  have hZones_cong : Pᵀ * (Z - ones).submatrix e e * P =
      Matrix.fromBlocks (t • A) (Matrix.replicateCol Unit (t • v))
        (Matrix.replicateRow Unit (t • v)) (Matrix.of fun _ _ ↦ (0 : ℝ)) := by
    rw [hZones_sub, shear_congruence_fromBlocks]
    ext (x | ⟨⟩) (y | ⟨⟩)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        ht_mul_A]
      ring
    · simp [ht_mul_v]
    · simp [ht_mul_v]
    · rfl
  have hZ_det : Z.det = (t • A).det - (t • v) ⬝ᵥ ((t • A).adjugate *ᵥ (t • v)) := by
    have hd := congrArg Matrix.det hZ_cong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPdet, one_mul, mul_one,
      Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_border, mul_one] at hd
    exact hd
  have hZones_det : (Z - ones).det = -((t • v) ⬝ᵥ ((t • A).adjugate *ᵥ (t • v))) := by
    have hd := congrArg Matrix.det hZones_cong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPdet, one_mul, mul_one,
      Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_border, mul_zero, zero_sub] at hd
    exact hd
  have hm : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hW : (t • v) ⬝ᵥ ((t • A).adjugate *ᵥ (t • v)) =
      t ^ Fintype.card ι * (t * (v ⬝ᵥ (A.adjugate *ᵥ v))) := by
    rw [Matrix.adjugate_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hexp : t * (t ^ (Fintype.card ι - 1) * (t * (v ⬝ᵥ (A.adjugate *ᵥ v)))) =
        t ^ ((Fintype.card ι - 1) + 1) * (t * (v ⬝ᵥ (A.adjugate *ᵥ v))) := by rw [pow_succ]; ring
    rwa [Nat.sub_add_cancel hm] at hexp
  exact ⟨by rw [hZ_det, Matrix.det_smul, hW]; ring,
    by rw [hZ_det, hZones_det, Matrix.det_smul]; ring⟩

private lemma tendsto_scaledExcessMatrix_det_and_den (x₀ : X) :
    Tendsto (fun t ↦ (scaledExcessMatrix x₀ t).det) (𝓝[>] 0)
        (𝓝 (basepointExcessMatrix X x₀).det) ∧
      Tendsto (fun t ↦ (scaledExcessMatrix x₀ t).det -
          t * (scaledBasepointVec x₀ t ⬝ᵥ
            ((scaledExcessMatrix x₀ t).adjugate *ᵥ scaledBasepointVec x₀ t)))
        (𝓝[>] 0) (𝓝 (basepointExcessMatrix X x₀).det) := by
  let ι := {x : X // x ≠ x₀}
  let v₀ : ι → ℝ := fun x ↦ -dist x.val x₀
  have hv : Tendsto (scaledBasepointVec x₀) (𝓝[>] 0) (𝓝 v₀) :=
    tendsto_pi_nhds.mpr fun x ↦ tendsto_exp_neg_mul_sub_one_div_zero_right (dist x.val x₀)
  have hA : Tendsto (scaledExcessMatrix x₀) (𝓝[>] 0) (𝓝 (basepointExcessMatrix X x₀)) := by
    refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
    have hxy := tendsto_exp_neg_mul_sub_one_div_zero_right (dist x.val y.val)
    have hlim := (hxy.sub (tendsto_exp_neg_mul_sub_one_div_zero_right (dist x.val x₀))).sub
      (tendsto_exp_neg_mul_sub_one_div_zero_right (dist y.val x₀))
    have hval : -dist x.val y.val - -dist x.val x₀ - -dist y.val x₀ =
        basepointExcessMatrix X x₀ x y := by rw [basepointExcessMatrix_apply]; ring
    rwa [hval] at hlim
  have hAdet : Tendsto (fun t ↦ (scaledExcessMatrix x₀ t).det) (𝓝[>] 0)
      (𝓝 (basepointExcessMatrix X x₀).det) := (continuous_id.matrix_det.tendsto _).comp hA
  have hAadj : Tendsto (fun t ↦ (scaledExcessMatrix x₀ t).adjugate) (𝓝[>] 0)
      (𝓝 (basepointExcessMatrix X x₀).adjugate) :=
    (continuous_id.matrix_adjugate.tendsto _).comp hA
  have hquad : Tendsto (fun t ↦ scaledBasepointVec x₀ t ⬝ᵥ
        ((scaledExcessMatrix x₀ t).adjugate *ᵥ scaledBasepointVec x₀ t)) (𝓝[>] 0)
      (𝓝 (v₀ ⬝ᵥ ((basepointExcessMatrix X x₀).adjugate *ᵥ v₀))) := by
    simp only [dotProduct, mulVec]
    refine tendsto_finsetSum _ fun x _ ↦ ((continuous_apply x).tendsto _ |>.comp hv).mul ?_
    refine tendsto_finsetSum _ fun y _ ↦ ?_
    exact (((continuous_apply y).comp (continuous_apply x)).tendsto _ |>.comp hAadj).mul
      ((continuous_apply y).tendsto _ |>.comp hv)
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ⟨hAdet, by simpa only [zero_mul, sub_zero] using hAdet.sub (ht0.mul hquad)⟩

private lemma metricMagnitude_eq_one_of_isEmpty_sub_ne (x₀ : X)
    (hemp : IsEmpty {x : X // x ≠ x₀}) (q : ℝ) : metricMagnitude X q = 1 := by
  have huniq : ∀ x : X, x = x₀ := fun x ↦ by by_contra hx; exact hemp.false ⟨x, hx⟩
  have hZ : similarityMatrix X q = 1 := by ext x y; rw [huniq x, huniq y]; simp
  have hsum : ∀ f : X → ℝ, (∑ x : X, f x) = f x₀ := fun f ↦ by
    have huniv : (Finset.univ : Finset X) = {x₀} := by ext x; simp [huniq x]
    rw [huniv, Finset.sum_singleton]
  rw [metricMagnitude_def, hZ, inv_one, hsum]; simp [hsum]

/-- If a finite pseudo-metric space $X$ has a basepoint $x_0 \in X$ with
$\det(E^{(x_0)}_X) \neq 0$, then $Z_{\mathrm{e}^{-t}}$ is invertible for all sufficiently small
$t > 0$. -/
theorem eventually_isUnit_similarityMatrix_exp_of_det_basepointExcessMatrix_ne_zero {x₀ : X}
    (hdet : (basepointExcessMatrix X x₀).det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsUnit (similarityMatrix X (Real.exp (-t))) := by
  by_cases hι : Nonempty {x : X // x ≠ x₀}
  · have hden := (tendsto_scaledExcessMatrix_det_and_den x₀).2
    filter_upwards [eventually_mem_nhdsWithin, hden.eventually_ne hdet] with t ht hden_ne
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      (basepoint_det_and_magnitude_ratio x₀ ht_pos.ne').1]
    exact mul_ne_zero (pow_ne_zero _ ht_pos.ne') hden_ne
  · have hemp : IsEmpty {x : X // x ≠ x₀} := not_nonempty_iff.mp hι
    have huniq : ∀ x : X, x = x₀ := fun x ↦ by by_contra hx; exact hemp.false ⟨x, hx⟩
    refine Eventually.of_forall fun t ↦ ?_
    have hZ : similarityMatrix X (Real.exp (-t)) = 1 := by ext x y; rw [huniq x, huniq y]; simp
    rw [hZ]; exact isUnit_one

/-- **Roff--Yoshinaga / Gomi Small-Scale Magnitude Limit Theorem (basepoint form).** If a finite
pseudo-metric space $X$ admits a basepoint $x_0 \in X$ whose excess matrix $E^{(x_0)}_X$ has
nonzero determinant, then $\lim_{t \to 0^+} \mathrm{Mag}(X; \mathrm{e}^{-t}) = 1$. -/
theorem hasSmallScaleMagnitudeLimit_one_of_det_basepointExcessMatrix_ne_zero {x₀ : X}
    (hdet : (basepointExcessMatrix X x₀).det ≠ 0) :
    HasSmallScaleMagnitudeLimit X 1 := by
  rw [hasSmallScaleMagnitudeLimit_iff]
  by_cases hι : Nonempty {x : X // x ≠ x₀}
  · obtain ⟨hAdet, hden⟩ := tendsto_scaledExcessMatrix_det_and_den x₀
    have hrat := hAdet.div hden hdet
    rw [div_self hdet] at hrat
    refine hrat.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hden.eventually_ne hdet] with t ht _
    have ht_pos : 0 < t := mem_Ioi.mp ht
    obtain ⟨hZdet, hdiff⟩ := basepoint_det_and_magnitude_ratio x₀ ht_pos.ne'
    have htm_ne : t ^ Fintype.card {x : X // x ≠ x₀} ≠ 0 := pow_ne_zero _ ht_pos.ne'
    rw [metricMagnitude_def, sum_inv_eq_det_sub_det_div_det, hdiff, hZdet,
      Pi.div_apply, mul_div_mul_left _ _ htm_ne]
  · have hemp : IsEmpty {x : X // x ≠ x₀} := not_nonempty_iff.mp hι
    exact tendsto_const_nhds.congr fun t ↦ (metricMagnitude_eq_one_of_isEmpty_sub_ne x₀ hemp _).symm

/-- Existence of the small-scale magnitude limit when $\det(E^{(x_0)}_X) \neq 0$. -/
theorem admitsSmallScaleMagnitudeLimit_of_det_basepointExcessMatrix_ne_zero {x₀ : X}
    (hdet : (basepointExcessMatrix X x₀).det ≠ 0) : AdmitsSmallScaleMagnitudeLimit X :=
  (hasSmallScaleMagnitudeLimit_one_of_det_basepointExcessMatrix_ne_zero hdet)
    |>.admitsSmallScaleMagnitudeLimit

/-- Evaluation $\mathrm{SSL}(X) = 1$ when $\det(E^{(x_0)}_X) \neq 0$. -/
theorem smallScaleMagnitudeLimit_eq_one_of_det_basepointExcessMatrix_ne_zero {x₀ : X}
    (hdet : (basepointExcessMatrix X x₀).det ≠ 0) : smallScaleMagnitudeLimit X = 1 :=
  (hasSmallScaleMagnitudeLimit_one_of_det_basepointExcessMatrix_ne_zero hdet)
    |>.smallScaleMagnitudeLimit_eq

/-- On an empty pseudo-metric space, the Roff--Yoshinaga invariant $F_X$ vanishes. -/
@[simp]
theorem roffYoshinagaInvariant_of_isEmpty (Y : Type*) [PseudoMetricSpace Y] [Fintype Y]
    [DecidableEq Y] [IsEmpty Y] : roffYoshinagaInvariant Y = 0 := by
  simp [roffYoshinagaInvariant_def]

/-- **Roff--Yoshinaga Small-Scale Magnitude Limit Theorem (invariant form).** If a finite
pseudo-metric space $X$ satisfies $F_X \neq 0$, then $X$ has small-scale magnitude limit $1$. -/
theorem hasSmallScaleMagnitudeLimit_one_of_roffYoshinagaInvariant_ne_zero
    (hF : roffYoshinagaInvariant X ≠ 0) : HasSmallScaleMagnitudeLimit X 1 := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    rw [roffYoshinagaInvariant_eq_det_basepointExcessMatrix X x₀] at hF
    exact hasSmallScaleMagnitudeLimit_one_of_det_basepointExcessMatrix_ne_zero hF
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact absurd (roffYoshinagaInvariant_of_isEmpty X) hF

/-- Existence of the small-scale magnitude limit when $F_X \neq 0$. -/
theorem admitsSmallScaleMagnitudeLimit_of_roffYoshinagaInvariant_ne_zero
    (hF : roffYoshinagaInvariant X ≠ 0) : AdmitsSmallScaleMagnitudeLimit X :=
  (hasSmallScaleMagnitudeLimit_one_of_roffYoshinagaInvariant_ne_zero hF)
    |>.admitsSmallScaleMagnitudeLimit

/-- Evaluation $\mathrm{SSL}(X) = 1$ when $F_X \neq 0$. -/
theorem smallScaleMagnitudeLimit_eq_one_of_roffYoshinagaInvariant_ne_zero
    (hF : roffYoshinagaInvariant X ≠ 0) : smallScaleMagnitudeLimit X = 1 :=
  (hasSmallScaleMagnitudeLimit_one_of_roffYoshinagaInvariant_ne_zero hF)
    |>.smallScaleMagnitudeLimit_eq

end NondegenerateExcessLimit

/-! ### 7. Explicit separating witnesses on `TwoPointInt`, `Empty`, and `FirstCoordIntPair` -/

section SeparatingWitnesses

private lemma twoPointInt_eq_zero_or_one (x : TwoPointInt) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  rw [Finset.mem_Icc] at hn
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl <;> simp

/-- Active negative-type witness: on the two-point unit-distance metric space `TwoPointInt`, the
distance kernel `dist` is conditionally negative definite. -/
theorem isConditionallyNegDef_dist_twoPointInt :
    TauCeti.IsConditionallyNegDef (dist : TwoPointInt → TwoPointInt → ℝ) := by
  refine (TauCeti.isConditionallyNegDef_sub_sq.comp
    (fun x : TwoPointInt ↦ (x.val : ℝ))).congr fun x y ↦ ?_
  rcases twoPointInt_eq_zero_or_one x with rfl | rfl <;>
    rcases twoPointInt_eq_zero_or_one y with rfl | rfl <;> simp [Subtype.dist_eq]

/-- On `TwoPointInt` at basepoint $0$, the $1 \times 1$ basepoint excess matrix has determinant
$2 \neq 0$. -/
theorem det_basepointExcessMatrix_twoPointInt_zero :
    (basepointExcessMatrix TwoPointInt ⟨0, by decide⟩).det = 2 := by
  let p0 : TwoPointInt := ⟨0, by decide⟩
  let p1 : TwoPointInt := ⟨1, by decide⟩
  let u1 : {x : TwoPointInt // x ≠ p0} := ⟨p1, by decide⟩
  let e : Unit ≃ {x : TwoPointInt // x ≠ p0} :=
    { toFun := fun _ ↦ u1
      invFun := fun _ ↦ ()
      left_inv := fun ⟨⟩ ↦ rfl
      right_inv := fun x ↦ by
        rcases twoPointInt_eq_zero_or_one x.val with h0 | h1
        · exact absurd h0 x.property
        · exact Subtype.ext h1.symm }
  rw [← Matrix.det_submatrix_equiv_self e (basepointExcessMatrix TwoPointInt p0),
    Matrix.det_unique]
  simp [e, u1, p0, p1, Subtype.dist_eq]
  norm_num

/-- The Roff--Yoshinaga invariant of `TwoPointInt` equals $2$. -/
theorem roffYoshinagaInvariant_twoPointInt :
    roffYoshinagaInvariant TwoPointInt = 2 := by
  rw [roffYoshinagaInvariant_eq_det_basepointExcessMatrix TwoPointInt ⟨0, by decide⟩,
    det_basepointExcessMatrix_twoPointInt_zero]

/-- The bordered Cayley--Menger determinant of `TwoPointInt` equals $2$. -/
theorem det_cayleyMengerMatrix_twoPointInt :
    (cayleyMengerMatrix TwoPointInt).det = 2 := by
  have hcard : Fintype.card TwoPointInt = 2 := by decide
  rw [det_cayleyMengerMatrix_eq_neg_one_pow_mul_det_basepointExcessMatrix TwoPointInt
      ⟨0, by decide⟩,
    hcard, det_basepointExcessMatrix_twoPointInt_zero]
  norm_num

/-- Non-vacuity witness on `[Nontrivial]`: `TwoPointInt` has small-scale magnitude limit $1$. -/
theorem hasSmallScaleMagnitudeLimit_twoPointInt :
    HasSmallScaleMagnitudeLimit TwoPointInt 1 :=
  hasSmallScaleMagnitudeLimit_one_of_roffYoshinagaInvariant_ne_zero
    (by rw [roffYoshinagaInvariant_twoPointInt]; norm_num)

/-- `TwoPointInt` admits a small-scale magnitude limit. -/
theorem admitsSmallScaleMagnitudeLimit_twoPointInt :
    AdmitsSmallScaleMagnitudeLimit TwoPointInt :=
  hasSmallScaleMagnitudeLimit_twoPointInt.admitsSmallScaleMagnitudeLimit

/-- The small-scale magnitude limit of `TwoPointInt` equals $1$. -/
theorem smallScaleMagnitudeLimit_twoPointInt :
    smallScaleMagnitudeLimit TwoPointInt = 1 :=
  hasSmallScaleMagnitudeLimit_twoPointInt.smallScaleMagnitudeLimit_eq

/-- Non-tautology witness on `[Nontrivial]`: $0$ is not a small-scale magnitude limit of
`TwoPointInt`. -/
theorem not_hasSmallScaleMagnitudeLimit_twoPointInt_zero :
    ¬ HasSmallScaleMagnitudeLimit TwoPointInt 0 := fun h0 ↦ by
  have heq := h0.unique hasSmallScaleMagnitudeLimit_twoPointInt; norm_num at heq

/-- On an empty pseudo-metric space, `metricMagnitude X q = 0` for all $q \in \mathbb{R}$. -/
@[simp]
theorem metricMagnitude_of_isEmpty (X : Type*) [PseudoMetricSpace X] [Fintype X] [DecidableEq X]
    [IsEmpty X] (q : ℝ) : metricMagnitude X q = 0 := by simp [metricMagnitude_def]

/-- Boundary sharpness witness for `[Nonempty X]`: the empty space `Empty` has small-scale
magnitude limit $0$. -/
theorem hasSmallScaleMagnitudeLimit_empty : HasSmallScaleMagnitudeLimit Empty 0 := by
  rw [hasSmallScaleMagnitudeLimit_iff]; simp only [metricMagnitude_of_isEmpty]
  exact tendsto_const_nhds

/-- The empty space `Empty` admits a small-scale magnitude limit, equal to $0$. -/
theorem smallScaleMagnitudeLimit_empty : smallScaleMagnitudeLimit Empty = 0 :=
  hasSmallScaleMagnitudeLimit_empty.smallScaleMagnitudeLimit_eq

/-- Sharpness witness for `[Nonempty X]`: `Empty` does not have small-scale magnitude limit $1$. -/
theorem not_hasSmallScaleMagnitudeLimit_empty_one :
    ¬ HasSmallScaleMagnitudeLimit Empty 1 := fun h1 ↦ by
  have heq := h1.unique hasSmallScaleMagnitudeLimit_empty; norm_num at heq

private def flipSecondCoord (p : FirstCoordIntPair) : FirstCoordIntPair :=
  ⟨p.fst, if p.snd = ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩⟩

private lemma flipSecondCoord_ne (p : FirstCoordIntPair) : flipSecondCoord p ≠ p := fun h ↦ by
  have hsnd := congrArg FirstCoordIntPair.snd h
  rcases twoPointInt_eq_zero_or_one p.snd with h0 | h1 <;> simp [flipSecondCoord, *] at hsnd

private lemma flipSecondCoord_fst (p : FirstCoordIntPair) : (flipSecondCoord p).fst = p.fst := rfl

/-- On the four-point first-coordinate pseudo-metric space `FirstCoordIntPair`, the basepoint
excess matrix has determinant $0$ at every basepoint $x_0$. -/
theorem det_basepointExcessMatrix_firstCoordIntPair_eq_zero (x₀ : FirstCoordIntPair) :
    (basepointExcessMatrix FirstCoordIntPair x₀).det = 0 := by
  let x₁ : {x : FirstCoordIntPair // x ≠ x₀} := ⟨flipSecondCoord x₀, flipSecondCoord_ne x₀⟩
  refine Matrix.det_eq_zero_of_row_eq_zero x₁ fun y ↦ ?_
  have hd0 : dist x₁.val x₀ = 0 := by
    change dist (flipSecondCoord x₀).fst x₀.fst = 0; rw [flipSecondCoord_fst, dist_self]
  have hdy : dist x₁.val y.val = dist y.val x₀ := by
    change dist (flipSecondCoord x₀).fst y.val.fst = dist y.val.fst x₀.fst
    rw [flipSecondCoord_fst, dist_comm]
  rw [basepointExcessMatrix_apply, hd0, hdy]; ring

/-- The Roff--Yoshinaga invariant of `FirstCoordIntPair` vanishes: $F_{\{0, 1\}^2} = 0$. -/
theorem roffYoshinagaInvariant_firstCoordIntPair :
    roffYoshinagaInvariant FirstCoordIntPair = 0 := by
  rw [roffYoshinagaInvariant_eq_det_basepointExcessMatrix FirstCoordIntPair
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, det_basepointExcessMatrix_firstCoordIntPair_eq_zero]

/-- The bordered Cayley--Menger determinant of `FirstCoordIntPair` vanishes. -/
theorem det_cayleyMengerMatrix_firstCoordIntPair :
    (cayleyMengerMatrix FirstCoordIntPair).det = 0 := by
  rw [det_cayleyMengerMatrix_eq_neg_one_pow_mul_det_basepointExcessMatrix FirstCoordIntPair
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩,
    det_basepointExcessMatrix_firstCoordIntPair_eq_zero, mul_zero]

/-- Sharpness witness for metric separation on `[Nontrivial]`: on `FirstCoordIntPair`, Leinster's
similarity matrix $Z_q$ is singular for every scale $q \in \mathbb{R}$. -/
theorem not_isUnit_similarityMatrix_firstCoordIntPair (q : ℝ) :
    ¬ IsUnit (similarityMatrix FirstCoordIntPair q) := fun hu ↦ by
  have hdet_ne : (similarityMatrix FirstCoordIntPair q).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  let p00 : FirstCoordIntPair := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  refine hdet_ne (Matrix.det_zero_of_row_eq (flipSecondCoord_ne p00) ?_)
  ext y; simp only [similarityMatrix_apply]; rfl

end SeparatingWitnesses

end PaperLib.MagnitudeHomology
