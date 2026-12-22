module

public import PaperLib.Optimization.Convex.SupportVectorRegression

import Mathlib.Tactic.FinCases

/-!
# Binary and Multi-Class Support Vector Machines in Inner Product Feature Spaces

Coordinate-free, dimension-independent mathematical foundations of binary and multi-class Support
Vector Machines (SVMs; Boser, Guyon, and Vapnik 1992; Cortes and Vapnik 1995) over arbitrary real
inner product feature spaces `H` (requiring zero finite-dimensionality or completeness hypotheses
on `H`) and finite sample and class index types `ι` and `κ`:

1. **Hinge loss & minimal margin slacks**: `hingeLoss`, nonnegativity, affine lower bound, zero
   locus (`1 ≤ m`), positivity locus (`m < 1`), affine branch (`m ≤ 1`), antitonicity,
   perturbation subadditivity, `LipschitzWith 1`, continuity, convexity on `ℝ`, minimal slack
   `hingeSlack`, and epigraph variational characterization (`isLeast_hingeSlack`).
2. **Soft-margin binary & kernel-feature SVM primal program**: linear decision score `svmScore`
   (built directly on `PaperLib.Optimization.svrLinearPredictor`), binary sign classifier
   `svmBinaryPredict`, slack feasibility `IsSVMPrimalFeasible` / `svmPrimalFeasibleSet`
   (nonemptiness, closedness, and convexity), slack objective `svmPrimalSlackObj` and unconstrained
   hinge-loss objective `svmPrimalObj`, joint convexity via
   `PaperLib.Optimization.half_norm_combo_sq_eq`, exact variational equivalence for `0 ≤ C`
   (`isMinOn_svmPrimalObj_iff_svmPrimalSlackObj`), uniqueness of the optimal hyperplane normal `w*`
   via `PaperLib.Optimization.strictConvexOn_half_norm_sq` (`eq_fst_of_isMinOn_svmPrimalObj`), and
   kernel-feature Gram/representer identities.
3. **Hard-margin linear separability & geometric margin**: `IsLinearlySeparableWithMargin`, zero
   hinge loss, exact binary prediction (`svmBinaryPredict w b (x i) = y i`), signed geometric
   margin lower bound (`1 / ‖w‖ ≤ y i * svmScore w b (x i) / ‖w‖`), nonvanishing normal `w ≠ 0`
   and inter-class distance bound `1 / ‖w‖ ≤ (1 / 2) * ‖x i - x j‖` when both classes are
   represented, and exact single-class characterization when `w = 0`.
4. **Multi-class one-vs-rest SVM, empirical accuracy & concrete witnesses**: class-conditional score
   `svmClassScore`, one-vs-rest binary encoding `svmOvRTarget` and primal objective
   `svmOvRPrimalObj` (joint convexity, componentwise optimality equivalence, and weight
   uniqueness), winner-takes-all prediction `svmOvRPredict`, empirical accuracy
   `classificationAccuracy` (`0 ≤ acc ≤ 1`, unit-accuracy characterization for `[Nonempty ι]`,
   and unit accuracy under margin separation), and concrete `Fin 2` / `EuclideanSpace ℝ (Fin 2)`
   hard-margin, active soft-margin, and non-separable witnesses.

## Main declarations

- `Optimization.hingeLoss`, `Optimization.hingeSlack`, `Optimization.hingeLoss_nonneg`,
  `Optimization.hingeLoss_eq_zero_iff`, `Optimization.hingeLoss_of_le_one`,
  `Optimization.antitone_hingeLoss`, `Optimization.lipschitzWith_hingeLoss`,
  `Optimization.continuous_hingeLoss`, `Optimization.convexOn_hingeLoss`,
  `Optimization.hingeLoss_le_of_slack`, `Optimization.hingeLoss_le_iff_exists_slack`,
  `Optimization.isLeast_hingeSlack`.
- `Optimization.svmScore`, `Optimization.svmBinaryPredict`, `Optimization.IsSVMPrimalFeasible`,
  `Optimization.svmPrimalFeasibleSet`, `Optimization.svmPrimalSlackObj`,
  `Optimization.svmPrimalObj`, `Optimization.convex_svmPrimalFeasibleSet`,
  `Optimization.isClosed_svmPrimalFeasibleSet`, `Optimization.convexOn_svmPrimalObj`,
  `Optimization.convexOn_svmPrimalSlackObj`,
  `Optimization.isMinOn_svmPrimalObj_iff_svmPrimalSlackObj`,
  `Optimization.eq_fst_of_isMinOn_svmPrimalObj`, `Optimization.eq_fst_of_isMinOn_svmPrimalSlackObj`,
  `Optimization.svmKernelWeight`, `Optimization.svrLinearPredictor_svmKernelWeight`,
  `Optimization.norm_svmKernelWeight_sq`, `Optimization.posSemidef_svmKernelGram_of_inner_eq`.
- `Optimization.IsLinearlySeparableWithMargin`,
  `Optimization.IsLinearlySeparableWithMargin.predict_eq`,
  `Optimization.IsLinearlySeparableWithMargin.inv_norm_le_signed_dist`,
  `Optimization.IsLinearlySeparableWithMargin.ne_zero`,
  `Optimization.IsLinearlySeparableWithMargin.ne_zero_of_ne`,
  `Optimization.IsLinearlySeparableWithMargin.margin_le_half_dist`,
  `Optimization.IsLinearlySeparableWithMargin.all_labels_eq_of_eq_zero`.
- `Optimization.svmClassScore`, `Optimization.svmOvRTarget`, `Optimization.svmOvRPrimalObj`,
  `Optimization.convexOn_svmOvRPrimalObj`, `Optimization.isMinOn_svmOvRPrimalObj_iff`,
  `Optimization.eq_fst_of_isMinOn_svmOvRPrimalObj`, `Optimization.IsSVMClassWinner`,
  `Optimization.svmOvRPredict`, `Optimization.classificationAccuracy`,
  `Optimization.classificationAccuracy_nonneg`, `Optimization.classificationAccuracy_le_one`,
  `Optimization.classificationAccuracy_eq_one_iff`,
  `Optimization.exists_hardMargin_svm_witness_fin2`,
  `Optimization.exists_softMargin_svm_witness_fin2`,
  `Optimization.exists_nonseparable_svm_witness_fin3`.

## References

* Andrew Flynn, Cian McCafferty, Klaus Lehnertz, François David, Vincenzo Crunelli, et al.,
  *Classifying absence seizure generation mechanisms: A critical transitions framework*,
  arXiv:2511.20522 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators InnerProductSpace
open PaperLib.Optimization (svrLinearPredictor svrLinearPredictor_apply svrGramMatrix
  posSemidef_svrGramMatrix_of_inner_eq half_norm_combo_sq_eq strictConvexOn_half_norm_sq)

namespace Optimization

/-! ### Hinge Loss and Minimal Margin Slacks -/

section HingeLoss

/-- Hinge loss $\ell_{\mathrm{hinge}}(m) = \max(0, 1 - m)$ for functional margin
$m \in \mathbb{R}$. -/
noncomputable def hingeLoss (m : ℝ) : ℝ := max 0 (1 - m)

lemma hingeLoss_def (m : ℝ) : hingeLoss m = max 0 (1 - m) := rfl

@[simp, grind =] lemma hingeLoss_one : hingeLoss 1 = 0 := by simp [hingeLoss_def]

@[simp, grind =] lemma hingeLoss_zero : hingeLoss 0 = 1 := by simp [hingeLoss_def]

/-- Hinge loss is nonnegative everywhere. -/
theorem hingeLoss_nonneg (m : ℝ) : 0 ≤ hingeLoss m := le_max_left 0 (1 - m)

/-- Affine lower bound $1 - m \le \ell_{\mathrm{hinge}}(m)$. -/
theorem sub_le_hingeLoss (m : ℝ) : 1 - m ≤ hingeLoss m := le_max_right 0 (1 - m)

/-- Hinge loss vanishes if and only if the functional margin satisfies $1 \le m$. -/
theorem hingeLoss_eq_zero_iff {m : ℝ} : hingeLoss m = 0 ↔ 1 ≤ m := by
  rw [hingeLoss_def]
  exact ⟨fun h ↦ sub_nonpos.mp ((le_max_right 0 (1 - m)).trans h.le),
    fun h ↦ max_eq_left (sub_nonpos.mpr h)⟩

/-- When $1 \le m$, `hingeLoss m` equals $0$. -/
theorem hingeLoss_of_one_le {m : ℝ} (hm : 1 ≤ m) : hingeLoss m = 0 := hingeLoss_eq_zero_iff.mpr hm

/-- When $m \le 1$, `hingeLoss m` simplifies to $1 - m$. -/
theorem hingeLoss_of_le_one {m : ℝ} (hm : m ≤ 1) : hingeLoss m = 1 - m := by
  rw [hingeLoss_def, max_eq_right (sub_nonneg.mpr hm)]

/-- Strict positivity of `hingeLoss m` below unit functional margin ($m < 1$). -/
theorem hingeLoss_pos_iff {m : ℝ} : 0 < hingeLoss m ↔ m < 1 := by
  rw [hingeLoss_def, lt_max_iff]; simp [sub_pos]

/-- Hinge loss is antitone (monotone nonincreasing) in the functional margin $m$. -/
theorem antitone_hingeLoss : Antitone hingeLoss :=
  fun _ _ hm ↦ max_le_max_left 0 (sub_le_sub_left hm 1)

/-- Monotone comparison of `hingeLoss` in the functional margin. -/
theorem hingeLoss_le_of_le {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) : hingeLoss m₂ ≤ hingeLoss m₁ :=
  antitone_hingeLoss hm

/-- Additive perturbation bound $\ell_{\mathrm{hinge}}(m + \delta) \le \ell_{\mathrm{hinge}}(m) +
|\delta|$. -/
theorem hingeLoss_add_le (m δ : ℝ) : hingeLoss (m + δ) ≤ hingeLoss m + |δ| := by
  rw [hingeLoss_def]
  refine max_le (add_nonneg (hingeLoss_nonneg m) (abs_nonneg δ)) ?_
  have hneg : -δ ≤ |δ| := neg_le_abs δ
  linarith [sub_le_hingeLoss m]

/-- Nonexpansiveness $|\ell_{\mathrm{hinge}}(m_1) - \ell_{\mathrm{hinge}}(m_2)| \le |m_1 - m_2|$.
-/
theorem abs_hingeLoss_sub_le (m₁ m₂ : ℝ) : |hingeLoss m₁ - hingeLoss m₂| ≤ |m₁ - m₂| := by
  rw [abs_sub_le_iff]
  have h₁ := hingeLoss_add_le m₂ (m₁ - m₂); rw [add_sub_cancel] at h₁
  have h₂ := hingeLoss_add_le m₁ (m₂ - m₁); rw [add_sub_cancel, abs_sub_comm] at h₂
  exact ⟨by linarith, by linarith⟩

/-- `hingeLoss` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_hingeLoss : LipschitzWith 1 hingeLoss :=
  LipschitzWith.of_dist_le_mul fun m₁ m₂ ↦ by
    simpa [Real.dist_eq] using abs_hingeLoss_sub_le m₁ m₂

/-- `hingeLoss` is continuous on $\mathbb{R}$. -/
theorem continuous_hingeLoss : Continuous hingeLoss := lipschitzWith_hingeLoss.continuous

/-- `hingeLoss` is convex on `Set.univ : Set ℝ`. -/
theorem convexOn_hingeLoss : ConvexOn ℝ Set.univ hingeLoss := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [hingeLoss_def]
  refine max_le (add_nonneg (mul_nonneg ha (hingeLoss_nonneg m₁))
    (mul_nonneg hb (hingeLoss_nonneg m₂))) ?_
  calc 1 - (a * m₁ + b * m₂)
      = a * (1 - m₁) + b * (1 - m₂) := by linear_combination -hab
    _ ≤ a * hingeLoss m₁ + b * hingeLoss m₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (sub_le_hingeLoss m₁) ha)
          (mul_le_mul_of_nonneg_left (sub_le_hingeLoss m₂) hb)

/-- Minimal nonnegative slack $\xi^*(m) = \max(0, 1 - m)$ satisfying $\xi \ge 0$ and
$1 - \xi \le m$. -/
noncomputable def hingeSlack (m : ℝ) : ℝ := max 0 (1 - m)

lemma hingeSlack_def (m : ℝ) : hingeSlack m = max 0 (1 - m) := rfl

@[simp, grind =] lemma hingeSlack_eq_hingeLoss (m : ℝ) : hingeSlack m = hingeLoss m := rfl

/-- Nonnegativity of `hingeSlack`. -/
theorem hingeSlack_nonneg (m : ℝ) : 0 ≤ hingeSlack m := le_max_left 0 (1 - m)

/-- Margin constraint $1 - \xi^*(m) \le m$ satisfied by `hingeSlack`. -/
theorem one_sub_hingeSlack_le (m : ℝ) : 1 - hingeSlack m ≤ m := by
  rw [hingeSlack_def]; linarith [le_max_right 0 (1 - m)]

/-- Epigraph bound: every nonnegative slack $\xi$ satisfying $1 - \xi \le m$ upper-bounds
`hingeLoss m`. -/
theorem hingeLoss_le_of_slack {m ξ : ℝ} (hξ : 0 ≤ ξ) (hm : 1 - ξ ≤ m) : hingeLoss m ≤ ξ := by
  rw [hingeLoss_def]; exact max_le hξ (by linarith)

/-- Exact epigraph equivalence: `hingeLoss m ≤ ξ ↔ 0 ≤ ξ ∧ 1 - ξ ≤ m`. -/
theorem hingeLoss_le_iff_exists_slack {m ξ : ℝ} : hingeLoss m ≤ ξ ↔ 0 ≤ ξ ∧ 1 - ξ ≤ m := by
  rw [hingeLoss_def, max_le_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, by linarith⟩⟩

/-- Variational characterization: `hingeLoss m` is the least value of $\xi$ over all
$\xi \ge 0$ satisfying $1 - \xi \le m$, attained at `hingeSlack m`. -/
theorem isLeast_hingeSlack (m : ℝ) :
    IsLeast {ξ : ℝ | 0 ≤ ξ ∧ 1 - ξ ≤ m} (hingeLoss m) :=
  ⟨⟨hingeLoss_nonneg m, one_sub_hingeSlack_le m⟩, fun _ ⟨hξ, hm⟩ ↦ hingeLoss_le_of_slack hξ hm⟩

end HingeLoss

/-! ### Soft-Margin Binary & Kernel-Feature SVM Primal Program -/

section PrimalSVM

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linear decision score $s_{w,b}(x) = \langle w, x \rangle + b$ in a real inner product
space `H`, defined via `PaperLib.Optimization.svrLinearPredictor`. -/
def svmScore (w : H) (b : ℝ) (x : H) : ℝ := svrLinearPredictor id w b x

lemma svmScore_def (w : H) (b : ℝ) : svmScore w b = fun x ↦ ⟪w, x⟫_ℝ + b := by
  funext x; exact svrLinearPredictor_apply id w b x

@[simp, grind =] lemma svmScore_apply (w : H) (b : ℝ) (x : H) :
    svmScore w b x = ⟪w, x⟫_ℝ + b :=
  svrLinearPredictor_apply id w b x

@[grind =] lemma svmScore_zero (b : ℝ) (x : H) : svmScore (0 : H) b x = b := by
  simp [svmScore_apply]

/-- Compatibility between `PaperLib.Optimization.svrLinearPredictor` for a feature map `Φ : X → H`
and
`svmScore` applied to the embedded feature vector `Φ z`. -/
lemma svrLinearPredictor_eq_svmScore {X : Type*} (Φ : X → H) (w : H) (b : ℝ) (z : X) :
    svrLinearPredictor Φ w b z = svmScore w b (Φ z) := by
  rw [svrLinearPredictor_apply, svmScore_apply]

/-- Binary SVM sign classifier $\hat{y}_{w,b}(x) = +1$ if $\langle w, x \rangle + b \ge 0$ and
$-1$ otherwise. -/
noncomputable def svmBinaryPredict (w : H) (b : ℝ) (x : H) : ℝ :=
  if 0 ≤ svmScore w b x then 1 else -1

lemma svmBinaryPredict_def (w : H) (b : ℝ) (x : H) :
    svmBinaryPredict w b x = if 0 ≤ svmScore w b x then 1 else -1 := rfl

/-- Positive branch of `svmBinaryPredict`. -/
theorem svmBinaryPredict_pos {w : H} {b : ℝ} {x : H} (h : 0 ≤ svmScore w b x) :
    svmBinaryPredict w b x = 1 := by rw [svmBinaryPredict_def]; split_ifs; rfl

/-- Negative branch of `svmBinaryPredict`. -/
theorem svmBinaryPredict_neg {w : H} {b : ℝ} {x : H} (h : svmScore w b x < 0) :
    svmBinaryPredict w b x = -1 := by
  rw [svmBinaryPredict_def]; split_ifs with hle
  · exact False.elim (not_le_of_gt h hle)
  · rfl

/-- `svmBinaryPredict` takes values strictly in $\{+1, -1\}$. -/
theorem svmBinaryPredict_eq_one_or_neg_one (w : H) (b : ℝ) (x : H) :
    svmBinaryPredict w b x = 1 ∨ svmBinaryPredict w b x = -1 := by
  rw [svmBinaryPredict_def]; split_ifs <;> simp

/-- Every predicted binary label satisfies $\hat{y}_{w,b}(x)^2 = 1$. -/
@[simp, grind =] theorem svmBinaryPredict_sq (w : H) (b : ℝ) (x : H) :
    svmBinaryPredict w b x ^ 2 = 1 := by
  rcases svmBinaryPredict_eq_one_or_neg_one w b x with h | h <;> rw [h] <;> norm_num

/-- Whenever $y \in \{+1, -1\}$ and $y s_{w,b}(x) > 0$, `svmBinaryPredict w b x = y`. -/
theorem svmBinaryPredict_eq_of_pos_mul {w : H} {b : ℝ} {x : H} {y : ℝ}
    (hy : y = 1 ∨ y = -1) (h : 0 < y * svmScore w b x) :
    svmBinaryPredict w b x = y := by
  rcases hy with rfl | rfl
  · rw [one_mul] at h; exact svmBinaryPredict_pos h.le
  · rw [neg_one_mul, neg_pos] at h; exact svmBinaryPredict_neg h

/-- Primal slack feasibility for soft-margin binary SVM across all sample indices $i \in \iota$:
$\xi_i \ge 0$ and $1 - \xi_i \le y_i (\langle w, x_i \rangle + b)$. -/
def IsSVMPrimalFeasible (x : ι → H) (y : ι → ℝ) (w : H) (b : ℝ) (ξ : ι → ℝ) : Prop :=
  ∀ i : ι, 0 ≤ ξ i ∧ 1 - ξ i ≤ y i * svmScore w b (x i)

lemma isSVMPrimalFeasible_def (x : ι → H) (y : ι → ℝ) (w : H) (b : ℝ) (ξ : ι → ℝ) :
    IsSVMPrimalFeasible x y w b ξ =
      (∀ i : ι, 0 ≤ ξ i ∧ 1 - ξ i ≤ y i * svmScore w b (x i)) := rfl

@[simp, grind =] lemma isSVMPrimalFeasible_iff {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    {ξ : ι → ℝ} :
    IsSVMPrimalFeasible x y w b ξ ↔
      ∀ i : ι, 0 ≤ ξ i ∧ 1 - ξ i ≤ y i * svmScore w b (x i) := Iff.rfl

/-- Primal feasible polyhedron in $H \times \mathbb{R} \times \mathbb{R}^\iota$ for the
slack-constrained soft-margin binary SVM program. -/
def svmPrimalFeasibleSet (x : ι → H) (y : ι → ℝ) : Set (H × ℝ × (ι → ℝ)) :=
  {p | IsSVMPrimalFeasible x y p.1 p.2.1 p.2.2}

lemma svmPrimalFeasibleSet_def (x : ι → H) (y : ι → ℝ) :
    svmPrimalFeasibleSet x y = {p | IsSVMPrimalFeasible x y p.1 p.2.1 p.2.2} := rfl

@[simp, grind =] lemma mem_svmPrimalFeasibleSet_iff {x : ι → H} {y : ι → ℝ}
    {p : H × ℝ × (ι → ℝ)} :
    p ∈ svmPrimalFeasibleSet x y ↔ IsSVMPrimalFeasible x y p.1 p.2.1 p.2.2 := Iff.rfl

/-- The primal slack feasible set is always nonempty, witnessed by `(0, 0, fun _ ↦ 1)`. -/
theorem nonempty_svmPrimalFeasibleSet (x : ι → H) (y : ι → ℝ) :
    (svmPrimalFeasibleSet x y).Nonempty := ⟨(0, 0, fun _ ↦ 1), fun _ ↦ ⟨zero_le_one, by simp⟩⟩

/-- Convexity of the primal slack feasible set `svmPrimalFeasibleSet x y`. -/
theorem convex_svmPrimalFeasibleSet (x : ι → H) (y : ι → ℝ) :
    Convex ℝ (svmPrimalFeasibleSet x y) := by
  intro p hp q hq a β ha hβ hab i
  have hpi := hp i; have hqi := hq i
  have hscore : svmScore (a • p.1 + β • q.1) (a * p.2.1 + β * q.2.1) (x i) =
      a * svmScore p.1 p.2.1 (x i) + β * svmScore q.1 q.2.1 (x i) := by
    simp only [svmScore_apply, inner_add_left, real_inner_smul_left]; ring
  refine ⟨add_nonneg (mul_nonneg ha hpi.1) (mul_nonneg hβ hqi.1), ?_⟩
  change 1 - (a * p.2.2 i + β * q.2.2 i) ≤
    y i * svmScore (a • p.1 + β • q.1) (a * p.2.1 + β * q.2.1) (x i)
  rw [hscore]
  calc 1 - (a * p.2.2 i + β * q.2.2 i)
      = a * (1 - p.2.2 i) + β * (1 - q.2.2 i) := by linear_combination -hab
    _ ≤ a * (y i * svmScore p.1 p.2.1 (x i)) + β * (y i * svmScore q.1 q.2.1 (x i)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpi.2 ha) (mul_le_mul_of_nonneg_left hqi.2 hβ)
    _ = y i * (a * svmScore p.1 p.2.1 (x i) + β * svmScore q.1 q.2.1 (x i)) := by ring

/-- Closedness of the primal slack feasible set `svmPrimalFeasibleSet x y`. -/
theorem isClosed_svmPrimalFeasibleSet (x : ι → H) (y : ι → ℝ) :
    IsClosed (svmPrimalFeasibleSet x y) := by
  rw [svmPrimalFeasibleSet_def]
  simp only [IsSVMPrimalFeasible, svmScore_apply, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun i ↦ ?_
  have hscore : Continuous fun p : H × ℝ × (ι → ℝ) ↦ ⟪p.1, x i⟫_ℝ + p.2.1 :=
    (continuous_inner.comp (continuous_fst.prodMk continuous_const)).add
      (continuous_fst.comp continuous_snd)
  have hxi : Continuous fun p : H × ℝ × (ι → ℝ) ↦ p.2.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  exact (isClosed_le continuous_const hxi).inter
    (isClosed_le (continuous_const.sub hxi) (continuous_const.mul hscore))

/-- Samplewise minimal margin slacks `fun i ↦ hingeSlack (y i * svmScore w b (x i))` are
always primal feasible. -/
theorem isSVMPrimalFeasible_hingeSlack (x : ι → H) (y : ι → ℝ) (w : H) (b : ℝ) :
    IsSVMPrimalFeasible x y w b (fun i ↦ hingeSlack (y i * svmScore w b (x i))) :=
  fun _ ↦ ⟨hingeSlack_nonneg _, one_sub_hingeSlack_le _⟩

/-- Pulling back a feature-map kernel `K u₁ u₂ = ⟪Φ u₁, Φ u₂⟫_ℝ` along `z : ι → X` yields a
positive semidefinite sample Gram matrix `svrGramMatrix K z`. -/
theorem posSemidef_svmKernelGram_of_inner_eq {X : Type*} {Φ : X → H} {K : X → X → ℝ}
    (hK : ∀ u₁ u₂, K u₁ u₂ = ⟪Φ u₁, Φ u₂⟫_ℝ) (z : ι → X) :
    (svrGramMatrix K z).PosSemidef := posSemidef_svrGramMatrix_of_inner_eq hK z

end PrimalSVM

section FiniteSamplePrimal

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]

/-- Primal slack objective $P_C(w, \xi) = \frac{1}{2}\|w\|^2 + C \sum_i \xi_i$. -/
noncomputable def svmPrimalSlackObj (C : ℝ) (w : H) (ξ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, ξ i

lemma svmPrimalSlackObj_def (C : ℝ) (w : H) (ξ : ι → ℝ) :
    svmPrimalSlackObj C w ξ = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, ξ i := rfl

@[simp, grind =] lemma svmPrimalSlackObj_zero (C : ℝ) :
    svmPrimalSlackObj C (0 : H) (0 : ι → ℝ) = 0 := by simp [svmPrimalSlackObj_def]

variable [InnerProductSpace ℝ H]

/-- Unconstrained soft-margin binary SVM primal objective
$J_C(w, b) = \frac{1}{2}\|w\|^2 + C \sum_i \ell_{\mathrm{hinge}}(y_i (\langle w, x_i \rangle + b))$.
-/
noncomputable def svmPrimalObj (C : ℝ) (x : ι → H) (y : ι → ℝ) (wb : H × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖wb.1‖ ^ 2 + C * ∑ i : ι, hingeLoss (y i * svmScore wb.1 wb.2 (x i))

lemma svmPrimalObj_def (C : ℝ) (x : ι → H) (y : ι → ℝ) (wb : H × ℝ) :
    svmPrimalObj C x y wb =
      (1 / 2 : ℝ) * ‖wb.1‖ ^ 2 + C * ∑ i : ι, hingeLoss (y i * svmScore wb.1 wb.2 (x i)) := rfl

lemma svmPrimalObj_pair (C : ℝ) (x : ι → H) (y : ι → ℝ) (w : H) (b : ℝ) :
    svmPrimalObj C x y (w, b) =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, hingeLoss (y i * svmScore w b (x i)) := rfl

@[simp, grind =] lemma svmPrimalObj_zero_reg (x : ι → H) (y : ι → ℝ) (wb : H × ℝ) :
    svmPrimalObj 0 x y wb = (1 / 2 : ℝ) * ‖wb.1‖ ^ 2 := by simp [svmPrimalObj_def]

private lemma empHingeLoss_combo_le (x : ι → H) (y : ι → ℝ) (wb₁ wb₂ : H × ℝ)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hab : a + β = 1) :
    (∑ i : ι, hingeLoss (y i * svmScore (a • wb₁.1 + β • wb₂.1) (a * wb₁.2 + β * wb₂.2) (x i))) ≤
      a * (∑ i : ι, hingeLoss (y i * svmScore wb₁.1 wb₁.2 (x i))) +
        β * (∑ i : ι, hingeLoss (y i * svmScore wb₂.1 wb₂.2 (x i))) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hm : y i * svmScore (a • wb₁.1 + β • wb₂.1) (a * wb₁.2 + β * wb₂.2) (x i) =
      a • (y i * svmScore wb₁.1 wb₁.2 (x i)) + β • (y i * svmScore wb₂.1 wb₂.2 (x i)) := by
    simp only [svmScore_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]; ring
  rw [hm]
  simpa [smul_eq_mul] using convexOn_hingeLoss.2 (Set.mem_univ _) (Set.mem_univ _) ha hβ hab

/-- Joint convexity of `svmPrimalObj C x y` on `Set.univ : Set (H × ℝ)` when $C \ge 0$. -/
theorem convexOn_svmPrimalObj {C : ℝ} (hC : 0 ≤ C) (x : ι → H) (y : ι → ℝ) :
    ConvexOn ℝ Set.univ (svmPrimalObj C x y) := by
  refine ⟨convex_univ, fun wb₁ _ wb₂ _ a β ha hβ hab ↦ ?_⟩
  change svmPrimalObj C x y (a • wb₁.1 + β • wb₂.1, a * wb₁.2 + β * wb₂.2) ≤
    a * svmPrimalObj C x y wb₁ + β * svmPrimalObj C x y wb₂
  rw [svmPrimalObj_pair, svmPrimalObj_def, svmPrimalObj_def,
    half_norm_combo_sq_eq wb₁.1 wb₂.1 hab]
  have hloss := mul_le_mul_of_nonneg_left (empHingeLoss_combo_le x y wb₁ wb₂ ha hβ hab) hC
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * β * ‖wb₁.1 - wb₂.1‖ ^ 2 := by positivity
  linarith

/-- Convexity of $(w, b, \xi) \mapsto \mathrm{svmPrimalSlackObj}\; C\; w\; \xi$ on
$H \times \mathbb{R} \times (\iota \to \mathbb{R})$ for every $C \in \mathbb{R}$. -/
theorem convexOn_svmPrimalSlackObj (C : ℝ) :
    ConvexOn ℝ Set.univ (fun p : H × ℝ × (ι → ℝ) ↦ svmPrimalSlackObj C p.1 p.2.2) := by
  refine ⟨convex_univ, fun p _ q _ a β ha hβ hab ↦ ?_⟩
  simp only [svmPrimalSlackObj_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [half_norm_combo_sq_eq p.1 q.1 hab]
  have hlin : ∑ i : ι, (a * p.2.2 i + β * q.2.2 i) =
      a * (∑ i : ι, p.2.2 i) + β * (∑ i : ι, q.2.2 i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hlin]
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * β * ‖p.1 - q.1‖ ^ 2 := by positivity
  linarith

/-- For $C \ge 0$, every primal-feasible slack tuple upper-bounds `svmPrimalObj C x y (w, b)`. -/
theorem svmPrimalObj_le_svmPrimalSlackObj {C : ℝ} (hC : 0 ≤ C) {x : ι → H} {y : ι → ℝ}
    {w : H} {b : ℝ} {ξ : ι → ℝ} (hfeas : IsSVMPrimalFeasible x y w b ξ) :
    svmPrimalObj C x y (w, b) ≤ svmPrimalSlackObj C w ξ := by
  rw [svmPrimalObj_pair, svmPrimalSlackObj_def]
  gcongr with i; exact hingeLoss_le_of_slack (hfeas i).1 (hfeas i).2

/-- Evaluating `svmPrimalSlackObj` at the samplewise minimal margin slacks recovers
`svmPrimalObj` identically. -/
theorem svmPrimalSlackObj_hingeSlack (x : ι → H) (y : ι → ℝ) (C : ℝ) (w : H) (b : ℝ) :
    svmPrimalSlackObj C w (fun i ↦ hingeSlack (y i * svmScore w b (x i))) =
      svmPrimalObj C x y (w, b) := by
  rw [svmPrimalSlackObj_def, svmPrimalObj_pair]; simp only [hingeSlack_eq_hingeLoss]

/-- Exact primal equivalence ($C \ge 0$): `(w, b)` globally minimizes `svmPrimalObj C x y` on
`H × ℝ` if and only if `(w, b)` equipped with its minimal margin slacks globally minimizes
`svmPrimalSlackObj` over `svmPrimalFeasibleSet x y`. -/
theorem isMinOn_svmPrimalObj_iff_svmPrimalSlackObj {C : ℝ} (hC : 0 ≤ C) (x : ι → H) (y : ι → ℝ)
    (w : H) (b : ℝ) :
    IsMinOn (svmPrimalObj C x y) Set.univ (w, b) ↔
      IsMinOn (fun p : H × ℝ × (ι → ℝ) ↦ svmPrimalSlackObj C p.1 p.2.2)
        (svmPrimalFeasibleSet x y)
        (w, b, fun i ↦ hingeSlack (y i * svmScore w b (x i))) := by
  constructor
  · intro hmin p hp
    change svmPrimalSlackObj C w _ ≤ svmPrimalSlackObj C p.1 p.2.2
    rw [svmPrimalSlackObj_hingeSlack]
    exact (hmin (Set.mem_univ (p.1, p.2.1))).trans (svmPrimalObj_le_svmPrimalSlackObj hC hp)
  · intro hmin wb _
    change svmPrimalObj C x y (w, b) ≤ svmPrimalObj C x y wb
    rw [← svmPrimalSlackObj_hingeSlack x y C w b, ← svmPrimalSlackObj_hingeSlack x y C wb.1 wb.2]
    exact @hmin (wb.1, wb.2, fun i ↦ hingeSlack (y i * svmScore wb.1 wb.2 (x i)))
      (isSVMPrimalFeasible_hingeSlack x y wb.1 wb.2)

/-- Uniqueness of the optimal hyperplane normal $w^* \in H$: when $C \ge 0$, any two global
minimizers of `svmPrimalObj C x y` on `H × ℝ` share the same normal vector `w*`, proved via
`PaperLib.Optimization.strictConvexOn_half_norm_sq`. -/
theorem eq_fst_of_isMinOn_svmPrimalObj {C : ℝ} (hC : 0 ≤ C) {x : ι → H} {y : ι → ℝ}
    {wb₁ wb₂ : H × ℝ}
    (h₁ : IsMinOn (svmPrimalObj C x y) Set.univ wb₁)
    (h₂ : IsMinOn (svmPrimalObj C x y) Set.univ wb₂) : wb₁.1 = wb₂.1 := by
  by_contra hne
  have heq : svmPrimalObj C x y wb₁ = svmPrimalObj C x y wb₂ :=
    le_antisymm (h₁ (Set.mem_univ wb₂)) (h₂ (Set.mem_univ wb₁))
  let wbMid : H × ℝ :=
    ((1 / 2 : ℝ) • wb₁.1 + (1 / 2 : ℝ) • wb₂.1, (1 / 2 : ℝ) * wb₁.2 + (1 / 2 : ℝ) * wb₂.2)
  have hm_le : svmPrimalObj C x y wb₁ ≤ svmPrimalObj C x y wbMid := h₁ (Set.mem_univ _)
  have hnorm : (1 / 2 : ℝ) * ‖wbMid.1‖ ^ 2 <
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖wb₁.1‖ ^ 2) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖wb₂.1‖ ^ 2) := by
    simpa [wbMid, smul_eq_mul] using
      strictConvexOn_half_norm_sq.2 (Set.mem_univ wb₁.1) (Set.mem_univ wb₂.1) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hloss := mul_le_mul_of_nonneg_left
    (empHingeLoss_combo_le x y wb₁ wb₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) hC
  rw [svmPrimalObj_pair] at hm_le; rw [svmPrimalObj_def, svmPrimalObj_def] at heq
  rw [svmPrimalObj_def] at hm_le; linarith

private lemma isMinOn_svmPrimalObj_of_slack {C : ℝ} (hC : 0 ≤ C) {x : ι → H} {y : ι → ℝ}
    {p : H × ℝ × (ι → ℝ)} (hp : p ∈ svmPrimalFeasibleSet x y)
    (hmin : IsMinOn (fun q : H × ℝ × (ι → ℝ) ↦ svmPrimalSlackObj C q.1 q.2.2)
      (svmPrimalFeasibleSet x y) p) :
    IsMinOn (svmPrimalObj C x y) Set.univ (p.1, p.2.1) := by
  intro wb _
  have hle : svmPrimalSlackObj C p.1 p.2.2 ≤
      svmPrimalSlackObj C wb.1 (fun i ↦ hingeSlack (y i * svmScore wb.1 wb.2 (x i))) :=
    @hmin (wb.1, wb.2, fun i ↦ hingeSlack (y i * svmScore wb.1 wb.2 (x i)))
      (isSVMPrimalFeasible_hingeSlack x y wb.1 wb.2)
  rw [svmPrimalSlackObj_hingeSlack] at hle
  exact (svmPrimalObj_le_svmPrimalSlackObj hC hp).trans hle

/-- Uniqueness of the optimal hyperplane normal $w^* \in H$ in the slack formulation when
$C \ge 0$. -/
theorem eq_fst_of_isMinOn_svmPrimalSlackObj {C : ℝ} (hC : 0 ≤ C) {x : ι → H} {y : ι → ℝ}
    {p₁ p₂ : H × ℝ × (ι → ℝ)}
    (hp₁ : p₁ ∈ svmPrimalFeasibleSet x y) (hp₂ : p₂ ∈ svmPrimalFeasibleSet x y)
    (h₁ : IsMinOn (fun p : H × ℝ × (ι → ℝ) ↦ svmPrimalSlackObj C p.1 p.2.2)
      (svmPrimalFeasibleSet x y) p₁)
    (h₂ : IsMinOn (fun p : H × ℝ × (ι → ℝ) ↦ svmPrimalSlackObj C p.1 p.2.2)
      (svmPrimalFeasibleSet x y) p₂) : p₁.1 = p₂.1 :=
  eq_fst_of_isMinOn_svmPrimalObj hC
    (isMinOn_svmPrimalObj_of_slack hC hp₁ h₁) (isMinOn_svmPrimalObj_of_slack hC hp₂ h₂)

/-- Representer feature weight $w = \sum_i \alpha_i y_i \Phi(z_i)$ for a feature map
$\Phi : X \to H$ and sample family $z : \iota \to X$. -/
noncomputable def svmKernelWeight {X : Type*} (Φ : X → H) (z : ι → X) (y α : ι → ℝ) : H :=
  ∑ i : ι, (α i * y i) • Φ (z i)

lemma svmKernelWeight_def {X : Type*} (Φ : X → H) (z : ι → X) (y α : ι → ℝ) :
    svmKernelWeight Φ z y α = ∑ i : ι, (α i * y i) • Φ (z i) := rfl

/-- Kernel evaluation of `svrLinearPredictor Φ (svmKernelWeight Φ z y α) b u` whenever
`K u₁ u₂ = ⟪Φ u₁, Φ u₂⟫_ℝ`. -/
theorem svrLinearPredictor_svmKernelWeight {X : Type*} {Φ : X → H} {K : X → X → ℝ}
    (hK : ∀ u₁ u₂, K u₁ u₂ = ⟪Φ u₁, Φ u₂⟫_ℝ) (z : ι → X) (y α : ι → ℝ) (b : ℝ) (u : X) :
    svrLinearPredictor Φ (svmKernelWeight Φ z y α) b u =
      (∑ i : ι, α i * y i * K (z i) u) + b := by
  rw [svrLinearPredictor_apply, svmKernelWeight_def, sum_inner]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, hK (z i) u, mul_assoc]

/-- Quadratic norm identity for `svmKernelWeight` in terms of the kernel `K`. -/
theorem norm_svmKernelWeight_sq {X : Type*} {Φ : X → H} {K : X → X → ℝ}
    (hK : ∀ u₁ u₂, K u₁ u₂ = ⟪Φ u₁, Φ u₂⟫_ℝ) (z : ι → X) (y α : ι → ℝ) :
    (1 / 2 : ℝ) * ‖svmKernelWeight Φ z y α‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, α i * α j * (y i * y j * K (z i) (z j)) := by
  rw [← real_inner_self_eq_norm_sq, svmKernelWeight_def, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hK (z i) (z j)]; ring

end FiniteSamplePrimal

/-! ### Hard-Margin Linear Separability and Geometric Margin -/

section HardMargin

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Hard-margin linear separability with canonical functional margin $1$: every label satisfies
$y_i \in \{+1, -1\}$ and every sample satisfies $y_i (\langle w, x_i \rangle + b) \ge 1$. -/
def IsLinearlySeparableWithMargin (x : ι → H) (y : ι → ℝ) (w : H) (b : ℝ) : Prop :=
  (∀ i : ι, y i = 1 ∨ y i = -1) ∧ (∀ i : ι, 1 ≤ y i * svmScore w b (x i))

lemma isLinearlySeparableWithMargin_def (x : ι → H) (y : ι → ℝ) (w : H) (b : ℝ) :
    IsLinearlySeparableWithMargin x y w b =
      ((∀ i : ι, y i = 1 ∨ y i = -1) ∧ (∀ i : ι, 1 ≤ y i * svmScore w b (x i))) := rfl

@[simp, grind =] lemma isLinearlySeparableWithMargin_iff {x : ι → H} {y : ι → ℝ} {w : H}
    {b : ℝ} :
    IsLinearlySeparableWithMargin x y w b ↔
      (∀ i : ι, y i = 1 ∨ y i = -1) ∧ (∀ i : ι, 1 ≤ y i * svmScore w b (x i)) := Iff.rfl

/-- Every label under `IsLinearlySeparableWithMargin` lies in $\{+1, -1\}$. -/
theorem IsLinearlySeparableWithMargin.label_eq {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) (i : ι) : y i = 1 ∨ y i = -1 := hsep.1 i

/-- Every sample under `IsLinearlySeparableWithMargin` has functional margin at least $1$. -/
theorem IsLinearlySeparableWithMargin.one_le_margin {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) (i : ι) : 1 ≤ y i * svmScore w b (x i) :=
  hsep.2 i

/-- Exact binary classification on every sample under `IsLinearlySeparableWithMargin`. -/
theorem IsLinearlySeparableWithMargin.predict_eq {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) (i : ι) : svmBinaryPredict w b (x i) = y i :=
  svmBinaryPredict_eq_of_pos_mul (hsep.1 i) (zero_lt_one.trans_le (hsep.2 i))

/-- Signed geometric margin lower bound: $\frac{1}{\|w\|} \le \frac{y_i s_{w,b}(x_i)}{\|w\|}$. -/
theorem IsLinearlySeparableWithMargin.inv_norm_le_signed_dist {x : ι → H} {y : ι → ℝ} {w : H}
    {b : ℝ} (hsep : IsLinearlySeparableWithMargin x y w b) (i : ι) :
    1 / ‖w‖ ≤ y i * svmScore w b (x i) / ‖w‖ :=
  div_le_div_of_nonneg_right (hsep.2 i) (norm_nonneg w)

/-- Zero hinge loss on every sample under `IsLinearlySeparableWithMargin`. -/
theorem IsLinearlySeparableWithMargin.hingeLoss_eq_zero {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) (i : ι) :
    hingeLoss (y i * svmScore w b (x i)) = 0 := hingeLoss_of_one_le (hsep.2 i)

/-- Under `IsLinearlySeparableWithMargin`, `(w, b, 0)` is primal feasible. -/
theorem IsLinearlySeparableWithMargin.isSVMPrimalFeasible_zero {x : ι → H} {y : ι → ℝ}
    {w : H} {b : ℝ} (hsep : IsLinearlySeparableWithMargin x y w b) :
    IsSVMPrimalFeasible x y w b 0 := fun i ↦ ⟨le_rfl, by simpa using hsep.2 i⟩

/-- Under `IsLinearlySeparableWithMargin`, `svmPrimalObj C x y (w, b) = (1 / 2) * ‖w‖ ^ 2`. -/
theorem IsLinearlySeparableWithMargin.svmPrimalObj_eq [Fintype ι] {x : ι → H} {y : ι → ℝ}
    {w : H} {b : ℝ} (hsep : IsLinearlySeparableWithMargin x y w b) (C : ℝ) :
    svmPrimalObj C x y (w, b) = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  simp only [svmPrimalObj_pair, hsep.hingeLoss_eq_zero, Finset.sum_const_zero, mul_zero, add_zero]

private lemma two_le_inner_sub_of_pos_neg {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) {i j : ι} (hi : y i = 1) (hj : y j = -1) :
    2 ≤ ⟪w, x i - x j⟫_ℝ := by
  have h₁ := hsep.2 i; rw [hi, one_mul, svmScore_apply] at h₁
  have h₂ := hsep.2 j; rw [hj, neg_one_mul, svmScore_apply] at h₂
  rw [inner_sub_right]; linarith

/-- Whenever both positive and negative labels occur (`y i = 1` and `y j = -1`), any
canonically separating normal vector $w$ is nonzero. -/
theorem IsLinearlySeparableWithMargin.ne_zero {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b)
    (hpos : ∃ i : ι, y i = 1) (hneg : ∃ j : ι, y j = -1) : w ≠ 0 := by
  rcases hpos with ⟨i, hi⟩; rcases hneg with ⟨j, hj⟩; intro hw
  have hle := two_le_inner_sub_of_pos_neg hsep hi hj
  rw [hw, inner_zero_left] at hle; linarith

/-- Whenever two samples have distinct labels (`y i ≠ y j`), any canonically separating normal
vector $w$ is nonzero. -/
theorem IsLinearlySeparableWithMargin.ne_zero_of_ne {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) {i j : ι} (hij : y i ≠ y j) : w ≠ 0 := by
  rcases hsep.1 i with hi | hi <;> rcases hsep.1 j with hj | hj
  · exact False.elim (hij (hi.trans hj.symm))
  · exact hsep.ne_zero ⟨i, hi⟩ ⟨j, hj⟩
  · exact hsep.ne_zero ⟨j, hj⟩ ⟨i, hi⟩
  · exact False.elim (hij (hi.trans hj.symm))

/-- Strictly positive norm `0 < ‖w‖` when both classes occur under
`IsLinearlySeparableWithMargin`. -/
theorem IsLinearlySeparableWithMargin.norm_pos {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b)
    (hpos : ∃ i : ι, y i = 1) (hneg : ∃ j : ι, y j = -1) : 0 < ‖w‖ :=
  norm_pos_iff.mpr (hsep.ne_zero hpos hneg)

/-- Strictly positive canonical geometric margin `0 < 1 / ‖w‖` when both classes occur. -/
theorem IsLinearlySeparableWithMargin.inv_norm_pos {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b)
    (hpos : ∃ i : ι, y i = 1) (hneg : ∃ j : ι, y j = -1) : 0 < 1 / ‖w‖ :=
  one_div_pos.mpr (hsep.norm_pos hpos hneg)

/-- Strictly positive signed distance on every sample when both classes occur. -/
theorem IsLinearlySeparableWithMargin.signed_dist_pos {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b)
    (hpos : ∃ i : ι, y i = 1) (hneg : ∃ j : ι, y j = -1) (k : ι) :
    0 < y k * svmScore w b (x k) / ‖w‖ :=
  (hsep.inv_norm_pos hpos hneg).trans_le (hsep.inv_norm_le_signed_dist k)

/-- Inter-class Euclidean separation bound: for any positive sample `y i = 1` and negative sample
`y j = -1`, the canonical geometric margin satisfies $\frac{1}{\|w\|} \le \frac{1}{2}\|x_i - x_j\|$.
-/
theorem IsLinearlySeparableWithMargin.margin_le_half_dist {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) {i j : ι} (hi : y i = 1) (hj : y j = -1) :
    1 / ‖w‖ ≤ (1 / 2 : ℝ) * ‖x i - x j‖ := by
  have hwpos : 0 < ‖w‖ := hsep.norm_pos ⟨i, hi⟩ ⟨j, hj⟩
  have hcs : 2 ≤ ‖w‖ * ‖x i - x j‖ :=
    (two_le_inner_sub_of_pos_neg hsep hi hj).trans (real_inner_le_norm w (x i - x j))
  rw [div_le_iff₀ hwpos]; linarith

/-- Contrapositive characterization of $w = 0$: if `(0, b)` separates `(x, y)` with canonical
margin, then all samples share the same label (`y i = y j` for all `i, j`). -/
theorem IsLinearlySeparableWithMargin.all_labels_eq_of_eq_zero {x : ι → H} {y : ι → ℝ} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y 0 b) (i j : ι) : y i = y j := by
  by_contra hij; exact hsep.ne_zero_of_ne hij rfl

end HardMargin

/-! ### Multi-Class One-vs-Rest SVM, Empirical Accuracy, and Concrete Witnesses -/

section MultiClassAndAccuracy

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Class-conditional linear decision score $s_{w,b}(c, x) = \langle w_c, x \rangle + b_c$ for
class $c \in \kappa$. -/
def svmClassScore (w : κ → H) (b : κ → ℝ) (c : κ) (x : H) : ℝ :=
  svrLinearPredictor id (w c) (b c) x

lemma svmClassScore_def (w : κ → H) (b : κ → ℝ) (c : κ) (x : H) :
    svmClassScore w b c x = ⟪w c, x⟫_ℝ + b c :=
  svrLinearPredictor_apply id (w c) (b c) x

@[simp, grind =] lemma svmClassScore_apply (w : κ → H) (b : κ → ℝ) (c : κ) (x : H) :
    svmClassScore w b c x = ⟪w c, x⟫_ℝ + b c :=
  svrLinearPredictor_apply id (w c) (b c) x

@[grind =] lemma svmClassScore_zero (b : κ → ℝ) (c : κ) (x : H) :
    svmClassScore (0 : κ → H) b c x = b c := by
  simp [svmClassScore_apply]

/-- One-vs-rest binary encoding $y_i^{(c)} \in \{+1, -1\}$ for class $c \in \kappa$. -/
def svmOvRTarget [DecidableEq κ] (y : ι → κ) (c : κ) (i : ι) : ℝ :=
  if y i = c then 1 else -1

lemma svmOvRTarget_def [DecidableEq κ] (y : ι → κ) (c : κ) (i : ι) :
    svmOvRTarget y c i = if y i = c then 1 else -1 := rfl

/-- `svmOvRTarget y c i` takes values in $\{+1, -1\}$. -/
theorem svmOvRTarget_eq_one_or_neg_one [DecidableEq κ] (y : ι → κ) (c : κ) (i : ι) :
    svmOvRTarget y c i = 1 ∨ svmOvRTarget y c i = -1 := by
  rw [svmOvRTarget_def]; split_ifs <;> simp

/-- Multi-class one-vs-rest SVM primal objective
$J_C^{\mathrm{OvR}}(w, b) = \sum_{c \in \kappa} J_C(x, y^{(c)}; w_c, b_c)$. -/
noncomputable def svmOvRPrimalObj [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : ℝ) (x : ι → H) (y : ι → κ) (wb : (κ → H) × (κ → ℝ)) : ℝ :=
  ∑ c : κ, svmPrimalObj C x (svmOvRTarget y c) (wb.1 c, wb.2 c)

lemma svmOvRPrimalObj_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : ℝ) (x : ι → H) (y : ι → κ) (wb : (κ → H) × (κ → ℝ)) :
    svmOvRPrimalObj C x y wb =
      ∑ c : κ, svmPrimalObj C x (svmOvRTarget y c) (wb.1 c, wb.2 c) := rfl

/-- Joint convexity of the one-vs-rest primal objective `svmOvRPrimalObj C x y` for $C \ge 0$. -/
theorem convexOn_svmOvRPrimalObj [Fintype ι] [Fintype κ] [DecidableEq κ]
    {C : ℝ} (hC : 0 ≤ C) (x : ι → H) (y : ι → κ) :
    ConvexOn ℝ Set.univ (svmOvRPrimalObj C x y) := by
  refine ⟨convex_univ, fun wb₁ _ wb₂ _ a β ha hβ hab ↦ ?_⟩
  change svmOvRPrimalObj C x y (a • wb₁.1 + β • wb₂.1, a • wb₁.2 + β • wb₂.2) ≤
    a * svmOvRPrimalObj C x y wb₁ + β * svmOvRPrimalObj C x y wb₂
  simp only [svmOvRPrimalObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  simpa [smul_eq_mul] using
    (convexOn_svmPrimalObj hC x (svmOvRTarget y c)).2
      (Set.mem_univ (wb₁.1 c, wb₁.2 c)) (Set.mem_univ (wb₂.1 c, wb₂.2 c)) ha hβ hab

/-- Componentwise global optimality equivalence for `svmOvRPrimalObj`. -/
theorem isMinOn_svmOvRPrimalObj_iff [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : ℝ) (x : ι → H) (y : ι → κ) (w : κ → H) (b : κ → ℝ) :
    IsMinOn (svmOvRPrimalObj C x y) Set.univ (w, b) ↔
      ∀ c : κ, IsMinOn (svmPrimalObj C x (svmOvRTarget y c)) Set.univ (w c, b c) := by
  classical
  constructor
  · intro hmin c wb _
    let w' : κ → H := Function.update w c wb.1; let b' : κ → ℝ := Function.update b c wb.2
    have hle : svmOvRPrimalObj C x y (w, b) ≤ svmOvRPrimalObj C x y (w', b') :=
      hmin (Set.mem_univ (w', b'))
    simp only [svmOvRPrimalObj_def] at hle
    have hsplit₁ := Finset.add_sum_erase Finset.univ
      (fun c' : κ ↦ svmPrimalObj C x (svmOvRTarget y c') (w c', b c')) (Finset.mem_univ c)
    have hsplit₂ := Finset.add_sum_erase Finset.univ
      (fun c' : κ ↦ svmPrimalObj C x (svmOvRTarget y c') (w' c', b' c')) (Finset.mem_univ c)
    have herase : (Finset.univ.erase c).sum
        (fun c' : κ ↦ svmPrimalObj C x (svmOvRTarget y c') (w' c', b' c')) =
        (Finset.univ.erase c).sum
        (fun c' : κ ↦ svmPrimalObj C x (svmOvRTarget y c') (w c', b c')) :=
      Finset.sum_congr rfl fun c' hc' ↦ by simp [w', b', (Finset.mem_erase.mp hc').1]
    have hc_eq : (w' c, b' c) = wb := by ext <;> simp [w', b']
    rw [hc_eq] at hsplit₂
    change svmPrimalObj C x (svmOvRTarget y c) (w c, b c) ≤
      svmPrimalObj C x (svmOvRTarget y c) wb
    linarith
  · intro hmin wb _
    change svmOvRPrimalObj C x y (w, b) ≤ svmOvRPrimalObj C x y wb
    simp only [svmOvRPrimalObj_def]
    exact Finset.sum_le_sum fun c _ ↦ hmin c (Set.mem_univ (wb.1 c, wb.2 c))

/-- Uniqueness of the optimal multi-class normal family $w^* : \kappa \to H$ for $C \ge 0$. -/
theorem eq_fst_of_isMinOn_svmOvRPrimalObj [Fintype ι] [Fintype κ] [DecidableEq κ]
    {C : ℝ} (hC : 0 ≤ C) {x : ι → H} {y : ι → κ} {wb₁ wb₂ : (κ → H) × (κ → ℝ)}
    (h₁ : IsMinOn (svmOvRPrimalObj C x y) Set.univ wb₁)
    (h₂ : IsMinOn (svmOvRPrimalObj C x y) Set.univ wb₂) : wb₁.1 = wb₂.1 := by
  ext c
  exact eq_fst_of_isMinOn_svmPrimalObj hC
    ((isMinOn_svmOvRPrimalObj_iff C x y wb₁.1 wb₁.2).mp h₁ c)
    ((isMinOn_svmOvRPrimalObj_iff C x y wb₂.1 wb₂.2).mp h₂ c)

/-- Predicate stating that class $c \in \kappa$ achieves the maximum class score at $x \in H$. -/
def IsSVMClassWinner (w : κ → H) (b : κ → ℝ) (x : H) (c : κ) : Prop :=
  ∀ c' : κ, svmClassScore w b c' x ≤ svmClassScore w b c x

lemma isSVMClassWinner_def (w : κ → H) (b : κ → ℝ) (x : H) (c : κ) :
    IsSVMClassWinner w b x c = (∀ c' : κ, svmClassScore w b c' x ≤ svmClassScore w b c x) := rfl

@[simp, grind =] lemma isSVMClassWinner_iff {w : κ → H} {b : κ → ℝ} {x : H} {c : κ} :
    IsSVMClassWinner w b x c ↔ ∀ c' : κ, svmClassScore w b c' x ≤ svmClassScore w b c x := Iff.rfl

/-- Winner-takes-all multi-class SVM classifier selecting a class maximizing `svmClassScore`
when `κ` is finite and nonempty. -/
noncomputable def svmOvRPredict [Fintype κ] [Nonempty κ] (w : κ → H) (b : κ → ℝ) (x : H) : κ :=
  Classical.choose (Finset.univ.exists_max_image (fun c : κ ↦ svmClassScore w b c x)
    Finset.univ_nonempty)

lemma svmOvRPredict_def [Fintype κ] [Nonempty κ] (w : κ → H) (b : κ → ℝ) (x : H) :
    svmOvRPredict w b x = Classical.choose
      (Finset.univ.exists_max_image (fun c : κ ↦ svmClassScore w b c x) Finset.univ_nonempty) := rfl

/-- `svmOvRPredict w b x` always satisfies `IsSVMClassWinner w b x`. -/
theorem isSVMClassWinner_svmOvRPredict [Fintype κ] [Nonempty κ] (w : κ → H) (b : κ → ℝ) (x : H) :
    IsSVMClassWinner w b x (svmOvRPredict w b x) := fun c' ↦
  (Classical.choose_spec
    (Finset.univ.exists_max_image (fun c : κ ↦ svmClassScore w b c x) Finset.univ_nonempty)).2
    c' (Finset.mem_univ c')

/-- Under one-vs-rest canonical margin separation for every class $c \in \kappa$, `svmOvRPredict`
recovers the exact ground-truth class $y_i$ on every sample $i \in \iota$. -/
theorem svmOvRPredict_eq_of_separable [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {x : ι → H} {y : ι → κ} {w : κ → H} {b : κ → ℝ}
    (hsep : ∀ c : κ, IsLinearlySeparableWithMargin x (svmOvRTarget y c) (w c) (b c)) (i : ι) :
    svmOvRPredict w b (x i) = y i := by
  by_contra hne
  have hmax := isSVMClassWinner_svmOvRPredict w b (x i) (y i)
  have hpos : 1 ≤ svmClassScore w b (y i) (x i) := by
    have h := (hsep (y i)).2 i; simpa [svmOvRTarget_def] using h
  have hneg : svmClassScore w b (svmOvRPredict w b (x i)) (x i) ≤ -1 := by
    have h := (hsep (svmOvRPredict w b (x i))).2 i
    have hne' : y i ≠ svmOvRPredict w b (x i) := Ne.symm hne
    simp only [svmOvRTarget_def, hne', ↓reduceIte] at h
    rw [svmScore_apply] at h; rw [svmClassScore_apply]; linarith
  linarith

/-- Empirical classification accuracy
$\mathrm{Acc}(\hat{y}, y) = \frac{|\{i \in \iota : \hat{y}_i = y_i\}|}{|\iota|}$. -/
noncomputable def classificationAccuracy [Fintype ι] [DecidableEq κ]
    (pred truth : ι → κ) : ℝ :=
  ((Finset.univ.filter fun i ↦ pred i = truth i).card : ℝ) / (Fintype.card ι : ℝ)

lemma classificationAccuracy_def [Fintype ι] [DecidableEq κ] (pred truth : ι → κ) :
    classificationAccuracy pred truth =
      ((Finset.univ.filter fun i ↦ pred i = truth i).card : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Empirical classification accuracy is always nonnegative. -/
theorem classificationAccuracy_nonneg [Fintype ι] [DecidableEq κ] (pred truth : ι → κ) :
    0 ≤ classificationAccuracy pred truth := by rw [classificationAccuracy_def]; positivity

/-- Empirical classification accuracy never exceeds $1$. -/
theorem classificationAccuracy_le_one [Fintype ι] [DecidableEq κ] (pred truth : ι → κ) :
    classificationAccuracy pred truth ≤ 1 := by
  rw [classificationAccuracy_def]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

/-- On a nonempty sample set, `classificationAccuracy pred truth = 1 ↔ pred = truth`. -/
theorem classificationAccuracy_eq_one_iff [Fintype ι] [Nonempty ι] [DecidableEq κ]
    {pred truth : ι → κ} :
    classificationAccuracy pred truth = 1 ↔ pred = truth := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [classificationAccuracy_def, div_eq_one_iff_eq hcard_pos.ne', Nat.cast_inj,
    ← Finset.card_univ, Finset.card_filter_eq_iff, funext_iff]; simp

/-- Self-accuracy `classificationAccuracy y y` equals $1$ on any nonempty sample set. -/
@[simp, grind =] theorem classificationAccuracy_self [Fintype ι] [Nonempty ι] [DecidableEq κ]
    (y : ι → κ) : classificationAccuracy y y = 1 := classificationAccuracy_eq_one_iff.mpr rfl

/-- On a nonempty sample set, `classificationAccuracy pred truth = 0 ↔ ∀ i, pred i ≠ truth i`. -/
theorem classificationAccuracy_eq_zero_iff [Fintype ι] [Nonempty ι] [DecidableEq κ]
    {pred truth : ι → κ} :
    classificationAccuracy pred truth = 0 ↔ ∀ i : ι, pred i ≠ truth i := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [classificationAccuracy_def, div_eq_zero_iff]; simp [hcard_pos.ne', Finset.filter_eq_empty_iff]

/-- Every canonically linearly separable binary classifier achieves unit empirical accuracy on a
nonempty sample set. -/
theorem classificationAccuracy_binary_of_isLinearlySeparableWithMargin [Fintype ι] [Nonempty ι]
    {x : ι → H} {y : ι → ℝ} {w : H} {b : ℝ}
    (hsep : IsLinearlySeparableWithMargin x y w b) :
    classificationAccuracy (fun i ↦ svmBinaryPredict w b (x i)) y = 1 :=
  classificationAccuracy_eq_one_iff.mpr (funext hsep.predict_eq)

/-- Every one-vs-rest canonically separated multi-class SVM achieves unit empirical accuracy when
both `ι` and `κ` are nonempty. -/
theorem classificationAccuracy_ovr_of_separable [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] {x : ι → H} {y : ι → κ} {w : κ → H} {b : κ → ℝ}
    (hsep : ∀ c : κ, IsLinearlySeparableWithMargin x (svmOvRTarget y c) (w c) (b c)) :
    classificationAccuracy (fun i ↦ svmOvRPredict w b (x i)) y = 1 :=
  classificationAccuracy_eq_one_iff.mpr (funext (svmOvRPredict_eq_of_separable hsep))

end MultiClassAndAccuracy

/-! ### Concrete `Fin 2` and `EuclideanSpace ℝ (Fin 2)` SVM Witnesses -/

section Witnesses

private abbrev SVM2D := EuclideanSpace ℝ (Fin 2)

private def vec2D (u v : ℝ) : SVM2D := WithLp.toLp 2 ![u, v]

private lemma inner_svm2D (w z : SVM2D) : ⟪w, z⟫_ℝ = w 0 * z 0 + w 1 * z 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma inner_vec2D (u₁ v₁ u₂ v₂ : ℝ) :
    ⟪vec2D u₁ v₁, vec2D u₂ v₂⟫_ℝ = u₁ * u₂ + v₁ * v₂ := by rw [inner_svm2D]; rfl

private lemma norm_sq_vec2D (u v : ℝ) : ‖vec2D u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2D]; ring

private lemma norm_sq_eq_coords (w : SVM2D) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_svm2D]; ring

private def witnessX2 : Fin 2 → SVM2D := fun i ↦ if i = 0 then vec2D 2 1 else vec2D 0 1

private def witnessY2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1

private lemma vec2D_ne_zero_of_fst {u v : ℝ} (hu : u ≠ 0) : vec2D u v ≠ 0 := fun h0 ↦ by
  have h := congr_fun (congrArg WithLp.ofLp h0) 0; exact hu (by simpa [vec2D] using h)

private lemma svmPrimalObj_witness2 (C : ℝ) (wb : SVM2D × ℝ) :
    svmPrimalObj C witnessX2 witnessY2 wb = (1 / 2 : ℝ) * (wb.1 0 ^ 2 + wb.1 1 ^ 2) +
      C * (hingeLoss (1 * (wb.1 0 * 2 + wb.1 1 * 1 + wb.2)) +
        hingeLoss (-1 * (wb.1 0 * 0 + wb.1 1 * 1 + wb.2))) := by
  rw [svmPrimalObj_def, Fin.sum_univ_two, norm_sq_eq_coords wb.1,
    svmScore_apply, inner_svm2D, svmScore_apply, inner_svm2D]
  simp [witnessX2, witnessY2, vec2D]

private lemma svmPrimalObj_witness2_ge {C : ℝ} (hC : 0 ≤ C) (wb : SVM2D × ℝ) :
    (1 / 2 : ℝ) * wb.1 0 ^ 2 + C * (2 - 2 * wb.1 0) ≤ svmPrimalObj C witnessX2 witnessY2 wb := by
  rw [svmPrimalObj_witness2]
  have hsum_ge : 2 - 2 * wb.1 0 ≤
      hingeLoss (1 * (wb.1 0 * 2 + wb.1 1 * 1 + wb.2)) +
        hingeLoss (-1 * (wb.1 0 * 0 + wb.1 1 * 1 + wb.2)) := by
    linarith [sub_le_hingeLoss (1 * (wb.1 0 * 2 + wb.1 1 * 1 + wb.2)),
      sub_le_hingeLoss (-1 * (wb.1 0 * 0 + wb.1 1 * 1 + wb.2))]
  have hC_ge := mul_le_mul_of_nonneg_left hsum_ge hC
  nlinarith [sq_nonneg (wb.1 1)]

private lemma svmPrimalObj_witness2_gt_of_one_lt {C : ℝ} (hC : 0 ≤ C) {wb : SVM2D × ℝ}
    (hu : 1 < wb.1 0) : (1 / 2 : ℝ) < svmPrimalObj C witnessX2 witnessY2 wb := by
  rw [svmPrimalObj_witness2]
  have hloss_nn : 0 ≤ C * (hingeLoss (1 * (wb.1 0 * 2 + wb.1 1 * 1 + wb.2)) +
      hingeLoss (-1 * (wb.1 0 * 0 + wb.1 1 * 1 + wb.2))) :=
    mul_nonneg hC (add_nonneg (hingeLoss_nonneg _) (hingeLoss_nonneg _))
  nlinarith [sq_nonneg (wb.1 0 - 1), sq_nonneg (wb.1 1)]

/-- Non-degenerate hard-margin SVM global optimality witness on `EuclideanSpace ℝ (Fin 2)`:
`x = ((2, 1), (0, 1))`, `y = (1, -1)`, `w* = (1, 0)`, `b* = -1`. Both `w*` and `b*` are
nonzero, `(w*, b*)` separates `(x, y)` with canonical margin attaining geometric margin
`1 / ‖w*‖ = 1 = (1 / 2) * ‖x 0 - x 1‖`, empirical classification accuracy equals `1`, and
`(w*, b*)` globally minimizes `svmPrimalObj C x y` for every `C ≥ 1 / 2` with value `1 / 2`. -/
theorem exists_hardMargin_svm_witness_fin2 :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ)
      (w : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      w ≠ 0 ∧ b ≠ 0 ∧
      IsLinearlySeparableWithMargin x y w b ∧
      1 / ‖w‖ = 1 ∧ 1 / ‖w‖ = (1 / 2 : ℝ) * ‖x 0 - x 1‖ ∧
      classificationAccuracy (fun i ↦ svmBinaryPredict w b (x i)) y = 1 ∧
      ∀ C : ℝ, 1 / 2 ≤ C →
        IsMinOn (svmPrimalObj C x y) Set.univ (w, b) ∧
        svmPrimalObj C x y (w, b) = 1 / 2 := by
  let w : SVM2D := vec2D 1 0; let b : ℝ := -1
  have hsep : IsLinearlySeparableWithMargin witnessX2 witnessY2 w b := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [witnessY2], fun i ↦ ?_⟩
    fin_cases i <;> simp [witnessX2, witnessY2, w, b, svmScore_apply, inner_vec2D]; norm_num
  have hwnorm : ‖w‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp (by rw [norm_sq_vec2D]; norm_num)
  have hdist : ‖witnessX2 0 - witnessX2 1‖ = 2 := by
    have hsub : witnessX2 0 - witnessX2 1 = vec2D 2 0 := by
      ext i; fin_cases i <;> simp [witnessX2, vec2D]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hsub, norm_sq_vec2D]; norm_num)
  have hmin : ∀ C : ℝ, 1 / 2 ≤ C → IsMinOn (svmPrimalObj C witnessX2 witnessY2) Set.univ (w, b) ∧
      svmPrimalObj C witnessX2 witnessY2 (w, b) = 1 / 2 := by
    intro C hC; have hCnn : 0 ≤ C := by linarith
    have hval : svmPrimalObj C witnessX2 witnessY2 (w, b) = 1 / 2 := by
      rw [hsep.svmPrimalObj_eq C, hwnorm]; norm_num
    refine ⟨fun wb _ ↦ ?_, hval⟩
    change svmPrimalObj C witnessX2 witnessY2 (w, b) ≤ svmPrimalObj C witnessX2 witnessY2 wb
    rw [hval]
    rcases le_or_gt (wb.1 0) 1 with hu | hu
    · have hle := svmPrimalObj_witness2_ge hCnn wb
      have hC_ge := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ 2 - 2 * wb.1 0)
      nlinarith [sq_nonneg (wb.1 0 - 1)]
    · exact (svmPrimalObj_witness2_gt_of_one_lt hCnn hu).le
  exact ⟨witnessX2, witnessY2, w, b, vec2D_ne_zero_of_fst one_ne_zero, by norm_num, hsep,
    by rw [hwnorm]; norm_num, by rw [hwnorm, hdist]; norm_num,
    classificationAccuracy_binary_of_isLinearlySeparableWithMargin hsep, hmin⟩

/-- Non-degenerate active soft-margin SVM global optimality witness on
`EuclideanSpace ℝ (Fin 2)` with `C = 1 / 4`: `x = ((2, 1), (0, 1))`, `y = (1, -1)`,
`w* = (1 / 2, 0)`, `b* = -1 / 2`, and strictly positive active margin slacks
`ξ* = (1 / 2, 1 / 2)`. Both `w*` and `b*` are nonzero, `(w*, b*, ξ*)` is primal feasible and
globally minimizes both `svmPrimalObj (1 / 4) x y` and `svmPrimalSlackObj (1 / 4)` with value
`3 / 8`, empirical accuracy equals `1`, and `(w*, b*)` does not satisfy canonical margin
separability. -/
theorem exists_softMargin_svm_witness_fin2 :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y ξ : Fin 2 → ℝ)
      (w : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
      w ≠ 0 ∧ b ≠ 0 ∧ (∀ i : Fin 2, 0 < ξ i) ∧ IsSVMPrimalFeasible x y w b ξ ∧
      ¬ IsLinearlySeparableWithMargin x y w b ∧
      IsMinOn (svmPrimalObj (1 / 4) x y) Set.univ (w, b) ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × (Fin 2 → ℝ) ↦
          svmPrimalSlackObj (1 / 4) p.1 p.2.2)
        (svmPrimalFeasibleSet x y) (w, b, ξ) ∧
      svmPrimalObj (1 / 4) x y (w, b) = 3 / 8 ∧
      classificationAccuracy (fun i ↦ svmBinaryPredict w b (x i)) y = 1 := by
  let w : SVM2D := vec2D (1 / 2) 0; let b : ℝ := -1 / 2; let ξ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hxi_eq : ξ = fun i ↦ hingeSlack (witnessY2 i * svmScore w b (witnessX2 i)) := by
    ext i; fin_cases i <;>
      simp [ξ, witnessY2, witnessX2, w, b, hingeLoss_def, svmScore_apply, inner_vec2D] <;> norm_num
  have hfeas : IsSVMPrimalFeasible witnessX2 witnessY2 w b ξ := by
    rw [hxi_eq]; exact isSVMPrimalFeasible_hingeSlack witnessX2 witnessY2 w b
  have hnot_sep : ¬ IsLinearlySeparableWithMargin witnessX2 witnessY2 w b := by
    rintro ⟨_, hm⟩; have h0 := hm 0
    simp only [witnessY2, witnessX2, w, b, svmScore_apply, inner_vec2D, Fin.isValue,
      ↓reduceIte] at h0
    norm_num at h0
  have hval : svmPrimalObj (1 / 4) witnessX2 witnessY2 (w, b) = 3 / 8 := by
    rw [svmPrimalObj_witness2]; simp [w, b, vec2D, hingeLoss_def]; norm_num
  have hmin : IsMinOn (svmPrimalObj (1 / 4) witnessX2 witnessY2) Set.univ (w, b) := by
    intro wb _
    change svmPrimalObj (1 / 4) witnessX2 witnessY2 (w, b) ≤
      svmPrimalObj (1 / 4) witnessX2 witnessY2 wb
    rw [hval]
    have hle := svmPrimalObj_witness2_ge (by norm_num : (0 : ℝ) ≤ 1 / 4) wb
    nlinarith [sq_nonneg (wb.1 0 - 1 / 2)]
  have hmin_slack : IsMinOn (fun p : SVM2D × ℝ × (Fin 2 → ℝ) ↦ svmPrimalSlackObj (1 / 4) p.1 p.2.2)
      (svmPrimalFeasibleSet witnessX2 witnessY2) (w, b, ξ) := by
    have h := (isMinOn_svmPrimalObj_iff_svmPrimalSlackObj (by norm_num : (0 : ℝ) ≤ 1 / 4)
      witnessX2 witnessY2 w b).mp hmin
    rw [← hxi_eq] at h; exact h
  have hpred : (fun i ↦ svmBinaryPredict w b (witnessX2 i)) = witnessY2 := by
    ext i; fin_cases i
    · have hs : 0 ≤ svmScore w b (witnessX2 0) := by
        simp only [witnessX2, w, b, svmScore_apply, inner_vec2D, Fin.isValue, ↓reduceIte]; norm_num
      simp [witnessY2, svmBinaryPredict_pos hs]
    · have hs : svmScore w b (witnessX2 1) < 0 := by
        simp only [witnessX2, w, b, svmScore_apply, inner_vec2D, Fin.isValue, one_ne_zero,
          ↓reduceIte]; norm_num
      simp [witnessY2, svmBinaryPredict_neg hs]
  exact ⟨witnessX2, witnessY2, ξ, w, b, vec2D_ne_zero_of_fst (by norm_num), by norm_num,
    fun _ ↦ by norm_num, hfeas, hnot_sep, hmin, hmin_slack, hval,
    by rw [hpred, classificationAccuracy_self]⟩

/-- Three-sample collinear non-separable witness on `EuclideanSpace ℝ (Fin 2)`:
`x = ((-1, 0), (0, 0), (1, 0))` with alternating labels `y = (1, -1, 1)` admits no
canonically separating hyperplane `(w, b)`. -/
theorem exists_nonseparable_svm_witness_fin3 :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (y : Fin 3 → ℝ),
      (∀ i : Fin 3, y i = 1 ∨ y i = -1) ∧
      ¬ ∃ (w : EuclideanSpace ℝ (Fin 2)) (b : ℝ),
        IsLinearlySeparableWithMargin x y w b := by
  let x : Fin 3 → SVM2D := ![vec2D (-1) 0, vec2D 0 0, vec2D 1 0]
  let y : Fin 3 → ℝ := ![1, -1, 1]
  refine ⟨x, y, fun i ↦ by fin_cases i <;> simp [y], ?_⟩
  rintro ⟨w, b, _, hm⟩
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  rw [svmScore_apply, inner_svm2D] at h0 h1 h2
  simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  change 1 ≤ 1 * (w 0 * (-1) + w 1 * 0 + b) at h0
  change 1 ≤ -1 * (w 0 * 0 + w 1 * 0 + b) at h1
  change 1 ≤ 1 * (w 0 * 1 + w 1 * 0 + b) at h2
  linarith

end Witnesses

end Optimization
