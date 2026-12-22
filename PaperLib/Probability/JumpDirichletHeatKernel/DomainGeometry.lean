module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Domain Geometry for Pure-Jump Dirichlet Heat Kernels

Under standard Lean axioms, geometric foundations for Dirichlet heat-kernel estimates and
exit-time stability on open
domains in metric spaces, real inner product spaces, and Euclidean spaces $\mathbb{R}^d$: boundary
distances and suprema, extended nonnegative absolute differences, Euclidean ball volume scaling,
$C^{1,\eta}$ open sets and component separation, metric quasiconvexity, uniform and exterior cone
conditions, and compact-closure exhaustions.

## Main declarations

* `ProbabilityTheory.boundaryDist`, `ProbabilityTheory.boundaryDist_connectedComponentIn_eq`,
  `ProbabilityTheory.compl_connectedComponentIn_nonempty`,
  `ProbabilityTheory.boundaryDist_ball_self`, `ProbabilityTheory.boundaryDistSup`,
  `ProbabilityTheory.boundaryDist_sub_inter_le_boundaryDistSup`,
  `ProbabilityTheory.ennrealAbsDiff`, `ProbabilityTheory.ennrealAbsDiff_triangle`,
  `ProbabilityTheory.ennrealAbsDiff_min_add`.
* `ProbabilityTheory.volume_real_unitBall_pos`, `ProbabilityTheory.volume_real_ball_eq`,
  `ProbabilityTheory.nontrivial_euclideanSpace_of_one_le`.
* `ProbabilityTheory.corkscrewConst`, `ProbabilityTheory.IsC1HolderOpenSet`,
  `ProbabilityTheory.IsC1HolderOpenSet.le_dist_of_connectedComponentIn_ne`,
  `ProbabilityTheory.IsC1HolderOpenSet.connectedComponentIn`,
  `ProbabilityTheory.exists_isC1HolderOpenSet_unitBall`,
  `ProbabilityTheory.not_isC1HolderOpenSet_compl_singleton`,
  `ProbabilityTheory.IsMetricQuasiconvex`, `ProbabilityTheory.isMetricQuasiconvex_of_convex`,
  `ProbabilityTheory.not_isMetricQuasiconvex_pair`.
* `ProbabilityTheory.puncturedConeSet`, `ProbabilityTheory.HasUniformConeCondition`,
  `ProbabilityTheory.HasExteriorConeCondition`,
  `ProbabilityTheory.HasUniformConeCondition.hasExteriorConeCondition`,
  `ProbabilityTheory.hasExteriorConeCondition_of_isOpen_convex`,
  `ProbabilityTheory.coneBoundedOpenClass`, `ProbabilityTheory.subset_ball_zero_of_subset_ball`,
  `ProbabilityTheory.hasUniformConeCondition_ball`,
  `ProbabilityTheory.hasExteriorConeCondition_ball`,
  `ProbabilityTheory.ball_mem_coneBoundedOpenClass`,
  `ProbabilityTheory.not_hasUniformConeCondition_singleton`,
  `ProbabilityTheory.not_hasExteriorConeCondition_compl_singleton`,
  `ProbabilityTheory.exists_compactClosure_exhaustion`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Boundary Distance, Distance Supremum, and Extended Absolute Difference -/

section BoundaryDistMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- Distance from $x \in E$ to $D^c$ via `Metric.infDist`. When $D = \mathrm{univ}$, this inherits
`Metric.infDist`'s totalized value $0$; positivity results explicitly require $D^c \neq \emptyset$.
-/
noncomputable def boundaryDist (D : Set E) (x : E) : ℝ := Metric.infDist x Dᶜ

/-- Definitional unfolding of `boundaryDist`. -/
lemma boundaryDist_def (D : Set E) (x : E) : boundaryDist D x = Metric.infDist x Dᶜ := rfl

/-- The boundary distance $\delta_D(x)$ is nonnegative. -/
lemma boundaryDist_nonneg (D : Set E) (x : E) : 0 ≤ boundaryDist D x := Metric.infDist_nonneg

/-- The boundary distance $\delta_D$ is $1$-Lipschitz. -/
lemma lipschitzWith_boundaryDist (D : Set E) : LipschitzWith 1 (boundaryDist D) :=
  Metric.lipschitz_infDist_pt Dᶜ

/-- Pointwise $1$-Lipschitz bound $|\delta_D(x) - \delta_D(y)| \le \mathrm{dist}(x, y)$. -/
lemma abs_boundaryDist_sub_le (D : Set E) (x y : E) :
    |boundaryDist D x - boundaryDist D y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitzWith_boundaryDist D).dist_le_mul x y

/-- The boundary distance $\delta_D$ is continuous. -/
@[continuity, fun_prop]
lemma continuous_boundaryDist (D : Set E) : Continuous (boundaryDist D) :=
  Metric.continuous_infDist_pt Dᶜ

/-- The boundary distance $\delta_D(x)$ vanishes for $x \notin D$. -/
lemma boundaryDist_eq_zero_of_notMem {D : Set E} {x : E} (hx : x ∉ D) : boundaryDist D x = 0 :=
  Metric.infDist_zero_of_mem hx

/-- For any $y \notin D$, $\delta_D(x) \le \mathrm{dist}(x, y)$. -/
lemma boundaryDist_le_dist_of_notMem {D : Set E} {x y : E} (hy : y ∉ D) :
    boundaryDist D x ≤ dist x y := Metric.infDist_le_dist_of_mem hy

/-- Strict positivity $\delta_D(x) > 0$ at every point $x$ of an open set $D$ with nonempty
complement. -/
theorem boundaryDist_pos_of_isOpen {D : Set E} (hD : IsOpen D) (hDc : Dᶜ.Nonempty) {x : E}
    (hx : x ∈ D) : 0 < boundaryDist D x := by
  rw [boundaryDist_def, ← hD.isClosed_compl.notMem_iff_infDist_pos hDc]
  exact notMem_compl_iff.mpr hx

/-- For an open set $D$ with nonempty complement, $\delta_D(x) > 0$ if and only if $x \in D$. -/
theorem boundaryDist_pos_iff {D : Set E} (hD : IsOpen D) (hDc : Dᶜ.Nonempty) {x : E} :
    0 < boundaryDist D x ↔ x ∈ D := by
  rw [boundaryDist_def, ← hD.isClosed_compl.notMem_iff_infDist_pos hDc, notMem_compl_iff]

/-- Domain monotonicity $\delta_{D_1}(x) \le \delta_{D_2}(x)$ for $D_1 \subseteq D_2$ whenever
$D_2^c$ is nonempty. -/
theorem boundaryDist_mono_domain {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂) (hD₂c : D₂ᶜ.Nonempty) (x : E) :
    boundaryDist D₁ x ≤ boundaryDist D₂ x :=
  Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hsub) hD₂c

/-- Any open ball of radius $r \le \delta_D(x)$ centered at $x$ is contained in $D$. -/
theorem ball_subset_of_le_boundaryDist {D : Set E} {x : E} {r : ℝ} (hr : r ≤ boundaryDist D x) :
    Metric.ball x r ⊆ D := fun y hy ↦ by
  by_contra hyD
  have hle := boundaryDist_le_dist_of_notMem (x := x) hyD
  have hlt : dist x y < r := by simpa only [Metric.mem_ball, dist_comm] using hy
  linarith

/-- When $D^c$ is nonempty, $B(x, r) \subseteq D$ if and only if $r \le \delta_D(x)$. -/
theorem ball_subset_iff_le_boundaryDist {D : Set E} (hDc : Dᶜ.Nonempty) {x : E} {r : ℝ} :
    Metric.ball x r ⊆ D ↔ r ≤ boundaryDist D x := by
  refine ⟨fun hsub ↦ ?_, ball_subset_of_le_boundaryDist⟩
  rw [boundaryDist_def, Metric.le_infDist hDc]; intro y hy; by_contra hlt
  exact hy (hsub (by rw [Metric.mem_ball, dist_comm]; exact not_le.mp hlt))

/-- Supremum $\sup_{y \in A} \delta_D(y)$ of the boundary distance over a subset $A \subseteq E$,
totalized to $0$ when $A = \emptyset$ by inserting $0$ into the image. -/
noncomputable def boundaryDistSup (D A : Set E) : ℝ := sSup (insert (0 : ℝ) (boundaryDist D '' A))

/-- Definitional unfolding of `boundaryDistSup`. -/
lemma boundaryDistSup_def (D A : Set E) :
    boundaryDistSup D A = sSup (insert (0 : ℝ) (boundaryDist D '' A)) := rfl

/-- The supremum of the boundary distance over the empty set is $0$. -/
@[simp, grind =] lemma boundaryDistSup_empty (D : Set E) : boundaryDistSup D ∅ = 0 := by
  simp [boundaryDistSup_def]

/-- The supremum of the boundary distance over any set is nonnegative. -/
lemma boundaryDistSup_nonneg (D A : Set E) : 0 ≤ boundaryDistSup D A :=
  Real.sSup_nonneg fun r hr ↦ by
    rcases hr with rfl | ⟨y, _, rfl⟩; exacts [le_rfl, boundaryDist_nonneg D y]

/-- On a nonempty set $A$, `boundaryDistSup D A` equals $\sup_{y \in A} \delta_D(y)$. -/
lemma boundaryDistSup_of_nonempty (D : Set E) {A : Set E} (hA : A.Nonempty) :
    boundaryDistSup D A = sSup (boundaryDist D '' A) := by
  rw [boundaryDistSup_def]
  by_cases hbdd : BddAbove (boundaryDist D '' A)
  · rcases hA with ⟨y₀, hy₀⟩
    have h0 := (boundaryDist_nonneg D y₀).trans (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
    exact (csSup_insert hbdd ⟨_, y₀, hy₀, rfl⟩).trans (max_eq_right h0)
  · rw [Real.sSup_of_not_bddAbove hbdd,
      Real.sSup_of_not_bddAbove fun hb ↦ hbdd (hb.mono (subset_insert 0 _))]

/-- Upper bound for `boundaryDistSup D A` from a uniform nonnegative bound on $A$. -/
lemma boundaryDistSup_le_of_bdd {D A : Set E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ A, boundaryDist D y ≤ M) : boundaryDistSup D A ≤ M :=
  csSup_le (insert_nonempty _ _) fun r hr ↦ by
    rcases hr with rfl | ⟨z, hz, rfl⟩; exacts [hM, h z hz]

/-- On a bounded set $A$, $\delta_D(y) \le \sup_{z \in A} \delta_D(z)$ for every $y \in A$. -/
lemma le_boundaryDistSup_of_isBounded (D : Set E) {A : Set E} (hA : Bornology.IsBounded A)
    {y : E} (hy : y ∈ A) : boundaryDist D y ≤ boundaryDistSup D A := by
  rw [boundaryDistSup_of_nonempty D ⟨y, hy⟩]
  exact le_csSup ((lipschitzWith_boundaryDist D).isBounded_image hA).bddAbove ⟨y, hy, rfl⟩

/-- Monotonicity of `boundaryDistSup D` with respect to bounded supersets. -/
lemma boundaryDistSup_mono_of_isBounded (D : Set E) {A₁ A₂ : Set E} (hsub : A₁ ⊆ A₂)
    (hA₂ : Bornology.IsBounded A₂) : boundaryDistSup D A₁ ≤ boundaryDistSup D A₂ :=
  boundaryDistSup_le_of_bdd (boundaryDistSup_nonneg D A₂) fun _ hy ↦
    le_boundaryDistSup_of_isBounded D hA₂ (hsub hy)

/-- Boundary distance perturbation inequality under domain intersection: for a bounded subset
$D \subseteq E$ with nonempty complement,
$\delta_D(x) - \delta_{D \cap G}(x) \le \sup_{y \in D \setminus G} \delta_D(y)$. -/
theorem boundaryDist_sub_inter_le_boundaryDistSup {D : Set E} (hD_bdd : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) (G : Set E) (x : E) :
    boundaryDist D x - boundaryDist (D ∩ G) x ≤ boundaryDistSup D (D \ G) := by
  have hDGc : (D ∩ G)ᶜ.Nonempty := hDc.mono (compl_subset_compl.mpr inter_subset_left)
  suffices hle : boundaryDist D x - boundaryDistSup D (D \ G) ≤ boundaryDist (D ∩ G) x by linarith
  rw [← ball_subset_iff_le_boundaryDist hDGc]; intro z hz
  have hdist : dist z x < boundaryDist D x - boundaryDistSup D (D \ G) := Metric.mem_ball.mp hz
  have hzD : z ∈ D := ball_subset_of_le_boundaryDist le_rfl (Metric.mem_ball.mpr
    (hdist.trans_le (sub_le_self _ (boundaryDistSup_nonneg D (D \ G)))))
  refine ⟨hzD, by_contra fun hzG ↦ ?_⟩
  have hz_sup := le_boundaryDistSup_of_isBounded D (hD_bdd.subset sdiff_subset) ⟨hzD, hzG⟩
  have hlip := abs_boundaryDist_sub_le D x z; rw [dist_comm] at hlip
  linarith [le_abs_self (boundaryDist D x - boundaryDist D z)]

end BoundaryDistMetric

section BoundaryDistNormed

/-- If $D^c$ is nonempty, then the complement of any connected component of $D$ is also nonempty. -/
theorem compl_connectedComponentIn_nonempty {E : Type*} [TopologicalSpace E] {D : Set E}
    (hDc : Dᶜ.Nonempty) (x₀ : E) : (connectedComponentIn D x₀)ᶜ.Nonempty :=
  hDc.mono (compl_subset_compl.mpr (connectedComponentIn_subset D x₀))

/-- In a real normed space, the boundary distance to a connected component of $D$ agrees with the
boundary distance to $D$ at every point of that component. -/
theorem boundaryDist_connectedComponentIn_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hDc : Dᶜ.Nonempty) {x₀ x : E}
    (hx : x ∈ connectedComponentIn D x₀) :
    boundaryDist (connectedComponentIn D x₀) x = boundaryDist D x := by
  refine le_antisymm (boundaryDist_mono_domain (connectedComponentIn_subset D x₀) hDc x) ?_
  rw [← ball_subset_iff_le_boundaryDist (compl_connectedComponentIn_nonempty hDc x₀)]
  rcases le_or_gt (boundaryDist D x) 0 with hle | hpos
  · simp [Metric.ball_eq_empty.mpr hle]
  · rw [connectedComponentIn_eq hx]
    exact (convex_ball x (boundaryDist D x)).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hpos) (ball_subset_of_le_boundaryDist le_rfl)

/-- On an open ball $B(c, r)$ in a nontrivial real normed space, the boundary distance at
$x \in B(c, r)$ equals $r - \mathrm{dist}(x, c)$. -/
theorem boundaryDist_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c : E) {r : ℝ} {x : E} (hx : x ∈ Metric.ball c r) :
    boundaryDist (Metric.ball c r) x = r - dist x c := by
  rw [Metric.mem_ball] at hx; have hr : 0 < r := dist_nonneg.trans_lt hx
  have hu_exists : ∃ u : E, ‖u‖ = 1 ∧ x = c + dist x c • u := by
    rcases eq_or_ne x c with rfl | hne
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)], by simp⟩
    · have hpos : 0 < ‖x - c‖ := norm_sub_pos_iff.mpr hne
      exact ⟨‖x - c‖⁻¹ • (x - c), by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hpos.ne'], by rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ hpos.ne',
        one_smul, add_sub_cancel]⟩
  obtain ⟨u, hu_norm, hx_eq⟩ := hu_exists
  let y : E := c + r • u
  have hy_notMem : y ∈ (Metric.ball c r)ᶜ := by
    rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
    simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu_norm]
  have hxy_dist : dist x y = r - dist x c := by
    rw [dist_eq_norm, show x - y = (dist x c - r) • u by
        conv_lhs => rw [hx_eq]
        simp only [y]; rw [add_sub_add_left_eq_sub, sub_smul],
      norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_sub_comm, abs_of_pos (sub_pos.mpr hx)]
  refine le_antisymm ((boundaryDist_le_dist_of_notMem hy_notMem).trans_eq hxy_dist) ?_
  rw [boundaryDist_def, Metric.le_infDist ⟨y, hy_notMem⟩]
  intro z hz; rw [mem_compl_iff, Metric.mem_ball, not_lt] at hz
  linarith [dist_triangle_left z c x]

/-- At the center of an open ball $B(c, r)$ ($r > 0$) in a nontrivial real normed space, the
boundary distance equals the radius $r$. -/
theorem boundaryDist_ball_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c : E) {r : ℝ} (hr : 0 < r) : boundaryDist (Metric.ball c r) c = r := by
  simpa using boundaryDist_ball c (Metric.mem_ball_self hr)

/-- On any subset $A \subseteq D \subseteq B(0, B)$ ($B > 0$) in a nontrivial real normed space,
$\sup_{y \in A} \delta_D(y) \le 2 B$. -/
theorem boundaryDistSup_le_two_mul_of_subset_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Nontrivial F] {B : ℝ} (hB : 0 < B) {D A : Set F}
    (hsub : D ⊆ Metric.ball 0 B) (hAD : A ⊆ D) : boundaryDistSup D A ≤ 2 * B := by
  obtain ⟨v, hv⟩ := exists_norm_eq F hB.le
  have hv_notMem : v ∉ D := fun hvD ↦ by
    have hlt := Metric.mem_ball.mp (hsub hvD)
    rw [dist_zero_right, hv] at hlt; exact lt_irrefl B hlt
  refine boundaryDistSup_le_of_bdd (by positivity) fun y hy ↦ ?_
  have hyB : ‖y‖ < B := by simpa only [Metric.mem_ball, dist_zero_right] using hsub (hAD hy)
  calc boundaryDist D y ≤ dist y v := boundaryDist_le_dist_of_notMem hv_notMem
    _ = ‖y - v‖ := dist_eq_norm y v
    _ ≤ ‖y‖ + ‖v‖ := norm_sub_le y v
    _ ≤ 2 * B := by linarith

end BoundaryDistNormed

section EnnrealAbsDiff

/-- Extended absolute difference $|a - b|_\infty = \max(a - b, b - a)$ on
$\mathbb{R}_{\ge 0}^\infty$ using truncated subtraction. -/
noncomputable def ennrealAbsDiff (a b : ℝ≥0∞) : ℝ≥0∞ := max (a - b) (b - a)

/-- Definitional unfolding of `ennrealAbsDiff`. -/
lemma ennrealAbsDiff_def (a b : ℝ≥0∞) : ennrealAbsDiff a b = max (a - b) (b - a) := rfl

/-- Symmetry of `ennrealAbsDiff`: $|a - b|_\infty = |b - a|_\infty$. -/
lemma ennrealAbsDiff_symm (a b : ℝ≥0∞) : ennrealAbsDiff a b = ennrealAbsDiff b a :=
  max_comm (a - b) (b - a)

/-- Extended absolute difference of an element with itself is $0$. -/
@[simp] lemma ennrealAbsDiff_self (a : ℝ≥0∞) : ennrealAbsDiff a a = 0 := by
  simp [ennrealAbsDiff_def]

/-- Extended absolute difference with $0$ on the right is the left argument. -/
@[simp] lemma ennrealAbsDiff_zero_right (a : ℝ≥0∞) : ennrealAbsDiff a 0 = a := by
  simp [ennrealAbsDiff_def]

/-- Extended absolute difference with $0$ on the left is the right argument. -/
@[simp] lemma ennrealAbsDiff_zero_left (b : ℝ≥0∞) : ennrealAbsDiff 0 b = b := by
  simp [ennrealAbsDiff_def]

/-- When $a \le b$, `ennrealAbsDiff a b` equals $b - a$. -/
lemma ennrealAbsDiff_eq_sub_of_le {a b : ℝ≥0∞} (h : a ≤ b) : ennrealAbsDiff a b = b - a := by
  simp [ennrealAbsDiff_def, tsub_eq_zero_of_le h]

/-- When $b \le a$, `ennrealAbsDiff a b` equals $a - b$. -/
lemma ennrealAbsDiff_of_ge {a b : ℝ≥0∞} (h : b ≤ a) : ennrealAbsDiff a b = a - b := by
  simp [ennrealAbsDiff_def, tsub_eq_zero_of_le h]

/-- Compatibility of `ennrealAbsDiff` with `ENNReal.ofReal` on nonnegative reals. -/
lemma ennrealAbsDiff_ofReal {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ennrealAbsDiff (ENNReal.ofReal x) (ENNReal.ofReal y) = ENNReal.ofReal |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [ennrealAbsDiff_eq_sub_of_le (ENNReal.ofReal_le_ofReal hxy), ← ENNReal.ofReal_sub y hx,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  · rw [ennrealAbsDiff_of_ge (ENNReal.ofReal_le_ofReal hyx), ← ENNReal.ofReal_sub x hy,
      abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- Compatibility of `ennrealAbsDiff` with `ENNReal.toReal` for finite arguments. -/
lemma toReal_ennrealAbsDiff {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (ennrealAbsDiff a b).toReal = |a.toReal - b.toReal| := by
  have heq := ennrealAbsDiff_ofReal (x := a.toReal) (y := b.toReal) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb] at heq
  rw [heq, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Triangle inequality for `ProbabilityTheory.ennrealAbsDiff` on $\mathbb{R}_{\ge 0}^\infty$. -/
theorem ennrealAbsDiff_triangle (a b c : ℝ≥0∞) :
    ennrealAbsDiff a c ≤ ennrealAbsDiff a b + ennrealAbsDiff b c := by
  rw [ennrealAbsDiff_def, ennrealAbsDiff_def, ennrealAbsDiff_def]
  refine max_le
    ((tsub_le_tsub_add_tsub (b := b)).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  calc c - a ≤ (c - b) + (b - a) := tsub_le_tsub_add_tsub
    _ = (b - a) + (c - b) := add_comm _ _
    _ ≤ max (a - b) (b - a) + max (b - c) (c - b) :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Upper bound for `ennrealAbsDiff a b` from a common upper bound $c$. -/
lemma ennrealAbsDiff_le_of_le {a b c : ℝ≥0∞} (ha : a ≤ c) (hb : b ≤ c) :
    ennrealAbsDiff a b ≤ c := max_le (tsub_le_self.trans ha) (tsub_le_self.trans hb)

/-- Exact lattice identity $\min(a, b) + |a - b|_\infty = \max(a, b)$ on
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem ennrealAbsDiff_min_add (a b : ℝ≥0∞) : min a b + ennrealAbsDiff a b = max a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, ennrealAbsDiff_eq_sub_of_le hab,
      add_tsub_cancel_of_le hab]
  · rw [min_eq_right hba, max_eq_left hba, ennrealAbsDiff_of_ge hba, add_tsub_cancel_of_le hba]

end EnnrealAbsDiff

/-! ### Euclidean Ball Volume Scaling and Nontriviality -/

section EuclideanVolumeAndNontriviality

/-- Strict positivity of the Lebesgue measure of the open unit ball in $\mathbb{R}^d$. -/
theorem volume_real_unitBall_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    Metric.isBounded_ball.measure_lt_top.ne

/-- Homogeneous volume scaling $|B(x, r)| = r^d |B(0, 1)|$ in $\mathbb{R}^d$ for $r > 0$. -/
theorem volume_real_ball_eq (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d), measureReal_def]

/-- Ambient Euclidean space $\mathbb{R}^d$ is `Nontrivial` whenever $1 \le d$. -/
theorem nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by simpa using congr_arg Norm.norm h⟩⟩

end EuclideanVolumeAndNontriviality

/-! ### $C^{1,\eta}$ Open Sets and Metric Quasiconvexity -/

section C1HolderAndQuasiconvex

/-- Interior corkscrew and component-separation ratio $(2 (1 + \Lambda_0))^{-1}$ associated with
the $C^{1,\eta}$ slope constant $\Lambda_0$. -/
noncomputable def corkscrewConst (Λ₀ : ℝ) : ℝ :=
  (2 * (1 + Λ₀))⁻¹

/-- Definitional unfolding of `corkscrewConst`. -/
lemma corkscrewConst_def (Λ₀ : ℝ) : corkscrewConst Λ₀ = (2 * (1 + Λ₀))⁻¹ := rfl

/-- Strict positivity of `corkscrewConst Λ₀` for $\Lambda_0 > 0$. -/
lemma corkscrewConst_pos {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) : 0 < corkscrewConst Λ₀ := by
  rw [corkscrewConst_def]; positivity

/-- Upper bound `corkscrewConst Λ₀ ≤ 1 / 2` for $\Lambda_0 > 0$. -/
lemma corkscrewConst_le_half {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) : corkscrewConst Λ₀ ≤ 1 / 2 := by
  rw [corkscrewConst_def, one_div]; exact inv_anti₀ two_pos (by linarith)

/-- Uniform $C^{1,\eta}$ open set predicate in $\mathbb{R}^d$ with Hölder exponent
$\eta \in (0, 1]$, localization radius $r_0 > 0$, and $C^{1,\eta}$ bound $\Lambda_0 > 0$: near
every boundary point $Q \in \partial D$, $D \cap B(Q, r_0)$ is the strict epigraph of a global
$C^{1,\eta}$ function $\varphi$ constant along a unit normal $n$ with $\varphi(0) = 0$,
$D\varphi(0) = 0$, $\|D\varphi\| \le \Lambda_0$, and $[D\varphi]_{C^{0,\eta}} \le \Lambda_0$. -/
def IsC1HolderOpenSet {d : ℕ} (η r₀ Λ₀ : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < η ∧ η ≤ 1 ∧ 0 < r₀ ∧ 0 < Λ₀ ∧ IsOpen D ∧
    ∀ Q ∈ frontier D,
      ∃ (n : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
        ‖n‖ = 1 ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧ fderiv ℝ φ 0 = 0 ∧
        (∀ v (t : ℝ), φ (v + t • n) = φ v) ∧
        (∀ u, ‖fderiv ℝ φ u‖ ≤ Λ₀) ∧
        (∀ u v, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ Λ₀ * ‖u - v‖ ^ η) ∧
        (∀ x ∈ Metric.ball Q r₀, x ∈ D ↔ φ (x - Q) < ⟪x - Q, n⟫)

/-- Definitional characterization of `IsC1HolderOpenSet`. -/
@[simp, grind =]
lemma isC1HolderOpenSet_iff {d : ℕ} (η r₀ Λ₀ : ℝ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsC1HolderOpenSet η r₀ Λ₀ D ↔
      0 < η ∧ η ≤ 1 ∧ 0 < r₀ ∧ 0 < Λ₀ ∧ IsOpen D ∧
        ∀ Q ∈ frontier D,
          ∃ (n : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
            ‖n‖ = 1 ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧ fderiv ℝ φ 0 = 0 ∧
            (∀ v (t : ℝ), φ (v + t • n) = φ v) ∧
            (∀ u, ‖fderiv ℝ φ u‖ ≤ Λ₀) ∧
            (∀ u v, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ Λ₀ * ‖u - v‖ ^ η) ∧
            (∀ x ∈ Metric.ball Q r₀, x ∈ D ↔ φ (x - Q) < ⟪x - Q, n⟫) := Iff.rfl

section IsC1HolderAccessors

variable {d : ℕ} {η r₀ Λ₀ : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The Hölder exponent $\eta$ of a $C^{1,\eta}$ open set is positive. -/
lemma IsC1HolderOpenSet.eta_pos (hD : IsC1HolderOpenSet η r₀ Λ₀ D) : 0 < η := hD.1

/-- The Hölder exponent $\eta$ of a $C^{1,\eta}$ open set is at most $1$. -/
lemma IsC1HolderOpenSet.eta_le_one (hD : IsC1HolderOpenSet η r₀ Λ₀ D) : η ≤ 1 := hD.2.1

/-- The localization radius $r_0$ of a $C^{1,\eta}$ open set is positive. -/
lemma IsC1HolderOpenSet.r0_pos (hD : IsC1HolderOpenSet η r₀ Λ₀ D) : 0 < r₀ := hD.2.2.1

/-- The $C^{1,\eta}$ bound $\Lambda_0$ of a $C^{1,\eta}$ open set is positive. -/
lemma IsC1HolderOpenSet.lambda_pos (hD : IsC1HolderOpenSet η r₀ Λ₀ D) : 0 < Λ₀ := hD.2.2.2.1

/-- Every $C^{1,\eta}$ open set is open. -/
lemma IsC1HolderOpenSet.isOpen (hD : IsC1HolderOpenSet η r₀ Λ₀ D) : IsOpen D := hD.2.2.2.2.1

/-- Radius monotonicity for `ProbabilityTheory.IsC1HolderOpenSet`: shrinking $r_0$ to
$0 < r_1 \le r_0$ preserves $C^{1,\eta}$ regularity. -/
theorem IsC1HolderOpenSet.mono_r0 {r₁ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₀)
    (hD : IsC1HolderOpenSet η r₀ Λ₀ D) : IsC1HolderOpenSet η r₁ Λ₀ D := by
  refine ⟨hD.eta_pos, hD.eta_le_one, hr₁, hD.lambda_pos, hD.isOpen, fun Q hQ ↦ ?_⟩
  obtain ⟨n, φ, hn, h0, hdiff, hfd0, hinv, hbd, hhol, hchart⟩ := hD.2.2.2.2.2 Q hQ
  exact ⟨n, φ, hn, h0, hdiff, hfd0, hinv, hbd, hhol,
    fun x hx ↦ hchart x (Metric.ball_subset_ball hle hx)⟩

/-- Constant monotonicity for `ProbabilityTheory.IsC1HolderOpenSet`: enlarging $\Lambda_0$ to
$\Lambda_1 \ge \Lambda_0$ preserves $C^{1,\eta}$ regularity. -/
theorem IsC1HolderOpenSet.mono_lambda {Λ₁ : ℝ} (hle : Λ₀ ≤ Λ₁)
    (hD : IsC1HolderOpenSet η r₀ Λ₀ D) : IsC1HolderOpenSet η r₀ Λ₁ D := by
  refine ⟨hD.eta_pos, hD.eta_le_one, hD.r0_pos, hD.lambda_pos.trans_le hle, hD.isOpen,
    fun Q hQ ↦ ?_⟩
  obtain ⟨n, φ, hn, h0, hdiff, hfd0, hinv, hbd, hhol, hchart⟩ := hD.2.2.2.2.2 Q hQ
  exact ⟨n, φ, hn, h0, hdiff, hfd0, hinv, fun u ↦ (hbd u).trans hle,
    fun u v ↦ (hhol u v).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _)), hchart⟩

end IsC1HolderAccessors

private lemma connectedComponentIn_eq_of_mem_ball_frontier {d : ℕ} {η r₀ Λ₀ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D)
    {Q x y : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier D) (hxD : x ∈ D) (hyD : y ∈ D)
    (hxB : x ∈ Metric.ball Q (corkscrewConst Λ₀ * r₀))
    (hyB : y ∈ Metric.ball Q (corkscrewConst Λ₀ * r₀)) :
    _root_.connectedComponentIn D x = _root_.connectedComponentIn D y := by
  obtain ⟨n, φ, hn, hφ0, hdiff, _, hinv, hbd, _, hchart⟩ := hD.2.2.2.2.2 Q hQ
  have hΛ₀ := hD.lambda_pos; have hr₀ := hD.r0_pos
  let δ : ℝ := corkscrewConst Λ₀ * r₀
  have hδ_lt_half : δ < r₀ / 2 := by
    have hlt : corkscrewConst Λ₀ < 1 / 2 := by
      rw [corkscrewConst_def, one_div]; exact inv_strictAnti₀ two_pos (by linarith)
    nlinarith
  have hprod : (1 + Λ₀) * δ = r₀ / 2 := by
    have hne : (1 + Λ₀) ≠ 0 := by linarith
    simp only [δ, corkscrewConst_def]; field_simp
  have hlip : ∀ w : EuclideanSpace ℝ (Fin d), |φ w| ≤ Λ₀ * ‖w‖ := fun w ↦ by
    simpa only [hφ0, sub_zero, Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun u _ ↦ hdiff u) (fun u _ ↦ hbd u) (mem_univ 0) (mem_univ w)
  have hlift : ∀ z ∈ D, z ∈ Metric.ball Q δ →
      _root_.connectedComponentIn D z = _root_.connectedComponentIn D (z + (r₀ / 2) • n) := by
    intro z hzD hzB
    have hz_norm : ‖z - Q‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hzB
    have hz_epi : φ (z - Q) < ⟪z - Q, n⟫ :=
      (hchart z (Metric.ball_subset_ball (by linarith) hzB)).mp hzD
    let seg : Set (EuclideanSpace ℝ (Fin d)) := (fun s : ℝ ↦ z + s • n) '' Icc 0 (r₀ / 2)
    have hseg_sub : seg ⊆ D := by
      rintro _ ⟨s, ⟨hs0, hsh⟩, rfl⟩
      have hsplit : z + s • n - Q = (z - Q) + s • n := by abel
      have hball_s : z + s • n ∈ Metric.ball Q r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, hsplit]
        have hsn : ‖s • n‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs0, hn, mul_one]
        linarith [norm_add_le (z - Q) (s • n)]
      rw [hchart (z + s • n) hball_s, hsplit, hinv (z - Q) s, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one, RCLike.conj_to_real]; linarith
    have hseg_pre : IsPreconnected seg := isPreconnected_Icc.image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact connectedComponentIn_eq (hseg_pre.subset_connectedComponentIn
      (⟨0, ⟨le_rfl, by positivity⟩, by simp⟩ : z ∈ seg) hseg_sub
      (⟨r₀ / 2, ⟨by positivity, le_rfl⟩, rfl⟩ : z + (r₀ / 2) • n ∈ seg))
  let x' := x + (r₀ / 2) • n; let y' := y + (r₀ / 2) • n
  let topSeg : Set (EuclideanSpace ℝ (Fin d)) := (fun t : ℝ ↦ (1 - t) • x' + t • y') '' Icc 0 1
  have htop_sub : topSeg ⊆ D := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    let w : EuclideanSpace ℝ (Fin d) := (1 - t) • (x - Q) + t • (y - Q)
    have hx_norm : ‖x - Q‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hxB
    have hy_norm : ‖y - Q‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hyB
    have hw_norm : ‖w‖ < δ := by
      have h1 : ‖w‖ ≤ ‖(1 - t) • (x - Q)‖ + ‖t • (y - Q)‖ := norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0] at h1
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at h1; linarith
      · linarith [mul_le_mul_of_nonneg_left hx_norm.le (sub_nonneg.mpr ht1),
          mul_lt_mul_of_pos_left hy_norm ht0']
    have hdiff_eq : (1 - t) • x' + t • y' - Q = w + (r₀ / 2) • n := by simp only [x', y', w]; module
    have hball_t : (1 - t) • x' + t • y' ∈ Metric.ball Q r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, hdiff_eq]
      have hhn : ‖(r₀ / 2) • n‖ = r₀ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hn, mul_one]
      linarith [norm_add_le w ((r₀ / 2) • n)]
    rw [hchart _ hball_t, hdiff_eq, hinv w (r₀ / 2), inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, RCLike.conj_to_real]
    have hφ_le : φ w ≤ Λ₀ * ‖w‖ := (le_abs_self _).trans (hlip w)
    have hcs : -‖w‖ ≤ ⟪w, n⟫ := by
      have habs : |⟪w, n⟫| ≤ ‖w‖ := by simpa only [hn, mul_one] using abs_real_inner_le_norm w n
      linarith [(abs_le.mp habs).1]
    have hstrict : (1 + Λ₀) * ‖w‖ < r₀ / 2 :=
      (mul_lt_mul_of_pos_left hw_norm (by linarith)).trans_eq hprod
    linarith
  have htop_pre : IsPreconnected topSeg := isPreconnected_Icc.image _
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have htop_eq : _root_.connectedComponentIn D x' = _root_.connectedComponentIn D y' :=
    connectedComponentIn_eq (htop_pre.subset_connectedComponentIn
      (⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ : x' ∈ topSeg) htop_sub
      (⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩ : y' ∈ topSeg))
  exact (hlift x hxD hxB).trans (htop_eq.trans (hlift y hyD hyB).symm)

/-- Distinct connected components of a $C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$ are
uniformly separated by at least $\mathrm{corkscrewConst}(\Lambda_0)\,r_0$. -/
theorem IsC1HolderOpenSet.le_dist_of_connectedComponentIn_ne {d : ℕ} {η r₀ Λ₀ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hy : y ∈ D)
    (hne : _root_.connectedComponentIn D x ≠ _root_.connectedComponentIn D y) :
    corkscrewConst Λ₀ * r₀ ≤ ‖x - y‖ := by
  by_contra hlt; push Not at hlt
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ D}
  have hS_ne : S.Nonempty := by
    by_contra hS_empty; rw [not_nonempty_iff_eq_empty] at hS_empty
    have hsub : γ '' Icc 0 1 ⊆ D := by
      rintro _ ⟨t, ht, rfl⟩; by_contra hnotD
      have hmem : t ∈ S := ⟨ht, hnotD⟩; rw [hS_empty] at hmem; exact hmem
    have hpre : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ_cont.continuousOn
    exact hne (connectedComponentIn_eq (hpre.subset_connectedComponentIn
      (⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩ : x ∈ γ '' Icc 0 1) hsub
      (⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩ : y ∈ γ '' Icc 0 1)))
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S :=
    (isClosed_Icc.inter (hD.isOpen.isClosed_compl.preimage hγ_cont)).csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦
    ht₀_mem.2 (by simpa [γ, ← h0] using hx)
  let Q : EuclideanSpace ℝ (Fin d) := γ t₀
  have hQ_front : Q ∈ frontier D := by
    refine ⟨?_, by rw [hD.isOpen.interior_eq]; exact ht₀_mem.2⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n ↦ γ (t₀ * (1 - ((n : ℝ) + 2)⁻¹)), fun n ↦ ?_, ?_⟩
    · have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      have hinv_lt1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hlt_t₀ : t₀ * (1 - ((n : ℝ) + 2)⁻¹) < t₀ := by nlinarith
      by_contra hnotD
      exact (not_le_of_gt hlt_t₀)
        (csInf_le hS_bdd ⟨⟨by nlinarith, hlt_t₀.le.trans ht₀_mem.1.2⟩, hnotD⟩)
    · have htend : Tendsto (fun n : ℕ ↦ t₀ * (1 - ((n : ℝ) + 2)⁻¹)) atTop (𝓝 (t₀ * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      rw [sub_zero, mul_one] at htend; exact (hγ_cont.tendsto t₀).comp htend
  have hxQ : x ∈ Metric.ball Q (corkscrewConst Λ₀ * r₀) := by
    rw [Metric.mem_ball, dist_eq_norm, show x - Q = (-t₀) • (y - x) by simp only [Q, γ]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht₀_pos, norm_sub_rev]
    nlinarith [ht₀_mem.1.2, norm_nonneg (x - y)]
  have hyQ : y ∈ Metric.ball Q (corkscrewConst Λ₀ * r₀) := by
    rw [Metric.mem_ball, dist_eq_norm, show y - Q = (1 - t₀) • (y - x) by simp only [Q, γ]; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₀_mem.1.2), norm_sub_rev]
    nlinarith [ht₀_pos, norm_nonneg (x - y)]
  exact hne (connectedComponentIn_eq_of_mem_ball_frontier hD hQ_front hx hy hxQ hyQ)

/-- Every connected component of a $C^{1,\eta}$ open set $D \subseteq \mathbb{R}^d$ with parameters
$(\eta, r_0, \Lambda_0)$ is itself a $C^{1,\eta}$ open set with parameters
$(\eta, \mathrm{corkscrewConst}(\Lambda_0)\,r_0, \Lambda_0)$. -/
theorem IsC1HolderOpenSet.connectedComponentIn {d : ℕ} {η r₀ Λ₀ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsC1HolderOpenSet η r₀ Λ₀ D)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsC1HolderOpenSet η (corkscrewConst Λ₀ * r₀) Λ₀ (_root_.connectedComponentIn D x₀) := by
  let U := _root_.connectedComponentIn D x₀
  have hU_open : IsOpen U := hD.isOpen.connectedComponentIn
  let r₁ : ℝ := corkscrewConst Λ₀ * r₀
  have hr₁_pos : 0 < r₁ := mul_pos (corkscrewConst_pos hD.lambda_pos) hD.r0_pos
  have hr₁_le : r₁ ≤ r₀ := by nlinarith [corkscrewConst_le_half hD.lambda_pos, hD.r0_pos]
  refine ⟨hD.eta_pos, hD.eta_le_one, hr₁_pos, hD.lambda_pos, hU_open, fun Q hQ ↦ ?_⟩
  have hQ_frontD : Q ∈ frontier D := by
    refine ⟨closure_mono (connectedComponentIn_subset D x₀) hQ.1, ?_⟩
    rw [hD.isOpen.interior_eq]; intro hQD
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen Q hQD
    obtain ⟨z, hzU, hz_ball⟩ := Metric.mem_closure_iff.mp hQ.1 ε hε
    have hQ_memU : Q ∈ _root_.connectedComponentIn D x₀ := by
      rw [connectedComponentIn_eq hzU]
      exact (convex_ball Q ε).isPreconnected.subset_connectedComponentIn
        (by simpa only [Metric.mem_ball, dist_comm] using hz_ball) hball (Metric.mem_ball_self hε)
    exact hQ.2 (by rwa [hU_open.interior_eq])
  obtain ⟨n, φ, hn, hφ0, hdiff, hfd0, hinv, hbd, hhol, hchart⟩ := hD.2.2.2.2.2 Q hQ_frontD
  refine ⟨n, φ, hn, hφ0, hdiff, hfd0, hinv, hbd, hhol, fun x hxB ↦ ?_⟩
  rw [← hchart x (Metric.ball_subset_ball hr₁_le hxB)]
  refine ⟨fun hxU ↦ connectedComponentIn_subset D x₀ hxU, fun hxD ↦ ?_⟩
  obtain ⟨y, hyU, hy_dist⟩ := Metric.mem_closure_iff.mp hQ.1 r₁ hr₁_pos
  have hxy_comp := connectedComponentIn_eq_of_mem_ball_frontier hD hQ_frontD hxD
    (connectedComponentIn_subset D x₀ hyU) hxB
    (by simpa only [Metric.mem_ball, dist_comm] using hy_dist)
  have hmem : x ∈ _root_.connectedComponentIn D x := mem_connectedComponentIn hxD
  rwa [hxy_comp, ← connectedComponentIn_eq hyU] at hmem

private noncomputable def unitBallChartProfile (s : ℝ) : ℝ :=
  if s ≤ 3 / 4 then 1 - Real.sqrt (1 - s)
  else if s ≤ 5 / 4 then 1 / 2 + (s - 3 / 4) - (s - 3 / 4) ^ 2 else 3 / 4

private lemma unitBallChartProfile_apply (s : ℝ) :
    unitBallChartProfile s =
      if s ≤ 3 / 4 then 1 - Real.sqrt (1 - s)
      else if s ≤ 5 / 4 then 1 / 2 + (s - 3 / 4) - (s - 3 / 4) ^ 2 else 3 / 4 := rfl

private noncomputable def unitBallChartProfileDeriv (s : ℝ) : ℝ :=
  if s ≤ 3 / 4 then (2 * Real.sqrt (1 - s))⁻¹ else if s ≤ 5 / 4 then 5 / 2 - 2 * s else 0

private lemma unitBallChartProfileDeriv_apply (s : ℝ) :
    unitBallChartProfileDeriv s =
      if s ≤ 3 / 4 then (2 * Real.sqrt (1 - s))⁻¹
      else if s ≤ 5 / 4 then 5 / 2 - 2 * s else 0 := rfl

private lemma sqrt_one_sub_three_quarters : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
  rw [show (1 : ℝ) - 3 / 4 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma unitBallChartProfile_mid {s : ℝ} (h1 : 3 / 4 ≤ s) (h2 : s ≤ 5 / 4) :
    unitBallChartProfile s = 1 / 2 + (s - 3 / 4) - (s - 3 / 4) ^ 2 := by
  rw [unitBallChartProfile_apply]; split_ifs with hs1
  · rcases le_antisymm hs1 h1 with rfl; rw [sqrt_one_sub_three_quarters]; norm_num
  · rfl

private lemma unitBallChartProfile_right {s : ℝ} (h : 5 / 4 ≤ s) :
    unitBallChartProfile s = 3 / 4 := by
  rw [unitBallChartProfile_apply]; split_ifs with h1 h2
  · linarith
  · rcases le_antisymm h2 h with rfl; norm_num
  · rfl

private lemma unitBallChartProfileDeriv_mid {s : ℝ} (h1 : 3 / 4 ≤ s) (h2 : s ≤ 5 / 4) :
    unitBallChartProfileDeriv s = 5 / 2 - 2 * s := by
  rw [unitBallChartProfileDeriv_apply]; split_ifs with hs1
  · rcases le_antisymm hs1 h1 with rfl; rw [sqrt_one_sub_three_quarters]; norm_num
  · rfl

private lemma unitBallChartProfileDeriv_right {s : ℝ} (h : 5 / 4 ≤ s) :
    unitBallChartProfileDeriv s = 0 := by
  rw [unitBallChartProfileDeriv_apply]; split_ifs with h1 h2 <;> [linarith; linarith; rfl]

private lemma hasDerivAt_unitBallChartProfile (s : ℝ) :
    HasDerivAt unitBallChartProfile (unitBallChartProfileDeriv s) s := by
  have hleft : ∀ t ≤ (3 / 4 : ℝ),
      HasDerivAt (fun r : ℝ ↦ 1 - Real.sqrt (1 - r)) ((2 * Real.sqrt (1 - t))⁻¹) t := fun t ht ↦ by
    convert (((hasDerivAt_id' t).const_sub 1).sqrt (by linarith : (1 - t) ≠ 0)).const_sub 1 using 1
    field_simp
  have hmid : ∀ t : ℝ,
      HasDerivAt (fun r : ℝ ↦ 1 / 2 + (r - 3 / 4) - (r - 3 / 4) ^ 2) (5 / 2 - 2 * t) t := fun t ↦ by
    have hlin := (hasDerivAt_id' t).sub_const (3 / 4 : ℝ)
    convert (hlin.const_add (1 / 2 : ℝ)).sub (hlin.pow 2) using 1; ring
  rcases lt_trichotomy s (3 / 4) with hs1 | rfl | hs1
  · simpa [unitBallChartProfileDeriv, hs1.le] using (hleft s hs1.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hs1) fun r hr ↦ by simp [unitBallChartProfile, hr.le])
  · rw [unitBallChartProfileDeriv_mid le_rfl (by norm_num)]
    have hIic : HasDerivWithinAt unitBallChartProfile (5 / 2 - 2 * (3 / 4))
        (Iic (3 / 4)) (3 / 4) := by
      have h1 := (hleft (3 / 4) le_rfl).hasDerivWithinAt (s := Iic (3 / 4))
      rw [sqrt_one_sub_three_quarters,
        show (2 * (1 / 2 : ℝ))⁻¹ = 5 / 2 - 2 * (3 / 4) by norm_num] at h1
      exact h1.congr (fun r hr ↦ by simp [unitBallChartProfile, mem_Iic.mp hr])
        (by simp [unitBallChartProfile])
    have hIci : HasDerivWithinAt unitBallChartProfile (5 / 2 - 2 * (3 / 4)) (Ici (3 / 4)) (3 / 4) :=
      ((hmid (3 / 4)).hasDerivWithinAt (s := Ici (3 / 4))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ico_mem_nhdsGE (by norm_num : (3 / 4 : ℝ) < 5 / 4))
          fun r hr ↦ unitBallChartProfile_mid hr.1 hr.2.le)
        (unitBallChartProfile_mid le_rfl (by norm_num))
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hIic.union hIci
  · rcases lt_trichotomy s (5 / 4) with hs2 | rfl | hs2
    · rw [unitBallChartProfileDeriv_mid hs1.le hs2.le]
      exact (hmid s).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs1 hs2)
        fun r hr ↦ unitBallChartProfile_mid hr.1.le hr.2.le)
    · rw [unitBallChartProfileDeriv_right le_rfl]
      have hIic : HasDerivWithinAt unitBallChartProfile 0 (Iic (5 / 4)) (5 / 4) := by
        have h1 := (hmid (5 / 4)).hasDerivWithinAt (s := Iic (5 / 4))
        rw [show (5 / 2 : ℝ) - 2 * (5 / 4) = 0 by norm_num] at h1
        exact h1.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioc_mem_nhdsLE (by norm_num : (3 / 4 : ℝ) < 5 / 4))
            fun r hr ↦ unitBallChartProfile_mid hr.1.le hr.2)
          (unitBallChartProfile_mid (by norm_num) le_rfl)
      have hIci : HasDerivWithinAt unitBallChartProfile 0 (Ici (5 / 4)) (5 / 4) :=
        (hasDerivWithinAt_const (5 / 4) (Ici (5 / 4)) (3 / 4 : ℝ)).congr
          (fun r hr ↦ unitBallChartProfile_right (mem_Ici.mp hr))
          (unitBallChartProfile_right le_rfl)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hIic.union hIci
    · rw [unitBallChartProfileDeriv_right hs2.le]
      exact (hasDerivAt_const s (3 / 4 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hs2)
          fun r hr ↦ unitBallChartProfile_right (le_of_lt hr))

private lemma unitBallChartProfileDeriv_bounds (s : ℝ) :
    0 ≤ unitBallChartProfileDeriv s ∧ unitBallChartProfileDeriv s ≤ 1 := by
  rw [unitBallChartProfileDeriv_apply]; split_ifs with h1 h2
  · have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - s) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  · constructor <;> linarith
  · norm_num

private lemma abs_unitBallChartProfileDeriv_sub_le (s t : ℝ) :
    |unitBallChartProfileDeriv s - unitBallChartProfileDeriv t| ≤ 2 * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]; exact this t s (le_of_not_ge hst)
  have hleft_lip : ∀ a b : ℝ, a ≤ b → b ≤ 3 / 4 →
      |unitBallChartProfileDeriv a - unitBallChartProfileDeriv b| ≤ 2 * (b - a) := by
    intro a b hab hb; simp only [unitBallChartProfileDeriv, hab.trans hb, hb, ↓reduceIte]
    set u := Real.sqrt (1 - a); set v := Real.sqrt (1 - b)
    have hv_ge : (1 / 2 : ℝ) ≤ v :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hu_ge : v ≤ u := Real.sqrt_le_sqrt (by linarith)
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := by linarith
    have huv : u - v = (b - a) / (u + v) := by
      rw [eq_div_iff (by linarith : u + v ≠ 0)]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - a), Real.sq_sqrt (by linarith : 0 ≤ 1 - b)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))),
      show (2 * v)⁻¹ - (2 * u)⁻¹ = (u - v) / (2 * u * v) by field_simp, huv, div_div,
      div_le_iff₀ (by positivity)]
    have : (1 / 4 : ℝ) ≤ u * v := by nlinarith
    have : (1 / 2 : ℝ) ≤ (u + v) * (2 * u * v) := by nlinarith
    nlinarith
  have hmid_lip : ∀ a b : ℝ, 3 / 4 ≤ a → a ≤ b → b ≤ 5 / 4 →
      |unitBallChartProfileDeriv a - unitBallChartProfileDeriv b| ≤ 2 * (b - a) := by
    intro a b ha hab hb
    rw [unitBallChartProfileDeriv_mid ha (hab.trans hb),
      unitBallChartProfileDeriv_mid (ha.trans hab) hb,
      show 5 / 2 - 2 * a - (5 / 2 - 2 * b) = 2 * (b - a) by ring, abs_of_nonneg (by linarith)]
  rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  by_cases hs1 : s ≤ 3 / 4
  · by_cases ht1 : t ≤ 3 / 4
    · exact hleft_lip s t hst ht1
    · push Not at ht1; by_cases ht2 : t ≤ 5 / 4
      · exact (abs_sub_le _ (unitBallChartProfileDeriv (3 / 4)) _).trans
          (by linarith [hleft_lip s (3 / 4) hs1 le_rfl, hmid_lip (3 / 4) t le_rfl ht1.le ht2])
      · push Not at ht2
        rw [unitBallChartProfileDeriv_right ht2.le, ← unitBallChartProfileDeriv_right le_rfl]
        exact (abs_sub_le _ (unitBallChartProfileDeriv (3 / 4)) _).trans
          (by linarith [hleft_lip s (3 / 4) hs1 le_rfl,
            hmid_lip (3 / 4) (5 / 4) le_rfl (by norm_num) le_rfl])
  · push Not at hs1; by_cases hs2 : s ≤ 5 / 4
    · by_cases ht2 : t ≤ 5 / 4
      · exact hmid_lip s t hs1.le hst ht2
      · push Not at ht2
        rw [unitBallChartProfileDeriv_right ht2.le, ← unitBallChartProfileDeriv_right le_rfl]
        exact (hmid_lip s (5 / 4) hs1.le hs2 le_rfl).trans (by linarith)
    · push Not at hs2
      rw [unitBallChartProfileDeriv_right hs2.le,
        unitBallChartProfileDeriv_right (hs2.le.trans hst), sub_self, abs_zero]; linarith

private lemma unitBallChart_vec_lip {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP_le : ∀ v, ‖P v‖ ≤ ‖v‖) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖unitBallChartProfileDeriv (‖P u‖ ^ 2) • P u -
      unitBallChartProfileDeriv (‖P v‖ ^ 2) • P v‖ ≤ 21 * ‖u - v‖ := by
  wlog hle : ‖P u‖ ≤ ‖P v‖ generalizing u v
  · rw [norm_sub_rev, norm_sub_rev u v]; exact this v u (le_of_not_ge hle)
  have hPsub : ‖P u - P v‖ ≤ ‖u - v‖ := by rw [← map_sub]; exact hP_le (u - v)
  have ⟨hdu0, hdu1⟩ := unitBallChartProfileDeriv_bounds (‖P u‖ ^ 2)
  have ⟨hdv0, hdv1⟩ := unitBallChartProfileDeriv_bounds (‖P v‖ ^ 2)
  by_cases hu_big : 5 / 4 ≤ ‖P u‖ ^ 2
  · rw [unitBallChartProfileDeriv_right hu_big,
      unitBallChartProfileDeriv_right (hu_big.trans (by nlinarith [norm_nonneg (P u)]))]
    simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 21) (norm_nonneg _)]
  · push Not at hu_big; have hu_le2 : ‖P u‖ ≤ 2 := by nlinarith [norm_nonneg (P u)]
    by_cases hv_le3 : ‖P v‖ ≤ 3
    · have hsplit : unitBallChartProfileDeriv (‖P u‖ ^ 2) • P u -
          unitBallChartProfileDeriv (‖P v‖ ^ 2) • P v =
          (unitBallChartProfileDeriv (‖P u‖ ^ 2) - unitBallChartProfileDeriv (‖P v‖ ^ 2)) • P u +
          unitBallChartProfileDeriv (‖P v‖ ^ 2) • (P u - P v) := by rw [sub_smul, smul_sub]; abel
      have hsq_diff : |‖P u‖ ^ 2 - ‖P v‖ ^ 2| ≤ 5 * ‖P u - P v‖ := by
        rw [show ‖P u‖ ^ 2 - ‖P v‖ ^ 2 = (‖P u‖ - ‖P v‖) * (‖P u‖ + ‖P v‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        linarith [mul_le_mul (abs_norm_sub_norm_le (P u) (P v)) (by linarith : ‖P u‖ + ‖P v‖ ≤ 5)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]
      have hg := abs_unitBallChartProfileDeriv_sub_le (‖P u‖ ^ 2) (‖P v‖ ^ 2)
      have htri := norm_add_le
        ((unitBallChartProfileDeriv (‖P u‖ ^ 2) - unitBallChartProfileDeriv (‖P v‖ ^ 2)) • P u)
        (unitBallChartProfileDeriv (‖P v‖ ^ 2) • (P u - P v))
      rw [← hsplit, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hdv0] at htri
      nlinarith [norm_nonneg (P u), norm_nonneg (P u - P v)]
    · push Not at hv_le3
      rw [unitBallChartProfileDeriv_right (by nlinarith : 5 / 4 ≤ ‖P v‖ ^ 2), zero_smul, sub_zero,
        norm_smul, Real.norm_of_nonneg hdu0]
      have hsep : 1 ≤ ‖u - v‖ := by
        have h1 := norm_sub_norm_le (P v) (P u); rw [norm_sub_rev] at h1; linarith
      nlinarith [norm_nonneg (P u)]

private lemma norm_sub_eq_of_mem_frontier_ball {F : Type*} [NormedAddCommGroup F] {x₀ Q : F}
    {r : ℝ} (hQ : Q ∈ frontier (Metric.ball x₀ r)) : ‖Q - x₀‖ = r := by
  have hQr : ‖Q - x₀‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      Metric.closure_ball_subset_closedBall hQ.1
  refine le_antisymm hQr (by_contra fun hlt ↦ hQ.2 ?_)
  have hmem : Q ∈ Metric.ball x₀ r := by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.mp hlt
  exact (Metric.isOpen_ball (x := x₀) (ε := r)).interior_eq.symm ▸ hmem

/-- The open unit ball $B(0, 1) \subseteq \mathbb{R}^d$ is a uniform $C^{1,\eta}$ open set with
radius $r_0 = 1 / 2$ and a dimension- and $\eta$-independent constant $\Lambda_0 > 0$ for every
$\eta \in (0, 1]$. -/
theorem exists_isC1HolderOpenSet_unitBall (d : ℕ) :
    ∃ Λ₀ > 0, ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      IsC1HolderOpenSet η (1 / 2) Λ₀ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine ⟨42, by norm_num, fun η hη ↦ ⟨hη.1, hη.2, by norm_num, by norm_num,
    Metric.isOpen_ball, fun Q hQ ↦ ?_⟩⟩
  have hQ_norm : ‖Q‖ = 1 := by simpa only [sub_zero] using norm_sub_eq_of_mem_frontier_ball hQ
  let n : EuclideanSpace ℝ (Fin d) := -Q
  have hn : ‖n‖ = 1 := by simp [n, hQ_norm]
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ _ - (innerSL ℝ n).smulRight n
  have hP_apply : ∀ v, P v = v - ⟪v, n⟫ • n := fun v ↦ by simp [P, real_inner_comm]
  have hP_orth : ∀ v, ⟪P v, n⟫ = 0 := fun v ↦ by
    rw [hP_apply, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one, RCLike.conj_to_real, sub_self]
  have hP_norm_sq : ∀ v, ‖P v‖ ^ 2 + ⟪v, n⟫ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    conv_rhs => rw [show v = P v + ⟪v, n⟫ • n by rw [hP_apply]; abel]
    rw [norm_add_sq_real, inner_smul_right, hP_orth v, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
  have hP_norm_le : ∀ v, ‖P v‖ ≤ ‖v‖ := fun v ↦ by
    nlinarith [hP_norm_sq v, sq_nonneg ⟪v, n⟫, norm_nonneg (P v), norm_nonneg v]
  have hP_inv : ∀ v (t : ℝ), P (v + t • n) = P v := fun v t ↦ by
    rw [hP_apply, hP_apply, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, RCLike.conj_to_real, add_smul]; abel
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ‖P u‖ ^ 2
  have hq_fderiv : ∀ u, HasFDerivAt q ((2 : ℝ) • innerSL ℝ (P u)) u := fun u ↦ by
    convert (P.hasFDerivAt (x := u)).norm_sq using 1; ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
    rw [hP_apply v, inner_sub_right, inner_smul_right, hP_orth u, mul_zero, sub_zero,
      two_smul, two_mul]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := unitBallChartProfile ∘ q
  have hφ_fderiv : ∀ u,
      HasFDerivAt φ ((2 * unitBallChartProfileDeriv (q u)) • innerSL ℝ (P u)) u := fun u ↦ by
    have h := (hasDerivAt_unitBallChartProfile (q u)).comp_hasFDerivAt u (hq_fderiv u)
    rwa [← mul_smul, mul_comm] at h
  have hφ_fd : ∀ u, fderiv ℝ φ u = (2 * unitBallChartProfileDeriv (q u)) • innerSL ℝ (P u) :=
    fun u ↦ (hφ_fderiv u).fderiv
  have hfd_le4 : ∀ u, ‖fderiv ℝ φ u‖ ≤ 4 := fun u ↦ by
    have ⟨hgd0, hgd1⟩ := unitBallChartProfileDeriv_bounds (q u)
    rw [hφ_fd u, norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
    by_cases hbig : 5 / 4 ≤ q u
    · rw [unitBallChartProfileDeriv_right hbig]; norm_num
    · push Not at hbig
      have : ‖P u‖ ≤ 2 := by nlinarith [norm_nonneg (P u)]
      nlinarith [norm_nonneg (P u)]
  have hfd_lip : ∀ u v, ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ 42 * ‖u - v‖ := fun u v ↦ by
    rw [hφ_fd u, hφ_fd v]
    have heq_lin : (2 * unitBallChartProfileDeriv (q u)) • innerSL ℝ (P u) -
        (2 * unitBallChartProfileDeriv (q v)) • innerSL ℝ (P v) =
        (2 : ℝ) • innerSL ℝ (unitBallChartProfileDeriv (q u) • P u -
          unitBallChartProfileDeriv (q v) • P v) := by
      ext w
      simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul]; ring
    rw [heq_lin, norm_smul, Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
    linarith [unitBallChart_vec_lip P hP_norm_le u v]
  refine ⟨n, φ, hn, by simp [φ, q, unitBallChartProfile]; norm_num,
    fun u ↦ (hφ_fderiv u).differentiableAt, by rw [hφ_fd 0]; simp,
    fun v t ↦ by simp only [φ, q, Function.comp_apply, hP_inv],
    fun u ↦ (hfd_le4 u).trans (by norm_num), fun u v ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases h1 : ‖u - v‖ ≤ 1
    · have hrpow : ‖u - v‖ ≤ ‖u - v‖ ^ η := by
        rcases eq_or_lt_of_le (norm_nonneg (u - v)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hη.1.ne']
        · exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hpos h1 hη.2)
      exact (hfd_lip u v).trans (mul_le_mul_of_nonneg_left hrpow (by norm_num))
    · push Not at h1
      have : 1 ≤ ‖u - v‖ ^ η := Real.one_le_rpow h1.le hη.1.le
      have : ‖fderiv ℝ φ u - fderiv ℝ φ v‖ ≤ 8 :=
        (norm_sub_le _ _).trans (by linarith [hfd_le4 u, hfd_le4 v])
      nlinarith
  · let v : EuclideanSpace ℝ (Fin d) := x - Q
    have hv_lt : ‖v‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hq_lt : q v < 1 / 4 := by
      have := hP_norm_le v; simp only [q]; nlinarith [norm_nonneg (P v), norm_nonneg v]
    have hφv : φ v = 1 - Real.sqrt (1 - q v) := by
      simp [φ, unitBallChartProfile, show q v ≤ 3 / 4 by linarith]
    have hx_sq : ‖x‖ ^ 2 = q v + (1 - ⟪v, n⟫) ^ 2 := by
      rw [show x = v - n by simp only [v, n]; abel, norm_sub_sq_real, hn, one_pow, ← hP_norm_sq v]
      simp only [q]; ring
    have hvn_abs : |⟪v, n⟫| < 1 / 2 :=
      ((abs_real_inner_le_norm v n).trans_eq (by rw [hn, mul_one])).trans_lt hv_lt
    have h1_sub_pos : 0 < 1 - ⟪v, n⟫ := by linarith [(abs_lt.mp hvn_abs).2]
    rw [Metric.mem_ball, dist_zero_right, hφv]
    refine ⟨fun hx1 ↦ ?_, fun hlt ↦ ?_⟩
    · have hlt_sq : (1 - ⟪v, n⟫) ^ 2 < 1 - q v := by nlinarith [norm_nonneg x]
      have : 1 - ⟪v, n⟫ < Real.sqrt (1 - q v) :=
        (Real.sqrt_sq h1_sub_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq)
      linarith
    · have : (1 - ⟪v, n⟫) ^ 2 < 1 - q v :=
        (by nlinarith [Real.sqrt_nonneg (1 - q v)] :
          (1 - ⟪v, n⟫) ^ 2 < (Real.sqrt (1 - q v)) ^ 2).trans_eq (Real.sq_sqrt (by linarith))
      nlinarith [norm_nonneg x]

/-- Negative non-tautology witness: in dimension $d \ge 1$, the punctured Euclidean space
$\mathbb{R}^d \setminus \{0\}$ fails `ProbabilityTheory.IsC1HolderOpenSet` for all parameters
$(\eta, r_0, \Lambda_0)$. -/
theorem not_isC1HolderOpenSet_compl_singleton {d : ℕ} (hd : 1 ≤ d) (η r₀ Λ₀ : ℝ) :
    ¬ IsC1HolderOpenSet η r₀ Λ₀ (({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
  intro hD
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have h0_front : (0 : EuclideanSpace ℝ (Fin d)) ∈
      frontier (({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
    rw [frontier_compl]; exact ⟨subset_closure (mem_singleton 0), by simp⟩
  obtain ⟨n, φ, hn, hφ0, _, _, hinv, _, _, hchart⟩ := hD.2.2.2.2.2 0 h0_front
  let t : ℝ := r₀ / 2; have ht_pos : 0 < t := half_pos hD.r0_pos
  have htn : ‖(-t) • n‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, hn, mul_one]
  have hx_ball : (-t) • n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, htn]; exact half_lt_self hD.r0_pos
  have hx_mem : (-t) • n ∈ (({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := fun h0 ↦ by
    have := congr_arg Norm.norm (mem_singleton_iff.mp h0); rw [htn, norm_zero] at this; linarith
  have hlt := (hchart ((-t) • n) hx_ball).mp hx_mem
  rw [sub_zero, ← zero_add ((-t) • n), hinv 0 (-t), hφ0, zero_add, inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, RCLike.conj_to_real] at hlt
  linarith

/-- Metric $q_1$-quasiconvexity of a subset $U$ in a pseudometric space $E$: $q_1 \ge 1$ and every
pair of points $x, y \in U$ can be joined by a continuous path $\gamma : [0, 1] \to U$ of total
variation at most $q_1\,\mathrm{dist}(x, y)$. -/
def IsMetricQuasiconvex {E : Type*} [PseudoMetricSpace E] (q₁ : ℝ) (U : Set E) : Prop :=
  1 ≤ q₁ ∧ ∀ x ∈ U, ∀ y ∈ U,
    ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      MapsTo γ (Icc 0 1) U ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (q₁ * dist x y)

/-- Definitional characterization of `IsMetricQuasiconvex`. -/
@[simp, grind =]
lemma isMetricQuasiconvex_iff {E : Type*} [PseudoMetricSpace E] (q₁ : ℝ) (U : Set E) :
    IsMetricQuasiconvex q₁ U ↔
      1 ≤ q₁ ∧ ∀ x ∈ U, ∀ y ∈ U,
        ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
          MapsTo γ (Icc 0 1) U ∧ eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (q₁ * dist x y) :=
  Iff.rfl

/-- Constant monotonicity for `ProbabilityTheory.IsMetricQuasiconvex`: enlarging $q_1$ to
$q_2 \ge q_1$ preserves metric quasiconvexity. -/
theorem IsMetricQuasiconvex.mono {E : Type*} [PseudoMetricSpace E] {q₁ q₂ : ℝ} {U : Set E}
    (hle : q₁ ≤ q₂) (hU : IsMetricQuasiconvex q₁ U) : IsMetricQuasiconvex q₂ U := by
  refine ⟨hU.1.trans hle, fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hcont, h0, h1, hmaps, hvar⟩ := hU.2 x hx y hy
  exact ⟨γ, hcont, h0, h1, hmaps,
    hvar.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle dist_nonneg))⟩

/-- Every convex subset $U$ of a real normed space is metric $1$-quasiconvex via straight-line
segments. -/
theorem isMetricQuasiconvex_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) : IsMetricQuasiconvex 1 U := by
  refine ⟨le_rfl, fun x hx y hy ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hlip : LipschitzWith (nnDist x y) γ := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, show γ s - γ t = (s - t) • (y - x) by simp only [γ]; module,
      norm_smul, Real.norm_eq_abs, ← Real.dist_eq, coe_nnDist, dist_comm x y, dist_eq_norm y x,
      mul_comm]
  have hvar : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (1 * dist x y) := by
    have hcomp := hlip.lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_univ (id : ℝ → ℝ) (Icc (0 : ℝ) 1))
    rw [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hcomp
    rwa [one_mul, ← coe_nnDist, ENNReal.ofReal_coe_nnreal]
  exact ⟨γ, hlip.continuous.continuousOn, by simp [γ], by simp [γ],
    fun t ⟨ht0, ht1⟩ ↦ hU hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t), hvar⟩

/-- Positive witness on `ℝ`: the whole line `Set.univ` is metric $1$-quasiconvex. -/
theorem isMetricQuasiconvex_univ_real : IsMetricQuasiconvex 1 (Set.univ : Set ℝ) :=
  isMetricQuasiconvex_of_convex convex_univ

/-- Negative witness for `ProbabilityTheory.IsMetricQuasiconvex`: a two-point subset $\{x, y\}$
with $x \neq y$ in a metric space is disconnected and fails $q_1$-quasiconvexity for every
$q_1 \in \mathbb{R}$. -/
theorem not_isMetricQuasiconvex_pair {E : Type*} [MetricSpace E] {x y : E} (hne : x ≠ y)
    (q₁ : ℝ) : ¬ IsMetricQuasiconvex q₁ ({x, y} : Set E) := by
  rintro ⟨_, hpath⟩
  obtain ⟨γ, hcont, h0, h1, hmaps, _⟩ := hpath x (mem_insert x {y}) y (mem_insert_of_mem x rfl)
  have hconn : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hcont
  have hcov : γ '' Icc 0 1 ⊆ ({y}ᶜ : Set E) ∪ ({x}ᶜ : Set E) := fun z _ ↦ by
    by_cases hzx : z = x; exacts [Or.inl (by simp [hzx, hne]), Or.inr hzx]
  obtain ⟨z, ⟨t, ht, rfl⟩, hz_ny, hz_nx⟩ := hconn {y}ᶜ {x}ᶜ isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl hcov
    ⟨x, ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, hne⟩ ⟨y, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, hne.symm⟩
  rcases hmaps ht with htx | hty; exacts [hz_nx htx, hz_ny hty]

/-- Negative witness on `ℝ`: $\{0, 1\} \subseteq \mathbb{R}$ fails metric $q_1$-quasiconvexity
for every $q_1 \in \mathbb{R}$. -/
theorem not_isMetricQuasiconvex_pair_real (q₁ : ℝ) :
    ¬ IsMetricQuasiconvex q₁ ({(0 : ℝ), 1} : Set ℝ) :=
  not_isMetricQuasiconvex_pair zero_ne_one q₁

end C1HolderAndQuasiconvex

/-! ### Uniform and Exterior Cone Conditions, $\mathcal{O}_{\varepsilon, B}$, and Exhaustions -/

/-- Any subset of an open ball $B(c, R)$ is contained in the origin-centered ball
$B(0, \|c\| + R)$. -/
lemma subset_ball_zero_of_subset_ball {E : Type*} [SeminormedAddCommGroup E] {D : Set E}
    {c : E} {R : ℝ} (hsub : D ⊆ Metric.ball c R) : D ⊆ Metric.ball 0 (‖c‖ + R) := fun z hz ↦ by
  have hzc : dist z c < R := Metric.mem_ball.mp (hsub hz)
  rw [Metric.mem_ball, dist_zero_right]
  linarith [dist_triangle z c 0, dist_zero_right z, dist_zero_right c]

section ConeConditions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The punctured truncated cone
$C_{\mathrm{punc}}(y, \xi, \varepsilon) = \{z \in F \mid \cos\varepsilon\,\|z - y\| \le
\langle z - y, \xi \rangle,\ 0 < \|z - y\| < \varepsilon\}$ in a real inner product space $F$. -/
def puncturedConeSet (y ξ : F) (ε : ℝ) : Set F :=
  {z : F | Real.cos ε * ‖z - y‖ ≤ ⟪z - y, ξ⟫ ∧ 0 < ‖z - y‖ ∧ ‖z - y‖ < ε}

/-- Definitional unfolding of `puncturedConeSet`. -/
lemma puncturedConeSet_def (y ξ : F) (ε : ℝ) :
    puncturedConeSet y ξ ε =
      {z : F | Real.cos ε * ‖z - y‖ ≤ ⟪z - y, ξ⟫ ∧ 0 < ‖z - y‖ ∧ ‖z - y‖ < ε} := rfl

/-- Membership characterization for `puncturedConeSet`. -/
@[simp, grind =] lemma mem_puncturedConeSet_iff {y ξ z : F} {ε : ℝ} :
    z ∈ puncturedConeSet y ξ ε ↔
      Real.cos ε * ‖z - y‖ ≤ ⟪z - y, ξ⟫ ∧ 0 < ‖z - y‖ ∧ ‖z - y‖ < ε := Iff.rfl

/-- The punctured truncated cone is empty whenever $\varepsilon \le 0$. -/
lemma puncturedConeSet_of_nonpos (y ξ : F) {ε : ℝ} (hε : ε ≤ 0) :
    puncturedConeSet y ξ ε = ∅ := by
  ext z; simp only [mem_puncturedConeSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hpos hlt; linarith

/-- Monotonicity of `puncturedConeSet` in the aperture-radius parameter $\varepsilon \in [0, \pi]$.
-/
lemma puncturedConeSet_mono (y ξ : F) {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂)
    (hπ : ε₂ ≤ Real.pi) : puncturedConeSet y ξ ε₁ ⊆ puncturedConeSet y ξ ε₂ := fun _ ⟨hc, hp, hl⟩ ↦
  ⟨(mul_le_mul_of_nonneg_right
    (Real.strictAntiOn_cos.antitoneOn ⟨h0, hle.trans hπ⟩ ⟨h0.trans hle, hπ⟩ hle) hp.le).trans hc,
    hp, hl.trans_le hle⟩

/-- Henrot–Pierre uniform $\varepsilon$-cone condition: $\varepsilon \in (0, \pi / 2]$ and every
boundary point $x \in \partial D$ admits a unit vector $\xi \in F$ such that
$C_{\mathrm{punc}}(y, \xi, \varepsilon) \subseteq D$ for every
$y \in \overline{D} \cap B(x, \varepsilon)$. -/
def HasUniformConeCondition (D : Set F) (ε : ℝ) : Prop :=
  0 < ε ∧ ε ≤ Real.pi / 2 ∧
    ∀ x ∈ frontier D, ∃ ξ : F, ‖ξ‖ = 1 ∧
      ∀ y ∈ closure D ∩ Metric.ball x ε, puncturedConeSet y ξ ε ⊆ D

/-- Definitional characterization of `HasUniformConeCondition`. -/
@[simp, grind =] lemma hasUniformConeCondition_iff (D : Set F) (ε : ℝ) :
    HasUniformConeCondition D ε ↔
      0 < ε ∧ ε ≤ Real.pi / 2 ∧
        ∀ x ∈ frontier D, ∃ ξ : F, ‖ξ‖ = 1 ∧
          ∀ y ∈ closure D ∩ Metric.ball x ε, puncturedConeSet y ξ ε ⊆ D := Iff.rfl

/-- Shrinking the cone parameter $0 < \varepsilon_1 \le \varepsilon_2$ preserves
`HasUniformConeCondition`. -/
lemma HasUniformConeCondition.mono {D : Set F} {ε₁ ε₂ : ℝ} (h0 : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (h : HasUniformConeCondition D ε₂) : HasUniformConeCondition D ε₁ := by
  rcases h with ⟨_, hπ₂, hcone⟩
  refine ⟨h0, hle.trans hπ₂, fun x hx ↦ ?_⟩
  obtain ⟨ξ, hξ, hy⟩ := hcone x hx
  exact ⟨ξ, hξ, fun y ⟨hc, hb⟩ ↦
    (puncturedConeSet_mono y ξ h0.le hle (hπ₂.trans (by linarith [Real.pi_pos]))).trans
      (hy y ⟨hc, Metric.ball_subset_ball hle hb⟩)⟩

/-- Exterior $\varepsilon$-cone condition: $\varepsilon \in (0, \pi / 2]$ and every boundary point
$Q \in \partial D$ admits a unit vector $\xi \in F$ with
$C_{\mathrm{punc}}(Q, \xi, \varepsilon) \subseteq D^c$. -/
def HasExteriorConeCondition (D : Set F) (ε : ℝ) : Prop :=
  0 < ε ∧ ε ≤ Real.pi / 2 ∧
    ∀ Q ∈ frontier D, ∃ ξ : F, ‖ξ‖ = 1 ∧ puncturedConeSet Q ξ ε ⊆ Dᶜ

/-- Definitional characterization of `HasExteriorConeCondition`. -/
@[simp, grind =] lemma hasExteriorConeCondition_iff (D : Set F) (ε : ℝ) :
    HasExteriorConeCondition D ε ↔
      0 < ε ∧ ε ≤ Real.pi / 2 ∧
        ∀ Q ∈ frontier D, ∃ ξ : F, ‖ξ‖ = 1 ∧ puncturedConeSet Q ξ ε ⊆ Dᶜ := Iff.rfl

/-- Shrinking the cone parameter $0 < \varepsilon_1 \le \varepsilon_2$ preserves
`HasExteriorConeCondition`. -/
lemma HasExteriorConeCondition.mono {D : Set F} {ε₁ ε₂ : ℝ} (h0 : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (h : HasExteriorConeCondition D ε₂) : HasExteriorConeCondition D ε₁ := by
  rcases h with ⟨_, hπ₂, hcone⟩
  refine ⟨h0, hle.trans hπ₂, fun Q hQ ↦ ?_⟩
  obtain ⟨ξ, hξ, hsub⟩ := hcone Q hQ
  exact ⟨ξ, hξ,
    (puncturedConeSet_mono Q ξ h0.le hle (hπ₂.trans (by linarith [Real.pi_pos]))).trans hsub⟩

/-- Every open set $D \subseteq F$ satisfying `ProbabilityTheory.HasUniformConeCondition` with
parameter $\varepsilon$ satisfies `ProbabilityTheory.HasExteriorConeCondition` with parameter
$\varepsilon$ via the reflected direction $-\xi$. -/
theorem HasUniformConeCondition.hasExteriorConeCondition {D : Set F} (hD : IsOpen D) {ε : ℝ}
    (h : HasUniformConeCondition D ε) : HasExteriorConeCondition D ε := by
  rcases h with ⟨hε, hπ, hcone⟩
  refine ⟨hε, hπ, fun Q hQ ↦ ?_⟩
  obtain ⟨ξ, hξ, hy⟩ := hcone Q hQ
  refine ⟨-ξ, by rw [norm_neg, hξ], fun z ⟨hcos, hpos, hlt⟩ hzD ↦ ?_⟩
  have hQ_cone : Q ∈ puncturedConeSet z ξ ε := by
    rw [mem_puncturedConeSet_iff, norm_sub_rev]
    have hinner : ⟪Q - z, ξ⟫ = ⟪z - Q, -ξ⟫ := by
      rw [show Q - z = -(z - Q) by abel, inner_neg_left, inner_neg_right]
    exact ⟨hinner ▸ hcos, hpos, hlt⟩
  exact hQ.2 (hD.interior_eq.symm ▸
    hy z ⟨subset_closure hzD, by rwa [Metric.mem_ball, dist_eq_norm]⟩ hQ_cone)

/-- Every open convex set $D$ in a complete real inner product space satisfies the exterior
$(\pi / 3)$-cone condition via geometric Hahn–Banach separation. -/
theorem hasExteriorConeCondition_of_isOpen_convex [CompleteSpace F] {D : Set F} (hD : IsOpen D)
    (hconv : Convex ℝ D) : HasExteriorConeCondition D (Real.pi / 3) := by
  refine ⟨by positivity, by linarith [Real.pi_pos], fun Q hQ ↦ ?_⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv hD
    (fun hQD ↦ hQ.2 (hD.interior_eq.symm ▸ hQD))
  have ⟨x₀, hx₀⟩ : D.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty.mp hempty, frontier_empty] at hQ; exact hQ
  let w : F := (InnerProductSpace.toDual ℝ F).symm f
  have hw_apply : ∀ v : F, ⟪w, v⟫ = f v := fun v ↦ by simp [w, InnerProductSpace.toDual_symm_apply]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ by
    have h1 := hw_apply x₀; have h2 := hw_apply Q
    rw [hw0, inner_zero_left] at h1 h2; exact (hf x₀ hx₀).ne (by linarith)
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
    inv_mul_cancel₀ hw_pos.ne'], fun z ⟨hcos, hpos, _⟩ hzD ↦ ?_⟩
  rw [Real.cos_pi_div_three, inner_smul_right, real_inner_comm, hw_apply, map_sub] at hcos
  linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hw_pos) (sub_neg.mpr (hf z hzD))]

/-- The class $\mathcal{O}_{\varepsilon, B}$ of open sets $D \subseteq B(0, B)$ satisfying
`ProbabilityTheory.HasUniformConeCondition` with parameter $\varepsilon$. -/
def coneBoundedOpenClass (ε B : ℝ) : Set (Set F) :=
  {D : Set F | IsOpen D ∧ D ⊆ Metric.ball 0 B ∧ HasUniformConeCondition D ε}

/-- Definitional unfolding of `coneBoundedOpenClass`. -/
lemma coneBoundedOpenClass_def (ε B : ℝ) :
    coneBoundedOpenClass (F := F) ε B =
      {D : Set F | IsOpen D ∧ D ⊆ Metric.ball 0 B ∧ HasUniformConeCondition D ε} := rfl

/-- Membership characterization for `coneBoundedOpenClass`. -/
@[simp, grind =] lemma mem_coneBoundedOpenClass_iff {D : Set F} {ε B : ℝ} :
    D ∈ coneBoundedOpenClass ε B ↔
      IsOpen D ∧ D ⊆ Metric.ball 0 B ∧ HasUniformConeCondition D ε := Iff.rfl

/-- Any open set $D \subseteq B(c, R)$ satisfying `ProbabilityTheory.HasUniformConeCondition`
with parameter $\varepsilon$ belongs to $\mathcal{O}_{\varepsilon, \|c\| + R}$. -/
theorem mem_coneBoundedOpenClass_of_subset_ball {D : Set F} {c : F} {R ε : ℝ} (hD : IsOpen D)
    (hsub : D ⊆ Metric.ball c R) (hcone : HasUniformConeCondition D ε) :
    D ∈ coneBoundedOpenClass ε (‖c‖ + R) := ⟨hD, subset_ball_zero_of_subset_ball hsub, hcone⟩

/-- Every open ball $B(x_0, r)$ ($r > 0$) in a real inner product space satisfies the exterior
$(\pi / 3)$-cone condition. -/
theorem hasExteriorConeCondition_ball (x₀ : F) {r : ℝ} (hr : 0 < r) :
    HasExteriorConeCondition (Metric.ball x₀ r) (Real.pi / 3) := by
  refine ⟨by positivity, by linarith [Real.pi_pos], fun Q hQ ↦ ?_⟩
  have hQeq : ‖Q - x₀‖ = r := norm_sub_eq_of_mem_frontier_ball hQ
  refine ⟨r⁻¹ • (Q - x₀), by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hQeq,
    inv_mul_cancel₀ hr.ne'], fun z ⟨hcos, hz_pos, _⟩ ↦ ?_⟩
  rw [Real.cos_pi_div_three, inner_smul_right] at hcos
  rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
  have hinner : (1 / 2 : ℝ) * r * ‖z - Q‖ ≤ ⟪z - Q, Q - x₀⟫ := by
    have hm := mul_le_mul_of_nonneg_left hcos hr.le
    rw [mul_inv_cancel_left₀ hr.ne'] at hm; linarith
  have hsq : r ^ 2 < ‖z - x₀‖ ^ 2 := by
    rw [show z - x₀ = (z - Q) + (Q - x₀) by abel, norm_add_sq_real, hQeq]
    nlinarith [sq_pos_of_pos hz_pos]
  nlinarith [norm_nonneg (z - x₀)]

/-- Every open ball $B(x_0, r)$ ($r > 0$) in a real inner product space satisfies the Henrot–Pierre
uniform $\min(\pi / 3, r / 3)$-cone condition. -/
theorem hasUniformConeCondition_ball (x₀ : F) {r : ℝ} (hr : 0 < r) :
    HasUniformConeCondition (Metric.ball x₀ r) (min (Real.pi / 3) (r / 3)) := by
  let ε₀ : ℝ := min (Real.pi / 3) (r / 3)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨hε₀, (min_le_left _ _).trans (by linarith [Real.pi_pos]), fun Q hQ ↦ ?_⟩
  have hQeq : ‖Q - x₀‖ = r := norm_sub_eq_of_mem_frontier_ball hQ
  refine ⟨-(r⁻¹ • (Q - x₀)), ?_, fun y ⟨hy_cl, hy_ball⟩ z ⟨hcos, hz_pos, hz_lt⟩ ↦ ?_⟩
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hQeq,
      inv_mul_cancel₀ hr.ne']
  · have hyr : ‖y - x₀‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closure_ball_subset_closedBall hy_cl
    have hyQ : ‖y - Q‖ < ε₀ := by rwa [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos ε₀ := Real.cos_pi_div_three ▸
      Real.strictAntiOn_cos.antitoneOn ⟨hε₀.le, (min_le_left _ _).trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (min_le_left _ _)
    have hcos' := (mul_le_mul_of_nonneg_right hcos_ge hz_pos.le).trans hcos
    rw [inner_neg_right, inner_smul_right] at hcos'
    have hinner_Q : ⟪z - y, Q - x₀⟫ ≤ -((1 / 2 : ℝ) * r * ‖z - y‖) := by
      have hm := mul_le_mul_of_nonneg_left hcos' hr.le
      rw [mul_neg, mul_inv_cancel_left₀ hr.ne'] at hm; linarith
    have hinner_yQ : ⟪z - y, y - Q⟫ ≤ ‖z - y‖ * ε₀ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hyQ.le hz_pos.le)
    have hinner_yx : ⟪z - y, y - x₀⟫ ≤ ‖z - y‖ * (ε₀ - (1 / 2 : ℝ) * r) := by
      rw [show y - x₀ = (y - Q) + (Q - x₀) by abel, inner_add_right]; linarith
    have hε₀_r : ε₀ ≤ r / 3 := min_le_right _ _
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - x₀‖ ^ 2 < r ^ 2 := by
      rw [show z - x₀ = (z - y) + (y - x₀) by abel, norm_add_sq_real]
      have : ‖y - x₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (y - x₀)]
      nlinarith
    nlinarith [norm_nonneg (z - x₀)]

/-- For $0 < r \le B$, $B(0, r) \in \mathcal{O}_{\min(\pi / 3, r / 3), B}$. -/
theorem ball_mem_coneBoundedOpenClass {r B : ℝ} (hr : 0 < r) (hrB : r ≤ B) :
    Metric.ball (0 : F) r ∈ coneBoundedOpenClass (min (Real.pi / 3) (r / 3)) B :=
  ⟨Metric.isOpen_ball, Metric.ball_subset_ball hrB, hasUniformConeCondition_ball 0 hr⟩

/-- Any open ball $B(c, r)$ ($r > 0$) belongs to $\mathcal{O}_{\min(\pi / 3, r / 3), \|c\| + r}$. -/
theorem ball_mem_coneBoundedOpenClass_center (c : F) {r : ℝ} (hr : 0 < r) :
    Metric.ball c r ∈ coneBoundedOpenClass (min (Real.pi / 3) (r / 3)) (‖c‖ + r) :=
  mem_coneBoundedOpenClass_of_subset_ball Metric.isOpen_ball Subset.rfl
    (hasUniformConeCondition_ball c hr)

private lemma half_smul_mem_puncturedConeSet {ξ : F} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    (ε / 2) • ξ ∈ puncturedConeSet 0 ξ ε := by
  have hs : 0 < ε / 2 := half_pos hε
  rw [mem_puncturedConeSet_iff, sub_zero, norm_smul, Real.norm_of_nonneg hs.le, hξ, mul_one,
    inner_smul_left, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one, RCLike.conj_to_real]
  exact ⟨by simpa [mul_comm] using mul_le_of_le_one_left hs.le (Real.cos_le_one ε), hs,
    half_lt_self hε⟩

/-- On any nontrivial real inner product space, $\{0\}$ fails `HasUniformConeCondition`. -/
theorem not_hasUniformConeCondition_singleton [Nontrivial F] (ε : ℝ) :
    ¬ HasUniformConeCondition ({0} : Set F) ε := by
  rintro ⟨hε, _, hcone⟩
  obtain ⟨ξ, hξ, hy⟩ := hcone 0 ⟨subset_closure (mem_singleton 0), by simp⟩
  have h0 : ‖(ε / 2) • ξ‖ = 0 := by
    rw [mem_singleton_iff.mp (hy 0 ⟨subset_closure (mem_singleton 0), Metric.mem_ball_self hε⟩
      (half_smul_mem_puncturedConeSet hξ hε)), norm_zero]
  rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le, hξ, mul_one] at h0; linarith

/-- On any nontrivial real inner product space, $F \setminus \{0\}$ fails
`HasExteriorConeCondition`. -/
theorem not_hasExteriorConeCondition_compl_singleton [Nontrivial F] (ε : ℝ) :
    ¬ HasExteriorConeCondition (({0} : Set F)ᶜ) ε := by
  rintro ⟨hε, _, hcone⟩
  obtain ⟨ξ, hξ, hsub⟩ := hcone 0 (by rw [frontier_compl]; exact ⟨subset_closure rfl, by simp⟩)
  rw [compl_compl] at hsub
  have h0 : ‖(ε / 2) • ξ‖ = 0 := by
    rw [mem_singleton_iff.mp (hsub (half_smul_mem_puncturedConeSet hξ hε)), norm_zero]
  rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le, hξ, mul_one] at h0; linarith

end ConeConditions

section CompactClosureExhaustion

/-- Every open set $D \subseteq \mathbb{R}^d$ admits an exhaustion $(U_i)_{i \in \mathbb{N}}$ by
bounded open sets with $\overline{U_i} \subseteq U_{i + 1} \subseteq D$ and
$\bigcup_{i \in \mathbb{N}} U_i = D$. -/
theorem exists_compactClosure_exhaustion {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) :
    ∃ U : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ closure (U i) ⊆ U (i + 1) ∧ U i ⊆ D) ∧
        (⋃ i, U i) = D := by
  by_cases hDu : D = Set.univ
  · subst hDu
    refine ⟨fun i ↦ Metric.ball 0 ((i : ℝ) + 1), fun i ↦ ⟨Metric.isOpen_ball,
      Metric.isBounded_ball, Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by push_cast; linarith)), subset_univ _⟩, ?_⟩
    ext x; simp only [mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, hn.trans (by linarith)⟩
  · have hDc : Dᶜ.Nonempty := nonempty_compl.mpr hDu
    let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
      Metric.ball 0 ((i : ℝ) + 1) ∩
        {x : EuclideanSpace ℝ (Fin d) | ((i : ℝ) + 1)⁻¹ < boundaryDist D x}
    have hsub_D : ∀ j, U j ⊆ D := fun j x hx ↦ by_contra fun hxD ↦ by
      have h0 := boundaryDist_eq_zero_of_notMem hxD
      have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
      have hx2 : ((j : ℝ) + 1)⁻¹ < boundaryDist D x := hx.2; linarith
    refine ⟨U, fun i ↦ ⟨Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_boundaryDist D)),
      Metric.isBounded_ball.subset inter_subset_left, ?_, hsub_D i⟩, ?_⟩
    · have hcl : IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) + 1) ∩
          {x : EuclideanSpace ℝ (Fin d) | ((i : ℝ) + 1)⁻¹ ≤ boundaryDist D x}) :=
        Metric.isClosed_closedBall.inter (isClosed_le continuous_const (continuous_boundaryDist D))
      have hsub_cl : U i ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) + 1) ∩
          {x : EuclideanSpace ℝ (Fin d) | ((i : ℝ) + 1)⁻¹ ≤ boundaryDist D x} := fun x hx ↦
        ⟨Metric.ball_subset_closedBall hx.1, le_of_lt (show ((i : ℝ) + 1)⁻¹ < boundaryDist D x
          from hx.2)⟩
      refine (closure_minimal hsub_cl hcl).trans fun x hx ↦
        ⟨Metric.closedBall_subset_ball (by push_cast; linarith) hx.1, ?_⟩
      exact (inv_strictAnti₀ (by positivity) (by push_cast; linarith) :
        (((i + 1 : ℕ) : ℝ) + 1)⁻¹ < ((i : ℝ) + 1)⁻¹).trans_le hx.2
    · refine Subset.antisymm (iUnion_subset hsub_D) fun x hx ↦ ?_
      have hbd_pos : 0 < boundaryDist D x := boundaryDist_pos_of_isOpen hD hDc hx
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((boundaryDist D x)⁻¹)
      let k := max n₁ n₂
      refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have : (n₁ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_left _ _); linarith
      · simp only [Set.mem_ofPred_eq]; rw [inv_lt_comm₀ (by positivity) hbd_pos]
        have : (n₂ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _); linarith

end CompactClosureExhaustion

end ProbabilityTheory
