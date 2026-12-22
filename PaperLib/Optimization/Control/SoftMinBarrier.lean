module

public import PaperLib.Optimization.Control.ConverseControlBarrier
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Soft-Min Control Barrier Functions on Compact Sets

Log-sum-exp smooth inner approximations of pointwise-minimum barrier functions, gradient
decomposition, sandwich and $\varepsilon$-tube bounds, strict invariance from positive zero-level
Lie derivatives, tube partition bounds, and uniform CBF certification on compact safe sets.

## References

* Anil Alan, Bart De Schutter, *Uniform Feasibility For Smoothed Backup Control Barrier
  Functions*, arXiv:2511.13499 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter InnerProductSpace Metric Set Topology
open scoped RealInnerProductSpace

section PointwiseMinBasic
variable {E : Type*} {N : ℕ} [NeZero N]
/-- Pointwise minimum $\hat{h}(x) = \min_{i \in \mathrm{Fin}\,N} h_i(x)$. -/
@[expose] noncomputable def pointwiseMin (h : Fin N → E → ℝ) (x : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ h i x)

lemma pointwiseMin_def (h : Fin N → E → ℝ) (x : E) :
    pointwiseMin h x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ h i x) := rfl

lemma pointwiseMin_le (h : Fin N → E → ℝ) (x : E) (i : Fin N) : pointwiseMin h x ≤ h i x :=
  Finset.inf'_le (fun j ↦ h j x) (Finset.mem_univ i)

@[simp, grind =] lemma le_pointwiseMin_iff (h : Fin N → E → ℝ) (x : E) (c : ℝ) :
    c ≤ pointwiseMin h x ↔ ∀ i : Fin N, c ≤ h i x := by simp [pointwiseMin]

lemma exists_eq_pointwiseMin (h : Fin N → E → ℝ) (x : E) :
    ∃ i : Fin N, h i x = pointwiseMin h x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ h j x); ⟨i, hi.symm⟩

/-- Active index set $\mathcal{A}(x) = \{i \in \mathrm{Fin}\,N \mid h_i(x) = \hat{h}(x)\}$. -/
@[expose] noncomputable def activeSet (h : Fin N → E → ℝ) (x : E) : Finset (Fin N) := by
  classical exact Finset.univ.filter (fun i ↦ h i x = pointwiseMin h x)

lemma activeSet_def (h : Fin N → E → ℝ) (x : E) : activeSet h x =
    @Finset.filter (Fin N) (fun i ↦ h i x = pointwiseMin h x)
      (Classical.decPred _) Finset.univ := by classical rfl

/-- Inactive index set $\mathcal{P}(x) = \mathrm{Fin}\,N \setminus \mathcal{A}(x)$. -/
@[expose] noncomputable def inactiveSet (h : Fin N → E → ℝ) (x : E) : Finset (Fin N) :=
  Finset.univ \ activeSet h x

lemma inactiveSet_def (h : Fin N → E → ℝ) (x : E) :
    inactiveSet h x = Finset.univ \ activeSet h x := rfl

lemma activeSet_nonempty (h : Fin N → E → ℝ) (x : E) : (activeSet h x).Nonempty := by
  classical obtain ⟨i, hi⟩ := exists_eq_pointwiseMin h x
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

@[simp, grind =] lemma mem_activeSet_iff (h : Fin N → E → ℝ) (x : E) (i : Fin N) :
    i ∈ activeSet h x ↔ h i x = pointwiseMin h x := by classical simp [activeSet]

@[simp, grind =] lemma mem_inactiveSet_iff (h : Fin N → E → ℝ) (x : E) (j : Fin N) :
    j ∈ inactiveSet h x ↔ h j x ≠ pointwiseMin h x := by simp [inactiveSet, mem_activeSet_iff]

lemma disjoint_activeSet_inactiveSet (h : Fin N → E → ℝ) (x : E) :
    Disjoint (activeSet h x) (inactiveSet h x) := by
      rw [inactiveSet]; exact disjoint_sdiff_self_right

@[simp] lemma activeSet_union_inactiveSet (h : Fin N → E → ℝ) (x : E) :
    activeSet h x ∪ inactiveSet h x = Finset.univ := by
  rw [inactiveSet]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Constraint gap $\delta_j(x) = h_j(x) - \hat{h}(x)$ relative to the pointwise minimum. -/
@[expose] noncomputable def constraintGap (h : Fin N → E → ℝ) (j : Fin N) (x : E) : ℝ :=
  h j x - pointwiseMin h x

lemma constraintGap_def (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    constraintGap h j x = h j x - pointwiseMin h x := rfl

@[grind =] lemma constraintGap_apply (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    constraintGap h j x = h j x - pointwiseMin h x := rfl

lemma constraintGap_nonneg (h : Fin N → E → ℝ) (j : Fin N) (x : E) : 0 ≤ constraintGap h j x :=
  sub_nonneg.mpr (pointwiseMin_le h x j)

@[simp] lemma constraintGap_eq_zero_iff (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    constraintGap h j x = 0 ↔ j ∈ activeSet h x := by
      rw [constraintGap, sub_eq_zero, mem_activeSet_iff]

@[simp] lemma constraintGap_pos_iff_mem_inactiveSet (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    0 < constraintGap h j x ↔ j ∈ inactiveSet h x := by
  rw [constraintGap, sub_pos, mem_inactiveSet_iff, ne_comm]
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (pointwiseMin_le h x j) hne⟩

/-- The $\varepsilon$-tube $\{x \mid 0 \le \hat{h}(x) \le \varepsilon\}$. -/
@[expose] noncomputable def epsTube (h : Fin N → E → ℝ) (ε : ℝ) : Set E :=
  {x | 0 ≤ pointwiseMin h x ∧ pointwiseMin h x ≤ ε}

lemma epsTube_def (h : Fin N → E → ℝ) (ε : ℝ) :
    epsTube h ε = {x | 0 ≤ pointwiseMin h x ∧ pointwiseMin h x ≤ ε} := rfl

@[simp, grind =] lemma mem_epsTube_iff (h : Fin N → E → ℝ) (ε : ℝ) (x : E) :
    x ∈ epsTube h ε ↔ 0 ≤ pointwiseMin h x ∧ pointwiseMin h x ≤ ε := Iff.rfl
end PointwiseMinBasic
section PointwiseMinTopology
variable {E : Type*} [TopologicalSpace E] {N : ℕ} [NeZero N]
@[fun_prop] lemma continuous_pointwiseMin {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) :
    Continuous (pointwiseMin h) := by
  unfold pointwiseMin; exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ hh i

lemma isClosed_pointwiseSafeSet {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) :
    IsClosed (safeSet (pointwiseMin h)) := isClosed_safeSet (continuous_pointwiseMin hh)

@[fun_prop] lemma continuous_constraintGap {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i))
    (j : Fin N) : Continuous (constraintGap h j) := (hh j).sub (continuous_pointwiseMin hh)

lemma isClosed_epsTube {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) (ε : ℝ) :
    IsClosed (epsTube h ε) := (isClosed_le continuous_const (continuous_pointwiseMin hh)).inter
  (isClosed_le (continuous_pointwiseMin hh) continuous_const)

lemma isCompact_epsTube {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i))
    (hK : IsCompact (safeSet (pointwiseMin h))) (ε : ℝ) : IsCompact (epsTube h ε) :=
  hK.of_isClosed_subset (isClosed_epsTube hh ε) fun _ hx ↦ hx.1
end PointwiseMinTopology
section SoftMinBasic
variable {E : Type*} {N : ℕ}
/-- Log-sum-exp smoothing
$\tilde{h}_\theta(x) = -\frac{1}{\theta} \log \sum_i \exp(-\theta h_i(x))$. -/
@[expose] noncomputable def softMin (h : Fin N → E → ℝ) (θ : ℝ) (x : E) : ℝ :=
  Finset.univ.softmin θ (fun i ↦ h i x)

lemma softMin_eq_finset_softmin (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    softMin h θ x = Finset.univ.softmin θ (fun i ↦ h i x) := rfl

lemma softMin_def (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    softMin h θ x = -(1 / θ) * Real.log (∑ i : Fin N, Real.exp (-θ * h i x)) := by
  simp only [softMin, Finset.softmin_def, Finset.logSumExp_def, neg_mul]; ring

@[simp, grind =] lemma softMin_apply (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    softMin h θ x = -(1 / θ) * Real.log (∑ i : Fin N, Real.exp (-θ * h i x)) := softMin_def h θ x

/-- Normalized exponential weight
$w_{\theta,i}(x) = \exp(-\theta h_i(x)) / \sum_j \exp(-\theta h_j(x))$. -/
@[expose] noncomputable def softMinWeight (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) : ℝ :=
  Finset.univ.softmax (fun j ↦ -(θ * h j x)) i

lemma softMinWeight_eq_finset_softmax (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    softMinWeight h θ i x = Finset.univ.softmax (fun j ↦ -(θ * h j x)) i := rfl

lemma softMinWeight_def (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    softMinWeight h θ i x = Real.exp (-θ * h i x) / ∑ j : Fin N, Real.exp (-θ * h j x) := by
  simp only [softMinWeight, Finset.softmax_apply, neg_mul]

@[grind =] lemma softMinWeight_apply (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    softMinWeight h θ i x = Real.exp (-θ * h i x) / ∑ j : Fin N, Real.exp (-θ * h j x) :=
  softMinWeight_def h θ i x
variable [NeZero N]
private lemma sum_exp_pos (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    0 < ∑ j : Fin N, Real.exp (-θ * h j x) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma softMinWeight_pos (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    0 < softMinWeight h θ i x := Finset.softmax_pos Finset.univ_nonempty (fun j ↦ -(θ * h j x)) i

@[simp] lemma sum_softMinWeight_eq_one (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    ∑ i : Fin N, softMinWeight h θ i x = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (fun j ↦ -(θ * h j x))

lemma softMinWeight_le_exp_neg_mul_constraintGap (θ : ℝ) (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    softMinWeight h θ j x ≤ Real.exp (-θ * constraintGap h j x) := by
  rw [softMinWeight_eq_finset_softmax, constraintGap_def, pointwiseMin_def]
  simpa [neg_mul] using Finset.softmax_neg_mul_le_exp_neg Finset.univ_nonempty θ (fun k ↦ h k x) j

/-- For `θ > 0`, `pointwiseMin h x - Real.log N / θ ≤ softMin h θ x`. -/
theorem pointwiseMin_sub_log_div_le_softMin {θ : ℝ} (hθ : 0 < θ) (h : Fin N → E → ℝ) (x : E) :
    pointwiseMin h x - Real.log N / θ ≤ softMin h θ x := by
  rw [softMin_eq_finset_softmin, pointwiseMin_def]
  simpa using Finset.inf'_sub_log_card_div_le_softmin Finset.univ_nonempty hθ (fun i ↦ h i x)

/-- For `θ > 0`, `softMin h θ x ≤ pointwiseMin h x`. -/
theorem softMin_le_pointwiseMin {θ : ℝ} (hθ : 0 < θ) (h : Fin N → E → ℝ) (x : E) :
    softMin h θ x ≤ pointwiseMin h x :=
  Finset.softmin_le_inf' Finset.univ_nonempty hθ (fun i ↦ h i x)

/-- For `θ > 0`, `safeSet (softMin h θ) ⊆ safeSet (pointwiseMin h)`. -/
theorem softMinSet_subset_pointwiseSafeSet {θ : ℝ} (hθ : 0 < θ) (h : Fin N → E → ℝ) :
    safeSet (softMin h θ) ⊆ safeSet (pointwiseMin h) :=
  fun x hx ↦ le_trans hx (softMin_le_pointwiseMin hθ h x)

lemma mem_epsTube_of_softMin_eq_zero {h : Fin N → E → ℝ} {ε θ : ℝ} {x : E}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ_lb : Real.log N / ε ≤ θ) (hx : softMin h θ x = 0) :
    x ∈ epsTube h ε :=
  ⟨by linarith [softMin_le_pointwiseMin hθ h x], by
    have hdiv_le : Real.log N / θ ≤ ε :=
      (div_le_iff₀ hθ).mpr (((div_le_iff₀ hε).mp hθ_lb).trans_eq (mul_comm θ ε))
    linarith [pointwiseMin_sub_log_div_le_softMin hθ h x]⟩
end SoftMinBasic
section SoftMinTopology
variable {E : Type*} [TopologicalSpace E] {N : ℕ} [NeZero N]
@[fun_prop] lemma continuous_softMin {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) (θ : ℝ) :
    Continuous (softMin h θ) := by
  rw [show softMin h θ = fun x ↦ -(1 / θ) * Real.log (∑ i : Fin N, Real.exp (-θ * h i x)) from
    funext (softMin_def h θ)]
  exact continuous_const.mul ((continuous_finsetSum Finset.univ fun i _ ↦
    Real.continuous_exp.comp (continuous_const.mul (hh i))).log fun x ↦ (sum_exp_pos h θ x).ne')

@[fun_prop] lemma continuous_softMinWeight {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i))
    (θ : ℝ) (i : Fin N) : Continuous (softMinWeight h θ i) := by
  rw [show softMinWeight h θ i =
    fun x ↦ Real.exp (-θ * h i x) / ∑ j : Fin N, Real.exp (-θ * h j x) from
      funext (softMinWeight_def h θ i)]
  exact (Real.continuous_exp.comp (continuous_const.mul (hh i))).div
    (continuous_finsetSum Finset.univ fun j _ ↦ Real.continuous_exp.comp
      (continuous_const.mul (hh j))) fun x ↦ (sum_exp_pos h θ x).ne'

/-- Frontier inclusion `frontier (safeSet (softMin h θ)) ⊆ epsTube h ε`. -/
theorem frontier_softMinSet_subset_epsTube {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i))
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hθ_lb : Real.log N / ε ≤ θ) :
    frontier (safeSet (softMin h θ)) ⊆ epsTube h ε := fun _ hx ↦
  mem_epsTube_of_softMin_eq_zero hε hθ hθ_lb (frontier_safeSet_subset (continuous_softMin hh θ) hx)
end SoftMinTopology
section SoftMinCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} [NeZero N]
/-- Mangasarian--Fromovitz constraint qualification on `frontier (safeSet (pointwiseMin h))`. -/
@[expose] def SatisfiesMFCQ (h : Fin N → E → ℝ) : Prop := ∀ x ∈ frontier (safeSet (pointwiseMin h)),
  ∃ v : E, ∀ i ∈ activeSet h x, 0 < ⟪gradient (h i) x, v⟫_ℝ

lemma satisfiesMFCQ_def (h : Fin N → E → ℝ) : SatisfiesMFCQ h =
    (∀ x ∈ frontier (safeSet (pointwiseMin h)),
      ∃ v : E, ∀ i ∈ activeSet h x, 0 < ⟪gradient (h i) x, v⟫_ℝ) := rfl

@[grind =] lemma satisfiesMFCQ_iff (h : Fin N → E → ℝ) : SatisfiesMFCQ h ↔
    ∀ x ∈ frontier (safeSet (pointwiseMin h)),
      ∃ v : E, ∀ i ∈ activeSet h x, 0 < ⟪gradient (h i) x, v⟫_ℝ := Iff.rfl

/-- Strict Lie derivative boundary condition along `F` on `frontier (safeSet (pointwiseMin h))`. -/
@[expose] def StrictLieBoundary (h : Fin N → E → ℝ) (F : E → E) : Prop :=
  ∀ x ∈ frontier (safeSet (pointwiseMin h)), ∀ i ∈ activeSet h x, 0 < lieDeriv F (h i) x

omit [FiniteDimensional ℝ E] in lemma strictLieBoundary_def (h : Fin N → E → ℝ) (F : E → E) :
    StrictLieBoundary h F = (∀ x ∈ frontier (safeSet (pointwiseMin h)),
      ∀ i ∈ activeSet h x, 0 < lieDeriv F (h i) x) := rfl

omit [FiniteDimensional ℝ E] in @[grind =] lemma strictLieBoundary_iff (h : Fin N → E → ℝ)
    (F : E → E) : StrictLieBoundary h F ↔ ∀ x ∈ frontier (safeSet (pointwiseMin h)),
      ∀ i ∈ activeSet h x, 0 < lieDeriv F (h i) x := Iff.rfl

/-- Strict positive Lie derivative condition on `{x | pointwiseMin h x = 0}` for active indices. -/
@[expose] def StrictLieBoundaryOnZeroSet (h : Fin N → E → ℝ) (F : E → E) : Prop :=
  ∀ x : E, pointwiseMin h x = 0 → ∀ i ∈ activeSet h x, 0 < lieDeriv F (h i) x

omit [FiniteDimensional ℝ E] in
lemma strictLieBoundaryOnZeroSet_def (h : Fin N → E → ℝ) (F : E → E) :
    StrictLieBoundaryOnZeroSet h F =
      ∀ x : E, pointwiseMin h x = 0 → ∀ i ∈ activeSet h x, 0 < lieDeriv F (h i) x := rfl

omit [FiniteDimensional ℝ E] in @[grind =] lemma strictLieBoundaryOnZeroSet_iff
    {h : Fin N → E → ℝ} {F : E → E} : StrictLieBoundaryOnZeroSet h F ↔
      ∀ x : E, pointwiseMin h x = 0 → ∀ i ∈ activeSet h x, 0 < lieDeriv F (h i) x := Iff.rfl

/-- For `θ ≠ 0`, `softMin h θ` has gradient `∑ i, softMinWeight h θ i x • gradient (h i) x`. -/
theorem hasGradientAt_softMin {h : Fin N → E → ℝ} {θ : ℝ} (hθ : θ ≠ 0) {x : E}
    (hx : ∀ i : Fin N, DifferentiableAt ℝ (h i) x) :
    HasGradientAt (softMin h θ) (∑ i : Fin N, softMinWeight h θ i x • gradient (h i) x) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasFDerivAt (fun y ↦ Real.exp (-θ * h i y))
      ((-θ * Real.exp (-θ * h i x)) • (toDual ℝ E) (gradient (h i) x)) x := fun i _ ↦ by
    simpa [toDual_gradient, smul_smul, mul_comm] using ((hx i).hasFDerivAt.const_mul (-θ)).exp
  rw [hasGradientAt_iff_hasFDerivAt, show softMin h θ =
    fun y ↦ -(1 / θ) * Real.log (∑ i : Fin N, Real.exp (-θ * h i y)) from funext (softMin_def h θ)]
  refine (((HasFDerivAt.fun_sum hterm).log (sum_exp_pos h θ x).ne').const_mul
    (-(1 / θ))).congr_fderiv ?_
  rw [map_sum]; simp only [map_smul]; rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1; rw [softMinWeight_def, div_eq_mul_inv]; field_simp [hθ]

/-- For `θ ≠ 0`, `softMin h θ` is `C¹` whenever every `h i` is `C¹`. -/
theorem contDiff_softMin {h : Fin N → E → ℝ} (hh : ∀ i, ContDiff ℝ 1 (h i)) {θ : ℝ}
    (hθ : θ ≠ 0) : ContDiff ℝ 1 (softMin h θ) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦ (toDual ℝ E) (∑ i : Fin N, softMinWeight h θ i x • gradient (h i) x), ?_,
    fun x ↦ (hasGradientAt_softMin hθ fun i ↦ (hh i).differentiable one_ne_zero x).hasFDerivAt⟩
  exact (toDual ℝ E).continuous.comp <| continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_softMinWeight (fun j ↦ (hh j).continuous) θ i).smul
      ((toDual ℝ E).symm.continuous.comp ((hh i).continuous_fderiv one_ne_zero))

/-- Gradient formula for `softMin h θ` when `θ ≠ 0` and each `h i` is differentiable at `x`. -/
theorem gradient_softMin {h : Fin N → E → ℝ} {θ : ℝ} (hθ : θ ≠ 0) {x : E}
    (hx : ∀ i : Fin N, DifferentiableAt ℝ (h i) x) :
    gradient (softMin h θ) x = ∑ i : Fin N, softMinWeight h θ i x • gradient (h i) x :=
  (hasGradientAt_softMin hθ hx).gradient

/-- Active/inactive decomposition of `⟪gradient (softMin h θ) x, v⟫_ℝ`. -/
theorem inner_gradient_softMin_decomp {h : Fin N → E → ℝ} {θ : ℝ} (hθ : θ ≠ 0) {x : E}
    (hx : ∀ i : Fin N, DifferentiableAt ℝ (h i) x) (v : E) :
    ⟪gradient (softMin h θ) x, v⟫_ℝ =
      ∑ i ∈ activeSet h x, softMinWeight h θ i x * ⟪gradient (h i) x, v⟫_ℝ +
        ∑ j ∈ inactiveSet h x, softMinWeight h θ j x * ⟪gradient (h j) x, v⟫_ℝ := by
  rw [gradient_softMin hθ hx, sum_inner]; simp_rw [real_inner_smul_left]; rw [inactiveSet, add_comm]
  exact (Finset.sum_sdiff (f := fun i ↦ softMinWeight h θ i x * ⟪gradient (h i) x, v⟫_ℝ)
    (Finset.subset_univ (activeSet h x))).symm
end SoftMinCalculus

section StrictInvariance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isRegularValue_zero_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv F g x) : IsRegularValue g 0 :=
  isRegularValue_iff.mpr fun x hx hgrad ↦ by
    have hlt := hpos x hx; rw [lieDeriv_eq_inner_gradient, hgrad, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt

omit [FiniteDimensional ℝ E] in
/-- **Local forward strict-interior invariance** on `Ioc 0 T` from `g = 0 → lieDeriv F g > 0`. -/
theorem strictlyInside_Ioc_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hg : ContDiff ℝ 1 g) (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv F g x)
    {x : ℝ → E} {x₀ : E} {T : ℝ} (hx₀ : x₀ ∈ safeSet g)
    (hx_sol : ODE.IsLocalForwardODESol F univ x₀ T x) : ∀ t ∈ Ioc 0 T, 0 < g (x t) := by
  let φ : ℝ → ℝ := fun s ↦ g (x s)
  have hφ_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ (lieDeriv F g (x s)) (Icc 0 T) s :=
    fun s hs ↦ by
      rw [lieDeriv_def]
      exact (hg.differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivWithinAt s
        (hx_sol.hasDerivWithinAt hs)
  have hφ_cont : ContinuousOn φ (Icc 0 T) := fun s hs ↦ (hφ_deriv s hs).continuousWithinAt
  have hφ0_nn : 0 ≤ φ 0 := by dsimp [φ]; rw [hx_sol.apply_zero]; exact (mem_safeSet_iff g x₀).mp hx₀
  intro t ht; by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Ioc 0 T | φ s ≤ 0}
  have hS_ne : S.Nonempty := ⟨t, ht, hnot⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1.le⟩
  let sstar : ℝ := sInf S
  have hsstar_nn : 0 ≤ sstar := le_csInf hS_ne fun _ hs ↦ hs.1.1.le
  have hsstar_le : sstar ≤ T := (csInf_le hS_bdd ⟨ht, hnot⟩).trans ht.2
  have hφ_le : φ sstar ≤ 0 := by_contra fun h0 ↦ by
    push Not at h0
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((tendsto_order.mp (hφ_cont sstar ⟨hsstar_nn, hsstar_le⟩).tendsto).1 0 h0)
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right sstar hr)
    have hdist : dist s sstar < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hs))]; linarith
    exact not_lt_of_ge hs.2 (hsub ⟨hdist, hs.1.1.le, hs.1.2⟩)
  have hφ_nn : 0 ≤ φ sstar := hsstar_nn.eq_or_lt.elim (fun h0 ↦ h0 ▸ hφ0_nn) fun hs_pos ↦
    by_contra fun h0 ↦ by
      push Not at h0
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((tendsto_order.mp (hφ_cont sstar ⟨hsstar_nn, hsstar_le⟩).tendsto).2 0 h0)
      let u : ℝ := sstar - min (r / 2) (sstar / 2)
      have hu_lt : u < sstar := by linarith [lt_min (half_pos hr) (half_pos hs_pos)]
      have hu_pos : 0 < u := by linarith [min_le_right (r / 2) (sstar / 2)]
      have hdist : dist u sstar < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
        linarith [min_le_left (r / 2) (sstar / 2)]
      have hφu := hsub ⟨hdist, hu_pos.le, hu_lt.le.trans hsstar_le⟩
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hu_pos, hu_lt.le.trans hsstar_le⟩, hφu.le⟩) hu_lt
  have hφ_eq : φ sstar = 0 := le_antisymm hφ_le hφ_nn
  have hd_pos : 0 < lieDeriv F g (x sstar) := hpos (x sstar) hφ_eq
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ((tendsto_order.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp (hφ_deriv sstar ⟨hsstar_nn, hsstar_le⟩))).1
      (lieDeriv F g (x sstar) / 2) (half_lt_self hd_pos))
  rcases hsstar_nn.eq_or_lt with h0 | hs_pos
  · obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right sstar hr)
    have hs_gt : sstar < s := by linarith [hs.1.1]
    have hdist_s : dist s sstar < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]; linarith
    have hsl : lieDeriv F g (x sstar) / 2 < slope φ sstar s :=
      hsub ⟨hdist_s, ⟨hs.1.1.le, hs.1.2⟩, hs_gt.ne'⟩
    rw [slope_def_field, hφ_eq, sub_zero] at hsl
    have hpos_s : 0 < φ s := by
      have := mul_pos ((half_pos hd_pos).trans hsl) (sub_pos.mpr hs_gt)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hs_gt.ne')] at this
    exact not_lt_of_ge hs.2 hpos_s
  · let u : ℝ := sstar - min (r / 2) (sstar / 2)
    have hu_lt : u < sstar := by linarith [lt_min (half_pos hr) (half_pos hs_pos)]
    have hu_pos : 0 < u := by linarith [min_le_right (r / 2) (sstar / 2)]
    have hdist_u : dist u sstar < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
      linarith [min_le_left (r / 2) (sstar / 2)]
    have hsl : lieDeriv F g (x sstar) / 2 < slope φ sstar u :=
      hsub ⟨hdist_u, ⟨hu_pos.le, hu_lt.le.trans hsstar_le⟩, hu_lt.ne⟩
    rw [slope_def_field, hφ_eq, sub_zero] at hsl
    have hneg_u : φ u < 0 := by
      have := mul_neg_of_pos_of_neg ((half_pos hd_pos).trans hsl) (sub_neg.mpr hu_lt)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hu_lt.ne)] at this
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hu_pos, hu_lt.le.trans hsstar_le⟩, hneg_u.le⟩) hu_lt

/-- **Trajectory strict-interior invariance**: every global solution starting in `safeSet g` stays
in `interior (safeSet g)` for all `t > 0`. -/
theorem strictlyInside_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hg : ContDiff ℝ 1 g) (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv F g x)
    {x : ℝ → E} {x₀ : E} (hx₀ : x₀ ∈ safeSet g) (hx_sol : ODE.IsGlobalForwardODESol F univ x₀ x) :
    ∀ t > (0 : ℝ), x t ∈ interior (safeSet g) := fun t ht ↦ by
  rw [interior_safeSet_eq hg (isRegularValue_zero_of_lieDeriv_pos_zeroSet hpos)]
  exact strictlyInside_Ioc_of_lieDeriv_pos_zeroSet hg hpos hx₀
    (hx_sol.restrict_Icc ht.le) t ⟨ht, le_rfl⟩

/-- **Strict safety on compact barrier sets**. -/
theorem isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hF : LocallyLipschitz F) (hg : ContDiff ℝ 1 g) (hcomp : IsCompact (safeSet g))
    (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv F g x) : IsStrictlySafe F (safeSet g) := fun x₀ hx₀ ↦ by
  have htrap : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
      ODE.IsLocalForwardODESol F univ x₀ T x → ∀ t ∈ Icc 0 T, x t ∈ safeSet g := fun T _ x hx t ht ↦
    ht.1.eq_or_lt.elim (fun h0 ↦ by rwa [← h0, hx.apply_zero]) fun ht_pos ↦
      (mem_safeSet_iff g (x t)).mpr (le_of_lt
        (strictlyInside_Ioc_of_lieDeriv_pos_zeroSet hg hpos hx₀ hx t ⟨ht_pos, ht.2⟩))
  obtain ⟨x, hx_sol, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
    hF.locallyLipschitzOn hcomp (subset_univ _) hx₀ htrap
  exact ⟨⟨x, hx_sol⟩, fun y hy t ht ↦ strictlyInside_of_lieDeriv_pos_zeroSet hg hpos hx₀ hy t ht⟩
end StrictInvariance
section CompactThreshold
/-- Core uniform threshold $\theta^*_{\mathrm{core}} = \frac{1}{d} \log \frac{N(r + M)}{r}$. -/
@[expose] noncomputable def thetaStarCore (N : ℕ) (r M d : ℝ) : ℝ :=
  (1 / d) * Real.log (((N : ℝ) * (r + M)) / r)

lemma thetaStarCore_def (N : ℕ) (r M d : ℝ) :
    thetaStarCore N r M d = (1 / d) * Real.log (((N : ℝ) * (r + M)) / r) := rfl

lemma thetaStarCore_pos {N : ℕ} (hN : 1 ≤ N) {r M d : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hd : 0 < d) : 0 < thetaStarCore N r M d := by
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_pos (one_div_pos.mpr hd) (Real.log_pos (by rw [one_lt_div hr]; nlinarith))

/-- Compact smoothing threshold
$\theta^* = \max\{\frac{\log N}{\varepsilon}, \theta^*_{\mathrm{core}}\}$. -/
@[expose] noncomputable def thetaStarCompact (N : ℕ) (ε r M d : ℝ) : ℝ :=
  max (Real.log N / ε) (thetaStarCore N r M d)

lemma thetaStarCompact_def (N : ℕ) (ε r M d : ℝ) :
    thetaStarCompact N ε r M d = max (Real.log N / ε) (thetaStarCore N r M d) := rfl

lemma thetaStarCompact_pos {N : ℕ} (hN : 1 ≤ N) {ε r M d : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hd : 0 < d) : 0 < thetaStarCompact N ε r M d :=
  lt_max_of_lt_right (thetaStarCore_pos hN hr hM hd)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- **Core soft-min Lie-derivative lower bound under an index partition**. -/
theorem lieDeriv_softMin_pos_of_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {x : E} {r M d θ : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hd : 0 < d) (hθ : 0 < θ) (hθ_gt : thetaStarCore N r M d < θ)
    (hx_diff : ∀ i : Fin N, DifferentiableAt ℝ (h i) x) {I : Finset (Fin N)}
    (hI_pos : ∀ i ∈ I, r ≤ lieDeriv F (h i) x)
    (hJ_bound : ∀ j ∈ Finset.univ \ I, |lieDeriv F (h j) x| ≤ M ∧ d ≤ constraintGap h j x) :
    0 < lieDeriv F (softMin h θ) x := by
  let J : Finset (Fin N) := Finset.univ \ I
  have hlie_sum : lieDeriv F (softMin h θ) x =
      ∑ i ∈ I, softMinWeight h θ i x * lieDeriv F (h i) x +
        ∑ j ∈ J, softMinWeight h θ j x * lieDeriv F (h j) x := by
    rw [lieDeriv_eq_inner_gradient, gradient_softMin hθ.ne' hx_diff, sum_inner]
    simp_rw [real_inner_smul_left, ← lieDeriv_eq_inner_gradient]
    rw [add_comm]; exact (Finset.sum_sdiff (Finset.subset_univ I)).symm
  have hI_lower : r * ∑ i ∈ I, softMinWeight h θ i x ≤
      ∑ i ∈ I, softMinWeight h θ i x * lieDeriv F (h i) x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hI_pos i hi) (softMinWeight_pos h θ i x).le
  have hJ_lower : -M * ∑ j ∈ J, softMinWeight h θ j x ≤
      ∑ j ∈ J, softMinWeight h θ j x * lieDeriv F (h j) x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left
        (neg_le.mp ((neg_le_abs _).trans (hJ_bound j hj).1)) (softMinWeight_pos h θ j x).le
  have hw_part : ∑ i ∈ I, softMinWeight h θ i x = 1 - ∑ j ∈ J, softMinWeight h θ j x := by
    have htot := Finset.sum_sdiff (f := fun i ↦ softMinWeight h θ i x) (Finset.subset_univ I)
    linarith [sum_softMinWeight_eq_one h θ x]
  have hwJ_le : ∑ j ∈ J, softMinWeight h θ j x ≤ (N : ℝ) * Real.exp (-θ * d) := by
    calc ∑ j ∈ J, softMinWeight h θ j x
        ≤ ∑ _j ∈ J, Real.exp (-θ * d) := Finset.sum_le_sum fun j hj ↦
          (softMinWeight_le_exp_neg_mul_constraintGap θ h j x).trans
            (Real.exp_le_exp.mpr (by nlinarith [(hJ_bound j hj).2]))
      _ = (J.card : ℝ) * Real.exp (-θ * d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Real.exp (-θ * d) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (by simpa using Finset.card_le_univ J)) (Real.exp_pos _).le
  have hmul_J := mul_le_mul_of_nonneg_left hwJ_le (add_pos hr hM).le
  have hsub_eq : r * (1 - ∑ j ∈ J, softMinWeight h θ j x) - M * ∑ j ∈ J, softMinWeight h θ j x =
      r - (r + M) * ∑ j ∈ J, softMinWeight h θ j x := by ring
  have hlog_lt : Real.log (((N : ℝ) * (r + M)) / r) < θ * d := by
    rw [thetaStarCore, one_div, inv_mul_lt_iff₀ hd] at hθ_gt; linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hfinal : (r + M) * ((N : ℝ) * Real.exp (-θ * d)) < r := by
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity), div_lt_iff₀ hr] at hexp
    rw [show -θ * d = -(θ * d) by ring, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith
  rw [hw_part] at hI_lower; linarith

omit [FiniteDimensional ℝ E] in
/-- **Tube partition bounds** on compact safe sets under `StrictLieBoundaryOnZeroSet`. -/
theorem exists_epsTube_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} (hcomp : IsCompact (safeSet (pointwiseMin h)))
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i)) (hF : Continuous F)
    (hpos : StrictLieBoundaryOnZeroSet h F) :
    ∃ ε M r d : ℝ, 0 < ε ∧ 0 < M ∧ 0 < r ∧ 0 < d ∧
      ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
        activeSet h x ⊆ I ∧ (∀ i ∈ I, r ≤ lieDeriv F (h i) x) ∧
        (∀ j ∈ Finset.univ \ I, |lieDeriv F (h j) x| ≤ M ∧ d ≤ constraintGap h j x) := by
  have hh_cont : ∀ i : Fin N, Continuous (h i) := fun i ↦ (hh i).continuous
  let S : Set E := safeSet (pointwiseMin h); let Z : Set E := epsTube h 0
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · exact ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
        fun x hx ↦ absurd (by have hmem : x ∈ S := hx.1; rw [hS_empty] at hmem; exact hmem)
          (notMem_empty _)⟩
    · obtain ⟨x_min, hx_min_S, hmin⟩ :=
        hcomp.exists_isMinOn hS_ne (continuous_pointwiseMin hh_cont).continuousOn
      have hm_pos : 0 < pointwiseMin h x_min := lt_of_le_of_ne hx_min_S fun h0 ↦
        absurd (by rw [← hZ_empty]; exact ⟨hx_min_S, h0.symm.le⟩ : x_min ∈ ∅) (notMem_empty _)
      exact ⟨pointwiseMin h x_min / 2, 1, 1, 1, half_pos hm_pos, zero_lt_one, zero_lt_one,
        zero_lt_one, fun x hx ↦ by
          have h1 : pointwiseMin h x_min ≤ pointwiseMin h x := hmin hx.1
          have h2 : pointwiseMin h x ≤ pointwiseMin h x_min / 2 := hx.2
          linarith⟩
  · let K₁ : Set E := epsTube h 1
    have hK₁_comp : IsCompact K₁ := isCompact_epsTube hh_cont hcomp 1
    have hM_ex : ∀ i : Fin N, ∃ Mi : ℝ, ∀ x ∈ K₁, |lieDeriv F (h i) x| ≤ Mi := fun i ↦
      K₁.eq_empty_or_nonempty.elim (fun hemp ↦ ⟨1, fun x hx ↦ by rw [hemp] at hx; exact hx.elim⟩)
        fun hne ↦ let ⟨Mi, hMi⟩ :=
          hK₁_comp.bddAbove_image (continuousOn_lieDeriv (hh i) hF.continuousOn).norm
        ⟨Mi, fun x hx ↦ hMi ⟨x, hx, rfl⟩⟩
    choose Mi hMi using hM_ex
    let M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Mi)
    have hM_bound : ∀ x ∈ K₁, ∀ i : Fin N, |lieDeriv F (h i) x| ≤ M := fun x hx i ↦
      (hMi i x hx).trans ((Finset.le_sup' Mi (Finset.mem_univ i)).trans (le_max_right _ _))
    have hlocal : ∀ z ∈ Z, ∃ (rz dz : ℝ) (Uz : Set E), 0 < rz ∧ 0 < dz ∧ IsOpen Uz ∧ z ∈ Uz ∧
        ∀ x ∈ Uz, (∀ i ∈ activeSet h z, rz ≤ lieDeriv F (h i) x) ∧
          (∀ j ∈ Finset.univ \ activeSet h z, dz < constraintGap h j x) := fun z hz ↦ by
      have hz0 : pointwiseMin h z = 0 := le_antisymm hz.2 hz.1
      let Iz := activeSet h z; let Jz := Finset.univ \ Iz
      let rz0 : ℝ := Iz.inf' (activeSet_nonempty h z) (fun i ↦ lieDeriv F (h i) z)
      have hrz0_pos : 0 < rz0 := (Finset.lt_inf'_iff _).mpr fun i hi ↦ hpos z hz0 i hi
      let rz : ℝ := rz0 / 2
      obtain ⟨dz, hdz_pos, hdz_lt⟩ : ∃ dz : ℝ, 0 < dz ∧ ∀ j ∈ Jz, 2 * dz < constraintGap h j z :=
        Jz.eq_empty_or_nonempty.elim
          (fun hemp ↦ ⟨1, zero_lt_one, fun j hj ↦ absurd (hemp ▸ hj) (Finset.notMem_empty j)⟩)
          fun hne ↦ ⟨Jz.inf' hne (fun j ↦ constraintGap h j z) / 4,
            div_pos ((Finset.lt_inf'_iff _).mpr fun j hj ↦
              (constraintGap_pos_iff_mem_inactiveSet h j z).mpr hj) (by norm_num),
            fun j hj ↦ by
              have hle : Jz.inf' hne (fun k ↦ constraintGap h k z) ≤ constraintGap h j z :=
                Finset.inf'_le (fun k ↦ constraintGap h k z) hj
              have hlt : 0 < Jz.inf' hne (fun k ↦ constraintGap h k z) :=
                (Finset.lt_inf'_iff _).mpr fun k hk ↦
                  (constraintGap_pos_iff_mem_inactiveSet h k z).mpr hk
              linarith⟩
      refine ⟨rz, dz, (⋂ i ∈ Iz, {x : E | rz < lieDeriv F (h i) x}) ∩
          (⋂ j ∈ Jz, {x : E | dz < constraintGap h j x}),
        half_pos hrz0_pos, hdz_pos, (isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const
          (continuousOn_univ.mp (continuousOn_lieDeriv (hh i) hF.continuousOn))).inter
          (isOpen_biInter_finset fun j _ ↦
            isOpen_lt continuous_const (continuous_constraintGap hh_cont j)),
        ⟨mem_iInter₂.mpr fun i hi ↦ by
           have hle : rz0 ≤ lieDeriv F (h i) z := Finset.inf'_le (fun k ↦ lieDeriv F (h k) z) hi
           dsimp [rz]; linarith,
         mem_iInter₂.mpr fun j hj ↦ (by linarith : dz < 2 * dz).trans (hdz_lt j hj)⟩,
        fun x hx ↦ ⟨fun i hi ↦ (mem_iInter₂.mp hx.1 i hi).le, fun j hj ↦ mem_iInter₂.mp hx.2 j hj⟩⟩
    choose! rz dz Uz hrz_pos hdz_pos hUz_open hz_Uz hx_Uz using hlocal
    obtain ⟨s, hsZ, hs_fin, hs_cov⟩ :=
      (isCompact_epsTube hh_cont hcomp 0).elim_finite_subcover_image
      hUz_open fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, hz_Uz z hz⟩
    let Fcov : Finset E := hs_fin.toFinset
    have hFcov_Z : ∀ z ∈ Fcov, z ∈ Z := fun z hz ↦ hsZ (hs_fin.mem_toFinset.mp hz)
    have hFcov_ne : Fcov.Nonempty := let ⟨z₀, hz₀⟩ := hZ_ne
      let ⟨z, hzs, _⟩ := mem_iUnion₂.mp (hs_cov hz₀); ⟨z, hs_fin.mem_toFinset.mpr hzs⟩
    let r : ℝ := Fcov.inf' hFcov_ne rz; let d : ℝ := Fcov.inf' hFcov_ne dz
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hFcov_ne).mpr fun z hz ↦ hrz_pos z (hFcov_Z z hz)
    have hd_pos : 0 < d := (Finset.lt_inf'_iff hFcov_ne).mpr fun z hz ↦ hdz_pos z (hFcov_Z z hz)
    let U : Set E := ⋃ z ∈ Fcov, Uz z
    obtain ⟨ε, hε_pos, hε_le_one, hε_sub⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ epsTube h ε ⊆ U := by
      rcases (K₁ \ U).eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, le_rfl, fun x hx ↦ by_contra fun hxU ↦
          by have hmem : x ∈ K₁ \ U := ⟨hx, hxU⟩; rw [hemp] at hmem; exact hmem⟩
      · obtain ⟨x_rem, hx_rem, hmin⟩ := (hK₁_comp.diff (isOpen_biUnion fun z hz ↦
          hUz_open z (hFcov_Z z hz))).exists_isMinOn
            hne (continuous_pointwiseMin hh_cont).continuousOn
        have hm_pos : 0 < pointwiseMin h x_rem := lt_of_le_of_ne hx_rem.1.1 fun h0 ↦ hx_rem.2 <|
          let ⟨z, hzs, hxU⟩ := mem_iUnion₂.mp (hs_cov ⟨hx_rem.1.1, h0.symm.le⟩)
          mem_iUnion₂.mpr ⟨z, hs_fin.mem_toFinset.mpr hzs, hxU⟩
        exact ⟨min 1 (pointwiseMin h x_rem / 2), lt_min zero_lt_one (half_pos hm_pos),
          min_le_left _ _, fun x hx ↦ by_contra fun hxU ↦ by
            have h1 : pointwiseMin h x_rem ≤ pointwiseMin h x :=
              hmin ⟨⟨hx.1, hx.2.trans (min_le_left _ _)⟩, hxU⟩
            have h2 : pointwiseMin h x ≤ pointwiseMin h x_rem / 2 :=
              hx.2.trans (min_le_right _ _)
            linarith⟩
    refine ⟨ε, M, r, d, hε_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hr_pos, hd_pos,
      fun x hx ↦ ?_⟩
    obtain ⟨z, hzF, hxUz⟩ := mem_iUnion₂.mp (hε_sub hx)
    have hx_b := hx_Uz z (hFcov_Z z hzF) x hxUz
    have hr_le : r ≤ rz z := Finset.inf'_le rz hzF; have hd_le : d ≤ dz z := Finset.inf'_le dz hzF
    refine ⟨activeSet h z, fun i hi ↦ by_contra fun hi_not ↦ ?_,
      fun i hi ↦ hr_le.trans (hx_b.1 i hi),
      fun j hj ↦ ⟨hM_bound x ⟨hx.1, hx.2.trans hε_le_one⟩ j, hd_le.trans (le_of_lt (hx_b.2 j hj))⟩⟩
    linarith [(constraintGap_eq_zero_iff h i x).mpr hi, lt_of_lt_of_le hd_pos
      (hd_le.trans (le_of_lt (hx_b.2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not⟩))))]

/-- **Threshold CBF certification from tube partition bounds**. -/
theorem isCBF_softMin_of_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {ε M r d : ℝ}
    (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact (safeSet (pointwiseMin h))) (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r)
    (hd : 0 < d) (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧ (∀ i ∈ I, r ≤ lieDeriv F (h i) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv F (h j) x| ≤ M ∧ d ≤ constraintGap h j x)) :
    ∀ θ > thetaStarCompact N ε r M d, IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) := by
  intro θ hθ_gt
  have hθ_pos : 0 < θ :=
    (thetaStarCompact_pos (Nat.succ_le_of_lt (NeZero.pos N)) hr hM hd).trans hθ_gt
  have hsoft_c1 : ContDiff ℝ 1 (softMin h θ) := contDiff_softMin hh hθ_pos.ne'
  have hlie_zero : ∀ x : E, softMin h θ x = 0 → 0 < lieDeriv F (softMin h θ) x := fun x hx0 ↦ by
    obtain ⟨I, _, hI, hJ⟩ := hbounds x (mem_epsTube_of_softMin_eq_zero hε hθ_pos
      ((le_max_left (Real.log N / ε) (thetaStarCore N r M d)).trans hθ_gt.le) hx0)
    exact lieDeriv_softMin_pos_of_partitionBounds hr hM hd hθ_pos
      ((le_max_right (Real.log N / ε) (thetaStarCore N r M d)).trans_lt hθ_gt)
      (fun i ↦ (hh i).differentiable one_ne_zero x) hI hJ
  have hsoft_comp : IsCompact (safeSet (softMin h θ)) := hcomp.of_isClosed_subset
    (isClosed_safeSet hsoft_c1.continuous) (softMinSet_subset_pointwiseSafeSet hθ_pos h)
  have hss := isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet hF hsoft_c1 hsoft_comp hlie_zero
  exact converse_compact hsoft_comp hsoft_c1 (isRegularValue_zero_of_lieDeriv_pos_zeroSet hlie_zero)
    (fun _ ↦ ()) (fun _ _ ↦ mem_univ ()) hF.continuous.continuousOn hss.isLocalSafe

/-- **Uniform compact soft-min CBF certification (closed-loop)**. -/
theorem isCBF_softMin_compact {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact (safeSet (pointwiseMin h))) (hpos : StrictLieBoundaryOnZeroSet h F) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star, IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) := by
  obtain ⟨ε, M, r, d, hε, hM, hr, hd, hbounds⟩ :=
    exists_epsTube_partitionBounds hcomp hh hF.continuous hpos
  exact ⟨thetaStarCompact N ε r M d,
    thetaStarCompact_pos (Nat.succ_le_of_lt (NeZero.pos N)) hr hM hd,
    isCBF_softMin_of_partitionBounds hF hh hcomp hε hM hr hd hbounds⟩

/-- **Uniform compact soft-min CBF certification (open-loop control system)**. -/
theorem isCBF_softMin_compact_openLoop {U : Type*} {N : ℕ} [NeZero N]
    {f : E → U → E} {Uset : Set U} {k : E → U} {h : Fin N → E → ℝ}
    (hF : LocallyLipschitz (fun x ↦ f x (k x))) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact (safeSet (pointwiseMin h)))
    (hk_mem : ∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset)
    (hpos : StrictLieBoundaryOnZeroSet h (fun x ↦ f x (k x))) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star, IsCBF f Uset (softMin h θ) := by
  obtain ⟨θ_star, hθ_pos, hcl⟩ := isCBF_softMin_compact hF hh hcomp hpos
  refine ⟨θ_star, hθ_pos, fun θ hθ ↦ ?_⟩
  rcases isCBF_iff.mp (hcl θ hθ) with ⟨hsoft_c1, α, hα, hspec⟩
  exact isCBF_iff.mpr ⟨hsoft_c1, α, hα, fun x hx ε' hε' ↦ let ⟨_, _, hlt⟩ := hspec x hx ε' hε'
    ⟨k x, hk_mem x (softMinSet_subset_pointwiseSafeSet (hθ_pos.trans hθ) h hx), hlt⟩⟩
end CompactThreshold
section Witness
private lemma inner_grad_one_sub_normSq (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y 0 ^ 2 + y 1 ^ 2)) x, v⟫_ℝ =
      -(2 * x 0 * v 0 + 2 * x 1 * v 1) := by
  rw [inner_gradient_left]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0_eq : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 = p0 z := fun _ ↦ rfl
  have hp1_eq : ∀ z : EuclideanSpace ℝ (Fin 2), z 1 = p1 z := fun _ ↦ rfl
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y 0 ^ 2 + y 1 ^ 2))
      (-((2 * x 0) • p0 + (2 * x 1) • p1)) x := by
    have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) ((2 * x 0) • p0) x :=
      ((p0.hasFDerivAt (x := x)).pow 2).congr_fderiv
        (by ext w; simp only [smul_apply, smul_eq_mul, hp0_eq]; ring)
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) ((2 * x 1) • p1) x :=
      ((p1.hasFDerivAt (x := x)).pow 2).congr_fderiv
        (by ext w; simp only [smul_apply, smul_eq_mul, hp1_eq]; ring)
    exact ((hasFDerivAt_const (1 : ℝ) x).sub (hd0.add hd1)).congr_fderiv (by ext w; simp [p0, p1])
  rw [hd.fderiv]; simp [p0, p1]

/-- **Non-degenerate witness for `isCBF_softMin_compact`** on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_softMin_compact_fin2 :
    let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2), fun x ↦ 1 / 2 + x 0]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 + 1 / 4, -x 1]
    (∀ i : Fin 2, ContDiff ℝ 1 (h i)) ∧ ContDiff ℝ 1 F ∧
    IsCompact (safeSet (pointwiseMin h)) ∧ (safeSet (pointwiseMin h)).Nonempty ∧
    StrictLieBoundaryOnZeroSet h F ∧
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star, IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) := by
  let h : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2), fun x ↦ 1 / 2 + x 0]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![-x 0 + 1 / 4, -x 1]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (𝕜 := ℝ) (n := (1 : ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (𝕜 := ℝ) (n := (1 : ℕ∞))
  have hh : ∀ i : Fin 2, ContDiff ℝ 1 (h i) := fun i ↦ by
    fin_cases i
    · exact contDiff_const.sub ((hp0.pow 2).add (hp1.pow 2))
    · exact contDiff_const.add hp0
  have hF : ContDiff ℝ 1 F := by
    rw [show F = fun x ↦ (-x 0 + 1 / 4) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (-x 1) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) from by
      ext x i; fin_cases i <;> simp [F]]
    exact ((hp0.neg.add contDiff_const).smul contDiff_const).add (hp1.neg.smul contDiff_const)
  have hsafe_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ safeSet (pointwiseMin h) ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ -1 / 2 ≤ x 0 := fun x ↦ by
    rw [mem_safeSet_iff, le_pointwiseMin_iff]
    refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> dsimp [h] <;> linarith⟩
    · have h0 := hx 0; dsimp [h] at h0; linarith
    · have h1 := hx 1; dsimp [h] at h1; linarith
  have hcomp : IsCompact (safeSet (pointwiseMin h)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
      (isClosed_pointwiseSafeSet fun i ↦ (hh i).continuous) fun x hx ↦
      mem_closedBall_zero_iff.mpr <| by
        have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simpa [Real.norm_eq_abs, sq_abs] using ((hsafe_iff x).mp hx).1
        nlinarith [norm_nonneg x]
  have hne : (safeSet (pointwiseMin h)).Nonempty :=
    ⟨0, (hsafe_iff 0).mpr ⟨by norm_num, by norm_num⟩⟩
  have hgrad1 : ∀ x v : EuclideanSpace ℝ (Fin 2), ⟪gradient (h 1) x, v⟫_ℝ = v 0 := fun x v ↦ by
    rw [inner_gradient_left]
    have hd1 : HasFDerivAt (h 1) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_add (1 / 2 : ℝ)
    rw [hd1.fderiv]; rfl
  have hpos : StrictLieBoundaryOnZeroSet h F := fun x hx i hi ↦ by
    have hi_eq : h i x = 0 := by rw [← hx]; exact (mem_activeSet_iff h x i).mp hi
    fin_cases i
    · have hh0 : h 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (y 0 ^ 2 + y 1 ^ 2) := rfl
      change 0 < lieDeriv F (h 0) x
      rw [lieDeriv_eq_inner_gradient, hh0, inner_grad_one_sub_normSq]
      have : x 0 ^ 2 + x 1 ^ 2 = 1 := by dsimp [h] at hi_eq; linarith
      change 0 < -(2 * x 0 * (-x 0 + 1 / 4) + 2 * x 1 * -x 1); nlinarith
    · change 0 < lieDeriv F (h 1) x
      rw [lieDeriv_eq_inner_gradient, hgrad1]
      have : x 0 = -1 / 2 := by dsimp [h] at hi_eq; linarith
      change 0 < -x 0 + 1 / 4; linarith
  exact ⟨hh, hF, hcomp, hne, hpos, isCBF_softMin_compact hF.locallyLipschitz hh hcomp hpos⟩
end Witness
end Dynamics
