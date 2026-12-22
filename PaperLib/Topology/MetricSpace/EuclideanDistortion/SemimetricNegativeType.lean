module

public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Semimetric $p$-Negative Type and Bi-Lipschitz Distortion

This module generalizes $p$-negative type, strict $p$-negative type, Schoenberg's Hilbert
embedding theorem, Deza–Maehara–Weston positivity, Li–Weston strictness, and bi-Lipschitz
distortion from `[PseudoMetricSpace X]` and `[MetricSpace X]` to arbitrary semimetrics
`d : X → X → ℝ` satisfying `Metric.IsSemimetric d`, where $(X, d^{p/2})$ can fail the triangle
inequality for $p > 2$.

## Main declarations

* `Metric.semimetricDistPow`, `Metric.semimetricDistPow_def`, `Metric.semimetricDistPow_self`,
  `Metric.semimetricDistPow_one`, `Metric.IsSemimetric.semimetricDistPow`,
  `Metric.semimetricDistPow_dist_eq_distPow`: semimetric $p$-th power $d(x, y)^p$ with the
  convention $0^0 = 0$.
* `Metric.semimetricPDistLin`, `Metric.ofLp_semimetricPDistLin_apply`,
  `Metric.inner_semimetricPDistLin_self`, `Metric.inner_semimetricPDistLin_extendZero`,
  `Metric.continuous_semimetricPDistQuad`, `Metric.continuous_inner_semimetricPDistLin_self_left`:
  distance operator and quadratic form on `EuclideanSpace ℝ X`.
* `Metric.IsSemimetricPNegativeType`, `Metric.IsSemimetricStrictPNegativeType`,
  `Metric.isSemimetricPNegativeType_fintype_iff`,
  `Metric.isSemimetricStrictPNegativeType_fintype_iff`,
  `Metric.isSemimetricPNegativeType_iff_isConditionallyNegDef`,
  `Metric.IsSemimetric.isSemimetricStrictPNegativeType_zero`,
  `Metric.IsSemimetric.isSemimetricPNegativeType_of_card_le_two`,
  `Metric.IsSemimetric.isSemimetricStrictPNegativeType_of_card_le_two`,
  `Metric.supremalSemimetricPNegativeType`,
  `Metric.isOpen_setOf_isSemimetricStrictPNegativeType`,
  `Metric.IsSemimetric.exists_pos_isSemimetricStrictPNegativeType`,
  `Metric.IsSemimetric.supremalSemimetricPNegativeType_pos`,
  `Metric.not_isSemimetricStrictPNegativeType_supremal`:
  semimetric negative type, strictness, supremal exponent, openness, and DMW positivity.
* `Metric.IsSemimetric.isSemimetricPNegativeType_iff_exists_hilbert_embedding`,
  `Metric.IsSemimetric.isSemimetricPNegativeType_mono`,
  `Metric.IsSemimetric.isSemimetricStrictPNegativeType_of_lt`:
  Schoenberg embedding, downward monotonicity, and Li–Weston strictness for semimetrics.
* `Metric.HasSemimetricDistortion`, `Metric.semimetricDistortion`,
  `Metric.hasSemimetricDistortion_of_semimetricDistortion_le`,
  `Metric.hasSemimetricDistortion_toReal_semimetricDistortion`,
  `Metric.infSemimetricDistortion`, `Metric.infEuclideanDistortion`,
  `Metric.infFiniteEuclideanDistortion`,
  `Metric.infEuclideanDistortion_le_infFiniteEuclideanDistortion`,
  `Metric.infFiniteEuclideanDistortion_antitone`:
  scale-invariant semimetric bi-Lipschitz distortion and optimal Euclidean distortion invariants.

## References

* Gavin Robertson, *Negative type and bi-lipschitz embeddings into Hilbert space*,
  arXiv:2309.16070 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Metric

universe u

/-! ### Semimetric $p$-th Power -/

section SemimetricDistPow

variable {X : Type*}

/-- The semimetric $p$-th power $d(x, y)^p$ with the distance-geometry convention $0^0 = 0$: equal
to $0$ when $d(x, y) = 0$ and $d(x, y)^p$ otherwise. -/
noncomputable def semimetricDistPow (d : X → X → ℝ) (p : ℝ) (x y : X) : ℝ :=
  if d x y = 0 then 0 else d x y ^ p

/-- Definitional unfolding of `Metric.semimetricDistPow`. -/
theorem semimetricDistPow_def (d : X → X → ℝ) (p : ℝ) (x y : X) :
    semimetricDistPow d p x y = if d x y = 0 then 0 else d x y ^ p := by rfl

/-- `Metric.semimetricDistPow d p` vanishes wherever $d(x, y) = 0$. -/
theorem semimetricDistPow_eq_zero_of_eq_zero {d : X → X → ℝ} {p : ℝ} {x y : X} (h : d x y = 0) :
    semimetricDistPow d p x y = 0 := by
  simp [semimetricDistPow_def, h]

/-- `Metric.semimetricDistPow d p` vanishes on the diagonal whenever $d(x, x) = 0$. -/
@[simp, grind =]
theorem semimetricDistPow_self {d : X → X → ℝ} {p : ℝ} {x : X} (h : d x x = 0) :
    semimetricDistPow d p x x = 0 :=
  semimetricDistPow_eq_zero_of_eq_zero h

/-- When $d(x, y) \neq 0$, `Metric.semimetricDistPow d p x y` agrees with `d x y ^ p`. -/
theorem semimetricDistPow_of_ne_zero {d : X → X → ℝ} {p : ℝ} {x y : X} (h : d x y ≠ 0) :
    semimetricDistPow d p x y = d x y ^ p := by
  simp [semimetricDistPow_def, h]

/-- For $p > 0$, `Metric.semimetricDistPow d p x y` agrees unconditionally with `d x y ^ p`. -/
theorem semimetricDistPow_of_pos {d : X → X → ℝ} {p : ℝ} (hp : 0 < p) (x y : X) :
    semimetricDistPow d p x y = d x y ^ p := by
  by_cases h : d x y = 0
  · rw [semimetricDistPow_eq_zero_of_eq_zero h, h, Real.zero_rpow hp.ne']
  · exact semimetricDistPow_of_ne_zero h

/-- At $p = 1$, `Metric.semimetricDistPow d 1 x y` recovers $d(x, y)$. -/
@[simp, grind =]
theorem semimetricDistPow_one (d : X → X → ℝ) (x y : X) :
    semimetricDistPow d 1 x y = d x y := by
  rw [semimetricDistPow_of_pos one_pos, Real.rpow_one]

/-- When $d(x, y) \neq 0$, `Metric.semimetricDistPow d 0 x y = 1`. -/
theorem semimetricDistPow_zero_of_ne_zero {d : X → X → ℝ} {x y : X} (h : d x y ≠ 0) :
    semimetricDistPow d 0 x y = 1 := by
  rw [semimetricDistPow_of_ne_zero h, Real.rpow_zero]

/-- Symmetry of `Metric.semimetricDistPow` when $d$ is symmetric. -/
theorem semimetricDistPow_comm {d : X → X → ℝ} (hcomm : ∀ x y, d x y = d y x) (p : ℝ) (x y : X) :
    semimetricDistPow d p x y = semimetricDistPow d p y x := by
  simp only [semimetricDistPow_def, hcomm x y]

/-- Nonnegativity of `Metric.semimetricDistPow d p x y` whenever $0 \le d(x, y)$. -/
theorem semimetricDistPow_nonneg {d : X → X → ℝ} {x y : X} (h : 0 ≤ d x y) (p : ℝ) :
    0 ≤ semimetricDistPow d p x y := by
  rw [semimetricDistPow_def]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg h p

/-- Iterated power law $(d(x, y)^p)^\alpha = d(x, y)^{p\alpha}$ for $\alpha > 0$ when
$0 \le d(x, y)$. -/
theorem semimetricDistPow_rpow {d : X → X → ℝ} (p : ℝ) {α : ℝ} (hα : 0 < α) {x y : X}
    (h : 0 ≤ d x y) : semimetricDistPow d p x y ^ α = semimetricDistPow d (p * α) x y := by
  by_cases h0 : d x y = 0
  · rw [semimetricDistPow_eq_zero_of_eq_zero h0, semimetricDistPow_eq_zero_of_eq_zero h0,
      Real.zero_rpow hα.ne']
  · rw [semimetricDistPow_of_ne_zero h0, semimetricDistPow_of_ne_zero h0, ← Real.rpow_mul h]

/-- Squaring `Metric.semimetricDistPow d (p / 2) x y` recovers `Metric.semimetricDistPow d p x y`
when $0 \le d(x, y)$. -/
theorem semimetricDistPow_div_two_sq {d : X → X → ℝ} (p : ℝ) {x y : X} (h : 0 ≤ d x y) :
    semimetricDistPow d (p / 2) x y ^ 2 = semimetricDistPow d p x y := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, semimetricDistPow_rpow (p / 2) two_pos h,
    div_mul_cancel₀ _ two_ne_zero]

/-- For fixed $x, y \in X$, the map $p \mapsto \mathrm{semimetricDistPow}\ d\ p\ x\ y$ is
continuous on $\mathbb{R}$. -/
theorem continuous_semimetricDistPow_left (d : X → X → ℝ) (x y : X) :
    Continuous (fun p : ℝ ↦ semimetricDistPow d p x y) := by
  by_cases h : d x y = 0
  · simpa only [semimetricDistPow_eq_zero_of_eq_zero h] using continuous_const
  · simpa only [semimetricDistPow_of_ne_zero h] using Real.continuous_const_rpow h

/-- For any semimetric $d$ on $X$ and any exponent $p \in \mathbb{R}$,
`Metric.semimetricDistPow d p` is a semimetric on $X$. -/
theorem IsSemimetric.semimetricDistPow {d : X → X → ℝ} (hd : IsSemimetric d) (p : ℝ) :
    IsSemimetric (_root_.Metric.semimetricDistPow d p) := by
  refine isSemimetric_iff.mpr ⟨fun x y ↦ semimetricDistPow_nonneg (hd.nonneg x y) p,
    fun x y ↦ ⟨fun h0 ↦ ?_, fun hxy ↦ ?_⟩, fun x y ↦ semimetricDistPow_comm hd.comm p x y⟩
  · by_contra hne
    have hpos : 0 < _root_.Metric.semimetricDistPow d p x y := by
      rw [semimetricDistPow_of_ne_zero (hd.pos_of_ne hne).ne']
      exact Real.rpow_pos_of_pos (hd.pos_of_ne hne) p
    exact hpos.ne' h0
  · subst hxy; exact semimetricDistPow_self (hd.self x)

/-- On any pseudometric space $X$, `Metric.semimetricDistPow dist p` coincides with
`Metric.distPow p`. -/
theorem semimetricDistPow_dist_eq_distPow {X : Type*} [PseudoMetricSpace X] (p : ℝ) :
    semimetricDistPow (dist : X → X → ℝ) p = distPow p := by
  ext x y; rw [semimetricDistPow_def, distPow_def]

end SemimetricDistPow

/-! ### Semimetric Distance Linear Operator `semimetricPDistLin` -/

section SemimetricPDistLin

/-- The Euclidean linear operator $\xi \mapsto D_{d, p} \xi$ on `EuclideanSpace ℝ X`
associated with `(semimetricDistPow d p x y)`, constructed without `[DecidableEq X]`. -/
noncomputable def semimetricPDistLin {X : Type*} (d : X → X → ℝ) (p : ℝ) [Fintype X] :
    EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X :=
  (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm.toLinearMap.comp
    ((Matrix.of (semimetricDistPow d p)).mulVecLin.comp
      (WithLp.linearEquiv 2 ℝ (X → ℝ)).toLinearMap)

/-- Definitional unfolding of `Metric.semimetricPDistLin`. -/
theorem semimetricPDistLin_def {X : Type*} (d : X → X → ℝ) (p : ℝ) [Fintype X] :
    semimetricPDistLin d p =
      (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm.toLinearMap.comp
        ((Matrix.of (semimetricDistPow d p)).mulVecLin.comp
          (WithLp.linearEquiv 2 ℝ (X → ℝ)).toLinearMap) := by rfl

section Fintype
variable {X : Type*} [Fintype X]

/-- Coordinatewise evaluation of `Metric.semimetricPDistLin d p ξ`. -/
@[simp, grind =]
theorem ofLp_semimetricPDistLin_apply (d : X → X → ℝ) (p : ℝ) (ξ : EuclideanSpace ℝ X) (x : X) :
    (semimetricPDistLin d p ξ).ofLp x = ∑ y : X, semimetricDistPow d p x y * ξ.ofLp y := by
  simp [semimetricPDistLin_def, Matrix.mulVec, dotProduct]

/-- Bilinear expansion of $\langle D_{d, p} \xi, \eta \rangle$ over $X \times X$. -/
theorem inner_semimetricPDistLin_eq_sum (d : X → X → ℝ) (p : ℝ) (ξ η : EuclideanSpace ℝ X) :
    ⟪semimetricPDistLin d p ξ, η⟫_ℝ =
      ∑ x : X, ∑ y : X, semimetricDistPow d p x y * ξ.ofLp y * η.ofLp x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_trivial, ofLp_semimetricPDistLin_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Quadratic form expansion
$\langle D_{d, p} \xi, \xi \rangle = \sum_{x, y} d(x, y)^p \xi_x \xi_y$. -/
theorem inner_semimetricPDistLin_self (d : X → X → ℝ) (p : ℝ) (ξ : EuclideanSpace ℝ X) :
    ⟪semimetricPDistLin d p ξ, ξ⟫_ℝ =
      ∑ x : X, ∑ y : X, semimetricDistPow d p x y * ξ.ofLp x * ξ.ofLp y := by
  rw [inner_semimetricPDistLin_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Self-adjointness of `Metric.semimetricPDistLin d p` when $d$ is symmetric. -/
theorem inner_semimetricPDistLin_left_eq_right {d : X → X → ℝ}
    (hcomm : ∀ x y, d x y = d y x) (p : ℝ) (ξ η : EuclideanSpace ℝ X) :
    ⟪semimetricPDistLin d p ξ, η⟫_ℝ = ⟪ξ, semimetricPDistLin d p η⟫_ℝ := by
  rw [inner_semimetricPDistLin_eq_sum, real_inner_comm, inner_semimetricPDistLin_eq_sum,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    rw [semimetricDistPow_comm hcomm p y x]; ring

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of $p \mapsto \langle D_{d, p} \xi, \xi \rangle$ on $\mathbb{R}$ for fixed
$\xi \in \mathbb{R}^X$. -/
theorem continuous_inner_semimetricPDistLin_self_left (d : X → X → ℝ) (ξ : EuclideanSpace ℝ X) :
    Continuous (fun p : ℝ ↦ ⟪semimetricPDistLin d p ξ, ξ⟫_ℝ) := by
  simp_rw [inner_semimetricPDistLin_self]
  exact continuous_sum _ fun x _ ↦ continuous_sum _ fun y _ ↦
    ((continuous_semimetricDistPow_left d x y).mul continuous_const).mul continuous_const

/-- Joint continuity of the quadratic form $(p, \xi) \mapsto \langle D_{d, p} \xi, \xi \rangle$ on
$\mathbb{R} \times \mathbb{R}^X$. -/
theorem continuous_semimetricPDistQuad (d : X → X → ℝ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ X ↦ ⟪semimetricPDistLin d q.1 q.2, q.2⟫_ℝ) := by
  simp_rw [inner_semimetricPDistLin_self]
  refine continuous_sum _ fun x _ ↦ continuous_sum _ fun y _ ↦ ?_
  have hx : Continuous (fun q : ℝ × EuclideanSpace ℝ X ↦ q.2.ofLp x) :=
    (PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) x).comp continuous_snd
  have hy : Continuous (fun q : ℝ × EuclideanSpace ℝ X ↦ q.2.ofLp y) :=
    (PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) y).comp continuous_snd
  exact (((continuous_semimetricDistPow_left d x y).comp continuous_fst).mul hx).mul hy

/-- Restriction identity: evaluating $\langle D_{d, p} \tilde{\xi}, \tilde{\xi} \rangle$ on the
zero-extension $\tilde{\xi} = \mathrm{extendZero}(s, \xi)$ recovers the subspace quadratic form on
$s$. -/
theorem inner_semimetricPDistLin_extendZero (d : X → X → ℝ) (s : Finset X) (p : ℝ)
    (ξ : EuclideanSpace ℝ s) :
    ⟪semimetricPDistLin d p (EuclideanSpace.extendZero s ξ),
      EuclideanSpace.extendZero s ξ⟫_ℝ =
      ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ := by
  classical
  let extξ := EuclideanSpace.extendZero s ξ
  rw [inner_semimetricPDistLin_self, inner_semimetricPDistLin_self]
  have hsub₁ : (∑ x ∈ s, ∑ y : X, semimetricDistPow d p x y * extξ.ofLp x * extξ.ofLp y) =
      ∑ x : X, ∑ y : X, semimetricDistPow d p x y * extξ.ofLp x * extξ.ofLp y :=
    Finset.sum_subset s.subset_univ fun x _ hx ↦ by
      simp [extξ, EuclideanSpace.ofLp_extendZero_of_notMem ξ hx]
  rw [← hsub₁, ← Finset.sum_attach s, Finset.sum_coe_sort_eq_attach]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsub₂ : (∑ y ∈ s, semimetricDistPow d p x.val y * extξ.ofLp x.val * extξ.ofLp y) =
      ∑ y : X, semimetricDistPow d p x.val y * extξ.ofLp x.val * extξ.ofLp y :=
    Finset.sum_subset s.subset_univ fun y _ hy ↦ by
      simp [extξ, EuclideanSpace.ofLp_extendZero_of_notMem ξ hy]
  rw [← hsub₂, ← Finset.sum_attach s, Finset.sum_coe_sort_eq_attach]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [extξ, EuclideanSpace.ofLp_extendZero_of_mem ξ x.property,
    EuclideanSpace.ofLp_extendZero_of_mem ξ y.property]; rfl

end Fintype

end SemimetricPDistLin

/-! ### Semimetric $p$-Negative Type, Strictness, and Supremal Exponent -/

section SemimetricNegativeType

/-- A binary function $d : X \to X \to \mathbb{R}$ is of **semimetric $p$-negative type** if
every finite subset $s \subseteq X$ and every zero-sum vector $\xi \in F_0(s)$ satisfy
$\langle D_{d, p} \xi, \xi \rangle \le 0$. -/
def IsSemimetricPNegativeType {X : Type*} (d : X → X → ℝ) (p : ℝ) : Prop :=
  ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
    ξ ∈ EuclideanSpace.zeroSumSubmodule s →
      ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ ≤ 0

/-- A binary function $d : X \to X \to \mathbb{R}$ is of **strict semimetric $p$-negative type**
if every finite subset $s \subseteq X$ and every nonzero zero-sum vector
$\xi \in F_0(s) \setminus \{0\}$ satisfy $\langle D_{d, p} \xi, \xi \rangle < 0$. -/
def IsSemimetricStrictPNegativeType {X : Type*} (d : X → X → ℝ) (p : ℝ) : Prop :=
  ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
    ξ ∈ EuclideanSpace.zeroSumSubmodule s → ξ ≠ 0 →
      ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ < 0

/-- Definitional unfolding of `Metric.IsSemimetricPNegativeType`. -/
theorem isSemimetricPNegativeType_def {X : Type*} (d : X → X → ℝ) (p : ℝ) :
    IsSemimetricPNegativeType d p =
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s →
          ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ ≤ 0 := by rfl

/-- Characterization of `Metric.IsSemimetricPNegativeType` over finite subsets. -/
@[simp, grind =]
theorem isSemimetricPNegativeType_iff {X : Type*} {d : X → X → ℝ} {p : ℝ} :
    IsSemimetricPNegativeType d p ↔
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s →
          ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ ≤ 0 := by rfl

/-- Definitional unfolding of `Metric.IsSemimetricStrictPNegativeType`. -/
theorem isSemimetricStrictPNegativeType_def {X : Type*} (d : X → X → ℝ) (p : ℝ) :
    IsSemimetricStrictPNegativeType d p =
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s → ξ ≠ 0 →
          ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ < 0 := by rfl

/-- Characterization of `Metric.IsSemimetricStrictPNegativeType` over finite subsets. -/
@[simp, grind =]
theorem isSemimetricStrictPNegativeType_iff {X : Type*} {d : X → X → ℝ} {p : ℝ} :
    IsSemimetricStrictPNegativeType d p ↔
      ∀ (s : Finset X) (ξ : EuclideanSpace ℝ s),
        ξ ∈ EuclideanSpace.zeroSumSubmodule s → ξ ≠ 0 →
          ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ < 0 := by rfl

/-- Strict semimetric $p$-negative type implies semimetric $p$-negative type. -/
theorem IsSemimetricStrictPNegativeType.isSemimetricPNegativeType {X : Type*} {d : X → X → ℝ}
    {p : ℝ} (h : IsSemimetricStrictPNegativeType d p) : IsSemimetricPNegativeType d p :=
  fun s ξ hξ ↦ by
    rcases eq_or_ne ξ 0 with rfl | hne
    · simp
    · exact (h s ξ hξ hne).le

/-- On a finite type $X$, semimetric $p$-negative type is equivalent to
$\langle D_{d, p} \xi, \xi \rangle \le 0$ for all $\xi \in F_0(X)$. -/
theorem isSemimetricPNegativeType_fintype_iff {X : Type*} [Fintype X] {d : X → X → ℝ} {p : ℝ} :
    IsSemimetricPNegativeType d p ↔
      ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ⟪semimetricPDistLin d p ξ, ξ⟫_ℝ ≤ 0 := by
  refine ⟨fun h ξ hξ ↦ ?_, fun h s ξ hξ ↦ ?_⟩
  · let ξ' : EuclideanSpace ℝ (Finset.univ : Finset X) := WithLp.toLp 2 fun x ↦ ξ.ofLp x.val
    have hext : EuclideanSpace.extendZero Finset.univ ξ' = ξ := by
      ext x; exact EuclideanSpace.ofLp_extendZero_of_mem ξ' (Finset.mem_univ x)
    have hξ' : ξ' ∈ EuclideanSpace.zeroSumSubmodule (Finset.univ : Finset X) := by
      rwa [← EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff, hext]
    simpa only [← inner_semimetricPDistLin_extendZero d Finset.univ p ξ', hext] using
      h Finset.univ ξ' hξ'
  · rw [← inner_semimetricPDistLin_extendZero d s p ξ]
    exact h _ ((EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff s ξ).mpr hξ)

/-- On a finite type $X$, strict semimetric $p$-negative type is equivalent to
$\langle D_{d, p} \xi, \xi \rangle < 0$ for all nonzero $\xi \in F_0(X)$. -/
theorem isSemimetricStrictPNegativeType_fintype_iff {X : Type*} [Fintype X] {d : X → X → ℝ}
    {p : ℝ} :
    IsSemimetricStrictPNegativeType d p ↔
      ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 → ⟪semimetricPDistLin d p ξ, ξ⟫_ℝ < 0 := by
  refine ⟨fun h ξ hξ hne ↦ ?_, fun h s ξ hξ hne ↦ ?_⟩
  · let ξ' : EuclideanSpace ℝ (Finset.univ : Finset X) := WithLp.toLp 2 fun x ↦ ξ.ofLp x.val
    have hext : EuclideanSpace.extendZero Finset.univ ξ' = ξ := by
      ext x; exact EuclideanSpace.ofLp_extendZero_of_mem ξ' (Finset.mem_univ x)
    have hξ' : ξ' ∈ EuclideanSpace.zeroSumSubmodule (Finset.univ : Finset X) := by
      rwa [← EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff, hext]
    have hne' : ξ' ≠ 0 := fun h0 ↦ hne (by rw [← hext, h0, EuclideanSpace.extendZero_zero])
    simpa only [← inner_semimetricPDistLin_extendZero d Finset.univ p ξ', hext] using
      h Finset.univ ξ' hξ' hne'
  · rw [← inner_semimetricPDistLin_extendZero d s p ξ]
    exact h _ ((EuclideanSpace.extendZero_mem_zeroSumSubmodule_iff s ξ).mpr hξ)
      ((EuclideanSpace.extendZero_eq_zero_iff s ξ).not.mpr hne)

/-- A symmetric function $d : X \to X \to \mathbb{R}$ has semimetric $p$-negative type if and
only if the kernel $(x, y) \mapsto \mathrm{semimetricDistPow}\ d\ p\ x\ y$ is conditionally negative
definite (`TauCeti.IsConditionallyNegDef`). -/
theorem isSemimetricPNegativeType_iff_isConditionallyNegDef {X : Type*} {d : X → X → ℝ}
    (hcomm : ∀ x y, d x y = d y x) {p : ℝ} :
    IsSemimetricPNegativeType d p ↔ TauCeti.IsConditionallyNegDef (semimetricDistPow d p) := by
  refine ⟨fun h ↦ TauCeti.isConditionallyNegDef_iff.mpr
      ⟨semimetricDistPow_comm hcomm p, fun n x c hc ↦ ?_⟩,
    fun hK s ξ hξ ↦ ?_⟩
  · classical
    let s : Finset X := Finset.univ.image x
    let g : X → ℝ := fun z ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z), c i
    let ξ : EuclideanSpace ℝ s := WithLp.toLp 2 fun u : s ↦ g u.val
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ∈ s := fun i _ ↦
      Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule s := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff]; change ∑ u : s, g u.val = 0
      rw [s.sum_coe_sort g, Finset.sum_fiberwise_of_maps_to hmaps c, hc]
    have hquad : ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ =
        ∑ i, ∑ j, c i * c j * semimetricDistPow d p (x i) (x j) := by
      rw [inner_semimetricPDistLin_self]
      have hstep : ∀ u : s, (∑ v : s, semimetricDistPow d p u.val v.val * ξ.ofLp u * ξ.ofLp v) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ x i = u.val),
            ∑ j : Fin n, c i * c j * semimetricDistPow d p (x i) (x j) := fun u ↦ by
        have hv : (∑ v : s, semimetricDistPow d p u.val v.val * ξ.ofLp u * ξ.ofLp v) =
            g u.val * ∑ z ∈ s, semimetricDistPow d p u.val z * g z := by
          change (∑ v : s, semimetricDistPow d p u.val v.val * g u.val * g v.val) = _
          rw [s.sum_coe_sort (fun z ↦ semimetricDistPow d p u.val z * g u.val * g z),
              Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        have hz : (∑ z ∈ s, semimetricDistPow d p u.val z * g z) =
            ∑ j : Fin n, c j * semimetricDistPow d p u.val (x j) := by
          have hcongr : ∀ z ∈ s, semimetricDistPow d p u.val z * g z =
              ∑ j ∈ Finset.univ.filter (fun j ↦ x j = z),
                c j * semimetricDistPow d p u.val (x j) := fun z _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [(Finset.mem_filter.mp hj).2]; ring
          rw [Finset.sum_congr rfl hcongr]
          exact Finset.sum_fiberwise_of_maps_to hmaps fun j ↦
            c j * semimetricDistPow d p u.val (x j)
        rw [hv, hz, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum, ← (Finset.mem_filter.mp hi).2]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [show ∀ u v : s, semimetricDistPow (fun a b : s ↦ d a.val b.val) p u v =
          semimetricDistPow d p u.val v.val from fun _ _ ↦ rfl, hstep]
      rw [s.sum_coe_sort (fun z ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ x i = z),
        ∑ j : Fin n, c i * c j * semimetricDistPow d p (x i) (x j))]
      exact Finset.sum_fiberwise_of_maps_to hmaps fun i ↦
        ∑ j : Fin n, c i * c j * semimetricDistPow d p (x i) (x j)
    exact hquad ▸ h s ξ hξ
  · rw [inner_semimetricPDistLin_self]
    refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_).trans_le
      (hK.sum_nonpos Subtype.val (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ))
    change semimetricDistPow d p x.val y.val * ξ.ofLp x * ξ.ofLp y =
      ξ.ofLp x * ξ.ofLp y * semimetricDistPow d p x.val y.val; ring

private lemma inner_semimetricPDistLin_dist_eq {X : Type*} [PseudoMetricSpace X] (s : Finset X)
    (p : ℝ) (ξ : EuclideanSpace ℝ s) :
    ⟪semimetricPDistLin (fun a b : s ↦ dist a.val b.val) p ξ, ξ⟫_ℝ = ⟪pDistLin p s ξ, ξ⟫_ℝ := by
  rw [inner_semimetricPDistLin_self, inner_pDistLin_self]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [semimetricDistPow_def, distPow_def, Subtype.dist_eq]

/-- On a pseudometric space $X$, `Metric.IsSemimetricPNegativeType dist p` is equivalent to
`Metric.IsPNegativeType p X`. -/
theorem isSemimetricPNegativeType_dist_iff {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsSemimetricPNegativeType (dist : X → X → ℝ) p ↔ IsPNegativeType p X := by
  simp only [isSemimetricPNegativeType_iff, isPNegativeType_iff,
    inner_semimetricPDistLin_dist_eq]

/-- On a pseudometric space $X$, `Metric.IsSemimetricStrictPNegativeType dist p` is equivalent to
`Metric.IsStrictPNegativeType p X`. -/
theorem isSemimetricStrictPNegativeType_dist_iff {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsSemimetricStrictPNegativeType (dist : X → X → ℝ) p ↔ IsStrictPNegativeType p X := by
  simp only [isSemimetricStrictPNegativeType_iff, isStrictPNegativeType_iff,
    inner_semimetricPDistLin_dist_eq]

/-- Every subsingleton carries strict semimetric $p$-negative type for all $p \in \mathbb{R}$. -/
theorem isSemimetricStrictPNegativeType_of_subsingleton {X : Type*} [Subsingleton X]
    (d : X → X → ℝ) (p : ℝ) : IsSemimetricStrictPNegativeType d p := fun _ _ hξ hne ↦ by
  rw [EuclideanSpace.zeroSumSubmodule_eq_bot_of_subsingleton, Submodule.mem_bot] at hξ
  exact (hne hξ).elim

/-- Every subsingleton carries semimetric $p$-negative type for all $p \in \mathbb{R}$. -/
theorem isSemimetricPNegativeType_of_subsingleton {X : Type*} [Subsingleton X]
    (d : X → X → ℝ) (p : ℝ) : IsSemimetricPNegativeType d p :=
  (isSemimetricStrictPNegativeType_of_subsingleton d p).isSemimetricPNegativeType

/-- Every semimetric $d$ has strict semimetric $0$-negative type. -/
theorem IsSemimetric.isSemimetricStrictPNegativeType_zero {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) : IsSemimetricStrictPNegativeType d 0 := by
  classical
  intro s ξ hξ hne
  have hsum : ∑ x : s, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  rw [inner_semimetricPDistLin_self]
  have hterm : ∀ x y : s, _root_.Metric.semimetricDistPow d 0 x.val y.val * ξ.ofLp x * ξ.ofLp y =
      ξ.ofLp x * ξ.ofLp y - if x = y then (ξ.ofLp x) ^ 2 else 0 := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · simp [semimetricDistPow_self (hd.self x.val), sq]
    · have hne' : d x.val y.val ≠ 0 := (hd.pos_of_ne (Subtype.coe_ne_coe.mpr hxy)).ne'
      simp [semimetricDistPow_zero_of_ne_zero hne', hxy]
  have hcongr : ∀ x y : s,
      _root_.Metric.semimetricDistPow (fun a b : s ↦ d a.val b.val) 0 x y =
        _root_.Metric.semimetricDistPow d 0 x.val y.val := fun _ _ ↦ rfl
  simp_rw [hcongr, hterm, Finset.sum_sub_distrib]
  have hprod :
      (∑ x : s, ∑ y : s, ξ.ofLp x * ξ.ofLp y) = (∑ x : s, ξ.ofLp x) * ∑ y : s, ξ.ofLp y := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiag : (∑ x : s, ∑ y : s, if x = y then (ξ.ofLp x) ^ 2 else 0) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp
  rw [hprod, hsum, zero_mul, hdiag, zero_sub]
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Every semimetric $d$ has semimetric $0$-negative type. -/
theorem IsSemimetric.isSemimetricPNegativeType_zero {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) : IsSemimetricPNegativeType d 0 :=
  hd.isSemimetricStrictPNegativeType_zero.isSemimetricPNegativeType

/-- Every finite semimetric with at most $2$ points has strict semimetric $p$-negative type for
all $p \in \mathbb{R}$. -/
theorem IsSemimetric.isSemimetricStrictPNegativeType_of_card_le_two {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) [Fintype X] (hX : Fintype.card X ≤ 2) (p : ℝ) :
    IsSemimetricStrictPNegativeType d p := by
  rcases le_or_gt (Fintype.card X) 1 with h1 | h2
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp h1
    exact isSemimetricStrictPNegativeType_of_subsingleton d p
  · have hcard : Fintype.card X = 2 := by omega
    let e : Fin 2 ≃ X := (Fintype.equivFinOfCardEq hcard).symm
    rw [isSemimetricStrictPNegativeType_fintype_iff]; intro ξ hξ hne
    have hsum : ξ.ofLp (e 0) + ξ.ofLp (e 1) = 0 := by
      have h0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      rwa [← e.sum_comp (fun x ↦ ξ.ofLp x), Fin.sum_univ_two] at h0
    have h1 : ξ.ofLp (e 1) = -ξ.ofLp (e 0) := eq_neg_of_add_eq_zero_right hsum
    have h0_ne : ξ.ofLp (e 0) ≠ 0 := fun h0 ↦ hne <| by
      ext x; obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> simp [h0, h1]
    have hdp := hd.semimetricDistPow p
    have hquad : ⟪semimetricPDistLin d p ξ, ξ⟫_ℝ =
        -2 * _root_.Metric.semimetricDistPow d p (e 0) (e 1) * (ξ.ofLp (e 0)) ^ 2 := by
      rw [inner_semimetricPDistLin_self, ← e.sum_comp (fun x ↦
          ∑ y : X, _root_.Metric.semimetricDistPow d p x y * ξ.ofLp x * ξ.ofLp y),
        Fin.sum_univ_two]
      simp_rw [← e.sum_comp (fun y ↦ _root_.Metric.semimetricDistPow d p _ y * _ * ξ.ofLp y),
        Fin.sum_univ_two]
      simp only [hdp.self, hdp.comm (e 1) (e 0), h1]; ring
    have hd_pos : 0 < _root_.Metric.semimetricDistPow d p (e 0) (e 1) :=
      hdp.pos_of_ne (e.injective.ne (by decide))
    have hsq_pos : 0 < (ξ.ofLp (e 0)) ^ 2 := sq_pos_of_ne_zero h0_ne
    rw [hquad]; nlinarith

/-- Every finite semimetric with at most $2$ points has semimetric $p$-negative type for all
$p \in \mathbb{R}$. -/
theorem IsSemimetric.isSemimetricPNegativeType_of_card_le_two {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) [Fintype X] (hX : Fintype.card X ≤ 2) (p : ℝ) :
    IsSemimetricPNegativeType d p :=
  (hd.isSemimetricStrictPNegativeType_of_card_le_two hX p).isSemimetricPNegativeType

/-- The supremal semimetric $p$-negative type $\wp(X, d) \in [0, \infty]$ of a binary function
$d : X \to X \to \mathbb{R}$. -/
noncomputable def supremalSemimetricPNegativeType {X : Type*} (d : X → X → ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {p : ℝ | 0 ≤ p ∧ IsSemimetricPNegativeType d p})

/-- Definitional unfolding of `Metric.supremalSemimetricPNegativeType`. -/
theorem supremalSemimetricPNegativeType_def {X : Type*} (d : X → X → ℝ) :
    supremalSemimetricPNegativeType d =
      sSup (ENNReal.ofReal '' {p : ℝ | 0 ≤ p ∧ IsSemimetricPNegativeType d p}) := by rfl

/-- If $d$ has semimetric $p$-negative type, then
$\mathrm{ofReal}(p) \le \mathrm{supremalSemimetricPNegativeType}\ d$. -/
theorem le_supremalSemimetricPNegativeType_of {X : Type*} {d : X → X → ℝ} {p : ℝ}
    (h : IsSemimetricPNegativeType d p) :
    ENNReal.ofReal p ≤ supremalSemimetricPNegativeType d := by
  rcases le_or_gt 0 p with hp | hp
  · exact le_sSup ⟨p, ⟨hp, h⟩, rfl⟩
  · simp [ENNReal.ofReal_of_nonpos hp.le]

/-- When `supremalSemimetricPNegativeType d ≠ ⊤`, `ENNReal.ofReal` of its `.toReal` recovers it. -/
theorem ofReal_toReal_supremalSemimetricPNegativeType {X : Type*} {d : X → X → ℝ}
    (h : supremalSemimetricPNegativeType d ≠ ⊤) :
    ENNReal.ofReal (supremalSemimetricPNegativeType d).toReal =
      supremalSemimetricPNegativeType d :=
  ENNReal.ofReal_toReal h

/-- On any pseudometric space $X$, `Metric.supremalSemimetricPNegativeType dist` coincides with
`Metric.supremalPNegativeType X`. -/
theorem supremalSemimetricPNegativeType_dist_eq (X : Type*) [PseudoMetricSpace X] :
    supremalSemimetricPNegativeType (dist : X → X → ℝ) = supremalPNegativeType X := by
  simp only [supremalSemimetricPNegativeType_def, supremalPNegativeType_def,
    isSemimetricPNegativeType_dist_iff]

/-- Every finite semimetric with at most $2$ points has infinite supremal semimetric $p$-negative
type. -/
theorem supremalSemimetricPNegativeType_of_card_le_two {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) [Fintype X] (hX : Fintype.card X ≤ 2) :
    supremalSemimetricPNegativeType d = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      le_supremalSemimetricPNegativeType_of (hd.isSemimetricPNegativeType_of_card_le_two hX r)

private lemma isCompact_zeroSumSphere (X : Type*) [Fintype X] :
    IsCompact ((EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) ∩
      Metric.sphere 0 1) := by
  have hclosed : IsClosed (EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, ξ.ofLp x) :=
      continuous_sum _ fun x _ ↦ PiLp.continuous_apply 2 (fun _ : X ↦ ℝ) x
    have hset : (EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) =
        (fun ξ : EuclideanSpace ℝ X ↦ ∑ x : X, ξ.ofLp x) ⁻¹' {0} := by
      ext ξ; simp [EuclideanSpace.mem_zeroSumSubmodule_iff]
    rw [hset]
    exact isClosed_singleton.preimage hcont
  exact (isCompact_sphere (0 : EuclideanSpace ℝ X) 1).inter_left hclosed

private lemma isOpen_quad_lt {X : Type*} [Fintype X] (Q : ℝ → EuclideanSpace ℝ X → ℝ)
    (hcont : Continuous (Function.uncurry Q))
    (hscale : ∀ p c ξ, Q p (c • ξ) = c ^ 2 * Q p ξ) :
    IsOpen {p : ℝ | ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 → Q p ξ < 0} := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  let S : Set (EuclideanSpace ℝ X) :=
    (EuclideanSpace.zeroSumSubmodule X : Set (EuclideanSpace ℝ X)) ∩ Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_zeroSumSphere X
  have hopen : IsOpen {q : ℝ × EuclideanSpace ℝ X | Q q.1 q.2 < 0} :=
    isOpen_lt hcont continuous_const
  have hsub : ({p₀} : Set ℝ) ×ˢ S ⊆ {q : ℝ × EuclideanSpace ℝ X | Q q.1 q.2 < 0} := by
    rintro ⟨p, ξ⟩ ⟨hp, hξ_mem, hξ_norm⟩
    have hp_eq : p = p₀ := Set.mem_singleton_iff.mp hp
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_zero_right, norm_zero] at hξ_norm
      exact zero_ne_one hξ_norm
    exact hp_eq ▸ hp₀ ξ hξ_mem hξ_ne
  obtain ⟨U, V, hU_open, _, hp₀U, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hS_compact hopen hsub
  refine Filter.mem_of_superset (hU_open.mem_nhds (hp₀U (Set.mem_singleton p₀))) ?_
  intro p hpU ξ hξ hne
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne
  have huS : ‖ξ‖⁻¹ • ξ ∈ S := by
    refine ⟨Submodule.smul_mem _ _ hξ, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  have hu_neg : Q p (‖ξ‖⁻¹ • ξ) < 0 := hUV (Set.mk_mem_prod hpU (hSV huS))
  rw [hscale] at hu_neg
  by_contra hge
  push Not at hge
  exact hu_neg.not_ge (mul_nonneg (sq_nonneg _) hge)

/-- On a finite type $X$, the set of exponents $p \in \mathbb{R}$ for which $d$ has strict
semimetric $p$-negative type is open in $\mathbb{R}$. -/
theorem isOpen_setOf_isSemimetricStrictPNegativeType {X : Type*} (d : X → X → ℝ) [Finite X] :
    IsOpen {p : ℝ | IsSemimetricStrictPNegativeType d p} := by
  cases nonempty_fintype X
  simp only [isSemimetricStrictPNegativeType_fintype_iff]
  exact isOpen_quad_lt (fun p ξ ↦ ⟪semimetricPDistLin d p ξ, ξ⟫_ℝ)
    (continuous_semimetricPDistQuad d) fun p c ξ ↦ by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]; ring

/-- Every finite semimetric $d$ admits $\delta > 0$ such that $d$ has strict semimetric
$p$-negative type for all $p \in [0, \delta]$. -/
theorem IsSemimetric.exists_pos_isSemimetricStrictPNegativeType {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) [Finite X] :
    ∃ δ > 0, ∀ p ∈ Set.Icc (0 : ℝ) δ, IsSemimetricStrictPNegativeType d p := by
  have hmem : {p : ℝ | IsSemimetricStrictPNegativeType d p} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_setOf_isSemimetricStrictPNegativeType d).mem_nhds
      hd.isSemimetricStrictPNegativeType_zero
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε / 2, half_pos hε_pos, fun p hp ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp.1]
  linarith [hp.2]

/-- Deza–Maehara–Weston positivity: every finite semimetric $d$ has strictly positive supremal
semimetric $p$-negative type $\wp(X, d) > 0$. -/
theorem IsSemimetric.supremalSemimetricPNegativeType_pos {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) [Finite X] : 0 < supremalSemimetricPNegativeType d := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hd.exists_pos_isSemimetricStrictPNegativeType
  have hstrict : IsSemimetricStrictPNegativeType d δ := hδ δ ⟨hδ_pos.le, le_rfl⟩
  exact (ENNReal.ofReal_pos.mpr hδ_pos).trans_le
    (le_supremalSemimetricPNegativeType_of hstrict.isSemimetricPNegativeType)

/-- On a finite type $X$, when $\wp(X, d) < \infty$, $d$ fails to have strict semimetric
$\wp(X, d)$-negative type. -/
theorem not_isSemimetricStrictPNegativeType_supremal {X : Type*} {d : X → X → ℝ} [Finite X]
    (h : supremalSemimetricPNegativeType d ≠ ⊤) :
    ¬ IsSemimetricStrictPNegativeType d (supremalSemimetricPNegativeType d).toReal := by
  intro hstrict
  set w : ℝ := (supremalSemimetricPNegativeType d).toReal
  have hmem : {p : ℝ | IsSemimetricStrictPNegativeType d p} ∈ 𝓝 w :=
    (isOpen_setOf_isSemimetricStrictPNegativeType d).mem_nhds hstrict
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hstrict' : IsSemimetricStrictPNegativeType d (w + ε / 2) := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos
  have hle : ENNReal.ofReal (w + ε / 2) ≤ ENNReal.ofReal w := by
    rw [ofReal_toReal_supremalSemimetricPNegativeType h]
    exact le_supremalSemimetricPNegativeType_of hstrict'.isSemimetricPNegativeType
  have hpos : 0 < w + ε / 2 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (half_pos hε_pos)
  have hlt : ENNReal.ofReal w < ENNReal.ofReal (w + ε / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right w (half_pos hε_pos))
  exact hlt.not_ge hle

end SemimetricNegativeType

/-! ### Schoenberg's Embedding, Monotonicity, and Li–Weston Strictness for Semimetrics -/

section SchoenbergAndLiWeston

private lemma posSemidef_semimetricBasepointGram {X : Type u} {d : X → X → ℝ} (hd : IsSemimetric d)
    {p : ℝ} (hK : TauCeti.IsConditionallyNegDef (semimetricDistPow d p)) (x₀ : X) :
    Matrix.PosSemidef
      (fun x y : X ↦ (semimetricDistPow d p x x₀ + semimetricDistPow d p y x₀ -
        semimetricDistPow d p x y) / 2) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
  refine ⟨fun x y ↦ by simp only [star_trivial, semimetricDistPow_comm hd.comm p x y]; ring,
    fun {ι : Type} _ v c ↦ ?_⟩
  let S : ℝ := ∑ i : ι, c i
  let v' : Option ι → X := fun o ↦ o.elim x₀ v
  let c' : Option ι → ℝ := fun o ↦ o.elim (-S) c
  have hc' : ∑ o : Option ι, c' o = 0 := by
    rw [Fintype.sum_option]; simp only [c', Option.elim_none, Option.elim_some, S, neg_add_cancel]
  have hnonpos : ∑ o₁ : Option ι, ∑ o₂ : Option ι,
      c' o₁ * c' o₂ * semimetricDistPow d p (v' o₁) (v' o₂) ≤ 0 :=
    hK.sum_nonpos v' hc'
  have hexp₁ : (∑ o₁ : Option ι, ∑ o₂ : Option ι,
        c' o₁ * c' o₂ * semimetricDistPow d p (v' o₁) (v' o₂)) =
      (∑ i : ι, ∑ j : ι, c i * c j * semimetricDistPow d p (v i) (v j)) -
        2 * S * (∑ i : ι, c i * semimetricDistPow d p (v i) x₀) := by
    simp only [Fintype.sum_option, v', c', Option.elim_none, Option.elim_some,
      semimetricDistPow_self (hd.self x₀), mul_zero, zero_add, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, c i * -S * semimetricDistPow d p (v i) x₀) =
        -S * ∑ i : ι, c i * semimetricDistPow d p (v i) x₀ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ j : ι, -S * c j * semimetricDistPow d p x₀ (v j)) =
        -S * ∑ j : ι, c j * semimetricDistPow d p (v j) x₀ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [semimetricDistPow_comm hd.comm p x₀ (v j)]; ring
    rw [h1, h2]; ring
  have hexp₂ : 2 * (∑ i : ι, ∑ j : ι, star (c i) *
        ((semimetricDistPow d p (v i) x₀ + semimetricDistPow d p (v j) x₀ -
          semimetricDistPow d p (v i) (v j)) / 2) * c j) =
      2 * S * (∑ i : ι, c i * semimetricDistPow d p (v i) x₀) -
        ∑ i : ι, ∑ j : ι, c i * c j * semimetricDistPow d p (v i) (v j) := by
    have hterm (i j : ι) : 2 * (star (c i) * ((semimetricDistPow d p (v i) x₀ +
          semimetricDistPow d p (v j) x₀ - semimetricDistPow d p (v i) (v j)) / 2) * c j) =
        (c i * semimetricDistPow d p (v i) x₀) * c j +
          c i * (c j * semimetricDistPow d p (v j) x₀) -
          c i * c j * semimetricDistPow d p (v i) (v j) := by rw [star_trivial]; ring
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [S]; ring
  linarith

/-- **Schoenberg's Hilbert-space embedding theorem for semimetrics.** For every $p \in \mathbb{R}$,
a semimetric $d$ on $X$ has semimetric $p$-negative type if and only if there exist a real Hilbert
space $H$ (in the same universe as $X$) and $\Phi \colon X \to H$ satisfying
$\lVert \Phi(x) - \Phi(y) \rVert = \mathrm{semimetricDistPow}\ d\ (p / 2)\ x\ y$ for all
$x, y \in X$. -/
theorem IsSemimetric.isSemimetricPNegativeType_iff_exists_hilbert_embedding {X : Type u}
    {d : X → X → ℝ} (hd : IsSemimetric d) {p : ℝ} :
    IsSemimetricPNegativeType d p ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), ∀ x y : X, ‖Φ x - Φ y‖ = _root_.Metric.semimetricDistPow d (p / 2) x y := by
  refine ⟨fun hX ↦ ?_, fun ⟨H, _, _, _, Φ, hΦ⟩ ↦ ?_⟩
  · by_cases hne : Nonempty X
    · obtain ⟨x₀⟩ := hne
      have hK : TauCeti.IsConditionallyNegDef (_root_.Metric.semimetricDistPow d p) :=
        (isSemimetricPNegativeType_iff_isConditionallyNegDef hd.comm).mp hX
      have hB := posSemidef_semimetricBasepointGram hd hK x₀
      refine ⟨hB.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
        hB.kolmogorovFeature, fun x y ↦ ?_⟩
      refine (sq_eq_sq₀ (norm_nonneg _)
        (semimetricDistPow_nonneg (hd.nonneg x y) (p / 2))).mp ?_
      rw [hB.norm_kolmogorovFeature_sub_sq x y, semimetricDistPow_div_two_sq p (hd.nonneg x y)]
      simp only [RCLike.re_to_real, semimetricDistPow_self (hd.self x),
        semimetricDistPow_self (hd.self y)]
      ring
    · have : IsEmpty X := not_nonempty_iff.mp hne
      exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, fun x ↦ isEmptyElim x,
        fun x ↦ isEmptyElim x⟩
  · rw [isSemimetricPNegativeType_iff_isConditionallyNegDef hd.comm]
    refine (TauCeti.isConditionallyNegDef_norm_sub_sq (V := H).comp Φ).congr fun x y ↦ ?_
    rw [hΦ x y, semimetricDistPow_div_two_sq p (hd.nonneg x y)]

/-- **Schoenberg's downward-monotonicity theorem for semimetrics.** If $0 \le p \le q$ and a
semimetric $d$ has semimetric $q$-negative type, then $d$ has semimetric $p$-negative type. -/
theorem IsSemimetric.isSemimetricPNegativeType_mono {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {p q : ℝ} (hq : IsSemimetricPNegativeType d q)
    (hp : 0 ≤ p) (hpq : p ≤ q) : IsSemimetricPNegativeType d p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact hd.isSemimetricPNegativeType_zero
  · have hq_pos : 0 < q := hp_pos.trans_le hpq
    have hα₀ : 0 < p / q := div_pos hp_pos hq_pos
    have hα₁ : p / q ≤ 1 := (div_le_one hq_pos).mpr hpq
    rw [isSemimetricPNegativeType_iff_isConditionallyNegDef hd.comm] at hq ⊢
    refine ((TauCeti.isBernsteinFunction_rpow hα₀.le hα₁).isConditionallyNegDef_comp hq
      fun x y ↦ semimetricDistPow_nonneg (hd.nonneg x y) q).congr fun x y ↦ ?_
    rw [semimetricDistPow_rpow q hα₀ (hd.nonneg x y), mul_div_cancel₀ p hq_pos.ne']

private lemma exists_gt_isSemimetricPNegativeType_of_lt_supremal {X : Type*} {d : X → X → ℝ}
    {p : ℝ} (hlt : ENNReal.ofReal p < supremalSemimetricPNegativeType d) :
    ∃ q : ℝ, p < q ∧ IsSemimetricPNegativeType d q := by
  rw [supremalSemimetricPNegativeType_def] at hlt
  rcases lt_sSup_iff.mp hlt with ⟨_, ⟨q, ⟨_, hq⟩, rfl⟩, hpq⟩
  refine ⟨q, ?_, hq⟩
  by_contra h
  push Not at h
  exact hpq.not_ge (ENNReal.ofReal_le_ofReal h)

/-- Every exponent $p \ge 0$ strictly below $\wp(X, d)$ gives semimetric $p$-negative type. -/
theorem isSemimetricPNegativeType_of_lt_supremal {X : Type*} {d : X → X → ℝ} (hd : IsSemimetric d)
    {p : ℝ} (hp : 0 ≤ p) (hlt : ENNReal.ofReal p < supremalSemimetricPNegativeType d) :
    IsSemimetricPNegativeType d p := by
  obtain ⟨q, hpq, hq⟩ := exists_gt_isSemimetricPNegativeType_of_lt_supremal hlt
  exact hd.isSemimetricPNegativeType_mono hq hp hpq.le

/-- When $\wp(X, d) < \infty$, the endpoint exponent $\wp(X, d)$ itself yields semimetric
$\wp(X, d)$-negative type. -/
theorem isSemimetricPNegativeType_supremal {X : Type*} {d : X → X → ℝ} (hd : IsSemimetric d)
    (h : supremalSemimetricPNegativeType d ≠ ⊤) :
    IsSemimetricPNegativeType d (supremalSemimetricPNegativeType d).toReal := by
  set w : ℝ := (supremalSemimetricPNegativeType d).toReal
  have hw_nonneg : 0 ≤ w := ENNReal.toReal_nonneg
  rcases hw_nonneg.eq_or_lt with hw0 | hw_pos
  · rw [← hw0]; exact hd.isSemimetricPNegativeType_zero
  · rw [isSemimetricPNegativeType_iff]
    intro s ξ hξ
    have htend : Tendsto (fun p : ℝ ↦ ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ)
        (𝓝[<] w) (𝓝 ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) w ξ, ξ⟫_ℝ) :=
      (continuous_inner_semimetricPDistLin_self_left _ ξ).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ p : ℝ in 𝓝[<] w,
        ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ ≤ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hw_pos), self_mem_nhdsWithin] with p hp₀ hpw
      have hp0 : 0 < p := mem_Ioi.mp hp₀
      have hpw' : p < w := mem_Iio.mp hpw
      have hlt : ENNReal.ofReal p < supremalSemimetricPNegativeType d := by
        rw [← ofReal_toReal_supremalSemimetricPNegativeType h]
        exact (ENNReal.ofReal_lt_ofReal_iff hw_pos).mpr hpw'
      exact isSemimetricPNegativeType_iff.mp
        (isSemimetricPNegativeType_of_lt_supremal hd hp0.le hlt) s ξ hξ
    exact le_of_tendsto htend hev

/-- For every $p \ge 0$, a semimetric $d$ has semimetric $p$-negative type if and only if
$\mathrm{ofReal}(p) \le \wp(X, d)$. -/
theorem isSemimetricPNegativeType_iff_le_supremal {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {p : ℝ} (hp : 0 ≤ p) :
    IsSemimetricPNegativeType d p ↔ ENNReal.ofReal p ≤ supremalSemimetricPNegativeType d := by
  refine ⟨le_supremalSemimetricPNegativeType_of, fun hle ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact isSemimetricPNegativeType_of_lt_supremal hd hp hlt
  · have hne : supremalSemimetricPNegativeType d ≠ ⊤ := by rw [← heq]; exact ENNReal.ofReal_ne_top
    simpa only [← heq, ENNReal.toReal_ofReal hp] using isSemimetricPNegativeType_supremal hd hne

private lemma integrableOn_one_sub_exp_mul_rpow {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-(t * r))) * t ^ (-α - 1)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-(t * r))) * t ^ (-α - 1)) (Ioi 0) := by
    refine ContinuousOn.mul ?_ (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl (mem_Ioi.mp ht).ne')
    exact continuousOn_const.sub (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).neg)).continuousOn
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ ↦ r * t ^ (-α)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < -α)).1.const_mul r
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    have hnonneg : 0 ≤ 1 - Real.exp (-(t * r)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht_pos.le hr)))
    have hle : 1 - Real.exp (-(t * r)) ≤ t * r := by linarith [Real.add_one_le_exp (-(t * r))]
    have hpow_nonneg : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg hpow_nonneg)]
    calc (1 - Real.exp (-(t * r))) * t ^ (-α - 1)
        ≤ (t * r) * t ^ (-α - 1) := mul_le_mul_of_nonneg_right hle hpow_nonneg
      _ = r * (t ^ (1 : ℝ) * t ^ (-α - 1)) := by rw [Real.rpow_one]; ring
      _ = r * t ^ (-α) := by rw [← Real.rpow_add ht_pos]; ring_nf
  · have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    have hnonneg : 0 ≤ 1 - Real.exp (-(t * r)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht_pos.le hr)))
    have hle : 1 - Real.exp (-(t * r)) ≤ 1 := by linarith [Real.exp_pos (-(t * r))]
    have hpow_nonneg : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg hnonneg hpow_nonneg)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hpow_nonneg

private lemma bernsteinRpowConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) * t ^ (-α - 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-α - 1)) (Ioi 0) := by
    simpa only [mul_one] using integrableOn_one_sub_exp_mul_rpow hα₀ hα₁ zero_le_one
  have hpos_on : ∀ t ∈ Ioi (0 : ℝ), 0 < (1 - Real.exp (-t)) * t ^ (-α - 1) := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht
    exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)))
      (Real.rpow_pos_of_pos ht_pos _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦ (1 - Real.exp (-t)) * t ^ (-α - 1)) ∩
        Ioi 0 := fun t ht ↦ ⟨(hpos_on t ht).ne', ht⟩
    exact (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ))).trans_le (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hpos_on t ht).le

private lemma integral_one_sub_exp_mul_rpow {α r : ℝ} (hα₀ : 0 < α) (hr : 0 ≤ r) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-(t * r))) * t ^ (-α - 1) =
      (∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-α - 1)) * r ^ α := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hα₀.ne']
  · have hcomp := MeasureTheory.integral_comp_mul_right_Ioi
      (fun u : ℝ ↦ (1 - Real.exp (-u)) * u ^ (-α - 1)) 0 hr_pos
    rw [zero_mul, smul_eq_mul] at hcomp
    have hsplit : (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-(t * r))) * (t * r) ^ (-α - 1)) =
        (∫ t in Ioi (0 : ℝ), (1 - Real.exp (-(t * r))) * t ^ (-α - 1)) * r ^ (-α - 1) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.mul_rpow (mem_Ioi.mp ht).le hr_pos.le]; ring
    have hrpow_ne : r ^ (-α - 1) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    refine mul_right_cancel₀ hrpow_ne ?_
    rw [← hsplit, hcomp, mul_assoc, ← Real.rpow_add hr_pos]
    have hexp : α + (-α - 1) = -1 := by ring
    rw [hexp, Real.rpow_neg_one, mul_comm]

private lemma tendsto_semimetricExpQuad_atTop {X : Type*} {d : X → X → ℝ} (hd : IsSemimetric d)
    (s : Finset X) (q : ℝ) (ξ : EuclideanSpace ℝ s) :
    Tendsto
      (fun t : ℝ ↦ ∑ x : s, ∑ y : s,
        Real.exp (-(t * semimetricDistPow d q x.val y.val)) * ξ.ofLp x * ξ.ofLp y)
      atTop (𝓝 (‖ξ‖ ^ 2)) := by
  classical
  have hlim : Tendsto
      (fun t : ℝ ↦ ∑ x : s, ∑ y : s,
        Real.exp (-(t * semimetricDistPow d q x.val y.val)) * ξ.ofLp x * ξ.ofLp y)
      atTop (𝓝 (∑ x : s, ∑ y : s, if x = y then (ξ.ofLp x) ^ 2 else 0)) := by
    refine tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      simp only [semimetricDistPow_self (hd.self x.val), mul_zero, neg_zero, Real.exp_zero,
        one_mul, ↓reduceIte, ← sq]
      exact tendsto_const_nhds
    · simp only [hxy, ↓reduceIte]
      have hd_pos : 0 < semimetricDistPow d q x.val y.val :=
        (hd.semimetricDistPow q).pos_of_ne (Subtype.coe_ne_coe.mpr hxy)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t * semimetricDistPow d q x.val y.val)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hd_pos))
      simpa only [zero_mul] using (hexp.mul tendsto_const_nhds).mul tendsto_const_nhds
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← EuclideanSpace.real_norm_sq_eq]
    using hlim

/-- **Li–Weston strictness theorem for semimetrics.** For any semimetric $d$ on $X$, if
$0 \le p < q$ and $d$ has semimetric $q$-negative type, then $d$ has strict semimetric
$p$-negative type (without requiring the triangle inequality). -/
theorem IsSemimetric.isSemimetricStrictPNegativeType_of_lt {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {p q : ℝ} (hq : IsSemimetricPNegativeType d q) (hp : 0 ≤ p)
    (hpq : p < q) : IsSemimetricStrictPNegativeType d p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · exact hd.isSemimetricStrictPNegativeType_zero
  · have hq_pos : 0 < q := hp_pos.trans hpq
    set α : ℝ := p / q
    have hα₀ : 0 < α := div_pos hp_pos hq_pos
    have hα₁ : α < 1 := (div_lt_one hq_pos).mpr hpq
    set C : ℝ := ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-α - 1)
    have hC_pos : 0 < C := bernsteinRpowConst_pos hα₀ hα₁
    have hK : TauCeti.IsConditionallyNegDef (_root_.Metric.semimetricDistPow d q) :=
      (isSemimetricPNegativeType_iff_isConditionallyNegDef hd.comm).mp hq
    rw [isSemimetricStrictPNegativeType_iff]
    intro s ξ hξ hne
    let G : ℝ → ℝ := fun t ↦ ∑ x : s, ∑ y : s,
      Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val)) * ξ.ofLp x * ξ.ofLp y
    have hG_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t := by
      have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp
        (hK.posSemidef_real_exp_of_nonneg ht)).2 (Subtype.val : s → X) ξ.ofLp
      refine hpsd.trans_eq <| Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [star_trivial]; ring
    have hzero_sum : (∑ x : s, ∑ y : s, ξ.ofLp x * ξ.ofLp y) = 0 := by
      have hfac : (∑ x : s, ∑ y : s, ξ.ofLp x * ξ.ofLp y) =
          (∑ x : s, ξ.ofLp x) * ∑ y : s, ξ.ofLp y := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hfac, EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ, zero_mul]
    have hG_eq (t : ℝ) :
        (∑ x : s, ∑ y : s, (ξ.ofLp x * ξ.ofLp y) *
          ((1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) * t ^ (-α -
              1))) =
          -(G t * t ^ (-α - 1)) := by
      have hsub : (∑ x : s, ∑ y : s,
            (1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
              ξ.ofLp x * ξ.ofLp y) = -G t := by
        have hterm (x y : s) :
            (1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
                ξ.ofLp x * ξ.ofLp y =
              ξ.ofLp x * ξ.ofLp y -
                Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val)) *
                  ξ.ofLp x * ξ.ofLp y := by ring
        simp_rw [hterm, Finset.sum_sub_distrib, hzero_sum, zero_sub]; rfl
      calc (∑ x : s, ∑ y : s, (ξ.ofLp x * ξ.ofLp y) *
            ((1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
              t ^ (-α - 1)))
          = (∑ x : s, ∑ y : s,
              (1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
                ξ.ofLp x * ξ.ofLp y) * t ^ (-α - 1) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = -(G t * t ^ (-α - 1)) := by rw [hsub, neg_mul]
    have hint_xy (x y : s) : IntegrableOn (fun t : ℝ ↦ (ξ.ofLp x * ξ.ofLp y) *
        ((1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
          t ^ (-α - 1))) (Ioi 0) :=
      (integrableOn_one_sub_exp_mul_rpow hα₀ hα₁
        (semimetricDistPow_nonneg (hd.nonneg x.val y.val) q)).const_mul _
    have hG_int : IntegrableOn (fun t : ℝ ↦ G t * t ^ (-α - 1)) (Ioi 0) := by
      have hsum_int : IntegrableOn (fun t : ℝ ↦ ∑ x : s, ∑ y : s, (ξ.ofLp x * ξ.ofLp y) *
          ((1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
            t ^ (-α - 1))) (Ioi 0) :=
        integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint_xy x y
      exact (hsum_int.congr_fun (fun t _ ↦ hG_eq t) measurableSet_Ioi).neg.congr_fun
        (fun t _ ↦ neg_neg _) measurableSet_Ioi
    have hC_quad : C * ⟪semimetricPDistLin (fun a b : s ↦ d a.val b.val) p ξ, ξ⟫_ℝ =
        -∫ t in Ioi (0 : ℝ), G t * t ^ (-α - 1) := by
      rw [inner_semimetricPDistLin_self, Finset.mul_sum]
      have hterm (x y : s) :
          C * (_root_.Metric.semimetricDistPow d p x.val y.val * ξ.ofLp x * ξ.ofLp y) =
            ∫ t in Ioi (0 : ℝ), (ξ.ofLp x * ξ.ofLp y) *
              ((1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
                t ^ (-α - 1)) := by
        have hpow : _root_.Metric.semimetricDistPow d q x.val y.val ^ α =
            _root_.Metric.semimetricDistPow d p x.val y.val := by
          rw [semimetricDistPow_rpow q hα₀ (hd.nonneg x.val y.val), mul_div_cancel₀ p hq_pos.ne']
        rw [integral_const_mul, integral_one_sub_exp_mul_rpow hα₀
          (semimetricDistPow_nonneg (hd.nonneg x.val y.val) q), hpow]; ring
      have hlhs : (∑ x : s, C * ∑ y : s,
            _root_.Metric.semimetricDistPow d p x.val y.val * ξ.ofLp x * ξ.ofLp y) =
          ∑ x : s, ∑ y : s, ∫ t in Ioi (0 : ℝ), (ξ.ofLp x * ξ.ofLp y) *
            ((1 - Real.exp (-(t * _root_.Metric.semimetricDistPow d q x.val y.val))) *
              t ^ (-α - 1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ hterm x y
      have hcongr : ∀ x y : s,
          _root_.Metric.semimetricDistPow (fun a b : s ↦ d a.val b.val) p x y =
            _root_.Metric.semimetricDistPow d p x.val y.val := fun _ _ ↦ rfl
      simp_rw [hcongr]
      rw [hlhs]
      simp_rw [← integral_finsetSum _ fun y _ ↦ hint_xy _ y]
      rw [← integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint_xy x y]
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hG_eq t, integral_neg]
    have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), G t * t ^ (-α - 1) := by
      have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hev := (tendsto_semimetricExpQuad_atTop hd s q ξ).eventually
        (Ici_mem_nhds (half_lt_self hnorm_pos))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨T₀, hT₀⟩ := hev
      set T : ℝ := max T₀ 1
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
      have hT_ge : T₀ ≤ T := le_max_left T₀ 1
      have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-α - 1)) (Ioi T) :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hT_pos
      have hrpow_pos : 0 < ∫ t in Ioi T, t ^ (-α - 1) := by
        rw [integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) hT_pos]
        have heq : -T ^ (-α - 1 + 1) / (-α - 1 + 1) = T ^ (-α) / α := by
          have h1 : -α - 1 + 1 = -α := by ring
          rw [h1]; ring
        rw [heq]; exact div_pos (Real.rpow_pos_of_pos hT_pos _) hα₀
      have hlower_pos : 0 < ∫ t in Ioi T, (‖ξ‖ ^ 2 / 2) * t ^ (-α - 1) := by
        rw [integral_const_mul]; exact mul_pos (half_pos hnorm_pos) hrpow_pos
      have hmono_on : (∫ t in Ioi T, (‖ξ‖ ^ 2 / 2) * t ^ (-α - 1)) ≤
          ∫ t in Ioi T, G t * t ^ (-α - 1) := by
        refine setIntegral_mono_on (hrpow_int.const_mul _)
          (hG_int.mono_set (Ioi_subset_Ioi hT_pos.le)) measurableSet_Ioi fun t ht ↦ ?_
        exact mul_le_mul_of_nonneg_right (hT₀ t (hT_ge.trans (mem_Ioi.mp ht).le))
          (Real.rpow_nonneg (hT_pos.trans (mem_Ioi.mp ht)).le _)
      have hmono_set : (∫ t in Ioi T, G t * t ^ (-α - 1)) ≤
          ∫ t in Ioi (0 : ℝ), G t * t ^ (-α - 1) := by
        refine setIntegral_mono_set hG_int ?_
          (Eventually.of_forall fun _ ht ↦ Ioi_subset_Ioi hT_pos.le ht)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        exact mul_nonneg (hG_nonneg t ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
      exact hlower_pos.trans_le (hmono_on.trans hmono_set)
    nlinarith

/-- Every semimetric $d$ has strict semimetric $p$-negative type for all $p \ge 0$ strictly below
$\wp(X, d)$. -/
theorem IsSemimetric.isSemimetricStrictPNegativeType_of_lt_supremal {X : Type*} {d : X → X → ℝ}
    (hd : IsSemimetric d) {p : ℝ} (hp : 0 ≤ p)
    (hlt : ENNReal.ofReal p < supremalSemimetricPNegativeType d) :
    IsSemimetricStrictPNegativeType d p := by
  obtain ⟨q, hpq, hq⟩ := exists_gt_isSemimetricPNegativeType_of_lt_supremal hlt
  exact hd.isSemimetricStrictPNegativeType_of_lt hq hp hpq

end SchoenbergAndLiWeston

/-! ### Semimetric Bi-Lipschitz Distortion and Optimal Distortion Invariants -/

section SemimetricDistortion

/-- A map $f \colon X \to Y$ has *semimetric bi-Lipschitz distortion at most $C$* with respect to
$d_X \colon X \to X \to \mathbb{R}$ and $d_Y \colon Y \to Y \to \mathbb{R}$ if there exists a scale
factor $s > 0$ such that $s \, d_X(x, y) \le d_Y(f(x), f(y)) \le s C \, d_X(x, y)$ for all
$x, y \in X$. -/
def HasSemimetricDistortion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (C : ℝ) (f : X → Y) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ x y : X,
    s * dX x y ≤ dY (f x) (f y) ∧ dY (f x) (f y) ≤ s * C * dX x y

/-- Definitional unfolding of `Metric.HasSemimetricDistortion`. -/
theorem hasSemimetricDistortion_def {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (C : ℝ) (f : X → Y) :
    HasSemimetricDistortion dX dY C f =
      (∃ s : ℝ, 0 < s ∧ ∀ x y : X,
        s * dX x y ≤ dY (f x) (f y) ∧ dY (f x) (f y) ≤ s * C * dX x y) := by rfl

/-- Scale-invariant characterization of `Metric.HasSemimetricDistortion`. -/
@[simp, grind =]
theorem hasSemimetricDistortion_iff {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {C : ℝ} {f : X → Y} :
    HasSemimetricDistortion dX dY C f ↔
      ∃ s : ℝ, 0 < s ∧ ∀ x y : X,
        s * dX x y ≤ dY (f x) (f y) ∧ dY (f x) (f y) ≤ s * C * dX x y := by rfl

/-- Monotonicity of `Metric.HasSemimetricDistortion` in the distortion bound $C$ when
$d_X \ge 0$. -/
theorem HasSemimetricDistortion.mono {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    (hdX : ∀ x y, 0 ≤ dX x y) {C₁ C₂ : ℝ} {f : X → Y}
    (hf : HasSemimetricDistortion dX dY C₁ f) (hC : C₁ ≤ C₂) :
    HasSemimetricDistortion dX dY C₂ f := by
  obtain ⟨s, hs, h⟩ := hf
  refine ⟨s, hs, fun x y ↦ ⟨(h x y).1, (h x y).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hs.le) (hdX x y)

/-- Every map out of a subsingleton has semimetric distortion at most $C$ whenever $d_X$ and $d_Y$
vanish on the diagonal. -/
theorem HasSemimetricDistortion.of_subsingleton {X Y : Type*} [Subsingleton X]
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (hdX : ∀ x, dX x x = 0) (hdY : ∀ y, dY y y = 0)
    (C : ℝ) (f : X → Y) : HasSemimetricDistortion dX dY C f :=
  ⟨1, zero_lt_one, fun x y ↦ by simp [Subsingleton.elim x y, hdX, hdY]⟩

/-- On a nontrivial semimetric $(X, d_X)$, any map with semimetric distortion at most $C$ forces
$1 \le C$. -/
theorem HasSemimetricDistortion.one_le {X Y : Type*} {dX : X → X → ℝ} (hdX : IsSemimetric dX)
    [Nontrivial X] {dY : Y → Y → ℝ} {C : ℝ} {f : X → Y}
    (hf : HasSemimetricDistortion dX dY C f) : 1 ≤ C := by
  obtain ⟨s, hs, h⟩ := hf
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd_pos : 0 < dX x y := hdX.pos_of_ne hxy
  have hle : s * dX x y ≤ s * C * dX x y := (h x y).1.trans (h x y).2
  have hle' : 1 * (s * dX x y) ≤ C * (s * dX x y) := by linarith
  exact le_of_mul_le_mul_right hle' (mul_pos hs hd_pos)

/-- Composition of maps with semimetric distortions $C_1$ and $C_2$ has semimetric distortion at
most $C_1 C_2$ when $d_X, d_Y \ge 0$. -/
theorem HasSemimetricDistortion.comp {X Y Z : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {dZ : Z → Z → ℝ} (hdX : ∀ x y, 0 ≤ dX x y) (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    {C₁ C₂ : ℝ} {f : X → Y} {g : Y → Z} (hg : HasSemimetricDistortion dY dZ C₂ g)
    (hf : HasSemimetricDistortion dX dY C₁ f) :
    HasSemimetricDistortion dX dZ (C₁ * C₂) (g ∘ f) := by
  obtain ⟨s₁, hs₁, h₁⟩ := hf
  obtain ⟨s₂, hs₂, h₂⟩ := hg
  refine ⟨s₂ * s₁, mul_pos hs₂ hs₁, fun x y ↦ ⟨?_, ?_⟩⟩
  · calc s₂ * s₁ * dX x y = s₂ * (s₁ * dX x y) := mul_assoc s₂ s₁ (dX x y)
      _ ≤ s₂ * dY (f x) (f y) := mul_le_mul_of_nonneg_left (h₁ x y).1 hs₂.le
      _ ≤ dZ (g (f x)) (g (f y)) := (h₂ (f x) (f y)).1
  · rcases eq_or_lt_of_le (hdX x y) with hd0 | hdpos
    · have hfy0 : dY (f x) (f y) = 0 :=
        le_antisymm (by simpa [← hd0] using (h₁ x y).2) (hdY (f x) (f y))
      have hgfy0 : dZ (g (f x)) (g (f y)) ≤ 0 := by simpa [hfy0] using (h₂ (f x) (f y)).2
      simpa [← hd0] using hgfy0
    · have hfpos : 0 < dY (f x) (f y) := lt_of_lt_of_le (mul_pos hs₁ hdpos) (h₁ x y).1
      have hC₂ : 0 ≤ C₂ := by
        have hle : s₂ * dY (f x) (f y) ≤ s₂ * C₂ * dY (f x) (f y) :=
          (h₂ (f x) (f y)).1.trans (h₂ (f x) (f y)).2
        nlinarith [mul_pos hs₂ hfpos]
      calc dZ (g (f x)) (g (f y))
          ≤ s₂ * C₂ * dY (f x) (f y) := (h₂ (f x) (f y)).2
        _ ≤ s₂ * C₂ * (s₁ * C₁ * dX x y) :=
            mul_le_mul_of_nonneg_left (h₁ x y).2 (mul_nonneg hs₂.le hC₂)
        _ = s₂ * s₁ * (C₁ * C₂) * dX x y := by ring

/-- Restriction of a map with semimetric distortion at most $C$ to any subset `s : Set X` has
semimetric distortion at most $C$. -/
theorem HasSemimetricDistortion.restrict {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {C : ℝ} {f : X → Y} (hf : HasSemimetricDistortion dX dY C f) (s : Set X) :
    HasSemimetricDistortion (fun x y : s ↦ dX x.val y.val) dY C (s.domRestrict f) := by
  obtain ⟨c, hc, h⟩ := hf
  exact ⟨c, hc, fun x y ↦ h x.val y.val⟩

/-- Between pseudometric spaces, `Metric.HasSemimetricDistortion dist dist C f` coincides with
`Metric.IsBiLipschitzDistortion C f`. -/
theorem hasSemimetricDistortion_dist_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : ℝ} {f : X → Y} :
    HasSemimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) C f ↔
      IsBiLipschitzDistortion C f := by
  simp only [hasSemimetricDistortion_iff, isBiLipschitzDistortion_iff, mul_comm C]

/-- The extended-real semimetric distortion of $f \colon X \to Y$: the infimum of all $c \ge 1$
for which $f$ has semimetric distortion at most $c$. -/
noncomputable def semimetricDistortion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (f : X → Y) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∃ c : ℝ, 1 ≤ c ∧ C = ENNReal.ofReal c ∧ HasSemimetricDistortion dX dY c f}

/-- Definitional unfolding of `Metric.semimetricDistortion`. -/
theorem semimetricDistortion_def {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    semimetricDistortion dX dY f =
      sInf {C : ℝ≥0∞ | ∃ c : ℝ, 1 ≤ c ∧ C = ENNReal.ofReal c ∧
        HasSemimetricDistortion dX dY c f} := by rfl

/-- Every map has extended-real semimetric distortion at least $1$. -/
theorem one_le_semimetricDistortion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (f : X → Y) : 1 ≤ semimetricDistortion dX dY f := by
  refine le_sInf ?_
  rintro _ ⟨c, hc, rfl, -⟩
  exact ENNReal.one_le_ofReal.mpr hc

/-- If $1 \le C$ and $f$ has semimetric distortion at most $C$, then
`semimetricDistortion dX dY f ≤ ENNReal.ofReal C`. -/
theorem semimetricDistortion_le_ofReal {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {C : ℝ} (hC : 1 ≤ C) {f : X → Y} (hf : HasSemimetricDistortion dX dY C f) :
    semimetricDistortion dX dY f ≤ ENNReal.ofReal C :=
  sInf_le ⟨C, hC, rfl, hf⟩

/-- Attainment of `Metric.semimetricDistortion`: when $d_X, d_Y \ge 0$ and $1 \le C$,
`semimetricDistortion dX dY f ≤ ENNReal.ofReal C` implies `HasSemimetricDistortion dX dY C f`. -/
theorem hasSemimetricDistortion_of_semimetricDistortion_le {X Y : Type*} {dX : X → X → ℝ}
    {dY : Y → Y → ℝ} (hdX : ∀ x y, 0 ≤ dX x y) (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    {f : X → Y} {C : ℝ} (hC : 1 ≤ C)
    (hle : semimetricDistortion dX dY f ≤ ENNReal.ofReal C) :
    HasSemimetricDistortion dX dY C f := by
  have hex : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 1 ≤ c ∧ c < C + ε ∧ HasSemimetricDistortion dX dY c f :=
    fun ε hε ↦ by
      have hlt : semimetricDistortion dX dY f < ENNReal.ofReal (C + ε) :=
        hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right C hε))
      rw [semimetricDistortion_def, sInf_lt_iff] at hlt
      obtain ⟨_, ⟨c, hc1, rfl, hcf⟩, hclt⟩ := hlt
      exact ⟨c, hc1, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hclt, hcf⟩
  by_cases hpos : ∃ x₀ y₀ : X, 0 < dX x₀ y₀
  · obtain ⟨x₀, y₀, hxy₀⟩ := hpos
    let Q : Set ℝ := {r : ℝ | ∃ x y : X, 0 < dX x y ∧ r = dY (f x) (f y) / dX x y}
    have hQ_ne : Q.Nonempty := ⟨dY (f x₀) (f y₀) / dX x₀ y₀, x₀, y₀, hxy₀, rfl⟩
    obtain ⟨c₁, -, -, s₁, hs₁, h₁⟩ := hex 1 zero_lt_one
    have hs₁_lb : ∀ r ∈ Q, s₁ ≤ r := by
      rintro _ ⟨x, y, hxy, rfl⟩
      exact (le_div_iff₀ hxy).mpr (h₁ x y).1
    have hc₁_ub : ∀ r ∈ Q, r ≤ s₁ * c₁ := by
      rintro _ ⟨x, y, hxy, rfl⟩
      exact (div_le_iff₀ hxy).mpr (h₁ x y).2
    have hQ_bddB : BddBelow Q := ⟨s₁, hs₁_lb⟩
    have hQ_bddA : BddAbove Q := ⟨s₁ * c₁, hc₁_ub⟩
    set α : ℝ := sInf Q
    set β : ℝ := sSup Q
    have hα_pos : 0 < α := hs₁.trans_le (le_csInf hQ_ne hs₁_lb)
    have hdiv_le : β / α ≤ C := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨c, hc1, hcc, s, -, hc_bd⟩ := hex ε hε
      have hs_le_α : s ≤ α := le_csInf hQ_ne fun r hr ↦ by
        rcases hr with ⟨x, y, hxy, rfl⟩
        exact (le_div_iff₀ hxy).mpr (hc_bd x y).1
      have hβ_le : β ≤ s * c := csSup_le hQ_ne fun r hr ↦ by
        rcases hr with ⟨x, y, hxy, rfl⟩
        exact (div_le_iff₀ hxy).mpr (hc_bd x y).2
      have hβ_le_αc : β ≤ α * c := hβ_le.trans (mul_le_mul_of_nonneg_right hs_le_α (by linarith))
      exact ((div_le_iff₀ hα_pos).mpr (by linarith)).trans hcc.le
    refine ⟨α, hα_pos, fun x y ↦ ?_⟩
    rcases (hdX x y).eq_or_lt with hd0 | hd_pos
    · have hfy0 : dY (f x) (f y) = 0 :=
        le_antisymm (by simpa [← hd0] using (h₁ x y).2) (hdY (f x) (f y))
      simp [← hd0, hfy0]
    · have hmem : dY (f x) (f y) / dX x y ∈ Q := ⟨x, y, hd_pos, rfl⟩
      refine ⟨(le_div_iff₀ hd_pos).mp (csInf_le hQ_bddB hmem), ?_⟩
      have h1' : dY (f x) (f y) / dX x y ≤ α * C :=
        (le_csSup hQ_bddA hmem).trans ((div_le_iff₀ hα_pos).mp hdiv_le |>.trans_eq (mul_comm C α))
      exact (div_le_iff₀ hd_pos).mp h1'
  · push Not at hpos
    obtain ⟨c₁, -, -, s₁, -, h₁⟩ := hex 1 zero_lt_one
    refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
    have hd0 : dX x y = 0 := le_antisymm (hpos x y) (hdX x y)
    have hfy0 : dY (f x) (f y) = 0 :=
      le_antisymm (by simpa [hd0] using (h₁ x y).2) (hdY (f x) (f y))
    simp [hd0, hfy0]

/-- Equivalence between `semimetricDistortion dX dY f ≤ ENNReal.ofReal C` and
`HasSemimetricDistortion dX dY C f` for $d_X, d_Y \ge 0$ and $1 \le C$. -/
theorem semimetricDistortion_le_ofReal_iff {X Y : Type*} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    (hdX : ∀ x y, 0 ≤ dX x y) (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂) {f : X → Y} {C : ℝ}
    (hC : 1 ≤ C) :
    semimetricDistortion dX dY f ≤ ENNReal.ofReal C ↔ HasSemimetricDistortion dX dY C f :=
  ⟨hasSemimetricDistortion_of_semimetricDistortion_le hdX hdY hC,
    semimetricDistortion_le_ofReal hC⟩

/-- Whenever `semimetricDistortion dX dY f ≠ ⊤` and $d_X, d_Y \ge 0$, the distortion infimum is
attained by `f` at `(semimetricDistortion dX dY f).toReal`. -/
theorem hasSemimetricDistortion_toReal_semimetricDistortion {X Y : Type*} {dX : X → X → ℝ}
    {dY : Y → Y → ℝ} (hdX : ∀ x y, 0 ≤ dX x y) (hdY : ∀ y₁ y₂, 0 ≤ dY y₁ y₂)
    {f : X → Y} (hne : semimetricDistortion dX dY f ≠ ⊤) :
    HasSemimetricDistortion dX dY (semimetricDistortion dX dY f).toReal f := by
  have h1 : 1 ≤ (semimetricDistortion dX dY f).toReal := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono hne (one_le_semimetricDistortion dX dY f)
  exact hasSemimetricDistortion_of_semimetricDistortion_le hdX hdY h1
    (by rw [ENNReal.ofReal_toReal hne])

/-- Between pseudometric spaces, `semimetricDistortion dist dist f ≤ ENNReal.ofReal C` holds if and
only if `IsBiLipschitzDistortion C f` whenever `1 ≤ C`. -/
theorem semimetricDistortion_dist_le_ofReal_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {C : ℝ} (hC : 1 ≤ C) :
    semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f ≤ ENNReal.ofReal C ↔
      IsBiLipschitzDistortion C f := by
  rw [semimetricDistortion_le_ofReal_iff (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg) hC,
    hasSemimetricDistortion_dist_iff]

/-- The infimal semimetric distortion $c_{(Y, d_Y)}(X, d_X) \in [1, \infty]$ over all maps
$f \colon X \to Y$. -/
noncomputable def infSemimetricDistortion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) :
    ℝ≥0∞ :=
  ⨅ f : X → Y, semimetricDistortion dX dY f

/-- Definitional unfolding of `Metric.infSemimetricDistortion`. -/
theorem infSemimetricDistortion_def {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) :
    infSemimetricDistortion dX dY = ⨅ f : X → Y, semimetricDistortion dX dY f := by rfl

/-- Every infimal semimetric distortion is at least $1$. -/
theorem one_le_infSemimetricDistortion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) :
    1 ≤ infSemimetricDistortion dX dY :=
  le_iInf fun f ↦ one_le_semimetricDistortion dX dY f

/-- Upper bound on `Metric.infSemimetricDistortion` from any particular map `f : X → Y`. -/
theorem infSemimetricDistortion_le_semimetricDistortion {X Y : Type*} (dX : X → X → ℝ)
    (dY : Y → Y → ℝ) (f : X → Y) :
    infSemimetricDistortion dX dY ≤ semimetricDistortion dX dY f :=
  iInf_le _ f

/-- Upper bound on `Metric.infSemimetricDistortion` from a map with distortion at most $C \ge 1$.
-/
theorem infSemimetricDistortion_le_of_hasSemimetricDistortion {X Y : Type*} {dX : X → X → ℝ}
    {dY : Y → Y → ℝ} {C : ℝ} (hC : 1 ≤ C) {f : X → Y}
    (hf : HasSemimetricDistortion dX dY C f) :
    infSemimetricDistortion dX dY ≤ ENNReal.ofReal C :=
  (infSemimetricDistortion_le_semimetricDistortion dX dY f).trans
    (semimetricDistortion_le_ofReal hC hf)

/-- Monotonicity of `Metric.infSemimetricDistortion` under an isometric target embedding. -/
theorem infSemimetricDistortion_le_of_dist_eq {X Y Z : Type*} (dX : X → X → ℝ)
    {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ} (g : Y → Z) (hg : ∀ y₁ y₂, dZ (g y₁) (g y₂) = dY y₁ y₂) :
    infSemimetricDistortion dX dZ ≤ infSemimetricDistortion dX dY := by
  refine le_iInf fun f ↦ (iInf_le _ (g ∘ f)).trans_eq ?_
  simp only [semimetricDistortion_def, hasSemimetricDistortion_def, Function.comp_apply, hg]

/-- The Euclidean distortion $c_2(X, d_X) \in [1, \infty]$ of a semimetric space $(X, d_X)$
into $\ell^2(\mathbb{N})$. -/
noncomputable def infEuclideanDistortion {X : Type*} (dX : X → X → ℝ) : ℝ≥0∞ :=
  infSemimetricDistortion dX (dist : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)

/-- Definitional unfolding of `Metric.infEuclideanDistortion`. -/
theorem infEuclideanDistortion_def {X : Type*} (dX : X → X → ℝ) :
    infEuclideanDistortion dX =
      infSemimetricDistortion dX (dist : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) := by
  rfl

/-- The finite-dimensional Euclidean distortion $c_{\mathbb{R}^n}(X, d_X) \in [1, \infty]$ into
$\mathbb{R}^n$. -/
noncomputable def infFiniteEuclideanDistortion {X : Type*} (dX : X → X → ℝ) (n : ℕ) : ℝ≥0∞ :=
  infSemimetricDistortion dX
    (dist : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)

/-- Definitional unfolding of `Metric.infFiniteEuclideanDistortion`. -/
theorem infFiniteEuclideanDistortion_def {X : Type*} (dX : X → X → ℝ) (n : ℕ) :
    infFiniteEuclideanDistortion dX n =
      infSemimetricDistortion dX
        (dist : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) := by rfl

private noncomputable def euclideanToLp2 (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0, memℓp_gen <| by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
    have hkn : ¬ k < n := by simpa [Finset.mem_range] using hk
    simp [hkn]⟩

private lemma dist_euclideanToLp2 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist (euclideanToLp2 n x) (euclideanToLp2 n y) = dist x y := by
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  have hnorm : ‖euclideanToLp2 n x - euclideanToLp2 n y‖ ^ 2 =
      ∑' k : ℕ, ‖euclideanToLp2 n x k - euclideanToLp2 n y k‖ ^ 2 := by
    simpa only [h2eq, Real.rpow_two, FunLike.coe_sub, Pi.sub_apply] using
      lp.norm_rpow_eq_tsum h2pos (euclideanToLp2 n x - euclideanToLp2 n y)
  rw [hnorm, tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
    have hkn : ¬ k < n := by simpa [Finset.mem_range] using hk
    simp [euclideanToLp2, hkn]]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖euclideanToLp2 n x k - euclideanToLp2 n y k‖ ^ 2) n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [euclideanToLp2, i.isLt, Real.norm_eq_abs, sq_abs]

/-- The $\ell^2$-distortion is bounded above by every finite-dimensional Euclidean distortion:
$c_2(X, d_X) \le c_{\mathbb{R}^n}(X, d_X)$. -/
theorem infEuclideanDistortion_le_infFiniteEuclideanDistortion {X : Type*} (dX : X → X → ℝ)
    (n : ℕ) : infEuclideanDistortion dX ≤ infFiniteEuclideanDistortion dX n :=
  infSemimetricDistortion_le_of_dist_eq dX (euclideanToLp2 n) dist_euclideanToLp2

/-- Antitonicity of finite-dimensional Euclidean distortion in the target dimension $n$. -/
theorem infFiniteEuclideanDistortion_antitone {X : Type*} (dX : X → X → ℝ) {m n : ℕ}
    (hmn : m ≤ n) : infFiniteEuclideanDistortion dX n ≤ infFiniteEuclideanDistortion dX m := by
  let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun x ↦
    WithLp.toLp 2 fun j ↦ if hj : j.val < m then x.ofLp ⟨j.val, hj⟩ else 0
  refine infSemimetricDistortion_le_of_dist_eq dX g fun x y ↦ ?_
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hL : (∑ i : Fin n, ((g x - g y).ofLp i) ^ 2) =
      ∑ k ∈ Finset.range n, if hk : k < m then ((x - y).ofLp ⟨k, hk⟩) ^ 2 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < m then ((x - y).ofLp ⟨k, hk⟩) ^ 2 else 0) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m <;> simp [g, hj]
  have hR : (∑ i : Fin m, ((x - y).ofLp i) ^ 2) =
      ∑ k ∈ Finset.range m, if hk : k < m then ((x - y).ofLp ⟨k, hk⟩) ^ 2 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < m then ((x - y).ofLp ⟨k, hk⟩) ^ 2 else 0) m]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hL, hR]
  exact (Finset.sum_subset (Finset.range_mono hmn) fun k _ hk ↦ by
    have hkm : ¬ k < m := by simpa [Finset.mem_range] using hk
    simp [hkm]).symm

end SemimetricDistortion

end Metric
