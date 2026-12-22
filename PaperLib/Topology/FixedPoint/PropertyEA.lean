module

public import PaperLib.Topology.FixedPoint.BoydWong
public import PaperLib.Topology.FixedPoint.JungckContraction
public import PaperLib.Topology.FixedPoint.SimulationFunction
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Topology.FixedPoint.Geraghty

/-!
# Jungck Noncompatibility, Property (E.A), and Alber–Guerre-Delabrière Weak Contractions

This module develops three foundational components of metric and topological fixed-point theory
for single self-maps and pairs of self-maps:

1. **Common fixed points, coincidence bridges, property (E.A), and Jungck noncompatibility**:
   common fixed points (`Function.IsCommonFixedPt`) and coincidence bridges for Jungck–Rhoades weak
   compatibility (`Function.WeaklyCompatible` from
   `PaperLib.Topology.FixedPoint.WeakContraction`, paired with `Function.IsCoincidencePt` from
   `PaperLib.Topology.FixedPoint.SimulationFunction`), Aamri–El Moutawakil's topological
   property (E.A) (`Topology.HasPropertyEA`, 2002), and Jungck's metric/pseudometric
   noncompatibility (`Metric.IsNoncompatiblePair`, 1986), together with the exact logical
   equivalence between noncompatibility and the negation of sequential compatibility
   (`Function.MetricCompatible` from `PaperLib.Topology.FixedPoint.JungckContraction`), the
   Hausdorff dichotomy for noncompatibility on $\mathbb{R}$, and the implication from
   noncompatibility to property (E.A).
2. **Weak control functions, single-map and relative weak contractions, and Boyd–Wong
   contractions**: continuous positive control functions on $\mathbb{R}_{\ge 0}$
   (`Metric.IsWeakControl`, bridged from `IsWeakContractionFun` in
   `PaperLib.Topology.FixedPoint.WeakContraction`) with canonical linear, monomial, and rational
   models, single-map and relative Alber–Guerre-Delabrière / Rhoades weak contractions
   (`Metric.IsWeaklyContractiveWith`, `Metric.IsWeaklyContractive`,
   `Metric.IsWeaklyContractiveWithRel`, `Metric.IsWeaklyContractiveRel`), and Boyd–Wong single-map
   and relative contractions (`Metric.IsBoydWongContractiveWith`, `Metric.IsBoydWongContractive`,
   `Metric.IsBoydWongContractiveWithRel`, `Metric.IsBoydWongContractiveRel`) together with their
   reductions to weak contractions and to `IsBoydWongContraction` from
   `PaperLib.Topology.FixedPoint.BoydWong`.
3. **Coincidence promotion, asymptotic-regularity-to-Cauchy principle, Rhoades's fixed-point
   theorem, and sharpness witnesses**: promotion of any coincidence point to the unique common
   fixed point for weakly compatible, relatively weakly contractive pairs; monotonicity,
   asymptotic regularity, and Cauchyness of weakly contractive sequences on pseudometric spaces;
   Rhoades's fixed-point and global Picard convergence theorem and Boyd–Wong's corollary (delegated
   to `IsBoydWongContraction.existsUnique_fixedPt` in `PaperLib.Topology.FixedPoint.BoydWong`);
   and the nonlinear non-Banach witness $x \mapsto x / (1 + x)$ on $\mathbb{R}_{\ge 0}$ (delegated
   to `rhoadesRationalMap` in `PaperLib.Topology.FixedPoint.WeakContraction`) alongside translation
   sharpness $x \mapsto x + 1$ on $\mathbb{R}$.

## Main declarations

- `Function.IsCommonFixedPt`, `Function.isCoincidencePt_comm`,
  `Function.WeaklyCompatible.commute_of_isCoincidencePt`,
  `Function.WeaklyCompatible.isCoincidencePt_apply`: common fixed points and coincidence-point
  bridges for `Function.WeaklyCompatible`.
- `Topology.HasPropertyEA`: Aamri–El Moutawakil property (E.A) on topological spaces.
- `Metric.IsNoncompatiblePair`, `Metric.isNoncompatiblePair_iff_not_metricCompatible`,
  `Metric.isNoncompatiblePair_iff_limit_ne_zero_or_not_exists`,
  `Metric.IsNoncompatiblePair.hasPropertyEA`: Jungck noncompatibility and its equivalence and
  implication hierarchy.
- `Metric.IsWeakControl`, `Metric.isWeakControl_const_mul`, `Metric.isWeakControl_const_mul_pow`,
  `Metric.isWeakControl_sq_div_one_add`: continuous positive control functions and canonical
  models.
- `Metric.IsWeaklyContractiveWith`, `Metric.IsWeaklyContractive`,
  `Metric.IsWeaklyContractiveWithRel`, `Metric.IsWeaklyContractiveRel`: single-map and relative
  Alber–Guerre-Delabrière / Rhoades weak contractions.
- `Metric.IsWeaklyContractiveRel.eq_of_isCommonFixedPt`,
  `Metric.IsWeaklyContractiveRel.isCommonFixedPt_of_isCoincidencePt`,
  `Metric.IsWeaklyContractiveRel.existsUnique_commonFixedPt_of_exists_isCoincidencePt`:
  coincidence-to-common-fixed-point promotion and uniqueness.
- `Metric.IsWeakControl.tendsto_dist_succ_zero_of_step_le`,
  `Metric.IsWeakControl.cauchySeq_of_dist_succ_le`: step-decay and Cauchy principles for weakly
  contractive sequences on pseudometric spaces.
- `Metric.IsWeaklyContractive.existsUnique_fixedPt`, `Metric.IsWeaklyContractive.fixedPoint`,
  `Metric.IsWeaklyContractive.tendsto_iterate`: Rhoades's fixed-point and global Picard
  convergence theorems.
- `Metric.IsBoydWongContractiveWith`, `Metric.IsBoydWongContractive`,
  `Metric.IsBoydWongContractiveWithRel`, `Metric.IsBoydWongContractiveRel`,
  `Metric.IsBoydWongContractiveWithRel.isWeaklyContractiveWithRel`,
  `Metric.IsBoydWongContractive.existsUnique_fixedPt`: Boyd–Wong contractions and their reduction
  to weak contractions.
- `Metric.nnrealFracMap`, `Metric.isWeaklyContractiveWith_nnrealFracMap`,
  `Metric.not_contractingWith_nnrealFracMap`, `Metric.not_isWeaklyContractive_add_one`:
  nonlinear non-Banach witness and translation sharpness.

## References

* G. V. R. Babu, Alemayehu G. Negash, *A Common Fixed Point Theorem For Weakly Compatible
  Mappings Satisfying Property (E. A)*, arXiv:2508.00839 (2025) (source licensed under CC BY
  4.0).
-/

public section

/-! ### 1. Coincidence Points, Common Fixed Points, and Weak Compatibility -/

namespace Function

section CoincidenceAndWeakCompatibility

variable {X : Type*} {f T : X → X} {x : X}

/-- Coincidence points are invariant under swapping $f$ and $T$. -/
theorem isCoincidencePt_comm : IsCoincidencePt f T x ↔ IsCoincidencePt T f x :=
  ⟨IsCoincidencePt.symm, IsCoincidencePt.symm⟩

/-- A point $x \in X$ is a *common fixed point* of $f, T : X \to X$ if $x$ is fixed by both $f$
and $T$. -/
@[expose]
def IsCommonFixedPt (f T : X → X) (x : X) : Prop := IsFixedPt f x ∧ IsFixedPt T x

lemma isCommonFixedPt_def (f T : X → X) (x : X) :
    IsCommonFixedPt f T x = (IsFixedPt f x ∧ IsFixedPt T x) := rfl

@[simp, grind =]
theorem isCommonFixedPt_iff : IsCommonFixedPt f T x ↔ f x = x ∧ T x = x := Iff.rfl

/-- Characterization of `Function.IsCommonFixedPt` in terms of `Function.IsFixedPt`. -/
theorem isCommonFixedPt_iff_isFixedPt :
    IsCommonFixedPt f T x ↔ IsFixedPt f x ∧ IsFixedPt T x := Iff.rfl

/-- A common fixed point of $(f, T)$ is a fixed point of $f$. -/
theorem IsCommonFixedPt.left (h : IsCommonFixedPt f T x) : IsFixedPt f x := h.1

/-- A common fixed point of $(f, T)$ is a fixed point of $T$. -/
theorem IsCommonFixedPt.right (h : IsCommonFixedPt f T x) : IsFixedPt T x := h.2

/-- Symmetry of common fixed points in the pair $(f, T)$. -/
theorem IsCommonFixedPt.symm (h : IsCommonFixedPt f T x) : IsCommonFixedPt T f x := ⟨h.2, h.1⟩

/-- Common fixed points are invariant under swapping $f$ and $T$. -/
theorem isCommonFixedPt_comm : IsCommonFixedPt f T x ↔ IsCommonFixedPt T f x :=
  ⟨IsCommonFixedPt.symm, IsCommonFixedPt.symm⟩

/-- Every common fixed point of $(f, T)$ is a coincidence point of $(f, T)$. -/
theorem IsCommonFixedPt.isCoincidencePt (h : IsCommonFixedPt f T x) : IsCoincidencePt f T x :=
  h.1.eq.trans h.2.eq.symm

/-- At any coincidence point of a weakly compatible pair $(f, T)$, the compositions $f(T(x))$ and
$T(f(x))$ coincide. -/
theorem WeaklyCompatible.commute_of_isCoincidencePt (h : WeaklyCompatible f T)
    (hx : IsCoincidencePt f T x) : f (T x) = T (f x) := h x hx

/-- If $(f, T)$ is weakly compatible and $x$ is a coincidence point, then $f(x)$ is again a
coincidence point of $(f, T)$. -/
theorem WeaklyCompatible.isCoincidencePt_apply (h : WeaklyCompatible f T)
    (hx : IsCoincidencePt f T x) : IsCoincidencePt f T (f x) := by
  rw [isCoincidencePt_iff, ← h.commute_of_isCoincidencePt hx, isCoincidencePt_iff.mp hx]

end CoincidenceAndWeakCompatibility

end Function

/-! ### 2. Property (E.A) on Topological Spaces -/

namespace Topology

section PropertyEA

open Filter

variable {X : Type*} [TopologicalSpace X] {f T : X → X}

/-- A pair of self-maps $f, T : X \to X$ on a topological space satisfies *property (E.A)*
(Aamri–El Moutawakil) if there exist a sequence $(u_n)$ in $X$ and a point $t \in X$ such that
$f(u_n) \to t$ and $T(u_n) \to t$. -/
@[expose]
def HasPropertyEA (f T : X → X) : Prop :=
  ∃ (u : ℕ → X) (t : X),
    Tendsto (fun n ↦ f (u n)) atTop (nhds t) ∧ Tendsto (fun n ↦ T (u n)) atTop (nhds t)

lemma hasPropertyEA_def (f T : X → X) :
    HasPropertyEA f T = ∃ (u : ℕ → X) (t : X),
      Tendsto (fun n ↦ f (u n)) atTop (nhds t) ∧ Tendsto (fun n ↦ T (u n)) atTop (nhds t) := rfl

@[grind =]
theorem hasPropertyEA_iff :
    HasPropertyEA f T ↔ ∃ (u : ℕ → X) (t : X),
      Tendsto (fun n ↦ f (u n)) atTop (nhds t) ∧ Tendsto (fun n ↦ T (u n)) atTop (nhds t) :=
  Iff.rfl

/-- Symmetry of property (E.A) in the pair $(f, T)$. -/
theorem HasPropertyEA.symm (h : HasPropertyEA f T) : HasPropertyEA T f :=
  let ⟨u, t, hf, hT⟩ := h; ⟨u, t, hT, hf⟩

/-- Property (E.A) is invariant under swapping $f$ and $T$. -/
theorem hasPropertyEA_comm : HasPropertyEA f T ↔ HasPropertyEA T f :=
  ⟨HasPropertyEA.symm, HasPropertyEA.symm⟩

/-- A space admitting a pair of self-maps with property (E.A) is nonempty. -/
theorem HasPropertyEA.nonempty (h : HasPropertyEA f T) : Nonempty X :=
  let ⟨_, t, _, _⟩ := h; ⟨t⟩

/-- Any pair of self-maps admitting a coincidence point satisfies property (E.A) via the constant
sequence at that coincidence point. -/
theorem HasPropertyEA.of_isCoincidencePt {x : X} (hx : Function.IsCoincidencePt f T x) :
    HasPropertyEA f T := by
  refine ⟨fun _ ↦ x, f x, tendsto_const_nhds, ?_⟩
  rw [Function.isCoincidencePt_iff.mp hx]
  exact tendsto_const_nhds

end PropertyEA

end Topology

/-! ### 3. Jungck Noncompatibility on Pseudometric Spaces -/

namespace Metric

section Compatibility

open Filter

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {f T : X → X}

/-- A pair of self-maps $f, T : X \to X$ on a pseudometric space is *noncompatible* if there exist
a sequence $(u_n)$ in $X$ and $t \in X$ with $f(u_n) \to t$ and $T(u_n) \to t$ such that
$d(f(T(u_n)), T(f(u_n)))$ does not converge to $0$. -/
@[expose]
def IsNoncompatiblePair (f T : X → X) : Prop :=
  ∃ (u : ℕ → X) (t : X),
    Tendsto (fun n ↦ f (u n)) atTop (nhds t) ∧
    Tendsto (fun n ↦ T (u n)) atTop (nhds t) ∧
    ¬ Tendsto (fun n ↦ dist (f (T (u n))) (T (f (u n)))) atTop (nhds 0)

lemma isNoncompatiblePair_def (f T : X → X) :
    IsNoncompatiblePair f T = ∃ (u : ℕ → X) (t : X),
      Tendsto (fun n ↦ f (u n)) atTop (nhds t) ∧ Tendsto (fun n ↦ T (u n)) atTop (nhds t) ∧
      ¬ Tendsto (fun n ↦ dist (f (T (u n))) (T (f (u n)))) atTop (nhds 0) := rfl

@[grind =]
theorem isNoncompatiblePair_iff :
    IsNoncompatiblePair f T ↔ ∃ (u : ℕ → X) (t : X),
      Tendsto (fun n ↦ f (u n)) atTop (nhds t) ∧ Tendsto (fun n ↦ T (u n)) atTop (nhds t) ∧
      ¬ Tendsto (fun n ↦ dist (f (T (u n))) (T (f (u n)))) atTop (nhds 0) := Iff.rfl

/-- Noncompatibility is logically equivalent to the negation of Jungck sequential compatibility
(`Function.MetricCompatible`). -/
theorem isNoncompatiblePair_iff_not_metricCompatible :
    IsNoncompatiblePair f T ↔ ¬ Function.MetricCompatible f T := by
  rw [isNoncompatiblePair_iff, Function.metricCompatible_iff]
  push Not
  rfl

/-- Hausdorff dichotomy characterization of noncompatibility: $(f, T)$ is noncompatible if and only
if there exist a sequence $(u_n)$ and $t \in X$ with $f(u_n) \to t$ and $T(u_n) \to t$ such that
$d(f(T(u_n)), T(f(u_n)))$ either converges to a nonzero real limit or fails to converge to any
real limit. -/
theorem isNoncompatiblePair_iff_limit_ne_zero_or_not_exists :
    IsNoncompatiblePair f T ↔
      ∃ (u : ℕ → X) (t : X),
        Tendsto (fun n ↦ f (u n)) atTop (nhds t) ∧
        Tendsto (fun n ↦ T (u n)) atTop (nhds t) ∧
        ((∃ l : ℝ, l ≠ 0 ∧ Tendsto (fun n ↦ dist (f (T (u n))) (T (f (u n)))) atTop (nhds l)) ∨
          ¬ ∃ l : ℝ, Tendsto (fun n ↦ dist (f (T (u n))) (T (f (u n)))) atTop (nhds l)) := by
  rw [isNoncompatiblePair_iff]
  refine exists_congr fun u ↦ exists_congr fun t ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hnot
    by_cases hex : ∃ l : ℝ, Tendsto (fun n ↦ dist (f (T (u n))) (T (f (u n)))) atTop (nhds l)
    · obtain ⟨l, hl⟩ := hex
      refine Or.inl ⟨l, ?_, hl⟩
      rintro rfl; exact hnot hl
    · exact Or.inr hex
  · rintro (⟨l, hl0, hl⟩ | hno) hzero
    · exact hl0 (tendsto_nhds_unique hl hzero)
    · exact hno ⟨0, hzero⟩

/-- Symmetry of noncompatibility in the pair $(f, T)$. -/
theorem IsNoncompatiblePair.symm (h : IsNoncompatiblePair f T) : IsNoncompatiblePair T f := by
  obtain ⟨u, t, hf, hT, hnot⟩ := h
  refine ⟨u, t, hT, hf, ?_⟩
  simpa only [dist_comm] using hnot

/-- Noncompatibility is invariant under swapping $f$ and $T$. -/
theorem isNoncompatiblePair_comm : IsNoncompatiblePair f T ↔ IsNoncompatiblePair T f :=
  ⟨IsNoncompatiblePair.symm, IsNoncompatiblePair.symm⟩

/-- Every noncompatible pair of self-maps on a pseudometric space satisfies property (E.A). -/
theorem IsNoncompatiblePair.hasPropertyEA (h : IsNoncompatiblePair f T) :
    Topology.HasPropertyEA f T :=
  let ⟨u, t, hf, hT, _⟩ := h; ⟨u, t, hf, hT⟩

end PseudoMetric

end Compatibility

/-! ### 4. Weak Control Functions and Canonical Models -/

section WeakControl

open Filter

variable {φ : NNReal → NNReal}

/-- A function $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is a *weak control function*
if it is continuous, vanishes at $0$, and is strictly positive on $(0, \infty)$. -/
@[expose]
def IsWeakControl (φ : NNReal → NNReal) : Prop :=
  Continuous φ ∧ φ 0 = 0 ∧ ∀ t : NNReal, 0 < t → 0 < φ t

lemma isWeakControl_def (φ : NNReal → NNReal) :
    IsWeakControl φ = (Continuous φ ∧ φ 0 = 0 ∧ ∀ t : NNReal, 0 < t → 0 < φ t) := rfl

@[grind =]
theorem isWeakControl_iff :
    IsWeakControl φ ↔ Continuous φ ∧ φ 0 = 0 ∧ ∀ t : NNReal, 0 < t → 0 < φ t := Iff.rfl

/-- A weak control function is continuous on $\mathbb{R}_{\ge 0}$. -/
theorem IsWeakControl.continuous (hφ : IsWeakControl φ) : Continuous φ := hφ.1

/-- A weak control function vanishes at $0$. -/
theorem IsWeakControl.map_zero (hφ : IsWeakControl φ) : φ 0 = 0 := hφ.2.1

/-- A weak control function is strictly positive at every strictly positive argument. -/
theorem IsWeakControl.pos_of_pos (hφ : IsWeakControl φ) {t : NNReal} (ht : 0 < t) :
    0 < φ t := hφ.2.2 t ht

/-- A weak control function vanishes at $t \in \mathbb{R}_{\ge 0}$ if and only if $t = 0$. -/
theorem IsWeakControl.eq_zero_iff (hφ : IsWeakControl φ) {t : NNReal} :
    φ t = 0 ↔ t = 0 := by
  constructor
  · intro ht
    by_contra hne
    exact (hφ.pos_of_pos (pos_iff_ne_zero.mpr hne)).ne' ht
  · rintro rfl
    exact hφ.map_zero

/-- Defect cancellation for a weak control function: if $a \le a - \varphi(b)$ in $\mathbb{R}$,
then $b = 0$. -/
theorem IsWeakControl.eq_zero_of_le_sub (hφ : IsWeakControl φ) {a : ℝ} {b : NNReal}
    (hle : a ≤ a - (φ b : ℝ)) : b = 0 := by
  have hle0 : (φ b : ℝ) ≤ 0 := by linarith
  have hge0 : (0 : ℝ) ≤ (φ b : ℝ) := NNReal.coe_nonneg _
  have hcoe : (φ b : ℝ) = 0 := le_antisymm hle0 hge0
  exact hφ.eq_zero_iff.mp (NNReal.coe_eq_zero.mp hcoe)

/-- Every `IsWeakContractionFun` from `PaperLib.Topology.FixedPoint.WeakContraction` restricts
to a `Metric.IsWeakControl` on $\mathbb{R}_{\ge 0}$. -/
theorem _root_.IsWeakContractionFun.isWeakControl {ψ : ℝ → ℝ} (hψ : IsWeakContractionFun ψ) :
    IsWeakControl (fun t : NNReal ↦ Real.toNNReal (ψ t)) := by
  refine ⟨?_, by simp [hψ.map_zero], fun t ht ↦ ?_⟩
  · exact continuous_real_toNNReal.comp
      (hψ.continuousOn.comp_continuous NNReal.continuous_coe fun x ↦ NNReal.coe_nonneg x)
  · exact Real.toNNReal_pos.mpr (hψ.map_pos (NNReal.coe_pos.mpr ht))

/-- For every $c > 0$, the linear function $t \mapsto c \cdot t$ is a weak control function. -/
theorem isWeakControl_const_mul {c : NNReal} (hc : 0 < c) :
    IsWeakControl (fun t : NNReal ↦ c * t) :=
  ⟨continuous_const.mul continuous_id, mul_zero c, fun _ ht ↦ mul_pos hc ht⟩

/-- For every $c > 0$ and every positive integer $k \ge 1$, the monomial $t \mapsto c \cdot t^k$ is
a weak control function. -/
theorem isWeakControl_const_mul_pow {c : NNReal} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    IsWeakControl (fun t : NNReal ↦ c * t ^ k) := by
  refine ⟨continuous_const.mul (continuous_pow k), ?_, fun _ ht ↦ mul_pos hc (pow_pos ht k)⟩
  dsimp only
  rw [zero_pow (by omega), mul_zero]

/-- The rational function $t \mapsto t^2 / (1 + t)$ on $\mathbb{R}_{\ge 0}$ is a weak control
function. -/
theorem isWeakControl_sq_div_one_add :
    IsWeakControl (fun t : NNReal ↦ t ^ 2 / (1 + t)) := by
  refine ⟨?_, by simp,
    fun t ht ↦ div_pos (pow_pos ht 2) (add_pos_of_pos_of_nonneg zero_lt_one zero_le)⟩
  exact (continuous_pow 2).div (continuous_const.add continuous_id)
    fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one zero_le).ne'

end WeakControl

/-! ### 5. Single-Map and Relative Weak Contractions -/

section WeakContractionDefs

variable {X : Type*} [PseudoMetricSpace X] {φ : NNReal → NNReal} {T f : X → X}

/-- A self-map $T : X \to X$ on a pseudometric space is *weakly contractive with control $\varphi$*
if $\varphi$ is a weak control function and $d(T(x), T(y)) \le d(x, y) - \varphi(d(x, y))$ for all
$x, y \in X$. -/
@[expose]
def IsWeaklyContractiveWith (φ : NNReal → NNReal) (T : X → X) : Prop :=
  IsWeakControl φ ∧ ∀ x y : X, dist (T x) (T y) ≤ dist x y - (φ (nnDist x y) : ℝ)

lemma isWeaklyContractiveWith_def (φ : NNReal → NNReal) (T : X → X) :
    IsWeaklyContractiveWith φ T =
      (IsWeakControl φ ∧ ∀ x y : X, dist (T x) (T y) ≤ dist x y - (φ (nnDist x y) : ℝ)) := rfl

@[grind =]
theorem isWeaklyContractiveWith_iff :
    IsWeaklyContractiveWith φ T ↔
      IsWeakControl φ ∧ ∀ x y : X, dist (T x) (T y) ≤ dist x y - (φ (nnDist x y) : ℝ) := Iff.rfl

/-- A self-map $T : X \to X$ on a pseudometric space is *weakly contractive*
(Alber–Guerre-Delabrière / Rhoades) if it is weakly contractive with respect to some weak control
function $\varphi$. -/
@[expose]
def IsWeaklyContractive (T : X → X) : Prop :=
  ∃ φ : NNReal → NNReal, IsWeaklyContractiveWith φ T

lemma isWeaklyContractive_def (T : X → X) :
    IsWeaklyContractive T = ∃ φ : NNReal → NNReal, IsWeaklyContractiveWith φ T := rfl

@[grind =]
theorem isWeaklyContractive_iff :
    IsWeaklyContractive T ↔ ∃ φ : NNReal → NNReal, IsWeaklyContractiveWith φ T := Iff.rfl

/-- A self-map $T : X \to X$ is *weakly contractive relative to $f : X \to X$ with control
$\varphi$* if $\varphi$ is a weak control function and
$d(T(x), T(y)) \le d(f(x), f(y)) - \varphi(d(f(x), f(y)))$ for all $x, y \in X$. -/
@[expose]
def IsWeaklyContractiveWithRel (φ : NNReal → NNReal) (T f : X → X) : Prop :=
  IsWeakControl φ ∧ ∀ x y : X, dist (T x) (T y) ≤ dist (f x) (f y) - (φ (nnDist (f x) (f y)) : ℝ)

lemma isWeaklyContractiveWithRel_def (φ : NNReal → NNReal) (T f : X → X) :
    IsWeaklyContractiveWithRel φ T f =
      (IsWeakControl φ ∧
        ∀ x y : X, dist (T x) (T y) ≤ dist (f x) (f y) - (φ (nnDist (f x) (f y)) : ℝ)) := rfl

@[grind =]
theorem isWeaklyContractiveWithRel_iff :
    IsWeaklyContractiveWithRel φ T f ↔
      IsWeakControl φ ∧
        ∀ x y : X, dist (T x) (T y) ≤ dist (f x) (f y) - (φ (nnDist (f x) (f y)) : ℝ) := Iff.rfl

/-- A self-map $T : X \to X$ is *weakly contractive relative to $f : X \to X$* if it is weakly
contractive relative to $f$ with respect to some weak control function $\varphi$. -/
@[expose]
def IsWeaklyContractiveRel (T f : X → X) : Prop :=
  ∃ φ : NNReal → NNReal, IsWeaklyContractiveWithRel φ T f

lemma isWeaklyContractiveRel_def (T f : X → X) :
    IsWeaklyContractiveRel T f = ∃ φ : NNReal → NNReal, IsWeaklyContractiveWithRel φ T f := rfl

@[grind =]
theorem isWeaklyContractiveRel_iff :
    IsWeaklyContractiveRel T f ↔ ∃ φ : NNReal → NNReal, IsWeaklyContractiveWithRel φ T f := Iff.rfl

@[simp, grind =]
theorem isWeaklyContractiveWithRel_id_iff :
    IsWeaklyContractiveWithRel φ T id ↔ IsWeaklyContractiveWith φ T := Iff.rfl

@[simp, grind =]
theorem isWeaklyContractiveRel_id_iff :
    IsWeaklyContractiveRel T id ↔ IsWeaklyContractive T := Iff.rfl

/-- Every Rhoades weak contraction (`_root_.IsWeaklyContractive` from
`PaperLib.Topology.FixedPoint.WeakContraction`) satisfies `Metric.IsWeaklyContractive`. -/
theorem _root_.IsWeaklyContractive.metric_isWeaklyContractive
    (h : _root_.IsWeaklyContractive T) : IsWeaklyContractive T :=
  let ⟨ψ, hψ, hineq⟩ := h
  ⟨fun t ↦ Real.toNNReal (ψ t), hψ.isWeakControl, fun x y ↦ by
    dsimp only
    rw [Real.coe_toNNReal _ (hψ.map_nonneg (NNReal.coe_nonneg _)), coe_nnDist]
    exact hineq x y⟩

/-- Every Beg–Abbas relative weak contraction (`_root_.IsWeaklyContractiveWrt` from
`PaperLib.Topology.FixedPoint.WeakContraction`) satisfies `Metric.IsWeaklyContractiveRel`. -/
theorem _root_.IsWeaklyContractiveWrt.metric_isWeaklyContractiveRel
    (h : _root_.IsWeaklyContractiveWrt T f) : IsWeaklyContractiveRel T f :=
  let ⟨ψ, hψ, hineq⟩ := h
  ⟨fun t ↦ Real.toNNReal (ψ t), hψ.isWeakControl, fun x y ↦ by
    dsimp only
    rw [Real.coe_toNNReal _ (hψ.map_nonneg (NNReal.coe_nonneg _)), coe_nnDist]
    exact hineq x y⟩

/-- Forgetting the control function converts `IsWeaklyContractiveWithRel` into
`IsWeaklyContractiveRel`. -/
theorem IsWeaklyContractiveWithRel.isWeaklyContractiveRel
    (h : IsWeaklyContractiveWithRel φ T f) : IsWeaklyContractiveRel T f := ⟨φ, h⟩

/-- Forgetting the control function converts `IsWeaklyContractiveWith` into
`IsWeaklyContractive`. -/
theorem IsWeaklyContractiveWith.isWeaklyContractive (h : IsWeaklyContractiveWith φ T) :
    IsWeaklyContractive T := ⟨φ, h⟩

/-- A map weakly contractive relative to $f$ satisfies $d(T(x), T(y)) \le d(f(x), f(y))$ for all
$x, y \in X$. -/
theorem IsWeaklyContractiveWithRel.dist_le (h : IsWeaklyContractiveWithRel φ T f) (x y : X) :
    dist (T x) (T y) ≤ dist (f x) (f y) :=
  le_trans (h.2 x y) (sub_le_self _ (NNReal.coe_nonneg _))

/-- Every single-map weak contraction is $1$-Lipschitz ($d(T(x), T(y)) \le d(x, y)$). -/
theorem IsWeaklyContractiveWith.dist_le (h : IsWeaklyContractiveWith φ T) (x y : X) :
    dist (T x) (T y) ≤ dist x y :=
  (isWeaklyContractiveWithRel_id_iff.mpr h).dist_le x y

/-- Every single-map weak contraction is continuous. -/
theorem IsWeaklyContractiveWith.continuous (h : IsWeaklyContractiveWith φ T) : Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using h.dist_le x y).continuous

/-- Every weakly contractive self-map is continuous. -/
theorem IsWeaklyContractive.continuous (h : IsWeaklyContractive T) : Continuous T :=
  let ⟨_, hφ⟩ := h
  hφ.continuous

end WeakContractionDefs

/-! ### 6. Coincidence Promotion and Uniqueness for Weakly Contractive Pairs -/

section CoincidencePromotion

variable {X : Type*} [MetricSpace X] {T f : X → X}

/-- Common fixed points of a relatively weakly contractive pair on a metric space are unique. -/
theorem IsWeaklyContractiveRel.eq_of_isCommonFixedPt (h : IsWeaklyContractiveRel T f) {z w : X}
    (hz : Function.IsCommonFixedPt f T z) (hw : Function.IsCommonFixedPt f T w) : z = w := by
  obtain ⟨φ, hφ, hineq⟩ := h
  have hle : dist z w ≤ dist z w - (φ (nnDist z w) : ℝ) := by
    have hzw := hineq z w
    rwa [hz.left.eq, hz.right.eq, hw.left.eq, hw.right.eq] at hzw
  exact nnDist_eq_zero.mp (hφ.eq_zero_of_le_sub hle)

/-- For a weakly compatible pair $(f, T)$ on a metric space such that $T$ is weakly contractive
relative to $f$, the common value $f(u)$ of any coincidence point $u$ is a common fixed point of
$(f, T)$. -/
theorem IsWeaklyContractiveRel.isCommonFixedPt_of_isCoincidencePt
    (hwc : Function.WeaklyCompatible f T) (hcontr : IsWeaklyContractiveRel T f) {u : X}
    (hu : Function.IsCoincidencePt f T u) : Function.IsCommonFixedPt f T (f u) := by
  obtain ⟨φ, hφ, hineq⟩ := hcontr
  have hcoinc_fu : f (f u) = T (f u) :=
    Function.isCoincidencePt_iff.mp (hwc.isCoincidencePt_apply hu)
  have hle : dist (T (f u)) (f u) ≤ dist (T (f u)) (f u) - (φ (nnDist (T (f u)) (f u)) : ℝ) := by
    have hstep := hineq (f u) u
    rw [hcoinc_fu, ← Function.isCoincidencePt_iff.mp hu] at hstep
    exact hstep
  have hTfix : T (f u) = f u := nnDist_eq_zero.mp (hφ.eq_zero_of_le_sub hle)
  exact ⟨hcoinc_fu.trans hTfix, hTfix⟩

/-- If $(f, T)$ is weakly compatible on a metric space, $T$ is weakly contractive relative to $f$,
and $(f, T)$ admits a coincidence point, then $(f, T)$ admits a unique common fixed point. -/
theorem IsWeaklyContractiveRel.existsUnique_commonFixedPt_of_exists_isCoincidencePt
    (hwc : Function.WeaklyCompatible f T) (hcontr : IsWeaklyContractiveRel T f)
    (hcoinc : ∃ u : X, Function.IsCoincidencePt f T u) :
    ∃! z : X, Function.IsCommonFixedPt f T z := by
  obtain ⟨u, hu⟩ := hcoinc
  have hcfp : Function.IsCommonFixedPt f T (f u) := hcontr.isCommonFixedPt_of_isCoincidencePt hwc hu
  exact ⟨f u, hcfp, fun w hw ↦ hcontr.eq_of_isCommonFixedPt hw hcfp⟩

end CoincidencePromotion

/-! ### 7. Step-Decay, Cauchy Principle, and Rhoades's Fixed-Point Theorem -/

section SequenceConvergence

open Filter Set

variable {X : Type*} [PseudoMetricSpace X] {φ : NNReal → NNReal}

/-- Monotonicity and asymptotic regularity for a sequence satisfying a consecutive-step weak
contraction inequality on a pseudometric space. -/
theorem IsWeakControl.tendsto_dist_succ_zero_of_step_le (hφ : IsWeakControl φ) {y : ℕ → X}
    (hstep : ∀ n : ℕ,
      dist (y (n + 1)) (y (n + 2)) ≤
        dist (y n) (y (n + 1)) - (φ (nnDist (y n) (y (n + 1))) : ℝ)) :
    Antitone (fun n ↦ dist (y n) (y (n + 1))) ∧
      Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun n ↦ dist (y n) (y (n + 1))
  have hanti : Antitone a := antitone_nat_of_succ_le fun n ↦
    le_trans (hstep n) (sub_le_self _ (NNReal.coe_nonneg _))
  refine ⟨hanti, ?_⟩
  have hbdd : BddBelow (range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  let r : ℝ := ⨅ n, a n
  have htend : Tendsto a atTop (nhds r) := tendsto_atTop_ciInf hanti hbdd
  have hr_nn : 0 ≤ r := le_ciInf fun _ ↦ dist_nonneg
  let rNN : NNReal := ⟨r, hr_nn⟩
  have hnn_tend : Tendsto (fun n ↦ nnDist (y n) (y (n + 1))) atTop (nhds rNN) := by
    rw [← NNReal.tendsto_coe]
    exact htend
  have hφ_tend : Tendsto (fun n ↦ (φ (nnDist (y n) (y (n + 1))) : ℝ)) atTop (nhds (φ rNN : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp
      (hφ.continuous.continuousAt.tendsto.comp hnn_tend)
  have hr_le : r ≤ r - (φ rNN : ℝ) :=
    le_of_tendsto_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr htend) (htend.sub hφ_tend)
      (Eventually.of_forall hstep)
  have hr0 : r = 0 := NNReal.coe_eq_zero.mpr (hφ.eq_zero_of_le_sub hr_le)
  rwa [hr0] at htend

/-- General asymptotic-regularity-to-Cauchy principle for weak contractions on a pseudometric
space: any sequence satisfying $d(y_{m+1}, y_{n+1}) \le d(y_m, y_n) - \varphi(d(y_m, y_n))$ for
all $m, n \in \mathbb{N}$ is Cauchy. -/
theorem IsWeakControl.cauchySeq_of_dist_succ_le (hφ : IsWeakControl φ) {y : ℕ → X}
    (hstep : ∀ m n : ℕ,
      dist (y (m + 1)) (y (n + 1)) ≤ dist (y m) (y n) - (φ (nnDist (y m) (y n)) : ℝ)) :
    CauchySeq y := by
  have hconsec : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (nhds 0) :=
    (hφ.tendsto_dist_succ_zero_of_step_le fun n ↦ hstep n (n + 1)).2
  by_contra hnot
  obtain ⟨ε, hε, m, n, _, ht1, ht2⟩ :=
    exists_subseq_dist_tendsto_of_not_cauchySeq hconsec hnot
  let εNN : NNReal := ⟨ε, le_of_lt hε⟩
  have hnn_tend : Tendsto (fun k ↦ nnDist (y (m k)) (y (n k))) atTop (nhds εNN) := by
    rw [← NNReal.tendsto_coe]
    exact ht1
  have hφ_tend :
      Tendsto (fun k ↦ (φ (nnDist (y (m k)) (y (n k))) : ℝ)) atTop (nhds (φ εNN : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp
      (hφ.continuous.continuousAt.tendsto.comp hnn_tend)
  have hle : ε ≤ ε - (φ εNN : ℝ) :=
    le_of_tendsto_of_tendsto ht2 (ht1.sub hφ_tend)
      (Eventually.of_forall fun k ↦ hstep (m k) (n k))
  have hε0 : ε = 0 := NNReal.coe_eq_zero.mpr (hφ.eq_zero_of_le_sub hle)
  exact hε.ne' hε0

end SequenceConvergence

section RhoadesFixedPoint

open Filter

/-- Every `Metric.IsWeaklyContractiveWith` map on a pseudometric space is an
`IsBoydWongContraction` (from `PaperLib.Topology.FixedPoint.BoydWong`) with continuous control
$\varphi_{\mathrm{BW}}(r) = \max(r - \varphi(r_+), 0)$. -/
theorem IsWeaklyContractiveWith.isBoydWongContraction {X : Type*} [PseudoMetricSpace X]
    {φ : NNReal → NNReal} {T : X → X} (h : IsWeaklyContractiveWith φ T) :
    _root_.IsBoydWongContraction (fun r : ℝ ↦ max (r - (φ r.toNNReal : ℝ)) 0) T := by
  refine ⟨⟨fun _ _ ↦ le_max_right _ _, ?_, fun r hr ↦ ?_⟩, fun x y ↦ ?_⟩
  · exact ((continuous_id.sub (NNReal.continuous_coe.comp
      (h.1.continuous.comp continuous_real_toNNReal))).max continuous_const).continuousOn
  · exact max_lt
      (sub_lt_self r (NNReal.coe_pos.mpr (h.1.pos_of_pos (Real.toNNReal_pos.mpr hr)))) hr
  · have hnn : (dist x y).toNNReal = nnDist x y :=
      NNReal.eq (by simp [Real.coe_toNNReal _ dist_nonneg])
    dsimp only
    rw [hnn]
    exact (h.2 x y).trans (le_max_left _ _)

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X}

/-- **Rhoades's Fixed-Point Theorem**: every weakly contractive self-map on a nonempty complete
metric space admits a unique fixed point (delegated to `IsBoydWongContraction.existsUnique_fixedPt`
in `PaperLib.Topology.FixedPoint.BoydWong`). -/
theorem IsWeaklyContractive.existsUnique_fixedPt (h : IsWeaklyContractive T) :
    ∃! z : X, Function.IsFixedPt T z :=
  let ⟨_, hφ⟩ := h
  hφ.isBoydWongContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a weakly contractive self-map on a nonempty complete metric
space. -/
@[expose]
noncomputable def IsWeaklyContractive.fixedPoint (h : IsWeaklyContractive T) : X :=
  h.existsUnique_fixedPt.choose

lemma IsWeaklyContractive.fixedPoint_def (h : IsWeaklyContractive T) :
    h.fixedPoint = h.existsUnique_fixedPt.choose := rfl

/-- `Metric.IsWeaklyContractive.fixedPoint` is fixed by $T$. -/
theorem IsWeaklyContractive.isFixedPt_fixedPoint (h : IsWeaklyContractive T) :
    Function.IsFixedPt T h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `Metric.IsWeaklyContractive.fixedPoint`. -/
theorem IsWeaklyContractive.eq_fixedPoint_of_isFixedPt (h : IsWeaklyContractive T) {w : X}
    (hw : Function.IsFixedPt T w) : w = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 w hw

/-- Global Picard orbit convergence for a weakly contractive self-map on a nonempty complete metric
space: for every $x_0 \in X$, the orbit $(T^{[n]}(x_0))_{n \in \mathbb{N}}$ converges to
`h.fixedPoint`. -/
theorem IsWeaklyContractive.tendsto_iterate (h : IsWeaklyContractive T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) :=
  let ⟨_, hφ⟩ := h
  hφ.isBoydWongContraction.tendsto_iterate_of_isFixedPt h.isFixedPt_fixedPoint x₀

end RhoadesFixedPoint

/-! ### 8. Boyd–Wong Contractions and Reduction to Weak Contractions -/

section BoydWong

section BoydWongDefs

variable {X : Type*} [PseudoMetricSpace X] {ψ : NNReal → NNReal} {T f : X → X}

/-- A self-map $T : X \to X$ on a pseudometric space is *Boyd–Wong contractive with control
$\psi$* if $\psi$ is a weak control function with $\psi(t) < t$ for all $t > 0$ and
$d(T(x), T(y)) \le \psi(d(x, y))$ for all $x, y \in X$. -/
@[expose]
def IsBoydWongContractiveWith (ψ : NNReal → NNReal) (T : X → X) : Prop :=
  IsWeakControl ψ ∧ (∀ t : NNReal, 0 < t → ψ t < t) ∧
    ∀ x y : X, dist (T x) (T y) ≤ (ψ (nnDist x y) : ℝ)

lemma isBoydWongContractiveWith_def (ψ : NNReal → NNReal) (T : X → X) :
    IsBoydWongContractiveWith ψ T =
      (IsWeakControl ψ ∧ (∀ t : NNReal, 0 < t → ψ t < t) ∧
        ∀ x y : X, dist (T x) (T y) ≤ (ψ (nnDist x y) : ℝ)) := rfl

@[grind =]
theorem isBoydWongContractiveWith_iff :
    IsBoydWongContractiveWith ψ T ↔
      IsWeakControl ψ ∧ (∀ t : NNReal, 0 < t → ψ t < t) ∧
        ∀ x y : X, dist (T x) (T y) ≤ (ψ (nnDist x y) : ℝ) := Iff.rfl

/-- A self-map $T : X \to X$ on a pseudometric space is *Boyd–Wong contractive* if it is Boyd–Wong
contractive with respect to some control function $\psi$. -/
@[expose]
def IsBoydWongContractive (T : X → X) : Prop :=
  ∃ ψ : NNReal → NNReal, IsBoydWongContractiveWith ψ T

lemma isBoydWongContractive_def (T : X → X) :
    IsBoydWongContractive T = ∃ ψ : NNReal → NNReal, IsBoydWongContractiveWith ψ T := rfl

@[grind =]
theorem isBoydWongContractive_iff :
    IsBoydWongContractive T ↔ ∃ ψ : NNReal → NNReal, IsBoydWongContractiveWith ψ T := Iff.rfl

/-- A self-map $T : X \to X$ is *Boyd–Wong contractive relative to $f : X \to X$ with control
$\psi$* if $\psi$ is a weak control function with $\psi(t) < t$ for all $t > 0$ and
$d(T(x), T(y)) \le \psi(d(f(x), f(y)))$ for all $x, y \in X$. -/
@[expose]
def IsBoydWongContractiveWithRel (ψ : NNReal → NNReal) (T f : X → X) : Prop :=
  IsWeakControl ψ ∧ (∀ t : NNReal, 0 < t → ψ t < t) ∧
    ∀ x y : X, dist (T x) (T y) ≤ (ψ (nnDist (f x) (f y)) : ℝ)

lemma isBoydWongContractiveWithRel_def (ψ : NNReal → NNReal) (T f : X → X) :
    IsBoydWongContractiveWithRel ψ T f =
      (IsWeakControl ψ ∧ (∀ t : NNReal, 0 < t → ψ t < t) ∧
        ∀ x y : X, dist (T x) (T y) ≤ (ψ (nnDist (f x) (f y)) : ℝ)) := rfl

@[grind =]
theorem isBoydWongContractiveWithRel_iff :
    IsBoydWongContractiveWithRel ψ T f ↔
      IsWeakControl ψ ∧ (∀ t : NNReal, 0 < t → ψ t < t) ∧
        ∀ x y : X, dist (T x) (T y) ≤ (ψ (nnDist (f x) (f y)) : ℝ) := Iff.rfl

/-- A self-map $T : X \to X$ is *Boyd–Wong contractive relative to $f : X \to X$* if it is
Boyd–Wong contractive relative to $f$ with respect to some control function $\psi$. -/
@[expose]
def IsBoydWongContractiveRel (T f : X → X) : Prop :=
  ∃ ψ : NNReal → NNReal, IsBoydWongContractiveWithRel ψ T f

lemma isBoydWongContractiveRel_def (T f : X → X) :
    IsBoydWongContractiveRel T f = ∃ ψ : NNReal → NNReal, IsBoydWongContractiveWithRel ψ T f := rfl

@[grind =]
theorem isBoydWongContractiveRel_iff :
    IsBoydWongContractiveRel T f ↔ ∃ ψ : NNReal → NNReal, IsBoydWongContractiveWithRel ψ T f :=
  Iff.rfl

@[simp, grind =]
theorem isBoydWongContractiveWithRel_id_iff :
    IsBoydWongContractiveWithRel ψ T id ↔ IsBoydWongContractiveWith ψ T := Iff.rfl

@[simp, grind =]
theorem isBoydWongContractiveRel_id_iff :
    IsBoydWongContractiveRel T id ↔ IsBoydWongContractive T := Iff.rfl

/-- Every `Metric.IsBoydWongContractiveWith` map on a pseudometric space is an
`IsBoydWongContraction` from `PaperLib.Topology.FixedPoint.BoydWong`. -/
theorem IsBoydWongContractiveWith.isBoydWongContraction
    (h : IsBoydWongContractiveWith ψ T) :
    _root_.IsBoydWongContraction (fun r : ℝ ↦ (ψ r.toNNReal : ℝ)) T := by
  refine ⟨⟨fun _ _ ↦ NNReal.coe_nonneg _, ?_, fun r hr ↦ ?_⟩, fun x y ↦ ?_⟩
  · exact (NNReal.continuous_coe.comp
      (h.1.continuous.comp continuous_real_toNNReal)).continuousOn
  · have hlt : (ψ r.toNNReal : ℝ) < (r.toNNReal : ℝ) :=
      NNReal.coe_lt_coe.mpr (h.2.1 r.toNNReal (Real.toNNReal_pos.mpr hr))
    rwa [Real.coe_toNNReal r hr.le] at hlt
  · have hnn : (dist x y).toNNReal = nnDist x y :=
      NNReal.eq (by simp [Real.coe_toNNReal _ dist_nonneg])
    dsimp only
    rw [hnn]
    exact h.2.2 x y

/-- Every relative Boyd–Wong contraction with control $\psi$ is a relative weak contraction with
control $\varphi(t) := t - \psi(t)$. -/
theorem IsBoydWongContractiveWithRel.isWeaklyContractiveWithRel
    (h : IsBoydWongContractiveWithRel ψ T f) :
    IsWeaklyContractiveWithRel (fun t ↦ t - ψ t) T f := by
  obtain ⟨hψ, hlt, hineq⟩ := h
  have hle : ∀ t : NNReal, ψ t ≤ t := fun t ↦ by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h0 | ht
    · rw [← h0, hψ.map_zero]
    · exact le_of_lt (hlt t ht)
  refine ⟨⟨continuous_id.sub hψ.continuous, by simp [hψ.map_zero],
    fun t ht ↦ tsub_pos_of_lt (hlt t ht)⟩, fun x y ↦ ?_⟩
  have hsub : ((nnDist (f x) (f y) - ψ (nnDist (f x) (f y)) : NNReal) : ℝ) =
      dist (f x) (f y) - (ψ (nnDist (f x) (f y)) : ℝ) := by
    rw [NNReal.coe_sub (hle _), coe_nnDist]
  rw [hsub, sub_sub_cancel]
  exact hineq x y

/-- Every relative Boyd–Wong contraction is a relative weak contraction. -/
theorem IsBoydWongContractiveRel.isWeaklyContractiveRel (h : IsBoydWongContractiveRel T f) :
    IsWeaklyContractiveRel T f :=
  let ⟨_, hψ⟩ := h
  ⟨_, hψ.isWeaklyContractiveWithRel⟩

/-- Every single-map Boyd–Wong contraction is a single-map weak contraction. -/
theorem IsBoydWongContractive.isWeaklyContractive (h : IsBoydWongContractive T) :
    IsWeaklyContractive T :=
  isWeaklyContractiveRel_id_iff.mp (isBoydWongContractiveRel_id_iff.mpr h).isWeaklyContractiveRel

end BoydWongDefs

section BoydWongFixedPoint

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X}

/-- **Boyd–Wong Fixed-Point Theorem**: every Boyd–Wong contractive self-map on a nonempty complete
metric space admits a unique fixed point (delegated to `IsBoydWongContraction.existsUnique_fixedPt`
in `PaperLib.Topology.FixedPoint.BoydWong`). -/
theorem IsBoydWongContractive.existsUnique_fixedPt (h : IsBoydWongContractive T) :
    ∃! z : X, Function.IsFixedPt T z :=
  let ⟨_, hψ⟩ := h
  hψ.isBoydWongContraction.existsUnique_fixedPt

end BoydWongFixedPoint

end BoydWong

/-! ### 9. Concrete Nonlinear Witness and Translation Sharpness -/

section Witnesses

/-- The canonical rational nonlinear self-map $x \mapsto x / (1 + x)$ on $\mathbb{R}_{\ge 0}$,
which is weakly contractive with control $t \mapsto t^2 / (1 + t)$ yet fails Banach's contraction
condition for every constant $k < 1$. -/
@[expose]
noncomputable def nnrealFracMap (x : NNReal) : NNReal := x / (1 + x)

lemma nnrealFracMap_def (x : NNReal) : nnrealFracMap x = x / (1 + x) := rfl

@[simp, grind =]
theorem nnrealFracMap_apply (x : NNReal) : nnrealFracMap x = x / (1 + x) := rfl

/-- `Metric.nnrealFracMap` is weakly contractive on $\mathbb{R}_{\ge 0}$ with rational control
$\varphi(t) = t^2 / (1 + t)$ (via `dist_rhoadesRationalMap_le`). -/
theorem isWeaklyContractiveWith_nnrealFracMap :
    IsWeaklyContractiveWith (fun t : NNReal ↦ t ^ 2 / (1 + t)) nnrealFracMap := by
  refine ⟨isWeakControl_sq_div_one_add, fun x y ↦ ?_⟩
  let x' : Set.Ici (0 : ℝ) := ⟨x, x.val_nonneg⟩
  let y' : Set.Ici (0 : ℝ) := ⟨y, y.val_nonneg⟩
  have h := dist_rhoadesRationalMap_le x' y'
  have hL : dist (nnrealFracMap x) (nnrealFracMap y) =
      dist (rhoadesRationalMap x') (rhoadesRationalMap y') := by
    rw [NNReal.dist_eq, Subtype.dist_eq, Real.dist_eq, coe_rhoadesRationalMap,
      coe_rhoadesRationalMap, nnrealFracMap_apply, nnrealFracMap_apply]
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, x', y']
  have hR : dist x' y' = dist x y := by rw [Subtype.dist_eq, Real.dist_eq, NNReal.dist_eq]
  have hcoe : (((nnDist x y) ^ 2 / (1 + nnDist x y) : NNReal) : ℝ) =
      (dist x y) ^ 2 / (1 + dist x y) := by
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, coe_nnDist]
  rw [hL, hcoe, ← hR]
  exact h

/-- `Metric.nnrealFracMap` fails to be a Banach contraction (`ContractingWith k`) for every
$k < 1$ (via `not_dist_le_mul_rhoadesRationalMap`). -/
theorem not_contractingWith_nnrealFracMap :
    ∀ k : NNReal, k < 1 → ¬ ContractingWith k nnrealFracMap := by
  intro k hk hcontr
  refine not_dist_le_mul_rhoadesRationalMap (k : ℝ) ⟨k.coe_nonneg, hk⟩ fun x y ↦ ?_
  have h := hcontr.dist_le_mul x.val.toNNReal y.val.toNNReal
  rw [NNReal.dist_eq, NNReal.dist_eq, nnrealFracMap_apply, nnrealFracMap_apply] at h
  simpa only [Subtype.dist_eq, Real.dist_eq, coe_rhoadesRationalMap,
    NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ x.property, Real.coe_toNNReal _ y.property] using h

/-- Translation sharpness: the unit shift $x \mapsto x + 1$ on $\mathbb{R}$ is not weakly
contractive. -/
theorem not_isWeaklyContractive_add_one : ¬ IsWeaklyContractive (fun x : ℝ ↦ x + 1) := by
  rintro ⟨φ, hφ, hineq⟩
  have h01 := hineq 0 1
  have hdist01 : dist (0 : ℝ) 1 = 1 := by simp
  have hdist12 : dist ((0 : ℝ) + 1) ((1 : ℝ) + 1) = 1 := by simp
  have hnndist01 : nnDist (0 : ℝ) 1 = 1 := NNReal.eq hdist01
  rw [hdist12, hdist01, hnndist01] at h01
  have h10 : (1 : NNReal) = 0 := hφ.eq_zero_of_le_sub h01
  exact one_ne_zero h10

end Witnesses

end Metric
