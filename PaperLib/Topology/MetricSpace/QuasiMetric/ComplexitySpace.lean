module

public import PaperLib.Order.Domain.SeqChainComplete
public import PaperLib.Topology.MetricSpace.QuasiMetric.SmythCompleteness
public import Mathlib.Data.PNat.Basic

/-!
# Schellekens' Complexity Space, Weightability, Smyth Completeness, and Recurrence Subspaces

This module develops Schellekens' complexity space `Metric.ComplexitySpace`, its directed
complexity quasi-metric `Metric.ComplexitySpace.dist`, its pointwise specialization partial order,
weightability, bicompleteness, left Smyth completeness, specialization and sequential chain
completeness, asymptotic complexity relations `Metric.ComplexitySpace.IsBigO` and
`Metric.ComplexitySpace.IsBigOmega`, pointwise evaluation continuity and closed recurrence subspaces
(`Metric.ComplexitySpace.dcSubspace`, `Metric.ComplexitySpace.linearRecSubspace`,
`Metric.ComplexitySpace.probRecSubspace`), and nontrivial separating witnesses showing that
`Metric.ComplexitySpace.dist` is neither a weak metric nor symmetric.

## Main declarations

- `Metric.ComplexitySpace`: extended positive real functions $f : \mathbb{N}^+ \to (0, \infty]$
  satisfying $\sum_{n=1}^{\infty} 2^{-n} f(n)^{-1} < \infty$, together with `FunLike`,
  positivity/finiteness lemmas, and constructors `Metric.ComplexitySpace.ofDominated`,
  `Metric.ComplexitySpace.ofLowerBound`, `Metric.ComplexitySpace.const`, and
  `Metric.ComplexitySpace.topFun`.
- `Metric.ComplexitySpace.dist`, `Metric.ComplexitySpace.instIsT0QuasiMetricDist`,
  `Metric.ComplexitySpace.instPartialOrder`, `Metric.ComplexitySpace.le_iff_dist_eq_zero`,
  `Metric.ComplexitySpace.forwardZeroDistOrderIso`: the complexity $T_0$-quasi-metric, pointwise
  specialization order, and order isomorphism with `Metric.ForwardZeroDist` of
  `Metric.ComplexitySpace.dist`.
- `Metric.ComplexitySpace.weight`, `Metric.ComplexitySpace.dist_add_weight`,
  `Metric.ComplexitySpace.isWeightable_dist`, `Metric.ComplexitySpace.isBicomplete_dist`,
  `Metric.ComplexitySpace.isLeftSmythComplete_dist`,
  `Metric.ComplexitySpace.instIsSpecChainCompleteDist`,
  `Metric.ComplexitySpace.instIsSeqChainComplete`: weightability, bicompleteness, left Smyth
  completeness, and sequential chain completeness.
- `Metric.ComplexitySpace.IsBigO`, `Metric.ComplexitySpace.IsBigOmega`,
  `Metric.ComplexitySpace.isBigOmega_iff_isBigO`: asymptotic dominance relations and duality.
- `Metric.ComplexitySpace.continuous_eval`,
  `Metric.ComplexitySpace.tendsto_eval_of_tendsto_symmetrizeDist`,
  `Metric.ComplexitySpace.dcSubspace`, `Metric.ComplexitySpace.linearRecSubspace`,
  `Metric.ComplexitySpace.probRecSubspace`,
  `Metric.ComplexitySpace.existsUnique_fixedPoint_restrict_of_isClosed`: coordinatewise continuity
  in the symmetrized topology, closed nonempty recurrence subspaces, and Schellekens'
  quasi-contraction fixed-point theorem.
- `Metric.ComplexitySpace.instNontrivial`, `Metric.ComplexitySpace.not_isWeakMetric_dist`,
  `Metric.ComplexitySpace.not_isSymmetricPremetric_dist`: nontrivial separating witnesses.

## References

* Asier Estevan, Juan-José Minãna, Oscar Valero, *On fixed point theory in partially ordered
  sets and an application to asymptotic complexity of algorithms*, arXiv:2401.13400 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped ENNReal Topology

open Metric

namespace PaperLib.Metric

/-- Schellekens' complexity space, consisting of extended positive real functions
$f : \mathbb{N}^+ \to (0, \infty]$ satisfying $\sum_{n=1}^{\infty} 2^{-n} f(n)^{-1} < \infty$. -/
@[ext]
structure ComplexitySpace where
  /-- Underlying function $\mathbb{N}^+ \to [0, \infty]$. -/
  toFun : ℕ+ → ℝ≥0∞
  /-- Strict positivity $0 < f(n)$ for every $n \in \mathbb{N}^+$. -/
  pos' : ∀ n : ℕ+, 0 < toFun n
  /-- Weighted reciprocal summability $\sum_{n=1}^{\infty} 2^{-n} f(n)^{-1} < \infty$. -/
  summable' : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (toFun n)⁻¹) ≠ ⊤

namespace ComplexitySpace

/-! ### Carrier Interface and Constructors -/

section Carrier

instance : FunLike ComplexitySpace ℕ+ ℝ≥0∞ where
  coe f := f.toFun
  coe_injective
    | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[simp]
lemma coe_mk (f : ℕ+ → ℝ≥0∞) (hpos : ∀ n : ℕ+, 0 < f n)
    (hsumm : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (f n)⁻¹) ≠ ⊤) :
    ⇑(mk f hpos hsumm) = f := rfl

@[simp]
lemma toFun_eq_coe (f : ComplexitySpace) : f.toFun = f := rfl

/-- Strict positivity $0 < f(n)$ for `f : Metric.ComplexitySpace` and $n \in \mathbb{N}^+$. -/
theorem pos (f : ComplexitySpace) (n : ℕ+) : 0 < f n := f.pos' n

/-- Nonvanishing $f(n) \ne 0$ for `f : Metric.ComplexitySpace` and $n \in \mathbb{N}^+$. -/
theorem ne_zero (f : ComplexitySpace) (n : ℕ+) : f n ≠ 0 := (f.pos n).ne'

/-- Finiteness $f(n)^{-1} \ne \infty$ for `f : Metric.ComplexitySpace` and $n \in \mathbb{N}^+$. -/
theorem inv_ne_top (f : ComplexitySpace) (n : ℕ+) : (f n)⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (f.ne_zero n)

/-- Weighted reciprocal summability $\sum_{n=1}^{\infty} 2^{-n} f(n)^{-1} \ne \infty$. -/
theorem tsum_inv_ne_top (f : ComplexitySpace) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (f n)⁻¹) ≠ ⊤ := f.summable'

private lemma tsum_two_inv_pow_pnat : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ)) = 1 := by
  have hconv : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ)) =
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
    (Equiv.tsum_eq Equiv.pnatEquivNat.symm fun n : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ)).symm
  rw [hconv, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Construct an element of `Metric.ComplexitySpace` from a function
$f : \mathbb{N}^+ \to [0, \infty]$ pointwise dominating an existing element $g$. -/
@[expose]
def ofDominated (g : ComplexitySpace) (f : ℕ+ → ℝ≥0∞) (h : ∀ n : ℕ+, g n ≤ f n) :
    ComplexitySpace where
  toFun := f
  pos' n := (g.pos n).trans_le (h n)
  summable' := by
    refine ne_top_of_le_ne_top g.tsum_inv_ne_top (tsum_le_tsum fun n ↦ ?_)
    exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv' (h n)) (by positivity)

@[simp]
lemma ofDominated_apply (g : ComplexitySpace) (f : ℕ+ → ℝ≥0∞) (h : ∀ n : ℕ+, g n ≤ f n)
    (n : ℕ+) : ofDominated g f h n = f n := rfl

/-- Construct an element of `Metric.ComplexitySpace` from a function
$f : \mathbb{N}^+ \to [0, \infty]$ bounded below by a strictly positive constant $c > 0$. -/
@[expose]
def ofLowerBound (f : ℕ+ → ℝ≥0∞) (c : ℝ) (hc : 0 < c)
    (h : ∀ n : ℕ+, ENNReal.ofReal c ≤ f n) : ComplexitySpace where
  toFun := f
  pos' n := (ENNReal.ofReal_pos.mpr hc).trans_le (h n)
  summable' := by
    have hle : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (f n)⁻¹) ≤ (ENNReal.ofReal c)⁻¹ := by
      calc (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (f n)⁻¹)
          ≤ ∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (ENNReal.ofReal c)⁻¹ :=
            tsum_le_tsum fun n ↦
              mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv' (h n)) (by positivity)
        _ = (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ)) * (ENNReal.ofReal c)⁻¹ :=
            ENNReal.tsum_mul_right
        _ = (ENNReal.ofReal c)⁻¹ := by rw [tsum_two_inv_pow_pnat, one_mul]
    exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne') hle

@[simp]
lemma ofLowerBound_apply (f : ℕ+ → ℝ≥0∞) (c : ℝ) (hc : 0 < c)
    (h : ∀ n : ℕ+, ENNReal.ofReal c ≤ f n) (n : ℕ+) : ofLowerBound f c hc h n = f n := rfl

/-- Constant complexity function $n \mapsto c$ for $c > 0$. -/
@[expose]
def const (c : ℝ) (hc : 0 < c) : ComplexitySpace :=
  ofLowerBound (fun _ ↦ ENNReal.ofReal c) c hc fun _ ↦ le_rfl

@[simp]
lemma const_apply (c : ℝ) (hc : 0 < c) (n : ℕ+) : const c hc n = ENNReal.ofReal c := rfl

/-- Top complexity function $n \mapsto \infty$, whose reciprocals vanish identically. -/
@[expose]
def topFun : ComplexitySpace where
  toFun _ := ⊤
  pos' _ := ENNReal.zero_lt_top
  summable' := by simp

@[simp]
lemma topFun_apply (n : ℕ+) : topFun n = ⊤ := rfl

end Carrier

/-! ### Complexity Quasi-Metric and Specialization Partial Order -/

section QuasiMetricAndOrder

private lemma tsum_sub_ne_top (f g : ComplexitySpace) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)) ≠ ⊤ :=
  ne_top_of_le_ne_top g.tsum_inv_ne_top <|
    tsum_le_tsum fun _ ↦ mul_le_mul_of_nonneg_left tsub_le_self (by positivity)

/-- Schellekens' directed complexity quasi-metric
$d_{\mathcal{C}}(f, g) = \sum_{n=1}^{\infty} 2^{-n} \max\{g(n)^{-1} - f(n)^{-1}, 0\}$. -/
@[expose]
noncomputable def dist (f g : ComplexitySpace) : ℝ :=
  (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)).toReal

lemma dist_def (f g : ComplexitySpace) :
    dist f g = (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)).toReal := rfl

/-- Nonnegativity of `Metric.ComplexitySpace.dist`. -/
theorem dist_nonneg (f g : ComplexitySpace) : 0 ≤ dist f g := ENNReal.toReal_nonneg

/-- Vanishing on the diagonal for `Metric.ComplexitySpace.dist`. -/
theorem dist_self (f : ComplexitySpace) : dist f f = 0 := by simp [dist]

/-- Oriented triangle inequality for `Metric.ComplexitySpace.dist`. -/
theorem dist_triangle (f g h : ComplexitySpace) : dist f h ≤ dist f g + dist g h := by
  have hle : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((h n)⁻¹ - (f n)⁻¹)) ≤
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)) +
        (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((h n)⁻¹ - (g n)⁻¹)) := by
    rw [← tsum_add]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (h n)⁻¹ ≤ ((h n)⁻¹ - (g n)⁻¹) + (g n)⁻¹ := le_tsub_add
    have h2 : (g n)⁻¹ ≤ ((g n)⁻¹ - (f n)⁻¹) + (f n)⁻¹ := le_tsub_add
    refine tsub_le_iff_right.mpr (h1.trans ?_)
    calc ((h n)⁻¹ - (g n)⁻¹) + (g n)⁻¹
        ≤ ((h n)⁻¹ - (g n)⁻¹) + (((g n)⁻¹ - (f n)⁻¹) + (f n)⁻¹) := add_le_add le_rfl h2
      _ = (((g n)⁻¹ - (f n)⁻¹) + ((h n)⁻¹ - (g n)⁻¹)) + (f n)⁻¹ := by ac_rfl
  have hne : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)) +
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((h n)⁻¹ - (g n)⁻¹)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨tsum_sub_ne_top f g, tsum_sub_ne_top g h⟩
  simpa only [dist_def, ENNReal.toReal_add (tsum_sub_ne_top f g) (tsum_sub_ne_top g h)] using
    ENNReal.toReal_mono hne hle

private lemma inv_le_inv_of_dist_eq_zero {f g : ComplexitySpace} (hfg : dist f g = 0) (n : ℕ+) :
    (g n)⁻¹ ≤ (f n)⁻¹ := by
  have htsum : (∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * ((g m)⁻¹ - (f m)⁻¹)) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hfg |>.resolve_right (tsum_sub_ne_top f g)
  have hterm : (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹) = 0 :=
    tsum_eq_zero_iff.mp htsum n
  have hpow : (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))
  exact tsub_eq_zero_iff_le.mp ((mul_eq_zero.mp hterm).resolve_left hpow)

/-- Mutual zero-distance separation ($T_0$ axiom) for `Metric.ComplexitySpace.dist`. -/
theorem eq_of_dist_eq_zero {f g : ComplexitySpace} (hfg : dist f g = 0) (hgf : dist g f = 0) :
    f = g :=
  DFunLike.ext f g fun n ↦
    inv_injective
      (le_antisymm (inv_le_inv_of_dist_eq_zero hgf n) (inv_le_inv_of_dist_eq_zero hfg n))

/-- `Metric.ComplexitySpace.dist` is a $T_0$-quasi-metric on `Metric.ComplexitySpace`. -/
instance instIsT0QuasiMetricDist : Metric.IsT0QuasiMetric ComplexitySpace.dist where
  isQuasiPseudometric := ⟨⟨dist_nonneg, dist_self⟩, dist_triangle⟩
  eq_of_eq_zero _ _ h₁ h₂ := eq_of_dist_eq_zero h₁ h₂

/-- Pointwise specialization partial order on `Metric.ComplexitySpace`:
$f \le g \iff \forall n,\, f(n) \le g(n)$. -/
instance instPartialOrder : PartialOrder ComplexitySpace where
  le f g := ∀ n : ℕ+, f n ≤ g n
  le_refl f _ := le_rfl
  le_trans f g h hfg hgh n := (hfg n).trans (hgh n)
  le_antisymm f g hfg hgf := DFunLike.ext f g fun n ↦ le_antisymm (hfg n) (hgf n)

lemma le_def (f g : ComplexitySpace) : (f ≤ g) = (∀ n : ℕ+, f n ≤ g n) := rfl

@[simp, grind =]
lemma le_iff_forall {f g : ComplexitySpace} : f ≤ g ↔ ∀ n : ℕ+, f n ≤ g n := Iff.rfl

/-- Equivalence between the pointwise partial order on `Metric.ComplexitySpace` and vanishing of
`Metric.ComplexitySpace.dist`. -/
theorem le_iff_dist_eq_zero {f g : ComplexitySpace} : f ≤ g ↔ ComplexitySpace.dist f g = 0 := by
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · have hzero : ∀ n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹) = 0 := fun n ↦ by
      rw [tsub_eq_zero_of_le (ENNReal.inv_le_inv' (h n)), mul_zero]
    simp [dist, hzero]
  · exact ENNReal.inv_le_inv.mp (inv_le_inv_of_dist_eq_zero h n)

/-- Canonical order isomorphism between `Metric.ForwardZeroDist Metric.ComplexitySpace.dist` and
`Metric.ComplexitySpace`. -/
@[expose]
noncomputable def forwardZeroDistOrderIso :
    Metric.ForwardZeroDist ComplexitySpace.dist ≃o ComplexitySpace where
  toEquiv := Metric.ofForwardZeroDist ComplexitySpace.dist
  map_rel_iff' {p q} := by
    rw [← Metric.toForwardZeroDist_ofForwardZeroDist ComplexitySpace.dist p,
      ← Metric.toForwardZeroDist_ofForwardZeroDist ComplexitySpace.dist q,
      Metric.toForwardZeroDist_le_iff,
      Metric.toForwardZeroDist_ofForwardZeroDist,
      Metric.toForwardZeroDist_ofForwardZeroDist]
    exact @le_iff_dist_eq_zero
      (Metric.ofForwardZeroDist ComplexitySpace.dist p)
      (Metric.ofForwardZeroDist ComplexitySpace.dist q)

@[simp]
lemma forwardZeroDistOrderIso_apply (p : Metric.ForwardZeroDist ComplexitySpace.dist) :
    forwardZeroDistOrderIso p = Metric.ofForwardZeroDist ComplexitySpace.dist p := rfl

@[simp]
lemma forwardZeroDistOrderIso_symm_apply (f : ComplexitySpace) :
    forwardZeroDistOrderIso.symm f = Metric.toForwardZeroDist ComplexitySpace.dist f := rfl

end QuasiMetricAndOrder

/-! ### Weightability, Bicompleteness, Left Smyth Completeness, and Chain Completeness -/

section Completeness

/-- Schellekens' weight functional $w(f) = \sum_{n=1}^{\infty} 2^{-n} f(n)^{-1}$ on
`Metric.ComplexitySpace`. -/
@[expose]
noncomputable def weight (f : ComplexitySpace) : ℝ :=
  (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (f n)⁻¹).toReal

lemma weight_def (f : ComplexitySpace) :
    weight f = (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (f n)⁻¹).toReal := rfl

/-- Nonnegativity of `Metric.ComplexitySpace.weight`. -/
theorem weight_nonneg (f : ComplexitySpace) : 0 ≤ weight f := ENNReal.toReal_nonneg

/-- Weight balance identity $d_{\mathcal{C}}(f, g) + w(f) = d_{\mathcal{C}}(g, f) + w(g)$. -/
theorem dist_add_weight (f g : ComplexitySpace) : dist f g + weight f = dist g f + weight g := by
  have htsum : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)) +
        (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (f n)⁻¹) =
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((f n)⁻¹ - (g n)⁻¹)) +
        (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (g n)⁻¹) := by
    rw [← tsum_add, ← tsum_add]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_add, ← mul_add, tsub_add_eq_max, tsub_add_eq_max, max_comm]
  have hreal := congrArg ENNReal.toReal htsum
  rwa [ENNReal.toReal_add (tsum_sub_ne_top f g) f.tsum_inv_ne_top,
    ENNReal.toReal_add (tsum_sub_ne_top g f) g.tsum_inv_ne_top] at hreal

/-- `Metric.ComplexitySpace.dist` is weightable. -/
theorem isWeightable_dist : Metric.IsWeightable ComplexitySpace.dist :=
  Metric.isWeightable_iff.mpr ⟨weight, weight_nonneg, dist_add_weight⟩

private lemma toReal_sub_eq_max {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    (x - y).toReal = max (x.toReal - y.toReal) 0 := by
  rcases le_total y x with hyx | hxy
  · rw [ENNReal.toReal_sub_of_le hyx hx,
      max_eq_left (sub_nonneg.mpr (ENNReal.toReal_mono hx hyx))]
  · rw [tsub_eq_zero_of_le hxy, ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr (ENNReal.toReal_mono hy hxy))]

private lemma two_inv_pow_mul_toReal_sub_le_dist (f g : ComplexitySpace) (n : ℕ+) :
    (2 : ℝ)⁻¹ ^ (n : ℕ) * (((g n)⁻¹).toReal - ((f n)⁻¹).toReal) ≤ dist f g := by
  have h1 : (2 : ℝ)⁻¹ ^ (n : ℕ) * (((g n)⁻¹).toReal - ((f n)⁻¹).toReal) ≤
      (2 : ℝ)⁻¹ ^ (n : ℕ) * max (((g n)⁻¹).toReal - ((f n)⁻¹).toReal) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  rw [← toReal_sub_eq_max (g.inv_ne_top n) (f.inv_ne_top n)] at h1
  have h2 : ((2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)).toReal =
      (2 : ℝ)⁻¹ ^ (n : ℕ) * (((g n)⁻¹ - (f n)⁻¹)).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have h3 : ((2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)).toReal ≤ dist f g :=
    ENNReal.toReal_mono (tsum_sub_ne_top f g)
      (le_tsum (fun m : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * ((g m)⁻¹ - (f m)⁻¹)) n)
  linarith

private lemma two_inv_pow_mul_abs_sub_le_symmetrizeDist (f g : ComplexitySpace) (n : ℕ+) :
    (2 : ℝ)⁻¹ ^ (n : ℕ) * |((f n)⁻¹).toReal - ((g n)⁻¹).toReal| ≤
      Metric.symmetrizeDist ComplexitySpace.dist f g := by
  rcases le_total ((f n)⁻¹).toReal ((g n)⁻¹).toReal with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact (two_inv_pow_mul_toReal_sub_le_dist f g n).trans
      (Metric.le_symmetrizeDist_left ComplexitySpace.dist f g)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (two_inv_pow_mul_toReal_sub_le_dist g f n).trans
      (Metric.le_symmetrizeDist_right ComplexitySpace.dist f g)

private lemma sum_two_inv_pow_mul_max_le_dist (f g : ComplexitySpace) (s : Finset ℕ+) :
    ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (((g n)⁻¹).toReal - ((f n)⁻¹).toReal) 0 ≤ dist f g := by
  have hterm : ∀ n : ℕ+, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (((g n)⁻¹).toReal - ((f n)⁻¹).toReal) 0 =
      ((2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹)).toReal := fun n ↦ by
    rw [← toReal_sub_eq_max (g.inv_ne_top n) (f.inv_ne_top n),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simp_rw [hterm]
  have hne : ∀ n ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((g n)⁻¹ - (f n)⁻¹) ≠ ⊤ := fun n _ ↦
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
      (ENNReal.sub_ne_top (g.inv_ne_top n))
  rw [← ENNReal.toReal_sum hne]
  exact ENNReal.toReal_mono (tsum_sub_ne_top f g) (sum_le_tsum s)

private lemma tsum_le_of_sum_two_inv_pow_mul_max_le {f : ComplexitySpace} {u : ℕ+ → ℝ}
    (hu : ∀ n : ℕ+, 0 ≤ u n) {B : ℝ}
    (hsum : ∀ s : Finset ℕ+,
      ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (u n - ((f n)⁻¹).toReal) 0 ≤ B) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (ENNReal.ofReal (u n) - (f n)⁻¹)) ≤
      ENNReal.ofReal B := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hterm : ∀ n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (ENNReal.ofReal (u n) - (f n)⁻¹) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n : ℕ) * max (u n - ((f n)⁻¹).toReal) 0) := fun n ↦ by
    have hsub : ENNReal.ofReal (u n) - (f n)⁻¹ =
        ENNReal.ofReal (max (u n - ((f n)⁻¹).toReal) 0) := by
      apply (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.sub_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top).mp
      rw [toReal_sub_eq_max ENNReal.ofReal_ne_top (f.inv_ne_top n),
        ENNReal.toReal_ofReal (hu n), ENNReal.toReal_ofReal (le_max_right _ _)]
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n : ℕ)) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rw [hsub, hpow, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal (hsum s)

private lemma tsum_le_of_sum_two_inv_pow_mul_max_sub_le {f : ComplexitySpace} {u : ℕ+ → ℝ}
    (hu : ∀ n : ℕ+, 0 ≤ u n) {B : ℝ}
    (hsum : ∀ s : Finset ℕ+,
      ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (((f n)⁻¹).toReal - u n) 0 ≤ B) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((f n)⁻¹ - ENNReal.ofReal (u n))) ≤
      ENNReal.ofReal B := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hterm : ∀ n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((f n)⁻¹ - ENNReal.ofReal (u n)) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n : ℕ) * max (((f n)⁻¹).toReal - u n) 0) := fun n ↦ by
    have hsub : (f n)⁻¹ - ENNReal.ofReal (u n) =
        ENNReal.ofReal (max (((f n)⁻¹).toReal - u n) 0) := by
      apply (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.sub_ne_top (f.inv_ne_top n)) ENNReal.ofReal_ne_top).mp
      rw [toReal_sub_eq_max (f.inv_ne_top n) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (hu n), ENNReal.toReal_ofReal (le_max_right _ _)]
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n : ℕ)) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rw [hsub, hpow, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal (hsum s)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {φ : ι → ℕ → ℝ} {ψ : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (φ i) Filter.atTop (nhds (ψ i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, φ i k) Filter.atTop (nhds (∑ i ∈ s, ψ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- `Metric.ComplexitySpace.dist` is bicomplete:
`Metric.Symmetrized Metric.ComplexitySpace.dist` is a complete metric space. -/
theorem isBicomplete_dist : Metric.IsBicomplete ComplexitySpace.dist := by
  rw [Metric.isBicomplete_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  let f : ℕ → ComplexitySpace := fun k ↦ Metric.ofSymm ComplexitySpace.dist (F k)
  let a : ℕ → ℕ+ → ℝ := fun k n ↦ ((f k n)⁻¹).toReal
  have ha_cauchy : ∀ n : ℕ+, CauchySeq (fun k ↦ a k n) := fun n ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n : ℕ) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ((2 : ℝ)⁻¹ ^ (n : ℕ) * ε) (mul_pos hpow hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hdist : Metric.symmetrizeDist ComplexitySpace.dist (f j) (f k) <
        (2 : ℝ)⁻¹ ^ (n : ℕ) * ε := by
      simpa only [f, Metric.dist_symmetrized_def] using hN j hj k hk
    have hcoord : (2 : ℝ)⁻¹ ^ (n : ℕ) * |a j n - a k n| < (2 : ℝ)⁻¹ ^ (n : ℕ) * ε :=
      (two_inv_pow_mul_abs_sub_le_symmetrizeDist (f j) (f k) n).trans_lt hdist
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hcoord hpow.le
  choose u hu using fun n : ℕ+ ↦ cauchySeq_tendsto_of_complete (ha_cauchy n)
  have hu_nonneg : ∀ n : ℕ+, 0 ≤ u n := fun n ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds (hu n)
      (Eventually.of_forall fun k ↦ ENNReal.toReal_nonneg)
  obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp hF 1 zero_lt_one
  let M : ℝ := 1 + weight (f K₀)
  have hw_le : ∀ k ≥ K₀, weight (f k) ≤ M := fun k hk ↦ by
    have hsymm : Metric.symmetrizeDist ComplexitySpace.dist (f K₀) (f k) < 1 := by
      simpa only [f, Metric.dist_symmetrized_def] using hK₀ K₀ le_rfl k hk
    have hd : dist (f K₀) (f k) ≤ 1 :=
      (Metric.le_symmetrizeDist_left ComplexitySpace.dist (f K₀) (f k)).trans hsymm.le
    have hbal := dist_add_weight (f k) (f K₀)
    linarith [dist_nonneg (f k) (f K₀)]
  have hsum_u_le : ∀ s : Finset ℕ+, ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * u n ≤ M := fun s ↦ by
    have htend : Filter.Tendsto (fun k ↦ ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * a k n) Filter.atTop
        (nhds (∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * u n)) :=
      tendsto_finset_sum_real s fun n _ ↦ (hu n).const_mul ((2 : ℝ)⁻¹ ^ (n : ℕ))
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩)
    have hterm : ∀ n : ℕ+, (2 : ℝ)⁻¹ ^ (n : ℕ) * a k n =
        ((2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((f k) n)⁻¹).toReal := fun n ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    simp_rw [hterm]
    have hne : ∀ n ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ((f k) n)⁻¹ ≠ ⊤ := fun n _ ↦
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
        ((f k).inv_ne_top n)
    rw [← ENNReal.toReal_sum hne]
    exact (ENNReal.toReal_mono (f k).tsum_inv_ne_top (sum_le_tsum s)).trans (hw_le k hk)
  have htsum_u_ne_top : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ENNReal.ofReal (u n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (@ENNReal.ofReal_ne_top M) ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hterm : ∀ n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * ENNReal.ofReal (u n) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n : ℕ) * u n) := fun n ↦ by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (by positivity) (hu_nonneg n)]
    exact ENNReal.ofReal_le_ofReal (hsum_u_le s)
  let g : ComplexitySpace :=
    { toFun := fun n ↦ (ENNReal.ofReal (u n))⁻¹
      pos' := fun _ ↦ ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
      summable' := by simpa only [inv_inv] using htsum_u_ne_top }
  have hg_inv : ∀ n : ℕ+, (g n)⁻¹ = ENNReal.ofReal (u n) := fun n ↦ inv_inv (ENNReal.ofReal (u n))
  refine ⟨Metric.toSymm ComplexitySpace.dist g, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj ↦ ?_⟩
  have hfwd_sum : ∀ s : Finset ℕ+,
      ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (u n - a j n) 0 ≤ ε / 2 := fun s ↦ by
    have htend : Filter.Tendsto (fun k ↦ ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (a k n - a j n) 0)
        Filter.atTop (nhds (∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (u n - a j n) 0)) :=
      tendsto_finset_sum_real s fun n _ ↦
        (((hu n).sub tendsto_const_nhds).max tendsto_const_nhds).const_mul ((2 : ℝ)⁻¹ ^ (n : ℕ))
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hsymm : Metric.symmetrizeDist ComplexitySpace.dist (f j) (f k) < ε / 2 := by
      simpa only [f, Metric.dist_symmetrized_def] using hN j hj k hk
    exact (sum_two_inv_pow_mul_max_le_dist (f j) (f k) s).trans
      ((Metric.le_symmetrizeDist_left ComplexitySpace.dist (f j) (f k)).trans hsymm.le)
  have hbwd_sum : ∀ s : Finset ℕ+,
      ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (a j n - u n) 0 ≤ ε / 2 := fun s ↦ by
    have htend : Filter.Tendsto (fun k ↦ ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (a j n - a k n) 0)
        Filter.atTop (nhds (∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * max (a j n - u n) 0)) :=
      tendsto_finset_sum_real s fun n _ ↦
        ((tendsto_const_nhds.sub (hu n)).max tendsto_const_nhds).const_mul ((2 : ℝ)⁻¹ ^ (n : ℕ))
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hsymm : Metric.symmetrizeDist ComplexitySpace.dist (f k) (f j) < ε / 2 := by
      simpa only [f, Metric.dist_symmetrized_def] using hN k hk j hj
    exact (sum_two_inv_pow_mul_max_le_dist (f k) (f j) s).trans
      ((Metric.le_symmetrizeDist_left ComplexitySpace.dist (f k) (f j)).trans hsymm.le)
  have hdist_fg : dist (f j) g ≤ ε / 2 := by
    have hts := tsum_le_of_sum_two_inv_pow_mul_max_le hu_nonneg hfwd_sum
    simp_rw [← hg_inv] at hts
    simpa only [dist_def, ENNReal.toReal_ofReal (half_pos hε).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hts
  have hdist_gf : dist g (f j) ≤ ε / 2 := by
    have hts := tsum_le_of_sum_two_inv_pow_mul_max_sub_le hu_nonneg hbwd_sum
    simp_rw [← hg_inv] at hts
    simpa only [dist_def, ENNReal.toReal_ofReal (half_pos hε).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hts
  rw [← Metric.toSymm_ofSymm ComplexitySpace.dist (F j), Metric.dist_toSymm, Real.dist_eq,
    sub_zero, Metric.symmetrizeDist_apply,
    abs_of_nonneg (le_max_of_le_left (dist_nonneg (f j) g))]
  linarith [max_le hdist_fg hdist_gf]

/-- `Metric.ComplexitySpace.dist` is left Smyth complete. -/
theorem isLeftSmythComplete_dist : Metric.IsLeftSmythComplete ComplexitySpace.dist :=
  isWeightable_dist.isLeftSmythComplete_of_isBicomplete isBicomplete_dist

/-- `Metric.ComplexitySpace.dist` is specialization chain-complete. -/
instance instIsSpecChainCompleteDist : Metric.IsSpecChainComplete ComplexitySpace.dist :=
  isLeftSmythComplete_dist.isSpecChainComplete

/-- `Metric.ComplexitySpace` is sequentially chain-complete (`Order.IsSeqChainComplete`). -/
instance instIsSeqChainComplete : Order.IsSeqChainComplete ComplexitySpace :=
  Order.IsSeqChainComplete.of_orderIso forwardZeroDistOrderIso

end Completeness

/-! ### Asymptotic Complexity Classes `IsBigO` and `IsBigOmega` -/

section Asymptotics

/-- Asymptotic upper complexity bound $f \in O(g)$ on `Metric.ComplexitySpace`: there exist $c > 0$
and $n_0 \in \mathbb{N}^+$ such that $f(n) \le c \, g(n)$ for all $n \ge n_0$. -/
@[expose]
def IsBigO (f g : ComplexitySpace) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ+, ∀ n : ℕ+, n₀ ≤ n → f n ≤ ENNReal.ofReal c * g n

/-- Asymptotic lower complexity bound $f \in \Omega(g)$ on `Metric.ComplexitySpace`: there exist
$c > 0$ and $n_0 \in \mathbb{N}^+$ such that $c \, g(n) \le f(n)$ for all $n \ge n_0$. -/
@[expose]
def IsBigOmega (f g : ComplexitySpace) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ+, ∀ n : ℕ+, n₀ ≤ n → ENNReal.ofReal c * g n ≤ f n

lemma isBigO_def (f g : ComplexitySpace) :
    IsBigO f g =
      (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ+, ∀ n : ℕ+, n₀ ≤ n → f n ≤ ENNReal.ofReal c * g n) := rfl

lemma isBigOmega_def (f g : ComplexitySpace) :
    IsBigOmega f g =
      (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ+, ∀ n : ℕ+, n₀ ≤ n → ENNReal.ofReal c * g n ≤ f n) := rfl

@[grind =]
lemma isBigO_iff {f g : ComplexitySpace} :
    IsBigO f g ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ+, ∀ n : ℕ+, n₀ ≤ n → f n ≤ ENNReal.ofReal c * g n := Iff.rfl

@[grind =]
lemma isBigOmega_iff {f g : ComplexitySpace} :
    IsBigOmega f g ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ+, ∀ n : ℕ+, n₀ ≤ n → ENNReal.ofReal c * g n ≤ f n := Iff.rfl

private lemma ofReal_mul_le_iff {c : ℝ} (hc : 0 < c) (x y : ℝ≥0∞) :
    ENNReal.ofReal c * y ≤ x ↔ y ≤ ENNReal.ofReal c⁻¹ * x := by
  have hpos : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hne : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_inv_of_pos hc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc y = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * y) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hne, one_mul]
      _ ≤ (ENNReal.ofReal c)⁻¹ * x := mul_le_mul_of_nonneg_left h (by positivity)
  · calc ENNReal.ofReal c * y ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * x) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = x := by rw [← mul_assoc, ENNReal.mul_inv_cancel hpos hne, one_mul]

/-- Duality between `Metric.ComplexitySpace.IsBigOmega` and `Metric.ComplexitySpace.IsBigO`:
$f \in \Omega(g) \iff g \in O(f)$. -/
theorem isBigOmega_iff_isBigO {f g : ComplexitySpace} : IsBigOmega f g ↔ IsBigO g f := by
  refine ⟨fun ⟨c, hc, n₀, h⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, n₀, fun n hn ↦
      (ofReal_mul_le_iff hc (f n) (g n)).mp (h n hn)⟩,
    fun ⟨c, hc, n₀, h⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, n₀, fun n hn ↦
      (ofReal_mul_le_iff (inv_pos.mpr hc) (f n) (g n)).mpr
        (by simpa only [inv_inv] using h n hn)⟩⟩

/-- Pointwise dominance $f \le g$ implies $f \in O(g)$. -/
theorem IsBigO.of_le {f g : ComplexitySpace} (h : f ≤ g) : IsBigO f g :=
  ⟨1, zero_lt_one, 1, fun n _ ↦ by simpa using h n⟩

/-- Reverse pointwise dominance $g \le f$ implies $f \in \Omega(g)$. -/
theorem IsBigOmega.of_le {f g : ComplexitySpace} (h : g ≤ f) : IsBigOmega f g :=
  isBigOmega_iff_isBigO.mpr (IsBigO.of_le h)

/-- Transitivity of `Metric.ComplexitySpace.IsBigO`. -/
theorem IsBigO.trans {f g h : ComplexitySpace} (hfg : IsBigO f g) (hgh : IsBigO g h) :
    IsBigO f h := by
  obtain ⟨c₁, hc₁, n₁, h₁⟩ := hfg
  obtain ⟨c₂, hc₂, n₂, h₂⟩ := hgh
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, max n₁ n₂, fun n hn ↦ ?_⟩
  calc f n ≤ ENNReal.ofReal c₁ * g n := h₁ n ((le_max_left n₁ n₂).trans hn)
    _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal c₂ * h n) :=
        mul_le_mul_of_nonneg_left (h₂ n ((le_max_right n₁ n₂).trans hn)) (by positivity)
    _ = ENNReal.ofReal (c₁ * c₂) * h n := by
        rw [← mul_assoc, ENNReal.ofReal_mul hc₁.le]

/-- Transitivity of `Metric.ComplexitySpace.IsBigOmega`. -/
theorem IsBigOmega.trans {f g h : ComplexitySpace} (hfg : IsBigOmega f g) (hgh : IsBigOmega g h) :
    IsBigOmega f h :=
  isBigOmega_iff_isBigO.mpr ((isBigOmega_iff_isBigO.mp hgh).trans (isBigOmega_iff_isBigO.mp hfg))

end Asymptotics

/-! ### Pointwise Continuity and Closed Recurrence Subspaces -/

section RecurrenceSubspaces

private theorem continuous_toReal_inv (n : ℕ+) :
    @Continuous ComplexitySpace ℝ
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist))
      inferInstance (fun f ↦ ((f n)⁻¹).toReal) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  have hqp : QuasiUniformity.IsQuasiPseudometric (Metric.symmetrizeDist ComplexitySpace.dist) :=
    Metric.isQuasiPseudometric_symmetrizeDist
      (Metric.IsT0QuasiMetric.isQuasiPseudometric (d := ComplexitySpace.dist))
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n : ℕ) := by positivity
  have hmem : QuasiUniformity.forwardOpenBall (Metric.symmetrizeDist ComplexitySpace.dist)
      f ((2 : ℝ)⁻¹ ^ (n : ℕ) * ε) ∈ nhds f :=
    (Metric.mem_nhds_weakMetricTopology_iff hqp).mpr
      ⟨(2 : ℝ)⁻¹ ^ (n : ℕ) * ε, mul_pos hpow hε, Set.Subset.rfl⟩
  refine Filter.mem_of_superset hmem fun g hg ↦ ?_
  rw [QuasiUniformity.mem_forwardOpenBall] at hg
  have hcoord : (2 : ℝ)⁻¹ ^ (n : ℕ) * |((f n)⁻¹).toReal - ((g n)⁻¹).toReal| <
      (2 : ℝ)⁻¹ ^ (n : ℕ) * ε :=
    (two_inv_pow_mul_abs_sub_le_symmetrizeDist f g n).trans_lt hg
  change Dist.dist (((g n)⁻¹).toReal) (((f n)⁻¹).toReal) < ε
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_mul_lt_mul_left hcoord hpow.le

/-- Coordinatewise reciprocal evaluation $f \mapsto f(n)^{-1}$ is continuous from
`Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist)` to `ℝ≥0∞`. -/
theorem continuous_eval_inv (n : ℕ+) :
    @Continuous ComplexitySpace ℝ≥0∞
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist))
      inferInstance (fun f ↦ (f n)⁻¹) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  have heq : (fun f : ComplexitySpace ↦ (f n)⁻¹) =
      fun f : ComplexitySpace ↦ ENNReal.ofReal (((f n)⁻¹).toReal) :=
    funext fun f ↦ (ENNReal.ofReal_toReal (f.inv_ne_top n)).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (continuous_toReal_inv n)

/-- Coordinatewise evaluation $f \mapsto f(n)$ is continuous from
`Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist)` to `ℝ≥0∞`. -/
theorem continuous_eval (n : ℕ+) :
    @Continuous ComplexitySpace ℝ≥0∞
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist))
      inferInstance (fun f ↦ f n) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  have heq : (fun f : ComplexitySpace ↦ f n) = fun f : ComplexitySpace ↦ ((f n)⁻¹)⁻¹ :=
    funext fun f ↦ (inv_inv (f n)).symm
  rw [heq]
  exact continuous_inv.comp (continuous_eval_inv n)

/-- Convergence in `Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist)`
implies pointwise convergence of reciprocals $u_m(n)^{-1} \to f(n)^{-1}$ in `ℝ≥0∞`. -/
theorem tendsto_eval_inv_of_tendsto_symmetrizeDist {α : Type*} {l : Filter α}
    {u : α → ComplexitySpace} {f : ComplexitySpace}
    (hu : Filter.Tendsto u l (@nhds ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)) f))
    (n : ℕ+) : Filter.Tendsto (fun m ↦ (u m n)⁻¹) l (nhds ((f n)⁻¹)) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  exact ((continuous_eval_inv n).tendsto f).comp hu

/-- Convergence in `Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist)`
implies pointwise convergence $u_m(n) \to f(n)$ in `ℝ≥0∞`. -/
theorem tendsto_eval_of_tendsto_symmetrizeDist {α : Type*} {l : Filter α}
    {u : α → ComplexitySpace} {f : ComplexitySpace}
    (hu : Filter.Tendsto u l (@nhds ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)) f))
    (n : ℕ+) : Filter.Tendsto (fun m ↦ u m n) l (nhds (f n)) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  exact ((continuous_eval n).tendsto f).comp hu

/-- Canonical order isomorphism between
`Metric.ForwardZeroDist (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R)` and the
subtype `R` equipped with the induced pointwise order. -/
@[expose]
noncomputable def forwardZeroDistRestrictOrderIso (R : Set ComplexitySpace) :
    Metric.ForwardZeroDist (Metric.restrictQuasiMetric ComplexitySpace.dist R) ≃o R where
  toEquiv := Metric.ofForwardZeroDist (Metric.restrictQuasiMetric ComplexitySpace.dist R)
  map_rel_iff' {p q} := by
    let dR := Metric.restrictQuasiMetric ComplexitySpace.dist R
    change (Metric.ofForwardZeroDist dR p).val ≤ (Metric.ofForwardZeroDist dR q).val ↔
      ComplexitySpace.dist (Metric.ofForwardZeroDist dR p).val
          (Metric.ofForwardZeroDist dR q).val = 0
    exact le_iff_dist_eq_zero

@[simp]
lemma forwardZeroDistRestrictOrderIso_apply (R : Set ComplexitySpace)
    (p : Metric.ForwardZeroDist (Metric.restrictQuasiMetric ComplexitySpace.dist R)) :
    forwardZeroDistRestrictOrderIso R p =
      Metric.ofForwardZeroDist (Metric.restrictQuasiMetric ComplexitySpace.dist R) p := rfl

@[simp]
lemma forwardZeroDistRestrictOrderIso_symm_apply (R : Set ComplexitySpace) (f : R) :
    (forwardZeroDistRestrictOrderIso R).symm f =
      Metric.toForwardZeroDist (Metric.restrictQuasiMetric ComplexitySpace.dist R) f := rfl

/-- Any subset `R ⊆ Metric.ComplexitySpace` that is closed in the symmetrized topology is left
Smyth complete under the restricted complexity quasi-metric. -/
theorem isLeftSmythComplete_restrict_of_isClosed {R : Set ComplexitySpace}
    (hR : @IsClosed ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)) R) :
    Metric.IsLeftSmythComplete (Metric.restrictQuasiMetric ComplexitySpace.dist R) :=
  isLeftSmythComplete_dist.restrict hR

/-- Any subset `R ⊆ Metric.ComplexitySpace` that is closed in the symmetrized topology is
specialization chain-complete under the restricted complexity quasi-metric. -/
theorem isSpecChainComplete_restrict_of_isClosed {R : Set ComplexitySpace}
    (hR : @IsClosed ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)) R) :
    Metric.IsSpecChainComplete (Metric.restrictQuasiMetric ComplexitySpace.dist R) :=
  (isLeftSmythComplete_restrict_of_isClosed hR).isSpecChainComplete

/-- If the restricted complexity quasi-metric on `R ⊆ Metric.ComplexitySpace` is specialization
chain-complete, then the induced poset `R` is sequentially chain-complete. -/
theorem isSeqChainComplete_of_isSpecChainComplete_restrict {R : Set ComplexitySpace}
    (hR : Metric.IsSpecChainComplete (Metric.restrictQuasiMetric ComplexitySpace.dist R)) :
    Order.IsSeqChainComplete R :=
  let _ : Metric.IsSpecChainComplete (Metric.restrictQuasiMetric ComplexitySpace.dist R) := hR
  Order.IsSeqChainComplete.of_orderIso (forwardZeroDistRestrictOrderIso R)

/-- Any subset `R ⊆ Metric.ComplexitySpace` that is closed in the symmetrized topology is
sequentially chain-complete under the induced pointwise partial order. -/
theorem isSeqChainComplete_of_isClosed {R : Set ComplexitySpace}
    (hR : @IsClosed ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)) R) :
    Order.IsSeqChainComplete R :=
  isSeqChainComplete_of_isSpecChainComplete_restrict (isSpecChainComplete_restrict_of_isClosed hR)

/-- Subspace of `Metric.ComplexitySpace` adapted to divide-and-conquer recurrences with
branching factor $b$ and base value $f(1) = c$, assigning $\infty$ off powers $b^k$
($k \in \mathbb{N}^+$). -/
@[expose]
def dcSubspace (b : ℕ+) (c : ℝ) : Set ComplexitySpace :=
  {f | f 1 = ENNReal.ofReal c ∧
    ∀ n : ℕ+, 1 < n → (¬ ∃ k : ℕ+, n = b ^ (k : ℕ)) → f n = ⊤}

/-- `Metric.ComplexitySpace.dcSubspace` is closed in the symmetrized topology. -/
theorem isClosed_dcSubspace (b : ℕ+) (c : ℝ) :
    @IsClosed ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist))
      (dcSubspace b c) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  have heq : dcSubspace b c =
      {f : ComplexitySpace | f 1 = ENNReal.ofReal c} ∩
        ⋂ n : ℕ+, ⋂ _ : 1 < n, ⋂ _ : ¬ ∃ k : ℕ+, n = b ^ (k : ℕ),
          {f : ComplexitySpace | f n = ⊤} := by
    ext f
    simp [dcSubspace]
  rw [heq]
  exact (isClosed_eq (continuous_eval 1) continuous_const).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_eval n) continuous_const)

/-- `Metric.ComplexitySpace.dcSubspace` is nonempty for `0 < c`. -/
theorem nonempty_dcSubspace (b : ℕ+) (c : ℝ) (hc : 0 < c) :
    (dcSubspace b c).Nonempty := by
  let f : ComplexitySpace :=
    { toFun := fun n ↦ if n = 1 then ENNReal.ofReal c else ⊤
      pos' := fun n ↦ by
        split_ifs
        · exact ENNReal.ofReal_pos.mpr hc
        · exact ENNReal.zero_lt_top
      summable' := by
        have hts : (∑' n : ℕ+,
            (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (if n = 1 then ENNReal.ofReal c else ⊤)⁻¹) =
            (2 : ℝ≥0∞)⁻¹ ^ (1 : ℕ) * (ENNReal.ofReal c)⁻¹ := by
          refine tsum_eq_single 1 fun n hn ↦ ?_
          simp [hn]
        rw [hts]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne') }
  refine ⟨f, ?_, fun n hn _ ↦ ?_⟩
  · simp [f]
  · simp [f, hn.ne']

private lemma tsum_ite_le_ne_top (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i) :
    (∑' i : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (i : ℕ) *
      (if _ : i ≤ k then ENNReal.ofReal (c i) else ⊤)⁻¹) ≠ ⊤ := by
  let s : Finset ℕ+ := (Finset.range (k : ℕ)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have hsupp : ∀ i : ℕ+, i ∉ s →
      (2 : ℝ≥0∞)⁻¹ ^ (i : ℕ) * (if _ : i ≤ k then ENNReal.ofReal (c i) else ⊤)⁻¹ = 0 := by
    intro i hi
    have hnot : ¬ (i ≤ k) := by
      intro hik
      apply hi
      rw [Finset.mem_map]
      refine ⟨(i : ℕ) - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have hik' : (i : ℕ) ≤ (k : ℕ) := hik
        have hipos : 0 < (i : ℕ) := i.pos
        omega
      · apply PNat.eq
        simp [Nat.sub_add_cancel i.pos]
    simp [hnot]
  rw [tsum_eq_sum hsupp]
  refine ENNReal.sum_ne_top.mpr fun i _ ↦ ?_
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)) ?_
  split_ifs with hik
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hc i hik)).ne'
  · simp

/-- Subspace of `Metric.ComplexitySpace` fixing initial values $f(i) = c(i)$ for all $i \le k$,
adapted to linear recurrences of order $k$. -/
@[expose]
def linearRecSubspace (k : ℕ+) (c : ℕ+ → ℝ) : Set ComplexitySpace :=
  {f | ∀ i : ℕ+, i ≤ k → f i = ENNReal.ofReal (c i)}

/-- `Metric.ComplexitySpace.linearRecSubspace` is closed in the symmetrized topology. -/
theorem isClosed_linearRecSubspace (k : ℕ+) (c : ℕ+ → ℝ) :
    @IsClosed ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist))
      (linearRecSubspace k c) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  have heq : linearRecSubspace k c =
      ⋂ i : ℕ+, ⋂ _ : i ≤ k, {f : ComplexitySpace | f i = ENNReal.ofReal (c i)} := by
    ext f
    simp [linearRecSubspace]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval i) continuous_const

/-- `Metric.ComplexitySpace.linearRecSubspace` is nonempty when `0 < c i` for all `i ≤ k`. -/
theorem nonempty_linearRecSubspace (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i) :
    (linearRecSubspace k c).Nonempty := by
  let f : ComplexitySpace :=
    { toFun := fun i ↦ if i ≤ k then ENNReal.ofReal (c i) else ⊤
      pos' := fun i ↦ by
        split_ifs with hik
        · exact ENNReal.ofReal_pos.mpr (hc i hik)
        · exact ENNReal.zero_lt_top
      summable' := tsum_ite_le_ne_top k c hc }
  exact ⟨f, fun i hik ↦ by simp [f, hik]⟩

/-- Subspace of `Metric.ComplexitySpace` fixing boundary values $f(i) = c(i)$ for all $i < k$,
adapted to probabilistic/randomized divide-and-conquer recurrences. -/
@[expose]
def probRecSubspace (k : ℕ+) (c : ℕ+ → ℝ) : Set ComplexitySpace :=
  {f | ∀ i : ℕ+, i < k → f i = ENNReal.ofReal (c i)}

/-- `Metric.ComplexitySpace.probRecSubspace` is closed in the symmetrized topology. -/
theorem isClosed_probRecSubspace (k : ℕ+) (c : ℕ+ → ℝ) :
    @IsClosed ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist))
      (probRecSubspace k c) := by
  let _ : TopologicalSpace ComplexitySpace :=
    Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)
  have heq : probRecSubspace k c =
      ⋂ i : ℕ+, ⋂ _ : i < k, {f : ComplexitySpace | f i = ENNReal.ofReal (c i)} := by
    ext f
    simp [probRecSubspace]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_eval i) continuous_const

/-- `Metric.ComplexitySpace.probRecSubspace` is nonempty when `0 < c i` for all `i < k`. -/
theorem nonempty_probRecSubspace (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i) :
    (probRecSubspace k c).Nonempty := by
  let c' : ℕ+ → ℝ := fun i ↦ if i < k then c i else 1
  have hc' : ∀ i : ℕ+, i ≤ k → 0 < c' i := fun i _ ↦ by
    dsimp only [c']
    split_ifs with hik
    · exact hc i hik
    · exact zero_lt_one
  let f : ComplexitySpace :=
    { toFun := fun i ↦ if i ≤ k then ENNReal.ofReal (c' i) else ⊤
      pos' := fun i ↦ by
        split_ifs with hik
        · exact ENNReal.ofReal_pos.mpr (hc' i hik)
        · exact ENNReal.zero_lt_top
      summable' := tsum_ite_le_ne_top k c' hc' }
  refine ⟨f, fun i hik ↦ ?_⟩
  have hik_le : i ≤ k := hik.le
  simp [f, hik_le, c', hik]

/-- **Schellekens' Fixed-Point and Complexity Bound Theorem**: on any subset
`R ⊆ Metric.ComplexitySpace` closed in the symmetrized topology `τ(d_C^s)`, every
$c$-quasi-contraction `Φ : R → R` ($0 \le c < 1$) admitting `f₀ : R` with `f₀ ≤ Φ f₀` has a unique
fixed point `fStar : R`, which is the `τ(d_C^s)`-limit and pointwise supremum of `(Φ^[k] f₀)` and
satisfies `fStar ≤ g` (hence `fStar ∈ O(g)`) for every `g : R` with `Φ g ≤ g`. -/
theorem existsUnique_fixedPoint_restrict_of_isClosed {R : Set ComplexitySpace}
    (hR : @IsClosed ComplexitySpace
      (Metric.weakMetricTopology (Metric.symmetrizeDist ComplexitySpace.dist)) R)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) {Φ : R → R}
    (hΦ : Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric ComplexitySpace.dist R) c Φ)
    {f₀ : R} (hf₀ : f₀ ≤ Φ f₀) :
    ∃! fStar : R, Φ fStar = fStar ∧
      Filter.Tendsto (fun k : ℕ ↦ Φ^[k] f₀) Filter.atTop
        (@nhds R (Metric.weakMetricTopology
          (Metric.symmetrizeDist (Metric.restrictQuasiMetric ComplexitySpace.dist R)))
          fStar) ∧
      IsLUB (Set.range fun k : ℕ ↦ Φ^[k] f₀) fStar ∧
      ∀ g : R, Φ g ≤ g →
        fStar ≤ g ∧ ComplexitySpace.IsBigO (fStar : ComplexitySpace) (g : ComplexitySpace) := by
  set dR := Metric.restrictQuasiMetric ComplexitySpace.dist R
  have _ : Metric.IsSpecChainComplete dR := isSpecChainComplete_restrict_of_isClosed hR
  have hf₀' : Metric.toForwardZeroDist dR f₀ ≤ Metric.toForwardZeroDist dR (Φ f₀) :=
    (forwardZeroDistRestrictOrderIso R).symm.monotone hf₀
  obtain ⟨fStar, ⟨hfix, htend, hlub_fwd, hmin_fwd⟩, huniq⟩ :=
    hΦ.existsUnique_fixedPoint_of_le_apply hc₀ hc₁ hf₀'
  have hlub_iso : ∀ z : R,
      IsLUB (Set.range fun k : ℕ ↦ Φ^[k] f₀) z ↔
        IsLUB (Set.range fun k : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[k] f₀))
          (Metric.toForwardZeroDist dR z) := fun z ↦ by
    have himg : ((forwardZeroDistRestrictOrderIso R).symm ''
        Set.range fun k : ℕ ↦ Φ^[k] f₀) =
        Set.range fun k : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[k] f₀) := by
      rw [← Set.range_comp]
      rfl
    have hz_eq : (forwardZeroDistRestrictOrderIso R).symm z = Metric.toForwardZeroDist dR z := rfl
    rw [← himg, ← hz_eq]
    exact (forwardZeroDistRestrictOrderIso R).symm.isLUB_image.symm
  refine ⟨fStar, ⟨hfix, htend, (hlub_iso fStar).mpr hlub_fwd, fun g hg ↦ ?_⟩, ?_⟩
  · have hg' : Metric.toForwardZeroDist dR (Φ g) ≤ Metric.toForwardZeroDist dR g :=
      (forwardZeroDistRestrictOrderIso R).symm.monotone hg
    have hle : fStar ≤ g :=
      (forwardZeroDistRestrictOrderIso R).symm.le_iff_le.mp (hmin_fwd g hg')
    exact ⟨hle, IsBigO.of_le hle⟩
  · rintro z ⟨hz_fix, hz_tend, hz_lub, hz_min⟩
    refine huniq z ⟨hz_fix, hz_tend, (hlub_iso z).mp hz_lub, fun g hg ↦ ?_⟩
    change (forwardZeroDistRestrictOrderIso R).symm (Φ g) ≤
      (forwardZeroDistRestrictOrderIso R).symm g at hg
    have hg_le : Φ g ≤ g := (forwardZeroDistRestrictOrderIso R).symm.le_iff_le.mp hg
    exact (forwardZeroDistRestrictOrderIso R).symm.monotone (hz_min g hg_le).1

end RecurrenceSubspaces

/-! ### Nontrivial Separating Witnesses -/

section Witnesses

private lemma const_one_ne_topFun : const 1 zero_lt_one ≠ topFun := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1

/-- `Metric.ComplexitySpace` is nontrivial, as witnessed by `Metric.ComplexitySpace.const 1 ...`
and `Metric.ComplexitySpace.topFun`. -/
instance instNontrivial : Nontrivial ComplexitySpace :=
  ⟨⟨const 1 zero_lt_one, topFun, const_one_ne_topFun⟩⟩

/-- `Metric.ComplexitySpace.dist` is *not* a weak metric ($T_1$ quasi-metric), because
$d_{\mathcal{C}}(\mathbf{1}, \top_{\mathcal{C}}) = 0$ whereas $\mathbf{1} \ne \top_{\mathcal{C}}$.
-/
theorem not_isWeakMetric_dist : ¬ Metric.IsWeakMetric ComplexitySpace.dist := by
  intro h
  have h0 : ComplexitySpace.dist (const 1 zero_lt_one) topFun = 0 :=
    le_iff_dist_eq_zero.mp fun _ ↦ le_top
  exact const_one_ne_topFun (h.eq_of_eq_zero h0)

/-- `Metric.ComplexitySpace.dist` is strictly asymmetric
(`¬ QuasiUniformity.IsSymmetricPremetric`). -/
theorem not_isSymmetricPremetric_dist :
    ¬ QuasiUniformity.IsSymmetricPremetric ComplexitySpace.dist := by
  intro h
  have hfg : ComplexitySpace.dist (const 1 zero_lt_one) topFun = 0 :=
    le_iff_dist_eq_zero.mp fun _ ↦ le_top
  have hgf : ComplexitySpace.dist topFun (const 1 zero_lt_one) = 0 :=
    (h.symm (const 1 zero_lt_one) topFun).symm.trans hfg
  exact const_one_ne_topFun (eq_of_dist_eq_zero hfg hgf)

end Witnesses

end ComplexitySpace

end PaperLib.Metric
