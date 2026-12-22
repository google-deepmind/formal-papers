module

public import PaperLib.Order.Lattice.TriangularNorm
public import PaperLib.Order.Lattice.TriangularNormDuality
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Probabilistic Metric Spaces, Continuous Triangular Norms, and Distance Distributions

Foundations of probabilistic metric spaces in the sense of Schweizer and Sklar (1983), matching the
formulation in Colebunders–Lowen:

- **Continuous triangular norms (`PaperLib.ContinuousTNorm`)**: extensions of `TNorm` with joint
  continuity on $[0, 1]^2$, canonical witnesses (`PaperLib.ContinuousTNorm.godel`,
  `PaperLib.ContinuousTNorm.product`, `PaperLib.ContinuousTNorm.lukasiewicz`), self-strengthening
  (`PaperLib.ContinuousTNorm.exists_mul_gt`), and approximation equivalence
  (`PaperLib.ContinuousTNorm.le_tfae`).
- **Distance distributions (`PaperLib.DistanceDistribution`)**: monotone, left-continuous maps
  $[0, \infty] \to [0, 1]$ with $\varphi(0) = 0$ and $\varphi(\infty) = 1$, top $\varepsilon_0$,
  `PaperLib.DistanceDistribution.exists_lt_of_lt`, and
  `PaperLib.DistanceDistribution.ofLeftContinuousOrder`.
- **Probabilistic metric spaces (`PaperLib.ProbabilisticMetricSpace`)**: axioms (P1)–(P5) over a
  continuous t-norm $T$, non-expansive maps (`PaperLib.ProbabilisticMetricSpace.IsNonExpansive`,
  `PaperLib.ProbabilisticMetricSpace.NonExpansiveMap`), limit-at-infinity
  (`PaperLib.IsLimProbabilisticMetricSpace`,
  `PaperLib.ProbabilisticMetricSpace.isLim_iff_forall_exists`), and concrete witnesses
  (`PaperLib.ProbabilisticMetricSpace.ofMetricSpace`,
  `PaperLib.ProbabilisticMetricSpace.cauchyReal`,
  `PaperLib.ProbabilisticMetricSpace.discreteInf`).

## Main declarations

- `PaperLib.ContinuousTNorm`, `PaperLib.ContinuousTNorm.godel`,
  `PaperLib.ContinuousTNorm.product`, `PaperLib.ContinuousTNorm.lukasiewicz`,
  `PaperLib.ContinuousTNorm.exists_mul_gt`, `PaperLib.ContinuousTNorm.le_tfae`,
  `PaperLib.ContinuousTNorm.le_iff_forall_lt_le`,
  `PaperLib.ContinuousTNorm.le_iff_forall_symm_lt_le`.
- `PaperLib.DistanceDistribution`, `PaperLib.DistanceDistribution.ε₀`,
  `PaperLib.DistanceDistribution.le_ε₀`, `PaperLib.DistanceDistribution.exists_lt_of_lt`,
  `PaperLib.DistanceDistribution.ofLeftContinuousOrder`.
- `PaperLib.ProbabilisticMetricSpace`, `PaperLib.IsLimProbabilisticMetricSpace`,
  `PaperLib.ProbabilisticMetricSpace.IsNonExpansive`,
  `PaperLib.ProbabilisticMetricSpace.NonExpansiveMap`,
  `PaperLib.ProbabilisticMetricSpace.isLim_iff_forall_exists`,
  `PaperLib.ProbabilisticMetricSpace.ofMetricSpace`,
  `PaperLib.ProbabilisticMetricSpace.isLim_ofMetricSpace`,
  `PaperLib.ProbabilisticMetricSpace.cauchyReal`,
  `PaperLib.ProbabilisticMetricSpace.isLim_cauchyReal`,
  `PaperLib.ProbabilisticMetricSpace.cauchyReal_distProb_zero_one_one`,
  `PaperLib.ProbabilisticMetricSpace.discreteInf`,
  `PaperLib.ProbabilisticMetricSpace.not_isLim_discreteInf`.

## References

- B. Schweizer and A. Sklar, *Probabilistic Metric Spaces*, North-Holland, New York, 1983.
  ISBN: 978-0-486-44514-4.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Springer Netherlands, 2000.
  DOI: 10.1007/978-94-015-9540-7.
- K. Menger, *Statistical Metrics*, Proceedings of the National Academy of Sciences, 1942.
  DOI: 10.1073/pnas.28.12.535.
- B. Schweizer and A. Sklar, *Statistical metric spaces*, Pacific Journal of Mathematics, 1960.
  DOI: 10.2140/pjm.1960.10.313.
- D. Hofmann and C. D. Reis, *Probabilistic metric spaces as enriched categories*, Fuzzy Sets and
  Systems, 2013. DOI: 10.1016/j.fss.2012.05.005.
* Eva Colebunders, Robert Lowen, *A characterisation of probabilistic metrizability for approach
  spaces*, arXiv:2601.06269 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Continuous Triangular Norms -/

section ContinuousTNormSection

open unitInterval

/-- A continuous triangular norm on $[0, 1]$: a `TNorm` whose binary operation is jointly
continuous as a map $[0, 1] \times [0, 1] \to [0, 1]$. -/
structure ContinuousTNorm extends TNorm where
  /-- Joint continuity of the underlying t-norm on $[0, 1]^2$. -/
  continuous_toFun : Continuous (fun p : unitInterval × unitInterval ↦ toTNorm p.1 p.2)

namespace ContinuousTNorm

/-- Underlying curried binary function of a continuous triangular norm on $[0, 1]$. -/
@[expose, coe]
def coeFn (T : ContinuousTNorm) : unitInterval → unitInterval → unitInterval := T.toTNorm

/-- Coercion of a `ContinuousTNorm` to a binary function on $[0, 1]$. -/
instance instCoeFun :
    CoeFun ContinuousTNorm (fun _ ↦ unitInterval → unitInterval → unitInterval) where
  coe := coeFn

@[simp, grind =] lemma toTNorm_apply (T : ContinuousTNorm) (x y : unitInterval) :
    T.toTNorm x y = T x y := rfl

/-- The forgetful map `ContinuousTNorm.toTNorm` is injective. -/
lemma toTNorm_inj {T₁ T₂ : ContinuousTNorm} (h : T₁.toTNorm = T₂.toTNorm) : T₁ = T₂ := by
  cases T₁; cases T₂; congr

/-- Two continuous t-norms are equal iff they agree on all pairs in $[0, 1]$. -/
@[ext] lemma ext {T₁ T₂ : ContinuousTNorm} (h : ∀ x y, T₁ x y = T₂ x y) : T₁ = T₂ :=
  toTNorm_inj (TNorm.ext h)

/-- A continuous t-norm is jointly continuous on $[0, 1]^2$. -/
@[continuity, fun_prop] lemma continuous (T : ContinuousTNorm) :
    Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2) := T.continuous_toFun

lemma assoc (T : ContinuousTNorm) (x y z : unitInterval) : T (T x y) z = T x (T y z) :=
  T.toTNorm.assoc x y z

lemma comm (T : ContinuousTNorm) (x y : unitInterval) : T x y = T y x := T.toTNorm.comm x y

lemma mono (T : ContinuousTNorm) {x₁ x₂ y₁ y₂ : unitInterval} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    T x₁ y₁ ≤ T x₂ y₂ := T.toTNorm.mono hx hy

lemma mono_left (T : ContinuousTNorm) (y : unitInterval) : Monotone (fun x ↦ T x y) :=
  T.toTNorm.mono_left y

lemma mono_right (T : ContinuousTNorm) (x : unitInterval) : Monotone (fun y ↦ T x y) :=
  T.toTNorm.mono_right x

@[simp, grind =] lemma one_left (T : ContinuousTNorm) (x : unitInterval) : T 1 x = x :=
  T.toTNorm.one_left x

@[simp, grind =] lemma one_right (T : ContinuousTNorm) (x : unitInterval) : T x 1 = x :=
  T.toTNorm.one_right x

lemma le_left (T : ContinuousTNorm) (x y : unitInterval) : T x y ≤ x := T.toTNorm.le_left x y

lemma le_right (T : ContinuousTNorm) (x y : unitInterval) : T x y ≤ y := T.toTNorm.le_right x y

lemma le_min (T : ContinuousTNorm) (x y : unitInterval) : T x y ≤ min x y := T.toTNorm.le_min x y

@[simp, grind =] lemma zero_left (T : ContinuousTNorm) (x : unitInterval) : T 0 x = 0 :=
  T.toTNorm.zero_left x

@[simp, grind =] lemma zero_right (T : ContinuousTNorm) (x : unitInterval) : T x 0 = 0 :=
  T.toTNorm.zero_right x

@[grind =] lemma eq_one_iff (T : ContinuousTNorm) {x y : unitInterval} :
    T x y = 1 ↔ x = 1 ∧ y = 1 :=
  T.toTNorm.eq_one_iff

/-- Pointwise dominance partial order on continuous triangular norms. -/
instance instPartialOrder : PartialOrder ContinuousTNorm where
  le T₁ T₂ := T₁.toTNorm ≤ T₂.toTNorm
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁₂ h₂₁ := toTNorm_inj (le_antisymm h₁₂ h₂₁)

lemma le_def {T₁ T₂ : ContinuousTNorm} : T₁ ≤ T₂ ↔ ∀ x y, T₁ x y ≤ T₂ x y := Iff.rfl

/-- The Gödel (minimum) continuous t-norm $T_{\mathrm{G}}(x, y) = \min(x, y)$. -/
@[expose]
def godel : ContinuousTNorm := ⟨TNorm.godel, TNorm.continuous_godel⟩

@[simp, grind =] lemma toTNorm_godel : godel.toTNorm = TNorm.godel := rfl

@[simp, grind =] lemma godel_apply (x y : unitInterval) : godel x y = min x y := rfl

@[simp, grind =] lemma coe_godel (x y : unitInterval) : (godel x y : ℝ) = min (x : ℝ) (y : ℝ) := rfl

/-- The product continuous t-norm $T_{\mathrm{P}}(x, y) = x \cdot y$. -/
@[expose]
def product : ContinuousTNorm := ⟨TNorm.product, TNorm.continuous_product⟩

@[simp, grind =] lemma toTNorm_product : product.toTNorm = TNorm.product := rfl

@[simp, grind =] lemma product_apply (x y : unitInterval) : product x y = x * y := rfl

@[simp, grind =] lemma coe_product (x y : unitInterval) :
    (product x y : ℝ) = (x : ℝ) * (y : ℝ) := rfl

/-- The Łukasiewicz continuous t-norm $T_{\mathrm{L}}(x, y) = \max(0, x + y - 1)$. -/
@[expose]
def lukasiewicz : ContinuousTNorm := ⟨TNorm.lukasiewicz, TNorm.continuous_lukasiewicz⟩

@[simp, grind =] lemma toTNorm_lukasiewicz : lukasiewicz.toTNorm = TNorm.lukasiewicz := rfl

@[simp, grind =] lemma coe_lukasiewicz (x y : unitInterval) :
    (lukasiewicz x y : ℝ) = max 0 ((x : ℝ) + (y : ℝ) - 1) := rfl

instance : Inhabited ContinuousTNorm := ⟨godel⟩

/-- Every continuous t-norm is bounded above by the Gödel t-norm: $T \le T_{\mathrm{G}}$. -/
theorem le_godel (T : ContinuousTNorm) : T ≤ godel := TNorm.le_godel T.toTNorm

/-- Order-top structure on `ContinuousTNorm` with greatest element `godel`. -/
instance instOrderTop : OrderTop ContinuousTNorm where
  top := godel
  le_top := le_godel

@[simp, grind =] lemma top_eq_godel : (⊤ : ContinuousTNorm) = godel := rfl

/-- The Łukasiewicz continuous t-norm is weaker than the product continuous t-norm. -/
theorem lukasiewicz_le_product : lukasiewicz ≤ product := TNorm.lukasiewicz_le_product

/-- The product continuous t-norm is weaker than the Gödel continuous t-norm. -/
theorem product_le_godel : product ≤ godel := TNorm.product_le_godel

/-- `ContinuousTNorm` is nontrivial, witnessed by `godel` and `product`. -/
instance instNontrivial : Nontrivial ContinuousTNorm := by
  refine ⟨godel, product, fun h ↦ ?_⟩
  let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hu : (godel u u : ℝ) = (product u u : ℝ) :=
    congrArg Subtype.val (congrFun₂ (congrArg ContinuousTNorm.coeFn h) u u)
  change min (1 / 2 : ℝ) (1 / 2) = (1 / 2 : ℝ) * (1 / 2) at hu; norm_num at hu

private lemma exists_lt_in_open_nhds_unitInterval {x : unitInterval} (hx : 0 < x)
    {U : Set unitInterval} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ l : Set.Ioc (0 : ℝ) 1,
      unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩ ∈ U ∧
      unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩ < x := by
  rcases Metric.mem_nhds_iff.mp (hUo.mem_nhds hxU) with ⟨δ, hδ, hball⟩
  let step : ℝ := min ((x : ℝ) / 2) (δ / 2)
  have hstep_pos : 0 < step := lt_min (half_pos hx) (half_pos hδ)
  have hstep_lt_x : step < (x : ℝ) := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hx)
  have hstep_lt_δ : step < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  let y : unitInterval := ⟨(x : ℝ) - step, by linarith, by linarith [x.property.2]⟩
  have hy_lt : y < x := Subtype.coe_lt_coe.mp (by dsimp [y]; linarith)
  have hy_mem : y ∈ U := by
    refine hball ?_; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hdiff : |(y : ℝ) - (x : ℝ)| = step := by
      dsimp [y]; rw [show (x : ℝ) - step - (x : ℝ) = -step by ring, abs_neg, abs_of_pos hstep_pos]
    linarith
  let l : Set.Ioc (0 : ℝ) 1 :=
    ⟨1 - (y : ℝ), sub_pos.mpr (lt_of_lt_of_le hy_lt x.property.2), sub_le_self 1 y.property.1⟩
  have hl_symm : unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩ = y := by
    apply Subtype.ext; rw [coe_symm_eq]; dsimp [l]; ring
  refine ⟨l, ?_, ?_⟩ <;> rwa [hl_symm]

/-- For every continuous t-norm $T$ and every $\varepsilon \in (0, 1]$, there exists
$\lambda \in (0, 1]$ such that $T(1 - \lambda, 1 - \lambda) > 1 - \varepsilon$. -/
theorem exists_mul_gt (T : ContinuousTNorm) {ε : unitInterval} (hε : 0 < ε) :
    ∃ l : Set.Ioc (0 : ℝ) 1,
      unitInterval.symm ε <
        T (unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩)
          (unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩) := by
  have hopen : IsOpen {x : unitInterval | unitInterval.symm ε < T x x} :=
    isOpen_Ioi.preimage (T.continuous.comp (continuous_id.prodMk continuous_id))
  have h1 : (1 : unitInterval) ∈ {x : unitInterval | unitInterval.symm ε < T x x} := by
    change unitInterval.symm ε < T 1 1; rw [T.one_left, ← symm_zero]; exact strictAnti_symm hε
  rcases exists_lt_in_open_nhds_unitInterval zero_lt_one hopen h1 with ⟨l, hl, _⟩
  exact ⟨l, hl⟩

/-- **Continuous t-norm approximation equivalence**: for any continuous t-norm $T$ and
$a, b, d \in [0, 1]$, the inequality $T(a, b) \le d$ is equivalent to checking
$T(1 - \lambda', 1 - \lambda) \le d$ for all $\lambda, \lambda' \in (0, 1]$ with
$1 - \lambda < a$ and $1 - \lambda' < b$, and also to checking $1 - \rho \le d$ for all
$\rho \in (0, 1]$ with $1 - \rho < T(a, b)$. -/
theorem le_tfae (T : ContinuousTNorm) (a b d : unitInterval) :
    List.TFAE
      [T a b ≤ d,
       ∀ l l' : Set.Ioc (0 : ℝ) 1,
         unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩ < a →
         unitInterval.symm ⟨l'.val, l'.property.1.le, l'.property.2⟩ < b →
         T (unitInterval.symm ⟨l'.val, l'.property.1.le, l'.property.2⟩)
           (unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩) ≤ d,
       ∀ r : Set.Ioc (0 : ℝ) 1,
         unitInterval.symm ⟨r.val, r.property.1.le, r.property.2⟩ < T a b →
         unitInterval.symm ⟨r.val, r.property.1.le, r.property.2⟩ ≤ d] := by
  tfae_have 1 → 2 := fun h l l' hl hl' ↦
    (le_of_eq (T.comm _ _)).trans ((T.mono hl.le hl'.le).trans h)
  tfae_have 2 → 3 := by
    intro h r hr
    by_cases ha : a = 0
    · subst ha; rw [T.zero_left] at hr; exact absurd hr (not_lt_of_ge nonneg')
    · by_cases hb : b = 0
      · subst hb; rw [T.zero_right] at hr; exact absurd hr (not_lt_of_ge nonneg')
      · let c : unitInterval := unitInterval.symm ⟨r.val, r.property.1.le, r.property.2⟩
        change c < T a b at hr
        have hopen : IsOpen {p : unitInterval × unitInterval | c < T p.1 p.2} :=
          isOpen_Ioi.preimage T.continuous
        have hab : (b, a) ∈ {p : unitInterval × unitInterval | c < T p.1 p.2} := by
          change c < T b a; rwa [T.comm]
        rcases isOpen_prod_iff.mp hopen b a hab with ⟨U, V, hUo, hVo, hbU, haV, hUV⟩
        rcases exists_lt_in_open_nhds_unitInterval
          (unitInterval.pos_iff_ne_zero.mpr hb) hUo hbU with ⟨l', hl'U, hl'b⟩
        rcases exists_lt_in_open_nhds_unitInterval
          (unitInterval.pos_iff_ne_zero.mpr ha) hVo haV with ⟨l, hlV, hla⟩
        exact (show c < T _ _ from hUV (Set.mk_mem_prod hl'U hlV)).le.trans (h l l' hla hl'b)
  tfae_have 3 → 1 := by
    intro h; by_contra hlt; rw [not_le] at hlt
    let m : ℝ := ((d : ℝ) + (T a b : ℝ)) / 2
    have hdm : (d : ℝ) < m := by have : (d : ℝ) < (T a b : ℝ) := hlt; dsimp [m]; linarith
    have hm_lt : m < (T a b : ℝ) := by have : (d : ℝ) < (T a b : ℝ) := hlt; dsimp [m]; linarith
    let r : Set.Ioc (0 : ℝ) 1 := ⟨1 - m, sub_pos.mpr (lt_of_lt_of_le hm_lt (T a b).property.2),
      sub_le_self 1 (lt_of_le_of_lt d.property.1 hdm).le⟩
    have hr_symm : (unitInterval.symm ⟨r.val, r.property.1.le, r.property.2⟩ : ℝ) = m := by
      rw [coe_symm_eq]; dsimp [r]; ring
    have hle := Subtype.coe_le_coe.mpr (h r (Subtype.coe_lt_coe.mp (hr_symm.symm ▸ hm_lt)))
    rw [hr_symm] at hle; exact (not_lt_of_ge hle) hdm
  tfae_finish

/-- Equivalence between $T(a, b) \le d$ and the lower-approximation criterion in
`ContinuousTNorm.le_tfae`. -/
theorem le_iff_forall_lt_le (T : ContinuousTNorm) (a b d : unitInterval) :
    T a b ≤ d ↔
      ∀ l l' : Set.Ioc (0 : ℝ) 1,
        unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩ < a →
        unitInterval.symm ⟨l'.val, l'.property.1.le, l'.property.2⟩ < b →
        T (unitInterval.symm ⟨l'.val, l'.property.1.le, l'.property.2⟩)
          (unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩) ≤ d :=
  (T.le_tfae a b d).out 1 2

/-- Equivalence between $T(a, b) \le d$ and checking $1 - \rho < T(a, b) \implies 1 - \rho \le d$
for all $\rho \in (0, 1]$. -/
theorem le_iff_forall_symm_lt_le (T : ContinuousTNorm) (a b d : unitInterval) :
    T a b ≤ d ↔
      ∀ r : Set.Ioc (0 : ℝ) 1,
        unitInterval.symm ⟨r.val, r.property.1.le, r.property.2⟩ < T a b →
        unitInterval.symm ⟨r.val, r.property.1.le, r.property.2⟩ ≤ d :=
  (T.le_tfae a b d).out 1 3

end ContinuousTNorm

end ContinuousTNormSection

/-! ### Distance Distributions -/

section DistanceDistributionSection

open unitInterval

/-- A *distance distribution* is a monotone function $\varphi \colon [0, \infty] \to [0, 1]$
satisfying $\varphi(0) = 0$, $\varphi(\infty) = 1$, and left-continuity on $(0, \infty)$. -/
structure DistanceDistribution where
  /-- Underlying cumulative probability function $[0, \infty] \to [0, 1]$. -/
  toFun : ℝ≥0∞ → unitInterval
  /-- Monotonicity: $s \le t \implies \varphi(s) \le \varphi(t)$. -/
  monotone' : Monotone toFun
  /-- Normalization at zero: $\varphi(0) = 0$. -/
  map_zero' : toFun 0 = 0
  /-- Normalization at infinity: $\varphi(\infty) = 1$. -/
  map_top' : toFun ⊤ = 1
  /-- Left-continuity on $(0, \infty)$: $\varphi$ is continuous within $(-\infty, t)$ at every
  finite $t > 0$. -/
  leftContinuous' :
    ∀ t : ℝ≥0, 0 < t → ContinuousWithinAt toFun (Set.Iio (t : ℝ≥0∞)) (t : ℝ≥0∞)

namespace DistanceDistribution

instance instFunLike : FunLike DistanceDistribution ℝ≥0∞ unitInterval where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext] lemma ext {φ ψ : DistanceDistribution} (h : ∀ t, φ t = ψ t) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =] lemma coe_apply (φ : DistanceDistribution) (t : ℝ≥0∞) : φ.toFun t = φ t := rfl

@[simp, grind =]
lemma coe_mk (f : ℝ≥0∞ → unitInterval) (hmono : Monotone f) (hzero : f 0 = 0) (htop : f ⊤ = 1)
    (hleft : ∀ t : ℝ≥0, 0 < t → ContinuousWithinAt f (Set.Iio (t : ℝ≥0∞)) (t : ℝ≥0∞))
    (t : ℝ≥0∞) : (⟨f, hmono, hzero, htop, hleft⟩ : DistanceDistribution) t = f t := rfl

/-- A distance distribution is monotone on $[0, \infty]$. -/
lemma monotone (φ : DistanceDistribution) : Monotone φ := φ.monotone'

@[simp, grind =] lemma map_zero (φ : DistanceDistribution) : φ 0 = 0 := φ.map_zero'

@[simp, grind =] lemma map_top (φ : DistanceDistribution) : φ ⊤ = 1 := φ.map_top'

/-- Left-continuity of a distance distribution at every finite $t > 0$. -/
lemma leftContinuous (φ : DistanceDistribution) {t : ℝ≥0} (ht : 0 < t) :
    ContinuousWithinAt φ (Set.Iio (t : ℝ≥0∞)) (t : ℝ≥0∞) := φ.leftContinuous' t ht

/-- Pointwise partial order on `DistanceDistribution`. -/
instance instPartialOrder : PartialOrder DistanceDistribution where
  le φ ψ := ∀ t, φ t ≤ ψ t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ t := le_trans (h₁₂ t) (h₂₃ t)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun t ↦ le_antisymm (h₁₂ t) (h₂₁ t)

lemma le_def {φ ψ : DistanceDistribution} : φ ≤ ψ ↔ ∀ t, φ t ≤ ψ t := Iff.rfl

/-- The Dirac distance distribution $\varepsilon_0$ at $0$, mapping $0 \mapsto 0$ and every
$t > 0$ to $1$. -/
@[expose]
noncomputable def ε₀ : DistanceDistribution where
  toFun t := by classical exact if t = 0 then 0 else 1
  monotone' s t hst := by
    classical dsimp only; split_ifs with hs ht ht
    · exact le_rfl
    · exact nonneg'
    · exfalso; exact hs (le_antisymm (ht ▸ hst) bot_le)
    · exact le_rfl
  map_zero' := by classical simp
  map_top' := by classical simp
  leftContinuous' t ht := by
    classical
    have ht_pos : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := ENNReal.coe_pos.mpr ht
    have hconst : ContinuousWithinAt (fun _ : ℝ≥0∞ ↦ (1 : unitInterval))
        (Set.Iio (t : ℝ≥0∞)) (t : ℝ≥0∞) := continuousWithinAt_const
    refine hconst.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_pos)] with x hx
      split_ifs with hx0
      · exact absurd hx0 (ne_of_gt hx)
      · rfl
    · split_ifs with ht0
      · exact absurd ht0 ht_pos.ne'
      · rfl

/-- On strictly positive arguments $t > 0$, $\varepsilon_0(t) = 1$. -/
@[simp, grind =] lemma ε₀_apply_of_pos {t : ℝ≥0∞} (ht : 0 < t) : ε₀ t = 1 := by
  classical change (if t = 0 then (0 : unitInterval) else 1) = 1
  split_ifs with ht0
  · exact absurd ht0 ht.ne'
  · rfl

/-- Pointwise formula for $\varepsilon_0$. -/
lemma ε₀_apply (t : ℝ≥0∞) [Decidable (t = 0)] : ε₀ t = if t = 0 then 0 else 1 := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [ε₀_apply_of_pos (pos_iff_ne_zero.mpr ht)]; simp [ht]

/-- Every distance distribution is bounded above by $\varepsilon_0$: $\varphi \le \varepsilon_0$. -/
theorem le_ε₀ (φ : DistanceDistribution) : φ ≤ ε₀ := by
  intro t; by_cases ht : t = 0
  · subst ht; simp
  · rw [ε₀_apply_of_pos (pos_iff_ne_zero.mpr ht)]; exact le_one'

/-- `OrderTop` structure on `DistanceDistribution` with greatest element $\varepsilon_0$. -/
noncomputable instance instOrderTop : OrderTop DistanceDistribution where
  top := ε₀
  le_top := le_ε₀

/-- The greatest distance distribution is $\varepsilon_0$. -/
@[simp, grind =] lemma top_eq_ε₀ : (⊤ : DistanceDistribution) = ε₀ := rfl

noncomputable instance : Inhabited DistanceDistribution := ⟨ε₀⟩

/-- Left-continuity extraction: if $0 < t$ ($t : \mathbb{R}_{\ge 0}$) and $c < \varphi(t)$, then
there exists $s < t$ ($s : \mathbb{R}_{\ge 0}$) with $c < \varphi(s)$. -/
theorem exists_lt_of_lt (φ : DistanceDistribution) {t : ℝ≥0} (ht : 0 < t) {c : unitInterval}
    (hc : c < φ (t : ℝ≥0∞)) : ∃ s : ℝ≥0, s < t ∧ c < φ (s : ℝ≥0∞) := by
  have hmem : φ ⁻¹' Set.Ioi c ∈ 𝓝[Set.Iio (t : ℝ≥0∞)] (t : ℝ≥0∞) :=
    (φ.leftContinuous ht) (isOpen_Ioi.mem_nhds hc)
  rcases (mem_nhdsLT_iff_exists_Ioo_subset' (ENNReal.coe_pos.mpr ht)).mp hmem with
    ⟨a, hat, ha_sub⟩
  have ha_lt_t : (a.toNNReal : ℝ) < (t : ℝ) :=
    NNReal.coe_lt_coe.mpr (ENNReal.toNNReal_lt_of_lt_coe hat)
  let s : ℝ≥0 := (a.toNNReal + t) / 2
  have hs_coe : (s : ℝ) = ((a.toNNReal : ℝ) + (t : ℝ)) / 2 := rfl
  have hst : s < t := NNReal.coe_lt_coe.mp (by rw [hs_coe]; linarith)
  have ha_lt_s : a.toNNReal < s := NNReal.coe_lt_coe.mp (by rw [hs_coe]; linarith)
  have has : a < (s : ℝ≥0∞) := by
    simpa [ENNReal.coe_toNNReal (hat.trans ENNReal.coe_lt_top).ne] using
      ENNReal.coe_lt_coe.mpr ha_lt_s
  exact ⟨s, hst, ha_sub ⟨has, ENNReal.coe_lt_coe.mpr hst⟩⟩

/-- Constructs a `DistanceDistribution` from a monotone function $f \colon [0, \infty] \to [0, 1]$
satisfying $f(0) = 0$, $f(\infty) = 1$, and the order-theoretic left-continuity condition
$c < f(t) \implies \exists s < t, c < f(s)$ at every finite $t > 0$. -/
@[expose]
def ofLeftContinuousOrder (f : ℝ≥0∞ → unitInterval) (hmono : Monotone f) (hzero : f 0 = 0)
    (htop : f ⊤ = 1)
    (hleft : ∀ t : ℝ≥0, 0 < t → ∀ c < f (t : ℝ≥0∞), ∃ s : ℝ≥0, s < t ∧ c < f (s : ℝ≥0∞)) :
    DistanceDistribution where
  toFun := f
  monotone' := hmono
  map_zero' := hzero
  map_top' := htop
  leftContinuous' t ht := by
    rw [ContinuousWithinAt, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hleft t ht a ha with ⟨s, hst, has⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (ENNReal.coe_lt_coe.mpr hst))] with
        x hx
      exact lt_of_lt_of_le has (hmono hx.le)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact lt_of_le_of_lt (hmono hx.le) hb

/-- Pointwise evaluation of `DistanceDistribution.ofLeftContinuousOrder`. -/
@[simp, grind =]
lemma ofLeftContinuousOrder_apply (f : ℝ≥0∞ → unitInterval) (hmono : Monotone f) (hzero : f 0 = 0)
    (htop : f ⊤ = 1)
    (hleft : ∀ t : ℝ≥0, 0 < t → ∀ c < f (t : ℝ≥0∞), ∃ s : ℝ≥0, s < t ∧ c < f (s : ℝ≥0∞))
    (t : ℝ≥0∞) : ofLeftContinuousOrder f hmono hzero htop hleft t = f t := rfl

end DistanceDistribution

end DistanceDistributionSection

/-! ### Probabilistic Metric Spaces and Non-Expansive Maps -/

section ProbabilisticMetricSpaceSection

open unitInterval

/-- A *probabilistic metric space* over a continuous triangular norm $T$ (Schweizer–Sklar 1983)
is a type $X$ equipped with a distance distribution $\mathrm{distProb}(x, y)$ for every pair
$x, y \in X$ satisfying (P1)–(P5). -/
class ProbabilisticMetricSpace (T : outParam ContinuousTNorm) (X : Type*) where
  /-- The probabilistic distance distribution $\alpha(x, y, -)$ associated to $x, y \in X$. -/
  distProb : X → X → DistanceDistribution
  /-- (P2) Self-distance is $\varepsilon_0$: $\alpha(x, x, -) = \varepsilon_0$. -/
  distProb_self : ∀ x, distProb x x = DistanceDistribution.ε₀
  /-- (P3) Symmetry: $\alpha(x, y, -) = \alpha(y, x, -)$. -/
  distProb_symm : ∀ x y, distProb x y = distProb y x
  /-- (P4) Separation of points: $\alpha(x, y, -) = \varepsilon_0 \implies x = y$. -/
  eq_of_distProb_eq_ε₀ : ∀ {x y}, distProb x y = DistanceDistribution.ε₀ → x = y
  /-- (P5) Generalized triangle inequality with respect to $T$:
  $T(\alpha(y, z, r), \alpha(x, y, s)) \le \alpha(x, z, r + s)$. -/
  triangle : ∀ x y z (r s : ℝ≥0∞), T (distProb y z r) (distProb x y s) ≤ distProb x z (r + s)

/-- A probabilistic metric space $(X, \alpha)$ satisfies the limit-at-infinity condition
(`IsLimProbabilisticMetricSpace`) if $\lim_{\gamma \to \infty} \alpha(x, y, \gamma) = 1$ along
$\gamma \in \mathbb{R}_{\ge 0}$ for all $x, y \in X$. -/
@[expose]
def IsLimProbabilisticMetricSpace (T : ContinuousTNorm) (X : Type*)
    [ProbabilisticMetricSpace T X] : Prop :=
  ∀ x y : X,
    Filter.Tendsto (fun γ : ℝ≥0 ↦ (ProbabilisticMetricSpace.distProb x y (γ : ℝ≥0∞) : ℝ))
      Filter.atTop (𝓝 1)

/-- Definitional unfolding of `IsLimProbabilisticMetricSpace`. -/
lemma isLimProbabilisticMetricSpace_def (T : ContinuousTNorm) (X : Type*)
    [ProbabilisticMetricSpace T X] :
    IsLimProbabilisticMetricSpace T X =
      (∀ x y : X,
        Filter.Tendsto (fun γ : ℝ≥0 ↦ (ProbabilisticMetricSpace.distProb x y (γ : ℝ≥0∞) : ℝ))
          Filter.atTop (𝓝 1)) := rfl

/-- Unfolding characterization of `IsLimProbabilisticMetricSpace`. -/
@[grind =]
lemma isLimProbabilisticMetricSpace_iff (T : ContinuousTNorm) (X : Type*)
    [ProbabilisticMetricSpace T X] :
    IsLimProbabilisticMetricSpace T X ↔
      ∀ x y : X,
        Filter.Tendsto (fun γ : ℝ≥0 ↦ (ProbabilisticMetricSpace.distProb x y (γ : ℝ≥0∞) : ℝ))
          Filter.atTop (𝓝 1) := Iff.rfl

namespace ProbabilisticMetricSpace

/-- Two `ProbabilisticMetricSpace T X` structures are equal iff their `distProb` maps agree. -/
@[ext]
lemma ext {T : ContinuousTNorm} {X : Type*} {P₁ P₂ : ProbabilisticMetricSpace T X}
    (h : ∀ x y, @distProb T X P₁ x y = @distProb T X P₂ x y) : P₁ = P₂ := by
  cases P₁; cases P₂; congr; funext x y; exact h x y

/-- At every strictly positive $t > 0$, $\alpha(x, x, t) = 1$. -/
@[simp, grind =]
lemma distProb_self_apply_of_pos {T : ContinuousTNorm} {X : Type*}
    [ProbabilisticMetricSpace T X] (x : X) {t : ℝ≥0∞} (ht : 0 < t) : distProb x x t = 1 := by
  rw [distProb_self, DistanceDistribution.ε₀_apply_of_pos ht]

@[grind =] lemma distProb_apply_zero {T : ContinuousTNorm} {X : Type*}
    [ProbabilisticMetricSpace T X] (x y : X) : distProb x y 0 = 0 := (distProb x y).map_zero

@[grind =] lemma distProb_apply_top {T : ContinuousTNorm} {X : Type*}
    [ProbabilisticMetricSpace T X] (x y : X) : distProb x y ⊤ = 1 := (distProb x y).map_top

lemma distProb_mono {T : ContinuousTNorm} {X : Type*} [ProbabilisticMetricSpace T X] (x y : X) :
    Monotone (distProb x y) := (distProb x y).monotone

lemma distProb_symm_apply {T : ContinuousTNorm} {X : Type*} [ProbabilisticMetricSpace T X]
    (x y : X) (t : ℝ≥0∞) : distProb x y t = distProb y x t := by rw [distProb_symm]

section NonExpansive

variable {T : ContinuousTNorm} {X Y : Type*}
  [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]

/-- A map $f \colon X \to Y$ between probabilistic metric spaces over $T$ is *non-expansive* if
$\alpha_X(x, x', t) \le \alpha_Y(f(x), f(x'), t)$ for all $x, x' \in X$ and $t \in [0, \infty]$. -/
@[expose]
def IsNonExpansive (f : X → Y) : Prop :=
  ∀ x x' : X, ∀ t : ℝ≥0∞, distProb x x' t ≤ distProb (f x) (f x') t

lemma isNonExpansive_def (f : X → Y) :
    IsNonExpansive f = (∀ x x' : X, ∀ t : ℝ≥0∞, distProb x x' t ≤ distProb (f x) (f x') t) := rfl

@[grind =] lemma isNonExpansive_iff (f : X → Y) :
    IsNonExpansive f ↔ ∀ x x' : X, ∀ t : ℝ≥0∞, distProb x x' t ≤ distProb (f x) (f x') t :=
  Iff.rfl

lemma isNonExpansive_iff_distProb_le (f : X → Y) :
    IsNonExpansive f ↔ ∀ x x' : X, distProb x x' ≤ distProb (f x) (f x') := Iff.rfl

end NonExpansive

lemma isNonExpansive_id {T : ContinuousTNorm} (X : Type*) [ProbabilisticMetricSpace T X] :
    IsNonExpansive (id : X → X) := fun _ _ _ ↦ le_rfl

/-- Composition of non-expansive maps is non-expansive. -/
lemma IsNonExpansive.comp {T : ContinuousTNorm} {X Y Z : Type*}
    [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y] [ProbabilisticMetricSpace T Z]
    {g : Y → Z} (hg : IsNonExpansive g) {f : X → Y} (hf : IsNonExpansive f) :
    IsNonExpansive (g ∘ f) := fun x x' t ↦ (hf x x' t).trans (hg (f x) (f x') t)

/-- Bundled non-expansive map between probabilistic metric spaces over a fixed continuous
t-norm $T$. -/
structure NonExpansiveMap (T : ContinuousTNorm) (X Y : Type*)
    [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y] where
  /-- Underlying function $X \to Y$. -/
  toFun : X → Y
  /-- Proof that `toFun` is non-expansive. -/
  nonExpansive' : IsNonExpansive toFun

namespace NonExpansiveMap

section BinaryMapAPI

variable {T : ContinuousTNorm} {X Y : Type*}
  [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]

instance instFunLike : FunLike (NonExpansiveMap T X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] lemma ext {f g : NonExpansiveMap T X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma coe_apply (f : NonExpansiveMap T X Y) (x : X) : f.toFun x = f x := rfl

@[simp, grind =] lemma coe_mk (f : X → Y) (hf : IsNonExpansive f) (x : X) :
    (⟨f, hf⟩ : NonExpansiveMap T X Y) x = f x := rfl

lemma nonExpansive (f : NonExpansiveMap T X Y) : IsNonExpansive f := f.nonExpansive'

lemma map_distProb_le (f : NonExpansiveMap T X Y) (x x' : X) (t : ℝ≥0∞) :
    distProb x x' t ≤ distProb (f x) (f x') t := f.nonExpansive' x x' t

end BinaryMapAPI

/-- The identity non-expansive map on a probabilistic metric space $X$. -/
@[expose]
def id (X : Type*) {T : ContinuousTNorm} [ProbabilisticMetricSpace T X] :
    NonExpansiveMap T X X := ⟨_root_.id, isNonExpansive_id X⟩

/-- Composition of bundled non-expansive maps. -/
@[expose]
def comp {T : ContinuousTNorm} {X Y Z : Type*}
    [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y] [ProbabilisticMetricSpace T Z]
    (g : NonExpansiveMap T Y Z) (f : NonExpansiveMap T X Y) : NonExpansiveMap T X Z :=
  ⟨g ∘ f, g.nonExpansive.comp f.nonExpansive⟩

@[simp, grind =] lemma id_apply {T : ContinuousTNorm} (X : Type*) [ProbabilisticMetricSpace T X]
    (x : X) : NonExpansiveMap.id X x = x := rfl

lemma coe_id {T : ContinuousTNorm} (X : Type*) [ProbabilisticMetricSpace T X] :
    ⇑(NonExpansiveMap.id X) = _root_.id := rfl

@[simp, grind =] lemma comp_apply {T : ContinuousTNorm} {X Y Z : Type*}
    [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y] [ProbabilisticMetricSpace T Z]
    (g : NonExpansiveMap T Y Z) (f : NonExpansiveMap T X Y) (x : X) : g.comp f x = g (f x) := rfl

lemma coe_comp {T : ContinuousTNorm} {X Y Z : Type*}
    [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y] [ProbabilisticMetricSpace T Z]
    (g : NonExpansiveMap T Y Z) (f : NonExpansiveMap T X Y) : ⇑(g.comp f) = ⇑g ∘ ⇑f := rfl

@[simp] lemma comp_id {T : ContinuousTNorm} {X Y : Type*}
    [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]
    (f : NonExpansiveMap T X Y) : f.comp (NonExpansiveMap.id X) = f := ext fun _ ↦ rfl

@[simp] lemma id_comp {T : ContinuousTNorm} {X Y : Type*}
    [ProbabilisticMetricSpace T X] [ProbabilisticMetricSpace T Y]
    (f : NonExpansiveMap T X Y) : (NonExpansiveMap.id Y).comp f = f := ext fun _ ↦ rfl

@[simp] lemma comp_assoc {T : ContinuousTNorm} {W X Y Z : Type*}
    [ProbabilisticMetricSpace T W] [ProbabilisticMetricSpace T X]
    [ProbabilisticMetricSpace T Y] [ProbabilisticMetricSpace T Z]
    (h : NonExpansiveMap T Y Z) (g : NonExpansiveMap T X Y) (f : NonExpansiveMap T W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end NonExpansiveMap

/-- A probabilistic metric space satisfies `IsLimProbabilisticMetricSpace` if and only if for
all $x, y \in X$ and all $\lambda \in (0, 1]$, there exists finite $\gamma \in \mathbb{R}_{\ge 0}$
with $\alpha(x, y, \gamma) > 1 - \lambda$. -/
theorem isLim_iff_forall_exists {T : ContinuousTNorm} {X : Type*}
    [ProbabilisticMetricSpace T X] :
    IsLimProbabilisticMetricSpace T X ↔
      ∀ x y : X, ∀ l : Set.Ioc (0 : ℝ) 1,
        ∃ γ : ℝ≥0, unitInterval.symm ⟨l.val, l.property.1.le, l.property.2⟩ < distProb x y
            (γ : ℝ≥0∞) := by
  rw [isLimProbabilisticMetricSpace_iff]
  refine ⟨fun hlim x y l ↦ ?_, fun hex x y ↦ ?_⟩
  · let u : unitInterval := ⟨l.val, l.property.1.le, l.property.2⟩
    have hsymm_lt : (unitInterval.symm u : ℝ) < 1 := by rw [coe_symm_eq]; linarith [l.property.1]
    have hev : ∀ᶠ γ : ℝ≥0 in Filter.atTop,
        (unitInterval.symm u : ℝ) < (distProb x y (γ : ℝ≥0∞) : ℝ) :=
      (hlim x y) (isOpen_Ioi.mem_nhds hsymm_lt)
    rcases hev.exists with ⟨γ, hγ⟩; exact ⟨γ, Subtype.coe_lt_coe.mp hγ⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    let m : ℝ := min (ε / 2) 1
    have hm_pos : 0 < m := lt_min (half_pos hε) zero_lt_one
    have hm_le : m ≤ 1 := min_le_right _ _
    rcases hex x y ⟨m, hm_pos, hm_le⟩ with ⟨γ₀, hγ₀⟩
    refine ⟨γ₀, fun γ hγ ↦ ?_⟩
    have hlt_coe : 1 - m < (distProb x y (γ : ℝ≥0∞) : ℝ) := by
      have h1 : (unitInterval.symm ⟨m, hm_pos.le, hm_le⟩ : ℝ) <
          (distProb x y (γ₀ : ℝ≥0∞) : ℝ) := Subtype.coe_lt_coe.mpr hγ₀
      have h2 : (distProb x y (γ₀ : ℝ≥0∞) : ℝ) ≤ (distProb x y (γ : ℝ≥0∞) : ℝ) :=
        Subtype.coe_le_coe.mpr (distProb_mono x y (ENNReal.coe_le_coe.mpr hγ))
      rw [coe_symm_eq] at h1; exact h1.trans_le h2
    have hle_one : (distProb x y (γ : ℝ≥0∞) : ℝ) ≤ 1 := (distProb x y (γ : ℝ≥0∞)).property.2
    have hm_le_half : m ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith

end ProbabilisticMetricSpace

end ProbabilisticMetricSpaceSection

/-! ### Concrete Witnesses -/

section ConcreteWitnessesSection

open unitInterval

namespace ProbabilisticMetricSpace

private noncomputable def metricDistFun {X : Type*} [MetricSpace X] (x y : X)
    (t : ℝ≥0∞) : unitInterval := by classical exact if edist x y < t then 1 else 0

private lemma metricDistFun_mono {X : Type*} [MetricSpace X] (x y : X) :
    Monotone (metricDistFun x y) := by
  classical intro r s hrs; dsimp [metricDistFun]; split_ifs with hr hs hs
  exacts [le_rfl, absurd (lt_of_lt_of_le hr hrs) hs, nonneg', le_rfl]

private noncomputable def metricDistProb {X : Type*} [MetricSpace X] (x y : X) :
    DistanceDistribution :=
  DistanceDistribution.ofLeftContinuousOrder (metricDistFun x y) (metricDistFun_mono x y)
    (by classical simp [metricDistFun]) (by classical simp [metricDistFun, edist_lt_top])
    (by
      classical intro t _ c hc; dsimp [metricDistFun] at hc ⊢; split_ifs at hc with hed
      · have hed_lt_t : ((edist x y).toNNReal : ℝ) < (t : ℝ) :=
          NNReal.coe_lt_coe.mpr (ENNReal.toNNReal_lt_of_lt_coe hed)
        let s : ℝ≥0 := ((edist x y).toNNReal + t) / 2
        have hs_coe : (s : ℝ) = (((edist x y).toNNReal : ℝ) + (t : ℝ)) / 2 := rfl
        have hst : s < t := NNReal.coe_lt_coe.mp (by rw [hs_coe]; linarith)
        have hed_lt_s_nn : (edist x y).toNNReal < s :=
          NNReal.coe_lt_coe.mp (by rw [hs_coe]; linarith)
        have hed_lt_s : edist x y < (s : ℝ≥0∞) := by
          simpa [ENNReal.coe_toNNReal (edist_lt_top x y).ne] using
            ENNReal.coe_lt_coe.mpr hed_lt_s_nn
        refine ⟨s, hst, ?_⟩; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hed_lt_s hnot]; exact hc
      · exact absurd hc (not_lt_of_ge nonneg'))

/-- Every `MetricSpace X` induces a canonical `ProbabilisticMetricSpace T X` for any continuous
t-norm $T$, via $\alpha(x, y, t) = 1$ if $\mathrm{edist}(x, y) < t$ and $0$ otherwise. -/
@[instance_reducible]
noncomputable def ofMetricSpace (T : ContinuousTNorm) (X : Type*) [MetricSpace X] :
    ProbabilisticMetricSpace T X where
  distProb := metricDistProb
  distProb_self x := by
    classical refine DistanceDistribution.ext fun t ↦ ?_
    change metricDistFun x x t = DistanceDistribution.ε₀ t
    dsimp [metricDistFun]; rw [edist_self, DistanceDistribution.ε₀_apply]
    split_ifs with h₁ h₂ h₂
    exacts [absurd h₂ h₁.ne', rfl, rfl, absurd (bot_lt_iff_ne_bot.mpr h₂) h₁]
  distProb_symm x y := by
    classical refine DistanceDistribution.ext fun t ↦ ?_
    change metricDistFun x y t = metricDistFun y x t; simp [metricDistFun, edist_comm]
  eq_of_distProb_eq_ε₀ {x y} h := by
    classical by_contra hne
    have hval := congrFun (congrArg DFunLike.coe h) (edist x y)
    change metricDistFun x y (edist x y) = DistanceDistribution.ε₀ (edist x y) at hval
    rw [DistanceDistribution.ε₀_apply_of_pos (edist_pos.mpr hne)] at hval
    dsimp [metricDistFun] at hval
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl _)] at hval; exact zero_ne_one hval
  triangle x y z r s := by
    classical
    change T (metricDistFun y z r) (metricDistFun x y s) ≤ metricDistFun x z (r + s)
    dsimp [metricDistFun]; split_ifs with hyz hxy hxz
    · exact le_one'
    · exfalso; have hlt : edist x y + edist y z < s + r := ENNReal.add_lt_add hxy hyz
      rw [add_comm s r] at hlt; exact hxz (lt_of_le_of_lt (edist_triangle x y z) hlt)
    all_goals simp [T.zero_left, T.zero_right]

/-- Pointwise formula for the probabilistic distance induced by a `MetricSpace`. -/
lemma ofMetricSpace_distProb_apply (T : ContinuousTNorm) {X : Type*} [MetricSpace X]
    (x y : X) (t : ℝ≥0∞) [Decidable (edist x y < t)] :
    @distProb T X (ofMetricSpace T X) x y t = if edist x y < t then 1 else 0 := by
  classical change metricDistFun x y t = if edist x y < t then 1 else 0
  dsimp [metricDistFun]; split_ifs <;> rfl

/-- Every probabilistic metric space induced by a `MetricSpace` satisfies
`IsLimProbabilisticMetricSpace`. -/
theorem isLim_ofMetricSpace (T : ContinuousTNorm) (X : Type*) [MetricSpace X] :
    @IsLimProbabilisticMetricSpace T X (ofMetricSpace T X) := by
  intro x y; refine tendsto_const_nhds.congr' ?_
  have hlt : edist x y < ⊤ := edist_lt_top x y
  filter_upwards [Filter.eventually_ge_atTop ((edist x y).toNNReal + 1)] with γ hγ
  have hlt_γ : edist x y < (γ : ℝ≥0∞) := by
    simpa [ENNReal.coe_toNNReal hlt.ne] using
      ENNReal.coe_lt_coe.mpr (lt_of_lt_of_le (lt_add_one _) hγ)
  classical rw [ofMetricSpace_distProb_apply T x y (γ : ℝ≥0∞),
    ite_eq_left_iff.mpr fun hnot ↦ absurd hlt_γ hnot]; rfl

private noncomputable def cauchyFun (x y : ℝ) (t : ℝ≥0∞) : unitInterval := by
  classical exact if t = 0 then 0 else if t = ⊤ then 1
    else ⟨(t.toNNReal : ℝ) / ((t.toNNReal : ℝ) + |x - y|),
      div_nonneg t.toNNReal.coe_nonneg (add_nonneg t.toNNReal.coe_nonneg (abs_nonneg _)),
      div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg _))
        (add_nonneg t.toNNReal.coe_nonneg (abs_nonneg _))⟩

private lemma cauchyFun_zero (x y : ℝ) : cauchyFun x y 0 = 0 := by classical simp [cauchyFun]

private lemma cauchyFun_top (x y : ℝ) : cauchyFun x y ⊤ = 1 := by classical simp [cauchyFun]

private lemma cauchyFun_coe_pos {x y : ℝ} {t : ℝ≥0∞} (ht0 : t ≠ 0) (htop : t ≠ ⊤) :
    (cauchyFun x y t : ℝ) = (t.toNNReal : ℝ) / ((t.toNNReal : ℝ) + |x - y|) := by
  classical dsimp [cauchyFun]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0, ite_eq_right_iff.mpr fun h ↦ absurd h htop]

private lemma cauchyFun_mono (x y : ℝ) : Monotone (cauchyFun x y) := by
  intro r s hrs
  by_cases hr0 : r = 0
  · subst hr0; rw [cauchyFun_zero]; exact nonneg'
  · by_cases hs0 : s = 0
    · exfalso; exact hr0 (le_antisymm (hs0 ▸ hrs) bot_le)
    · by_cases hstop : s = ⊤
      · subst hstop; rw [cauchyFun_top]; exact le_one'
      · have hrtop : r ≠ ⊤ := fun h ↦ hstop (top_unique (h ▸ hrs))
        rw [← Subtype.coe_le_coe, cauchyFun_coe_pos hr0 hrtop, cauchyFun_coe_pos hs0 hstop]
        have hr_pos : (0 : ℝ) < (r.toNNReal : ℝ) :=
          NNReal.coe_pos.mpr (ENNReal.toNNReal_pos hr0 hrtop)
        have hs_pos : (0 : ℝ) < (s.toNNReal : ℝ) :=
          NNReal.coe_pos.mpr (ENNReal.toNNReal_pos hs0 hstop)
        have hrs' : (r.toNNReal : ℝ) ≤ (s.toNNReal : ℝ) :=
          NNReal.coe_le_coe.mpr (ENNReal.toNNReal_mono hstop hrs)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [abs_nonneg (x - y)]

private noncomputable def cauchyDistProb (x y : ℝ) : DistanceDistribution :=
  DistanceDistribution.ofLeftContinuousOrder (cauchyFun x y) (cauchyFun_mono x y)
    (cauchyFun_zero x y) (cauchyFun_top x y)
    (by
      intro t ht c hc
      have hc_lt : (c : ℝ) < (t : ℝ) / ((t : ℝ) + |x - y|) := by
        have hlt := Subtype.coe_lt_coe.mpr hc
        rwa [cauchyFun_coe_pos (ENNReal.coe_pos.mpr ht).ne' ENNReal.coe_ne_top,
          ENNReal.toNNReal_coe] at hlt
      have hden_pos : (0 : ℝ) < (t : ℝ) + |x - y| := by positivity
      have h1c_pos : 0 < 1 - (c : ℝ) := sub_pos.mpr (hc_lt.trans_le
        (div_le_one_of_le₀ (le_add_of_nonneg_right (abs_nonneg _)) hden_pos.le))
      have hmul : (c : ℝ) * ((t : ℝ) + |x - y|) < (t : ℝ) := (lt_div_iff₀ hden_pos).mp hc_lt
      have hbound : (c : ℝ) * |x - y| / (1 - (c : ℝ)) < (t : ℝ) := by
        rw [div_lt_iff₀ h1c_pos]; linarith
      have hbound_nn : 0 ≤ (c : ℝ) * |x - y| / (1 - (c : ℝ)) :=
        div_nonneg (mul_nonneg c.property.1 (abs_nonneg _)) h1c_pos.le
      let r₀ : ℝ := ((c : ℝ) * |x - y| / (1 - (c : ℝ)) + (t : ℝ)) / 2
      have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
      have hr₀_lt_t : r₀ < (t : ℝ) := by dsimp [r₀]; linarith
      let s : ℝ≥0 := ⟨r₀, hr₀_pos.le⟩
      have hs0 : (s : ℝ≥0∞) ≠ 0 :=
        (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (show (0 : ℝ) < (s : ℝ) from hr₀_pos))).ne'
      have hs_lt_coe : (c : ℝ) < (cauchyFun x y (s : ℝ≥0∞) : ℝ) := by
        rw [cauchyFun_coe_pos hs0 ENNReal.coe_ne_top, ENNReal.toNNReal_coe]
        change (c : ℝ) < r₀ / (r₀ + |x - y|); rw [lt_div_iff₀ (by positivity)]
        have hmul_s : (c : ℝ) * |x - y| < r₀ * (1 - (c : ℝ)) :=
          (div_lt_iff₀ h1c_pos).mp (by dsimp [r₀]; linarith)
        linarith
      exact ⟨s, NNReal.coe_lt_coe.mp (show (s : ℝ) < (t : ℝ) from hr₀_lt_t),
        Subtype.coe_lt_coe.mp hs_lt_coe⟩)

/-- The canonical non-0-1 probabilistic metric space on $\mathbb{R}$ with respect to the
product continuous t-norm $T_{\mathrm{P}}(a, b) = a \cdot b$, given by
$\alpha(x, y, t) = \frac{t}{t + |x - y|}$ for $0 < t < \infty$. -/
@[instance_reducible]
noncomputable def cauchyReal : ProbabilisticMetricSpace ContinuousTNorm.product ℝ where
  distProb := cauchyDistProb
  distProb_self x := by
    refine DistanceDistribution.ext fun t ↦ ?_
    change cauchyFun x x t = DistanceDistribution.ε₀ t; classical rw [DistanceDistribution.ε₀_apply]
    by_cases ht0 : t = 0
    · subst ht0; rw [cauchyFun_zero]; simp
    · by_cases htop : t = ⊤
      · subst htop; rw [cauchyFun_top]; symm
        rw [ite_eq_right_iff]; exact fun h ↦ absurd h ENNReal.top_ne_zero
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0, ← Subtype.coe_inj,
          cauchyFun_coe_pos ht0 htop]
        have ht_pos : (0 : ℝ) < (t.toNNReal : ℝ) :=
          NNReal.coe_pos.mpr (ENNReal.toNNReal_pos ht0 htop)
        simp [sub_self, div_self ht_pos.ne']
  distProb_symm x y := by
    refine DistanceDistribution.ext fun t ↦ ?_; change cauchyFun x y t = cauchyFun y x t
    by_cases ht0 : t = 0
    · subst ht0; rw [cauchyFun_zero, cauchyFun_zero]
    · by_cases htop : t = ⊤
      · subst htop; rw [cauchyFun_top, cauchyFun_top]
      · rw [← Subtype.coe_inj, cauchyFun_coe_pos ht0 htop, cauchyFun_coe_pos ht0 htop,
          abs_sub_comm]
  eq_of_distProb_eq_ε₀ {x y} h := by
    have hval := congrFun (congrArg DFunLike.coe h) 1
    change cauchyFun x y 1 = DistanceDistribution.ε₀ 1 at hval
    have h1 : (cauchyFun x y 1 : ℝ) = 1 := by
      simpa [DistanceDistribution.ε₀_apply_of_pos zero_lt_one] using congrArg Subtype.val hval
    rw [cauchyFun_coe_pos one_ne_zero ENNReal.one_ne_top] at h1
    simp only [ENNReal.toNNReal_one, NNReal.coe_one] at h1
    have heq : 1 + |x - y| = 1 := ((div_eq_one_iff_eq (by positivity)).mp h1).symm
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
  triangle x y z r s := by
    change ContinuousTNorm.product (cauchyFun y z r) (cauchyFun x y s) ≤ cauchyFun x z (r + s)
    by_cases hr0 : r = 0
    · subst hr0; rw [cauchyFun_zero, ContinuousTNorm.zero_left]; exact nonneg'
    · by_cases hs0 : s = 0
      · subst hs0; rw [cauchyFun_zero, ContinuousTNorm.zero_right]; exact nonneg'
      · by_cases hrtop : r = ⊤
        · subst hrtop; rw [top_add, cauchyFun_top]; exact le_one'
        · by_cases hstop : s = ⊤
          · subst hstop; rw [add_top, cauchyFun_top]; exact le_one'
          · have hrs0 : r + s ≠ 0 := by simp [hr0]
            have hrstop : r + s ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hrtop, hstop⟩
            rw [← Subtype.coe_le_coe, ContinuousTNorm.coe_product,
              cauchyFun_coe_pos hr0 hrtop, cauchyFun_coe_pos hs0 hstop,
              cauchyFun_coe_pos hrs0 hrstop, ENNReal.toNNReal_add hrtop hstop, NNReal.coe_add]
            let a : ℝ := (r.toNNReal : ℝ); let b : ℝ := (s.toNNReal : ℝ)
            let u : ℝ := |y - z|; let v : ℝ := |x - y|; let w : ℝ := |x - z|
            have ha : 0 < a := NNReal.coe_pos.mpr (ENNReal.toNNReal_pos hr0 hrtop)
            have hb : 0 < b := NNReal.coe_pos.mpr (ENNReal.toNNReal_pos hs0 hstop)
            have hu : 0 ≤ u := abs_nonneg _; have hv : 0 ≤ v := abs_nonneg _
            have hw : w ≤ v + u := abs_sub_le x y z
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by positivity) (by positivity))
              (by positivity)]
            have hcross : a * b * (a + b + (u + v)) ≤ (a + b) * ((a + u) * (b + v)) := by
              nlinarith [mul_nonneg (sq_nonneg a) hv, mul_nonneg (sq_nonneg b) hu,
                mul_nonneg (add_pos ha hb).le (mul_nonneg hu hv)]
            exact (show a * b * (a + b + w) ≤ a * b * (a + b + (u + v)) by
              nlinarith [mul_pos ha hb]).trans hcross

lemma cauchyReal_distProb_zero (x y : ℝ) :
    @distProb ContinuousTNorm.product ℝ cauchyReal x y 0 = 0 :=
  (@distProb ContinuousTNorm.product ℝ cauchyReal x y).map_zero

lemma cauchyReal_distProb_top (x y : ℝ) :
    @distProb ContinuousTNorm.product ℝ cauchyReal x y ⊤ = 1 :=
  (@distProb ContinuousTNorm.product ℝ cauchyReal x y).map_top

lemma cauchyReal_distProb_coe (x y : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    (@distProb ContinuousTNorm.product ℝ cauchyReal x y (t : ℝ≥0∞) : ℝ) =
      (t : ℝ) / ((t : ℝ) + |x - y|) := by
  change (cauchyFun x y (t : ℝ≥0∞) : ℝ) = _
  rw [cauchyFun_coe_pos (ENNReal.coe_pos.mpr ht).ne' ENNReal.coe_ne_top, ENNReal.toNNReal_coe]

/-- Explicit non-0-1 value of `cauchyReal` at $(0, 1, 1)$, equal to $1/2$. -/
theorem cauchyReal_distProb_zero_one_one :
    (@distProb ContinuousTNorm.product ℝ cauchyReal (0 : ℝ) 1 1 : ℝ) = 1 / 2 := by
  simpa [ENNReal.coe_one, NNReal.coe_one] using
    (cauchyReal_distProb_coe (0 : ℝ) 1 (t := 1) zero_lt_one).trans (by norm_num)

/-- The Cauchy probabilistic metric space `cauchyReal` satisfies `IsLimProbabilisticMetricSpace`. -/
theorem isLim_cauchyReal :
    @IsLimProbabilisticMetricSpace ContinuousTNorm.product ℝ cauchyReal := by
  intro x y; rw [Metric.tendsto_atTop]; intro ε hε
  let γ₀ : ℝ≥0 := ⟨|x - y| / ε + 1, add_nonneg (div_nonneg (abs_nonneg _) hε.le) zero_le_one⟩
  have hγ₀_coe : (γ₀ : ℝ) = |x - y| / ε + 1 := rfl
  refine ⟨γ₀, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ :=
    NNReal.coe_pos.mp ((by rw [hγ₀_coe]; positivity : (0 : ℝ) < (γ₀ : ℝ)).trans_le
      (NNReal.coe_le_coe.mpr hγ))
  rw [cauchyReal_distProb_coe x y hγ_pos, Real.dist_eq]
  have hden : 0 < (γ : ℝ) + |x - y| := by positivity
  have hdiff : (γ : ℝ) / ((γ : ℝ) + |x - y|) - 1 = -(|x - y| / ((γ : ℝ) + |x - y|)) := by
    field_simp [hden.ne']; ring
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (abs_nonneg _) hden.le)]
  have hle : |x - y| / ((γ : ℝ) + |x - y|) ≤ |x - y| / (γ : ℝ) := by
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with habs0 | habs_pos
    · simp [← habs0]
    · exact div_le_div_of_nonneg_left habs_pos.le (NNReal.coe_pos.mpr hγ_pos)
        (le_add_of_nonneg_right (abs_nonneg _))
  have hlt : |x - y| / (γ : ℝ) < ε := by
    have hmul := (div_lt_iff₀ hε).mp
      ((lt_add_one (|x - y| / ε)).trans_le (hγ₀_coe ▸ NNReal.coe_le_coe.mpr hγ))
    exact (div_lt_iff₀ (NNReal.coe_pos.mpr hγ_pos)).mpr (mul_comm (γ : ℝ) ε ▸ hmul)
  exact hle.trans_lt hlt

private noncomputable def infOnlyDist : DistanceDistribution where
  toFun t := by classical exact if t = ⊤ then 1 else 0
  monotone' s t hst := by
    classical dsimp only; split_ifs with hs ht ht
    exacts [le_rfl, absurd (top_unique (hs ▸ hst)) ht, nonneg', le_rfl]
  map_zero' := by classical simp
  map_top' := by classical simp
  leftContinuous' t _ := by
    classical
    refine (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : ℝ≥0∞ ↦ (0 : unitInterval)) _ _).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      split_ifs with h
      exacts [absurd h (lt_trans hx ENNReal.coe_lt_top).ne, rfl]
    · split_ifs with h
      exacts [absurd h ENNReal.coe_ne_top, rfl]

private lemma infOnlyDist_of_ne_top {r : ℝ≥0∞} (hr : r ≠ ⊤) : infOnlyDist r = 0 := by
  classical change (if r = ⊤ then (1 : unitInterval) else 0) = 0
  rw [ite_eq_right_iff]; exact fun h ↦ absurd h hr

/-- A discrete-at-infinity probabilistic metric space on `Bool` (for any continuous t-norm $T$)
whose off-diagonal distribution takes value $0$ on all finite $t < \infty$ and $1$ at $\infty$. -/
@[instance_reducible]
noncomputable def discreteInf (T : ContinuousTNorm) : ProbabilisticMetricSpace T Bool where
  distProb x y := by classical exact if x = y then DistanceDistribution.ε₀ else infOnlyDist
  distProb_self x := by classical simp
  distProb_symm x y := by
    classical by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h,
        ite_eq_right_iff.mpr fun heq ↦ absurd heq (Ne.symm h)]
  eq_of_distProb_eq_ε₀ {x y} h := by
    classical by_contra hne; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne] at h
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    rw [infOnlyDist_of_ne_top ENNReal.one_ne_top,
      DistanceDistribution.ε₀_apply_of_pos zero_lt_one] at h1; exact zero_ne_one h1
  triangle x y z r s := by
    classical by_cases hxz : x = z
    · subst hxz; by_cases hrs0 : r + s = 0
      · rcases add_eq_zero.mp hrs0 with ⟨rfl, rfl⟩; simp
      · simp only [ite_true, DistanceDistribution.ε₀_apply_of_pos (pos_iff_ne_zero.mpr hrs0)]
        exact le_one'
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hxz]
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hxz]
        by_cases hrtop : r = ⊤
        · subst hrtop; simp only [DistanceDistribution.map_top, ContinuousTNorm.one_left, top_add]
          exact le_one'
        · rw [infOnlyDist_of_ne_top hrtop, T.zero_left]; exact nonneg'
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hxy]
        by_cases hstop : s = ⊤
        · subst hstop; simp only [DistanceDistribution.map_top, ContinuousTNorm.one_right, add_top]
          exact le_one'
        · rw [infOnlyDist_of_ne_top hstop, T.zero_right]; exact nonneg'

/-- The discrete-at-infinity probabilistic metric space `discreteInf T` on `Bool` does not
satisfy `IsLimProbabilisticMetricSpace`, showing that `ProbMetLimCat` is a proper full
subcategory of `ProbMetCat`. -/
theorem not_isLim_discreteInf (T : ContinuousTNorm) :
    ¬ @IsLimProbabilisticMetricSpace T Bool (discreteInf T) := by
  intro hlim
  have hconst : (fun γ : ℝ≥0 ↦
      (@distProb T Bool (discreteInf T) false true (γ : ℝ≥0∞) : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext γ; classical
    change ((if (false : Bool) = true then DistanceDistribution.ε₀ (γ : ℝ≥0∞)
      else infOnlyDist (γ : ℝ≥0∞)) : ℝ) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true,
      infOnlyDist_of_ne_top ENNReal.coe_ne_top]; rfl
  have h01 := hlim false true; rw [hconst] at h01
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h01)

end ProbabilisticMetricSpace

/-- `DistanceDistribution` is nontrivial, witnessed by $\varepsilon_0$ and `cauchyReal` at
$(0, 1)$. -/
instance DistanceDistribution.instNontrivial : Nontrivial DistanceDistribution := by
  refine ⟨DistanceDistribution.ε₀,
    @ProbabilisticMetricSpace.distProb ContinuousTNorm.product ℝ
      ProbabilisticMetricSpace.cauchyReal 0 1,
    fun h ↦ ?_⟩
  have h1 := congrArg (fun φ : DistanceDistribution ↦ (φ 1 : ℝ)) h
  rw [DistanceDistribution.ε₀_apply_of_pos zero_lt_one,
    ProbabilisticMetricSpace.cauchyReal_distProb_zero_one_one] at h1
  norm_num at h1

end ConcreteWitnessesSection

end PaperLib

end
