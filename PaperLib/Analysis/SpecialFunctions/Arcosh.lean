module

public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Inverse Hyperbolic Cosine: Order Isomorphism, Calculus, and Reciprocal Identities

Building on `Mathlib.Analysis.SpecialFunctions.Arcosh`, which defines the principal inverse
hyperbolic cosine `Real.arcosh` on $[1, \infty)$ by
$$\mathrm{arcosh}(x) = \log\bigl(x + \sqrt{x^2 - 1}\bigr)$$
together with `Real.exp_arcosh`, `Real.cosh_arcosh`, `Real.sinh_arcosh`, `Real.tanh_arcosh`,
`Real.arcosh_nonneg`, `Real.arcosh_eq_zero_iff`, `Real.arcosh_injOn`, `Real.continuousOn_arcosh`,
`Real.hasStrictDerivAt_arcosh`, `Real.hasDerivAt_arcosh`, `Real.differentiableAt_arcosh`, and
`Real.contDiffAt_arcosh`, this module develops the complementary algebraic, order-topological,
chain-rule, and reciprocal $(0, 1)$ API for `Real.arcosh`.

## Main declarations

* `Real.arcosh_def`, `Real.arcosh_one`, `Real.one_le_add_sqrt_sq_sub_one`,
  `Real.add_sqrt_sq_sub_one_pos`, `Real.exp_neg_arcosh`, `Real.arcosh_cosh_of_nonneg`,
  `Real.arcosh_cosh_eq_abs`: definitional unfolding, logarithmic-argument positivity bounds,
  negative exponential formula, and global composition identity $\mathrm{arcosh}(\cosh x) = |x|$.
* `Real.arcosh_pos_iff`, `Real.strictMonoOn_cosh_Ici`, `Real.strictMonoOn_arcosh_Ici`,
  `Real.arcosh_le_arcosh_iff`, `Real.arcosh_lt_arcosh_iff`: strict positivity characterization and
  strict monotonicity / order-preservation equivalences on $[0, \infty)$ and $[1, \infty)$.
* `Real.coshOrderIso`, `Real.coshOrderIso_apply`, `Real.coshOrderIso_symm_apply`,
  `Real.coshHomeomorphIci`, `Real.coshHomeomorphIci_apply`, `Real.coshHomeomorphIci_symm_apply`:
  bundled order isomorphism and homeomorphism between $[0, \infty)$ and $[1, \infty)$.
* `Real.continuousAt_arcosh`, `Real.tendsto_arcosh_atTop`, `Real.tendsto_arcosh_nhdsWithin_one`,
  `Real.deriv_arcosh`, `HasDerivAt.arcosh`: interior continuity, asymptotic and right-endpoint
  limits, `deriv` evaluation on $(1, \infty)$, and `HasDerivAt` chain rule.
* `Real.one_lt_inv_of_mem_Ioo`, `Real.cosh_arcosh_inv`, `Real.sinh_arcosh_inv`,
  `Real.hasDerivAt_arcosh_inv`: reciprocal parametrization and differentiation of
  $t \mapsto \mathrm{arcosh}(t^{-1})$ on $(0, 1)$.
* `Real.arcosh_two_eq`, `Real.arcosh_two_pos`, `Real.arcosh_eval_zero`: concrete evaluation at
  $x = 2$ and totalized off-domain evaluation at $x = 0$.

## References

* Barkat A. Bhayo, Vladimir Božin, David Kalaj, Matti Vuorinen, *Norm inequalities for vector
  functions*, arXiv:1008.4254 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Definitional unfolding and algebraic / exponential identities -/

/-- Definitional unfolding of `Real.arcosh` as `log (x + √(x ^ 2 - 1))`. -/
theorem arcosh_def (x : ℝ) : arcosh x = Real.log (x + √(x ^ 2 - 1)) :=
  rfl

/-- At the left endpoint `x = 1`, `arcosh 1 = 0`. -/
@[grind =]
theorem arcosh_one : arcosh 1 = 0 :=
  arcosh_zero

/-- For `1 ≤ x`, the logarithmic argument `x + √(x ^ 2 - 1)` is at least `1`. -/
theorem one_le_add_sqrt_sq_sub_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x + √(x ^ 2 - 1) :=
  le_add_of_le_of_nonneg hx (sqrt_nonneg _)

/-- For `1 ≤ x`, the logarithmic argument `x + √(x ^ 2 - 1)` is strictly positive. -/
theorem add_sqrt_sq_sub_one_pos {x : ℝ} (hx : 1 ≤ x) : 0 < x + √(x ^ 2 - 1) :=
  zero_lt_one.trans_le (one_le_add_sqrt_sq_sub_one hx)

/-- Negative exponential identity `exp (-arcosh x) = x - √(x ^ 2 - 1)` on `[1, ∞)`. -/
theorem exp_neg_arcosh {x : ℝ} (hx : 1 ≤ x) : Real.exp (-arcosh x) = x - √(x ^ 2 - 1) := by
  rw [exp_neg, exp_arcosh hx]
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    (x + √(x ^ 2 - 1)) * (x - √(x ^ 2 - 1))
      = x ^ 2 - √(x ^ 2 - 1) ^ 2 := by ring
    _ = x ^ 2 - (x ^ 2 - 1) := by rw [sq_sqrt (by nlinarith)]
    _ = 1 := by ring

/-- Left-inverse identity `arcosh (cosh x) = x` on `[0, ∞)`. -/
@[grind =]
theorem arcosh_cosh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : arcosh (Real.cosh x) = x :=
  arcosh_cosh hx

/-- Unconditional composition identity `arcosh (cosh x) = |x|` for all `x : ℝ`. -/
@[simp, grind =]
theorem arcosh_cosh_eq_abs (x : ℝ) : arcosh (Real.cosh x) = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, arcosh_cosh hx]
  · rw [abs_of_nonpos hx, ← cosh_neg, arcosh_cosh (neg_nonneg.mpr hx)]

/-! ### Sign, order, topology, and bundled equivalences -/

/-- On `[1, ∞)`, `arcosh x` is strictly positive if and only if `1 < x`. -/
theorem arcosh_pos_iff {x : ℝ} (hx : 1 ≤ x) : 0 < arcosh x ↔ 1 < x :=
  ⟨fun h ↦ hx.lt_of_ne' ((arcosh_eq_zero_iff hx).not.mp h.ne'), arcosh_pos⟩

/-- `Real.cosh` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cosh_Ici : StrictMonoOn Real.cosh (Set.Ici 0) :=
  fun x hx y hy hxy ↦
    (arcosh_lt_arcosh (cosh_pos x) (cosh_pos y)).mp (by rwa [arcosh_cosh hx, arcosh_cosh hy])

/-- `Real.arcosh` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_arcosh_Ici : StrictMonoOn arcosh (Set.Ici 1) :=
  strictMonoOn_arcosh.mono fun _ hx ↦ zero_lt_one.trans_le hx

/-- Order-preservation equivalence `arcosh x ≤ arcosh y ↔ x ≤ y` on `[1, ∞)`. -/
theorem arcosh_le_arcosh_iff {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    arcosh x ≤ arcosh y ↔ x ≤ y :=
  strictMonoOn_arcosh_Ici.le_iff_le hx hy

/-- Strict order-preservation equivalence `arcosh x < arcosh y ↔ x < y` on `[1, ∞)`. -/
theorem arcosh_lt_arcosh_iff {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    arcosh x < arcosh y ↔ x < y :=
  strictMonoOn_arcosh_Ici.lt_iff_lt hx hy

/-- `Real.cosh` restricted to `[0, ∞)` as an order isomorphism onto `[1, ∞)` with inverse
`Real.arcosh`. -/
noncomputable def coshOrderIso : Set.Ici (0 : ℝ) ≃o Set.Ici (1 : ℝ) where
  toFun x := ⟨Real.cosh x, mem_Ici.mpr (one_le_cosh x)⟩
  invFun y := ⟨arcosh y, mem_Ici.mpr (arcosh_nonneg (mem_Ici.mp y.property))⟩
  left_inv x := Subtype.ext (arcosh_cosh (mem_Ici.mp x.property))
  right_inv y := Subtype.ext (cosh_arcosh (mem_Ici.mp y.property))
  map_rel_iff' {x y} := strictMonoOn_cosh_Ici.le_iff_le x.property y.property

/-- Forward coercion evaluation of `Real.coshOrderIso`. -/
@[simp, grind =]
theorem coshOrderIso_apply (x : Set.Ici (0 : ℝ)) : (coshOrderIso x : ℝ) = Real.cosh x :=
  rfl

/-- Inverse coercion evaluation of `Real.coshOrderIso` in terms of `Real.arcosh`. -/
@[simp, grind =]
theorem coshOrderIso_symm_apply (y : Set.Ici (1 : ℝ)) : (coshOrderIso.symm y : ℝ) = arcosh y :=
  rfl

/-- `Real.cosh` restricted to `[0, ∞)` as a homeomorphism onto `[1, ∞)` with inverse
`Real.arcosh`. -/
noncomputable def coshHomeomorphIci : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (1 : ℝ) :=
  coshOrderIso.toHomeomorph

/-- Forward coercion evaluation of `Real.coshHomeomorphIci`. -/
@[simp, grind =]
theorem coshHomeomorphIci_apply (x : Set.Ici (0 : ℝ)) :
    (coshHomeomorphIci x : ℝ) = Real.cosh x :=
  rfl

/-- Inverse coercion evaluation of `Real.coshHomeomorphIci` in terms of `Real.arcosh`. -/
@[simp, grind =]
theorem coshHomeomorphIci_symm_apply (y : Set.Ici (1 : ℝ)) :
    (coshHomeomorphIci.symm y : ℝ) = arcosh y :=
  rfl

/-- At every interior point `1 < x`, `Real.arcosh` is continuous. -/
theorem continuousAt_arcosh {x : ℝ} (hx : 1 < x) : ContinuousAt arcosh x :=
  continuousOn_arcosh.continuousAt (Ici_mem_nhds hx)

/-- `Real.arcosh x` tends to `+∞` as `x → +∞`. -/
theorem tendsto_arcosh_atTop : Filter.Tendsto arcosh Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact log_le_log (zero_lt_one.trans_le hx) (le_add_of_nonneg_right (sqrt_nonneg _))

/-- Right-hand endpoint limit `arcosh x → 0` as `x → 1` within `[1, ∞)`. -/
theorem tendsto_arcosh_nhdsWithin_one : Filter.Tendsto arcosh (𝓝[≥] 1) (𝓝 0) := by
  simpa [arcosh_one] using (continuousOn_arcosh 1 self_mem_Ici).tendsto

/-! ### Calculus on `(1, ∞)` -/

/-- For `1 < x`, `deriv arcosh x = (√(x ^ 2 - 1))⁻¹`. -/
theorem deriv_arcosh {x : ℝ} (hx : 1 < x) : deriv arcosh x = (√(x ^ 2 - 1))⁻¹ :=
  (hasDerivAt_arcosh hx).deriv

/-- Chain rule for `Real.arcosh` composed with a real-valued function taking values in `(1, ∞)`. -/
theorem _root_.HasDerivAt.arcosh {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : 1 < f x) :
    HasDerivAt (fun y ↦ Real.arcosh (f y)) ((√(f x ^ 2 - 1))⁻¹ * f') x :=
  (Real.hasDerivAt_arcosh hx).comp x hf

/-! ### Reciprocal `(0, 1)` identities -/

/-- For `r ∈ (0, 1)`, its reciprocal satisfies `1 < r⁻¹`. -/
theorem one_lt_inv_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : 1 < r⁻¹ :=
  (one_lt_inv₀ hr.1).mpr hr.2

/-- For `r ∈ (0, 1)`, `cosh (arcosh r⁻¹) = r⁻¹`. -/
theorem cosh_arcosh_inv {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : Real.cosh (arcosh r⁻¹) = r⁻¹ :=
  cosh_arcosh (one_lt_inv_of_mem_Ioo hr).le

/-- For `r ∈ (0, 1)`, `sinh (arcosh r⁻¹) = √(1 - r ^ 2) / r`. -/
theorem sinh_arcosh_inv {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Real.sinh (arcosh r⁻¹) = √(1 - r ^ 2) / r := by
  have hr0 : 0 < r := hr.1
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rw [sinh_arcosh (one_lt_inv_of_mem_Ioo hr).le]
  have hsq : (r⁻¹) ^ 2 - 1 = (1 - r ^ 2) / r ^ 2 := by
    field_simp [hr0.ne']
  rw [hsq, sqrt_div h1r, sqrt_sq hr0.le]

/-- For `r ∈ (0, 1)`, the function `t ↦ arcosh t⁻¹` has derivative `-(r * √(1 - r ^ 2))⁻¹`
at `r`. -/
theorem hasDerivAt_arcosh_inv {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ arcosh t⁻¹) (-(r * √(1 - r ^ 2))⁻¹) r := by
  have hr0 : 0 < r := hr.1
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsqrt : 0 < √(1 - r ^ 2) := sqrt_pos.mpr h1r
  have hcomp := (hasDerivAt_inv hr0.ne').arcosh (one_lt_inv_of_mem_Ioo hr)
  refine hcomp.congr_deriv ?_
  rw [← sinh_arcosh (one_lt_inv_of_mem_Ioo hr).le, sinh_arcosh_inv hr]
  field_simp [hr0.ne', hsqrt.ne']

/-! ### Benchmark checks -/

/-- Closed-form evaluation `arcosh 2 = log (2 + √3)`. -/
theorem arcosh_two_eq : arcosh 2 = Real.log (2 + √3) := by
  rw [arcosh_def]
  norm_num

/-- Positivity witness `0 < arcosh 2`. -/
theorem arcosh_two_pos : 0 < arcosh 2 :=
  arcosh_pos one_lt_two

/-- Totalized off-domain evaluation `arcosh 0 = 0` (from `√(-1) = 0` and `log 0 = 0`), contrasting
with the domain `[1, ∞)` where `arcosh x = 0 ↔ x = 1`. -/
theorem arcosh_eval_zero : arcosh 0 = 0 := by
  rw [arcosh_def]
  norm_num [sqrt_eq_zero_of_nonpos]

end Real
