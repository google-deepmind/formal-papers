module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lower Branch of the Lambert $W$ Function, Convexity, and Antiderivatives

This module defines the lower real branch `Real.lambertWm1` ($W_{-1}$) of the Lambert $W$ function
as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$, and establishes its
branch range, functional equations, special values at $-e^{-1}$ and $-2 e^{-2}$, strict
antitonicity, continuity, divergence to $-\infty$ as $x \to 0^-$, strict first derivatives, second
derivatives, strict convexity on $[-e^{-1}, -2 e^{-2}]$ and strict concavity on $[-2 e^{-2}, 0)$,
strict concavity of the principal branch `Real.lambertW` ($W_0$), and closed-form antiderivatives
for both `Real.lambertWm1` and `Real.lambertW`.

## Main declarations

* `Real.lambertWm1`, `Real.lambertWm1_def`: lower branch $W_{-1}$ defined via `Function.invFunOn`
  of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Real.lambertWm1_le_neg_one`, `Real.lambertWm1_lt_neg_one`, `Real.lambertWm1_ne_zero`,
  `Real.lambertWm1_add_one_lt_zero`, `Real.lambertWm1_mul_exp`, `Real.exp_lambertWm1`,
  `Real.lambertWm1_mul_exp_self`, `Real.lambertWm1_eq_iff`, `Real.lambertWm1_neg_exp_neg_one`,
  `Real.lambertWm1_neg_two_mul_exp_neg_two`: branch range, inverse laws, exponential quotient, and
  special values at $-e^{-1}$ and $-2 e^{-2}$.
* `Real.lambertWm1_strictAntiOn`, `Real.lambertWm1_antiOn`, `Real.lambertWm1_le_iff`,
  `Real.le_lambertWm1_iff`, `Real.continuousOn_lambertWm1`, `Real.continuousAt_lambertWm1`,
  `Real.tendsto_lambertWm1_nhdsLT_zero`: strict antitonicity, order equivalences, continuity, and
  left-hand divergence to $-\infty$ at $0$.
* `Real.hasStrictDerivAt_lambertWm1`, `Real.hasDerivAt_lambertWm1`,
  `Real.hasDerivAt_lambertWm1_div`, `Real.differentiableOn_lambertWm1`, `Real.deriv_lambertWm1`:
  strict differentiability and first-derivative formulas on $(-e^{-1}, 0)$.
* `Real.hasDerivAt_deriv_lambertWm1`, `Real.hasDerivAt_deriv_lambertW`,
  `Real.strictConvexOn_lambertWm1_Icc`, `Real.strictConvexOn_lambertWm1`,
  `Real.strictConcaveOn_lambertWm1_Ico`, `Real.strictConcaveOn_lambertWm1`,
  `Real.strictConcaveOn_lambertW`, `Real.strictConcaveOn_lambertW_Ioi_of_le`,
  `Real.strictConcaveOn_lambertW_Ioi`, `Real.strictConcaveOn_lambertW_Ici_zero`: second
  derivatives and strict convexity/concavity of $W_{-1}$ and $W_0$.
* `Real.hasDerivAt_mul_lambertWm1_sub_one_add_inv`,
  `Real.hasDerivAt_mul_lambertW_sub_one_add_inv`: closed-form antiderivatives
  $t \bigl(W(t) - 1 + 1 / W(t)\bigr)$ of $W_{-1}$ and $W_0$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private properties of `w ↦ w * exp w` on `(-∞, -1]` -/

private lemma hasStrictDerivAt_mul_exp (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((w + 1) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictAntiOn_mul_exp : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) continuous_mul_exp.continuousOn fun w hw ↦ ?_
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma mapsTo_mul_exp_Iic :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  refine ⟨?_, mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)⟩
  have hle : (-1 : ℝ) * exp (-1) ≤ w * exp w :=
    strictAntiOn_mul_exp.antitoneOn hw self_mem_Iic hw
  simpa using hle

private lemma surjOn_mul_exp_Iic :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  rintro x ⟨hx1, hx2⟩
  set u : ℝ := max 1 (4 / (-x))
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu2 : 4 / (-x) ≤ u := le_max_right _ _
  have hx_pos : 0 < -x := neg_pos.mpr hx2
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hexp_sq : u ^ 2 / 4 ≤ exp u := by
    have hhalf : u / 2 + 1 ≤ exp (u / 2) := add_one_le_exp (u / 2)
    calc u ^ 2 / 4 ≤ (u / 2 + 1) ^ 2 := by nlinarith
      _ ≤ exp (u / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
      _ = exp (u / 2 + u / 2) := by rw [sq, exp_add]
      _ = exp u := by rw [add_halves]
  have hu_le_mul : u ≤ (-x) * exp u := by
    have h4 : 4 ≤ u * (-x) := (div_le_iff₀ hx_pos).mp hu2
    calc u = 4 * (u / 4) := by ring
      _ ≤ (u * (-x)) * (u / 4) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (-x) * (u ^ 2 / 4) := by ring
      _ ≤ (-x) * exp u := mul_le_mul_of_nonneg_left hexp_sq hx_pos.le
  have hfu : x ≤ (-u) * exp (-u) := by
    have hmul : u * exp (-u) ≤ -x := by
      calc u * exp (-u) ≤ ((-x) * exp u) * exp (-u) :=
            mul_le_mul_of_nonneg_right hu_le_mul (exp_pos (-u)).le
        _ = (-x) * (exp u * exp (-u)) := by ring
        _ = -x := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
    linarith
  obtain ⟨w, hwIcc, hw⟩ := intermediate_value_Icc' (show -u ≤ -1 by linarith)
    continuous_mul_exp.continuousOn ⟨by simpa using hx1, hfu⟩
  exact ⟨w, hwIcc.2, hw⟩

private lemma neg_exp_neg_one_lt_zero : -exp (-1) < 0 :=
  neg_lt_zero.mpr (exp_pos (-1))

private lemma neg_exp_neg_one_lt_neg_two_mul_exp_neg_two : -exp (-1) < -2 * exp (-2) := by
  have h := strictAntiOn_mul_exp (show (-2 : ℝ) ∈ Iic (-1) by norm_num) self_mem_Iic
    (by norm_num : (-2 : ℝ) < -1)
  simpa using h

private lemma neg_two_mul_exp_neg_two_lt_zero : -2 * exp (-2) < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) (exp_pos (-2))

/-! ### Definition, branch range, inverse laws, and special values -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
def lambertWm1 (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `Real.lambertWm1`. -/
theorem lambertWm1_def (x : ℝ) :
    lambertWm1 x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWm1_le_neg_one {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWm1 x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_Iic hx)

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWm1_mul_exp {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    lambertWm1 x * exp (lambertWm1 x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_Iic hx)

/-- Strict branch bound on the open interval $(-e^{-1}, 0)$: $W_{-1}(x) < -1$. -/
theorem lambertWm1_lt_neg_one {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) : lambertWm1 x < -1 := by
  refine (lambertWm1_le_neg_one (Ioo_subset_Ico_self hx)).lt_of_ne fun h ↦ hx.1.ne' ?_
  have hmul := lambertWm1_mul_exp (Ioo_subset_Ico_self hx)
  rw [h] at hmul
  linarith

/-- Nonvanishing of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: $W_{-1}(x) \ne 0$. -/
theorem lambertWm1_ne_zero {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) : lambertWm1 x ≠ 0 := by
  linarith [lambertWm1_le_neg_one hx]

/-- Strict negativity of $1 + W_{-1}(x)$ on $(-e^{-1}, 0)$. -/
theorem lambertWm1_add_one_lt_zero {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    1 + lambertWm1 x < 0 := by
  linarith [lambertWm1_lt_neg_one hx]

/-- Exponential quotient identity for $W_{-1}$: for every $x \in [-e^{-1}, 0)$,
$e^{W_{-1}(x)} = x / W_{-1}(x)$. -/
theorem exp_lambertWm1 {x : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) :
    exp (lambertWm1 x) = x / lambertWm1 x :=
  eq_div_of_mul_eq (lambertWm1_ne_zero hx) (by rw [mul_comm]; exact lambertWm1_mul_exp hx)

/-- Left-inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWm1_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWm1 (w * exp w) = w := by
  have hx : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  exact strictAntiOn_mul_exp.injOn (lambertWm1_le_neg_one hx) hw (lambertWm1_mul_exp hx)

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWm1_eq_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWm1 x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWm1_mul_exp hx
  · rintro rfl
    exact lambertWm1_mul_exp_self hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWm1_neg_exp_neg_one : lambertWm1 (-exp (-1)) = -1 := by
  simpa using lambertWm1_mul_exp_self (w := -1) le_rfl

/-- Inflection-point value of the lower Lambert $W$ branch: $W_{-1}(-2 e^{-2}) = -2$. -/
theorem lambertWm1_neg_two_mul_exp_neg_two : lambertWm1 (-2 * exp (-2)) = -2 :=
  lambertWm1_mul_exp_self (w := -2) (by norm_num)

/-! ### Antitonicity, order characterizations, continuity, and left-hand limit at `0` -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWm1_strictAntiOn : StrictAntiOn lambertWm1 (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hanti : lambertWm1 y * exp (lambertWm1 y) ≤ lambertWm1 x * exp (lambertWm1 x) :=
    strictAntiOn_mul_exp.antitoneOn (lambertWm1_le_neg_one hx) (lambertWm1_le_neg_one hy) hle
  rw [lambertWm1_mul_exp hx, lambertWm1_mul_exp hy] at hanti
  linarith

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWm1_antiOn : AntitoneOn lambertWm1 (Ico (-exp (-1)) 0) :=
  lambertWm1_strictAntiOn.antitoneOn

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $W_{-1}(x) \le w$ if and only
if $w e^w \le x$. -/
theorem lambertWm1_le_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    lambertWm1 x ≤ w ↔ w * exp w ≤ x := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWm1 x * exp (lambertWm1 x) :=
          strictAntiOn_mul_exp.antitoneOn (lambertWm1_le_neg_one hx) hw h
      _ = x := lambertWm1_mul_exp hx
  · intro h
    calc lambertWm1 x ≤ lambertWm1 (w * exp w) := lambertWm1_antiOn hxw hx h
      _ = w := lambertWm1_mul_exp_self hw

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$, $w \le W_{-1}(x)$ if and only
if $x \le w e^w$. -/
theorem le_lambertWm1_iff {x w : ℝ} (hx : x ∈ Ico (-exp (-1)) 0) (hw : w ≤ -1) :
    w ≤ lambertWm1 x ↔ x ≤ w * exp w := by
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  constructor
  · intro h
    calc x = lambertWm1 x * exp (lambertWm1 x) := (lambertWm1_mul_exp hx).symm
      _ ≤ w * exp w := strictAntiOn_mul_exp.antitoneOn hw (lambertWm1_le_neg_one hx) h
  · intro h
    calc w = lambertWm1 (w * exp w) := (lambertWm1_mul_exp_self hw).symm
      _ ≤ lambertWm1 x := lambertWm1_antiOn hx hxw h

private lemma image_neg_lambertWm1 :
    (fun x : ℝ ↦ -lambertWm1 x) '' Ico (-exp (-1)) 0 = Ici 1 := by
  ext u
  simp only [mem_image, mem_Ici]
  constructor
  · rintro ⟨x, hx, rfl⟩
    linarith [lambertWm1_le_neg_one hx]
  · intro hu
    have hw : -u ≤ -1 := by linarith
    refine ⟨(-u) * exp (-u), mapsTo_mul_exp_Iic hw, ?_⟩
    rw [lambertWm1_mul_exp_self hw, neg_neg]

/-- The lower Lambert $W$ branch is continuous on $[-e^{-1}, 0)$. -/
theorem continuousOn_lambertWm1 : ContinuousOn lambertWm1 (Ico (-exp (-1)) 0) := by
  have hg_mono : StrictMonoOn (fun y : ℝ ↦ -lambertWm1 y) (Ico (-exp (-1)) 0) :=
    lambertWm1_strictAntiOn.neg
  have hg_cont : ContinuousOn (fun y : ℝ ↦ -lambertWm1 y) (Ico (-exp (-1)) 0) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · have hc : ContinuousWithinAt (fun y : ℝ ↦ -lambertWm1 y) (Ici (-exp (-1))) (-exp (-1)) := by
        refine hg_mono.continuousWithinAt_right_of_image_mem_nhdsWithin
          (Ico_mem_nhdsGE neg_exp_neg_one_lt_zero) ?_
        rw [image_neg_lambertWm1, lambertWm1_neg_exp_neg_one, neg_neg]
        exact self_mem_nhdsWithin
      exact hc.mono Ico_subset_Ici_self
    · refine (hg_mono.continuousAt_of_image_mem_nhds (Ico_mem_nhds hlt hx.2) ?_).continuousWithinAt
      rw [image_neg_lambertWm1]
      exact Ici_mem_nhds (by linarith [lambertWm1_lt_neg_one ⟨hlt, hx.2⟩])
  simpa using hg_cont.neg

/-- The lower Lambert $W$ branch is continuous at every $x \in (-e^{-1}, 0)$. -/
theorem continuousAt_lambertWm1 {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    ContinuousAt lambertWm1 x :=
  continuousOn_lambertWm1.continuousAt (Ico_mem_nhds hx.1 hx.2)

/-- The lower Lambert $W$ branch diverges to $-\infty$ as $x \to 0^-$. -/
theorem tendsto_lambertWm1_nhdsLT_zero : Tendsto lambertWm1 (𝓝[<] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hxw : w * exp w ∈ Ico (-exp (-1)) 0 := mapsTo_mul_exp_Iic hw
  filter_upwards [Ioo_mem_nhdsLT hxw.2] with x hx
  have hx_mem : x ∈ Ico (-exp (-1)) 0 := ⟨hxw.1.trans hx.1.le, hx.2⟩
  calc lambertWm1 x ≤ lambertWm1 (w * exp w) := lambertWm1_antiOn hxw hx_mem hx.1.le
    _ = w := lambertWm1_mul_exp_self hw
    _ ≤ M := min_le_right (-1) M

/-! ### First and second derivatives, convexity/concavity, and antiderivatives -/

/-- Strict differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasStrictDerivAt_lambertWm1 {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasStrictDerivAt lambertWm1 (exp (-lambertWm1 x) / (1 + lambertWm1 x)) x := by
  have h1 : lambertWm1 x + 1 ≠ 0 := by linarith [lambertWm1_lt_neg_one hx]
  have hf' : (lambertWm1 x + 1) * exp (lambertWm1 x) ≠ 0 :=
    mul_ne_zero h1 (exp_ne_zero _)
  have hfg : ∀ᶠ y in 𝓝 x, lambertWm1 y * exp (lambertWm1 y) = y :=
    Filter.eventually_of_mem (Ico_mem_nhds hx.1 hx.2) fun y hy ↦ lambertWm1_mul_exp hy
  have hder :=
    (hasStrictDerivAt_mul_exp (lambertWm1 x)).of_local_left_inverse
      (continuousAt_lambertWm1 hx) hf' hfg
  convert hder using 1
  rw [exp_neg, div_eq_mul_inv, mul_inv, mul_comm, add_comm]

/-- Differentiability of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{e^{-W_{-1}(x)}}{1 + W_{-1}(x)}$. -/
theorem hasDerivAt_lambertWm1 {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWm1 (exp (-lambertWm1 x) / (1 + lambertWm1 x)) x :=
  (hasStrictDerivAt_lambertWm1 hx).hasDerivAt

/-- Quotient derivative formula for the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}'(x) = \frac{W_{-1}(x)}{x (1 + W_{-1}(x))}$. -/
theorem hasDerivAt_lambertWm1_div {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt lambertWm1 (lambertWm1 x / (x * (1 + lambertWm1 x))) x := by
  convert hasDerivAt_lambertWm1 hx using 1
  have hx0 : x ≠ 0 := hx.2.ne
  have hW1 : 1 + lambertWm1 x ≠ 0 := (lambertWm1_add_one_lt_zero hx).ne
  have hmul : lambertWm1 x * exp (lambertWm1 x) = x := lambertWm1_mul_exp (Ioo_subset_Ico_self hx)
  rw [exp_neg]
  field_simp [hx0, hW1, exp_ne_zero]
  linarith

/-- The lower Lambert $W$ branch is differentiable on $(-e^{-1}, 0)$. -/
theorem differentiableOn_lambertWm1 : DifferentiableOn ℝ lambertWm1 (Ioo (-exp (-1)) 0) :=
  fun _ hx ↦ (hasDerivAt_lambertWm1 hx).differentiableAt.differentiableWithinAt

/-- Explicit `deriv` formula for the lower Lambert $W$ branch on $(-e^{-1}, 0)$. -/
theorem deriv_lambertWm1 {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    deriv lambertWm1 x = exp (-lambertWm1 x) / (1 + lambertWm1 x) :=
  (hasDerivAt_lambertWm1 hx).deriv

private lemma hasDerivAt_exp_neg_div_one_add {w : ℝ} (hw : 1 + w ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ exp (-t) / (1 + t)) (-(exp (-w) * (2 + w)) / (1 + w) ^ 2) w := by
  have hnum : HasDerivAt (fun t : ℝ ↦ exp (-t)) (exp (-w) * -1) w :=
    (hasDerivAt_id' w).neg.exp
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 w := (hasDerivAt_id' w).const_add 1
  refine (hnum.div hden hw).congr_deriv ?_
  ring

private lemma hasDerivAt_comp_exp_neg_div_one_add {W : ℝ → ℝ} {x : ℝ}
    (hW : HasDerivAt W (exp (-W x) / (1 + W x)) x) (h1 : 1 + W x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ exp (-W y) / (1 + W y))
      (-(exp (-2 * W x) * (2 + W x)) / (1 + W x) ^ 3) x := by
  refine ((hasDerivAt_exp_neg_div_one_add h1).comp x hW).congr_deriv ?_
  have hexp : exp (-2 * W x) = exp (-W x) * exp (-W x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [h1]

/-- Second derivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$W_{-1}''(x) = -\frac{e^{-2 W_{-1}(x)} (2 + W_{-1}(x))}{(1 + W_{-1}(x))^3}$. -/
theorem hasDerivAt_deriv_lambertWm1 {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt (deriv lambertWm1)
      (-(exp (-2 * lambertWm1 x) * (2 + lambertWm1 x)) / (1 + lambertWm1 x) ^ 3) x := by
  refine (hasDerivAt_comp_exp_neg_div_one_add (hasDerivAt_lambertWm1 hx)
    (lambertWm1_add_one_lt_zero hx).ne).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact deriv_lambertWm1 hy

/-- Second derivative of the principal Lambert $W$ branch on $(-e^{-1}, \infty)$:
$W_0''(x) = -\frac{e^{-2 W_0(x)} (2 + W_0(x))}{(1 + W_0(x))^3}$. -/
theorem hasDerivAt_deriv_lambertW {x : ℝ} (hx : -exp (-1) < x) :
    HasDerivAt (deriv lambertW)
      (-(exp (-2 * lambertW x) * (2 + lambertW x)) / (1 + lambertW x) ^ 3) x := by
  have h1 : 1 + lambertW x ≠ 0 := by linarith [lambertW_neg_one_lt hx]
  refine (hasDerivAt_comp_exp_neg_div_one_add (hasDerivAt_lambertW hx) h1).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact deriv_lambertW hy

/-- The lower Lambert $W$ branch is strictly convex on $[-e^{-1}, -2 e^{-2}]$. -/
theorem strictConvexOn_lambertWm1_Icc :
    StrictConvexOn ℝ (Icc (-exp (-1)) (-2 * exp (-2))) lambertWm1 := by
  have hsub : Icc (-exp (-1)) (-2 * exp (-2)) ⊆ Ico (-exp (-1)) 0 :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans_lt neg_two_mul_exp_neg_two_lt_zero⟩
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (continuousOn_lambertWm1.mono hsub) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx' : x ∈ Ioo (-exp (-1)) 0 :=
    Ioo_subset_Ioo_right neg_two_mul_exp_neg_two_lt_zero.le hx
  change 0 < deriv (deriv lambertWm1) x
  rw [(hasDerivAt_deriv_lambertWm1 hx').deriv]
  have hgt : -2 < lambertWm1 x := by
    rw [← lambertWm1_neg_two_mul_exp_neg_two]
    exact lambertWm1_strictAntiOn (Ioo_subset_Ico_self hx')
      ⟨neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le, neg_two_mul_exp_neg_two_lt_zero⟩ hx.2
  have h1 : 1 + lambertWm1 x < 0 := lambertWm1_add_one_lt_zero hx'
  have hnum : -(exp (-2 * lambertWm1 x) * (2 + lambertWm1 x)) < 0 :=
    neg_lt_zero.mpr (mul_pos (exp_pos _) (by linarith))
  have hden : (1 + lambertWm1 x) ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ h1
  exact div_pos_of_neg_of_neg hnum hden

/-- The lower Lambert $W$ branch is strictly convex on $(-e^{-1}, -2 e^{-2})$. -/
theorem strictConvexOn_lambertWm1 :
    StrictConvexOn ℝ (Ioo (-exp (-1)) (-2 * exp (-2))) lambertWm1 :=
  strictConvexOn_lambertWm1_Icc.subset Ioo_subset_Icc_self (convex_Ioo _ _)

/-- The lower Lambert $W$ branch is strictly concave on $[-2 e^{-2}, 0)$. -/
theorem strictConcaveOn_lambertWm1_Ico :
    StrictConcaveOn ℝ (Ico (-2 * exp (-2)) 0) lambertWm1 := by
  have hsub : Ico (-2 * exp (-2)) 0 ⊆ Ico (-exp (-1)) 0 :=
    Ico_subset_Ico_left neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le
  refine strictConcaveOn_of_deriv2_neg (convex_Ico _ _)
    (continuousOn_lambertWm1.mono hsub) fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx' : x ∈ Ioo (-exp (-1)) 0 :=
    Ioo_subset_Ioo_left neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le hx
  change deriv (deriv lambertWm1) x < 0
  rw [(hasDerivAt_deriv_lambertWm1 hx').deriv]
  have hlt : lambertWm1 x < -2 := by
    rw [← lambertWm1_neg_two_mul_exp_neg_two]
    exact lambertWm1_strictAntiOn
      ⟨neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le, neg_two_mul_exp_neg_two_lt_zero⟩
      (Ioo_subset_Ico_self hx') hx.1
  have h1 : 1 + lambertWm1 x < 0 := lambertWm1_add_one_lt_zero hx'
  have hnum : 0 < -(exp (-2 * lambertWm1 x) * (2 + lambertWm1 x)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (exp_pos _) (by linarith))
  have hden : (1 + lambertWm1 x) ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ h1
  exact div_neg_of_pos_of_neg hnum hden

/-- The lower Lambert $W$ branch is strictly concave on $(-2 e^{-2}, 0)$. -/
theorem strictConcaveOn_lambertWm1 :
    StrictConcaveOn ℝ (Ioo (-2 * exp (-2)) 0) lambertWm1 :=
  strictConcaveOn_lambertWm1_Ico.subset Ioo_subset_Ico_self (convex_Ioo _ _)

/-- The principal Lambert $W$ branch is strictly concave on $[-e^{-1}, \infty)$. -/
theorem strictConcaveOn_lambertW : StrictConcaveOn ℝ (Ici (-exp (-1))) lambertW := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici _) continuousOn_lambertW fun x hx ↦ ?_
  rw [interior_Ici] at hx
  change deriv (deriv lambertW) x < 0
  rw [(hasDerivAt_deriv_lambertW hx).deriv]
  have hW : -1 < lambertW x := lambertW_neg_one_lt hx
  have hnum : -(exp (-2 * lambertW x) * (2 + lambertW x)) < 0 :=
    neg_lt_zero.mpr (mul_pos (exp_pos _) (by linarith))
  have hden : 0 < (1 + lambertW x) ^ 3 := pow_pos (by linarith) 3
  exact div_neg_of_neg_of_pos hnum hden

/-- The principal Lambert $W$ branch is strictly concave on $(a, \infty)$ for every
$a \ge -e^{-1}$. -/
theorem strictConcaveOn_lambertW_Ioi_of_le {a : ℝ} (ha : -exp (-1) ≤ a) :
    StrictConcaveOn ℝ (Ioi a) lambertW :=
  strictConcaveOn_lambertW.subset (fun _ hx ↦ ha.trans (mem_Ioi.mp hx).le) (convex_Ioi a)

/-- The principal Lambert $W$ branch is strictly concave on $(-2 e^{-2}, \infty)$. -/
theorem strictConcaveOn_lambertW_Ioi : StrictConcaveOn ℝ (Ioi (-2 * exp (-2))) lambertW :=
  strictConcaveOn_lambertW_Ioi_of_le neg_exp_neg_one_lt_neg_two_mul_exp_neg_two.le

/-- The principal Lambert $W$ branch is strictly concave on $[0, \infty)$. -/
theorem strictConcaveOn_lambertW_Ici_zero : StrictConcaveOn ℝ (Ici 0) lambertW :=
  strictConcaveOn_lambertW.subset
    (Ici_subset_Ici.mpr neg_exp_neg_one_lt_zero.le)
    (convex_Ici 0)

private lemma hasDerivAt_mul_sub_one_add_inv {W : ℝ → ℝ} {x : ℝ}
    (hW : HasDerivAt W (W x / (x * (1 + W x))) x)
    (hx0 : x ≠ 0) (hW0 : W x ≠ 0) (h1 : 1 + W x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * (W t - 1 + 1 / W t)) (W x) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / W t)
      ((0 * W x - 1 * (W x / (x * (1 + W x)))) / W x ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hW hW0
  have hg : HasDerivAt (fun t : ℝ ↦ W t - 1 + 1 / W t)
      (W x / (x * (1 + W x)) + (0 * W x - 1 * (W x / (x * (1 + W x)))) / W x ^ 2) x :=
    (hW.sub_const 1).add hinv
  refine ((hasDerivAt_id' x).mul hg).congr_deriv ?_
  field_simp [hx0, hW0, h1]
  ring

/-- Closed-form antiderivative of the lower Lambert $W$ branch on $(-e^{-1}, 0)$:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl[t (W_{-1}(t) - 1 + 1 / W_{-1}(t))\bigr]\big|_{t=x}
= W_{-1}(x)$. -/
theorem hasDerivAt_mul_lambertWm1_sub_one_add_inv {x : ℝ} (hx : x ∈ Ioo (-exp (-1)) 0) :
    HasDerivAt (fun t ↦ t * (lambertWm1 t - 1 + 1 / lambertWm1 t)) (lambertWm1 x) x :=
  hasDerivAt_mul_sub_one_add_inv (hasDerivAt_lambertWm1_div hx) hx.2.ne
    (lambertWm1_ne_zero (Ioo_subset_Ico_self hx)) (lambertWm1_add_one_lt_zero hx).ne

/-- Closed-form antiderivative of the principal Lambert $W$ branch away from $0$: for
$x > -e^{-1}$ with $x \ne 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl[t (W_0(t) - 1 + 1 / W_0(t))\bigr]\big|_{t=x} = W_0(x)$. -/
theorem hasDerivAt_mul_lambertW_sub_one_add_inv {x : ℝ} (hx : -exp (-1) < x) (hx0 : x ≠ 0) :
    HasDerivAt (fun t ↦ t * (lambertW t - 1 + 1 / lambertW t)) (lambertW x) x :=
  hasDerivAt_mul_sub_one_add_inv (hasDerivAt_lambertW_of_ne_zero hx hx0) hx0
    (mt (lambertW_eq_zero_iff hx.le).mp hx0) (by linarith [lambertW_neg_one_lt hx])

end Real
