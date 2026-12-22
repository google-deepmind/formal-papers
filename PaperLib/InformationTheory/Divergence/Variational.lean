module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Variational Representation of Csiszár $f$-Divergences

This module establishes the Nguyen–Wainwright–Jordan variational representation of Csiszár /
Ali–Silvey $f$-divergences (`InformationTheory.fDiv`) using the Legendre–Fenchel conjugate
(`TauCeti.fenchelConjugate`), together with the parametric lower bound, Scheffé's $L^1$ density
identity, and the total-variation specialization (`ProbabilityTheory.probTvDist`).

## Main declarations

* `InformationTheory.fDivExt`, `InformationTheory.fDivConjugate`: canonical extended-real
  extension of a convex generator $f : (0, \infty) \to \mathbb{R}$ to $\mathbb{R}$ (taking value
  $f(0^+)$ at $0$ and $+\infty$ on $(-\infty, 0)$) and its Fenchel conjugate
  $f^*(t) = \sup_{x \in \mathbb{R}} (x t - f_{\mathrm{ext}}(x))$ via `TauCeti.fenchelConjugate`.
* `InformationTheory.IsFDivAdmissible`, `InformationTheory.fDivVariationalObj`: admissible
  measurable test functions and population variational objective
  $\int T\,\mathrm{d}P - \int (f^* \circ T).\mathrm{toReal}\,\mathrm{d}Q$.
* `InformationTheory.ofReal_fDivVariationalObj_le_fDiv`,
  `InformationTheory.fDiv_eq_iSup_variationalObj`,
  `InformationTheory.toReal_fDiv_eq_sSup_variationalObj`,
  `InformationTheory.parametric_iSup_variationalObj_le_fDiv`: Fenchel–Young upper bound,
  Nguyen–Wainwright–Jordan variational equality in `ℝ≥0∞` and `ℝ`, and parametric lower bound.
* `InformationTheory.fDivConjugate_abs_sub_one_div_two`,
  `InformationTheory.fDiv_abs_sub_one_div_two_eq_probTvDist`,
  `InformationTheory.probTvDist_eq_sSup_integral_sub`,
  `InformationTheory.probTvDist_withDensity_eq_half_integral`: total-variation Fenchel conjugate,
  unconditional variational characterization of `probTvDist`, and Scheffé's $L^1$ density formula.
* `InformationTheory.exists_bool_fDiv_variational_witness`: non-vacuity witness on `Bool`.

## References

* Meiyu Zhong, Ravi Tandon, *Intrinsic Fairness-Accuracy Tradeoffs under Equalized Odds*,
  arXiv:2405.07393 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Extended-real generator and Fenchel conjugate -/

section Conjugate

/-- Canonical extended-real extension of a convex $f$-divergence generator $f : (0, \infty) \to
\mathbb{R}$ to $\mathbb{R}$: equal to $f(x)$ for $x > 0$, to the right-hand boundary limit
$f(0^+)$ (`fDivAtZero f`) at $x = 0$, and to $+\infty$ for $x < 0$. -/
noncomputable def fDivExt (f : ℝ → ℝ) (x : ℝ) : EReal :=
  if 0 < x then (f x : EReal) else if x = 0 then fDivAtZero f else ⊤

/-- Definitional unfolding of `fDivExt`. -/
theorem fDivExt_def (f : ℝ → ℝ) (x : ℝ) :
    fDivExt f x = if 0 < x then (f x : EReal) else if x = 0 then fDivAtZero f else ⊤ := by rfl

/-- Evaluation of `fDivExt` at positive arguments $x > 0$. -/
@[simp, grind =]
theorem fDivExt_of_pos (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : fDivExt f x = (f x : EReal) := by
  rw [fDivExt_def, ite_eq_left hx]

/-- Evaluation of `fDivExt` at $x = 0$. -/
@[simp, grind =]
theorem fDivExt_zero (f : ℝ → ℝ) : fDivExt f 0 = fDivAtZero f := by
  rw [fDivExt_def, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

/-- Evaluation of `fDivExt` at negative arguments $x < 0$. -/
@[simp, grind =]
theorem fDivExt_of_neg (f : ℝ → ℝ) {x : ℝ} (hx : x < 0) : fDivExt f x = ⊤ := by
  rw [fDivExt_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_right hx.ne]

/-- Legendre–Fenchel conjugate $f^*(t) = \sup_{x \in \mathbb{R}} (x t - f_{\mathrm{ext}}(x))$ of
an $f$-divergence generator, defined directly via `TauCeti.fenchelConjugate`. -/
noncomputable def fDivConjugate (f : ℝ → ℝ) (t : ℝ) : EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fDivExt f) t

/-- Definitional unfolding of `fDivConjugate`. -/
theorem fDivConjugate_def (f : ℝ → ℝ) (t : ℝ) :
    fDivConjugate f t = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fDivExt f) t := by rfl

/-- Pointwise Fenchel–Young lower bound for positive $x > 0$: $x t - f(x) \le f^*(t)$. -/
theorem coe_mul_sub_le_fDivConjugate (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((x * t - f x : ℝ) : EReal) ≤ fDivConjugate f t := by
  rw [fDivConjugate_def, EReal.coe_sub, ← fDivExt_of_pos f hx]
  exact TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fDivExt f) x t

/-- The Fenchel conjugate of any $f$-divergence generator never takes the value $\bot = -\infty$
(witnessed at $x = 1$). -/
theorem fDivConjugate_ne_bot (f : ℝ → ℝ) (t : ℝ) : fDivConjugate f t ≠ ⊥ := by
  rw [fDivConjugate_def]
  exact TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ) (x := 1)
    (by rw [fDivExt_of_pos f zero_lt_one]; exact EReal.coe_ne_top _) t

/-- When $f(1) = 0$, the Fenchel conjugate satisfies $t \le f^*(t)$ for all $t \in \mathbb{R}$. -/
theorem coe_le_fDivConjugate {f : ℝ → ℝ} (hf1 : f 1 = 0) (t : ℝ) :
    (t : EReal) ≤ fDivConjugate f t := by
  have h := coe_mul_sub_le_fDivConjugate f zero_lt_one t
  rwa [one_mul, hf1, sub_zero] at h

/-- Characterization of upper bounds on `fDivConjugate f t` by positive arguments $x > 0$:
for a convex generator $f$ on $(0, \infty)$, $f^*(t) \le a$ iff $x t - f(x) \le a$ for all
$x > 0$. -/
theorem fDivConjugate_le_iff {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (t : ℝ) (a : EReal) :
    fDivConjugate f t ≤ a ↔ ∀ x > 0, ((x * t - f x : ℝ) : EReal) ≤ a := by
  constructor
  · intro h x hx
    exact (coe_mul_sub_le_fDivConjugate f hx t).trans h
  · intro h
    rw [fDivConjugate_def, TauCeti.fenchelConjugate_le_iff]
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [fDivExt_of_neg f hx, LinearMap.mul_apply', sub_eq_add_neg, EReal.neg_top,
        EReal.add_bot]
      exact bot_le
    · rw [fDivExt_zero, LinearMap.mul_apply', zero_mul, EReal.coe_zero, zero_sub]
      have htend_mul : Tendsto (fun s : ℝ ↦ ((s * t : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ s * t) := by fun_prop
        have hm : Tendsto (fun s : ℝ ↦ s * t) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        exact (continuous_coe_real_ereal.tendsto 0).comp hm
      have htend_neg :
          Tendsto (fun s : ℝ ↦ -(f s : EReal)) (𝓝[>] 0) (𝓝 (-fDivAtZero f)) :=
        (continuous_neg.tendsto (fDivAtZero f)).comp (tendsto_fDivAtZero hf)
      have htend_sub :
          Tendsto (fun s : ℝ ↦ ((s * t - f s : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (-fDivAtZero f)) := by
        have hadd := (EReal.continuousAt_add (p := ((0 : EReal), -fDivAtZero f))
          (Or.inl (EReal.coe_ne_top 0)) (Or.inl (EReal.coe_ne_bot 0))).tendsto.comp
          (htend_mul.prodMk_nhds htend_neg)
        rw [zero_add] at hadd
        exact hadd.congr fun s ↦ by
          change ((s * t : ℝ) : EReal) + -(f s : EReal) = ((s * t - f s : ℝ) : EReal)
          rw [← sub_eq_add_neg, EReal.coe_sub]
      exact le_of_tendsto htend_sub (eventually_nhdsWithin_of_forall fun s hs ↦ h s hs)
    · rw [fDivExt_of_pos f hx, LinearMap.mul_apply', ← EReal.coe_sub]
      exact h x hx

/-- For a convex generator $f$ on $(0, \infty)$, $f^*(t)$ equals the supremum over $x > 0$ of
$x t - f(x)$ in `EReal`. -/
theorem fDivConjugate_eq_iSup_pos {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (t : ℝ) :
    fDivConjugate f t = ⨆ x : {x : ℝ // 0 < x}, ((x.val * t - f x.val : ℝ) : EReal) := by
  apply le_antisymm
  · rw [fDivConjugate_le_iff hf]
    intro x hx
    exact le_iSup (fun y : {x : ℝ // 0 < x} ↦ ((y.val * t - f y.val : ℝ) : EReal)) ⟨x, hx⟩
  · exact iSup_le fun x ↦ coe_mul_sub_le_fDivConjugate f x.property t

/-- Real Fenchel–Young inequality at $x > 0$ when $f^*(t) \neq \top$. -/
theorem mul_sub_toReal_fDivConjugate_le {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) {t : ℝ}
    (ht : fDivConjugate f t ≠ ⊤) :
    x * t - (fDivConjugate f t).toReal ≤ f x := by
  have hle := coe_mul_sub_le_fDivConjugate f hx t
  rw [← EReal.coe_toReal ht (fDivConjugate_ne_bot f t), EReal.coe_le_coe_iff] at hle
  linarith

/-- Evaluation of `fDivConjugate` at a supporting slope $t$ touching $f$ at $q > 0$: if
$f(q) + t (x - q) \le f(x)$ for all $x > 0$, then $f^*(t) = q t - f(q)$. -/
theorem fDivConjugate_eq_of_support {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {q : ℝ} (hq : 0 < q) {t : ℝ} (hsup : ∀ x > 0, f q + t * (x - q) ≤ f x) :
    fDivConjugate f t = ((q * t - f q : ℝ) : EReal) := by
  apply le_antisymm
  · rw [fDivConjugate_le_iff hf]
    intro x hx
    exact EReal.coe_le_coe_iff.mpr (by linarith [hsup x hx])
  · exact coe_mul_sub_le_fDivConjugate f hq t

/-- Evaluation of `fDivConjugate` at the canonical subgradient $a = \mathrm{fDivSubgrad}\,f$:
$f^*(a) = a$. -/
theorem fDivConjugate_fDivSubgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    fDivConjugate f (fDivSubgrad f) = (fDivSubgrad f : EReal) := by
  have h := fDivConjugate_eq_of_support hf zero_lt_one (t := fDivSubgrad f) fun x hx ↦ by
    rw [hf1, zero_add]
    exact fDivSubgrad_spec hf hf1 hx
  simpa [hf1] using h

private lemma rightSlope_support {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ)
    {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    f q + (a + fDivRightSlope f a q) * (x - q) ≤ f x := by
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun u hu v hv c d hc hd hcd ↦ ?_⟩
    have hfx := hf.2 hu hv hc hd hcd
    simp only [smul_eq_mul] at hfx ⊢
    have hlin : a * (c * u + d * v - 1) = c * (a * (u - 1)) + d * (a * (v - 1)) := by
      linear_combination a * hcd
    dsimp only [g]
    linarith
  have hq_int : q ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hq
  have hg_le : g q + fDivRightSlope f a q * (x - q) ≤ g x := by
    rw [fDivRightSlope_def]
    change g q + derivWithin g (Set.Ioi q) q * (x - q) ≤ g x
    rcases lt_trichotomy x q with hlt | rfl | hgt
    · have hle : (g q - g x) / (q - x) ≤ derivWithin g (Set.Ioi q) q := by
        simpa [slope_def_field] using
          (hg_cvx.slope_le_leftDeriv_of_mem_interior hx hq_int hlt).trans
            (hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior hq_int)
      have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
      linarith
    · simp
    · have hsl := hg_cvx.rightDeriv_le_slope_of_mem_interior hq_int hx hgt
      rw [slope_def_field] at hsl
      have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
      linarith
  dsimp only [g] at hg_le
  linarith

end Conjugate

/-! ### Variational objective, admissibility, and Nguyen–Wainwright–Jordan representation -/

section VariationalRepresentation

variable {α : Type*} [MeasurableSpace α]

/-- Admissibility predicate for a test function $T : \alpha \to \mathbb{R}$ in the variational
representation of $D_f(P \parallel Q)$: $T$ is measurable, $P$-integrable, takes values in the
effective domain of $f^*$ $Q$-a.e., and $(f^* \circ T).\mathrm{toReal}$ is $Q$-integrable. -/
def IsFDivAdmissible (f : ℝ → ℝ) (P Q : Measure α) (T : α → ℝ) : Prop :=
  Measurable T ∧ Integrable T P ∧
    (∀ᵐ x ∂Q, fDivConjugate f (T x) ≠ ⊤) ∧
    Integrable (fun x ↦ (fDivConjugate f (T x)).toReal) Q

/-- Definitional unfolding of `IsFDivAdmissible`. -/
theorem isFDivAdmissible_def (f : ℝ → ℝ) (P Q : Measure α) (T : α → ℝ) :
    IsFDivAdmissible f P Q T =
      (Measurable T ∧ Integrable T P ∧
        (∀ᵐ x ∂Q, fDivConjugate f (T x) ≠ ⊤) ∧
        Integrable (fun x ↦ (fDivConjugate f (T x)).toReal) Q) := by rfl

/-- Characterization of `IsFDivAdmissible`. -/
@[simp, grind =]
theorem isFDivAdmissible_iff {f : ℝ → ℝ} {P Q : Measure α} {T : α → ℝ} :
    IsFDivAdmissible f P Q T ↔
      Measurable T ∧ Integrable T P ∧
        (∀ᵐ x ∂Q, fDivConjugate f (T x) ≠ ⊤) ∧
        Integrable (fun x ↦ (fDivConjugate f (T x)).toReal) Q := by rfl

/-- Population variational objective
$\mathbb{E}_{X \sim P}[T(X)] - \mathbb{E}_{X \sim Q}[f^*(T(X))]$ for an $f$-divergence. -/
noncomputable def fDivVariationalObj (f : ℝ → ℝ) (P Q : Measure α) (T : α → ℝ) : ℝ :=
  (∫ x, T x ∂P) - ∫ x, (fDivConjugate f (T x)).toReal ∂Q

/-- Definitional unfolding of `fDivVariationalObj`. -/
theorem fDivVariationalObj_def (f : ℝ → ℝ) (P Q : Measure α) (T : α → ℝ) :
    fDivVariationalObj f P Q T =
      (∫ x, T x ∂P) - ∫ x, (fDivConjugate f (T x)).toReal ∂Q := by rfl

private lemma ofReal_sub_le_fDivIntegrand {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {r t : ℝ} (hr : 0 ≤ r) (ht : fDivConjugate f t ≠ ⊤) :
    ENNReal.ofReal (r * t - (fDivConjugate f t).toReal - fDivSubgrad f * (r - 1)) ≤
      fDivIntegrand f r := by
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have htend_lhs :
        Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s * t - (fDivConjugate f t).toReal - a * (s - 1)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (0 * t - (fDivConjugate f t).toReal - a * (0 - 1)))) := by
      have hc : Continuous
          (fun s : ℝ ↦ ENNReal.ofReal (s * t - (fDivConjugate f t).toReal - a * (s - 1))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htend_rhs : Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) := by
      have hcont := continuousOn_fDivShifted hf hf1 ha 0 le_rfl
      exact hcont.tendsto.mono_left (nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx)
    rw [fDivIntegrand_def]
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    rw [fDivShifted_of_pos f a hs]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_sub_toReal_fDivConjugate_le hs ht])
  · rw [fDivIntegrand_def, fDivShifted_of_pos f a hr_pos]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_sub_toReal_fDivConjugate_le hr_pos ht])

private lemma ofReal_integral_le_lintegral_ofReal' {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  have hpos : Integrable (fun x ↦ max (g x) 0) μ := hg.pos_part
  have hle : ∫ x, g x ∂μ ≤ ∫ x, max (g x) 0 ∂μ :=
    integral_mono hg hpos fun x ↦ le_max_left _ _
  calc
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ENNReal.ofReal (∫ x, max (g x) 0 ∂μ) :=
      ENNReal.ofReal_le_ofReal hle
    _ = ∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hpos (Eventually.of_forall fun x ↦ le_max_right _ _)
    _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rcases le_total (g x) 0 with hx | hx
      · rw [max_eq_right hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx]
      · rw [max_eq_left hx]

/-- **Fenchel–Young variational upper bound**: for any convex generator $f$ on $(0, \infty)$ with
$f(1) = 0$, probability measures $P \ll Q$, and admissible test function $T$,
$\mathrm{ENNReal.ofReal}(\mathbb{E}_P[T] - \mathbb{E}_Q[f^*(T)]) \le D_f(P \parallel Q)$. -/
theorem ofReal_fDivVariationalObj_le_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {T : α → ℝ} (hT : IsFDivAdmissible f P Q T) :
    ENNReal.ofReal (fDivVariationalObj f P Q T) ≤ fDiv f P Q := by
  obtain ⟨_, hTP, hfin, hTQ⟩ := hT
  set a := fDivSubgrad f
  set r : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hr_one : ∫ x, r x ∂Q = 1 := by
    have h := Measure.integral_toReal_rnDeriv hPQ
    simpa [r, measureReal_def, measure_univ] using h
  have hrT_int : Integrable (fun x ↦ r x * T x) Q := by
    simpa [r, smul_eq_mul] using (integrable_rnDeriv_smul_iff hPQ).mpr hTP
  have hrT_eq : ∫ x, r x * T x ∂Q = ∫ x, T x ∂P := by
    simpa [r, smul_eq_mul] using integral_rnDeriv_smul hPQ (f := T)
  have hshift_zero : ∫ x, a * (r x - 1) ∂Q = 0 := by
    rw [integral_const_mul, integral_sub hr_int (integrable_const 1), hr_one, integral_const,
      probReal_univ, smul_eq_mul, mul_one, sub_self, mul_zero]
  set g : α → ℝ := fun x ↦ r x * T x - (fDivConjugate f (T x)).toReal - a * (r x - 1)
  have h1_int : Integrable (fun x ↦ r x * T x - (fDivConjugate f (T x)).toReal) Q := hrT_int.sub hTQ
  have h2_int : Integrable (fun x ↦ a * (r x - 1)) Q :=
    (hr_int.sub (integrable_const 1)).const_mul a
  have hg_int : Integrable g Q := h1_int.sub h2_int
  have hg_eq : ∫ x, g x ∂Q = fDivVariationalObj f P Q T := by
    dsimp only [g]
    rw [integral_sub h1_int h2_int, integral_sub hrT_int hTQ, hrT_eq, hshift_zero, sub_zero,
      fDivVariationalObj_def]
  rw [← hg_eq, fDiv_of_ac f hPQ]
  calc
    ENNReal.ofReal (∫ x, g x ∂Q) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂Q :=
      ofReal_integral_le_lintegral_ofReal' hg_int
    _ ≤ ∫⁻ x, fDivIntegrand f (r x) ∂Q := by
      refine lintegral_mono_ae ?_
      filter_upwards [hfin] with x hx
      exact ofReal_sub_le_fDivIntegrand hf hf1 ENNReal.toReal_nonneg hx

/-- Real-valued Fenchel–Young upper bound when $D_f(P \parallel Q) < \infty$. -/
theorem fDivVariationalObj_le_toReal_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hfin : fDiv f P Q ≠ ⊤) {T : α → ℝ} (hT : IsFDivAdmissible f P Q T) :
    fDivVariationalObj f P Q T ≤ (fDiv f P Q).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_fDivVariationalObj_le_fDiv hf hf1 hPQ hT)

private noncomputable def affineTerm (f : ℝ → ℝ) (q r : ℝ) : ℝ :=
  f q - fDivSubgrad f * (q - 1) + fDivRightSlope f (fDivSubgrad f) q * (r - q)

private noncomputable def gSeq (f : ℝ → ℝ) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (gSeq f qs r n) (affineTerm f (qs n).val r)

private lemma gSeq_nonneg (f : ℝ → ℝ) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (r : ℝ) :
    ∀ n, 0 ≤ gSeq f qs r n
  | 0 => le_rfl
  | n + 1 => le_max_of_le_left (gSeq_nonneg f qs r n)

private lemma gSeq_mono (f : ℝ → ℝ) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (r : ℝ) :
    Monotone (gSeq f qs r) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma max_zero_affineTerm_le_gSeq (f : ℝ → ℝ) (qs : ℕ → {q : ℚ // (0 : ℝ) < q})
    (r : ℝ) (n : ℕ) :
    max 0 (affineTerm f (qs n).val r) ≤ gSeq f qs r (n + 1) :=
  max_le (gSeq_nonneg f qs r (n + 1)) (le_max_right _ _)

private noncomputable def maxStep (r : α → ℝ) (t c : ℝ) (T C : α → ℝ) : (α → ℝ) × (α → ℝ) :=
  (fun x ↦ if r x * T x - C x ≤ r x * t - c then t else T x,
   fun x ↦ if r x * T x - C x ≤ r x * t - c then c else C x)

private noncomputable def finiteStepSeq (f : ℝ → ℝ) (r : α → ℝ)
    (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) : ℕ → (α → ℝ) × (α → ℝ)
  | 0 => (fun _ ↦ fDivSubgrad f, fun _ ↦ fDivSubgrad f)
  | n + 1 =>
    let prev := finiteStepSeq f r qs n
    let q : ℝ := ((qs n).val : ℝ)
    let t : ℝ := fDivSubgrad f + fDivRightSlope f (fDivSubgrad f) q
    let c : ℝ := q * t - f q
    maxStep r t c prev.1 prev.2

private lemma finiteStepSeq_spec {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {r : α → ℝ} (hr : Measurable r) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (n : ℕ) :
    Measurable (finiteStepSeq f r qs n).1 ∧
      Measurable (finiteStepSeq f r qs n).2 ∧
      (∃ M : ℝ, ∀ x, |(finiteStepSeq f r qs n).1 x| ≤ M) ∧
      (∃ M : ℝ, ∀ x, |(finiteStepSeq f r qs n).2 x| ≤ M) ∧
      (∀ x, fDivConjugate f ((finiteStepSeq f r qs n).1 x) =
        (((finiteStepSeq f r qs n).2 x : ℝ) : EReal)) ∧
      (∀ x, r x * (finiteStepSeq f r qs n).1 x - (finiteStepSeq f r qs n).2 x -
          fDivSubgrad f * (r x - 1) = gSeq f qs (r x) n) := by
  induction n with
  | zero =>
    refine ⟨measurable_const, measurable_const,
      ⟨|fDivSubgrad f|, fun _ ↦ le_rfl⟩, ⟨|fDivSubgrad f|, fun _ ↦ le_rfl⟩,
      fun _ ↦ fDivConjugate_fDivSubgrad hf hf1, fun x ↦ ?_⟩
    simp only [finiteStepSeq, gSeq]
    ring
  | succ n ih =>
    obtain ⟨hT_meas, hC_meas, ⟨MT, hMT⟩, ⟨MC, hMC⟩, hconj, heq⟩ := ih
    set q : ℝ := ((qs n).val : ℝ)
    set t : ℝ := fDivSubgrad f + fDivRightSlope f (fDivSubgrad f) q
    set c : ℝ := q * t - f q
    have hq_pos : 0 < q := (qs n).property
    have hconj_t : fDivConjugate f t = (c : EReal) :=
      fDivConjugate_eq_of_support hf hq_pos fun x hx ↦
        rightSlope_support hf (fDivSubgrad f) hq_pos hx
    have hset_meas :
        MeasurableSet {x : α | r x * (finiteStepSeq f r qs n).1 x - (finiteStepSeq f r qs n).2 x ≤
          r x * t - c} :=
      measurableSet_le ((hr.mul hT_meas).sub hC_meas)
        ((hr.mul measurable_const).sub measurable_const)
    refine ⟨Measurable.ite hset_meas measurable_const hT_meas,
      Measurable.ite hset_meas measurable_const hC_meas,
      ⟨max |t| MT, fun x ↦ ?_⟩, ⟨max |c| MC, fun x ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [finiteStepSeq, maxStep]
      split_ifs
      · exact le_max_left _ _
      · exact (hMT x).trans (le_max_right _ _)
    · dsimp only [finiteStepSeq, maxStep]
      split_ifs
      · exact le_max_left _ _
      · exact (hMC x).trans (le_max_right _ _)
    · dsimp only [finiteStepSeq, maxStep]
      split_ifs
      · exact hconj_t
      · exact hconj x
    · dsimp only [finiteStepSeq, maxStep, gSeq]
      have hlin : r x * t - c - fDivSubgrad f * (r x - 1) = affineTerm f q (r x) := by
        dsimp only [t, c, affineTerm]
        ring
      split_ifs with hle
      · rw [hlin, max_eq_right]
        rw [← heq x, ← hlin]
        linarith
      · rw [heq x, max_eq_left]
        rw [← heq x, ← hlin]
        linarith

/-- **Nguyen–Wainwright–Jordan variational representation of $f$-divergences (`ℝ≥0∞` form)**:
for any convex generator $f$ on $(0, \infty)$ with $f(1) = 0$ and probability measures $P \ll Q$,
$D_f(P \parallel Q)$ equals the supremum of
$\mathrm{ENNReal.ofReal}(\mathbb{E}_P[T] - \mathbb{E}_Q[f^*(T)])$ over all admissible measurable
test functions $T$. -/
theorem fDiv_eq_iSup_variationalObj {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv f P Q =
      ⨆ T : {T : α → ℝ // IsFDivAdmissible f P Q T},
        ENNReal.ofReal (fDivVariationalObj f P Q T.val) := by
  apply le_antisymm
  · set r : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
    have hr_meas : Measurable r := (P.measurable_rnDeriv Q).ennreal_toReal
    have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
    have hr_one : ∫ x, r x ∂Q = 1 := by
      have h := Measure.integral_toReal_rnDeriv hPQ
      simpa [r, measureReal_def, measure_univ] using h
    have hne : Nonempty {q : ℚ // (0 : ℝ) < q} := ⟨⟨1, by norm_num⟩⟩
    obtain ⟨qs, hqs_surj⟩ := exists_surjective_nat {q : ℚ // (0 : ℝ) < q}
    have hsup_pt (x : α) :
        fDivIntegrand f (r x) = ⨆ n : ℕ, ENNReal.ofReal (gSeq f qs (r x) n) := by
      rw [fDivIntegrand_def, fDivShifted_eq_iSup_affine hf hf1
        (fun t ht ↦ fDivSubgrad_spec hf hf1 ht) ENNReal.toReal_nonneg]
      apply le_antisymm
      · refine iSup_le fun q ↦ ?_
        obtain ⟨n, rfl⟩ := hqs_surj q
        exact (ENNReal.ofReal_le_ofReal (max_zero_affineTerm_le_gSeq f qs (r x) n)).trans
          (le_iSup (fun k ↦ ENNReal.ofReal (gSeq f qs (r x) k)) (n + 1))
      · refine iSup_le fun n ↦ ?_
        have hle : ∀ k, ENNReal.ofReal (gSeq f qs (r x) k) ≤
            ⨆ q : {q : ℚ // (0 : ℝ) < q}, ENNReal.ofReal (max 0 (affineTerm f q.val (r x))) := by
          intro k
          induction k with
          | zero => simp [gSeq]
          | succ k ih =>
            dsimp only [gSeq]
            rw [ENNReal.ofReal_max]
            exact max_le ih ((ENNReal.ofReal_le_ofReal (le_max_right 0 _)).trans
              (le_iSup (fun q : {q : ℚ // (0 : ℝ) < q} ↦
                ENNReal.ofReal (max 0 (affineTerm f q.val (r x)))) (qs k)))
        exact hle n
    have hmeas_g (n : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (gSeq f qs (r x) n)) := by
      obtain ⟨hT_meas, hC_meas, _, _, _, heq⟩ := finiteStepSeq_spec hf hf1 hr_meas qs n
      have hfun : (fun x ↦ gSeq f qs (r x) n) =
          fun x ↦ r x * (finiteStepSeq f r qs n).1 x - (finiteStepSeq f r qs n).2 x -
            fDivSubgrad f * (r x - 1) := by
        ext x
        exact (heq x).symm
      change Measurable (ENNReal.ofReal ∘ fun x ↦ gSeq f qs (r x) n)
      rw [hfun]
      exact ENNReal.measurable_ofReal.comp
        (((hr_meas.mul hT_meas).sub hC_meas).sub
          (measurable_const.mul (hr_meas.sub measurable_const)))
    have hmono_g : Monotone (fun n x ↦ ENNReal.ofReal (gSeq f qs (r x) n)) :=
      fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (gSeq_mono f qs (r x) hmn)
    rw [fDiv_of_ac f hPQ]
    calc
      ∫⁻ x, fDivIntegrand f (r x) ∂Q
        = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (gSeq f qs (r x) n) ∂Q :=
            lintegral_congr hsup_pt
      _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (gSeq f qs (r x) n) ∂Q :=
            lintegral_iSup hmeas_g hmono_g
      _ ≤ ⨆ T : {T : α → ℝ // IsFDivAdmissible f P Q T},
            ENNReal.ofReal (fDivVariationalObj f P Q T.val) := by
          refine iSup_le fun n ↦ ?_
          obtain ⟨hT_meas, hC_meas, ⟨MT, hMT⟩, ⟨MC, hMC⟩, hconj, heq⟩ :=
            finiteStepSeq_spec hf hf1 hr_meas qs n
          set Tn := (finiteStepSeq f r qs n).1
          set Cn := (finiteStepSeq f r qs n).2
          have hTP : Integrable Tn P :=
            Integrable.of_bound hT_meas.aestronglyMeasurable MT
              (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hMT x)
          have hfin_n : ∀ᵐ x ∂Q, fDivConjugate f (Tn x) ≠ ⊤ :=
            Eventually.of_forall fun x ↦ by rw [hconj x]; exact EReal.coe_ne_top _
          have hconj_toReal : (fun x ↦ (fDivConjugate f (Tn x)).toReal) = Cn := by
            ext x
            rw [hconj x, EReal.toReal_coe]
          have hTQ : Integrable (fun x ↦ (fDivConjugate f (Tn x)).toReal) Q := by
            rw [hconj_toReal]
            exact Integrable.of_bound hC_meas.aestronglyMeasurable MC
              (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hMC x)
          have hadm : IsFDivAdmissible f P Q Tn := ⟨hT_meas, hTP, hfin_n, hTQ⟩
          have hrT_int : Integrable (fun x ↦ r x * Tn x) Q := by
            simpa [r, smul_eq_mul] using (integrable_rnDeriv_smul_iff hPQ).mpr hTP
          have hrT_eq : ∫ x, r x * Tn x ∂Q = ∫ x, Tn x ∂P := by
            simpa [r, smul_eq_mul] using integral_rnDeriv_smul hPQ (f := Tn)
          have hshift_zero : ∫ x, fDivSubgrad f * (r x - 1) ∂Q = 0 := by
            rw [integral_const_mul, integral_sub hr_int (integrable_const 1), hr_one,
              integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self, mul_zero]
          have hg_eq_fun : (fun x ↦ gSeq f qs (r x) n) =
              fun x ↦ r x * Tn x - Cn x - fDivSubgrad f * (r x - 1) := by
            ext x
            exact (heq x).symm
          have hCn_int : Integrable Cn Q := hconj_toReal ▸ hTQ
          have h1_int : Integrable (fun x ↦ r x * Tn x - Cn x) Q := hrT_int.sub hCn_int
          have h2_int : Integrable (fun x ↦ fDivSubgrad f * (r x - 1)) Q :=
            (hr_int.sub (integrable_const 1)).const_mul _
          have hg_int : Integrable (fun x ↦ gSeq f qs (r x) n) Q := by
            rw [hg_eq_fun]
            exact h1_int.sub h2_int
          have hlint : ∫⁻ x, ENNReal.ofReal (gSeq f qs (r x) n) ∂Q =
              ENNReal.ofReal (fDivVariationalObj f P Q Tn) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hg_int
              (Eventually.of_forall fun x ↦ gSeq_nonneg f qs (r x) n)]
            congr 1
            rw [hg_eq_fun, integral_sub h1_int h2_int, integral_sub hrT_int hCn_int,
              hrT_eq, hshift_zero, sub_zero, fDivVariationalObj_def, hconj_toReal]
          rw [hlint]
          exact le_iSup (fun T : {T : α → ℝ // IsFDivAdmissible f P Q T} ↦
            ENNReal.ofReal (fDivVariationalObj f P Q T.val)) ⟨Tn, hadm⟩
  · exact iSup_le fun T ↦ ofReal_fDivVariationalObj_le_fDiv hf hf1 hPQ T.property

/-- **Nguyen–Wainwright–Jordan variational representation (`ℝ` form)**: when $D_f(P \parallel Q) <
\infty$, $(D_f(P \parallel Q)).\mathrm{toReal}$ equals the real supremum of
$\mathbb{E}_P[T] - \mathbb{E}_Q[f^*(T)]$ over all admissible measurable test functions $T$. -/
theorem toReal_fDiv_eq_sSup_variationalObj {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hfin : fDiv f P Q ≠ ⊤) :
    (fDiv f P Q).toReal =
      sSup (fDivVariationalObj f P Q '' {T | IsFDivAdmissible f P Q T}) := by
  have hconst_adm : IsFDivAdmissible f P Q (fun _ ↦ fDivSubgrad f) := by
    refine ⟨measurable_const, integrable_const _,
      Eventually.of_forall fun _ ↦ by
        rw [fDivConjugate_fDivSubgrad hf hf1]; exact EReal.coe_ne_top _,
      ?_⟩
    have hfun : (fun _ : α ↦ (fDivConjugate f (fDivSubgrad f)).toReal) = fun _ ↦ fDivSubgrad f := by
      ext _; rw [fDivConjugate_fDivSubgrad hf hf1, EReal.toReal_coe]
    rw [hfun]
    exact integrable_const _
  have hne : (fDivVariationalObj f P Q '' {T | IsFDivAdmissible f P Q T}).Nonempty :=
    ⟨_, ⟨_, hconst_adm, rfl⟩⟩
  have hbdd : BddAbove (fDivVariationalObj f P Q '' {T | IsFDivAdmissible f P Q T}) := by
    refine ⟨(fDiv f P Q).toReal, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact fDivVariationalObj_le_toReal_fDiv hf hf1 hPQ hfin hT
  apply le_antisymm
  · rw [← ENNReal.ofReal_le_ofReal_iff (le_trans (by
        have h0 : fDivVariationalObj f P Q (fun _ ↦ fDivSubgrad f) = 0 := by
          rw [fDivVariationalObj_def, integral_const, probReal_univ, smul_eq_mul, one_mul]
          have hfun : (fun _ : α ↦ (fDivConjugate f (fDivSubgrad f)).toReal) =
              fun _ ↦ fDivSubgrad f := by
            ext _; rw [fDivConjugate_fDivSubgrad hf hf1, EReal.toReal_coe]
          rw [hfun, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
        exact h0.ge) (le_csSup hbdd ⟨_, hconst_adm, rfl⟩)),
      ENNReal.ofReal_toReal hfin, fDiv_eq_iSup_variationalObj hf hf1 hPQ]
    refine iSup_le fun T ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨T.val, T.property, rfl⟩)
  · refine csSup_le hne ?_
    rintro _ ⟨T, hT, rfl⟩
    exact fDivVariationalObj_le_toReal_fDiv hf hf1 hPQ hfin hT

/-- **Parametric variational lower bound (`ℝ≥0∞` form)**: restricting the supremum to any
parametric family $\{T_\theta\}_{\theta \in \Theta}$ of admissible test functions yields a lower
bound on $D_f(P \parallel Q)$. -/
theorem parametric_iSup_variationalObj_le_fDiv {Θ : Type*}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (T : Θ → α → ℝ) (hT : ∀ θ, IsFDivAdmissible f P Q (T θ)) :
    (⨆ θ, ENNReal.ofReal (fDivVariationalObj f P Q (T θ))) ≤ fDiv f P Q :=
  iSup_le fun θ ↦ ofReal_fDivVariationalObj_le_fDiv hf hf1 hPQ (hT θ)

/-- **Parametric variational lower bound (`ℝ` form)**: when $D_f(P \parallel Q) < \infty$,
$\sup_\theta (\mathbb{E}_P[T_\theta] - \mathbb{E}_Q[f^*(T_\theta)]) \le
(D_f(P \parallel Q)).\mathrm{toReal}$. -/
theorem parametric_iSup_variationalObj_le_toReal_fDiv {Θ : Type*} [Nonempty Θ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hfin : fDiv f P Q ≠ ⊤) (T : Θ → α → ℝ) (hT : ∀ θ, IsFDivAdmissible f P Q (T θ)) :
    (⨆ θ, fDivVariationalObj f P Q (T θ)) ≤ (fDiv f P Q).toReal :=
  ciSup_le fun θ ↦ fDivVariationalObj_le_toReal_fDiv hf hf1 hPQ hfin (hT θ)

end VariationalRepresentation

/-! ### Total-variation Fenchel conjugate, variational characterization, and Scheffé identity -/

section TotalVariation

variable {α : Type*} [MeasurableSpace α]

/-- Exact Fenchel conjugate of the total-variation generator $f_{\mathrm{TV}}(x) = |x - 1| / 2$:
$f_{\mathrm{TV}}^*(t) = \max(t, -1/2)$ for $t \le 1/2$, and $f_{\mathrm{TV}}^*(t) = +\infty$ for
$t > 1/2$. -/
theorem fDivConjugate_abs_sub_one_div_two (t : ℝ) :
    fDivConjugate (fun x : ℝ ↦ |x - 1| / 2) t =
      if t ≤ 1 / 2 then ((max t (-1 / 2 : ℝ) : ℝ) : EReal) else ⊤ := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ |x - 1| / 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
      rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
    linarith
  split_ifs with ht
  · apply le_antisymm
    · rw [fDivConjugate_le_iff hcvx]
      intro x hx
      rw [EReal.coe_le_coe_iff]
      rcases le_total x 1 with hx1 | hx1
      · rw [abs_of_nonpos (sub_nonpos.mpr hx1)]
        rcases le_total t (-1 / 2) with ht' | ht'
        · rw [max_eq_right ht']; nlinarith
        · rw [max_eq_left ht']; nlinarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hx1)]
        exact (by nlinarith : x * t - (x - 1) / 2 ≤ t).trans (le_max_left _ _)
    · rcases le_total t (-1 / 2) with ht' | ht'
      · rw [max_eq_right ht']
        have hlim : Tendsto (fun x : ℝ ↦ ((x * t - |x - 1| / 2 : ℝ) : EReal))
            (𝓝[>] 0) (𝓝 ((-1 / 2 : ℝ) : EReal)) := by
          have hc : Continuous (fun x : ℝ ↦ x * t - |x - 1| / 2) := by fun_prop
          have h0 : (0 : ℝ) * t - |(0 : ℝ) - 1| / 2 = -1 / 2 := by norm_num
          exact h0 ▸ (continuous_coe_real_ereal.tendsto _).comp
            ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx ↦
          coe_mul_sub_le_fDivConjugate (fun u : ℝ ↦ |u - 1| / 2) hx t)
      · rw [max_eq_left ht']
        simpa using coe_le_fDivConjugate (f := fun x : ℝ ↦ |x - 1| / 2) (by norm_num) t
  · by_contra hne
    have hgt : 0 < t - 1 / 2 := by linarith
    set y : ℝ := (fDivConjugate (fun u : ℝ ↦ |u - 1| / 2) t).toReal + 1
    set x : ℝ := max 1 ((y + 1) / (t - 1 / 2))
    have hx1 : 1 ≤ x := le_max_left _ _
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    have hle := mul_sub_toReal_fDivConjugate_le (f := fun u : ℝ ↦ |u - 1| / 2) hxpos hne
    rw [abs_of_nonneg (sub_nonneg.mpr hx1)] at hle
    have hmul : y + 1 ≤ x * (t - 1 / 2) :=
      (div_le_iff₀ hgt).mp (le_max_right (1 : ℝ) ((y + 1) / (t - 1 / 2)))
    linarith

/-- **Total-variation $f$-divergence bridge**: for probability measures $P \ll Q$, the
$f$-divergence generated by $f_{\mathrm{TV}}(t) = |t - 1| / 2$ equals
$\mathrm{ENNReal.ofReal}(d_{\mathrm{TV}}(P, Q))$. -/
theorem fDiv_abs_sub_one_div_two_eq_probTvDist {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv (fun t : ℝ ↦ |t - 1| / 2) P Q = ENNReal.ofReal (probTvDist P Q) := by
  rw [fDiv_abs_sub_one_div_two hPQ, probTvDist_def]
  congr 1
  ring

/-- **Unconditional variational characterization of total variation distance**: for arbitrary
probability measures $P, Q$ (without requiring $P \ll Q$),
$d_{\mathrm{TV}}(P, Q) = \sup_{|T| \le 1/2} (\mathbb{E}_P[T] - \mathbb{E}_Q[T])$. -/
theorem probTvDist_eq_sSup_integral_sub (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q =
      sSup ((fun T : α → ℝ ↦ (∫ x, T x ∂P) - ∫ x, T x ∂Q) ''
        {T : α → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2}) := by
  have hzero_mem : (fun _ : α ↦ (0 : ℝ)) ∈ {T : α → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2} :=
    ⟨measurable_const, fun _ ↦ by norm_num⟩
  have hne : ((fun T : α → ℝ ↦ (∫ x, T x ∂P) - ∫ x, T x ∂Q) ''
      {T : α → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2}).Nonempty :=
    ⟨_, ⟨_, hzero_mem, rfl⟩⟩
  have hle_tv : ∀ T ∈ {T : α → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2},
      (∫ x, T x ∂P) - ∫ x, T x ∂Q ≤ probTvDist P Q := by
    rintro T ⟨hT_meas, hT_bd⟩
    have habs := abs_integral_sub_integral_le_two_mul_probTvDist P Q hT_meas
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (Eventually.of_forall hT_bd) (Eventually.of_forall hT_bd)
    have hmul : 2 * (1 / 2 : ℝ) * probTvDist P Q = probTvDist P Q := by ring
    rw [hmul] at habs
    exact (le_abs_self _).trans habs
  have hbdd : BddAbove ((fun T : α → ℝ ↦ (∫ x, T x ∂P) - ∫ x, T x ∂Q) ''
      {T : α → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2}) := by
    refine ⟨probTvDist P Q, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact hle_tv T hT
  apply le_antisymm
  · rw [probTvDist_eq_iSup_abs_measureReal_sub P Q]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      have heval (A : Set α) (hA : MeasurableSet A) :
          P.real A - Q.real A ≤
            sSup ((fun T : α → ℝ ↦ (∫ x, T x ∂P) - ∫ x, T x ∂Q) ''
              {T : α → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2}) := by
        let TA : α → ℝ := A.indicator (fun _ ↦ (1 / 2 : ℝ)) - Aᶜ.indicator (fun _ ↦ (1 / 2 : ℝ))
        have hTA_meas : Measurable TA :=
          (measurable_const.indicator hA).sub (measurable_const.indicator hA.compl)
        have hTA_bd : ∀ x, |TA x| ≤ 1 / 2 := fun x ↦ by
          dsimp only [TA, Pi.sub_apply]
          by_cases hx : x ∈ A
          · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (not_not.mpr hx)]
            norm_num
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx]
            norm_num
        have hTA_int (μ : Measure α) [IsProbabilityMeasure μ] :
            ∫ x, TA x ∂μ = μ.real A - 1 / 2 := by
          have hi1 : Integrable (A.indicator fun _ : α ↦ (1 / 2 : ℝ)) μ :=
            (integrable_const _).indicator hA
          have hi2 : Integrable (Aᶜ.indicator fun _ : α ↦ (1 / 2 : ℝ)) μ :=
            (integrable_const _).indicator hA.compl
          change ∫ x, (A.indicator (fun _ ↦ (1 / 2 : ℝ)) x -
              Aᶜ.indicator (fun _ ↦ (1 / 2 : ℝ)) x) ∂μ = μ.real A - 1 / 2
          rw [integral_sub hi1 hi2, integral_indicator_const _ hA,
            integral_indicator_const _ hA.compl, smul_eq_mul, smul_eq_mul,
            measureReal_compl hA, probReal_univ]
          ring
        have hdiff : (∫ x, TA x ∂P) - ∫ x, TA x ∂Q = P.real A - Q.real A := by
          rw [hTA_int P, hTA_int Q]
          ring
        rw [← hdiff]
        exact le_csSup hbdd ⟨TA, ⟨hTA_meas, hTA_bd⟩, rfl⟩
      rw [abs_eq_max_neg]
      refine max_le (heval B hB) ?_
      have hcompl : -(P.real B - Q.real B) = P.real Bᶜ - Q.real Bᶜ := by
        rw [measureReal_compl hB, measureReal_compl hB, probReal_univ, probReal_univ]
        ring
      rw [hcompl]
      exact heval Bᶜ hB.compl
    · rw [ciSup_neg hB, Real.sSup_empty]
      have h0 : (∫ x, (0 : ℝ) ∂P) - ∫ x, (0 : ℝ) ∂Q = 0 := by simp
      exact h0.ge.trans (le_csSup hbdd ⟨_, hzero_mem, rfl⟩)
  · refine csSup_le hne ?_
    rintro _ ⟨T, hT, rfl⟩
    exact hle_tv T hT

/-- **Unconditional variational representation of total variation distance via
`fDivVariationalObj`**: for arbitrary probability measures $P, Q$,
$d_{\mathrm{TV}}(P, Q) =
\sup_{|T| \le 1/2} \mathrm{fDivVariationalObj}\,f_{\mathrm{TV}}\,P\,Q\,T$. -/
theorem probTvDist_eq_sSup_fDivVariationalObj (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q =
      sSup (fDivVariationalObj (fun t : ℝ ↦ |t - 1| / 2) P Q ''
        {T : α → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2}) := by
  rw [probTvDist_eq_sSup_integral_sub P Q]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun T ↦ and_congr_right fun hT ↦ ?_
  have heq : (fun x ↦ (fDivConjugate (fun t : ℝ ↦ |t - 1| / 2) (T x)).toReal) = T := by
    ext x
    have hbd := abs_le.mp (hT.2 x)
    have hlo : (-1 / 2 : ℝ) ≤ T x := by linarith
    rw [fDivConjugate_abs_sub_one_div_two, ite_eq_left hbd.2, EReal.toReal_coe, max_eq_left hlo]
  rw [fDivVariationalObj_def, heq]

/-- **Scheffé's $L^1$ density identity** for `probTvDist`: for nonnegative integrable densities
$p, q : \alpha \to \mathbb{R}$ with respect to a reference measure $\nu$,
$d_{\mathrm{TV}}(p\,\mathrm{d}\nu, q\,\mathrm{d}\nu) =
\frac{1}{2} \int |p(x) - q(x)|\,\mathrm{d}\nu(x)$. -/
theorem probTvDist_withDensity_eq_half_integral (ν : Measure α) {p q : α → ℝ}
    (hp : Integrable p ν) (hq : Integrable q ν)
    (hp0 : ∀ᵐ x ∂ν, 0 ≤ p x) (hq0 : ∀ᵐ x ∂ν, 0 ≤ q x) :
    probTvDist (ν.withDensity fun x ↦ ENNReal.ofReal (p x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂ν := by
  set P := ν.withDensity fun x ↦ ENNReal.ofReal (p x)
  set Q := ν.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hPfin : IsFiniteMeasure P := isFiniteMeasure_withDensity hp.lintegral_lt_top.ne
  have hQfin : IsFiniteMeasure Q := isFiniteMeasure_withDensity hq.lintegral_lt_top.ne
  obtain ⟨p', hp'_meas, hp'_eq⟩ := hp.aemeasurable
  obtain ⟨q', hq'_meas, hq'_eq⟩ := hq.aemeasurable
  let s : Set α := {x | p' x ≤ q' x}
  have hs : MeasurableSet s := measurableSet_le hp'_meas hq'_meas
  have hps_le : ∀ᵐ x ∂ν.restrict s, p x ≤ q x := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hp'_eq, ae_restrict_of_ae hq'_eq]
      with x hxs hpx hqx
    exact hpx.le.trans (hxs.trans hqx.symm.le)
  have hqs_le : ∀ᵐ x ∂ν.restrict sᶜ, q x ≤ p x := by
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae hp'_eq, ae_restrict_of_ae hq'_eq]
      with x hxs hpx hqx
    have hlt : q' x < p' x := not_le.mp hxs
    exact hqx.le.trans (hlt.le.trans hpx.symm.le)
  have hPQ_on : P.restrict s ≤ Q.restrict s := by
    rw [restrict_withDensity hs, restrict_withDensity hs]
    exact withDensity_mono (hps_le.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
  have hQP_on : Q.restrict sᶜ ≤ P.restrict sᶜ := by
    rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
    exact withDensity_mono (hqs_le.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
  have hP_eval (A : Set α) (hA : MeasurableSet A) :
      (P.restrict A).real univ = ∫ x in A, p x ∂ν := by
    rw [measureReal_restrict_apply_univ, measureReal_def, withDensity_apply _ hA,
      ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hp0)
        hp.aestronglyMeasurable.restrict]
  have hQ_eval (A : Set α) (hA : MeasurableSet A) :
      (Q.restrict A).real univ = ∫ x in A, q x ∂ν := by
    rw [measureReal_restrict_apply_univ, measureReal_def, withDensity_apply _ hA,
      ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hq0)
        hq.aestronglyMeasurable.restrict]
  rw [probTvDist_def, ← tvDist_restrict_add_compl (μ := P) (ν := Q) hs,
    tvDist_of_le hPQ_on, tvDist_of_ge hQP_on, hP_eval s hs, hQ_eval s hs,
    hP_eval sᶜ hs.compl, hQ_eval sᶜ hs.compl,
    ← integral_sub hq.integrableOn hp.integrableOn,
    ← integral_sub hp.integrableOn hq.integrableOn]
  congr 1
  calc
    (∫ x in s, (q x - p x) ∂ν) + ∫ x in sᶜ, (p x - q x) ∂ν
      = (∫ x in s, |p x - q x| ∂ν) + ∫ x in sᶜ, |p x - q x| ∂ν := by
          congr 1
          · refine integral_congr_ae (hps_le.mono fun x hx ↦ ?_)
            dsimp only
            rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
          · refine integral_congr_ae (hqs_le.mono fun x hx ↦ ?_)
            dsimp only
            rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    _ = ∫ x, |p x - q x| ∂ν := integral_add_compl hs (hp.sub hq).abs

end TotalVariation

/-! ### Non-vacuity witness on `Bool` -/

section Witness

/-- **Non-vacuity witness for variational $f$-divergence representation on `Bool`**:
for $P = \mathrm{Ber}(1/4)$ and $Q = \mathrm{Ber}(1/2)$ on `Bool` with the TV generator
$f_{\mathrm{TV}}(t) = |t - 1| / 2$, one has $P \ll Q$, $d_{\mathrm{TV}}(P, Q) = 1/4$, and an
explicit admissible test function $T$ attaining
$\mathrm{fDivVariationalObj}\,f_{\mathrm{TV}}\,P\,Q\,T = d_{\mathrm{TV}}(P, Q) = 1/4$. -/
theorem exists_bool_fDiv_variational_witness :
    ∃ (P Q : Measure Bool) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (T : Bool → ℝ),
      P ≪ Q ∧
      IsFDivAdmissible (fun t : ℝ ↦ |t - 1| / 2) P Q T ∧
      fDivVariationalObj (fun t : ℝ ↦ |t - 1| / 2) P Q T = 1 / 4 ∧
      probTvDist P Q = 1 / 4 := by
  classical
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
  let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let T : Bool → ℝ := fun b ↦ if b then -1 / 2 else 1 / 2
  have hQ_pos (b : Bool) : Q {b} ≠ 0 := by
    have hreal : Q.real {b} = 1 / 2 := by
      cases b
      · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
          (by simp) rfl]; norm_num
      · exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
          rfl (by simp)
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal
    norm_num at hreal
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
  have hT_bd : ∀ b, |T b| ≤ 1 / 2 := fun b ↦ by cases b <;> norm_num [T]
  have hconj (b : Bool) : fDivConjugate (fun t : ℝ ↦ |t - 1| / 2) (T b) = (T b : EReal) := by
    have hbd := abs_le.mp (hT_bd b)
    have hlo : (-1 / 2 : ℝ) ≤ T b := by linarith
    rw [fDivConjugate_abs_sub_one_div_two, ite_eq_left hbd.2, max_eq_left hlo]
  have hadm : IsFDivAdmissible (fun t : ℝ ↦ |t - 1| / 2) P Q T := by
    refine ⟨Measurable.of_discrete, Integrable.of_finite,
      Eventually.of_forall fun b ↦ by rw [hconj b]; exact EReal.coe_ne_top _,
      Integrable.of_finite⟩
  have hP_true : P.real {true} = 1 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)
  have hP_false : P.real {false} = 3 / 4 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]; norm_num
  have hQ_true : Q.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)
  have hQ_false : Q.real {false} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]; norm_num
  have hobj : fDivVariationalObj (fun t : ℝ ↦ |t - 1| / 2) P Q T = 1 / 4 := by
    have hfun : (fun b ↦ (fDivConjugate (fun t : ℝ ↦ |t - 1| / 2) (T b)).toReal) = T := by
      ext b; rw [hconj b, EReal.toReal_coe]
    rw [fDivVariationalObj_def, hfun, integral_fintype Integrable.of_finite,
      integral_fintype Integrable.of_finite, Fintype.sum_bool, Fintype.sum_bool]
    simp only [smul_eq_mul, hP_true, hP_false, hQ_true, hQ_false, T, ite_true]
    norm_num
  have htv : probTvDist P Q = 1 / 4 := by
    apply le_antisymm
    · rw [probTvDist_eq_iSup_abs_measureReal_sub P Q]
      refine ciSup_le fun s ↦ ?_
      by_cases hs : MeasurableSet s
      · rw [ciSup_pos hs]
        by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
        · have hs_eq : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
          rw [hs_eq, probReal_univ, probReal_univ]; norm_num
        · have hs_eq : s = {true} := by ext b; cases b <;> simp [ht, hf]
          rw [hs_eq, hP_true, hQ_true]; norm_num
        · have hs_eq : s = {false} := by ext b; cases b <;> simp [ht, hf]
          rw [hs_eq, hP_false, hQ_false]; norm_num
        · have hs_eq : s = ∅ := by ext b; cases b <;> simp [ht, hf]
          rw [hs_eq, measureReal_empty, measureReal_empty]; norm_num
      · rw [ciSup_neg hs, Real.sSup_empty]; norm_num
    · have hle := abs_measureReal_sub_le_probTvDist P Q (measurableSet_singleton false)
      rw [hP_false, hQ_false] at hle
      norm_num at hle
      exact hle
  exact ⟨P, Q, inferInstance, inferInstance, T, hPQ, hadm, hobj, htv⟩

end Witness

end InformationTheory
