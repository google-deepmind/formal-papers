module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Complex Rational Functions and the Bivariate Valiron--Mohon'ko Theorem

Complex-analytic evaluation for `r : RatFunc ℂ` and bivariate polynomials
`P : Polynomial (RatFunc ℂ)` composed with a meromorphic `f : ℂ → ℂ`, culminating in the
unconditional bivariate Valiron--Mohon'ko theorem and generic local meromorphic order formulas.

## Main declarations

* `ValueDistribution.evalRatFunc`, `ValueDistribution.meromorphic_evalRatFunc`,
  `ValueDistribution.finite_poles_evalRatFunc`, `ValueDistribution.finite_zeros_evalRatFunc`,
  `ValueDistribution.evalRatFunc_injective_codiscrete`,
  `ValueDistribution.isBigO_characteristic_evalRatFunc_log`,
  `ValueDistribution.isBigO_proximity_evalRatFunc_log`,
  `ValueDistribution.isBigO_logCounting_evalRatFunc_log`.
* `ValueDistribution.IsConstRatFunc`, `ValueDistribution.evalRatFunc_const_iff`,
  `ValueDistribution.finite_deriv_evalRatFunc_zeros_of_not_const`,
  `ValueDistribution.IsRationalFunction`,
  `ValueDistribution.IsRationalFunction.isBigO_characteristic_log`.
* `ValueDistribution.evalRatPoly`, `ValueDistribution.meromorphic_evalRatPoly`,
  `ValueDistribution.evalRatPoly_ne_zero_of_isLittleO_log`,
  `ValueDistribution.evalRatPoly_ne_zero_of_transcendental`.
* `ValueDistribution.isBigO_characteristic_evalRatPoly_div_sub_log`,
  `ValueDistribution.meromorphicOrderAt_evalRatPoly_div_at_pole`,
  `ValueDistribution.meromorphicOrderAt_evalRatPoly_div_at_root`,
  `ValueDistribution.meromorphicOrderAt_evalRatPoly_div_nonneg_of_splits`.
-/

public section

open Asymptotics Filter MeromorphicOn Metric Polynomial Real Set Topology

namespace ValueDistribution

/-! ### Private Utilities -/

private lemma false_of_codiscrete_false (h : ∀ᶠ _ : ℂ in codiscrete ℂ, False) : False :=
  (Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h (0 : ℂ))).elim fun _ hf ↦ hf

private lemma finite_poly_roots {p : ℂ[X]} (hp : p ≠ 0) : {z : ℂ | p.eval z = 0}.Finite :=
  p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]; exact hz

private lemma poly_eval_ne_zero_codiscrete {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]; intro z
  have hopen : IsOpen ({w : ℂ | p.eval w = 0} \ {z})ᶜ :=
    ((finite_poly_roots hp).subset sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

private lemma analyticAt_poly_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w ↦ p.eval w) z :=
  p.differentiable.analyticAt z

private lemma meromorphic_poly_eval (p : ℂ[X]) : Meromorphic fun w ↦ p.eval w :=
  fun z ↦ (analyticAt_poly_eval p z).meromorphicAt

private lemma meromorphicOrderAt_eq_of_codiscrete {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g)
    (z : ℂ) : meromorphicOrderAt f z = meromorphicOrderAt g z :=
  meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp h z)

private lemma meromorphicOrderAt_ne_top_of_not_codiscrete_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hne (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)

private lemma meromorphicOrderAt_poly_ne_top {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ p.eval w) z ≠ ⊤ :=
  meromorphicOrderAt_ne_top_of_not_codiscrete_zero (meromorphic_poly_eval p)
    (fun h0 ↦ false_of_codiscrete_false <| by
      filter_upwards [h0, poly_eval_ne_zero_codiscrete hp] with w hw hne; exact hne hw) z

private lemma meromorphicOrderAt_mul' {f g : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z)
    (hg : MeromorphicAt g z) :
    meromorphicOrderAt (fun w ↦ f w * g w) z = meromorphicOrderAt f z + meromorphicOrderAt g z :=
  meromorphicOrderAt_mul hf hg

private lemma meromorphicOrderAt_pow' {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) (n : ℕ) :
    meromorphicOrderAt (fun w ↦ f w ^ n) z = n * meromorphicOrderAt f z := meromorphicOrderAt_pow hf

private lemma meromorphicOrderAt_inv' {f : ℂ → ℂ} {z : ℂ} :
    meromorphicOrderAt (fun w ↦ (f w)⁻¹) z = -meromorphicOrderAt f z := meromorphicOrderAt_inv

private lemma meromorphicOrderAt_div' {f g : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z)
    (hg : MeromorphicAt g z) :
    meromorphicOrderAt (fun w ↦ f w / g w) z = meromorphicOrderAt f z - meromorphicOrderAt g z :=
  meromorphicOrderAt_div hf hg

private lemma nat_mul_nonneg_withTop (i : ℕ) {x : WithTop ℤ} (hx : 0 ≤ x) :
    0 ≤ (i : WithTop ℤ) * x := by
  cases x with
  | top => by_cases hi : i = 0 <;> simp [hi]
  | coe n =>
    have hn : 0 ≤ n := by exact_mod_cast hx
    rw [show (i : WithTop ℤ) = ((i : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_mul,
      ← WithTop.coe_zero]
    exact WithTop.coe_le_coe.mpr (mul_nonneg (Nat.cast_nonneg i) hn)

private lemma negPart_divisor_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (h : 0 ≤ meromorphicOrderAt f z) : (divisor f univ)⁻ z = 0 := by
  rw [Function.locallyFinsuppWithin.negPart_apply, negPart_eq_zero,
    divisor_apply hf.meromorphicOn (mem_univ z)]
  exact WithTop.untop₀_nonneg.mpr h

private lemma negPart_divisor_eq_neg {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ} {n : ℤ}
    (hn : meromorphicOrderAt f z = (n : WithTop ℤ)) (hneg : n < 0) : (divisor f univ)⁻ z = -n := by
  rw [Function.locallyFinsuppWithin.negPart_apply, negPart_def,
    divisor_apply hf.meromorphicOn (mem_univ z), hn, WithTop.untop₀_coe, max_eq_left (by omega)]

private lemma circleIntegrable_const_mul {g : ℂ → ℝ} {c : ℂ} {r a : ℝ}
    (hg : CircleIntegrable g c r) : CircleIntegrable (fun z ↦ a * g z) c r :=
  IntervalIntegrable.const_mul hg a

private lemma circleIntegrable_fun_add {g₁ g₂ : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (h₁ : CircleIntegrable g₁ c r) (h₂ : CircleIntegrable g₂ c r) :
    CircleIntegrable (fun z ↦ g₁ z + g₂ z) c r := h₁.add h₂

private lemma circleAverage_const_mul_posLog (d : ℕ) (f : ℂ → ℂ) (r : ℝ) :
    circleAverage (fun z ↦ (d : ℝ) * posLog ‖f z‖) 0 r = (d : ℝ) * proximity f ⊤ r := by
  rw [proximity_top, ← smul_eq_mul]
  simpa [smul_eq_mul] using
    circleAverage_fun_smul (a := (d : ℝ)) (f := fun z ↦ posLog ‖f z‖) (c := 0) (R := r)

private lemma circleAverage_nonneg_of_codiscreteWithin {G : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hG : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), 0 ≤ G z) : 0 ≤ circleAverage G 0 r := by
  rw [circleAverage_congr_codiscreteWithin (hG.mono fun _ h ↦ (abs_of_nonneg h).symm) hr]
  exact circleAverage_nonneg_of_nonneg fun _ _ ↦ abs_nonneg _

private lemma le_meromorphicOrderAt_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → ℂ → ℂ) {z : ℂ} {k : WithTop ℤ} (hg : ∀ i ∈ s, MeromorphicAt (g i) z)
    (hord : ∀ i ∈ s, k ≤ meromorphicOrderAt (g i) z) :
    k ≤ meromorphicOrderAt (fun w ↦ ∑ i ∈ s, g i w) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)]; exact le_top
  | insert a t ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a t, g i w) = g a + fun w ↦ ∑ i ∈ t, g i w from
      funext fun w ↦ Finset.sum_insert ha]
    exact (le_min (hord a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hord i (Finset.mem_insert_of_mem hi)))).trans
      (meromorphicOrderAt_add (hg a (Finset.mem_insert_self a t))
        (MeromorphicAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma norm_poly_eval_le (p : ℂ[X]) {M : ℕ} (hM : p.natDegree ≤ M) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ j ∈ p.support, ‖p.coeff j‖) * max 1 ‖z‖ ^ M := by
  rw [eval_eq_sum, sum_def]; refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_; rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) j).trans
    (pow_le_pow_right₀ (le_max_left 1 ‖z‖) ((le_natDegree_of_mem_supp j hj).trans hM)))
    (norm_nonneg _)

private lemma posLog_div_eq_log_max_sub_log {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    posLog (u / v) = log (max u v) - log v := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, sub_self, posLog_eq_zero_iff, abs_of_nonneg (div_nonneg hu hv.le)]
    exact (div_le_one hv).mpr h
  · rw [max_eq_left h,
      posLog_eq_log (by rw [abs_of_nonneg (div_nonneg hu hv.le)]; exact (one_le_div hv).mpr h),
      log_div (hv.trans_le h).ne' hv.ne']

private lemma homogeneous_characteristic_div {A B : ℂ → ℂ} (hA : Meromorphic A)
    (hB : Meromorphic B) (hBord : ∀ z, meromorphicOrderAt B z ≠ ⊤) {r : ℝ} (hr : r ≠ 0) :
    CircleIntegrable (fun z ↦ log (max ‖A z‖ ‖B z‖)) 0 r ∧
    characteristic (fun z ↦ A z / B z) ⊤ r = circleAverage (fun z ↦ log (max ‖A z‖ ‖B z‖)) 0 r +
      ((divisor (fun z ↦ A z / B z) univ)⁻ - divisor B univ).logCounting r -
      log ‖meromorphicTrailingCoeffAt B 0‖ := by
  have hABm : Meromorphic (fun z ↦ A z / B z) := hA.fun_div hB
  have hcod : (fun z ↦ log (max ‖A z‖ ‖B z‖)) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)]
      fun z ↦ posLog ‖A z / B z‖ + log ‖B z‖ := by
    filter_upwards [codiscreteWithin_setOfPred_ne_zero hB.meromorphicOn fun z _ ↦ hBord z]
      with z hBz
    rw [norm_div, posLog_div_eq_log_max_sub_log (norm_nonneg _) (norm_pos_iff.mpr hBz)]; ring
  have hBlog : CircleIntegrable (fun z ↦ log ‖B z‖) 0 r :=
    (hB.meromorphicOn (s := sphere (0 : ℂ) |r|)).circleIntegrable_log_norm
  refine ⟨(circleIntegrable_fun_add hABm.meromorphicOn.circleIntegrable_posLog_norm
      hBlog).congr_codiscreteWithin hcod.symm, ?_⟩
  have havg : circleAverage (fun z ↦ log (max ‖A z‖ ‖B z‖)) 0 r =
      proximity (fun z ↦ A z / B z) ⊤ r + circleAverage (fun z ↦ log ‖B z‖) 0 r := by
    rw [circleAverage_congr_codiscreteWithin hcod hr,
      circleAverage_fun_add hABm.meromorphicOn.circleIntegrable_posLog_norm hBlog, proximity_top]
  have hjensen : circleAverage (fun z ↦ log ‖B z‖) 0 r =
      (divisor B univ).logCounting r + log ‖meromorphicTrailingCoeffAt B 0‖ := by
    linarith [Function.locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const hB hr]
  have hcnt : ((divisor (fun z ↦ A z / B z) univ)⁻ - divisor B univ).logCounting r =
      logCounting (fun z ↦ A z / B z) ⊤ r - (divisor B univ).logCounting r := by
    rw [map_sub, Pi.sub_apply, logCounting_top]
  simp only [characteristic, Pi.add_apply]; linarith

private lemma negPart_div_sub_divisor_apply {A B : ℂ → ℂ} (hA : Meromorphic A) (hB : Meromorphic B)
    (hAord : ∀ z, meromorphicOrderAt A z ≠ ⊤) (hBord : ∀ z, meromorphicOrderAt B z ≠ ⊤) (z : ℂ) :
    ((divisor (fun w ↦ A w / B w) univ)⁻ - divisor B univ) z =
      -min (divisor A univ z) (divisor B univ z) := by
  have hABm : Meromorphic (fun w ↦ A w / B w) := hA.fun_div hB
  lift meromorphicOrderAt A z to ℤ using hAord z with a ha
  lift meromorphicOrderAt B z to ℤ using hBord z with b hb
  have hdiv : meromorphicOrderAt (fun w ↦ A w / B w) z = ((a - b : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_div' (hA z) (hB z), ← ha, ← hb]; norm_cast
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
    Function.locallyFinsuppWithin.negPart_apply, negPart_def,
    divisor_apply hABm.meromorphicOn (mem_univ z), divisor_apply hA.meromorphicOn (mem_univ z),
    divisor_apply hB.meromorphicOn (mem_univ z), hdiv, ← ha, ← hb]
  change max (-(a - b)) 0 - b = -min a b
  rcases le_total a b with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> omega

/-! ### Section 1: Complex Evaluation of `RatFunc ℂ` -/

/-- Evaluate a univariate complex rational function `r : RatFunc ℂ` at `z : ℂ` via its canonical
reduced numerator and denominator. -/
noncomputable def evalRatFunc (r : RatFunc ℂ) (z : ℂ) : ℂ := r.num.eval z / r.denom.eval z

/-- Definitional unfolding of `evalRatFunc`. -/
theorem evalRatFunc_def (r : RatFunc ℂ) (z : ℂ) :
    evalRatFunc r z = r.num.eval z / r.denom.eval z := by rfl

@[simp] theorem evalRatFunc_zero (z : ℂ) : evalRatFunc 0 z = 0 := by simp [evalRatFunc]

@[simp] theorem evalRatFunc_one (z : ℂ) : evalRatFunc 1 z = 1 := by simp [evalRatFunc]

@[simp] theorem evalRatFunc_C (c z : ℂ) : evalRatFunc (RatFunc.C c) z = c := by simp [evalRatFunc]

@[simp] theorem evalRatFunc_X (z : ℂ) : evalRatFunc RatFunc.X z = z := by simp [evalRatFunc]

/-- Evaluation of a polynomial embedded in `RatFunc ℂ` agrees pointwise with `Polynomial.eval`. -/
theorem evalRatFunc_algebraMap (p : ℂ[X]) (z : ℂ) :
    evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) p) z = p.eval z := by
  simp [evalRatFunc, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

/-- Pointwise negation compatibility for `evalRatFunc`. -/
theorem evalRatFunc_neg (r : RatFunc ℂ) (z : ℂ) : evalRatFunc (-r) z = -evalRatFunc r z := by
  have hrel := RatFunc.num_denom_neg r
  have hden : (-r).denom = r.denom := eq_of_monic_of_associated (RatFunc.monic_denom (-r))
    (RatFunc.monic_denom r) <| associated_of_dvd_dvd
      ((RatFunc.isCoprime_num_denom (-r)).symm.dvd_of_dvd_mul_left ⟨-r.num, by rw [hrel]; ring⟩)
      ((RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left
        ⟨-(-r).num, by linear_combination hrel⟩)
  have hnum : (-r).num = -r.num := by
    rw [hden] at hrel; exact mul_right_cancel₀ (RatFunc.denom_ne_zero r) hrel
  simp [evalRatFunc, hnum, hden, neg_div]

/-- Any fraction presentation `r = p / q` with `q ≠ 0` agrees with `evalRatFunc r` on a
codiscrete subset of `ℂ`. -/
theorem evalRatFunc_eq_div_eventuallyEq {r : RatFunc ℂ} {p q : ℂ[X]} (hq : q ≠ 0)
    (hr : r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) :
    evalRatFunc r =ᶠ[codiscrete ℂ] fun z ↦ p.eval z / q.eval z := by
  have hmul : r.num * q = p * r.denom := RatFunc.algebraMap_injective ℂ <| by
    simpa [map_mul] using (div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))
      (RatFunc.algebraMap_ne_zero hq)).mp (by rw [RatFunc.num_div_denom, hr])
  filter_upwards [poly_eval_ne_zero_codiscrete (RatFunc.denom_ne_zero r),
    poly_eval_ne_zero_codiscrete hq] with z hdz hqz
  rw [evalRatFunc, div_eq_div_iff hdz hqz]
  simpa [eval_mul] using congr_arg (Polynomial.eval z) hmul

/-- Addition compatibility for `evalRatFunc` on a codiscrete subset of `ℂ`. -/
theorem evalRatFunc_add_eventuallyEq (r₁ r₂ : RatFunc ℂ) :
    evalRatFunc (r₁ + r₂) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc r₁ z + evalRatFunc r₂ z := by
  have hfrac : r₁ + r₂ = algebraMap ℂ[X] (RatFunc ℂ) (r₁.num * r₂.denom + r₂.num * r₁.denom) /
      algebraMap ℂ[X] (RatFunc ℂ) (r₁.denom * r₂.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₁))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₂)), map_add, map_mul, map_mul, map_mul]
    ring
  filter_upwards [evalRatFunc_eq_div_eventuallyEq
      (mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)) hfrac,
    poly_eval_ne_zero_codiscrete (RatFunc.denom_ne_zero r₁),
    poly_eval_ne_zero_codiscrete (RatFunc.denom_ne_zero r₂)] with z hz hd1 hd2
  rw [hz, evalRatFunc, evalRatFunc]; simp only [eval_add, eval_mul]; field_simp [hd1, hd2]

/-- Subtraction compatibility for `evalRatFunc` on a codiscrete subset of `ℂ`. -/
theorem evalRatFunc_sub_eventuallyEq (r₁ r₂ : RatFunc ℂ) :
    evalRatFunc (r₁ - r₂) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc r₁ z - evalRatFunc r₂ z := by
  rw [sub_eq_add_neg]; filter_upwards [evalRatFunc_add_eventuallyEq r₁ (-r₂)] with z hz
  rw [hz, evalRatFunc_neg, sub_eq_add_neg]

/-- Multiplication compatibility for `evalRatFunc` on a codiscrete subset of `ℂ`. -/
theorem evalRatFunc_mul_eventuallyEq (r₁ r₂ : RatFunc ℂ) :
    evalRatFunc (r₁ * r₂) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc r₁ z * evalRatFunc r₂ z := by
  have hfrac : r₁ * r₂ = algebraMap ℂ[X] (RatFunc ℂ) (r₁.num * r₂.num) /
      algebraMap ℂ[X] (RatFunc ℂ) (r₁.denom * r₂.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
    rw [div_mul_div_comm, map_mul, map_mul]
  filter_upwards [evalRatFunc_eq_div_eventuallyEq
      (mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)) hfrac] with z hz
  rw [hz, evalRatFunc, evalRatFunc, eval_mul, eval_mul, div_mul_div_comm]

/-- Inversion compatibility for `evalRatFunc` on a codiscrete subset of `ℂ`. -/
theorem evalRatFunc_inv_eventuallyEq (r : RatFunc ℂ) :
    evalRatFunc r⁻¹ =ᶠ[codiscrete ℂ] fun z ↦ (evalRatFunc r z)⁻¹ := by
  by_cases hr : r = 0
  · subst hr; filter_upwards with z; simp
  · have hfrac : r⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) r.denom / algebraMap ℂ[X] (RatFunc ℂ) r.num := by
      conv_lhs => rw [← RatFunc.num_div_denom r]; rw [inv_div]
    filter_upwards [evalRatFunc_eq_div_eventuallyEq (RatFunc.num_ne_zero hr) hfrac] with z hz
    rw [hz, evalRatFunc, inv_div]

/-- Division compatibility for `evalRatFunc` on a codiscrete subset of `ℂ`. -/
theorem evalRatFunc_div_eventuallyEq (r₁ r₂ : RatFunc ℂ) :
    evalRatFunc (r₁ / r₂) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc r₁ z / evalRatFunc r₂ z := by
  rw [div_eq_mul_inv]
  filter_upwards [evalRatFunc_mul_eventuallyEq r₁ r₂⁻¹, evalRatFunc_inv_eventuallyEq r₂]
    with z h1 h2
  rw [h1, h2, div_eq_mul_inv]

/-- Every complex rational function defines a meromorphic function on `ℂ`. -/
@[fun_prop]
theorem meromorphic_evalRatFunc (r : RatFunc ℂ) : Meromorphic (evalRatFunc r) :=
  (meromorphic_poly_eval r.num).fun_div (meromorphic_poly_eval r.denom)

/-- The set of poles of `evalRatFunc r` is finite. -/
theorem finite_poles_evalRatFunc (r : RatFunc ℂ) :
    {z : ℂ | meromorphicOrderAt (evalRatFunc r) z < 0}.Finite :=
  (finite_poly_roots (RatFunc.denom_ne_zero r)).subset fun z hz ↦ by
    change meromorphicOrderAt (evalRatFunc r) z < 0 at hz; by_contra hdz
    exact hz.not_ge ((analyticAt_poly_eval r.num z).div
      (analyticAt_poly_eval r.denom z) hdz).meromorphicOrderAt_nonneg

/-- The set of zeros of a nonzero rational function `evalRatFunc r` is finite. -/
theorem finite_zeros_evalRatFunc {r : RatFunc ℂ} (hr : r ≠ 0) :
    {z : ℂ | 0 < meromorphicOrderAt (evalRatFunc r) z}.Finite :=
  ((finite_poly_roots (RatFunc.num_ne_zero hr)).union
    (finite_poly_roots (RatFunc.denom_ne_zero r))).subset fun z hz ↦ by
    change 0 < meromorphicOrderAt (evalRatFunc r) z at hz
    by_contra hmem; rw [mem_union, not_or] at hmem
    have han : AnalyticAt ℂ (evalRatFunc r) z :=
      (analyticAt_poly_eval r.num z).div (analyticAt_poly_eval r.denom z) hmem.2
    exact hz.ne' (by rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (div_ne_zero hmem.1 hmem.2)]; simp)

/-- Codiscrete injectivity of `evalRatFunc`. -/
theorem evalRatFunc_injective_codiscrete {r₁ r₂ : RatFunc ℂ}
    (h : evalRatFunc r₁ =ᶠ[codiscrete ℂ] evalRatFunc r₂) : r₁ = r₂ := by
  set p : ℂ[X] := r₁.num * r₂.denom - r₂.num * r₁.denom
  have hp0 : p = 0 := by
    by_contra hp; exact false_of_codiscrete_false <| by
      filter_upwards [h, poly_eval_ne_zero_codiscrete (RatFunc.denom_ne_zero r₁),
        poly_eval_ne_zero_codiscrete (RatFunc.denom_ne_zero r₂),
        poly_eval_ne_zero_codiscrete hp] with z hz hd1 hd2 hpz
      exact hpz (by simp [p, (div_eq_div_iff hd1 hd2).mp hz])
  rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₁))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₂))]
  simpa [map_mul] using congr_arg (algebraMap ℂ[X] (RatFunc ℂ)) (sub_eq_zero.mp hp0)

/-- A rational function `r : RatFunc ℂ` is constant if it lies in the range of `RatFunc.C`. -/
def IsConstRatFunc (r : RatFunc ℂ) : Prop := r ∈ Set.range (RatFunc.C : ℂ → RatFunc ℂ)

@[simp, grind =]
theorem isConstRatFunc_iff (r : RatFunc ℂ) : IsConstRatFunc r ↔ ∃ c : ℂ, r = RatFunc.C c := by
  simp only [IsConstRatFunc, Set.mem_range, eq_comm]

/-- Every constant rational function `RatFunc.C c` satisfies `IsConstRatFunc`. -/
theorem isConstRatFunc_C (c : ℂ) : IsConstRatFunc (RatFunc.C c) :=
  (isConstRatFunc_iff _).mpr ⟨c, rfl⟩

/-- Non-vacuity witness: the indeterminate `RatFunc.X` is not constant. -/
theorem not_isConstRatFunc_X : ¬ IsConstRatFunc (RatFunc.X : RatFunc ℂ) := by
  rw [isConstRatFunc_iff]; rintro ⟨c, hc⟩
  have h := congr_arg (fun x : RatFunc ℂ ↦ x.num.natDegree) hc; simp at h

/-- A rational function `r : RatFunc ℂ` is constant if and only if `evalRatFunc r` agrees with a
constant outside a discrete subset of `ℂ`. -/
theorem evalRatFunc_const_iff (r : RatFunc ℂ) :
    IsConstRatFunc r ↔ ∃ c : ℂ, evalRatFunc r =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  rw [isConstRatFunc_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc ▸ EventuallyEq.of_eq (funext (evalRatFunc_C c))⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, evalRatFunc_injective_codiscrete ?_⟩⟩
  filter_upwards [hc] with z hz; rw [hz, evalRatFunc_C]

/-- Every non-constant rational function `r : RatFunc ℂ` has only finitely many critical points. -/
theorem finite_deriv_evalRatFunc_zeros_of_not_const {r : RatFunc ℂ} (hr : ¬ IsConstRatFunc r) :
    {z : ℂ | deriv (evalRatFunc r) z = 0}.Finite := by
  set p := r.num; set q := r.denom; set W : ℂ[X] := derivative p * q - p * derivative q
  have hW : W ≠ 0 := fun hW0 ↦ by
    have heq : derivative p * q = p * derivative q := sub_eq_zero.mp hW0
    have hq_dvd : q ∣ derivative q := (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left
      ⟨derivative p, by rw [← heq]; ring⟩
    have hqd0 : derivative q = 0 := by
      by_contra hne
      have h1 := natDegree_le_of_dvd hq_dvd hne
      have h2 := natDegree_derivative_lt (p := q) fun hq0 ↦
        hne (by rw [eq_C_of_natDegree_eq_zero hq0, derivative_C])
      omega
    have hpdeg : p.natDegree = 0 := derivative_eq_zero.mp <|
      (mul_eq_zero.mp (by rwa [hqd0, mul_zero] at heq)).resolve_right (RatFunc.denom_ne_zero r)
    exact hr ((isConstRatFunc_iff r).mpr
      ((RatFunc.eq_C_iff r).mpr ⟨hpdeg, derivative_eq_zero.mp hqd0⟩))
  refine ((finite_poly_roots (RatFunc.denom_ne_zero r)).union
    (finite_poly_roots hW)).subset fun z hz ↦ ?_
  change deriv (evalRatFunc r) z = 0 at hz; by_contra hmem; rw [mem_union, not_or] at hmem
  rw [show evalRatFunc r = (fun x ↦ p.eval x) / (fun x ↦ q.eval x) from rfl,
    ((p.hasDerivAt z).div (q.hasDerivAt z) hmem.1).deriv, div_eq_zero_iff] at hz
  exact hz.elim (fun h ↦ hmem.2 (by simpa [W] using h)) (fun h ↦ hmem.1 (sq_eq_zero_iff.mp h))

/-- A complex function `g : ℂ → ℂ` is rational if it agrees outside a discrete set with
`evalRatFunc r` for some `r : RatFunc ℂ`. -/
def IsRationalFunction (g : ℂ → ℂ) : Prop := ∃ r : RatFunc ℂ, g =ᶠ[codiscrete ℂ] evalRatFunc r

/-- Definitional characterization of `IsRationalFunction`. -/
theorem isRationalFunction_def (g : ℂ → ℂ) :
    IsRationalFunction g ↔ ∃ r : RatFunc ℂ, g =ᶠ[codiscrete ℂ] evalRatFunc r := Iff.rfl

/-- Every `evalRatFunc r` is a rational function. -/
theorem isRationalFunction_evalRatFunc (r : RatFunc ℂ) : IsRationalFunction (evalRatFunc r) :=
  ⟨r, EventuallyEq.rfl⟩

/-- Non-vacuity witness: `Complex.sin` is not a rational function. -/
theorem not_isRationalFunction_sin : ¬ IsRationalFunction Complex.sin := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h0 ↦ by
    subst h0
    have hnhds : ∀ᶠ z in 𝓝[≠] ((Real.pi / 2 : ℝ) : ℂ), Complex.sin z = 0 :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp (hr.mono fun z hz ↦ by simpa using hz) _
    have hne : ∀ᶠ z in 𝓝[≠] ((Real.pi / 2 : ℝ) : ℂ), Complex.sin z ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds <| Complex.continuous_sin.continuousAt.eventually_ne
        (by rw [← Complex.ofReal_sin, sin_pi_div_two, Complex.ofReal_one]; exact one_ne_zero)
    exact (hnhds.and hne).exists.elim fun _ h ↦ h.2 h.1
  have hsub : range (fun n : ℕ ↦ (((n : ℝ) * Real.pi : ℝ) : ℂ)) ⊆
      {z : ℂ | 0 < meromorphicOrderAt (evalRatFunc r) z} := by
    rintro _ ⟨n, rfl⟩
    change 0 < meromorphicOrderAt (evalRatFunc r) (((n : ℝ) * Real.pi : ℝ) : ℂ)
    rw [← meromorphicOrderAt_eq_of_codiscrete hr]
    have han := Complex.differentiable_sin.analyticAt (((n : ℝ) * Real.pi : ℝ) : ℂ)
    rw [han.meromorphicOrderAt_eq]
    have hne0 : analyticOrderAt Complex.sin (((n : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 :=
      mt han.analyticOrderAt_eq_zero.mp (not_not.mpr <| by
        rw [← Complex.ofReal_sin, sin_nat_mul_pi, Complex.ofReal_zero])
    cases hord : analyticOrderAt Complex.sin (((n : ℝ) * Real.pi : ℝ) : ℂ) with
    | top => simp
    | coe k =>
      rw [hord] at hne0; simp only [ENat.map_natCast, WithTop.coe_pos]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using hne0))
  exact infinite_range_of_injective (fun _ _ hmn ↦ Nat.cast_injective
    (mul_right_cancel₀ pi_ne_zero (Complex.ofReal_injective hmn)))
    ((finite_zeros_evalRatFunc hr0).subset hsub)

/-! ### Section 2: Evaluation of Bivariate Polynomials `Polynomial (RatFunc ℂ)` -/

/-- Evaluate a polynomial `P : Polynomial (RatFunc ℂ)` at `f : ℂ → ℂ` and `z : ℂ`. -/
noncomputable def evalRatPoly (P : Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  P.sum fun i c ↦ evalRatFunc c z * f z ^ i

/-- Definitional unfolding of `evalRatPoly`. -/
theorem evalRatPoly_def (P : Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    evalRatPoly P f z = P.sum fun i c ↦ evalRatFunc c z * f z ^ i := by rfl

@[simp] theorem evalRatPoly_zero (f : ℂ → ℂ) (z : ℂ) : evalRatPoly 0 f z = 0 := by
  simp [evalRatPoly]

@[simp] theorem evalRatPoly_one (f : ℂ → ℂ) (z : ℂ) : evalRatPoly 1 f z = 1 := by
  rw [evalRatPoly, ← C_1, sum_C_index (by simp)]; simp

@[simp] theorem evalRatPoly_C (c : RatFunc ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalRatPoly (C c) f z = evalRatFunc c z := by rw [evalRatPoly, sum_C_index (by simp)]; simp

@[simp] theorem evalRatPoly_X (f : ℂ → ℂ) (z : ℂ) : evalRatPoly X f z = f z := by
  rw [evalRatPoly, X, sum_monomial_index _ _ (by simp)]; simp

private lemma evalRatPoly_eq_sum_of_subset {R : Polynomial (RatFunc ℂ)} {s : Finset ℕ}
    (hs : R.support ⊆ s) (f : ℂ → ℂ) (z : ℂ) :
    evalRatPoly R f z = ∑ i ∈ s, evalRatFunc (R.coeff i) z * f z ^ i := by
  rw [evalRatPoly, sum_def]
  exact Finset.sum_subset hs fun i _ hi ↦ by
    rw [notMem_support_iff.mp hi, evalRatFunc_zero, zero_mul]

/-- Pointwise evaluation of `X - C c` at `f`. -/
theorem evalRatPoly_X_sub_C (c : RatFunc ℂ) (f : ℂ → ℂ) (z : ℂ) :
    evalRatPoly (X - C c) f z = f z - evalRatFunc c z := by
  have hsub : (X - C c).support ⊆ {0, 1} := fun i hi ↦ by
    simp only [mem_support_iff, coeff_sub, coeff_X, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h01; push Not at h01; exact hi (by simp [h01.1, h01.2])
  rw [evalRatPoly_eq_sum_of_subset hsub, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  simp [evalRatFunc_neg, sub_eq_add_neg, add_comm]

/-- Pointwise negation compatibility for `evalRatPoly`. -/
theorem evalRatPoly_neg (P : Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) (z : ℂ) :
    evalRatPoly (-P) f z = -evalRatPoly P f z := by
  simp only [evalRatPoly, sum_def, support_neg, coeff_neg, evalRatFunc_neg, neg_mul,
    Finset.sum_neg_distrib]

/-- Addition compatibility for `evalRatPoly` on a codiscrete subset of `ℂ`. -/
theorem evalRatPoly_add_eventuallyEq (P Q : Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatPoly (P + Q) f =ᶠ[codiscrete ℂ] fun z ↦ evalRatPoly P f z + evalRatPoly Q f z := by
  filter_upwards [(eventually_all_finset (P.support ∪ Q.support)).mpr fun i _ ↦
    evalRatFunc_add_eventuallyEq (P.coeff i) (Q.coeff i)] with z hz
  rw [evalRatPoly_eq_sum_of_subset support_add,
    evalRatPoly_eq_sum_of_subset Finset.subset_union_left,
    evalRatPoly_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [coeff_add, hz i hi, add_mul]

/-- Subtraction compatibility for `evalRatPoly` on a codiscrete subset of `ℂ`. -/
theorem evalRatPoly_sub_eventuallyEq (P Q : Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatPoly (P - Q) f =ᶠ[codiscrete ℂ] fun z ↦ evalRatPoly P f z - evalRatPoly Q f z := by
  rw [sub_eq_add_neg]; filter_upwards [evalRatPoly_add_eventuallyEq P (-Q) f] with z hz
  rw [hz, evalRatPoly_neg, sub_eq_add_neg]

private lemma evalRatPoly_monomial_mul_eventuallyEq (n : ℕ) (a : RatFunc ℂ)
    (Q : Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatPoly (monomial n a * Q) f =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatFunc a z * f z ^ n * evalRatPoly Q f z := by
  have hcoeff : ∀ k, (monomial n a * Q).coeff k = if n ≤ k then a * Q.coeff (k - n) else 0 :=
    fun k ↦ by
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, X_pow_mul, coeff_mul_X_pow']
      split_ifs <;> simp
  have hsub : (monomial n a * Q).support ⊆ Q.support.image (n + ·) := fun k hk ↦ by
    rw [mem_support_iff, hcoeff] at hk; split_ifs at hk with hnk
    · exact Finset.mem_image.mpr ⟨k - n, mem_support_iff.mpr fun h0 ↦ hk (by simp [h0]),
        Nat.add_sub_of_le hnk⟩
    · exact absurd rfl hk
  filter_upwards [(eventually_all_finset Q.support).mpr fun j _ ↦
    evalRatFunc_mul_eventuallyEq a (Q.coeff j)] with z hz
  rw [evalRatPoly_eq_sum_of_subset hsub, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h),
    evalRatPoly, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hcoeff (n + j), ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right n j) h,
    Nat.add_sub_cancel_left, hz j hj, pow_add]; ring

/-- Multiplication compatibility for `evalRatPoly` on a codiscrete subset of `ℂ`. -/
theorem evalRatPoly_mul_eventuallyEq (P Q : Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatPoly (P * Q) f =ᶠ[codiscrete ℂ] fun z ↦ evalRatPoly P f z * evalRatPoly Q f z := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul]
    filter_upwards [evalRatPoly_add_eventuallyEq (P₁ * Q) (P₂ * Q) f, ih₁, ih₂,
      evalRatPoly_add_eventuallyEq P₁ P₂ f] with z hadd h1 h2 hP
    rw [hadd, h1, h2, hP, add_mul]
  | monomial n a =>
    filter_upwards [evalRatPoly_monomial_mul_eventuallyEq n a Q f] with z hz
    rw [hz]; simp [evalRatPoly, sum_monomial_index]

/-- Power compatibility for `evalRatPoly` on a codiscrete subset of `ℂ`. -/
theorem evalRatPoly_pow_eventuallyEq (P : Polynomial (RatFunc ℂ)) (n : ℕ) (f : ℂ → ℂ) :
    evalRatPoly (P ^ n) f =ᶠ[codiscrete ℂ] fun z ↦ evalRatPoly P f z ^ n := by
  induction n with
  | zero => filter_upwards with z; simp
  | succ n ih =>
    rw [pow_succ]; filter_upwards [evalRatPoly_mul_eventuallyEq (P ^ n) P f, ih] with z hmul hn
    rw [hmul, hn, pow_succ]

/-- Finite product compatibility for `evalRatPoly` on a codiscrete subset of `ℂ`. -/
theorem evalRatPoly_prod_eventuallyEq {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatPoly (∏ i ∈ s, g i) f =ᶠ[codiscrete ℂ] fun z ↦ ∏ i ∈ s, evalRatPoly (g i) f z := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards with z; simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    filter_upwards [evalRatPoly_mul_eventuallyEq (g a) (∏ i ∈ t, g i) f, ih] with z hmul ht
    rw [hmul, ht, Finset.prod_insert ha]

/-- Evaluating any `P : Polynomial (RatFunc ℂ)` at a meromorphic function `f : ℂ → ℂ` yields a
meromorphic function on `ℂ`. -/
@[fun_prop]
theorem meromorphic_evalRatPoly (P : Polynomial (RatFunc ℂ)) {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (evalRatPoly P f) := fun z ↦
  MeromorphicAt.fun_sum fun i _ ↦ (meromorphic_evalRatFunc (P.coeff i) z).fun_mul ((hf z).fun_pow i)

/-! ### Section 3: Clearing Denominators, Transcendentality, and Valiron--Mohon'ko -/

private noncomputable def evalPoly2 (H : Polynomial ℂ[X]) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  eval₂RingHom (evalRingHom z) (f z) H

private lemma evalPoly2_eq_sum (H : Polynomial ℂ[X]) (f : ℂ → ℂ) (z : ℂ) :
    evalPoly2 H f z = ∑ i ∈ H.support, (H.coeff i).eval z * f z ^ i := by
  rw [evalPoly2, coe_eval₂RingHom, eval₂_eq_sum, sum_def]; rfl

private lemma meromorphic_evalPoly2 (H : Polynomial ℂ[X]) {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (evalPoly2 H f) := by
  rw [show evalPoly2 H f = fun z ↦ ∑ i ∈ H.support, (H.coeff i).eval z * f z ^ i from
    funext (evalPoly2_eq_sum H f)]
  exact fun z ↦ MeromorphicAt.fun_sum fun i _ ↦
    (meromorphic_poly_eval (H.coeff i) z).fun_mul ((hf z).fun_pow i)

private lemma exists_norm_evalPoly2_le (H : Polynomial ℂ[X]) {d : ℕ} (hd : H.natDegree ≤ d) :
    ∃ K ≥ (1 : ℝ), ∃ M : ℕ, ∀ (f : ℂ → ℂ) (z : ℂ),
      ‖evalPoly2 H f z‖ ≤ K * max 1 ‖z‖ ^ M * max 1 ‖f z‖ ^ d := by
  set M := H.support.sup fun i ↦ (H.coeff i).natDegree
  set S := ∑ i ∈ H.support, ∑ j ∈ (H.coeff i).support, ‖(H.coeff i).coeff j‖
  refine ⟨max 1 S, le_max_left _ _, M, fun f z ↦ ?_⟩
  rw [evalPoly2_eq_sum]
  refine ((norm_sum_le _ _).trans ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 S) (by positivity)) (by positivity))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_; rw [norm_mul, norm_pow]
  have hcoeff := norm_poly_eval_le (H.coeff i)
    (Finset.le_sup (f := fun i ↦ (H.coeff i).natDegree) hi) z
  exact mul_le_mul hcoeff ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖f z‖) i).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖f z‖) ((le_natDegree_of_mem_supp i hi).trans hd)))
    (pow_nonneg (norm_nonneg _) i)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))

private lemma meromorphicOrderAt_evalPoly2_ge (H : Polynomial ℂ[X]) {d : ℕ} (hd : H.natDegree ≤ d)
    {f : ℂ → ℂ} (hf : Meromorphic f) (z : ℂ) :
    ((-(d * (divisor f univ)⁻ z) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (evalPoly2 H f) z := by
  rw [show evalPoly2 H f = fun w ↦ ∑ i ∈ H.support, (H.coeff i).eval w * f w ^ i from
    funext (evalPoly2_eq_sum H f)]
  refine le_meromorphicOrderAt_finset_sum H.support _
    (fun i _ ↦ (meromorphic_poly_eval (H.coeff i) z).fun_mul ((hf z).fun_pow i)) fun i hi ↦ ?_
  rw [meromorphicOrderAt_mul' (meromorphic_poly_eval (H.coeff i) z) ((hf z).fun_pow i),
    meromorphicOrderAt_pow' (hf z)]
  have hi_le : i ≤ d := (le_natDegree_of_mem_supp i hi).trans hd
  have hterm : ((-(d * (divisor f univ)⁻ z) : ℤ) : WithTop ℤ) ≤
      (i : WithTop ℤ) * meromorphicOrderAt f z := by
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
      have hn_neg : n < 0 := by simpa [← hn] using hneg
      rw [negPart_divisor_eq_neg hf hn.symm hn_neg]; norm_cast; nlinarith
    · rw [negPart_divisor_eq_zero hf hnn, mul_zero, neg_zero, WithTop.coe_zero]
      exact nat_mul_nonneg_withTop i hnn
  exact (zero_add _).symm.trans_le
    (add_le_add (analyticAt_poly_eval (H.coeff i) z).meromorphicOrderAt_nonneg hterm)

private lemma meromorphicOrderAt_evalPoly2_nonneg (H : Polynomial ℂ[X]) {f : ℂ → ℂ}
    (hf : Meromorphic f) {z : ℂ} (hord : 0 ≤ meromorphicOrderAt f z) :
    0 ≤ meromorphicOrderAt (evalPoly2 H f) z := by
  simpa [negPart_divisor_eq_zero hf hord] using meromorphicOrderAt_evalPoly2_ge H le_rfl hf z

private lemma exists_clear_denom (H : Polynomial (RatFunc ℂ)) {D : ℂ[X]} (hD0 : D ≠ 0)
    (hD : ∀ i ∈ H.support, (H.coeff i).denom ∣ D) :
    ∃ H₁ : Polynomial ℂ[X],
      H₁.map (algebraMap ℂ[X] (RatFunc ℂ)) = C (algebraMap ℂ[X] (RatFunc ℂ) D) * H ∧
      H₁.natDegree = H.natDegree ∧
      ∀ f : ℂ → ℂ, evalPoly2 H₁ f =ᶠ[codiscrete ℂ] fun z ↦ D.eval z * evalRatPoly H f z := by
  let φ := algebraMap ℂ[X] (RatFunc ℂ)
  let H₁ : Polynomial ℂ[X] := H.sum fun i r ↦ monomial i (r.num * (D /ₘ r.denom))
  have hcoeff : ∀ i, H₁.coeff i = (H.coeff i).num * (D /ₘ (H.coeff i).denom) := fun i ↦ by
    change (lcoeff ℂ[X] i) H₁ = _
    simp only [H₁, sum_def, map_sum, lcoeff_apply, coeff_monomial]
    by_cases hi : i ∈ H.support
    · rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hi h)]; simp
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ i from fun h ↦ hi (h ▸ hb)],
        notMem_support_iff.mp hi]; simp
  have hmul_D : ∀ i ∈ H.support, (H.coeff i).denom * (D /ₘ (H.coeff i).denom) = D := fun i hi ↦ by
    have hadd := modByMonic_add_div D (H.coeff i).denom
    rwa [(modByMonic_eq_zero_iff_dvd (RatFunc.monic_denom _)).mpr (hD i hi), zero_add] at hadd
  have hmap : H₁.map φ = C (φ D) * H := by
    ext i; rw [coeff_map, coeff_C_mul, hcoeff]
    by_cases hi : i ∈ H.support
    · set r := H.coeff i
      have hnd : φ r.denom * r = φ r.num := by
        conv_lhs => rhs; rw [← RatFunc.num_div_denom r]
        exact mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))
      rw [map_mul, ← hnd, show φ r.denom * r * φ (D /ₘ r.denom) = φ (r.denom * (D /ₘ r.denom)) * r
        by rw [map_mul]; ring, hmul_D i hi]
    · rw [notMem_support_iff.mp hi]; simp
  refine ⟨H₁, hmap, by rw [← natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ), hmap,
    natDegree_C_mul (RatFunc.algebraMap_ne_zero hD0)], fun f ↦ ?_⟩
  have hsupp : H₁.support = H.support := by
    ext i; simp only [mem_support_iff]
    have h1 := congr_arg (fun p ↦ p.coeff i) hmap; rw [coeff_map, coeff_C_mul] at h1
    dsimp only [φ] at h1
    exact ⟨fun hne h0 ↦ hne ((RatFunc.algebraMap_injective ℂ).eq_iff.mp (by simpa [h0] using h1)),
      fun hne h0 ↦ mul_ne_zero (RatFunc.algebraMap_ne_zero hD0) hne (by simpa [h0] using h1.symm)⟩
  filter_upwards [(eventually_all_finset H.support).mpr
    fun i _ ↦ poly_eval_ne_zero_codiscrete (RatFunc.denom_ne_zero (H.coeff i))] with z hz
  rw [evalPoly2_eq_sum, evalRatPoly, sum_def, hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hev : (H₁.coeff i).eval z = D.eval z * evalRatFunc (H.coeff i) z := by
    rw [hcoeff, evalRatFunc, eval_mul, mul_div_assoc', eq_div_iff (hz i hi)]
    have hDz := congr_arg (Polynomial.eval z) (hmul_D i hi)
    rw [eval_mul] at hDz; linear_combination (H.coeff i).num.eval z * hDz
  rw [hev]; ring

private lemma exists_clear_denom_pair (P Q : Polynomial (RatFunc ℂ)) :
    ∃ (D : ℂ[X]) (P₁ Q₁ : Polynomial ℂ[X]), D ≠ 0 ∧
      P₁.map (algebraMap ℂ[X] (RatFunc ℂ)) = C (algebraMap ℂ[X] (RatFunc ℂ) D) * P ∧
      Q₁.map (algebraMap ℂ[X] (RatFunc ℂ)) = C (algebraMap ℂ[X] (RatFunc ℂ) D) * Q ∧
      P₁.natDegree = P.natDegree ∧ Q₁.natDegree = Q.natDegree ∧
      (∀ f, evalPoly2 P₁ f =ᶠ[codiscrete ℂ] fun z ↦ D.eval z * evalRatPoly P f z) ∧
      (∀ f, evalPoly2 Q₁ f =ᶠ[codiscrete ℂ] fun z ↦ D.eval z * evalRatPoly Q f z) := by
  set D : ℂ[X] := (∏ i ∈ P.support, (P.coeff i).denom) * ∏ j ∈ Q.support, (Q.coeff j).denom
  have hD0 : D ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ RatFunc.denom_ne_zero _)
  obtain ⟨P₁, hP1, hP2, hP3⟩ := exists_clear_denom P hD0 fun i hi ↦
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun k ↦ (P.coeff k).denom) hi) _
  obtain ⟨Q₁, hQ1, hQ2, hQ3⟩ := exists_clear_denom Q hD0 fun j hj ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k ↦ (Q.coeff k).denom) hj) _
  exact ⟨D, P₁, Q₁, hD0, hP1, hQ1, hP2, hQ2, hP3, hQ3⟩

private lemma valiron_bivariate_upper {f : ℂ → ℂ} (hf : Meromorphic f)
    {P₁ Q₁ : Polynomial ℂ[X]} {d : ℕ} (hPd : P₁.natDegree ≤ d) (hQd : Q₁.natDegree ≤ d)
    (hAord : ∀ z, meromorphicOrderAt (evalPoly2 P₁ f) z ≠ ⊤)
    (hBord : ∀ z, meromorphicOrderAt (evalPoly2 Q₁ f) z ≠ ⊤) :
    ∃ (Ku : ℝ) (Mu : ℕ), 1 ≤ Ku ∧ ∀ r : ℝ, 1 ≤ r →
      characteristic (fun z ↦ evalPoly2 P₁ f z / evalPoly2 Q₁ f z) ⊤ r -
        (d : ℝ) * characteristic f ⊤ r ≤ (Mu : ℝ) * log r + log Ku -
          log ‖meromorphicTrailingCoeffAt (evalPoly2 Q₁ f) 0‖ := by
  set A := evalPoly2 P₁ f; set B := evalPoly2 Q₁ f
  have hAm := meromorphic_evalPoly2 P₁ hf; have hBm := meromorphic_evalPoly2 Q₁ hf
  obtain ⟨KP, hKP1, MP, hKP⟩ := exists_norm_evalPoly2_le P₁ hPd
  obtain ⟨KQ, _, MQ, hKQ⟩ := exists_norm_evalPoly2_le Q₁ hQd
  set Ku := max KP KQ; set Mu := max MP MQ
  refine ⟨Ku, Mu, hKP1.trans (le_max_left _ _), fun r hr ↦ ?_⟩
  obtain ⟨hmax_int, hhom⟩ := homogeneous_characteristic_div hAm hBm hBord (r := r) (by linarith)
  have hdiff_nn : 0 ≤ circleAverage (fun z ↦ ((d : ℝ) * posLog ‖f z‖ +
      ((Mu : ℝ) * log r + log Ku)) - log (max ‖A z‖ ‖B z‖)) 0 r :=
    circleAverage_nonneg_of_codiscreteWithin (by linarith) <| by
      filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) |r|),
        codiscreteWithin_setOfPred_ne_zero hBm.meromorphicOn fun z _ ↦ hBord z] with z hz hBz
      rw [mem_sphere_zero_iff_norm, abs_of_nonneg (zero_le_one.trans hr)] at hz
      have hpos_m : 0 < max ‖A z‖ ‖B z‖ := (norm_pos_iff.mpr hBz).trans_le (le_max_right _ _)
      have hbd : ∀ {H : Polynomial ℂ[X]} {K : ℝ} {M : ℕ}, K ≤ Ku → M ≤ Mu →
          (∀ f z, ‖evalPoly2 H f z‖ ≤ K * max 1 ‖z‖ ^ M * max 1 ‖f z‖ ^ d) →
          ‖evalPoly2 H f z‖ ≤ Ku * r ^ Mu * max 1 ‖f z‖ ^ d := fun hK hM hle ↦ (hle f z).trans <| by
        rw [hz, max_eq_right hr]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hK (pow_le_pow_right₀ hr hM)
          (by positivity) (by linarith [hKP1, le_max_left KP KQ])) (by positivity)
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have hKu0 : 0 < Ku := zero_lt_one.trans_le (hKP1.trans (le_max_left _ _))
      refine sub_nonneg.mpr <| (log_le_log hpos_m (max_le (hbd (le_max_left _ _) (le_max_left _ _)
        hKP) (hbd (le_max_right _ _) (le_max_right _ _) hKQ))).trans_eq ?_
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, posLog_eq_log_max_one (norm_nonneg _)]; ring
  have h1 := circleIntegrable_const_mul (c := 0) (r := r) (a := (d : ℝ))
    hf.meromorphicOn.circleIntegrable_posLog_norm
  rw [circleAverage_fun_sub (circleIntegrable_fun_add h1 (circleIntegrable_const _ 0 r)) hmax_int,
    circleAverage_fun_add h1 (circleIntegrable_const _ 0 r), circleAverage_const,
    circleAverage_const_mul_posLog] at hdiff_nn
  have hdiv_le : (divisor (fun z ↦ A z / B z) univ)⁻ - divisor B univ ≤ d • (divisor f univ)⁻ := by
    intro z; rw [negPart_div_sub_divisor_apply hAm hBm hAord hBord z,
      Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    have hgeA := meromorphicOrderAt_evalPoly2_ge P₁ hPd hf z
    have hgeB := meromorphicOrderAt_evalPoly2_ge Q₁ hQd hf z
    lift meromorphicOrderAt A z to ℤ using hAord z with a ha
    lift meromorphicOrderAt B z to ℤ using hBord z with b hb
    rw [← ha] at hgeA; rw [← hb] at hgeB
    rw [divisor_apply hAm.meromorphicOn (mem_univ z), divisor_apply hBm.meromorphicOn (mem_univ z),
      ← ha, ← hb]
    have ha' : -((d : ℤ) * (divisor f univ)⁻ z) ≤ a := by exact_mod_cast hgeA
    have hb' : -((d : ℤ) * (divisor f univ)⁻ z) ≤ b := by exact_mod_cast hgeB
    change -min a b ≤ _
    rcases le_total a b with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> omega
  have hcnt_le := (Function.locallyFinsuppWithin.logCounting_le hdiv_le hr).trans_eq
    (by rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ← logCounting_top])
  simp only [characteristic, Pi.add_apply] at hhom ⊢; linarith

/-- The Nevanlinna characteristic of any rational function `evalRatFunc r` is `O(Real.log)`. -/
theorem isBigO_characteristic_evalRatFunc_log (r : RatFunc ℂ) :
    characteristic (evalRatFunc r) ⊤ =O[atTop] Real.log := by
  by_cases hr : r = 0
  · subst hr
    rw [show evalRatFunc 0 = (0 : ℂ → ℂ) from funext evalRatFunc_zero, characteristic_zero]
    exact isBigO_zero log atTop
  · have hC : ∀ p : ℂ[X], evalPoly2 (C p) id = fun w ↦ p.eval w := fun p ↦
      funext fun _ ↦ by simp [evalPoly2]
    have hord : ∀ {p : ℂ[X]}, p ≠ 0 → ∀ z, meromorphicOrderAt (evalPoly2 (C p) id) z ≠ ⊤ :=
      fun {p} hp z ↦ by rw [hC]; exact meromorphicOrderAt_poly_ne_top hp z
    obtain ⟨Ku, Mu, _, hup⟩ := valiron_bivariate_upper (f := id) Meromorphic.id
      (P₁ := C r.num) (Q₁ := C r.denom) (d := 0) (by simp) (by simp)
      (hord (RatFunc.num_ne_zero hr)) (hord (RatFunc.denom_ne_zero r))
    set D₀ := log Ku - log ‖meromorphicTrailingCoeffAt (fun w ↦ r.denom.eval w) 0‖
    refine IsBigO.of_bound ((Mu : ℝ) + |D₀|) ?_
    filter_upwards [eventually_ge_atTop (exp 1)] with R hR
    have hR1 : 1 ≤ R := (one_le_exp zero_le_one).trans hR
    have hlog1 : 1 ≤ log R := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hR
    have hbd := hup R hR1
    rw [hC r.num, hC r.denom, Nat.cast_zero, zero_mul, sub_zero] at hbd
    rw [Real.norm_of_nonneg (characteristic_nonneg hR1),
      Real.norm_of_nonneg (zero_le_one.trans hlog1)]
    have hD := (le_abs_self D₀).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
    change characteristic (fun z ↦ r.num.eval z / r.denom.eval z) ⊤ R ≤ _
    dsimp only [D₀] at hD ⊢; linarith

private lemma isBigO_characteristic_poly_inv_log (p : ℂ[X]) :
    characteristic (fun z ↦ (p.eval z)⁻¹) ⊤ =O[atTop] log := by
  have heq : (fun z ↦ (p.eval z)⁻¹) =ᶠ[codiscrete ℂ]
      evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) p)⁻¹ := by
    filter_upwards [evalRatFunc_inv_eventuallyEq (algebraMap ℂ[X] (RatFunc ℂ) p)] with z hz
    rw [hz, evalRatFunc_algebraMap]
  refine (isBigO_characteristic_evalRatFunc_log (algebraMap ℂ[X] (RatFunc ℂ) p)⁻¹).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact characteristic_congr_codiscrete heq.symm (by linarith)

/-- The proximity function `proximity (evalRatFunc r) ⊤` is `O(Real.log)`. -/
theorem isBigO_proximity_evalRatFunc_log (r : RatFunc ℂ) :
    proximity (evalRatFunc r) ⊤ =O[atTop] Real.log :=
  (IsBigO.of_bound 1 <| by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [one_mul, Real.norm_of_nonneg (proximity_nonneg R),
      Real.norm_of_nonneg (characteristic_nonneg hR)]
    simp only [characteristic, Pi.add_apply]
    linarith [logCounting_nonneg (f := evalRatFunc r) (e := ⊤) hR]
  ).trans (isBigO_characteristic_evalRatFunc_log r)

/-- The pole logarithmic counting function `logCounting (evalRatFunc r) ⊤` is `O(Real.log)`. -/
theorem isBigO_logCounting_evalRatFunc_log (r : RatFunc ℂ) :
    logCounting (evalRatFunc r) ⊤ =O[atTop] Real.log :=
  (IsBigO.of_bound 1 <| by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h1 : 0 ≤ proximity (evalRatFunc r) ⊤ R := proximity_nonneg R
    rw [one_mul, Real.norm_of_nonneg (logCounting_nonneg hR),
      Real.norm_of_nonneg (characteristic_nonneg hR)]
    simp only [characteristic, Pi.add_apply]; linarith
  ).trans (isBigO_characteristic_evalRatFunc_log r)

/-- Every rational function has Nevanlinna characteristic `O(Real.log)`. -/
theorem IsRationalFunction.isBigO_characteristic_log {g : ℂ → ℂ} (hg : IsRationalFunction g) :
    characteristic g ⊤ =O[atTop] Real.log := by
  obtain ⟨r, hr⟩ := hg
  refine (isBigO_characteristic_evalRatFunc_log r).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact characteristic_congr_codiscrete hr.symm (by linarith)

/-- Transcendental meromorphic functions are algebraically independent over `RatFunc ℂ`: if
`Real.log =o[Filter.atTop] characteristic f ⊤` and `P ≠ 0`, then `evalRatPoly P f` does not
vanish on a codiscrete subset of `ℂ`. -/
theorem evalRatPoly_ne_zero_of_isLittleO_log {P : Polynomial (RatFunc ℂ)} (hP : P ≠ 0)
    {f : ℂ → ℂ} (hf : Meromorphic f) (htrans : Real.log =o[atTop] characteristic f ⊤) :
    ¬ (evalRatPoly P f =ᶠ[codiscrete ℂ] 0) := by
  intro hzero
  by_cases hd0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd0] at hP hzero
    exact (fun h : P.coeff 0 = 0 ↦ hP (by simp [h])) <| evalRatFunc_injective_codiscrete <|
      hzero.mono fun z hz ↦ by simpa [evalRatFunc_zero] using hz
  · set d := P.natDegree; have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    obtain ⟨_, P₁, _, _, _, _, hdeg₁, _, heval₁, _⟩ := exists_clear_denom_pair P 0
    have hP₁0 : evalPoly2 P₁ f =ᶠ[codiscrete ℂ] 0 :=
      (heval₁ f).trans (hzero.mono fun z h0 ↦ by simp [h0])
    set a := P₁.coeff d
    have ha0 : a ≠ 0 := by
      dsimp only [a, d]; rw [← hdeg₁]
      exact leadingCoeff_ne_zero.mpr fun h0 ↦ hd0 (hdeg₁.symm.trans (by simp [h0]))
    set R₁ : Polynomial ℂ[X] := -(P₁ - monomial d a)
    have hR₁_deg : R₁.natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      simp only [R₁, coeff_neg, coeff_sub, coeff_monomial]
      by_cases hkd : k = d
      · subst hkd; dsimp only [a]; simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),
          Finsupp.single_apply, ite_eq_right hkd, sub_zero, neg_zero]
    have hEq_fd : (f ^ d) =ᶠ[codiscrete ℂ] fun z ↦ evalPoly2 R₁ f z / evalPoly2 (C a) f z := by
      filter_upwards [hP₁0, poly_eval_ne_zero_codiscrete ha0] with z h0 haz
      have hval : evalPoly2 P₁ f z = a.eval z * f z ^ d - evalPoly2 R₁ f z := by
        conv_lhs => rw [show P₁ = monomial d a - R₁ by simp [R₁]]
        simp only [evalPoly2, map_sub, coe_eval₂RingHom, eval₂_monomial, coe_evalRingHom]
      rw [Pi.zero_apply] at h0
      rw [Pi.pow_apply, show evalPoly2 (C a) f z = a.eval z by simp [evalPoly2], eq_div_iff haz]
      linear_combination hval.symm.trans h0
    have hf_ne0 : ¬ (f =ᶠ[codiscrete ℂ] 0) := fun hf0 ↦ by
      obtain ⟨r, hr1, hr2⟩ := ((eventually_gt_atTop (1 : ℝ)).and (htrans.bound one_pos)).exists
      rw [characteristic_congr_codiscrete hf0 (by linarith), characteristic_zero, norm_zero,
        mul_zero, norm_le_zero_iff] at hr2; exact (log_pos hr1).ne' hr2
    have hR₁_ord := meromorphicOrderAt_ne_top_of_not_codiscrete_zero (meromorphic_evalPoly2 R₁ hf)
      fun hR0 ↦ hf_ne0 <| by
        filter_upwards [hEq_fd, hR0] with z hz h0
        rw [Pi.pow_apply] at hz; rw [Pi.zero_apply] at h0
        exact eq_zero_of_pow_eq_zero (by rw [hz, h0, zero_div])
    have ha_ord : ∀ z, meromorphicOrderAt (evalPoly2 (C a) f) z ≠ ⊤ := fun z ↦ by
      rw [show evalPoly2 (C a) f = fun w ↦ a.eval w from funext fun _ ↦ by simp [evalPoly2]]
      exact meromorphicOrderAt_poly_ne_top ha0 z
    obtain ⟨Ku, Mu, _, hup⟩ := valiron_bivariate_upper hf hR₁_deg
      (by simp : (C a).natDegree ≤ d - 1) hR₁_ord ha_ord
    set D₀ := log Ku - log ‖meromorphicTrailingCoeffAt (evalPoly2 (C a) f) 0‖
    set C₀ : ℝ := (Mu : ℝ) + |D₀| + 1
    have hC₀_pos : 0 < C₀ := by linarith [Nat.cast_nonneg (α := ℝ) Mu, abs_nonneg D₀]
    have hbound : ∀ᶠ r in atTop, characteristic f ⊤ r ≤ C₀ * log r := by
      filter_upwards [eventually_ge_atTop (exp 1)] with r hr
      have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans hr
      have hlog1 : 1 ≤ log r := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hr
      have hbd := hup r hr1
      rw [characteristic_congr_codiscrete hEq_fd.symm (by linarith),
        show characteristic (f ^ d) ⊤ r = (d : ℝ) * characteristic f ⊤ r by
          simpa [nsmul_eq_mul] using congr_fun (characteristic_pow_top (n := d) hf) r,
        show (d : ℝ) * characteristic f ⊤ r - ((d - 1 : ℕ) : ℝ) * characteristic f ⊤ r =
          characteristic f ⊤ r by linear_combination -characteristic f ⊤ r *
            (by exact_mod_cast Nat.sub_add_cancel hd_pos : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ))] at hbd
      have hD : D₀ ≤ |D₀| * log r :=
        (le_abs_self D₀).trans (le_mul_of_one_le_right (abs_nonneg D₀) hlog1)
      dsimp only [C₀, D₀] at hD ⊢; nlinarith
    obtain ⟨r, hr_gt, hbd, hlo⟩ := ((eventually_gt_atTop (1 : ℝ)).and
      (hbound.and (htrans.bound (div_pos one_pos (by linarith : (0 : ℝ) < 2 * C₀))))).exists
    have hlog_pos : 0 < log r := log_pos hr_gt
    rw [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (characteristic_nonneg hr_gt.le)] at hlo
    have : log r ≤ (1 / (2 * C₀)) * (C₀ * log r) :=
      hlo.trans (mul_le_mul_of_nonneg_left hbd (by positivity))
    have : (1 / (2 * C₀)) * (C₀ * log r) = (1 / 2) * log r := by field_simp [hC₀_pos.ne']
    linarith

/-- Algebraic independence of transcendental meromorphic functions over `RatFunc ℂ`, stated
using the quotient limit `Real.log r / characteristic f ⊤ r → 0` (guarded against totalized
division by zero via `∀ᶠ r in atTop, characteristic f ⊤ r ≠ 0`). -/
theorem evalRatPoly_ne_zero_of_transcendental {P : Polynomial (RatFunc ℂ)} (hP : P ≠ 0)
    {f : ℂ → ℂ} (hf : Meromorphic f) (hpos : ∀ᶠ r in atTop, characteristic f ⊤ r ≠ 0)
    (htrans : Tendsto (fun r ↦ Real.log r / characteristic f ⊤ r) atTop (𝓝 0)) :
    ¬ (evalRatPoly P f =ᶠ[codiscrete ℂ] 0) := by
  refine evalRatPoly_ne_zero_of_isLittleO_log hP hf (isLittleO_iff.mpr fun c hc ↦ ?_)
  have hlt : ∀ᶠ r in atTop, |log r| / |characteristic f ⊤ r| < c := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp htrans) c hc
  filter_upwards [hlt, hpos] with r hr hne
  rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact ((div_lt_iff₀ (abs_pos.mpr hne)).mp hr).le

/-! #### Reversed Bézout and Lower Bound for Bivariate Valiron--Mohon'ko -/

private noncomputable def revPoly {R : Type*} [Semiring R] (d : ℕ) (H : Polynomial R) :
    Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), monomial (d - i) (H.coeff i)

private lemma coeff_revPoly {R : Type*} [Semiring R] (d : ℕ) (H : Polynomial R) (k : ℕ) :
    (revPoly d H).coeff k = if k ≤ d then H.coeff (d - k) else 0 := by
  change (lcoeff R k) (revPoly d H) = _
  simp only [revPoly, map_sum, lcoeff_apply, coeff_monomial]
  split_ifs with hkd
  · rw [Finset.sum_eq_single (d - k)]
    · simp [Nat.sub_sub_self hkd]
    · intro i hi hne; simp [show d - i ≠ k from fun h ↦
        hne (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [show d - i ≠ k by omega]

private lemma natDegree_revPoly_le {R : Type*} [Semiring R] (d : ℕ) (H : Polynomial R) :
    (revPoly d H).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_revPoly]; simp [show ¬ k ≤ d by omega]

private lemma revPoly_revPoly {R : Type*} [Semiring R] {d : ℕ} {H : Polynomial R}
    (hd : H.natDegree ≤ d) : revPoly d (revPoly d H) = H := by
  ext k; rw [coeff_revPoly]
  split_ifs with hkd
  · rw [coeff_revPoly]; simp [Nat.sub_le d k, Nat.sub_sub_self hkd]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma revPoly_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (d : ℕ)
    (H : Polynomial R) : (revPoly d H).map φ = revPoly d (H.map φ) := by
  ext k; simp only [coeff_map, coeff_revPoly]; split_ifs <;> simp

private lemma revPoly_C_mul {R : Type*} [Semiring R] (d : ℕ) (c : R) (H : Polynomial R) :
    revPoly d (C c * H) = C c * revPoly d H := by
  ext k; simp only [coeff_revPoly, coeff_C_mul]; split_ifs <;> simp

private lemma revPoly_monomial {R : Type*} [Semiring R] {d i : ℕ} (hi : i ≤ d) (a : R) :
    revPoly d (monomial i a) = monomial (d - i) a := by
  ext k; simp only [coeff_revPoly, coeff_monomial, Finsupp.single_apply]
  split_ifs <;> first | rfl | omega

private lemma revPoly_eq_sum_support {R : Type*} [Semiring R] {d : ℕ} {H : Polynomial R}
    (hd : H.natDegree ≤ d) :
    revPoly d H = ∑ i ∈ H.support, monomial (d - i) (H.coeff i) := by
  rw [revPoly]; symm
  exact Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hd))) fun i _ hi ↦ by
    rw [notMem_support_iff.mp hi, monomial_zero_right]

private lemma revPoly_mul {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ} {H₁ H₂ : Polynomial R}
    (h₁ : H₁.natDegree ≤ d₁) (h₂ : H₂.natDegree ≤ d₂) :
    revPoly (d₁ + d₂) (H₁ * H₂) = revPoly d₁ H₁ * revPoly d₂ H₂ := by
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial R),
      revPoly (d₁ + d₂) (∑ i ∈ s, g i) = ∑ i ∈ s, revPoly (d₁ + d₂) (g i) := by
    intro s g; induction s using Finset.induction with
    | empty => ext k; simp [coeff_revPoly]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext k; simp only [coeff_revPoly, coeff_add]; split_ifs <;> simp
  conv_lhs => rw [H₁.as_sum_support, H₂.as_sum_support, Finset.sum_mul]
  rw [hsum]; simp_rw [Finset.mul_sum, hsum]
  conv_rhs => rw [revPoly_eq_sum_support h₁, revPoly_eq_sum_support h₂, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hi' := (le_natDegree_of_mem_supp i hi).trans h₁
  have hj' := (le_natDegree_of_mem_supp j hj).trans h₂
  rw [monomial_mul_monomial, monomial_mul_monomial, revPoly_monomial (by omega),
    show d₁ + d₂ - (i + j) = d₁ - i + (d₂ - j) by omega]

private lemma isCoprime_revPoly {K : Type*} [Field K] {P Q : Polynomial K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) :
    IsCoprime (revPoly (max P.natDegree Q.natDegree) P)
      (revPoly (max P.natDegree Q.natDegree) Q) := by
  classical
  set d := max P.natDegree Q.natDegree
  set F := EuclideanDomain.gcd (revPoly d P) (revPoly d Q)
  have hFP : F ∣ revPoly d P := EuclideanDomain.gcd_dvd_left _ _
  have hFQ : F ∣ revPoly d Q := EuclideanDomain.gcd_dvd_right _ _
  have hF0 : F.coeff 0 ≠ 0 := fun hc0 ↦ by
    have h0 : ∀ {H : Polynomial K}, F ∣ revPoly d H → H.coeff d = 0 := fun ⟨G, hG⟩ ↦ by
      have := congr_arg (fun p ↦ p.coeff 0) hG
      rw [coeff_revPoly] at this; simpa [mul_coeff_zero, hc0] using this
    rcases le_total P.natDegree Q.natDegree with hle | hle
    · exact leadingCoeff_ne_zero.mpr hQ (by rw [leadingCoeff, ← max_eq_right hle]; exact h0 hFQ)
    · exact leadingCoeff_ne_zero.mpr hP (by rw [leadingCoeff, ← max_eq_left hle]; exact h0 hFP)
  have hFne : F ≠ 0 := fun h0 ↦ hF0 (by simp [h0])
  have hdiv : ∀ {H : Polynomial K}, H ≠ 0 → H.natDegree ≤ d → F ∣ revPoly d H →
      revPoly F.natDegree F ∣ H := fun {H} hH hHd ⟨G, hG⟩ ↦ by
    have hGne : G ≠ 0 := fun h0 ↦
      hH (by rw [← revPoly_revPoly hHd, hG, h0, mul_zero]; simp [revPoly])
    have hsum : F.natDegree + G.natDegree ≤ d := by
      rw [← natDegree_mul hFne hGne, ← hG]; exact natDegree_revPoly_le d H
    refine ⟨revPoly (d - F.natDegree) G, ?_⟩
    rw [← revPoly_mul le_rfl (by omega : G.natDegree ≤ d - F.natDegree),
      Nat.add_sub_of_le (by omega), ← hG, revPoly_revPoly hHd]
  have hdeg0 : (revPoly F.natDegree F).natDegree = 0 := natDegree_eq_zero_of_isUnit <|
    hcop.isUnit_of_dvd' (hdiv hP (le_max_left _ _) hFP) (hdiv hQ (le_max_right _ _) hFQ)
  have he0 : F.natDegree = 0 := by
    have := le_natDegree_of_ne_zero (show (revPoly F.natDegree F).coeff F.natDegree ≠ 0 by
      rw [coeff_revPoly]; simp [hF0]); omega
  obtain ⟨u, hu⟩ : IsUnit F := by
    rw [eq_C_of_natDegree_eq_zero he0]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hF0)
  refine ⟨EuclideanDomain.gcdA (revPoly d P) (revPoly d Q) * (u⁻¹ : (Polynomial K)ˣ),
    EuclideanDomain.gcdB (revPoly d P) (revPoly d Q) * (u⁻¹ : (Polynomial K)ˣ), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (revPoly d P) (revPoly d Q)
  calc _ = (revPoly d P * EuclideanDomain.gcdA (revPoly d P) (revPoly d Q) +
            revPoly d Q * EuclideanDomain.gcdB (revPoly d P) (revPoly d Q)) *
            (u⁻¹ : (Polynomial K)ˣ) := by ring
    _ = (u : Polynomial K) * (u⁻¹ : (Polynomial K)ˣ) := by rw [← hbez, hu]
    _ = 1 := Units.mul_inv u

private lemma evalPoly2_revPoly {H : Polynomial ℂ[X]} {d : ℕ} (hd : H.natDegree ≤ d)
    (f : ℂ → ℂ) {z : ℂ} (hfz : f z ≠ 0) :
    f z ^ d * evalPoly2 (revPoly d H) (fun w ↦ (f w)⁻¹) z = evalPoly2 H f z := by
  rw [evalPoly2, revPoly_eq_sum_support hd, map_sum, Finset.mul_sum, evalPoly2_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := (le_natDegree_of_mem_supp i hi).trans hd
  rw [coe_eval₂RingHom, eval₂_monomial, coe_evalRingHom]
  have hpow : f z ^ d * (f z)⁻¹ ^ (d - i) = f z ^ i := by
    conv_lhs => arg 1; rw [(Nat.add_sub_of_le hid).symm]
    rw [pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (d - i) hfz), mul_one]
  linear_combination (H.coeff i).eval z * hpow

private lemma evalPoly2_bezout_rev {P₁ Q₁ U₂ V₂ : Polynomial ℂ[X]} {R₂ : ℂ[X]} {d : ℕ}
    (hPd : P₁.natDegree ≤ d) (hQd : Q₁.natDegree ≤ d)
    (hbez2 : U₂ * revPoly d P₁ + V₂ * revPoly d Q₁ = C R₂) (f : ℂ → ℂ) {z : ℂ} (hfz : f z ≠ 0) :
    evalPoly2 U₂ (fun u ↦ (f u)⁻¹) z * evalPoly2 P₁ f z +
      evalPoly2 V₂ (fun u ↦ (f u)⁻¹) z * evalPoly2 Q₁ f z = R₂.eval z * f z ^ d := by
  have h1 : evalPoly2 U₂ (fun u ↦ (f u)⁻¹) z * evalPoly2 (revPoly d P₁) (fun u ↦ (f u)⁻¹) z +
      evalPoly2 V₂ (fun u ↦ (f u)⁻¹) z * evalPoly2 (revPoly d Q₁) (fun u ↦ (f u)⁻¹) z =
      R₂.eval z := by
    simpa [evalPoly2] using congr_arg (eval₂RingHom (evalRingHom z) (f z)⁻¹) hbez2
  rw [← evalPoly2_revPoly hPd f hfz, ← evalPoly2_revPoly hQd f hfz]
  linear_combination f z ^ d * h1

private lemma norm_bezout_le {u v a b r : ℂ} {KU KV Kl rpow : ℝ}
    (hbez : u * a + v * b = r) (hu : ‖u‖ ≤ KU * rpow) (hv : ‖v‖ ≤ KV * rpow)
    (hKl : KU + KV ≤ Kl) (hrpow : 0 ≤ rpow) : ‖r‖ ≤ Kl * rpow * max ‖a‖ ‖b‖ := by
  have hm : 0 ≤ max ‖a‖ ‖b‖ := (norm_nonneg a).trans (le_max_left _ _)
  have h1 : ‖r‖ ≤ ‖u‖ * ‖a‖ + ‖v‖ * ‖b‖ := by
    rw [← hbez]; exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
  have h2 := add_le_add
    (mul_le_mul hu (le_max_left ‖a‖ ‖b‖) (norm_nonneg a) (by linarith [norm_nonneg u]))
    (mul_le_mul hv (le_max_right ‖a‖ ‖b‖) (norm_nonneg b) (by linarith [norm_nonneg v]))
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKl hrpow) hm
  linarith

private lemma meromorphicOrderAt_bezout_le {u v a b : ℂ → ℂ} {z : ℂ}
    (hu : MeromorphicAt u z) (hv : MeromorphicAt v z) (ha : MeromorphicAt a z)
    (hb : MeromorphicAt b z) (hu0 : 0 ≤ meromorphicOrderAt u z)
    (hv0 : 0 ≤ meromorphicOrderAt v z) :
    min (meromorphicOrderAt a z) (meromorphicOrderAt b z) ≤
      meromorphicOrderAt (fun w ↦ u w * a w + v w * b w) z :=
  (min_le_min (by rw [meromorphicOrderAt_mul' hu ha]; exact le_add_of_nonneg_left hu0)
    (by rw [meromorphicOrderAt_mul' hv hb]; exact le_add_of_nonneg_left hv0)).trans
    (meromorphicOrderAt_add (hu.fun_mul ha) (hv.fun_mul hb))

private lemma valiron_bivariate_lower_avg {f : ℂ → ℂ} (hf : Meromorphic f)
    {P₁ Q₁ U₁ V₁ U₂ V₂ : Polynomial ℂ[X]} {R₁ R₂ : ℂ[X]} {d : ℕ}
    (hPd : P₁.natDegree ≤ d) (hQd : Q₁.natDegree ≤ d) (hR₁0 : R₁ ≠ 0) (hR₂0 : R₂ ≠ 0)
    (hbez1 : U₁ * P₁ + V₁ * Q₁ = C R₁) (hbez2 : U₂ * revPoly d P₁ + V₂ * revPoly d Q₁ = C R₂)
    (hBord : ∀ z, meromorphicOrderAt (evalPoly2 Q₁ f) z ≠ ⊤) :
    ∃ (Kl : ℝ) (Ml : ℕ), 1 ≤ Kl ∧ ∀ r : ℝ, 1 ≤ r →
      (d : ℝ) * proximity f ⊤ r - proximity (fun z ↦ (R₁.eval z)⁻¹) ⊤ r -
        proximity (fun z ↦ (R₂.eval z)⁻¹) ⊤ r - ((Ml : ℝ) * log r + log Kl) ≤
        circleAverage (fun z ↦ log (max ‖evalPoly2 P₁ f z‖ ‖evalPoly2 Q₁ f z‖)) 0 r := by
  have hAm := meromorphic_evalPoly2 P₁ hf; have hBm := meromorphic_evalPoly2 Q₁ hf
  have hR₁m := meromorphic_poly_eval R₁; have hR₂m := meromorphic_poly_eval R₂
  obtain ⟨KU1, hKU1, MU1, hKU1_le⟩ := exists_norm_evalPoly2_le U₁ le_rfl
  obtain ⟨KV1, hKV1, MV1, hKV1_le⟩ := exists_norm_evalPoly2_le V₁ le_rfl
  obtain ⟨KU2, hKU2, MU2, hKU2_le⟩ := exists_norm_evalPoly2_le U₂ le_rfl
  obtain ⟨KV2, hKV2, MV2, hKV2_le⟩ := exists_norm_evalPoly2_le V₂ le_rfl
  set Kl := (KU1 + KV1) + (KU2 + KV2); set Ml := max (max MU1 MV1) (max MU2 MV2)
  refine ⟨Kl, Ml, by linarith, fun r hr ↦ ?_⟩
  obtain ⟨hmax_int, _⟩ := homogeneous_characteristic_div hAm hBm hBord (r := r) (by linarith)
  have hR₁_int : CircleIntegrable (fun z ↦ posLog ‖R₁.eval z‖⁻¹) 0 r := by
    simpa [norm_inv] using hR₁m.fun_inv.meromorphicOn.circleIntegrable_posLog_norm
  have hR₂_int : CircleIntegrable (fun z ↦ posLog ‖R₂.eval z‖⁻¹) 0 r := by
    simpa [norm_inv] using hR₂m.fun_inv.meromorphicOn.circleIntegrable_posLog_norm
  have hG_nn : 0 ≤ circleAverage (fun z ↦ log (max ‖evalPoly2 P₁ f z‖ ‖evalPoly2 Q₁ f z‖) +
      posLog ‖R₁.eval z‖⁻¹ + posLog ‖R₂.eval z‖⁻¹ +
      ((Ml : ℝ) * log r + log Kl) - (d : ℝ) * posLog ‖f z‖) 0 r :=
    circleAverage_nonneg_of_codiscreteWithin (by linarith) <| by
      filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) |r|),
        codiscreteWithin_setOfPred_ne_zero hR₁m.meromorphicOn
          fun z _ ↦ meromorphicOrderAt_poly_ne_top hR₁0 z,
        codiscreteWithin_setOfPred_ne_zero hR₂m.meromorphicOn
          fun z _ ↦ meromorphicOrderAt_poly_ne_top hR₂0 z,
        codiscreteWithin_setOfPred_ne_zero hBm.meromorphicOn fun z _ ↦ hBord z]
        with z hz hR₁z hR₂z hBz
      rw [mem_sphere_zero_iff_norm, abs_of_nonneg (zero_le_one.trans hr)] at hz
      have hpos_m : 0 < max ‖evalPoly2 P₁ f z‖ ‖evalPoly2 Q₁ f z‖ :=
        (norm_pos_iff.mpr hBz).trans_le (le_max_right _ _)
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have hbd_le : ∀ {H : Polynomial ℂ[X]} {K : ℝ} {M : ℕ} {g : ℂ → ℂ},
          1 ≤ K → M ≤ Ml → ‖g z‖ ≤ 1 →
          (∀ g' w, ‖evalPoly2 H g' w‖ ≤ K * max 1 ‖w‖ ^ M * max 1 ‖g' w‖ ^ H.natDegree) →
          ‖evalPoly2 H g z‖ ≤ K * r ^ Ml := fun hK hM hg hle ↦ (hle _ z).trans <| by
        rw [hz, max_eq_right hr, max_eq_left hg, one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hM) (by positivity)
      rcases le_total ‖f z‖ 1 with hfle | hfge
      · have hbez_z : evalPoly2 U₁ f z * evalPoly2 P₁ f z +
            evalPoly2 V₁ f z * evalPoly2 Q₁ f z = R₁.eval z := by
          simpa [evalPoly2] using congr_arg (eval₂RingHom (evalRingHom z) (f z)) hbez1
        have hlog := log_le_log (norm_pos_iff.mpr hR₁z) (norm_bezout_le (Kl := Kl) hbez_z
          (hbd_le hKU1 ((le_max_left _ _).trans (le_max_left _ _)) hfle hKU1_le)
          (hbd_le hKV1 ((le_max_right _ _).trans (le_max_left _ _)) hfle hKV1_le)
          (by linarith) (by positivity))
        rw [log_mul (by positivity) hpos_m.ne', log_mul (by positivity) (by positivity),
          log_pow] at hlog
        rw [(posLog_eq_zero_iff ‖f z‖).mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hfle)]
        linarith [posLog_sub_posLog_inv (x := ‖R₁.eval z‖),
          posLog_nonneg (x := ‖R₁.eval z‖), posLog_nonneg (x := ‖R₂.eval z‖⁻¹)]
      · have hfz_ne : f z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hfge)
        have hinv_le : ‖(f z)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hfge
        have hnorm := norm_bezout_le (Kl := Kl) (evalPoly2_bezout_rev hPd hQd hbez2 f hfz_ne)
          (hbd_le hKU2 ((le_max_left _ _).trans (le_max_right _ _)) hinv_le hKU2_le)
          (hbd_le hKV2 ((le_max_right _ _).trans (le_max_right _ _)) hinv_le hKV2_le)
          (by linarith) (by positivity)
        rw [norm_mul, norm_pow] at hnorm
        have hlog := log_le_log (mul_pos (norm_pos_iff.mpr hR₂z)
          (pow_pos (zero_lt_one.trans_le hfge) d)) hnorm
        rw [log_mul (norm_ne_zero_iff.mpr hR₂z) (pow_ne_zero d (norm_ne_zero_iff.mpr hfz_ne)),
          log_pow, log_mul (by positivity) hpos_m.ne', log_mul (by positivity) (by positivity),
          log_pow] at hlog
        rw [posLog_eq_log (x := ‖f z‖) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hfge)]
        linarith [posLog_sub_posLog_inv (x := ‖R₂.eval z‖),
          posLog_nonneg (x := ‖R₂.eval z‖), posLog_nonneg (x := ‖R₁.eval z‖⁻¹)]
  have h12 := circleIntegrable_fun_add hmax_int hR₁_int
  have h123 := circleIntegrable_fun_add h12 hR₂_int
  rw [circleAverage_fun_sub (circleIntegrable_fun_add h123 (circleIntegrable_const _ 0 r))
      (circleIntegrable_const_mul hf.meromorphicOn.circleIntegrable_posLog_norm),
    circleAverage_fun_add h123 (circleIntegrable_const _ 0 r), circleAverage_fun_add h12 hR₂_int,
    circleAverage_fun_add hmax_int hR₁_int, circleAverage_const,
    circleAverage_const_mul_posLog] at hG_nn
  simp only [proximity_top, norm_inv] at hG_nn ⊢; linarith

private lemma valiron_bivariate_lower_div {f : ℂ → ℂ} (hf : Meromorphic f)
    {P₁ Q₁ U₁ V₁ U₂ V₂ : Polynomial ℂ[X]} {R₁ R₂ : ℂ[X]} {d : ℕ}
    (hPd : P₁.natDegree ≤ d) (hQd : Q₁.natDegree ≤ d) (hR₁0 : R₁ ≠ 0) (hR₂0 : R₂ ≠ 0)
    (hbez1 : U₁ * P₁ + V₁ * Q₁ = C R₁) (hbez2 : U₂ * revPoly d P₁ + V₂ * revPoly d Q₁ = C R₂)
    (hAord : ∀ z, meromorphicOrderAt (evalPoly2 P₁ f) z ≠ ⊤)
    (hBord : ∀ z, meromorphicOrderAt (evalPoly2 Q₁ f) z ≠ ⊤) {r : ℝ} (hr : 1 ≤ r) :
    (d : ℝ) * logCounting f ⊤ r - logCounting (fun z ↦ (R₁.eval z)⁻¹) ⊤ r -
      logCounting (fun z ↦ (R₂.eval z)⁻¹) ⊤ r ≤
      ((divisor (fun z ↦ evalPoly2 P₁ f z / evalPoly2 Q₁ f z) univ)⁻ -
        divisor (evalPoly2 Q₁ f) univ).logCounting r := by
  have hAm := meromorphic_evalPoly2 P₁ hf; have hBm := meromorphic_evalPoly2 Q₁ hf
  have hR₁m := meromorphic_poly_eval R₁; have hR₂m := meromorphic_poly_eval R₂
  have hdiv_ge : d • (divisor f univ)⁻ - (divisor (fun w ↦ R₁.eval w) univ)⁺ -
      (divisor (fun w ↦ R₂.eval w) univ)⁺ ≤
      (divisor (fun z ↦ evalPoly2 P₁ f z / evalPoly2 Q₁ f z) univ)⁻ -
        divisor (evalPoly2 Q₁ f) univ := by
    intro z; rw [negPart_div_sub_divisor_apply hAm hBm hAord hBord z]
    simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.sub_apply, nsmul_eq_mul]
    lift meromorphicOrderAt (evalPoly2 P₁ f) z to ℤ using hAord z with a ha
    lift meromorphicOrderAt (evalPoly2 Q₁ f) z to ℤ using hBord z with b hb
    lift meromorphicOrderAt (fun w ↦ R₁.eval w) z to ℤ using
      meromorphicOrderAt_poly_ne_top hR₁0 z with r₁ hr₁
    lift meromorphicOrderAt (fun w ↦ R₂.eval w) z to ℤ using
      meromorphicOrderAt_poly_ne_top hR₂0 z with r₂ hr₂
    have hnnR : ∀ (R : ℂ[X]) (m : ℤ), (m : WithTop ℤ) = meromorphicOrderAt (fun w ↦ R.eval w) z →
        0 ≤ m := fun R m hm ↦ by
      simpa [← hm] using (analyticAt_poly_eval R z).meromorphicOrderAt_nonneg
    rw [divisor_apply hAm.meromorphicOn (mem_univ z), divisor_apply hBm.meromorphicOn (mem_univ z),
      Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply hR₁m.meromorphicOn (mem_univ z), divisor_apply hR₂m.meromorphicOn (mem_univ z),
      ← ha, ← hb, ← hr₁, ← hr₂, WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.untop₀_coe,
      WithTop.untop₀_coe, posPart_eq_self.mpr (hnnR R₁ r₁ hr₁),
      posPart_eq_self.mpr (hnnR R₂ r₂ hr₂)]
    change (d : ℤ) * (divisor f univ)⁻ z - r₁ - r₂ ≤ -min a b
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
    · lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
      have hn_neg : n < 0 := by simpa [← hn] using hneg
      have hf_inv_ord : 0 ≤ meromorphicOrderAt (fun w ↦ (f w)⁻¹) z := by
        rw [meromorphicOrderAt_inv', ← hn]; norm_cast; omega
      have hnhds_ne : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
        obtain ⟨g, hg_an, hgz, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf z)).mp hn.symm
        filter_upwards [self_mem_nhdsWithin, hfg,
          eventually_nhdsWithin_of_eventually_nhds (hg_an.continuousAt.eventually_ne hgz)]
          with w hw hfw hgw
        rw [hfw, smul_eq_mul]; exact mul_ne_zero (zpow_ne_zero n (sub_ne_zero.mpr hw)) hgw
      have hord_le := (meromorphicOrderAt_bezout_le (meromorphic_evalPoly2 U₂ hf.fun_inv z)
        (meromorphic_evalPoly2 V₂ hf.fun_inv z) (hAm z) (hBm z)
        (meromorphicOrderAt_evalPoly2_nonneg U₂ hf.fun_inv hf_inv_ord)
        (meromorphicOrderAt_evalPoly2_nonneg V₂ hf.fun_inv hf_inv_ord)).trans_eq
        (meromorphicOrderAt_congr
          (hnhds_ne.mono fun w hfw ↦ evalPoly2_bezout_rev hPd hQd hbez2 f hfw))
      rw [← ha, ← hb, meromorphicOrderAt_mul' (hR₂m z) ((hf z).fun_pow d),
        meromorphicOrderAt_pow' (hf z), ← hr₂, ← hn] at hord_le
      have hle_int : min a b ≤ r₂ + (d : ℤ) * n := by exact_mod_cast hord_le
      rw [negPart_divisor_eq_neg hf hn.symm hn_neg]; linarith [hnnR R₁ r₁ hr₁]
    · have hord_le := (meromorphicOrderAt_bezout_le (meromorphic_evalPoly2 U₁ hf z)
        (meromorphic_evalPoly2 V₁ hf z) (hAm z) (hBm z)
        (meromorphicOrderAt_evalPoly2_nonneg U₁ hf hnn)
        (meromorphicOrderAt_evalPoly2_nonneg V₁ hf hnn)).trans_eq (congr_arg
        (fun g ↦ meromorphicOrderAt g z) (funext fun w ↦ by
          simpa [evalPoly2] using congr_arg (eval₂RingHom (evalRingHom w) (f w)) hbez1))
      rw [← ha, ← hb, ← hr₁] at hord_le
      have hle_int : min a b ≤ r₁ := by exact_mod_cast hord_le
      rw [negPart_divisor_eq_zero hf hnn]; linarith [hnnR R₂ r₂ hr₂]
  have hcnt := Function.locallyFinsuppWithin.logCounting_le hdiv_ge hr
  have hinv : ∀ R : ℂ[X], (divisor (fun w ↦ R.eval w) univ)⁺.logCounting r =
      logCounting (fun z ↦ (R.eval z)⁻¹) ⊤ r := fun R ↦ by
    rw [← logCounting_zero, ← logCounting_inv]; rfl
  simpa [map_sub, map_nsmul, nsmul_eq_mul, ← logCounting_top, hinv R₁, hinv R₂] using hcnt

/-- The unconditional bivariate Valiron--Mohon'ko theorem: for a meromorphic function `f : ℂ → ℂ`
and nonzero coprime polynomials `P, Q : Polynomial (RatFunc ℂ)` such that neither `evalRatPoly P f`
nor `evalRatPoly Q f` vanishes on a codiscrete subset of `ℂ`,
`T(r, P(z, f) / Q(z, f)) - max P.natDegree Q.natDegree * T(r, f) = O(Real.log r)`. -/
theorem isBigO_characteristic_evalRatPoly_div_sub_log
    {f : ℂ → ℂ} (hf : Meromorphic f) {P Q : Polynomial (RatFunc ℂ)}
    (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPf : ¬ (evalRatPoly P f =ᶠ[codiscrete ℂ] 0))
    (hQf : ¬ (evalRatPoly Q f =ᶠ[codiscrete ℂ] 0)) :
    (fun r ↦ characteristic (fun z ↦ evalRatPoly P f z / evalRatPoly Q f z) ⊤ r -
      (max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r) =O[atTop] log := by
  set d := max P.natDegree Q.natDegree; let φ := algebraMap ℂ[X] (RatFunc ℂ)
  obtain ⟨D, P₁, Q₁, hD0, hP₁_map, hQ₁_map, hP₁_deg, hQ₁_deg, hP₁_eval, hQ₁_eval⟩ :=
    exists_clear_denom_pair P Q
  have hAB_eq : (fun z ↦ evalRatPoly P f z / evalRatPoly Q f z) =ᶠ[codiscrete ℂ]
      fun z ↦ evalPoly2 P₁ f z / evalPoly2 Q₁ f z := by
    filter_upwards [hP₁_eval f, hQ₁_eval f, poly_eval_ne_zero_codiscrete hD0] with z hPz hQz hDz
    rw [hPz, hQz, mul_div_mul_left _ _ hDz]
  have hord_of : ∀ {H : Polynomial (RatFunc ℂ)} {H₁ : Polynomial ℂ[X]},
      ¬ (evalRatPoly H f =ᶠ[codiscrete ℂ] 0) →
      (evalPoly2 H₁ f =ᶠ[codiscrete ℂ] fun z ↦ D.eval z * evalRatPoly H f z) →
      ∀ z, meromorphicOrderAt (evalPoly2 H₁ f) z ≠ ⊤ := fun {H H₁} hne hev ↦
    meromorphicOrderAt_ne_top_of_not_codiscrete_zero (meromorphic_evalPoly2 H₁ hf) fun h0 ↦
      hne <| by
        filter_upwards [hev, h0, poly_eval_ne_zero_codiscrete hD0] with z hHz hAz hDz
        exact (mul_eq_zero.mp (hHz.symm.trans hAz)).resolve_left hDz
  have hAord := hord_of hPf (hP₁_eval f); have hBord := hord_of hQf (hQ₁_eval f)
  obtain ⟨Ku, Mu, _, hupper⟩ := valiron_bivariate_upper hf (by omega : P₁.natDegree ≤ d)
    (by omega : Q₁.natDegree ≤ d) hAord hBord
  obtain ⟨Ustar, Vstar, hUVstar⟩ := isCoprime_revPoly hP hQ hcop
  obtain ⟨U, V, hUV⟩ := hcop
  obtain ⟨DU, U₁, V₁, hDU0, hU₁_map, hV₁_map, _, _, _, _⟩ := exists_clear_denom_pair U V
  have hbez1 : U₁ * P₁ + V₁ * Q₁ = C (DU * D) := by
    apply map_injective φ (RatFunc.algebraMap_injective ℂ)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, hU₁_map, hV₁_map,
      hP₁_map, hQ₁_map, map_mul, C_mul]
    linear_combination C (φ DU) * C (φ D) * hUV
  obtain ⟨Dstar, U₂, V₂, hDstar0, hU₂_map, hV₂_map, _, _, _, _⟩ :=
    exists_clear_denom_pair Ustar Vstar
  have hbez2 : U₂ * revPoly d P₁ + V₂ * revPoly d Q₁ = C (Dstar * D) := by
    apply map_injective φ (RatFunc.algebraMap_injective ℂ)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, revPoly_map, revPoly_map,
      hU₂_map, hV₂_map, hP₁_map, hQ₁_map, revPoly_C_mul, revPoly_C_mul, map_mul, C_mul]
    linear_combination C (φ Dstar) * C (φ D) * hUVstar
  obtain ⟨Kl, Ml, _, hlow_avg⟩ := valiron_bivariate_lower_avg hf (by omega : P₁.natDegree ≤ d)
    (by omega : Q₁.natDegree ≤ d) (mul_ne_zero hDU0 hD0) (mul_ne_zero hDstar0 hD0)
    hbez1 hbez2 hBord
  obtain ⟨C1, hC1⟩ := (isBigO_characteristic_poly_inv_log (DU * D)).bound
  obtain ⟨C2, hC2⟩ := (isBigO_characteristic_poly_inv_log (Dstar * D)).bound
  set B := evalPoly2 Q₁ f
  set Cconst := |log Ku - log ‖meromorphicTrailingCoeffAt B 0‖| +
    |log Kl + log ‖meromorphicTrailingCoeffAt B 0‖|
  refine IsBigO.of_bound (max (Mu : ℝ) (max C1 0 + max C2 0 + (Ml : ℝ)) + Cconst) ?_
  filter_upwards [eventually_ge_atTop (exp 1), hC1, hC2] with r hr h1 h2
  have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans hr
  have hlog1 : 1 ≤ log r := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hr
  have hlog_nn : 0 ≤ log r := zero_le_one.trans hlog1
  rw [characteristic_congr_codiscrete hAB_eq (by linarith), ← Nat.cast_max, Real.norm_eq_abs,
    Real.norm_of_nonneg hlog_nn, abs_le]
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1), Real.norm_of_nonneg hlog_nn] at h1 h2
  have hup := hupper r hr1
  have hhom := (homogeneous_characteristic_div (meromorphic_evalPoly2 P₁ hf)
    (meromorphic_evalPoly2 Q₁ hf) hBord (r := r) (by linarith)).2
  have hlo_div := valiron_bivariate_lower_div hf (by omega : P₁.natDegree ≤ d)
    (by omega : Q₁.natDegree ≤ d) (mul_ne_zero hDU0 hD0) (mul_ne_zero hDstar0 hD0)
    hbez1 hbez2 hAord hBord hr1
  have hlo_avg := hlow_avg r hr1
  have hC1' := h1.trans (mul_le_mul_of_nonneg_right (le_max_left C1 0) hlog_nn)
  have hC2' := h2.trans (mul_le_mul_of_nonneg_right (le_max_left C2 0) hlog_nn)
  have hCconst_le : Cconst ≤ Cconst * log r := le_mul_of_one_le_right (by positivity) hlog1
  simp only [characteristic, Pi.add_apply] at hup hhom hC1' hC2' ⊢
  constructor
  · nlinarith [(le_abs_self (log Kl + log ‖meromorphicTrailingCoeffAt B 0‖)).trans
      (le_add_of_nonneg_left (abs_nonneg (log Ku - log ‖meromorphicTrailingCoeffAt B 0‖))),
      le_max_right (Mu : ℝ) (max C1 0 + max C2 0 + (Ml : ℝ))]
  · nlinarith [(le_abs_self (log Ku - log ‖meromorphicTrailingCoeffAt B 0‖)).trans
      (le_add_of_nonneg_right (abs_nonneg (log Kl + log ‖meromorphicTrailingCoeffAt B 0‖))),
      le_max_left (Mu : ℝ) (max C1 0 + max C2 0 + (Ml : ℝ))]

/-! ### Section 4: Generic Local Meromorphic Order of `evalRatPoly P f / evalRatPoly Q f` -/

private lemma meromorphicOrderAt_evalRatPoly_nonneg_of_nonneg (P : Polynomial (RatFunc ℂ))
    {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ} (hord : 0 ≤ meromorphicOrderAt f z)
    (hcoeff : ∀ i ∈ P.support, 0 ≤ meromorphicOrderAt (evalRatFunc (P.coeff i)) z) :
    0 ≤ meromorphicOrderAt (evalRatPoly P f) z :=
  le_meromorphicOrderAt_finset_sum P.support _
    (fun i _ ↦ (meromorphic_evalRatFunc (P.coeff i) z).fun_mul ((hf z).fun_pow i)) fun i hi ↦ by
    rw [meromorphicOrderAt_mul' (meromorphic_evalRatFunc (P.coeff i) z) ((hf z).fun_pow i),
      meromorphicOrderAt_pow' (hf z)]
    exact add_nonneg (hcoeff i hi) (nat_mul_nonneg_withTop i hord)

private lemma exists_finite_meromorphicOrderAt_evalRatPoly_at_pole {f : ℂ → ℂ} (hf : Meromorphic f)
    {P : Polynomial (RatFunc ℂ)} (hP : P ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ z ∉ S, ∀ m : ℕ, 0 < m →
      meromorphicOrderAt f z = (-(m : ℤ) : WithTop ℤ) →
      meromorphicOrderAt (evalRatPoly P f) z = (-((P.natDegree : ℤ) * (m : ℤ)) : WithTop ℤ) := by
  set d := P.natDegree
  refine ⟨{z : ℂ | 0 < meromorphicOrderAt (evalRatFunc P.leadingCoeff) z} ∪
      ⋃ i ∈ P.support, {z : ℂ | meromorphicOrderAt (evalRatFunc (P.coeff i)) z < 0},
    (finite_zeros_evalRatFunc (leadingCoeff_ne_zero.mpr hP)).union
      (P.support.finite_toSet.biUnion fun i _ ↦ finite_poles_evalRatFunc (P.coeff i)),
    fun z hz m hm hfm ↦ ?_⟩
  have hlead_mem : d ∈ P.support := mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hP)
  have hlead_ord : meromorphicOrderAt (evalRatFunc P.leadingCoeff) z = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hz (Or.inl h))
      (not_lt.mp fun h ↦ hz (Or.inr (mem_biUnion hlead_mem h)))
  have hEq : evalRatPoly P f = (fun w ↦ evalRatFunc P.leadingCoeff w * f w ^ d) +
      fun w ↦ ∑ i ∈ P.support.erase d, evalRatFunc (P.coeff i) w * f w ^ i :=
    funext fun _ ↦ (Finset.add_sum_erase _ _ hlead_mem).symm
  have hlead_term : meromorphicOrderAt (fun w ↦ evalRatFunc P.leadingCoeff w * f w ^ d) z =
      (-((d : ℤ) * (m : ℤ)) : WithTop ℤ) := by
    rw [meromorphicOrderAt_mul' (meromorphic_evalRatFunc P.leadingCoeff z) ((hf z).fun_pow d),
      meromorphicOrderAt_pow' (hf z), hlead_ord, zero_add, hfm]
    exact_mod_cast (by ring : (d : ℤ) * -(m : ℤ) = -((d : ℤ) * (m : ℤ)))
  have hrest_gt : (-((d : ℤ) * (m : ℤ)) : WithTop ℤ) <
      meromorphicOrderAt (fun w ↦ ∑ i ∈ P.support.erase d,
        evalRatFunc (P.coeff i) w * f w ^ i) z := by
    refine lt_of_lt_of_le (by norm_cast; omega :
        (-((d : ℤ) * (m : ℤ)) : WithTop ℤ) < (((-((d : ℤ) * (m : ℤ)) + 1) : ℤ) : WithTop ℤ)) ?_
    refine le_meromorphicOrderAt_finset_sum (P.support.erase d) _
      (fun i _ ↦ (meromorphic_evalRatFunc (P.coeff i) z).fun_mul ((hf z).fun_pow i)) fun i hi ↦ ?_
    have hi_mem := Finset.mem_of_mem_erase hi
    have hi_lt : i < d := lt_of_le_of_ne (le_natDegree_of_mem_supp i hi_mem)
      (Finset.ne_of_mem_erase hi)
    rw [meromorphicOrderAt_mul' (meromorphic_evalRatFunc (P.coeff i) z) ((hf z).fun_pow i),
      meromorphicOrderAt_pow' (hf z), hfm]
    exact (zero_add _).symm.trans_le (add_le_add
      (not_lt.mp fun h ↦ hz (Or.inr (mem_biUnion hi_mem h)))
      (by exact_mod_cast (by nlinarith : -((d : ℤ) * (m : ℤ)) + 1 ≤ (i : ℤ) * -(m : ℤ))))
  rw [hEq, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.fun_sum fun i _ ↦
    (meromorphic_evalRatFunc (P.coeff i) z).fun_mul ((hf z).fun_pow i))
    (hlead_term ▸ hrest_gt), hlead_term]

/-- Generic local meromorphic order of `evalRatPoly P f / evalRatPoly Q f` at poles of `f`. -/
theorem meromorphicOrderAt_evalRatPoly_div_at_pole {f : ℂ → ℂ} (hf : Meromorphic f)
    {P Q : Polynomial (RatFunc ℂ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ z ∉ S, ∀ m : ℕ, 0 < m →
      meromorphicOrderAt f z = (-(m : ℤ) : WithTop ℤ) →
      meromorphicOrderAt (fun w ↦ evalRatPoly P f w / evalRatPoly Q f w) z =
        (((Q.natDegree : ℤ) - (P.natDegree : ℤ)) * (m : ℤ) : WithTop ℤ) := by
  obtain ⟨SP, hSP, hPord⟩ := exists_finite_meromorphicOrderAt_evalRatPoly_at_pole hf hP
  obtain ⟨SQ, hSQ, hQord⟩ := exists_finite_meromorphicOrderAt_evalRatPoly_at_pole hf hQ
  refine ⟨SP ∪ SQ, hSP.union hSQ, fun z hz m hm hfm ↦ ?_⟩
  rw [mem_union, not_or] at hz
  rw [meromorphicOrderAt_div' (meromorphic_evalRatPoly P hf z) (meromorphic_evalRatPoly Q hf z),
    hPord z hz.1 m hm hfm, hQord z hz.2 m hm hfm]
  exact_mod_cast (by ring : -((P.natDegree : ℤ) * (m : ℤ)) - -((Q.natDegree : ℤ) * (m : ℤ)) =
    ((Q.natDegree : ℤ) - (P.natDegree : ℤ)) * (m : ℤ))

private lemma exists_finite_meromorphicOrderAt_evalRatPoly_eq_zero_of_not_isRoot
    {f : ℂ → ℂ} (hf : Meromorphic f) {H : Polynomial (RatFunc ℂ)} {b : RatFunc ℂ}
    (hHb : ¬ H.IsRoot b) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ z ∉ S,
      0 < meromorphicOrderAt (fun w ↦ f w - evalRatFunc b w) z →
      meromorphicOrderAt (evalRatPoly H f) z = 0 := by
  obtain ⟨H₁, hH₁⟩ := X_sub_C_dvd_sub_C_eval (p := H) (a := b)
  refine ⟨{z : ℂ | meromorphicOrderAt (evalRatFunc b) z < 0} ∪
      {z : ℂ | meromorphicOrderAt (evalRatFunc (H.eval b)) z < 0} ∪
      {z : ℂ | 0 < meromorphicOrderAt (evalRatFunc (H.eval b)) z} ∪
      ⋃ i ∈ H₁.support, {z : ℂ | meromorphicOrderAt (evalRatFunc (H₁.coeff i)) z < 0},
    (((finite_poles_evalRatFunc b).union (finite_poles_evalRatFunc (H.eval b))).union
      (finite_zeros_evalRatFunc hHb)).union
      (H₁.support.finite_toSet.biUnion fun i _ ↦ finite_poles_evalRatFunc (H₁.coeff i)),
    fun z hz hpos ↦ ?_⟩
  have hHb_ord : meromorphicOrderAt (evalRatFunc (H.eval b)) z = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hz (Or.inl (Or.inr h)))
      (not_lt.mp fun h ↦ hz (Or.inl (Or.inl (Or.inr h))))
  have hf_nn : 0 ≤ meromorphicOrderAt f z := by
    rw [show f = (fun w ↦ f w - evalRatFunc b w) + evalRatFunc b from funext fun w ↦ by simp]
    exact (le_min hpos.le (not_lt.mp fun h ↦ hz (Or.inl (Or.inl (Or.inl h))))).trans
      (meromorphicOrderAt_add ((hf z).fun_sub (meromorphic_evalRatFunc b z))
        (meromorphic_evalRatFunc b z))
  have hH₁_nn := meromorphicOrderAt_evalRatPoly_nonneg_of_nonneg H₁ hf hf_nn fun i hi ↦
    not_lt.mp fun h ↦ hz (Or.inr (mem_biUnion hi h))
  have hcod : evalRatPoly H f =ᶠ[codiscrete ℂ]
      fun w ↦ evalRatFunc (H.eval b) w + (f w - evalRatFunc b w) * evalRatPoly H₁ f w := by
    conv_lhs => rw [show H = C (H.eval b) + (X - C b) * H₁ by linear_combination hH₁]
    filter_upwards [evalRatPoly_add_eventuallyEq (C (H.eval b)) ((X - C b) * H₁) f,
      evalRatPoly_mul_eventuallyEq (X - C b) H₁ f] with w hadd hmul
    rw [hadd, hmul, evalRatPoly_C, evalRatPoly_X_sub_C]
  have hfb := (hf z).fun_sub (meromorphic_evalRatFunc b z)
  have hprod_pos : (0 : WithTop ℤ) <
      meromorphicOrderAt (fun w ↦ (f w - evalRatFunc b w) * evalRatPoly H₁ f w) z := by
    rw [meromorphicOrderAt_mul' hfb (meromorphic_evalRatPoly H₁ hf z)]
    exact add_pos_of_pos_of_nonneg hpos hH₁_nn
  rw [meromorphicOrderAt_eq_of_codiscrete hcod z]
  change meromorphicOrderAt (evalRatFunc (H.eval b) +
    fun w ↦ (f w - evalRatFunc b w) * evalRatPoly H₁ f w) z = 0
  rw [meromorphicOrderAt_add_eq_left_of_lt (hfb.fun_mul (meromorphic_evalRatPoly H₁ hf z))
    (hHb_ord.symm ▸ hprod_pos), hHb_ord]

/-- Generic local meromorphic order of `evalRatPoly P f / evalRatPoly Q f` at zeros of `f - b`
where `b : RatFunc ℂ` is not a root of `P` and `Q ≠ 0`. -/
theorem meromorphicOrderAt_evalRatPoly_div_at_root {f : ℂ → ℂ} (hf : Meromorphic f)
    {P Q : Polynomial (RatFunc ℂ)} (hQ : Q ≠ 0) {b : RatFunc ℂ} (hPb : ¬ P.IsRoot b) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ z ∉ S, ∀ p : ℕ, 0 < p →
      meromorphicOrderAt (fun w ↦ f w - evalRatFunc b w) z = ((p : ℤ) : WithTop ℤ) →
      meromorphicOrderAt (fun w ↦ evalRatPoly P f w / evalRatPoly Q f w) z =
        (-((Q.rootMultiplicity b : ℤ) * (p : ℤ)) : WithTop ℤ) := by
  obtain ⟨Q₀, hQeq, hQ₀_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ b
  obtain ⟨SP, hSP, hPord⟩ :=
    exists_finite_meromorphicOrderAt_evalRatPoly_eq_zero_of_not_isRoot hf hPb
  obtain ⟨SQ₀, hSQ₀, hQ₀ord⟩ := exists_finite_meromorphicOrderAt_evalRatPoly_eq_zero_of_not_isRoot
    hf (fun hr ↦ hQ₀_ndvd (dvd_iff_isRoot.mpr hr))
  refine ⟨SP ∪ SQ₀, hSP.union hSQ₀, fun z hz p hp hfp ↦ ?_⟩
  rw [mem_union, not_or] at hz
  have hpos : (0 : WithTop ℤ) < meromorphicOrderAt (fun w ↦ f w - evalRatFunc b w) z := by
    rw [hfp]; exact_mod_cast hp
  have hQ_cod : evalRatPoly Q f =ᶠ[codiscrete ℂ]
      fun w ↦ (f w - evalRatFunc b w) ^ Q.rootMultiplicity b * evalRatPoly Q₀ f w := by
    conv_lhs => rw [hQeq]
    filter_upwards [evalRatPoly_mul_eventuallyEq ((X - C b) ^ Q.rootMultiplicity b) Q₀ f,
      evalRatPoly_pow_eventuallyEq (X - C b) (Q.rootMultiplicity b) f] with w hmul hpow
    rw [hmul, hpow, evalRatPoly_X_sub_C]
  have hfb := (hf z).fun_sub (meromorphic_evalRatFunc b z)
  rw [meromorphicOrderAt_div' (meromorphic_evalRatPoly P hf z) (meromorphic_evalRatPoly Q hf z),
    hPord z hz.1 hpos, meromorphicOrderAt_eq_of_codiscrete hQ_cod z,
    meromorphicOrderAt_mul' (hfb.fun_pow _) (meromorphic_evalRatPoly Q₀ hf z),
    meromorphicOrderAt_pow' hfb, hfp, hQ₀ord z hz.2 hpos, add_zero]
  exact_mod_cast (by ring : (0 : ℤ) - (Q.rootMultiplicity b : ℤ) * (p : ℤ) =
    -((Q.rootMultiplicity b : ℤ) * (p : ℤ)))

/-- Regularity of `evalRatPoly P f / evalRatPoly Q f` when `Q` splits over `RatFunc ℂ`. -/
theorem meromorphicOrderAt_evalRatPoly_div_nonneg_of_splits {ι : Type*} (s : Finset ι)
    {f : ℂ → ℂ} (hf : Meromorphic f) (P Q : Polynomial (RatFunc ℂ))
    {c : RatFunc ℂ} (hc : c ≠ 0) (b : ι → RatFunc ℂ) (k : ι → ℕ)
    (hQ : Q = C c * ∏ i ∈ s, (X - C (b i)) ^ k i) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ z ∉ S, 0 ≤ meromorphicOrderAt f z →
      (∀ i ∈ s, meromorphicOrderAt (fun w ↦ f w - evalRatFunc (b i) w) z ≤ 0) →
      0 ≤ meromorphicOrderAt (fun w ↦ evalRatPoly P f w / evalRatPoly Q f w) z := by
  refine ⟨{z : ℂ | meromorphicOrderAt (evalRatFunc c) z < 0} ∪
      {z : ℂ | 0 < meromorphicOrderAt (evalRatFunc c) z} ∪
      (⋃ i ∈ P.support, {z : ℂ | meromorphicOrderAt (evalRatFunc (P.coeff i)) z < 0}) ∪
      ⋃ i ∈ s, {z : ℂ | meromorphicOrderAt (evalRatFunc (b i)) z < 0},
    (((finite_poles_evalRatFunc c).union (finite_zeros_evalRatFunc hc)).union
      (P.support.finite_toSet.biUnion fun i _ ↦ finite_poles_evalRatFunc (P.coeff i))).union
      (s.finite_toSet.biUnion fun i _ ↦ finite_poles_evalRatFunc (b i)),
    fun z hz hf_nn hle0 ↦ ?_⟩
  have hP_nn := meromorphicOrderAt_evalRatPoly_nonneg_of_nonneg P hf hf_nn fun i hi ↦
    not_lt.mp fun h ↦ hz (Or.inl (Or.inr (mem_biUnion hi h)))
  have hc_ord : meromorphicOrderAt (evalRatFunc c) z = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hz (Or.inl (Or.inl (Or.inr h))))
      (not_lt.mp fun h ↦ hz (Or.inl (Or.inl (Or.inl h))))
  have hQ_cod : evalRatPoly Q f =ᶠ[codiscrete ℂ]
      fun w ↦ evalRatFunc c w * ∏ i ∈ s, (f w - evalRatFunc (b i) w) ^ k i := by
    conv_lhs => rw [hQ]
    filter_upwards [evalRatPoly_mul_eventuallyEq (C c) (∏ i ∈ s, (X - C (b i)) ^ k i) f,
      evalRatPoly_prod_eventuallyEq s (fun i ↦ (X - C (b i)) ^ k i) f,
      (eventually_all_finset s).mpr fun i _ ↦
        evalRatPoly_pow_eventuallyEq (X - C (b i)) (k i) f] with w hmul hprod hpow
    rw [hmul, evalRatPoly_C, hprod]
    exact congr_arg _ (Finset.prod_congr rfl fun i hi ↦ by rw [hpow i hi, evalRatPoly_X_sub_C])
  have hm : ∀ i ∈ s, MeromorphicAt (fun w ↦ (f w - evalRatFunc (b i) w) ^ k i) z := fun i _ ↦
    ((hf z).fun_sub (meromorphic_evalRatFunc (b i) z)).fun_pow _
  have hQ_ord : meromorphicOrderAt (evalRatPoly Q f) z = 0 := by
    rw [meromorphicOrderAt_eq_of_codiscrete hQ_cod z,
      meromorphicOrderAt_mul' (meromorphic_evalRatFunc c z) (MeromorphicAt.fun_prod hm),
      hc_ord, zero_add, meromorphicOrderAt_fun_prod hm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [meromorphicOrderAt_pow' ((hf z).fun_sub (meromorphic_evalRatFunc (b i) z))]
    have hsub_nn : 0 ≤ meromorphicOrderAt (fun w ↦ f w - evalRatFunc (b i) w) z := by
      rw [show (fun w ↦ f w - evalRatFunc (b i) w) = f + -evalRatFunc (b i) from
        funext fun w ↦ sub_eq_add_neg _ _]
      refine (le_min hf_nn ?_).trans
        (meromorphicOrderAt_add (hf z) (meromorphic_evalRatFunc (b i) z).neg)
      rw [← meromorphicOrderAt_neg]; exact not_lt.mp fun h ↦ hz (Or.inr (mem_biUnion hi h))
    rw [le_antisymm (hle0 i hi) hsub_nn, mul_zero]
  rw [meromorphicOrderAt_div' (meromorphic_evalRatPoly P hf z) (meromorphic_evalRatPoly Q hf z),
    hQ_ord, sub_zero]; exact hP_nn

end ValueDistribution
