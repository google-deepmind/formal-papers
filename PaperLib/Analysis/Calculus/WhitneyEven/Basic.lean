module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.Hadamard.Convex
import TauCeti.Analysis.Calculus.Hadamard.HalfSpace

/-!
# Parametric Smooth Whitney Even-Function Theorem and 1D Parametric Morse Lemma

Two foundational local smooth normal-form results in finite-dimensional real calculus:

1. **1D parametric $C^\infty$ Whitney even-function theorem & even/odd decomposition**: any smooth
   germ $g(t, y)$ even in $t$ factors locally as $h(t^2, y)$ (via parametric Borel summation and
   square-root lifting of $t$-flat functions), and any smooth germ decomposes as
   $\alpha(t^2, y) + t\beta(t^2, y)$.
2. **1D parametric Morse lemma**: any smooth germ $f(t, y)$ with $f(0, 0) = 0$,
   $\partial_t f(0, 0) = 0$, $\partial_t^2 f(0, 0) \neq 0$ reduces locally to $c(y) + \sigma u^2$.

## Main declarations

- `exists_contDiffAt_comp_sq_of_even`: 1D parametric $C^\infty$ Whitney even-function theorem.
- `exists_contDiffAt_even_odd_decomp`: smooth even/odd decomposition
  $g(t, y) = \alpha(t^2, y) + t \beta(t^2, y)$.
- `exists_parametric_morse_1d`: 1D parametric Morse normal form.
- `not_exists_comp_sq_of_fst`, `exists_parametric_morse_1d_quadratic`,
  `not_exists_parametric_morse_1d_cubic`: positive and sharpness witnesses on
  $\mathbb{R} \times \mathbb{R}$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Parametric $C^\infty$ Whitney Even-Function Theorem and Even/Odd Decomposition -/

section FlatAndBorel

open scoped Nat
open ContinuousLinearMap (fst snd inl inr compL smulRightL)

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def IsFlatUpTo (N : ℕ) (r : ℝ × E → F) : Prop :=
  ContDiff ℝ (N : ℕ) r ∧ ∀ j < N, ∀ y : E, iteratedDeriv j (fun t ↦ r (t, y)) 0 = 0

private def partialT (r : ℝ × E → F) (p : ℝ × E) : F := fderiv ℝ r p (1, 0)

private def partialY (r : ℝ × E → F) (p : ℝ × E) : E →L[ℝ] F := (fderiv ℝ r p).comp (inr ℝ ℝ E)

private def divT (r : ℝ × E → F) (p : ℝ × E) : F :=
  segmentAverage (fun _ ↦ 1) (fun τ ↦ partialT r (τ, p.2)) 0 p.1

private def sqrtLift (r : ℝ × E → F) (p : ℝ × E) : F :=
  if 0 < p.1 then r (Real.sqrt p.1, p.2) else 0

private lemma hasDerivAt_prod_left (t : ℝ) (y : E) :
    HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, (0 : E)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t y)

private lemma isFlatUpTo_mono {M N : ℕ} (h : M ≤ N) {r : ℝ × E → F} (hr : IsFlatUpTo N r) :
    IsFlatUpTo M r :=
  ⟨hr.1.of_le (mod_cast h), fun j hj y ↦ hr.2 j (lt_of_lt_of_le hj h) y⟩

private lemma contDiff_deriv_of_succ {N : ℕ} {u : ℝ → F} (hu : ContDiff ℝ ((N + 1 : ℕ)) u) :
    ContDiff ℝ (N : ℕ) (deriv u) :=
  (hu.fderiv_right (m := (N : ℕ)) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_partialT {N : ℕ} {r : ℝ × E → F} (hr : ContDiff ℝ ((N + 1 : ℕ)) r) :
    ContDiff ℝ (N : ℕ) (partialT r) :=
  (hr.fderiv_right (m := (N : ℕ)) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_partialY {N : ℕ} {r : ℝ × E → F} (hr : ContDiff ℝ ((N + 1 : ℕ)) r) :
    ContDiff ℝ (N : ℕ) (partialY r) :=
  ((compL ℝ E (ℝ × E) F).flip (inr ℝ ℝ E)).contDiff.comp
    (hr.fderiv_right (m := (N : ℕ)) (by norm_cast))

private lemma partialT_eq_deriv {N : ℕ} (hN : 1 ≤ N) {r : ℝ × E → F}
    (hr : ContDiff ℝ (N : ℕ) r) (t : ℝ) (y : E) :
    partialT r (t, y) = deriv (fun τ ↦ r (τ, y)) t :=
  ((hr.differentiable (by exact_mod_cast (by omega : N ≠ 0)) (t, y)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_prod_left t y)).deriv.symm

private lemma contDiff_divT {N : ℕ} {r : ℝ × E → F} (hr : ContDiff ℝ ((N + 1 : ℕ)) r) :
    ContDiff ℝ (N : ℕ) (divT r) :=
  (((contDiff_partialT hr).comp (contDiff_snd.prodMk contDiff_fst)).contDiff_segmentAverage_param
    (w := fun _ ↦ 1) intervalIntegrable_const 0).comp (contDiff_snd.prodMk contDiff_fst)

private lemma smul_divT_eq [CompleteSpace F] {N : ℕ} (hN : 1 ≤ N) {r : ℝ × E → F}
    (hr : ContDiff ℝ (N : ℕ) r) {t : ℝ} {y : E} (hr0 : r (0, y) = 0) :
    t • divT r (t, y) = r (t, y) := by
  have hsl : ContDiff ℝ 1 (fun τ ↦ r (τ, y)) :=
    (hr.of_le (by exact_mod_cast hN)).comp (contDiff_id.prodMk (contDiff_const (c := y)))
  have hhad := ContDiff.sub_eq_hadamardFactor_apply (fun τ ↦ r (τ, y)) hsl 0 t
  rw [hr0, sub_zero, sub_zero] at hhad
  rw [hhad, hadamardFactor_eq_integral_Icc, divT, segmentAverage_eq_integral_Icc]
  have hint : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ fderiv ℝ (fun τ ↦ r (τ, y)) (0 + u • t)) (Icc 0 1) :=
    ((hsl.fderiv_right (m := 0) (by norm_num)).continuous.comp
      (by fun_prop)).continuousOn.integrableOn_Icc
  dsimp only; simp only [sub_zero]
  rw [ContinuousLinearMap.integral_apply hint t, ← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
  simp only [one_smul, zero_add, smul_eq_mul, partialT_eq_deriv hN hr, fderiv_eq_smul_deriv]

private lemma iteratedDeriv_id_smul_zero {m : ℕ} {u : ℝ → F}
    (hu : ContDiff ℝ ((m + 1 : ℕ)) u) :
    iteratedDeriv (m + 1) (fun t : ℝ ↦ t • u t) 0 = (m + 1 : ℝ) • iteratedDeriv m u 0 := by
  induction m generalizing u with
  | zero =>
    have hd : HasDerivAt (fun t : ℝ ↦ t • u t) ((0 : ℝ) • deriv u 0 + (1 : ℝ) • u 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul ((hu.differentiable (by norm_num) 0).hasDerivAt)
    rw [iteratedDeriv_one, iteratedDeriv_zero, hd.deriv]; simp
  | succ n ih =>
    have hderiv : deriv (fun t : ℝ ↦ t • u t) = fun t ↦ u t + t • deriv u t := funext fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s • u s) (t • deriv u t + (1 : ℝ) • u t) t :=
        (hasDerivAt_id t).smul ((hu.differentiable (by norm_cast) t).hasDerivAt)
      rw [hd.deriv, one_smul, add_comm]
    have hdu := contDiff_deriv_of_succ hu
    have hsmul_cd : ContDiff ℝ ((n + 1 : ℕ)) (fun t : ℝ ↦ t • deriv u t) := contDiff_id.smul hdu
    rw [iteratedDeriv_succ', hderiv,
      show (fun t : ℝ ↦ u t + t • deriv u t) = u + fun t ↦ t • deriv u t from rfl,
      iteratedDeriv_add (hu.of_le (by norm_cast; omega)).contDiffAt hsmul_cd.contDiffAt,
      ih hdu, ← iteratedDeriv_succ']; push_cast; module

private lemma isFlatUpTo_partialT {N : ℕ} {r : ℝ × E → F} (hr : IsFlatUpTo (N + 1) r) :
    IsFlatUpTo N (partialT r) :=
  ⟨contDiff_partialT hr.1, fun j hj y ↦ by
    rw [show (fun t ↦ partialT r (t, y)) = deriv (fun t ↦ r (t, y)) from
      funext fun t ↦ partialT_eq_deriv (by omega) hr.1 t y, ← iteratedDeriv_succ']
    exact hr.2 (j + 1) (by omega) y⟩

private lemma isFlatUpTo_divT [CompleteSpace F] {N : ℕ} {r : ℝ × E → F}
    (hr : IsFlatUpTo (N + 1) r) : IsFlatUpTo N (divT r) := by
  refine ⟨contDiff_divT hr.1, fun j hj y ↦ ?_⟩
  have hzero : iteratedDeriv (j + 1) (fun t ↦ t • divT r (t, y)) 0 = 0 := by
    rw [show (fun t ↦ t • divT r (t, y)) = fun t ↦ r (t, y) from funext fun t ↦
      smul_divT_eq (by omega) hr.1 (by simpa using hr.2 0 (Nat.succ_pos N) y)]
    exact hr.2 (j + 1) (by omega) y
  have hcd : ContDiff ℝ ((j + 1 : ℕ)) (fun t ↦ divT r (t, y)) :=
    ((contDiff_divT hr.1).of_le (by norm_cast)).comp (contDiff_id.prodMk (contDiff_const (c := y)))
  have hsmul := iteratedDeriv_id_smul_zero hcd
  rw [hzero] at hsmul; exact (smul_eq_zero.mp hsmul.symm).resolve_left (by positivity)

private lemma exists_pow_smul_of_isFlatUpTo [CompleteSpace F] {k M : ℕ} {r : ℝ × E → F}
    (hr : IsFlatUpTo (k + M) r) :
    ∃ q : ℝ × E → F, IsFlatUpTo M q ∧ ∀ t y, r (t, y) = t ^ k • q (t, y) := by
  induction k generalizing r with
  | zero => exact ⟨r, by simpa using hr, fun _ _ ↦ by simp⟩
  | succ k ih =>
    have hr' : IsFlatUpTo ((k + M) + 1) r := by rwa [show k + 1 + M = (k + M) + 1 by omega] at hr
    obtain ⟨q, hq, hreq⟩ := ih (isFlatUpTo_divT hr')
    exact ⟨q, hq, fun t y ↦ by
      rw [← smul_divT_eq (by omega) hr'.1 (by simpa using hr'.2 0 (by omega) y),
        hreq t y, smul_smul, pow_succ']⟩

private lemma iteratedDeriv_pow_smul_zero {k m : ℕ} {u : ℝ → F}
    (hu : ContDiff ℝ (m : ℕ) u) (hmk : m < k) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ k • u t) 0 = 0 := by
  induction m generalizing k u with
  | zero => simp [zero_pow (by omega : k ≠ 0)]
  | succ m ih =>
    rcases k with _ | k; · omega
    have hderiv : deriv (fun t : ℝ ↦ t ^ (k + 1) • u t) =
        fun t ↦ t ^ k • (((k + 1 : ℝ) • u t) + t • deriv u t) := funext fun t ↦ by
      have hd : deriv (fun s : ℝ ↦ s ^ (k + 1) • u s) t =
          t ^ (k + 1) • deriv u t + ((k + 1 : ℝ) * t ^ k) • u t := by
        convert ((hasDerivAt_pow (k + 1) t).smul
          ((hu.differentiable (by norm_cast) t).hasDerivAt)).deriv using 2; simp
      rw [hd, pow_succ, smul_add, smul_smul, smul_smul, add_comm,
        mul_comm (t ^ k) ((k : ℝ) + 1), mul_comm (t ^ k) t]
    rw [iteratedDeriv_succ', hderiv]
    exact ih (((hu.of_le (by norm_cast; omega)).const_smul _).add
      (contDiff_id.smul (contDiff_deriv_of_succ hu))) (by omega)

private lemma isFlatUpTo_partialY [CompleteSpace F] {N : ℕ} {r : ℝ × E → F}
    (hr : IsFlatUpTo (2 * N + 2) r) : IsFlatUpTo N (partialY r) := by
  refine ⟨(contDiff_partialY hr.1).of_le (by norm_cast; omega), fun j hj y ↦ ?_⟩
  obtain ⟨q, hq, hreq⟩ :=
    exists_pow_smul_of_isFlatUpTo (isFlatUpTo_mono (by omega : j + 1 + (N + 1) ≤ _) hr)
  have hpy : ∀ t, partialY r (t, y) = t ^ (j + 1) • partialY q (t, y) := fun t ↦ by
    have hd_r := (hr.1.differentiable (by norm_cast) (t, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    have hd_q := (hq.1.differentiable (by norm_cast) (t, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    exact hd_r.unique (show HasFDerivAt (fun y' ↦ r (t, y')) (t ^ (j + 1) • partialY q (t, y)) y by
      rw [show (fun y' ↦ r (t, y')) = t ^ (j + 1) • (fun y' ↦ q (t, y')) from funext (hreq t)]
      exact hd_q.const_smul (t ^ (j + 1)))
  simp_rw [hpy]
  exact iteratedDeriv_pow_smul_zero (((contDiff_partialY hq.1).of_le (by norm_cast; omega)).comp
    (contDiff_id.prodMk (contDiff_const (c := y)))) (Nat.lt_succ_self j)

private lemma iteratedDeriv_comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {m : ℕ} {u : ℝ → F} (hu : ContDiff ℝ (m : ℕ) u) (x : ℝ) :
    iteratedDeriv m (fun t ↦ L (u t)) x = L (iteratedDeriv m u x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ m (L ∘ u) x) (fun _ ↦ 1) = L ((iteratedFDeriv ℝ m u x) (fun _ ↦ 1))
  rw [L.iteratedFDeriv_comp_left hu.contDiffAt le_rfl]; simp

private def sqrtLiftDerivFlat (r : ℝ × E → F) (p : ℝ × E) : (ℝ × E) →L[ℝ] F :=
  (fst ℝ ℝ E).smulRight ((2 : ℝ)⁻¹ • divT (partialT r) p) + (partialY r p).comp (snd ℝ ℝ E)

private lemma isFlatUpTo_sqrtLiftDerivFlat [CompleteSpace F] {N : ℕ} {r : ℝ × E → F}
    (hr : IsFlatUpTo (2 * N + 2) r) : IsFlatUpTo N (sqrtLiftDerivFlat r) := by
  have h1 := isFlatUpTo_mono (by omega : N ≤ _) (isFlatUpTo_divT (isFlatUpTo_partialT hr))
  have h2 := isFlatUpTo_partialY hr
  let L₁ := (smulRightL ℝ ℝ ℝ (ℝ × E) F (fst ℝ ℝ E)).comp ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F)
  let L₂ := (compL ℝ (ℝ × E) E F).flip (snd ℝ ℝ E)
  rw [show sqrtLiftDerivFlat r = fun p ↦ L₁ (divT (partialT r) p) + L₂ (partialY r p) from
    funext fun p ↦ ContinuousLinearMap.ext fun x ↦ by
      simp only [sqrtLiftDerivFlat, L₁, L₂, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
      rw [show (smulRightL ℝ ℝ ℝ (ℝ × E) F (fst ℝ ℝ E) ((2 : ℝ)⁻¹ • divT (partialT r) p)) x =
        (fst ℝ ℝ E x) • ((2 : ℝ)⁻¹ • divT (partialT r) p) from rfl, smul_comm]]
  refine ⟨(L₁.contDiff.comp h1.1).add (L₂.contDiff.comp h2.1), fun j hj y ↦ ?_⟩
  have hs1 : ContDiff ℝ (j : ℕ) (fun t ↦ divT (partialT r) (t, y)) :=
    (h1.1.of_le (by norm_cast; omega)).comp (contDiff_id.prodMk (contDiff_const (c := y)))
  have hs2 : ContDiff ℝ (j : ℕ) (fun t ↦ partialY r (t, y)) :=
    (h2.1.of_le (by norm_cast; omega)).comp (contDiff_id.prodMk (contDiff_const (c := y)))
  change iteratedDeriv j ((L₁ ∘ fun t ↦ divT (partialT r) (t, y)) +
    (L₂ ∘ fun t ↦ partialY r (t, y))) 0 = 0
  rw [iteratedDeriv_add (L₁.contDiff.comp hs1).contDiffAt (L₂.contDiff.comp hs2).contDiffAt]
  change iteratedDeriv j (fun t ↦ L₁ (divT (partialT r) (t, y))) 0 +
    iteratedDeriv j (fun t ↦ L₂ (partialY r (t, y))) 0 = 0
  rw [iteratedDeriv_comp_clm L₁ hs1 0, iteratedDeriv_comp_clm L₂ hs2 0,
    h1.2 j hj y, h2.2 j hj y, map_zero, map_zero, add_zero]

private lemma hasFDerivAt_sqrtLift [CompleteSpace F] {r : ℝ × E → F}
    (hr : IsFlatUpTo 4 r) (p : ℝ × E) :
    HasFDerivAt (sqrtLift r) (sqrtLift (sqrtLiftDerivFlat r) p) p := by
  rcases lt_trichotomy 0 p.1 with hp | hp | hp
  · refine HasFDerivAt.congr_of_eventuallyEq ?_ (by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
      simp [sqrtLift, hq] : sqrtLift r =ᶠ[𝓝 p] fun q ↦ r (Real.sqrt q.1, q.2))
    have hsq := (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have hcomp : HasFDerivAt (fun q : ℝ × E ↦ r (Real.sqrt q.1, q.2))
        ((fderiv ℝ r (Real.sqrt p.1, p.2)).comp
          (((1 / (2 * Real.sqrt p.1)) • fst ℝ ℝ E).prod (snd ℝ ℝ E))) p :=
      (hr.1.differentiable (by norm_num) (Real.sqrt p.1, p.2)).hasFDerivAt.comp p
        (hsq.prodMk hasFDerivAt_snd)
    convert hcomp using 1
    apply ContinuousLinearMap.ext; rintro ⟨ds, dy⟩
    simp only [sqrtLift, hp, ↓reduceIte, sqrtLiftDerivFlat, ContinuousLinearMap.coe_comp,
      Function.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
      smul_apply, smul_eq_mul, partialY, ContinuousLinearMap.inr_apply]
    rw [show ((1 / (2 * Real.sqrt p.1)) * ds, dy) =
        ((1 / (2 * Real.sqrt p.1)) * ds) • ((1 : ℝ), (0 : E)) + (0, dy) by ext <;> simp,
      map_add, map_smul]; congr 1
    have hpt := isFlatUpTo_partialT hr
    have hdiv := smul_divT_eq (by omega) hpt.1 (t := Real.sqrt p.1)
      (by simpa using hpt.2 0 (by omega) p.2)
    change ds • (2 : ℝ)⁻¹ • divT (partialT r) (Real.sqrt p.1, p.2) =
      ((1 / (2 * Real.sqrt p.1)) * ds) • partialT r (Real.sqrt p.1, p.2)
    rw [← hdiv, smul_smul, smul_smul]; congr 1
    have hne : Real.sqrt p.1 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'; field_simp
  · rw [show sqrtLift (sqrtLiftDerivFlat r) p = 0 by simp [sqrtLift, ← hp],
      hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [show sqrtLift r p = 0 by simp [sqrtLift, ← hp], sub_zero, zero_apply]
    obtain ⟨q, hq, hreq⟩ := exists_pow_smul_of_isFlatUpTo (k := 4) (M := 0) hr
    let M : ℝ := ‖q (0, p.2)‖ + 1
    have hM := hq.1.continuous.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖q (0, p.2)‖))
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have htend : Tendsto (fun v : ℝ × E ↦ (Real.sqrt v.1, p.2 + v.2)) (𝓝 0) (𝓝 (0, p.2)) := by
      simpa using ((Real.continuous_sqrt.comp continuous_fst).prodMk
        (continuous_const.add continuous_snd)).continuousAt (x := (0 : ℝ × E)) |>.tendsto
    have hsmall_tend : Tendsto (fun v : ℝ × E ↦ M * ‖v‖) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_norm.continuousAt (x := (0 : ℝ × E))).tendsto).const_mul M
    have hsmall : ∀ᶠ v : ℝ × E in 𝓝 0, M * ‖v‖ ≤ c := hsmall_tend.eventually (Iic_mem_nhds hc)
    filter_upwards [htend.eventually hM, hsmall] with v hvM hvc
    by_cases hv1 : 0 < v.1
    · simp only [sqrtLift, show (p + v).1 = v.1 by simp [← hp], hv1, ↓reduceIte, Prod.snd_add, hreq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _),
        show Real.sqrt v.1 ^ 4 = v.1 ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv1.le]]
      have hv1_le : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs v.1]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_fst_le v) 2
      calc v.1 ^ 2 * ‖q (Real.sqrt v.1, p.2 + v.2)‖
          ≤ ‖v‖ ^ 2 * M := mul_le_mul hv1_le hvM.le (norm_nonneg _) (sq_nonneg _)
        _ = (M * ‖v‖) * ‖v‖ := by ring
        _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hvc (norm_nonneg _)
    · simp only [sqrtLift, show (p + v).1 = v.1 by simp [← hp], hv1, ↓reduceIte, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
  · rw [show sqrtLift (sqrtLiftDerivFlat r) p = 0 by simp [sqrtLift, not_lt.mpr hp.le]]
    refine (hasFDerivAt_const (0 : F) p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
    simp [sqrtLift, not_lt.mpr hq.le]

private def flatOrder : ℕ → ℕ | 0 => 4 | n + 1 => 2 * flatOrder n + 2

private lemma four_le_flatOrder (n : ℕ) : 4 ≤ flatOrder n := by
  induction n with | zero => exact le_rfl | succ _ _ => simp only [flatOrder]; omega

private lemma contDiff_sqrtLift_aux (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {r : ℝ × E → G}, IsFlatUpTo (flatOrder n) r → ContDiff ℝ (n : ℕ) (sqrtLift r) := by
  induction n with
  | zero =>
    intro G _ _ _ r hr; rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun p ↦ (hasFDerivAt_sqrtLift hr p).differentiableAt
  | succ n ih =>
    intro G _ _ _ r hr; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    have hr4 := isFlatUpTo_mono (four_le_flatOrder (n + 1)) hr
    refine ⟨fun p ↦ (hasFDerivAt_sqrtLift hr4 p).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [show fderiv ℝ (sqrtLift r) = sqrtLift (sqrtLiftDerivFlat r) from
      funext fun p ↦ (hasFDerivAt_sqrtLift hr4 p).fderiv]
    exact ih (isFlatUpTo_sqrtLiftDerivFlat hr)

private lemma contDiff_sqrtLift (n : ℕ) {r : ℝ × E → ℝ}
    (hr : IsFlatUpTo (flatOrder n) r) : ContDiff ℝ (n : ℕ) (sqrtLift r) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun p ↦ (hasFDerivAt_sqrtLift hr p).differentiableAt
  | succ n =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    have hr4 := isFlatUpTo_mono (four_le_flatOrder (n + 1)) hr
    refine ⟨fun p ↦ (hasFDerivAt_sqrtLift hr4 p).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [show fderiv ℝ (sqrtLift r) = sqrtLift (sqrtLiftDerivFlat r) from
      funext fun p ↦ (hasFDerivAt_sqrtLift hr4 p).fderiv]
    exact contDiff_sqrtLift_aux n (isFlatUpTo_sqrtLiftDerivFlat hr)

/-! #### Parametric Borel Summation -/

private def borelCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private lemma norm_iteratedFDeriv_comp_clm_le {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {k i : ℕ} (hik : i ≤ k) {f : Y → Z} (hf : ContDiff ℝ (k : ℕ) f)
    (L : X →L[ℝ] Y) (x : X) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast hik)]
  simpa [Finset.prod_const] using
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i f (L x)) fun _ ↦ L

private lemma norm_iteratedFDeriv_slice_le {k i : ℕ} (hik : i ≤ k) {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ (k : ℕ) f) (y : E) (s : ℝ) :
    ‖iteratedFDeriv ℝ i (fun τ ↦ f (τ, y)) s‖ ≤ ‖iteratedFDeriv ℝ i f (s, y)‖ := by
  let g : ℝ × E → ℝ := fun p ↦ f ((0, y) + p)
  have hinl : ‖inl ℝ ℝ E‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp [Prod.norm_def]
  rw [show (fun τ ↦ f (τ, y)) = g ∘ inl ℝ ℝ E by ext τ; simp [g]]
  have hg : ContDiff ℝ (k : ℕ) g := hf.comp (contDiff_const.add contDiff_id)
  refine (norm_iteratedFDeriv_comp_clm_le hik hg (inl ℝ ℝ E) s).trans ?_
  rw [show iteratedFDeriv ℝ i g (inl ℝ ℝ E s) = iteratedFDeriv ℝ i f (s, y) by
    simpa [g] using iteratedFDeriv_comp_add_left i (0, y) (inl ℝ ℝ E s)]
  simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinl i) (norm_nonneg _)

private lemma norm_iteratedFDeriv_scaledProd_le {k m : ℕ} (hmk : m < k) {r Bψ Ba : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hBψ0 : 0 ≤ Bψ) (hBa0 : 0 ≤ Ba)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (k : ℕ) ψ) (hBψ : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ Bψ)
    {a : E → ℝ} (ha : ContDiff ℝ (k : ℕ) a) (hBa : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i a y‖ ≤ Ba)
    (p : ℝ × E) :
    ‖iteratedFDeriv ℝ m (fun q : ℝ × E ↦ r ^ k * (ψ (r⁻¹ * q.1) * a q.2)) p‖ ≤
      r * ((2 : ℝ) ^ k * Bψ * Ba) := by
  let L₁ : (ℝ × E) →L[ℝ] ℝ := r⁻¹ • fst ℝ ℝ E; let L₂ : (ℝ × E) →L[ℝ] E := snd ℝ ℝ E
  have hL₁ : ‖L₁‖ ≤ r⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun q ↦ by
    simpa [L₁, abs_of_pos hr] using mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_fst_le q) (inv_nonneg.mpr hr.le)
  have hL₂ : ‖L₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simpa [L₂] using norm_snd_le q
  have hg₁ := hψ.comp L₁.contDiff; have hg₂ := ha.comp L₂.contDiff
  rw [show (fun q : ℝ × E ↦ r ^ k * (ψ (r⁻¹ * q.1) * a q.2)) =
        fun q ↦ r ^ k • ((ψ ∘ L₁) q * (a ∘ L₂) q) by ext q; simp [L₁, L₂],
    iteratedFDeriv_const_smul_apply' ((hg₁.mul hg₂).of_le (by exact_mod_cast hmk.le)).contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      r ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ψ ∘ L₁) p‖ *
        ‖iteratedFDeriv ℝ (m - i) (a ∘ L₂) p‖) ≤ (m.choose i : ℝ) * (r * Bψ * Ba) := fun i hi ↦ by
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ‖iteratedFDeriv ℝ i (ψ ∘ L₁) p‖ ≤ Bψ * (r⁻¹) ^ i :=
      (norm_iteratedFDeriv_comp_clm_le (him.trans hmk.le) hψ L₁ p).trans
        (mul_le_mul (hBψ i (him.trans hmk.le) _) (pow_le_pow_left₀ (norm_nonneg _) hL₁ i)
          (pow_nonneg (norm_nonneg _) _) hBψ0)
    have h2 : ‖iteratedFDeriv ℝ (m - i) (a ∘ L₂) p‖ ≤ Ba := by
      simpa only [one_pow, mul_one] using
        (norm_iteratedFDeriv_comp_clm_le ((Nat.sub_le m i).trans hmk.le) ha L₂ p).trans
          (mul_le_mul (hBa (m - i) ((Nat.sub_le m i).trans hmk.le) _)
            (pow_le_pow_left₀ (norm_nonneg _) hL₂ (m - i)) (pow_nonneg (norm_nonneg _) _) hBa0)
    have hpow : r ^ k * (r⁻¹) ^ i ≤ r := by
      rw [inv_pow, ← pow_sub₀ r hr.ne' (him.trans hmk.le)]
      simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ k - i by omega)
    calc r ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ψ ∘ L₁) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (a ∘ L₂) p‖)
        ≤ r ^ k * ((m.choose i : ℝ) * (Bψ * (r⁻¹) ^ i) * Ba) := by gcongr
      _ = (m.choose i : ℝ) * ((r ^ k * (r⁻¹) ^ i) * Bψ * Ba) := by ring
      _ ≤ (m.choose i : ℝ) * (r * Bψ * Ba) := by gcongr
  calc r ^ k * ‖iteratedFDeriv ℝ m (fun y ↦ (ψ ∘ L₁) y * (a ∘ L₂) y) p‖
      ≤ r ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ψ ∘ L₁) p‖ *
          ‖iteratedFDeriv ℝ (m - i) (a ∘ L₂) p‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hg₁ hg₂ p (by exact_mod_cast hmk.le))
          (pow_nonneg hr.le _)
    _ = ∑ i ∈ Finset.range (m + 1), r ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (ψ ∘ L₁) p‖ *
          ‖iteratedFDeriv ℝ (m - i) (a ∘ L₂) p‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (r * Bψ * Ba) := Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ m * (r * Bψ * Ba) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ k * (r * Bψ * Ba) := by gcongr; exact one_le_two
    _ = r * ((2 : ℝ) ^ k * Bψ * Ba) := by ring

private lemma exists_small_paramJet {k : ℕ} {a : E → ℝ} (ha : ContDiff ℝ (k : ℕ) a)
    (hasupp : HasCompactSupport a) (ha_inf : ContDiffAt ℝ ∞ a 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ × E → ℝ, ContDiff ℝ (k : ℕ) f ∧ ContDiffAt ℝ ∞ f (0, 0) ∧
      (∀ m < k, ∀ p, ‖iteratedFDeriv ℝ m f p‖ ≤ ε) ∧
      (∀ y, (fun s ↦ f (s, y)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ s ^ k * a y) := by
  let ψ : ℝ → ℝ := fun u ↦ borelCutoff u * u ^ k
  have hψ : ContDiff ℝ ∞ ψ := borelCutoff.contDiff.mul (contDiff_id.pow k)
  obtain ⟨Bψ, hBψ0, hBψ⟩ := borelCutoff.hasCompactSupport.mul_right.exists_bound_iteratedFDeriv hψ k
  obtain ⟨Ba, hBa0, hBa⟩ := hasupp.exists_bound_iteratedFDeriv_of_contDiff ha
  let C : ℝ := 1 + (2 : ℝ) ^ k * Bψ * Ba
  have hC : 0 < C := by dsimp only [C]; positivity
  let r : ℝ := min 1 (ε / C)
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε hC)
  let f : ℝ × E → ℝ := fun p ↦ r ^ k * (ψ (r⁻¹ * p.1) * a p.2)
  have hg₁ : ContDiff ℝ ∞ (fun p : ℝ × E ↦ ψ (r⁻¹ * p.1)) :=
    hψ.comp (contDiff_const.mul contDiff_fst)
  refine ⟨f, ((hg₁.of_le (by simp)).mul (ha.comp contDiff_snd)).const_smul (r ^ k),
    (hg₁.contDiffAt.mul (ha_inf.comp (0, 0) contDiffAt_snd)).const_smul (r ^ k),
    fun m hmk p ↦ (norm_iteratedFDeriv_scaledProd_le hmk hr (min_le_left _ _) hBψ0 hBa0
      (hψ.of_le (by simp)) hBψ ha hBa p).trans
      ((mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) hr.le).trans
        ((le_div_iff₀ hC).mp (min_le_right 1 (ε / C)))), fun y ↦ ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with s hs
  have habs : |r⁻¹ * s| ≤ 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hs)
  have h1 : borelCutoff (r⁻¹ * s) = 1 :=
    borelCutoff.one_of_mem_closedBall (by simpa [borelCutoff, Real.dist_eq] using habs)
  simp only [f, ψ, h1, one_mul, mul_pow]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]

private lemma exists_param_borel {a : ℕ → E → ℝ} (ha : ∀ k, ContDiff ℝ (k : ℕ) (a k))
    (hasupp : ∀ k, HasCompactSupport (a k)) (ha_inf : ∀ k, ContDiffAt ℝ ∞ (a k) 0) :
    ∃ h : ℝ × E → ℝ, ContDiffAt ℝ ∞ h (0, 0) ∧
      ∀ k y, iteratedDeriv k (fun s ↦ h (s, y)) 0 = (k ! : ℝ) * a k y := by
  choose f hf hf_inf hsmall hnear using fun k : ℕ ↦
    exists_small_paramJet (ha k) (hasupp k) (ha_inf k) (ε := (1 / 2 : ℝ) ^ k) (by positivity)
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let h : ℝ × E → ℝ := fun p ↦ ∑' k, f k p
  have hsummable_f : ∀ p, Summable (fun k ↦ f k p) := fun p ↦
    .of_norm_bounded_eventually hgeom <| by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_gt_atTop 0] with k hk
      simpa [norm_iteratedFDeriv_zero] using hsmall k 0 hk p
  have hsplit : ∀ (m : ℕ) (p : ℝ × E),
      h p = (∑ k ∈ Finset.range (m + 1), f k p) +
        ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val p :=
    fun m p ↦ (Summable.sum_add_tsum_subtype_compl (hsummable_f p) (Finset.range (m + 1))).symm
  have htail_cd : ∀ m : ℕ, ContDiff ℝ (m : ℕ)
      (fun p : ℝ × E ↦ ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val p) := fun m ↦
    contDiff_tsum (v := fun _ k ↦ (1 / 2 : ℝ) ^ k.val)
      (fun k ↦ (hf k.val).of_le (by exact_mod_cast (show m < k.val by simpa using k.property).le))
      (fun _ _ ↦ hgeom.subtype _)
      (fun j k p hj ↦ hsmall k.val j (lt_of_le_of_lt (by exact_mod_cast hj) (by simpa using
        k.property)) p)
  have hh : ContDiffAt ℝ ∞ h (0, 0) := contDiffAt_infty.mpr fun m ↦ by
    rw [show h = (fun p ↦ ∑ k ∈ Finset.range (m + 1), f k p) +
        (fun p ↦ ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val p) from funext (hsplit m)]
    exact (ContDiffAt.sum fun k _ ↦ (hf_inf k).of_le (by simp)).add (htail_cd m).contDiffAt
  refine ⟨h, hh, fun m y ↦ ?_⟩
  have hf_at : ∀ k, ContDiffAt ℝ (m : ℕ) (fun s ↦ f k (s, y)) 0 := fun k ↦
    ((contDiff_id.pow k).mul contDiff_const : ContDiff ℝ (m : ℕ) _).contDiffAt
      |>.congr_of_eventuallyEq (hnear k y)
  have htail_sl : ContDiff ℝ (m : ℕ)
      (fun s : ℝ ↦ ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val (s, y)) :=
    (htail_cd m).comp (contDiff_id.prodMk (contDiff_const (c := y)))
  have hadd : iteratedDeriv m
      ((fun s ↦ ∑ k ∈ Finset.range (m + 1), f k (s, y)) +
        fun s ↦ ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val (s, y)) 0 =
      iteratedDeriv m (fun s ↦ ∑ k ∈ Finset.range (m + 1), f k (s, y)) 0 +
        iteratedDeriv m (fun s ↦ ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val (s, y)) 0 :=
    iteratedDeriv_add (ContDiffAt.sum fun k _ ↦ hf_at k) htail_sl.contDiffAt
  rw [show (fun s ↦ h (s, y)) = (fun s ↦ ∑ k ∈ Finset.range (m + 1), f k (s, y)) +
      (fun s ↦ ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val (s, y)) from
        funext fun s ↦ hsplit m (s, y), hadd]
  have htail_zero : iteratedDeriv m
      (fun s : ℝ ↦ ∑' k : {k : ℕ // k ∉ Finset.range (m + 1)}, f k.val (s, y)) 0 = 0 := by
    let gslice : {k : ℕ // k ∉ Finset.range (m + 1)} → ℝ → ℝ := fun k s ↦ f k.val (s, y)
    have hd := iteratedFDeriv_tsum_apply (N := (m : ℕ)) (f := gslice)
      (v := fun _ k ↦ (1 / 2 : ℝ) ^ k.val)
      (fun k ↦ ((hf k.val).of_le (by exact_mod_cast (show m < k.val by simpa using
        k.property).le)).comp
        (contDiff_id.prodMk (contDiff_const (c := y))))
      (fun _ _ ↦ hgeom.subtype _)
      (fun j k s hj ↦ (norm_iteratedFDeriv_slice_le
          (lt_of_le_of_lt (by exact_mod_cast hj)
            (by simpa using k.property)).le (hf k.val) y s).trans
        (hsmall k.val j
          (lt_of_le_of_lt (by exact_mod_cast hj) (by simpa using k.property)) (s, y)))
      le_rfl 0
    have hj : iteratedDeriv m (fun s ↦ ∑' k, gslice k s) 0 =
        ∑' k, iteratedDeriv m (gslice k) 0 := by
      simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply, hd]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm
        |>.toContinuousLinearEquiv.map_tsum
    change iteratedDeriv m (fun s ↦ ∑' k, gslice k s) 0 = 0; rw [hj]
    have hzero : ∀ k : {k : ℕ // k ∉ Finset.range (m + 1)}, iteratedDeriv m (gslice k) 0 = 0 :=
      fun k ↦ by
        have hkm : m < k.val := by simpa using k.property
        rw [(hnear k.val y).iteratedDeriv_eq m, iteratedDeriv_mul_const_field,
          iteratedDeriv_fun_pow_zero]; simp [hkm.ne]
    simp [hzero]
  rw [htail_zero, add_zero,
    show (fun s ↦ ∑ k ∈ Finset.range (m + 1), f k (s, y)) =
      ∑ k ∈ Finset.range (m + 1), fun s ↦ f k (s, y) from by ext s; simp,
    iteratedDeriv_sum fun k _ ↦ hf_at k]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      iteratedDeriv m (fun s ↦ f k (s, y)) 0 = if k = m then (m ! : ℝ) * a m y else 0 :=
    fun k _ ↦ by
      rw [(hnear k y).iteratedDeriv_eq m, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm, Ne.symm hkm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp

private lemma iteratedDeriv_odd_eq_zero_of_even {u : ℝ → ℝ}
    (heven : (fun t ↦ u (-t)) =ᶠ[𝓝 (0 : ℝ)] u) (k : ℕ) :
    iteratedDeriv (2 * k + 1) u 0 = 0 := by
  have hneg : iteratedDeriv (2 * k + 1) (fun t ↦ u (-t)) 0 =
      (-1 : ℝ) ^ (2 * k + 1) * iteratedDeriv (2 * k + 1) u 0 := by
    simpa [neg_zero, smul_eq_mul] using iteratedDeriv_comp_neg (2 * k + 1) u 0
  rw [heven.iteratedDeriv_eq (2 * k + 1),
    show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul]] at hneg
  linarith

private lemma iteratedDeriv_comp_sq_zero {k : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ((3 * k + 1 : ℕ)) u) :
    iteratedDeriv (2 * k) (fun t ↦ u (t ^ 2)) 0 =
      ((2 * k)! : ℝ) / (k ! : ℝ) * iteratedDeriv k u 0 := by
  have htay := (hu.of_le (by exact_mod_cast (show k + 1 ≤ 3 * k + 1 by omega)))
    |>.eq_sum_add_taylorRemainderFactor_apply (n := k) 0
  let q : ℝ → ℝ := fun s ↦ TauCeti.taylorRemainderFactor k u 0 s (fun _ ↦ 1)
  have hq : ContDiff ℝ ((2 * k : ℕ)) q := by
    have hu_rem : ContDiff ℝ ((((2 * k : ℕ) : ℕ∞) + (k + 1) : ℕ∞)) u := by
      have heq : ((((2 * k : ℕ) : ℕ∞) + ((k + 1 : ℕ) : ℕ∞) : ℕ∞) : WithTop ℕ∞) =
          (((3 * k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
        rw [← Nat.cast_add]; exact congrArg (fun n : ℕ ↦ ((n : ℕ∞) : WithTop ℕ∞)) (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using heq ▸ hu
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) ↦ ℝ) ℝ fun _ ↦ 1).contDiff.comp
      (hu_rem.contDiff_taylorRemainderFactor 0)
  have hu_eq : ∀ s : ℝ, u s =
      (∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ * iteratedDeriv j u 0 * s ^ j) +
        s ^ (k + 1) * q s := fun s ↦ by
    have h1 := htay s; simp only [sub_zero, smul_eq_mul] at h1; rw [h1]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]; ring
    · rw [show (fun _ : Fin (k + 1) ↦ s) = fun _ : Fin (k + 1) ↦ s • (1 : ℝ) by ext _; simp,
        ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
  let P : ℝ → ℝ := fun t ↦
    ∑ j ∈ Finset.range (k + 1), (j ! : ℝ)⁻¹ * iteratedDeriv j u 0 * t ^ (2 * j)
  let R : ℝ → ℝ := fun t ↦ t ^ (2 * (k + 1)) * q (t ^ 2)
  have hP : ContDiff ℝ ((2 * k : ℕ)) P :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow (2 * j))
  have hR : ContDiff ℝ ((2 * k : ℕ)) R :=
    (contDiff_id.pow (2 * (k + 1))).mul (hq.comp (contDiff_id.pow 2))
  have hR0 : iteratedDeriv (2 * k) R 0 = 0 := by
    simpa [R, smul_eq_mul] using iteratedDeriv_pow_smul_zero
      (hq.comp (contDiff_id.pow 2)) (show 2 * k < 2 * (k + 1) by omega)
  rw [show (fun t : ℝ ↦ u (t ^ 2)) = P + R by
        ext t; simp only [Pi.add_apply, P, R, hu_eq (t ^ 2), ← pow_mul, mul_comm 2],
    iteratedDeriv_add hP.contDiffAt hR.contDiffAt, hR0, add_zero,
    show P = ∑ j ∈ Finset.range (k + 1),
        fun t : ℝ ↦ (j ! : ℝ)⁻¹ * iteratedDeriv j u 0 * t ^ (2 * j) by ext t; simp [P]]
  rw [iteratedDeriv_sum]
  · have hterm : ∀ j ∈ Finset.range (k + 1),
        iteratedDeriv (2 * k) (fun t : ℝ ↦ (j ! : ℝ)⁻¹ * iteratedDeriv j u 0 * t ^ (2 * j)) 0 =
          if j = k then ((2 * k)! : ℝ) / (k ! : ℝ) * iteratedDeriv k u 0 else 0 := fun j _ ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases hjk : j = k
      · subst hjk; simp [div_eq_mul_inv]; ring
      · simp [hjk, show 2 * k ≠ 2 * j by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  · intro j _
    exact (contDiff_const.mul (contDiff_id.pow (2 * j)) : ContDiff ℝ ((2 * k : ℕ)) _).contDiffAt

omit [NormedSpace ℝ E] in
private lemma eventuallyEq_slice_of_eventuallyEq_prod {f g : ℝ × E → ℝ}
    (h : f =ᶠ[𝓝 (0, 0)] g) :
    ∀ᶠ y in 𝓝 (0 : E), (fun t ↦ f (t, y)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ g (t, y) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hV] with y hy; filter_upwards [hU] with t ht; exact hUV ⟨ht, hy⟩

omit [NormedSpace ℝ E] in
private lemma tendsto_neg_fst_zero :
    Tendsto (fun p : ℝ × E ↦ (-p.1, p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
  simpa using (continuous_fst.neg.prodMk continuous_snd).continuousAt
    (x := ((0 : ℝ), (0 : E))) |>.tendsto

/-- **1D Parametric $C^\infty$ Whitney Even-Function Theorem.**
Let `E` be a finite-dimensional real normed space and `g : ℝ × E → ℝ` be smooth at `(0, 0)` and
even in its first variable on a neighborhood of `(0, 0)`. Then there exists a function
`h : ℝ × E → ℝ` smooth at `(0, 0)` such that `g (t, y) = h (t ^ 2, y)` on a neighborhood of
`(0, 0)`. -/
theorem exists_contDiffAt_comp_sq_of_even [FiniteDimensional ℝ E]
    {g : ℝ × E → ℝ} (hg : ContDiffAt ℝ ∞ g (0, 0))
    (heven : ∀ᶠ p : ℝ × E in 𝓝 (0, 0), g (-p.1, p.2) = g p) :
    ∃ h : ℝ × E → ℝ, ContDiffAt ℝ ∞ h (0, 0) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0, 0), g p = h (p.1 ^ 2, p.2) := by
  have hg_nat : ∀ n : ℕ, ContDiffAt ℝ n g (0, 0) := contDiffAt_infty.mp hg
  have hex_G : ∀ n : ℕ, ∃ G : ℝ × E → ℝ, ContDiff ℝ (n : ℕ) G ∧ HasCompactSupport G ∧
      (∀ t y, G (-t, y) = G (t, y)) ∧ G =ᶠ[𝓝 (0, 0)] g := fun n ↦ by
    obtain ⟨G₀, hG₀, hG₀supp, hG₀eq⟩ :=
      (hg_nat n).exists_contDiff_eventuallyEq_of_finiteDimensional n
    let G : ℝ × E → ℝ := fun p ↦ (2 : ℝ)⁻¹ • (G₀ p + G₀ (-p.1, p.2))
    refine ⟨G, (hG₀.add (hG₀.comp (contDiff_fst.neg.prodMk contDiff_snd))).const_smul _,
      (hG₀supp.add (hG₀supp.comp_homeomorph
        ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl E)))).comp_left
        (g := fun x : ℝ ↦ (2 : ℝ)⁻¹ • x) (smul_zero _),
      fun t y ↦ by simp only [G, neg_neg, add_comm], ?_⟩
    filter_upwards [hG₀eq, tendsto_neg_fst_zero.eventually hG₀eq, heven] with p hp1 hp2 hpe
    change (2 : ℝ)⁻¹ • (G₀ p + G₀ (-p.1, p.2)) = g p; rw [hp1, hp2, hpe, smul_eq_mul]; ring
  choose G hG hGsupp hGeven hGeq using hex_G
  let a : ℕ → E → ℝ := fun k y ↦
    ((2 * k)! : ℝ)⁻¹ * iteratedDeriv (2 * k) (fun t ↦ G (3 * k) (t, y)) 0
  have ha_iter : ∀ (N k : ℕ), 2 * k ≤ N → ContDiff ℝ ((N - 2 * k : ℕ))
      (fun y : E ↦ ((2 * k)! : ℝ)⁻¹ * iteratedDeriv (2 * k) (fun t ↦ G N (t, y)) 0) :=
    fun N k h2k ↦ by
      have hiter : (fun y : E ↦ iteratedDeriv (2 * k) (fun t ↦ G N (t, y)) 0) =
          fun y : E ↦ iteratedFDeriv ℝ (2 * k) (G N) (0, y) (fun _ ↦ (1, 0)) := funext fun y ↦ by
        let shift : ℝ × E → ℝ := fun p ↦ G N ((0, y) + p)
        have hshift_cd : ContDiff ℝ (N : ℕ) shift := (hG N).comp (contDiff_const.add contDiff_id)
        rw [show (fun t ↦ G N (t, y)) = shift ∘ ContinuousLinearMap.inl ℝ ℝ E by
              ext t; simp [shift],
          iteratedDeriv_eq_iteratedFDeriv,
          (ContinuousLinearMap.inl ℝ ℝ E).iteratedFDeriv_comp_right hshift_cd 0
            (by exact_mod_cast h2k)]
        change (iteratedFDeriv ℝ (2 * k) shift (0, 0)) (fun _ ↦ (1, 0)) = _
        rw [show iteratedFDeriv ℝ (2 * k) shift (0, 0) = iteratedFDeriv ℝ (2 * k) (G N) (0, y) by
          simpa [shift] using iteratedFDeriv_comp_add_left (2 * k) ((0 : ℝ), y) ((0 : ℝ), (0 : E))]
      exact contDiff_const.mul (hiter ▸
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * k) ↦ ℝ × E) ℝ
          fun _ ↦ (1, 0)).contDiff.comp
          (((hG N).iteratedFDeriv_right (by norm_cast; omega)).comp
            (contDiff_const.prodMk contDiff_id)))
  have ha : ∀ k, ContDiff ℝ (k : ℕ) (a k) := fun k ↦ by
    simpa [show 3 * k - 2 * k = k by omega] using ha_iter (3 * k) k (by omega)
  have hasupp : ∀ k, HasCompactSupport (a k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact ((hGsupp (3 * k)).image continuous_snd)
      fun y hy ↦ by
      by_contra hny
      have hzero : (fun t ↦ G (3 * k) (t, y)) = 0 := funext fun t ↦ by
        by_contra hne; exact hny ⟨(t, y), subset_tsupport (G (3 * k)) hne, rfl⟩
      simp [a, hzero] at hy
  have ha_inf : ∀ k, ContDiffAt ℝ ∞ (a k) 0 := fun k ↦ contDiffAt_infty.mpr fun m ↦ by
    have hev : a k =ᶠ[𝓝 (0 : E)]
        fun y ↦ ((2 * k)! : ℝ)⁻¹ * iteratedDeriv (2 * k) (fun t ↦ G (2 * k + m) (t, y)) 0 := by
      filter_upwards [eventuallyEq_slice_of_eventuallyEq_prod
        ((hGeq (3 * k)).trans (hGeq (2 * k + m)).symm)] with y hy
      simp only [a, hy.iteratedDeriv_eq (2 * k)]
    have hcd := ha_iter (2 * k + m) k (by omega)
    rw [show 2 * k + m - 2 * k = m by omega] at hcd
    exact hcd.contDiffAt.congr_of_eventuallyEq hev
  obtain ⟨h₀, hh₀, hh₀_deriv⟩ := exists_param_borel ha hasupp ha_inf
  let r : ℝ × E → ℝ := fun p ↦ g p - h₀ (p.1 ^ 2, p.2)
  let h : ℝ × E → ℝ := fun p ↦ h₀ p + sqrtLift r p
  have hh₁ : ContDiffAt ℝ ∞ (sqrtLift r) (0, 0) := contDiffAt_infty.mpr fun m ↦ by
    let N : ℕ := flatOrder m
    have hh₀_sq : ContDiffAt ℝ (N : ℕ) (fun p : ℝ × E ↦ h₀ (p.1 ^ 2, p.2)) (0, 0) :=
      (by simpa using hh₀.of_le (by simp) :
        ContDiffAt ℝ (N : ℕ) h₀ (((0 : ℝ), (0 : E)).1 ^ 2, ((0 : ℝ), (0 : E)).2)).comp
        (0, 0) ((contDiff_fst.pow 2).prodMk contDiff_snd).contDiffAt
    obtain ⟨R₀, hR₀, -, hR₀eq⟩ :=
      ((hg_nat N).sub hh₀_sq).exists_contDiff_eventuallyEq_of_finiteDimensional N
    have hR₀_flat_near : ∀ᶠ y in 𝓝 (0 : E), ∀ j < N,
        iteratedDeriv j (fun t ↦ R₀ (t, y)) 0 = 0 := by
      obtain ⟨H₀, hH₀, -, hH₀eq⟩ :=
        ((contDiffAt_infty.mp hh₀) (3 * N + 1)).exists_contDiff_eventuallyEq_of_finiteDimensional
          (3 * N + 1)
      have hR₀_eq_GH : R₀ =ᶠ[𝓝 (0, 0)] fun p ↦ G (3 * N) p - H₀ (p.1 ^ 2, p.2) := by
        have hsq_t : Tendsto (fun p : ℝ × E ↦ (p.1 ^ 2, p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
          simpa using ((continuous_fst.pow 2).prodMk continuous_snd).continuousAt
            (x := ((0 : ℝ), (0 : E))) |>.tendsto
        filter_upwards [hR₀eq, hGeq (3 * N), hsq_t.eventually hH₀eq] with p hp1 hp2 hp3
        simp only [hp1, hp2, hp3]
      have hall_a : ∀ᶠ y in 𝓝 (0 : E), ∀ k ∈ Finset.range N,
          a k y = ((2 * k)! : ℝ)⁻¹ * iteratedDeriv (2 * k) (fun t ↦ G (3 * N) (t, y)) 0 :=
        (Filter.eventually_all_finset _).mpr fun k _ ↦ by
          filter_upwards [eventuallyEq_slice_of_eventuallyEq_prod
            ((hGeq (3 * k)).trans (hGeq (3 * N)).symm)] with y hy
          simp only [a, hy.iteratedDeriv_eq (2 * k)]
      filter_upwards [eventuallyEq_slice_of_eventuallyEq_prod hR₀_eq_GH,
        eventuallyEq_slice_of_eventuallyEq_prod hH₀eq, hall_a] with y hyR hyH hya j hj
      rw [hyR.iteratedDeriv_eq j]
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hG_sl : ContDiff ℝ ((2 * k : ℕ)) (fun t ↦ G (3 * N) (t, y)) :=
          ((hG (3 * N)).of_le (by exact_mod_cast (show 2 * k ≤ 3 * N by omega))).comp
            (contDiff_id.prodMk (contDiff_const (c := y)))
        have hH_sl : ContDiff ℝ ((2 * k : ℕ)) (fun t ↦ H₀ (t ^ 2, y)) :=
          (hH₀.of_le (by exact_mod_cast (show 2 * k ≤ 3 * N + 1 by omega))).comp
            ((contDiff_id.pow 2).prodMk (contDiff_const (c := y)))
        have hsub : iteratedDeriv (2 * k) (fun t ↦ G (3 * N) (t, y) - H₀ (t ^ 2, y)) 0 =
            iteratedDeriv (2 * k) (fun t ↦ G (3 * N) (t, y)) 0 -
              iteratedDeriv (2 * k) (fun t ↦ H₀ (t ^ 2, y)) 0 :=
          iteratedDeriv_sub hG_sl.contDiffAt hH_sl.contDiffAt
        have hH_sl2 : ContDiff ℝ ((3 * k + 1 : ℕ)) (fun t ↦ H₀ (t, y)) :=
          (hH₀.of_le (by exact_mod_cast (show 3 * k + 1 ≤ 3 * N + 1 by omega))).comp
            (contDiff_id.prodMk (contDiff_const (c := y)))
        rw [← two_mul, hsub, iteratedDeriv_comp_sq_zero hH_sl2,
          hyH.iteratedDeriv_eq k, hh₀_deriv k y, hya k (Finset.mem_range.mpr (by omega))]
        have : ((k ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have : (((2 * k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
        field_simp; ring
      · exact iteratedDeriv_odd_eq_zero_of_even
          (Eventually.of_forall fun t ↦ by simp [hGeven (3 * N) t y]) k
    obtain ⟨V, hV_sub, hV_open, h0V⟩ := mem_nhds_iff.mp hR₀_flat_near
    obtain ⟨η, hη_cd, -, hη_supp, -, hη_one⟩ :=
      (contDiffOn_const (c := (1 : ℝ)) (s := V)).exists_contDiff_eventuallyEq_on_isCompact
        isCompact_singleton hV_open (Set.singleton_subset_iff.mpr h0V)
    let R : ℝ × E → ℝ := fun p ↦ η p.2 * R₀ p
    have hR_flat : IsFlatUpTo N R := ⟨(hη_cd.comp contDiff_snd).mul hR₀, fun j hj y ↦ by
      by_cases hyV : y ∈ V
      · simp only [R, iteratedDeriv_const_mul_field, hV_sub hyV j hj, mul_zero]
      · have hη0 : η y = 0 := by by_contra hne; exact hyV (hη_supp (subset_tsupport η hne))
        simp [R, hη0]⟩
    have hsqrt_eq : sqrtLift r =ᶠ[𝓝 (0, 0)] sqrtLift R := by
      have hsq_t : Tendsto (fun p : ℝ × E ↦ (Real.sqrt p.1, p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
        simpa using ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd).continuousAt
          (x := ((0 : ℝ), (0 : E))) |>.tendsto
      filter_upwards [hsq_t.eventually hR₀eq,
        (continuous_snd.continuousAt (x := ((0 : ℝ), (0 : E)))).tendsto.eventually
          (hη_one 0 (Set.mem_singleton 0))] with p hpR hpη
      by_cases hp1 : 0 < p.1 <;> simp only [sqrtLift, hp1, ↓reduceIte, R, hpη, one_mul, hpR, r]
    exact (contDiff_sqrtLift m hR_flat).contDiffAt.congr_of_eventuallyEq hsqrt_eq
  refine ⟨h, hh₀.add hh₁, ?_⟩
  have h0_eq : ∀ᶠ y in 𝓝 (0 : E), h₀ (0, y) = g (0, y) := by
    filter_upwards [eventuallyEq_slice_of_eventuallyEq_prod (hGeq 0)] with y hy
    have h0 := hh₀_deriv 0 y
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, a, mul_zero,
      inv_one] at h0
    rw [h0]; exact hy.self_of_nhds
  filter_upwards [heven, continuous_snd.continuousAt.tendsto.eventually h0_eq] with p hpeven hp0
  by_cases hp1 : p.1 = 0
  · simp only [h, hp1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sqrtLift,
      lt_self_iff_false, ↓reduceIte, add_zero]
    rw [(Prod.ext hp1 rfl : p = (0, p.2))]; exact hp0.symm
  · simp only [h, sqrtLift, sq_pos_of_ne_zero hp1, ↓reduceIte, Real.sqrt_sq_eq_abs, r]
    rcases le_or_gt 0 p.1 with h1 | h1
    · rw [abs_of_nonneg h1]; ring
    · rw [abs_of_neg h1, hpeven, neg_sq]; ring

private lemma contDiffAt_div_fst [FiniteDimensional ℝ E] {g : ℝ × E → ℝ}
    (hg : ContDiffAt ℝ ∞ g (0, 0)) (hg0 : ∀ᶠ y in 𝓝 (0 : E), g (0, y) = 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ if p.1 = 0 then partialT g (0, p.2) else g p / p.1) (0, 0) :=
  contDiffAt_infty.mpr fun m ↦ by
    obtain ⟨G, hG, -, hGeq⟩ :=
      ((contDiffAt_infty.mp hg) (m + 1)).exists_contDiff_eventuallyEq_of_finiteDimensional (m + 1)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hGeq
    have hG0 : ∀ᶠ y in 𝓝 (0 : E), G (0, y) = 0 := by
      filter_upwards [hV, hg0] with y hy hy0; rw [hUV ⟨mem_of_mem_nhds hU, hy⟩, hy0]
    have h0_t : Tendsto (fun p : ℝ × E ↦ ((0 : ℝ), p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa using (continuous_const.prodMk continuous_snd).continuousAt
        (x := ((0 : ℝ), (0 : E))) |>.tendsto
    refine (contDiff_divT hG).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hGeq, h0_t.eventually (hGeq.fderiv (𝕜 := ℝ)),
      continuous_snd.continuousAt.tendsto.eventually hG0] with p hp hpfd hpG0
    by_cases hp1 : p.1 = 0
    · rw [(Prod.ext hp1 rfl : p = (0, p.2))]
      simp only [↓reduceIte, show divT G (0, p.2) = partialT G (0, p.2) by
        simp [divT, segmentAverage_zero], partialT, hpfd]
    · have hmul : p.1 * divT G p = G p := smul_divT_eq (by omega) hG hpG0
      simp only [hp1, ↓reduceIte, ← hp, ← hmul, mul_div_cancel_left₀ _ hp1]

/-- **Even/Odd Smooth Decomposition.**
Every function `g : ℝ × E → ℝ` smooth at `(0, 0)` on a product with a finite-dimensional real
normed space `E` admits smooth germs `α, β : ℝ × E → ℝ` at `(0, 0)` such that
`g (t, y) = α (t ^ 2, y) + t * β (t ^ 2, y)` near `(0, 0)`. -/
theorem exists_contDiffAt_even_odd_decomp [FiniteDimensional ℝ E]
    {g : ℝ × E → ℝ} (hg : ContDiffAt ℝ ∞ g (0, 0)) :
    ∃ α β : ℝ × E → ℝ, ContDiffAt ℝ ∞ α (0, 0) ∧ ContDiffAt ℝ ∞ β (0, 0) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0, 0), g p = α (p.1 ^ 2, p.2) + p.1 * β (p.1 ^ 2, p.2) := by
  have hneg : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ g (-p.1, p.2)) (0, 0) :=
    (by simpa using hg : ContDiffAt ℝ ∞ g (-((0 : ℝ), (0 : E)).1, ((0 : ℝ), (0 : E)).2)).comp
      (0, 0) (contDiff_fst.neg.prodMk contDiff_snd).contDiffAt
  let ge : ℝ × E → ℝ := fun p ↦ (g p + g (-p.1, p.2)) / 2
  let go : ℝ × E → ℝ := fun p ↦ (g p - g (-p.1, p.2)) / 2
  obtain ⟨α, hα, hαeq⟩ := exists_contDiffAt_comp_sq_of_even ((hg.add hneg).div_const 2)
    (Eventually.of_forall fun p ↦ by simp only [neg_neg, add_comm])
  let q : ℝ × E → ℝ := fun p ↦ if p.1 = 0 then partialT go (0, p.2) else go p / p.1
  have hq_cd : ContDiffAt ℝ ∞ q (0, 0) :=
    contDiffAt_div_fst ((hg.sub hneg).div_const 2) (Eventually.of_forall fun _ ↦ by simp [go])
  obtain ⟨β, hβ, hβeq⟩ := exists_contDiffAt_comp_sq_of_even hq_cd (Eventually.of_forall fun p ↦ by
    by_cases hp1 : p.1 = 0
    · simp [q, hp1]
    · simp only [q, hp1, neg_ne_zero.mpr hp1, ↓reduceIte,
        show go (-p.1, p.2) = -go p by simp [go]; ring, neg_div_neg_eq])
  refine ⟨α, β, hα, hβ, ?_⟩
  filter_upwards [hαeq, hβeq] with p hpα hpβ
  rw [show g p = ge p + go p by simp only [ge, go]; ring]
  dsimp only [ge, go]; rw [hpα, ← hpβ]
  by_cases hp1 : p.1 = 0
  · rw [(Prod.ext hp1 rfl : p = (0, p.2))]; simp
  · simp [q, hp1, mul_div_cancel₀ _ hp1, go]

end FlatAndBorel

/-! ### 2. 1D Parametric Morse Lemma -/

section ParametricMorse1D

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def prodTriangularEquiv {a : ℝ} (ha : a ≠ 0) (L : E →L[ℝ] ℝ) : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((a • ContinuousLinearMap.fst ℝ ℝ E) + L.comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
      (ContinuousLinearMap.snd ℝ ℝ E))
    (((a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ E - L.comp (ContinuousLinearMap.snd ℝ ℝ E)))).prod
      (ContinuousLinearMap.snd ℝ ℝ E))
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp [mul_inv_cancel_left₀ ha])
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp [inv_mul_cancel_left₀ ha])

/-- **1D Parametric Morse Lemma.**
Let `E` be a finite-dimensional real normed space and `f : ℝ × E → ℝ` be smooth at `(0, 0)` with
`f (0, 0) = 0`, `∂_t f (0, 0) = 0`, and `∂_t² f (0, 0) ≠ 0`. Then there exist a smooth
parameter-dependent coordinate `α : ℝ × E → ℝ` with `α (0, 0) = 0` and `∂_u α (0, 0) ≠ 0`, a
smooth critical-value curve `c : E → ℝ` with `c 0 = 0`, and a sign `σ ∈ {-1, 1}` such that
`f (α (u, y), y) = c y + σ * u ^ 2` near `(0, 0)`. -/
theorem exists_parametric_morse_1d [FiniteDimensional ℝ E]
    {f : ℝ × E → ℝ} (hf : ContDiffAt ℝ ∞ f (0, 0))
    (hf0 : f (0, 0) = 0)
    (hf1 : deriv (fun t ↦ f (t, 0)) 0 = 0)
    (hf2 : deriv (deriv (fun t ↦ f (t, 0))) 0 ≠ 0) :
    ∃ (α : ℝ × E → ℝ) (c : E → ℝ) (σ : ℝ),
      ContDiffAt ℝ ∞ α (0, 0) ∧ α (0, 0) = 0 ∧ deriv (fun u ↦ α (u, 0)) 0 ≠ 0 ∧
      ContDiffAt ℝ ∞ c 0 ∧ c 0 = 0 ∧ σ ∈ ({-1, 1} : Set ℝ) ∧
      ∀ᶠ p : ℝ × E in 𝓝 (0, 0), f (α p, p.2) = c p.2 + σ * p.1 ^ 2 := by
  let F : ℝ × E → ℝ := partialT f
  have hF : ContDiffAt ℝ ∞ F (0, 0) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have ht_l : Tendsto (fun t : ℝ ↦ (t, (0 : E))) (𝓝 0) (𝓝 (0, 0)) := by
    simpa using (continuous_id.prodMk (continuous_const (y := (0 : E)))).continuousAt.tendsto
  have ht_r : Tendsto (fun y : E ↦ ((0 : ℝ), y)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa using (continuous_const.prodMk continuous_id).continuousAt (x := (0 : E)) |>.tendsto
  have hF_slice : ∀ᶠ p : ℝ × E in 𝓝 (0, 0), F p = deriv (fun τ ↦ f (τ, p.2)) p.1 := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with p hp
    exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_prod_left p.1 p.2)).deriv.symm
  let a₂ : ℝ := deriv (deriv (fun t ↦ f (t, 0))) 0
  let L_F : E →L[ℝ] ℝ := (fderiv ℝ F (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let eΦ : (ℝ × E) ≃L[ℝ] (ℝ × E) := prodTriangularEquiv hf2 L_F
  let Φ : ℝ × E → ℝ × E := fun p ↦ (F p, p.2)
  have hΦ : ContDiffAt ℝ ∞ Φ (0, 0) := hF.prodMk contDiffAt_snd
  have hΦ' : HasFDerivAt Φ (eΦ : (ℝ × E) →L[ℝ] (ℝ × E)) (0, 0) := by
    have hFd := (hF.differentiableAt (by simp)).hasFDerivAt
    have hF_eq : fderiv ℝ F (0, 0) =
        a₂ • ContinuousLinearMap.fst ℝ ℝ E + L_F.comp (ContinuousLinearMap.snd ℝ ℝ E) := by
      apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩
      have h10 : fderiv ℝ F (0, 0) (1, 0) = a₂ := by
        rw [← (hFd.comp_hasDerivAt 0 (hasDerivAt_prod_left 0 (0 : E))).deriv]
        have hF_sl0 : (fun t ↦ F (t, 0)) =ᶠ[𝓝 0] fun t ↦ deriv (fun τ ↦ f (τ, 0)) t :=
          ht_l.eventually hF_slice
        exact hF_sl0.deriv_eq
      rw [show (dt, dy) = dt • ((1 : ℝ), (0 : E)) + (0, dy) by ext <;> simp,
        map_add, map_smul, h10]; simp [L_F, smul_eq_mul, mul_comm]
    exact (hF_eq ▸ hFd).prodMk hasFDerivAt_snd
  have hΦ0 : Φ (0, 0) = (0, 0) := Prod.ext (hF_slice.self_of_nhds.trans hf1) rfl
  let Ψ : ℝ × E → ℝ × E := hΦ.localInverse hΦ' (by simp)
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (0, 0) := hΦ0 ▸ hΦ.to_localInverse hΦ' (by simp)
  have hΨ0 : Ψ (0, 0) = (0, 0) := by
    have h1 := hΦ.localInverse_apply_image hΦ' (by simp); rwa [hΦ0] at h1
  have hΦΨ : ∀ᶠ q : ℝ × E in 𝓝 (0, 0), Φ (Ψ q) = q :=
    hΦ0 ▸ (hΦ.hasStrictFDerivAt hΦ' (by simp)).eventually_right_inverse
  let γ : E → ℝ := fun y ↦ (Ψ (0, y)).1
  have hγ_cd : ContDiffAt ℝ ∞ γ 0 :=
    contDiffAt_fst.comp (0 : E) (hΨ_cd.comp (0 : E) (contDiffAt_const.prodMk contDiffAt_id))
  have hγ0 : γ 0 = 0 := congrArg Prod.fst hΨ0
  have hγ_crit : ∀ᶠ y in 𝓝 (0 : E), F (γ y, y) = 0 := by
    filter_upwards [ht_r.eventually hΦΨ] with y hy
    have h1 : F (Ψ (0, y)) = 0 := congrArg Prod.fst hy
    rwa [(Prod.ext rfl (by simpa [Φ] using congrArg Prod.snd hy) : Ψ (0, y) = (γ y, y))] at h1
  let c : E → ℝ := fun y ↦ f (γ y, y)
  have hc_cd : ContDiffAt ℝ ∞ c 0 := ContDiffAt.comp₂ (by simpa [hγ0] using hf) hγ_cd contDiffAt_id
  have hc0 : c 0 = 0 := by simp [c, hγ0, hf0]
  let g : ℝ × E → ℝ := fun p ↦ f (p.1 + γ p.2, p.2) - c p.2
  have hγ_snd : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ γ p.2) (0, 0) :=
    ContDiffAt.comp ((0 : ℝ), (0 : E)) (g := γ) (f := Prod.snd) hγ_cd contDiffAt_snd
  have hg_cd : ContDiffAt ℝ ∞ g (0, 0) :=
    (ContDiffAt.comp₂ (by simpa [hγ0] using hf) (contDiffAt_fst.add hγ_snd) contDiffAt_snd).sub
      (ContDiffAt.comp ((0 : ℝ), (0 : E)) (g := c) (f := Prod.snd) hc_cd contDiffAt_snd)
  have hg0 : ∀ y, g (0, y) = 0 := fun y ↦ by simp [g, c]
  have hg_crit : ∀ᶠ y in 𝓝 (0 : E), partialT g (0, y) = 0 := by
    have ht : Tendsto (fun y : E ↦ (γ y, y)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa [(Prod.ext hγ0 rfl : (γ 0, (0 : E)) = (0, 0))] using
        (hγ_cd.continuousAt.prodMk continuousAt_id).tendsto
    filter_upwards [hγ_crit,
      ht_r.eventually ((hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)),
      ht.eventually ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with y hyF hyg hyf
    dsimp only [partialT]
    rw [((hyg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_prod_left 0 y)).deriv.symm]
    have hpath : HasDerivAt (fun τ : ℝ ↦ (τ + γ y, y)) (1, (0 : E)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const (γ y)).prodMk (hasDerivAt_const (0 : ℝ) y)
    have hf' : HasFDerivAt f (fderiv ℝ f (γ y, y)) ((0 : ℝ) + γ y, y) := by
      simpa using (hyf.differentiableAt (by simp)).hasFDerivAt
    have hg_d : HasDerivAt (fun τ ↦ g (τ, y)) (F (γ y, y)) 0 :=
      (hf'.comp_hasDerivAt 0 hpath).sub_const (c y)
    exact hg_d.deriv.trans hyF
  let q₁ : ℝ × E → ℝ := fun p ↦ if p.1 = 0 then partialT g (0, p.2) else g p / p.1
  have hq₁_cd : ContDiffAt ℝ ∞ q₁ (0, 0) := contDiffAt_div_fst hg_cd (Eventually.of_forall hg0)
  let q : ℝ × E → ℝ := fun p ↦ if p.1 = 0 then partialT q₁ (0, p.2) else q₁ p / p.1
  have hq_cd : ContDiffAt ℝ ∞ q (0, 0) :=
    contDiffAt_div_fst hq₁_cd (hg_crit.mono fun y hy ↦ by simp [q₁, hy])
  have hq_mul : ∀ p : ℝ × E, g p = p.1 ^ 2 * q p := fun p ↦ by
    by_cases h0 : p.1 = 0
    · rw [(Prod.ext h0 rfl : p = (0, p.2))]; simp [hg0]
    · simp only [q, q₁, h0, ↓reduceIte, sq, div_div, mul_div_cancel₀ _ (mul_ne_zero h0 h0)]
  have hq0 : q (0, 0) = (2 : ℝ)⁻¹ * a₂ := by
    have hq_sl : ContDiffAt ℝ ∞ (fun t : ℝ ↦ q (t, 0)) 0 :=
      hq_cd.comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)
    have hd1 : deriv (fun t ↦ f (t, 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ 2 * t * q (t, 0) + t ^ 2 * deriv (fun τ ↦ q (τ, 0)) t := by
      rw [show (fun t ↦ f (t, 0)) = fun t ↦ t ^ 2 * q (t, 0) from
        funext fun t ↦ by simpa [g, hγ0, hc0] using hq_mul (t, 0)]
      filter_upwards [(hq_sl.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with t ht
      have hd := ((hasDerivAt_pow 2 t).fun_mul (ht.differentiableAt (by simp)).hasDerivAt).deriv
      rw [hd]; norm_num
    have hdq_d : DifferentiableAt ℝ (deriv (fun τ ↦ q (τ, 0))) 0 :=
      ((hq_sl.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by simp)
    have hd2 : a₂ = 2 * q (0, 0) := by
      change deriv (deriv (fun t ↦ f (t, 0))) 0 = _; rw [hd1.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t * q (t, 0)) (2 * q (0, 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_mul
          (hq_sl.differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * deriv (fun τ ↦ q (τ, 0)) t) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_mul hdq_d.hasDerivAt
      simpa using (h1.fun_add h2).deriv
    rw [hd2]; ring
  have hq0_ne : q (0, 0) ≠ 0 := by rw [hq0]; exact mul_ne_zero (by norm_num) hf2
  let σ : ℝ := if 0 < q (0, 0) then 1 else -1
  have hσ_mem : σ ∈ ({-1, 1} : Set ℝ) := by by_cases h : 0 < q (0, 0) <;> simp [σ, h]
  have hσ_sq : σ * σ = 1 := by by_cases h : 0 < q (0, 0) <;> simp [σ, h]
  have hσq_pos : 0 < σ * q (0, 0) := by
    rcases lt_or_gt_of_ne hq0_ne with h | h
    · simp [σ, not_lt.mpr h.le]; linarith
    · simp [σ, h]
  let ρ : ℝ × E → ℝ := fun p ↦ Real.sqrt (σ * q p)
  have hρ_cd : ContDiffAt ℝ ∞ ρ (0, 0) :=
    (Real.contDiffAt_sqrt hσq_pos.ne').comp (0, 0) (contDiffAt_const.mul hq_cd)
  have hρ0_pos : 0 < ρ (0, 0) := Real.sqrt_pos.mpr hσq_pos
  let Θ : ℝ × E → ℝ × E := fun p ↦ (p.1 * ρ p, p.2)
  have hΘ_cd : ContDiffAt ℝ ∞ Θ (0, 0) := (contDiffAt_fst.mul hρ_cd).prodMk contDiffAt_snd
  let eΘ : (ℝ × E) ≃L[ℝ] (ℝ × E) := prodTriangularEquiv hρ0_pos.ne' 0
  have hΘ' : HasFDerivAt Θ (eΘ : (ℝ × E) →L[ℝ] (ℝ × E)) (0, 0) := by
    have hmul := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := ((0 : ℝ), (0 : E)))).mul
      (hρ_cd.differentiableAt (by simp)).hasFDerivAt
    rw [zero_smul, zero_add] at hmul
    convert hmul.prodMk hasFDerivAt_snd using 1
    apply ContinuousLinearMap.ext; rintro ⟨dt, dy⟩; simp [eΘ, prodTriangularEquiv]
  have hΘ0 : Θ (0, 0) = (0, 0) := by simp [Θ]
  let Ξ : ℝ × E → ℝ × E := hΘ_cd.localInverse hΘ' (by simp)
  have hΞ_cd : ContDiffAt ℝ ∞ Ξ (0, 0) := hΘ0 ▸ hΘ_cd.to_localInverse hΘ' (by simp)
  have hΞ0 : Ξ (0, 0) = (0, 0) := by
    have h1 := hΘ_cd.localInverse_apply_image hΘ' (by simp); rwa [hΘ0] at h1
  have hΘΞ : ∀ᶠ p : ℝ × E in 𝓝 (0, 0), Θ (Ξ p) = p :=
    hΘ0 ▸ (hΘ_cd.hasStrictFDerivAt hΘ' (by simp)).eventually_right_inverse
  have hΞ' : HasFDerivAt Ξ (eΘ.symm : (ℝ × E) →L[ℝ] (ℝ × E)) (0, 0) :=
    hΘ0 ▸ (hΘ_cd.hasStrictFDerivAt hΘ' (by simp)).to_localInverse.hasFDerivAt
  let α : ℝ × E → ℝ := fun p ↦ (Ξ p).1 + γ p.2
  have hα_deriv : deriv (fun u ↦ α (u, 0)) 0 ≠ 0 := by
    rw [show (fun u ↦ α (u, 0)) = fun u ↦ (Ξ (u, 0)).1 from funext fun u ↦ by simp [α, hγ0]]
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := Ξ (0, 0))).comp (0, 0) hΞ')
      |>.comp_hasDerivAt 0 (hasDerivAt_prod_left 0 (0 : E))
    rw [show deriv (fun u ↦ (Ξ (u, 0)).1) 0 = (ρ (0, 0))⁻¹ from
      hd.deriv.trans (by simp [eΘ, prodTriangularEquiv])]
    exact inv_ne_zero hρ0_pos.ne'
  refine ⟨α, c, σ, (contDiffAt_fst.comp ((0 : ℝ), (0 : E)) hΞ_cd).add hγ_snd,
    by simp [α, hΞ0, hγ0], hα_deriv, hc_cd, hc0, hσ_mem, ?_⟩
  have hΞ_pos : ∀ᶠ p : ℝ × E in 𝓝 (0, 0), 0 < σ * q (Ξ p) :=
    (continuousAt_const.mul ((hq_cd.continuousAt).comp_of_eq hΞ_cd.continuousAt hΞ0)).eventually
      (Ioi_mem_nhds (by change 0 < σ * q (Ξ (0, 0)); rw [hΞ0]; exact hσq_pos))
  filter_upwards [hΘΞ, hΞ_pos] with p hpΘΞ hppos
  have hΞ2 : (Ξ p).2 = p.2 := by simpa [Θ] using congrArg Prod.snd hpΘΞ
  have hΞ1 : (Ξ p).1 * ρ (Ξ p) = p.1 := by simpa [Θ] using congrArg Prod.fst hpΘΞ
  have hfg : f (α p, p.2) = c p.2 + g (Ξ p) := by
    rw [(Prod.ext (by simp [α, hΞ2]) hΞ2.symm : (α p, p.2) = ((Ξ p).1 + γ (Ξ p).2, (Ξ p).2)),
      show c p.2 = c (Ξ p).2 by rw [hΞ2]]; simp only [g]; ring
  rw [hfg, hq_mul, show p.1 ^ 2 = (Ξ p).1 ^ 2 * (σ * q (Ξ p)) by
    rw [← hΞ1, mul_pow, Real.sq_sqrt hppos.le]]
  calc c p.2 + (Ξ p).1 ^ 2 * q (Ξ p)
      = c p.2 + (σ * σ) * ((Ξ p).1 ^ 2 * q (Ξ p)) := by rw [hσ_sq, one_mul]
    _ = c p.2 + σ * ((Ξ p).1 ^ 2 * (σ * q (Ξ p))) := by ring

end ParametricMorse1D

section Witnesses

/-- Sharpness witness for `exists_contDiffAt_comp_sq_of_even`: on `ℝ × ℝ`, the smooth non-even
projection `(t, y) ↦ t` does not factor locally as `h (t ^ 2, y)` for any `h : ℝ × ℝ → ℝ`. -/
theorem not_exists_comp_sq_of_fst :
    ¬ ∃ h : ℝ × ℝ → ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), p.1 = h (p.1 ^ 2, p.2) := by
  rintro ⟨h, heq⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp heq
  have ht : 0 < r / 2 := half_pos hr
  have hpos : dist (r / 2, (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) < r := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht, dist_self, max_eq_left ht.le]
    linarith
  have hneg : dist (-(r / 2), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) < r := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht, dist_self, max_eq_left ht.le]
    linarith
  have h1 : r / 2 = h ((r / 2) ^ 2, 0) := hball hpos
  have h2 : -(r / 2) = h ((-(r / 2)) ^ 2, 0) := hball hneg
  rw [neg_sq] at h2
  linarith

/-- Positive witness for `exists_parametric_morse_1d` on `ℝ × ℝ`: the quadratic family
`f (t, y) = t ^ 2 + t * y` satisfies the Morse hypotheses at `(0, 0)` and therefore admits a local
parametric Morse normal form. -/
theorem exists_parametric_morse_1d_quadratic :
    ∃ (α : ℝ × ℝ → ℝ) (c : ℝ → ℝ) (σ : ℝ),
      ContDiffAt ℝ ∞ α (0, 0) ∧ α (0, 0) = 0 ∧ deriv (fun u ↦ α (u, 0)) 0 ≠ 0 ∧
      ContDiffAt ℝ ∞ c 0 ∧ c 0 = 0 ∧ σ ∈ ({-1, 1} : Set ℝ) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), α p ^ 2 + α p * p.2 = c p.2 + σ * p.1 ^ 2 := by
  have hf : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.1 * p.2) (0, 0) :=
    ((contDiff_fst.pow 2).add (contDiff_fst.mul contDiff_snd)).contDiffAt
  have hslice : (fun t : ℝ ↦ t ^ 2 + t * (0 : ℝ)) = fun t ↦ t ^ 2 := funext fun t ↦ by ring
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2 + t * (0 : ℝ)) 0 = 0 := by
    rw [hslice]; simp [(hasDerivAt_pow 2 (0 : ℝ)).deriv]
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 2 + t * (0 : ℝ))) 0 ≠ 0 := by
    rw [hslice, show deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t from
      funext fun t ↦ by simp [(hasDerivAt_pow 2 t).deriv]]
    rw [(by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2 :
      HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0).deriv]
    norm_num
  exact exists_parametric_morse_1d hf (by norm_num) hd1 hd2

/-- Sharpness witness for `exists_parametric_morse_1d`: the degenerate cubic `f (t, y) = t ^ 3` on
`ℝ × ℝ` satisfies `f (0, 0) = 0` and `∂_t f (0, 0) = 0`, yet admits no smooth parametric Morse
normal form at `(0, 0)` because `∂_t² f (0, 0) = 0`. -/
theorem not_exists_parametric_morse_1d_cubic :
    ¬ ∃ (α : ℝ × ℝ → ℝ) (c : ℝ → ℝ) (σ : ℝ),
        ContDiffAt ℝ ∞ α (0, 0) ∧ α (0, 0) = 0 ∧ c 0 = 0 ∧ σ ∈ ({-1, 1} : Set ℝ) ∧
        ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), α p ^ 3 = c p.2 + σ * p.1 ^ 2 := by
  rintro ⟨α, c, σ, hα, hα0, hc0, hσ, heq⟩
  let g : ℝ → ℝ := fun u ↦ α (u, 0)
  have hg : ContDiffAt ℝ ∞ g 0 :=
    ContDiffAt.comp (0 : ℝ) (g := α) (f := fun u : ℝ ↦ (u, (0 : ℝ))) hα
      (contDiffAt_id.prodMk contDiffAt_const)
  have ht : Tendsto (fun u : ℝ ↦ (u, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) := by
    simpa using (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousAt.tendsto
  have hslice : (fun u : ℝ ↦ g u ^ 3) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ σ * u ^ 2 :=
    (ht.eventually heq).mono fun u hu ↦ by simpa [g, hc0] using hu
  have hd1_l : deriv (fun u ↦ g u ^ 3) =ᶠ[𝓝 (0 : ℝ)] fun u ↦ 3 * g u ^ 2 * deriv g u := by
    filter_upwards [(hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with u hu
    have hdu := (hu.differentiableAt (by simp)).hasDerivAt
    have h := (hdu.pow 3).deriv
    change deriv (fun u ↦ g u ^ 3) u = _ at h
    rw [h]; ring
  have hdg : DifferentiableAt ℝ (deriv g) 0 :=
    ((hg.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by simp)
  have hd2_l : deriv (deriv (fun u ↦ g u ^ 3)) 0 = 0 := by
    rw [hd1_l.deriv_eq]
    have hsq : HasDerivAt (fun u ↦ 3 * g u ^ 2) 0 0 := by
      have h := (((hg.differentiableAt (by simp)).hasDerivAt.pow 2).const_mul 3)
      simpa [g, hα0] using h
    simpa [g, hα0] using (hsq.fun_mul hdg.hasDerivAt).deriv
  have hd2_r : deriv (deriv (fun u : ℝ ↦ σ * u ^ 2)) 0 = 2 * σ := by
    rw [show deriv (fun u : ℝ ↦ σ * u ^ 2) = fun u ↦ (2 * σ) * u from
      funext fun u ↦ by
        rw [((hasDerivAt_pow 2 u).const_mul σ).deriv]; ring]
    simp
  have h2eq : deriv (deriv (fun u ↦ g u ^ 3)) 0 = deriv (deriv (fun u ↦ σ * u ^ 2)) 0 :=
    (hslice.deriv).deriv_eq
  rw [hd2_l, hd2_r] at h2eq
  rcases hσ with rfl | rfl <;> norm_num at h2eq

end Witnesses

end
