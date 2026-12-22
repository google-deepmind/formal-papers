module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Caputo Fractional Delay Derivatives and Volterra Integral Equivalence

Develops the Banach-space foundational framework for Caputo fractional delay differential
equations of order $\alpha \in (0, 1]$ with finite delay $r \ge 0$,
$$({}^C D_{0^+}^\alpha x)(t) = F(t, x), \qquad t > 0,
\qquad x(t) = \varphi(t), \quad t \in [-r, 0],$$
via the Riemann–Liouville regularized Caputo derivative
$({}^C D_{a^+}^\alpha x)(t) = \frac{\mathrm{d}}{\mathrm{d}t}(I_{a^+}^{1-\alpha}(x - x(a)))(t)$
for $\alpha \neq 1$ and $({}^C D_{a^+}^1 x)(t) = x'(t)$ for $\alpha = 1$.

## Main declarations

* Pointwise Caputo derivative & calculus:
  `FractionalDelayDifferential.caputoDerivRL`,
  `FractionalDelayDifferential.caputoDerivRL_def`,
  `FractionalDelayDifferential.caputoDerivRL_one`,
  `FractionalDelayDifferential.caputoDerivRL_of_ne_one`,
  `FractionalDelayDifferential.HasCaputoDerivAt`,
  `FractionalDelayDifferential.hasCaputoDerivAt_def`,
  `FractionalDelayDifferential.hasCaputoDerivAt_iff`,
  `FractionalDelayDifferential.hasCaputoDerivAt_one_iff`,
  `FractionalDelayDifferential.hasCaputoDerivAt_of_ne_one_iff`,
  `FractionalDelayDifferential.HasCaputoDerivAt.caputoDerivRL_eq`,
  `FractionalDelayDifferential.HasCaputoDerivAt.congr_of_eqOn`,
  `FractionalDelayDifferential.hasCaputoDerivAt_of_contDiffOn`,
  `FractionalDelayDifferential.hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral`.
* Causal and Lipschitz delay vector fields:
  `FractionalDelayDifferential.IsCausalField`,
  `FractionalDelayDifferential.isCausalField_def`,
  `FractionalDelayDifferential.isCausalField_iff`,
  `FractionalDelayDifferential.IsCausalField.congr`,
  `FractionalDelayDifferential.IsContinuousCausalField`,
  `FractionalDelayDifferential.isContinuousCausalField_def`,
  `FractionalDelayDifferential.isContinuousCausalField_iff`,
  `FractionalDelayDifferential.IsContinuousCausalField.isCausalField`,
  `FractionalDelayDifferential.IsContinuousCausalField.continuousOn`,
  `FractionalDelayDifferential.IsLocallyLipschitzCausalField`,
  `FractionalDelayDifferential.isLocallyLipschitzCausalField_def`,
  `FractionalDelayDifferential.isLocallyLipschitzCausalField_iff`,
  `FractionalDelayDifferential.IsLocallyLipschitzCausalField.isContinuousCausalField`,
  `FractionalDelayDifferential.IsLocallyLipschitzCausalField.lipschitzOn`,
  `FractionalDelayDifferential.IsGloballyLipschitzCausalField`,
  `FractionalDelayDifferential.isGloballyLipschitzCausalField_def`,
  `FractionalDelayDifferential.isGloballyLipschitzCausalField_iff`,
  `FractionalDelayDifferential.IsGloballyLipschitzCausalField.isContinuousCausalField`,
  `FractionalDelayDifferential.IsGloballyLipschitzCausalField.lipschitz`,
  `FractionalDelayDifferential.IsGloballyLipschitzCausalField.isLocallyLipschitzCausalField`.
* Finite-horizon and global Caputo delay solutions & Volterra equivalences:
  `FractionalDelayDifferential.IsFracDelaySolOn`,
  `FractionalDelayDifferential.isFracDelaySolOn_def`,
  `FractionalDelayDifferential.isFracDelaySolOn_iff`,
  `FractionalDelayDifferential.IsFracDelaySolOn.continuousOn`,
  `FractionalDelayDifferential.IsFracDelaySolOn.eqOn_init`,
  `FractionalDelayDifferential.IsFracDelaySolOn.apply_zero`,
  `FractionalDelayDifferential.IsFracDelaySolOn.hasCaputoDerivAt`,
  `FractionalDelayDifferential.IsFracDelaySolOn.mono`,
  `FractionalDelayDifferential.IsFracDelaySolOn.congr`,
  `FractionalDelayDifferential.IsGlobalFracDelaySol`,
  `FractionalDelayDifferential.isGlobalFracDelaySol_def`,
  `FractionalDelayDifferential.isGlobalFracDelaySol_iff`,
  `FractionalDelayDifferential.IsGlobalFracDelaySol.continuousOn`,
  `FractionalDelayDifferential.IsGlobalFracDelaySol.eqOn_init`,
  `FractionalDelayDifferential.IsGlobalFracDelaySol.apply_zero`,
  `FractionalDelayDifferential.IsGlobalFracDelaySol.hasCaputoDerivAt`,
  `FractionalDelayDifferential.IsGlobalFracDelaySol.isFracDelaySolOn`,
  `FractionalDelayDifferential.IsFracDelaySolOn.eq_add_riemannLiouvilleIntegral`,
  `FractionalDelayDifferential.isFracDelaySolOn_iff_eq_add_riemannLiouvilleIntegral`,
  `FractionalDelayDifferential.IsGlobalFracDelaySol.eq_add_riemannLiouvilleIntegral`,
  `FractionalDelayDifferential.isGlobalFracDelaySol_iff_eq_add_riemannLiouvilleIntegral`.

## References

* Pragati Dutta, Sachin Bhalekar, *Some stability results for a Fractional Differential Equation
  with two delays*, arXiv:2509.21937 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace FractionalDelayDifferential

/-! ### 1. Caputo Derivative Operators and Volterra Equivalence -/

section CaputoDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Riemann–Liouville formulation of the left-sided Caputo fractional derivative of order
$\alpha$ anchored at $a$: $x'(t)$ when $\alpha = 1$, and
$(D_{a^+}^\alpha (s \mapsto x(s) - x(a)))(t)$ when $\alpha \neq 1$. -/
noncomputable def caputoDerivRL (α a : ℝ) (x : ℝ → E) (t : ℝ) : E :=
  if α = 1 then deriv x t
  else MeasureTheory.riemannLiouvilleDeriv α a (fun s ↦ x s - x a) t

/-- Definitional unfolding of `FractionalDelayDifferential.caputoDerivRL`. -/
lemma caputoDerivRL_def (α a : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDerivRL α a x t =
      if α = 1 then deriv x t
      else MeasureTheory.riemannLiouvilleDeriv α a (fun s ↦ x s - x a) t := by
  rfl

/-- At order $\alpha = 1$, `caputoDerivRL` reduces to `deriv x t`. -/
@[simp, grind =]
theorem caputoDerivRL_one (a : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDerivRL 1 a x t = deriv x t := by
  simp [caputoDerivRL_def]

/-- For $\alpha \neq 1$, `caputoDerivRL` equals the Riemann–Liouville derivative of
$s \mapsto x(s) - x(a)$. -/
theorem caputoDerivRL_of_ne_one {α : ℝ} (hα : α ≠ 1) (a : ℝ) (x : ℝ → E) (t : ℝ) :
    caputoDerivRL α a x t =
      MeasureTheory.riemannLiouvilleDeriv α a (fun s ↦ x s - x a) t := by
  simp [caputoDerivRL_def, hα]

/-- Pointwise Caputo differentiability predicate: `HasCaputoDerivAt α a x v t` asserts that
$x$ has Caputo derivative $v$ of order $\alpha$ anchored at $a$ at time $t$. -/
def HasCaputoDerivAt (α a : ℝ) (x : ℝ → E) (v : E) (t : ℝ) : Prop :=
  if α = 1 then HasDerivAt x v t
  else HasDerivAt (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x a)) v t

/-- Definitional unfolding of `FractionalDelayDifferential.HasCaputoDerivAt`. -/
lemma hasCaputoDerivAt_def (α a : ℝ) (x : ℝ → E) (v : E) (t : ℝ) :
    HasCaputoDerivAt α a x v t =
      (if α = 1 then HasDerivAt x v t
      else HasDerivAt
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x a)) v t) := by
  rfl

/-- Logical unfolding of `FractionalDelayDifferential.HasCaputoDerivAt`. -/
@[grind =]
theorem hasCaputoDerivAt_iff {α a : ℝ} {x : ℝ → E} {v : E} {t : ℝ} :
    HasCaputoDerivAt α a x v t ↔
      if α = 1 then HasDerivAt x v t
      else HasDerivAt
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x a)) v t :=
  Iff.rfl

/-- At order $\alpha = 1$, `HasCaputoDerivAt 1 a x v t` reduces to `HasDerivAt x v t`. -/
@[simp, grind =]
theorem hasCaputoDerivAt_one_iff {a : ℝ} {x : ℝ → E} {v : E} {t : ℝ} :
    HasCaputoDerivAt 1 a x v t ↔ HasDerivAt x v t := by
  simp [hasCaputoDerivAt_def]

/-- For $\alpha \neq 1$, `HasCaputoDerivAt α a x v t` holds iff
$y \mapsto (I_{a^+}^{1-\alpha}(x - x(a)))(y)$ has derivative $v$ at $t$. -/
theorem hasCaputoDerivAt_of_ne_one_iff {α : ℝ} (hα : α ≠ 1)
    {a : ℝ} {x : ℝ → E} {v : E} {t : ℝ} :
    HasCaputoDerivAt α a x v t ↔
      HasDerivAt
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x a)) v t := by
  simp [hasCaputoDerivAt_def, hα]

/-- If `HasCaputoDerivAt α a x v t`, then `caputoDerivRL α a x t = v`. -/
theorem HasCaputoDerivAt.caputoDerivRL_eq {α a : ℝ} {x : ℝ → E} {v : E} {t : ℝ}
    (h : HasCaputoDerivAt α a x v t) : caputoDerivRL α a x t = v := by
  by_cases hα : α = 1
  · subst hα; rw [caputoDerivRL_one]; exact (hasCaputoDerivAt_one_iff.mp h).deriv
  · rw [caputoDerivRL_of_ne_one hα, MeasureTheory.riemannLiouvilleDeriv_def]
    exact ((hasCaputoDerivAt_of_ne_one_iff hα).mp h).deriv

/-- Congruence of `HasCaputoDerivAt` under agreement on `[a, b]` for `t ∈ (a, b)`. -/
theorem HasCaputoDerivAt.congr_of_eqOn {α a b : ℝ} {x y : ℝ → E} {v : E} {t : ℝ}
    (hxy : EqOn x y (Icc a b)) (ht : t ∈ Ioo a b) (hx : HasCaputoDerivAt α a x v t) :
    HasCaputoDerivAt α a y v t := by
  by_cases hα : α = 1
  · subst hα; rw [hasCaputoDerivAt_one_iff] at hx ⊢
    exact hx.congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ (hxy hs).symm)
  · rw [hasCaputoDerivAt_of_ne_one_iff hα] at hx ⊢
    refine hx.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_)
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun u hu ↦ ?_
    rw [hxy ⟨le_rfl, (ht.1.trans ht.2).le⟩, hxy ⟨hu.1.le, (hu.2.trans hs.2).le⟩]

end CaputoDefs

section CaputoCalculus

private lemma hasDerivAt_riemannLiouvilleIntegral_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b t : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (MeasureTheory.riemannLiouvilleIntegral 1 a f) (f t) t := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  let fext : ℝ → E := fun s ↦ f (projIcc a b hab s)
  have hfext : Continuous fext :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hd : HasDerivAt (fun y ↦ ∫ s in a..y, fext s) (fext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a t)
      (hfext.stronglyMeasurableAtFilter _ _) hfext.continuousAt
  have hft : fext t = f t := by simp [fext, projIcc_of_mem hab (Ioo_subset_Icc_self ht)]
  rw [hft] at hd
  refine hd.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦ ?_)
  rw [MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy.1.le]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hy.1.le] at hs
  simp [fext, projIcc_of_mem hab ⟨hs.1, hs.2.trans hy.2.le⟩]

/-- Every $C^1$ function on $[a, b]$ has Caputo derivative at every interior point $t \in (a, b)$
given by `deriv x t` for $\alpha = 1$ and `MeasureTheory.caputoDeriv α a x t` for
$0 < \alpha < 1$. -/
theorem hasCaputoDerivAt_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b : ℝ} {x : ℝ → E} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasCaputoDerivAt α a x
      (if α = 1 then deriv x t else MeasureTheory.caputoDeriv α a x t) t := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simp only [↓reduceIte, hasCaputoDerivAt_one_iff]
    exact ((hx.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).hasDerivAt
  · simp only [hlt.ne, ↓reduceIte, hasCaputoDerivAt_of_ne_one_iff hlt.ne]
    have hab : a < b := ht.1.trans ht.2
    let f : ℝ → E := fun s ↦ x s - x a
    have hf : ContDiffOn ℝ 1 f (Icc a b) := hx.sub contDiffOn_const
    let g : ℝ → E := derivWithin f (Icc a b)
    have hg_cont : ContinuousOn g (Icc a b) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hg_int : ∀ y ∈ Icc a b, ∫ s in Ioo a y, g s = f y := by
      intro y hy
      have hcongr : ∫ s in Ioo a y, g s = ∫ s in Ioo a y, deriv f s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le hy.2))
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
      simpa [f] using intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hf.mono (Icc_subset_Icc_right hy.2)) hy.1
    have hrl_eq : ∀ y ∈ Icc a b,
        MeasureTheory.riemannLiouvilleIntegral (1 - α) a f y =
          MeasureTheory.riemannLiouvilleIntegral 1 a
            (MeasureTheory.riemannLiouvilleIntegral (1 - α) a g) y := by
      intro y hy
      have hsplit : MeasureTheory.riemannLiouvilleIntegral (1 - α) a f y =
          MeasureTheory.riemannLiouvilleIntegral (1 - α) a
            (MeasureTheory.riemannLiouvilleIntegral 1 a g) y :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by
          rw [MeasureTheory.riemannLiouvilleIntegral_one, hg_int s ⟨hs.1.le, hs.2.le.trans hy.2⟩]
      rw [hsplit,
        MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) one_pos
          hg_cont hy,
        add_comm (1 - α) 1,
        ← MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by linarith)
          hg_cont hy]
    have hd_f : HasDerivAt (MeasureTheory.riemannLiouvilleIntegral (1 - α) a f)
        (MeasureTheory.riemannLiouvilleIntegral (1 - α) a g t) t :=
      (hasDerivAt_riemannLiouvilleIntegral_one
        (MeasureTheory.continuousOn_riemannLiouvilleIntegral (by linarith) hab.le hg_cont)
        ht).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
          fun y hy ↦ hrl_eq y (Ioo_subset_Icc_self hy))
    have hdefect := MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add hlt hf ht
    rw [show f a = 0 from sub_self (x a), smul_zero, add_zero,
      MeasureTheory.riemannLiouvilleDeriv_def] at hdefect
    have hcap_eq : MeasureTheory.caputoDeriv α a f t = MeasureTheory.caputoDeriv α a x t := by
      rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
      exact MeasureTheory.riemannLiouvilleIntegral_congr fun _ _ ↦ deriv_sub_const (x a)
    rw [← hcap_eq, ← hdefect]
    exact hd_f.differentiableAt.hasDerivAt

/-- **Caputo–Volterra integral equivalence**: on a real Banach space $E$, for $0 < \alpha \le 1$,
$a \le b$, and $x, f : \mathbb{R} \to E$ continuous on $[a, b]$, $x$ satisfies
`HasCaputoDerivAt α a x (f t) t` for all $t \in (a, b)$ if and only if
$x(t) = x(a) + (I_{a^+}^\alpha f)(t)$ for all $t \in [a, b]$. -/
theorem hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b : ℝ} {x f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : a ≤ b)
    (hx : ContinuousOn x (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    (∀ t ∈ Ioo a b, HasCaputoDerivAt α a x (f t) t) ↔
      (∀ t ∈ Icc a b, x t = x a + MeasureTheory.riemannLiouvilleIntegral α a f t) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · simp only [hasCaputoDerivAt_one_iff]
    constructor
    · intro hd t ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hx.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      rw [MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1, hftc, add_sub_cancel]
    · intro hint t ht
      exact ((hasDerivAt_riemannLiouvilleIntegral_one hf ht).const_add
        (x a)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
          fun y hy ↦ hint y (Ioo_subset_Icc_self hy))
  · have h1α : 0 < 1 - α := sub_pos.mpr hlt
    simp only [hasCaputoDerivAt_of_ne_one_iff hlt.ne]
    constructor
    · intro hd
      let h : ℝ → E := fun s ↦ x s - x a - MeasureTheory.riemannLiouvilleIntegral α a f s
      have hrl_cont := MeasureTheory.continuousOn_riemannLiouvilleIntegral hα0 hab hf
      have hh_cont : ContinuousOn h (Icc a b) := (hx.sub continuousOn_const).sub hrl_cont
      let G : ℝ → E := MeasureTheory.riemannLiouvilleIntegral (1 - α) a h
      have hG_cont := MeasureTheory.continuousOn_riemannLiouvilleIntegral h1α hab hh_cont
      have hG_eq : ∀ y ∈ Icc a b,
          G y = MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x a) y -
            MeasureTheory.riemannLiouvilleIntegral 1 a f y := by
        intro y hy
        have hi1 : MeasureTheory.RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ x s - x a) y :=
          ContinuousOn.riemannLiouvilleIntegrable h1α
            ((hx.sub continuousOn_const).mono (Icc_subset_Icc_right hy.2))
        have hi2 := ContinuousOn.riemannLiouvilleIntegrable h1α
          (hrl_cont.mono (Icc_subset_Icc_right hy.2))
        change MeasureTheory.riemannLiouvilleIntegral (1 - α) a
          ((fun s ↦ x s - x a) - MeasureTheory.riemannLiouvilleIntegral α a f) y = _
        rw [MeasureTheory.riemannLiouvilleIntegral_sub hi1 hi2,
          MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α hα0 hf hy,
          show (1 - α) + α = 1 by ring]
      have hG_deriv : ∀ t ∈ Ioo a b, HasDerivAt G 0 t := fun t ht ↦ by
        have hsub := (hd t ht).sub (hasDerivAt_riemannLiouvilleIntegral_one hf ht)
        rw [sub_self] at hsub
        exact hsub.congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
            fun y hy ↦ hG_eq y (Ioo_subset_Icc_self hy))
      have hG_zero : ∀ y ∈ Icc a b, G y = 0 := fun y hy ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
          (hG_cont.mono (Icc_subset_Icc_right hy.2))
          (fun t ht ↦ hG_deriv t ⟨ht.1, ht.2.trans_le hy.2⟩) intervalIntegrable_const
        rw [intervalIntegral.integral_zero, MeasureTheory.riemannLiouvilleIntegral_same,
          sub_zero] at hftc
        exact hftc.symm
      have hrl1_zero : ∀ t ∈ Icc a b, MeasureTheory.riemannLiouvilleIntegral 1 a h t = 0 := by
        intro t ht
        have hsemi := MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 h1α
          hh_cont ht
        rw [show α + (1 - α) = 1 by ring] at hsemi
        rw [← hsemi,
          MeasureTheory.riemannLiouvilleIntegral_congr
            fun y hy ↦ hG_zero y ⟨hy.1.le, hy.2.le.trans ht.2⟩,
          show (fun _ : ℝ ↦ (0 : E)) = 0 from rfl,
          MeasureTheory.riemannLiouvilleIntegral_zero]
      have hh_a : h a = 0 := by simp [h, MeasureTheory.riemannLiouvilleIntegral_same]
      have hh_Ioo : ∀ t ∈ Ioo a b, h t = 0 := fun t ht ↦
        (hasDerivAt_riemannLiouvilleIntegral_one hh_cont ht).unique
          ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
            (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦
              hrl1_zero y (Ioo_subset_Icc_self hy)))
      intro t ht
      have hht : h t = 0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · exact hh_a
        · rcases eq_or_lt_of_le ht.2 with rfl | htb
          · have hmem : t ∈ closure (Ioo a t) := by
              rw [closure_Ioo hat.ne]; exact right_mem_Icc.mpr hat.le
            have hnebot : (𝓝[Ioo a t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
            exact tendsto_nhds_unique
              ((hh_cont t ⟨hat.le, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto
              (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
                fun s hs ↦ (hh_Ioo s hs).symm))
          · exact hh_Ioo t ⟨hat, htb⟩
      exact eq_add_of_sub_eq' (sub_eq_zero.mp hht)
    · intro hint t ht
      refine (hasDerivAt_riemannLiouvilleIntegral_one hf ht).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦ ?_)
      have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ x s - x a) y =
          MeasureTheory.riemannLiouvilleIntegral (1 - α) a
            (MeasureTheory.riemannLiouvilleIntegral α a f) y :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by
          rw [hint s ⟨hs.1.le, (hs.2.trans hy.2).le⟩, add_sub_cancel_left]
      rw [hcongr,
        MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α hα0 hf
          (Ioo_subset_Icc_self hy),
        show (1 - α) + α = 1 by ring]

end CaputoCalculus

/-! ### 2. Causal Delay Fields and Solution Predicates -/

section CausalFields

/-- A vector field $F : \mathbb{R} \to (\mathbb{R} \to E) \to E$ is **causal with delay
horizon $r$** if for every $t \ge 0$, $F(t, x)$ depends only on $x|_{[-r, t]}$. -/
def IsCausalField {E : Type*} (r : ℝ) (F : ℝ → (ℝ → E) → E) : Prop :=
  ∀ t ≥ 0, ∀ x y : ℝ → E, EqOn x y (Icc (-r) t) → F t x = F t y

/-- Definitional unfolding of `FractionalDelayDifferential.IsCausalField`. -/
lemma isCausalField_def {E : Type*} (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsCausalField r F =
      (∀ t ≥ 0, ∀ x y : ℝ → E, EqOn x y (Icc (-r) t) → F t x = F t y) := by
  rfl

/-- Logical equivalence for `FractionalDelayDifferential.IsCausalField`. -/
@[grind =]
theorem isCausalField_iff {E : Type*} (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsCausalField r F ↔
      ∀ t ≥ 0, ∀ x y : ℝ → E, EqOn x y (Icc (-r) t) → F t x = F t y := Iff.rfl

/-- Causal agreement: if $F$ is causal with delay horizon $r$ and $x = y$ on $[-r, t]$ with
$t \ge 0$, then $F(t, x) = F(t, y)$. -/
theorem IsCausalField.congr {E : Type*} {r : ℝ} {F : ℝ → (ℝ → E) → E}
    (hF : IsCausalField r F) {t : ℝ} (ht : 0 ≤ t) {x y : ℝ → E}
    (hxy : EqOn x y (Icc (-r) t)) :
    F t x = F t y :=
  (isCausalField_iff r F).mp hF t ht x y hxy

/-- A causal field $F$ is **continuous** if for every $T \ge 0$ and every trajectory $x$
continuous on $[-r, T]$, $t \mapsto F(t, x)$ is continuous on $[0, T]$. -/
def IsContinuousCausalField {E : Type*} [TopologicalSpace E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) : Prop :=
  IsCausalField r F ∧
    ∀ (T : ℝ) (x : ℝ → E), 0 ≤ T → ContinuousOn x (Icc (-r) T) →
      ContinuousOn (fun t ↦ F t x) (Icc 0 T)

/-- Definitional unfolding of `FractionalDelayDifferential.IsContinuousCausalField`. -/
lemma isContinuousCausalField_def {E : Type*} [TopologicalSpace E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsContinuousCausalField r F = (IsCausalField r F ∧
      ∀ (T : ℝ) (x : ℝ → E), 0 ≤ T → ContinuousOn x (Icc (-r) T) →
        ContinuousOn (fun t ↦ F t x) (Icc 0 T)) := by
  rfl

/-- Logical equivalence for `FractionalDelayDifferential.IsContinuousCausalField`. -/
@[grind =]
theorem isContinuousCausalField_iff {E : Type*} [TopologicalSpace E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsContinuousCausalField r F ↔ IsCausalField r F ∧
      ∀ (T : ℝ) (x : ℝ → E), 0 ≤ T → ContinuousOn x (Icc (-r) T) →
        ContinuousOn (fun t ↦ F t x) (Icc 0 T) := Iff.rfl

/-- Every continuous causal field is causal. -/
lemma IsContinuousCausalField.isCausalField {E : Type*} [TopologicalSpace E]
    {r : ℝ} {F : ℝ → (ℝ → E) → E} (hF : IsContinuousCausalField r F) :
    IsCausalField r F :=
  (isContinuousCausalField_iff r F).mp hF |>.1

/-- Continuity of $t \mapsto F(t, x)$ on $[0, T]$ for a trajectory continuous on $[-r, T]$. -/
theorem IsContinuousCausalField.continuousOn {E : Type*} [TopologicalSpace E]
    {r : ℝ} {F : ℝ → (ℝ → E) → E} (hF : IsContinuousCausalField r F)
    {T : ℝ} {x : ℝ → E} (hT : 0 ≤ T) (hx : ContinuousOn x (Icc (-r) T)) :
    ContinuousOn (fun t ↦ F t x) (Icc 0 T) :=
  ((isContinuousCausalField_iff r F).mp hF).2 T x hT hx

/-- A continuous causal field $F$ is **locally Lipschitz** if on every horizon $T \ge 0$ and
norm ball $R \ge 0$, there exists $L \ge 0$ such that
$\|F(t, x) - F(t, y)\| \le L d$ whenever $t \in [0, T]$ and $\|x - y\| \le d$ on $[-r, t]$. -/
def IsLocallyLipschitzCausalField {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) : Prop :=
  IsContinuousCausalField r F ∧
    ∀ T ≥ 0, ∀ R ≥ 0, ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ → E,
      ContinuousOn x (Icc (-r) T) → ContinuousOn y (Icc (-r) T) →
      (∀ s ∈ Icc (-r) T, ‖x s‖ ≤ R) → (∀ s ∈ Icc (-r) T, ‖y s‖ ≤ R) →
      ∀ d ≥ 0, (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d

/-- Definitional unfolding of `FractionalDelayDifferential.IsLocallyLipschitzCausalField`. -/
lemma isLocallyLipschitzCausalField_def {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsLocallyLipschitzCausalField r F = (IsContinuousCausalField r F ∧
      ∀ T ≥ 0, ∀ R ≥ 0, ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ → E,
        ContinuousOn x (Icc (-r) T) → ContinuousOn y (Icc (-r) T) →
        (∀ s ∈ Icc (-r) T, ‖x s‖ ≤ R) → (∀ s ∈ Icc (-r) T, ‖y s‖ ≤ R) →
        ∀ d ≥ 0, (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d) := by
  rfl

/-- Logical equivalence for `FractionalDelayDifferential.IsLocallyLipschitzCausalField`. -/
@[grind =]
theorem isLocallyLipschitzCausalField_iff {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsLocallyLipschitzCausalField r F ↔ IsContinuousCausalField r F ∧
      ∀ T ≥ 0, ∀ R ≥ 0, ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ → E,
        ContinuousOn x (Icc (-r) T) → ContinuousOn y (Icc (-r) T) →
        (∀ s ∈ Icc (-r) T, ‖x s‖ ≤ R) → (∀ s ∈ Icc (-r) T, ‖y s‖ ≤ R) →
        ∀ d ≥ 0, (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d := Iff.rfl

/-- Every locally Lipschitz causal field is a continuous causal field. -/
lemma IsLocallyLipschitzCausalField.isContinuousCausalField {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} {F : ℝ → (ℝ → E) → E} (hF : IsLocallyLipschitzCausalField r F) :
    IsContinuousCausalField r F :=
  ((isLocallyLipschitzCausalField_iff r F).mp hF).1

/-- Local Lipschitz bound on $[0, T]$ and norm ball $R$ for a locally Lipschitz causal field. -/
theorem IsLocallyLipschitzCausalField.lipschitzOn {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} {F : ℝ → (ℝ → E) → E} (hF : IsLocallyLipschitzCausalField r F)
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ → E,
      ContinuousOn x (Icc (-r) T) → ContinuousOn y (Icc (-r) T) →
      (∀ s ∈ Icc (-r) T, ‖x s‖ ≤ R) → (∀ s ∈ Icc (-r) T, ‖y s‖ ≤ R) →
      ∀ d ≥ 0, (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d :=
  ((isLocallyLipschitzCausalField_iff r F).mp hF).2 T hT R hR

/-- A continuous causal field $F$ is **globally Lipschitz** if there exists a uniform constant
$L \ge 0$ such that $\|F(t, x) - F(t, y)\| \le L d$ for all $t \ge 0$ whenever $\|x - y\| \le d$ on
$[-r, t]$. -/
def IsGloballyLipschitzCausalField {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) : Prop :=
  IsContinuousCausalField r F ∧
    ∃ L ≥ 0, ∀ t ≥ 0, ∀ x y : ℝ → E, ∀ d ≥ 0,
      (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d

/-- Definitional unfolding of `FractionalDelayDifferential.IsGloballyLipschitzCausalField`. -/
lemma isGloballyLipschitzCausalField_def {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsGloballyLipschitzCausalField r F = (IsContinuousCausalField r F ∧
      ∃ L ≥ 0, ∀ t ≥ 0, ∀ x y : ℝ → E, ∀ d ≥ 0,
        (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d) := by
  rfl

/-- Logical equivalence for `FractionalDelayDifferential.IsGloballyLipschitzCausalField`. -/
@[grind =]
theorem isGloballyLipschitzCausalField_iff {E : Type*} [NormedAddCommGroup E]
    (r : ℝ) (F : ℝ → (ℝ → E) → E) :
    IsGloballyLipschitzCausalField r F ↔ IsContinuousCausalField r F ∧
      ∃ L ≥ 0, ∀ t ≥ 0, ∀ x y : ℝ → E, ∀ d ≥ 0,
        (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d := Iff.rfl

/-- Every globally Lipschitz causal field is a continuous causal field. -/
lemma IsGloballyLipschitzCausalField.isContinuousCausalField {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} {F : ℝ → (ℝ → E) → E} (hF : IsGloballyLipschitzCausalField r F) :
    IsContinuousCausalField r F :=
  ((isGloballyLipschitzCausalField_iff r F).mp hF).1

/-- Uniform global Lipschitz bound for a globally Lipschitz causal field. -/
theorem IsGloballyLipschitzCausalField.lipschitz {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} {F : ℝ → (ℝ → E) → E} (hF : IsGloballyLipschitzCausalField r F) :
    ∃ L ≥ 0, ∀ t ≥ 0, ∀ x y : ℝ → E, ∀ d ≥ 0,
      (∀ s ∈ Icc (-r) t, ‖x s - y s‖ ≤ d) → ‖F t x - F t y‖ ≤ L * d :=
  ((isGloballyLipschitzCausalField_iff r F).mp hF).2

/-- Every globally Lipschitz causal field is locally Lipschitz. -/
theorem IsGloballyLipschitzCausalField.isLocallyLipschitzCausalField
    {E : Type*} [NormedAddCommGroup E] {r : ℝ} {F : ℝ → (ℝ → E) → E}
    (hF : IsGloballyLipschitzCausalField r F) : IsLocallyLipschitzCausalField r F := by
  refine (isLocallyLipschitzCausalField_iff r F).mpr
    ⟨hF.isContinuousCausalField, fun _ _ _ _ ↦ ?_⟩
  obtain ⟨L, hL, hlip⟩ := hF.lipschitz
  exact ⟨L, hL, fun t ht x y _ _ _ _ d hd hxy ↦ hlip t ht.1 x y d hd hxy⟩

section SolutionPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve $x : \mathbb{R} \to E$ is a **Caputo fractional delay solution on $[-r, T]$** if $x$
is continuous on $[-r, T]$, $x = \varphi$ on $[-r, 0]$, and
`HasCaputoDerivAt α 0 x (F t x) t` for all $t \in (0, T)$. -/
def IsFracDelaySolOn (α r : ℝ) (F : ℝ → (ℝ → E) → E) (φ : ℝ → E) (T : ℝ) (x : ℝ → E) :
    Prop :=
  ContinuousOn x (Icc (-r) T) ∧ (∀ t ∈ Icc (-r) 0, x t = φ t) ∧
    (∀ t ∈ Ioo 0 T, HasCaputoDerivAt α 0 x (F t x) t)

/-- Definitional unfolding of `FractionalDelayDifferential.IsFracDelaySolOn`. -/
lemma isFracDelaySolOn_def (α r : ℝ) (F : ℝ → (ℝ → E) → E) (φ : ℝ → E) (T : ℝ) (x : ℝ → E) :
    IsFracDelaySolOn α r F φ T x = (ContinuousOn x (Icc (-r) T) ∧
      (∀ t ∈ Icc (-r) 0, x t = φ t) ∧ (∀ t ∈ Ioo 0 T, HasCaputoDerivAt α 0 x (F t x) t)) := by
  rfl

/-- Logical equivalence for `FractionalDelayDifferential.IsFracDelaySolOn`. -/
@[grind =]
theorem isFracDelaySolOn_iff (α r : ℝ) (F : ℝ → (ℝ → E) → E) (φ : ℝ → E) (T : ℝ) (x : ℝ → E) :
    IsFracDelaySolOn α r F φ T x ↔ ContinuousOn x (Icc (-r) T) ∧
      (∀ t ∈ Icc (-r) 0, x t = φ t) ∧ (∀ t ∈ Ioo 0 T, HasCaputoDerivAt α 0 x (F t x) t) :=
  Iff.rfl

/-- Continuity of a finite-horizon fractional delay solution on $[-r, T]$. -/
lemma IsFracDelaySolOn.continuousOn {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsFracDelaySolOn α r F φ T x) :
    ContinuousOn x (Icc (-r) T) :=
  (isFracDelaySolOn_iff α r F φ T x).mp hx |>.1

/-- Initial-history agreement of a finite-horizon fractional delay solution on $[-r, 0]$. -/
lemma IsFracDelaySolOn.eqOn_init {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsFracDelaySolOn α r F φ T x) :
    EqOn x φ (Icc (-r) 0) :=
  ((isFracDelaySolOn_iff α r F φ T x).mp hx).2.1

/-- Evaluation at $t = 0$ of a finite-horizon fractional delay solution when $r \ge 0$. -/
lemma IsFracDelaySolOn.apply_zero {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsFracDelaySolOn α r F φ T x) (hr : 0 ≤ r) : x 0 = φ 0 :=
  hx.eqOn_init ⟨neg_nonpos.mpr hr, le_rfl⟩

/-- Pointwise Caputo derivative equation for a finite-horizon fractional delay solution. -/
lemma IsFracDelaySolOn.hasCaputoDerivAt {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    {T : ℝ} {x : ℝ → E} (hx : IsFracDelaySolOn α r F φ T x) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasCaputoDerivAt α 0 x (F t x) t :=
  ((isFracDelaySolOn_iff α r F φ T x).mp hx).2.2 t ht

/-- Restriction of a finite-horizon solution from `[-r, T]` to `[-r, T']` for `T' ≤ T`. -/
theorem IsFracDelaySolOn.mono {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E}
    {T T' : ℝ} {x : ℝ → E} (hx : IsFracDelaySolOn α r F φ T x) (hTT' : T' ≤ T) :
    IsFracDelaySolOn α r F φ T' x :=
  (isFracDelaySolOn_iff α r F φ T' x).mpr
    ⟨hx.continuousOn.mono (Icc_subset_Icc_right hTT'), hx.eqOn_init,
      fun _ ht ↦ hx.hasCaputoDerivAt (Ioo_subset_Ioo_right hTT' ht)⟩

/-- Congruence of `IsFracDelaySolOn` under history agreement on `[-r, T]`. -/
theorem IsFracDelaySolOn.congr {α r T : ℝ} {F : ℝ → (ℝ → E) → E} {φ : ℝ → E} {x y : ℝ → E}
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hF : IsCausalField r F)
    (hx : IsFracDelaySolOn α r F φ T x) (hxy : EqOn x y (Icc (-r) T)) :
    IsFracDelaySolOn α r F φ T y := by
  refine (isFracDelaySolOn_iff α r F φ T y).mpr
    ⟨hx.continuousOn.congr hxy.symm, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← hxy ⟨ht.1, ht.2.trans hT⟩, hx.eqOn_init ht]
  · have hcap := (hx.hasCaputoDerivAt ht).congr_of_eqOn
      (hxy.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr))) ht
    rwa [hF.congr ht.1.le (hxy.mono (Icc_subset_Icc_right ht.2.le))] at hcap

/-- A curve $x : \mathbb{R} \to E$ is a **global Caputo fractional delay solution on
$[-r, \infty)$** if $x$ is continuous on $[-r, \infty)$, $x = \varphi$ on $[-r, 0]$, and
`HasCaputoDerivAt α 0 x (F t x) t` for all $t > 0$. -/
def IsGlobalFracDelaySol (α r : ℝ) (F : ℝ → (ℝ → E) → E) (φ : ℝ → E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici (-r)) ∧ (∀ t ∈ Icc (-r) 0, x t = φ t) ∧
    (∀ t > 0, HasCaputoDerivAt α 0 x (F t x) t)

/-- Definitional unfolding of `FractionalDelayDifferential.IsGlobalFracDelaySol`. -/
lemma isGlobalFracDelaySol_def (α r : ℝ) (F : ℝ → (ℝ → E) → E) (φ : ℝ → E) (x : ℝ → E) :
    IsGlobalFracDelaySol α r F φ x = (ContinuousOn x (Ici (-r)) ∧
      (∀ t ∈ Icc (-r) 0, x t = φ t) ∧ (∀ t > 0, HasCaputoDerivAt α 0 x (F t x) t)) := by
  rfl

/-- Logical equivalence for `FractionalDelayDifferential.IsGlobalFracDelaySol`. -/
@[grind =]
theorem isGlobalFracDelaySol_iff (α r : ℝ) (F : ℝ → (ℝ → E) → E) (φ : ℝ → E) (x : ℝ → E) :
    IsGlobalFracDelaySol α r F φ x ↔ ContinuousOn x (Ici (-r)) ∧
      (∀ t ∈ Icc (-r) 0, x t = φ t) ∧ (∀ t > 0, HasCaputoDerivAt α 0 x (F t x) t) := Iff.rfl

/-- Continuity of a global fractional delay solution on $[-r, \infty)$. -/
lemma IsGlobalFracDelaySol.continuousOn {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalFracDelaySol α r F φ x) : ContinuousOn x (Ici (-r)) :=
  (isGlobalFracDelaySol_iff α r F φ x).mp hx |>.1

/-- Initial-history agreement of a global fractional delay solution on $[-r, 0]$. -/
lemma IsGlobalFracDelaySol.eqOn_init {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalFracDelaySol α r F φ x) : EqOn x φ (Icc (-r) 0) :=
  ((isGlobalFracDelaySol_iff α r F φ x).mp hx).2.1

/-- Evaluation at $t = 0$ of a global fractional delay solution when $r \ge 0$. -/
lemma IsGlobalFracDelaySol.apply_zero {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalFracDelaySol α r F φ x) (hr : 0 ≤ r) : x 0 = φ 0 :=
  hx.eqOn_init ⟨neg_nonpos.mpr hr, le_rfl⟩

/-- Pointwise Caputo derivative equation for a global fractional delay solution. -/
lemma IsGlobalFracDelaySol.hasCaputoDerivAt {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalFracDelaySol α r F φ x) {t : ℝ} (ht : 0 < t) :
    HasCaputoDerivAt α 0 x (F t x) t :=
  ((isGlobalFracDelaySol_iff α r F φ x).mp hx).2.2 t ht

/-- Restriction of a global fractional delay solution to any finite horizon $[-r, T]$. -/
theorem IsGlobalFracDelaySol.isFracDelaySolOn {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalFracDelaySol α r F φ x) (T : ℝ) :
    IsFracDelaySolOn α r F φ T x :=
  (isFracDelaySolOn_iff α r F φ T x).mpr
    ⟨hx.continuousOn.mono Icc_subset_Ici_self, hx.eqOn_init, fun _ ht ↦ hx.hasCaputoDerivAt ht.1⟩

/-- **Volterra integral equation for finite-horizon Caputo fractional delay solutions**. -/
theorem IsFracDelaySolOn.eq_add_riemannLiouvilleIntegral [CompleteSpace E]
    {α r T : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsFracDelaySolOn α r F φ T x) (hF : IsContinuousCausalField r F)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      x t = φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s x) t := by
  have heq := (hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral hα0 hα1 hT
    (hx.continuousOn.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr)))
    (hF.continuousOn hT hx.continuousOn)).mp (fun _ ht ↦ hx.hasCaputoDerivAt ht)
  simpa only [hx.apply_zero hr] using heq

/-- **Volterra integral equivalence for finite-horizon Caputo fractional delay solutions**. -/
theorem isFracDelaySolOn_iff_eq_add_riemannLiouvilleIntegral [CompleteSpace E]
    {α r T : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hF : IsContinuousCausalField r F) (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (hT : 0 ≤ T) :
    IsFracDelaySolOn α r F φ T x ↔ ContinuousOn x (Icc (-r) T) ∧
      (∀ t ∈ Icc (-r) 0, x t = φ t) ∧
      (∀ t ∈ Icc 0 T,
        x t = φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s x) t) := by
  refine ⟨fun hx ↦ ⟨hx.continuousOn, hx.eqOn_init,
      hx.eq_add_riemannLiouvilleIntegral hF hα0 hα1 hr hT⟩,
    fun ⟨hx_cont, hx_init, hx_int⟩ ↦
      (isFracDelaySolOn_iff α r F φ T x).mpr ⟨hx_cont, hx_init, ?_⟩⟩
  have hx0 : x 0 = φ 0 := hx_init 0 ⟨neg_nonpos.mpr hr, le_rfl⟩
  rw [hasCaputoDerivAt_iff_eq_add_riemannLiouvilleIntegral hα0 hα1 hT
    (hx_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr))) (hF.continuousOn hT hx_cont)]
  simpa only [hx0] using hx_int

/-- **Volterra integral equation for global Caputo fractional delay solutions**. -/
theorem IsGlobalFracDelaySol.eq_add_riemannLiouvilleIntegral [CompleteSpace E]
    {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hx : IsGlobalFracDelaySol α r F φ x) (hF : IsContinuousCausalField r F)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) :
    ∀ t ≥ 0,
      x t = φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s x) t :=
  fun t ht ↦
    (hx.isFracDelaySolOn t).eq_add_riemannLiouvilleIntegral hF hα0 hα1 hr ht t ⟨ht, le_rfl⟩

/-- **Volterra integral equivalence for global Caputo fractional delay solutions**. -/
theorem isGlobalFracDelaySol_iff_eq_add_riemannLiouvilleIntegral [CompleteSpace E]
    {α r : ℝ} {F : ℝ → (ℝ → E) → E} {φ x : ℝ → E}
    (hF : IsContinuousCausalField r F) (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) :
    IsGlobalFracDelaySol α r F φ x ↔ ContinuousOn x (Ici (-r)) ∧
      (∀ t ∈ Icc (-r) 0, x t = φ t) ∧
      (∀ t ≥ 0,
        x t = φ 0 + MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ F s x) t) := by
  refine ⟨fun hx ↦ ⟨hx.continuousOn, hx.eqOn_init,
      hx.eq_add_riemannLiouvilleIntegral hF hα0 hα1 hr⟩,
    fun ⟨hx_cont, hx_init, hx_int⟩ ↦
      (isGlobalFracDelaySol_iff α r F φ x).mpr ⟨hx_cont, hx_init, fun t ht ↦ ?_⟩⟩
  have hsol : IsFracDelaySolOn α r F φ (t + 1) x :=
    (isFracDelaySolOn_iff_eq_add_riemannLiouvilleIntegral hF hα0 hα1 hr
      (by linarith)).mpr
      ⟨hx_cont.mono Icc_subset_Ici_self, hx_init, fun s hs ↦ hx_int s hs.1⟩
  exact hsol.hasCaputoDerivAt ⟨ht, lt_add_one t⟩

end SolutionPredicates

end CausalFields

end FractionalDelayDifferential
