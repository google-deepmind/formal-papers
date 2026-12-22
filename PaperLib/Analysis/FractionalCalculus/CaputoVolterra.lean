module

public import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.MetricSpace.Lipschitz

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Caputo–Volterra Duality, Uniqueness, and Fractional Hölder Regularity

Develops the foundational duality, uniqueness, and regularity theory for autonomous Caputo
fractional differential equations $({}^C D_{a^+}^\alpha x)(t) = f(x(t))$, $x(a) = x_0 \in \Omega
\subseteq E$, of order $0 < \alpha < 1$ on real normed and finite-dimensional spaces $E$:

1. **Solution predicates and structural invariance**: `ODE.IsCaputoSolutionOn` and
   `ODE.IsVolterraCaputoSolutionOn` on intervals $I \subseteq [a, \infty)$, with restriction
   monotonicity on order-connected subintervals, pointwise congruence on $I$, and commutation of
   `MeasureTheory.caputoDeriv` and fractional solution predicates with continuous linear maps.
2. **Caputo-to-Volterra duality and uniqueness**: fractional right-inversion
   $(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha x))(t) = x(t) - x(a)$ for absolutely continuous curves in
   finite dimension, deduction of Volterra integral equations from Caputo solutions, and uniqueness
   on order-connected intervals via the weakly singular fractional Gronwall inequality.
3. **Hölder and absolute continuity regularity of Volterra solutions**: uniform $\alpha$-Hölder
   increment bounds for Riemann–Liouville integrals and Volterra solutions, weighted fractional
   increment bounds $\|x(t_2) - x(t_1)\| \le \frac{C_T}{\alpha}((t_2 - a)^\alpha -
   (t_1 - a)^\alpha)$, and absolute continuity on $[a, T]$.

## Main declarations

* `ODE.IsCaputoSolutionOn`, `ODE.isCaputoSolutionOn_def`, `ODE.isCaputoSolutionOn_iff`,
  `ODE.IsVolterraCaputoSolutionOn`, `ODE.isVolterraCaputoSolutionOn_def`,
  `ODE.isVolterraCaputoSolutionOn_iff`.
* `ODE.IsCaputoSolutionOn.continuousOn`, `ODE.IsCaputoSolutionOn.mono`,
  `ODE.IsCaputoSolutionOn.mono_domain`, `ODE.IsVolterraCaputoSolutionOn.mono`,
  `ODE.IsVolterraCaputoSolutionOn.mono_domain`, `ODE.IsCaputoSolutionOn.congr`,
  `ODE.IsVolterraCaputoSolutionOn.congr`.
* `ODE.riemannLiouvilleIntegrable_comp_continuousLinearMap`,
  `ODE.riemannLiouvilleIntegral_comp_continuousLinearMap`,
  `ODE.caputoDeriv_comp_continuousLinearMap`,
  `ODE.IsCaputoSolutionOn.comp_continuousLinearMap`,
  `ODE.IsVolterraCaputoSolutionOn.comp_continuousLinearMap`.
* `ODE.riemannLiouvilleIntegral_caputoDeriv_of_ac`,
  `ODE.IsCaputoSolutionOn.isVolterraCaputoSolutionOn`,
  `ODE.IsVolterraCaputoSolutionOn.eqOn`, `ODE.IsCaputoSolutionOn.eqOn`.
* `ODE.norm_riemannLiouvilleIntegral_sub_le_holder`,
  `ODE.IsVolterraCaputoSolutionOn.norm_sub_le_holder`,
  `ODE.IsVolterraCaputoSolutionOn.norm_sub_le_rpow_sub`,
  `ODE.IsVolterraCaputoSolutionOn.absolutelyContinuousOnInterval`.

## References

* Yuncheng You, *Robust Synchronization of Time-Fractional Memristive Hopfield Neural Networks*,
  arXiv:2510.20949 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace ODE

/-! ### 1. Definitions, Interval Restriction, Congruence, and Linear Projections -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **Caputo solution** of the autonomous fractional differential equation
$({}^C D_{a^+}^\alpha x)(t) = f(x(t))$ with initial value $x(a) = x_0$ on an interval $I \subseteq
\mathbb{R}$ inside a state domain $\Omega \subseteq E$ if $x(a) = x_0$, $x$ maps $I$ into $\Omega$,
$x$ is absolutely continuous on $[a, T]$ for every $T \in I$ with $a \le T$, and for every
$t \in I$ with $a < t$, $\mathrm{deriv}\,x$ is Riemann–Liouville integrable of order $1 - \alpha$
anchored at $a$ at $t$ and $({}^C D_{a^+}^\alpha x)(t) = f(x(t))$. -/
structure IsCaputoSolutionOn (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : E → E) (x₀ : E)
    (x : ℝ → E) : Prop where
  /-- Initial condition at the anchor point `a`. -/
  init : x a = x₀
  /-- State-domain invariance on `I`. -/
  mapsTo : MapsTo x I Ω
  /-- Absolute continuity on every compact subinterval `[a, T]` with `T ∈ I` and `a ≤ T`. -/
  ac_on : ∀ T ∈ I, a ≤ T → AbsolutelyContinuousOnInterval x a T
  /-- Pointwise Riemann–Liouville integrability of `deriv x` at order `1 - α` for `t ∈ I`,
  `a < t`. -/
  rlIntegrable_deriv : ∀ t ∈ I, a < t → RiemannLiouvilleIntegrable (1 - α) a (deriv x) t
  /-- Pointwise Caputo fractional differential equation on `I ∩ (a, ∞)`. -/
  caputoDeriv_eq : ∀ t ∈ I, a < t → caputoDeriv α a x t = f (x t)

/-- Definitional unfolding of `ODE.IsCaputoSolutionOn`. -/
theorem isCaputoSolutionOn_def (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : E → E) (x₀ : E)
    (x : ℝ → E) :
    IsCaputoSolutionOn α a I Ω f x₀ x ↔
      x a = x₀ ∧ MapsTo x I Ω ∧ (∀ T ∈ I, a ≤ T → AbsolutelyContinuousOnInterval x a T) ∧
        (∀ t ∈ I, a < t → RiemannLiouvilleIntegrable (1 - α) a (deriv x) t) ∧
        (∀ t ∈ I, a < t → caputoDeriv α a x t = f (x t)) :=
  ⟨fun h ↦ ⟨h.init, h.mapsTo, h.ac_on, h.rlIntegrable_deriv, h.caputoDeriv_eq⟩, fun h ↦ ⟨h.1,
      h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

@[simp, grind =]
theorem isCaputoSolutionOn_iff {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x : ℝ → E} :
    IsCaputoSolutionOn α a I Ω f x₀ x ↔
      x a = x₀ ∧ MapsTo x I Ω ∧ (∀ T ∈ I, a ≤ T → AbsolutelyContinuousOnInterval x a T) ∧
        (∀ t ∈ I, a < t → RiemannLiouvilleIntegrable (1 - α) a (deriv x) t) ∧
        (∀ t ∈ I, a < t → caputoDeriv α a x t = f (x t)) :=
  isCaputoSolutionOn_def α a I Ω f x₀ x

/-- A curve `x : ℝ → E` is a **Volterra fractional integral solution** of the autonomous Caputo
initial value problem $({}^C D_{a^+}^\alpha x)(t) = f(x(t))$, $x(a) = x_0$, on $I \subseteq
\mathbb{R}$ inside $\Omega \subseteq E$ if $x$ is continuous on $I$, $x(a) = x_0$, $x$ maps $I$
into $\Omega$, and $x(t) = x_0 + (I_{a^+}^\alpha (f \circ x))(t)$ for all $t \in I$ with
$a \le t$. -/
structure IsVolterraCaputoSolutionOn (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : E → E) (x₀ : E)
    (x : ℝ → E) : Prop where
  /-- Continuity of the trajectory on `I`. -/
  continuousOn : ContinuousOn x I
  /-- Initial condition at the anchor point `a`. -/
  init : x a = x₀
  /-- State-domain invariance on `I`. -/
  mapsTo : MapsTo x I Ω
  /-- Volterra fractional integral equation at every `t ∈ I` with `a ≤ t`. -/
  volterra_eq : ∀ t ∈ I, a ≤ t → x t = x₀ + riemannLiouvilleIntegral α a (f ∘ x) t

/-- Definitional unfolding of `ODE.IsVolterraCaputoSolutionOn`. -/
theorem isVolterraCaputoSolutionOn_def (α a : ℝ) (I : Set ℝ) (Ω : Set E) (f : E → E) (x₀ : E)
    (x : ℝ → E) :
    IsVolterraCaputoSolutionOn α a I Ω f x₀ x ↔
      ContinuousOn x I ∧ x a = x₀ ∧ MapsTo x I Ω ∧
        ∀ t ∈ I, a ≤ t → x t = x₀ + riemannLiouvilleIntegral α a (f ∘ x) t :=
  ⟨fun h ↦ ⟨h.continuousOn, h.init, h.mapsTo, h.volterra_eq⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1,
      h.2.2.2⟩⟩

@[simp, grind =]
theorem isVolterraCaputoSolutionOn_iff {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x : ℝ → E} :
    IsVolterraCaputoSolutionOn α a I Ω f x₀ x ↔
      ContinuousOn x I ∧ x a = x₀ ∧ MapsTo x I Ω ∧
        ∀ t ∈ I, a ≤ t → x t = x₀ + riemannLiouvilleIntegral α a (f ∘ x) t :=
  isVolterraCaputoSolutionOn_def α a I Ω f x₀ x

/-- Every Caputo solution on an interval $I \subseteq [a, \infty)$ is continuous on $I$. -/
theorem IsCaputoSolutionOn.continuousOn {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x : ℝ → E} (hx : IsCaputoSolutionOn α a I Ω f x₀ x) (hI : I ⊆ Ici a) :
    ContinuousOn x I := by
  intro t ht
  by_cases hmax : ∀ s ∈ I, s ≤ t
  · have hsub : I ⊆ Icc a t := fun s hs ↦ ⟨hI hs, hmax s hs⟩
    have hac : ContinuousOn x (Icc a t) := by
      simpa only [uIcc_of_le (hI ht)] using (hx.ac_on t ht (hI ht)).continuousOn
    exact (hac t ⟨hI ht, le_rfl⟩).mono hsub
  · push Not at hmax
    obtain ⟨T, hTI, htT⟩ := hmax
    have hac : ContinuousOn x (Icc a T) := by
      simpa only [uIcc_of_le (hI hTI)] using (hx.ac_on T hTI (hI hTI)).continuousOn
    have hnhds : Icc a T ∈ 𝓝[I] t :=
      mem_of_superset (inter_mem_nhdsWithin I (Iio_mem_nhds htT)) fun s hs ↦ ⟨hI hs.1, hs.2.le⟩
    exact (hac t ⟨hI ht, htT.le⟩).mono_of_mem_nhdsWithin hnhds

/-- Restricting `ODE.IsCaputoSolutionOn` to a subset $J \subseteq I$. -/
theorem IsCaputoSolutionOn.mono {α a : ℝ} {I J : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x : ℝ → E} (hx : IsCaputoSolutionOn α a I Ω f x₀ x) (hJI : J ⊆ I) :
    IsCaputoSolutionOn α a J Ω f x₀ x where
  init := hx.init
  mapsTo := hx.mapsTo.mono_left hJI
  ac_on T hTJ haT := hx.ac_on T (hJI hTJ) haT
  rlIntegrable_deriv t htJ hat := hx.rlIntegrable_deriv t (hJI htJ) hat
  caputoDeriv_eq t htJ hat := hx.caputoDeriv_eq t (hJI htJ) hat

/-- Enlarging the state domain $\Omega \subseteq \Omega'$ of `ODE.IsCaputoSolutionOn`. -/
theorem IsCaputoSolutionOn.mono_domain {α a : ℝ} {I : Set ℝ} {Ω Ω' : Set E} {f : E → E} {x₀ : E}
    {x : ℝ → E} (hx : IsCaputoSolutionOn α a I Ω f x₀ x) (hΩ : Ω ⊆ Ω') :
    IsCaputoSolutionOn α a I Ω' f x₀ x :=
  { hx with mapsTo := hx.mapsTo.mono_right hΩ }

/-- Restricting `ODE.IsVolterraCaputoSolutionOn` to a subset $J \subseteq I$. -/
theorem IsVolterraCaputoSolutionOn.mono {α a : ℝ} {I J : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x : ℝ → E} (hx : IsVolterraCaputoSolutionOn α a I Ω f x₀ x) (hJI : J ⊆ I) :
    IsVolterraCaputoSolutionOn α a J Ω f x₀ x where
  continuousOn := hx.continuousOn.mono hJI
  init := hx.init
  mapsTo := hx.mapsTo.mono_left hJI
  volterra_eq t htJ hat := hx.volterra_eq t (hJI htJ) hat

/-- Enlarging the state domain $\Omega \subseteq \Omega'$ of `ODE.IsVolterraCaputoSolutionOn`. -/
theorem IsVolterraCaputoSolutionOn.mono_domain {α a : ℝ} {I : Set ℝ} {Ω Ω' : Set E} {f : E → E}
    {x₀ : E} {x : ℝ → E} (hx : IsVolterraCaputoSolutionOn α a I Ω f x₀ x) (hΩ : Ω ⊆ Ω') :
    IsVolterraCaputoSolutionOn α a I Ω' f x₀ x :=
  { hx with mapsTo := hx.mapsTo.mono_right hΩ }

/-- Pointwise congruence of `ODE.IsCaputoSolutionOn` on an order-connected interval $I$ containing
$a$. -/
theorem IsCaputoSolutionOn.congr {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x y : ℝ → E} (hx : IsCaputoSolutionOn α a I Ω f x₀ x) (haI : a ∈ I) [hord : OrdConnected I]
    (hxy : EqOn x y I) :
    IsCaputoSolutionOn α a I Ω f x₀ y where
  init := (hxy haI).symm.trans hx.init
  mapsTo := hx.mapsTo.congr hxy
  ac_on T hTI haT := (hx.ac_on T hTI haT).congr
    (by rw [uIcc_of_le haT]; exact hxy.mono (hord.out haI hTI))
  rlIntegrable_deriv t htI hat := by
    have hderiv : EqOn (deriv x) (deriv y) (Ioo a t) :=
      (hxy.mono (Ioo_subset_Icc_self.trans (hord.out haI htI))).deriv isOpen_Ioo
    rw [riemannLiouvilleIntegrable_iff]
    exact (hx.rlIntegrable_deriv t htI hat).congr_fun
      (fun s hs ↦ by dsimp only; rw [hderiv hs]) measurableSet_Ioo
  caputoDeriv_eq t htI hat := by
    have hderiv : EqOn (deriv y) (deriv x) (Ioo a t) :=
      (hxy.symm.mono (Ioo_subset_Icc_self.trans (hord.out haI htI))).deriv isOpen_Ioo
    rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv, ← caputoDeriv_def,
      hx.caputoDeriv_eq t htI hat, hxy htI]

/-- Pointwise congruence of `ODE.IsVolterraCaputoSolutionOn` on an order-connected interval $I$
containing $a$. -/
theorem IsVolterraCaputoSolutionOn.congr {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x y : ℝ → E} (hx : IsVolterraCaputoSolutionOn α a I Ω f x₀ x) (haI : a ∈ I)
    [hord : OrdConnected I] (hxy : EqOn x y I) :
    IsVolterraCaputoSolutionOn α a I Ω f x₀ y where
  continuousOn := hx.continuousOn.congr hxy.symm
  init := (hxy haI).symm.trans hx.init
  mapsTo := hx.mapsTo.congr hxy
  volterra_eq t htI hat := by
    rw [← hxy htI, hx.volterra_eq t htI hat]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦
      congrArg f (hxy (hord.out haI htI (Ioo_subset_Icc_self hs)))

end Definitions

section LinearProjection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear maps preserve Riemann–Liouville integrability. -/
theorem riemannLiouvilleIntegrable_comp_continuousLinearMap (L : E →L[ℝ] F) {α a t : ℝ}
    {g : ℝ → E} (hg : RiemannLiouvilleIntegrable α a g t) :
    RiemannLiouvilleIntegrable α a (L ∘ g) t := by
  rw [riemannLiouvilleIntegrable_iff] at hg ⊢
  exact (L.integrable_comp hg).congr (Filter.Eventually.of_forall fun s ↦ L.map_smul _ _)

/-- Continuous linear maps commute with `MeasureTheory.riemannLiouvilleIntegral` on Banach spaces
under Riemann–Liouville integrability. -/
theorem riemannLiouvilleIntegral_comp_continuousLinearMap [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {α a t : ℝ} {g : ℝ → E} (hg : RiemannLiouvilleIntegrable α a g t) :
    riemannLiouvilleIntegral α a (L ∘ g) t = L (riemannLiouvilleIntegral α a g t) := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← L.integral_comp_comm hg]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (L.map_smul _ _).symm

/-- Along an absolutely continuous curve $x : \mathbb{R} \to E$ on $[a, T]$ in a finite-dimensional
space $E$, any continuous linear map $L : E \to_L F$ into a Banach space $F$ commutes with the
Caputo derivative at every $t \in (a, T]$ where $\mathrm{deriv}\,x$ is Riemann–Liouville integrable
of order $1 - \alpha$. -/
theorem caputoDeriv_comp_continuousLinearMap [FiniteDimensional ℝ E] [CompleteSpace F]
    (L : E →L[ℝ] F) {α a T t : ℝ} {x : ℝ → E}
    (hac : AbsolutelyContinuousOnInterval x a T) (ht : t ∈ Ioc a T)
    (hint : RiemannLiouvilleIntegrable (1 - α) a (deriv x) t) :
    RiemannLiouvilleIntegrable (1 - α) a (deriv (L ∘ x)) t ∧
      caputoDeriv α a (L ∘ x) t = L (caputoDeriv α a x t) := by
  have haT : a ≤ T := ht.1.le.trans ht.2
  have hae : deriv (L ∘ x) =ᵐ[volume.restrict (Ioo a t)] L ∘ deriv x := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hs_mem
    have hs_uIcc : s ∈ uIcc a T := by
      rw [uIcc_of_le haT]; exact ⟨hs_mem.1.le, hs_mem.2.le.trans ht.2⟩
    exact (L.hasFDerivAt.comp_hasDerivAt s (hs hs_uIcc).hasDerivAt).deriv
  have hint_L : RiemannLiouvilleIntegrable (1 - α) a (L ∘ deriv x) t :=
    riemannLiouvilleIntegrable_comp_continuousLinearMap L hint
  have hint_comp : RiemannLiouvilleIntegrable (1 - α) a (deriv (L ∘ x)) t := by
    rw [riemannLiouvilleIntegrable_iff] at hint_L ⊢
    refine hint_L.congr ?_
    filter_upwards [hae] with s hs
    dsimp only [Function.comp_apply] at hs ⊢
    rw [← hs]
  refine ⟨hint_comp, ?_⟩
  rw [caputoDeriv_def, caputoDeriv_def,
    ← riemannLiouvilleIntegral_comp_continuousLinearMap L hint]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae] with s hs hmem
  dsimp only [Function.comp_apply] at hs ⊢
  rw [hs hmem]

/-- Semiconjugacy of `ODE.IsCaputoSolutionOn` under a continuous linear map $L : E \to_L F$
satisfying $L \circ f = g \circ L$. -/
theorem IsCaputoSolutionOn.comp_continuousLinearMap [FiniteDimensional ℝ E] [CompleteSpace F]
    {α a : ℝ} {I : Set ℝ} {Ω : Set E} {Ω' : Set F} {f : E → E} {g : F → F} {x₀ : E} {x : ℝ → E}
    (hx : IsCaputoSolutionOn α a I Ω f x₀ x) (L : E →L[ℝ] F) (hΩ : MapsTo L Ω Ω')
    (hcomm : ∀ z ∈ Ω, L (f z) = g (L z)) :
    IsCaputoSolutionOn α a I Ω' g (L x₀) (L ∘ x) where
  init := by simp [hx.init]
  mapsTo := hΩ.comp hx.mapsTo
  ac_on T hTI haT := L.lipschitzWith.comp_absolutelyContinuousOnInterval (hx.ac_on T hTI haT)
  rlIntegrable_deriv t htI hat :=
    (caputoDeriv_comp_continuousLinearMap L (hx.ac_on t htI hat.le) ⟨hat, le_rfl⟩
      (hx.rlIntegrable_deriv t htI hat)).1
  caputoDeriv_eq t htI hat := by
    rw [(caputoDeriv_comp_continuousLinearMap L (hx.ac_on t htI hat.le) ⟨hat, le_rfl⟩
      (hx.rlIntegrable_deriv t htI hat)).2, hx.caputoDeriv_eq t htI hat]
    exact hcomm (x t) (hx.mapsTo htI)

/-- Semiconjugacy of `ODE.IsVolterraCaputoSolutionOn` under a continuous linear map $L : E \to_L F$
when $f$ is continuous on $\Omega$, $a \in I$, and $I$ is order-connected. -/
theorem IsVolterraCaputoSolutionOn.comp_continuousLinearMap [CompleteSpace E] [CompleteSpace F]
    {α a : ℝ} {I : Set ℝ} {Ω : Set E} {Ω' : Set F} {f : E → E} {g : F → F} {x₀ : E} {x : ℝ → E}
    (hα : 0 < α) (hx : IsVolterraCaputoSolutionOn α a I Ω f x₀ x) (haI : a ∈ I)
    [hord : OrdConnected I] (hf : ContinuousOn f Ω) (L : E →L[ℝ] F) (hΩ : MapsTo L Ω Ω')
    (hcomm : ∀ z ∈ Ω, L (f z) = g (L z)) :
    IsVolterraCaputoSolutionOn α a I Ω' g (L x₀) (L ∘ x) where
  continuousOn := L.continuous.comp_continuousOn hx.continuousOn
  init := by simp [hx.init]
  mapsTo := hΩ.comp hx.mapsTo
  volterra_eq t htI hat := by
    have hsub : Icc a t ⊆ I := hord.out haI htI
    have hfx_cont : ContinuousOn (f ∘ x) (Icc a t) :=
      hf.comp (hx.continuousOn.mono hsub) (hx.mapsTo.mono_left hsub)
    have hint : RiemannLiouvilleIntegrable α a (f ∘ x) t := hfx_cont.riemannLiouvilleIntegrable hα
    dsimp only [Function.comp_apply]
    rw [hx.volterra_eq t htI hat, map_add,
      ← riemannLiouvilleIntegral_comp_continuousLinearMap L hint]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦
      hcomm (x s) (hx.mapsTo (hsub (Ioo_subset_Icc_self hs)))

end LinearProjection

/-! ### 2. Caputo-to-Volterra Duality and Uniqueness -/

section CaputoToVolterraAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fractional right-inversion for absolutely continuous curves in finite dimension**: for
$0 < \alpha < 1$ and any curve $x : \mathbb{R} \to E$ into a finite-dimensional real normed space
that is absolutely continuous on $[a, T]$ ($a \le T$), every $t \in [a, T]$ satisfies
$(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha x))(t) = x(t) - x(a)$. -/
theorem riemannLiouvilleIntegral_caputoDeriv_of_ac [FiniteDimensional ℝ E] {α a T t : ℝ}
    {x : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hac : AbsolutelyContinuousOnInterval x a T)
    (ht : t ∈ Icc a T) :
    riemannLiouvilleIntegral α a (caputoDeriv α a x) t = x t - x a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  · have haT : a ≤ T := ht.1.trans ht.2
    have hsub : uIcc a t ⊆ uIcc a T := by
      rw [uIcc_of_le ht.1, uIcc_of_le haT]; exact Icc_subset_Icc_right ht.2
    have hac_t : AbsolutelyContinuousOnInterval x a t := hac.mono hsub
    have hderiv_int : IntegrableOn (deriv x) (Ioo a t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp
        hac_t.intervalIntegrable_deriv_of_finiteDimensional
    let μ : Measure ℝ := volume.restrict (Ioo a t)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → E := S.indicator fun p ↦
      (((t - p.1) ^ (α - 1) / Real.Gamma α) *
        ((p.1 - p.2) ^ (-α) / Real.Gamma (1 - α))) • deriv x p.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) / Real.Gamma α :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (-α) / Real.Gamma (1 - α) :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      exact (hm1.mul hm2).aestronglyMeasurable.smul hderiv_int.1.comp_snd
    have hbeta_int : ∀ s ∈ Ioo a t, IntegrableOn
        (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) *
          ((τ - s) ^ (-α) / Real.Gamma (1 - α))) (Ioo s t) := fun s hs ↦ by
      have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := s) (q := t) (α := -α) (β := α - 1) (by linarith) (by linarith)
      have hb' : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * (τ - s) ^ (-α)) (Ioo s t) := by
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp (hb.congr fun τ hτ ↦ ?_)
        rw [uIoc_of_le hs.2.le] at hτ
        rw [abs_of_pos (sub_pos.mpr hτ.1), abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub, mul_comm]
      exact IntegrableOn.congr_fun (hb'.div_const (Real.Gamma α * Real.Gamma (1 - α)))
        (fun τ _ ↦ by ring) measurableSet_Ioo
    have hbeta_val : ∀ s ∈ Ioo a t,
        (∫ τ in Ioo s t, ((t - τ) ^ (α - 1) / Real.Gamma α) *
          ((τ - s) ^ (-α) / Real.Gamma (1 - α))) = 1 := fun s hs ↦ by
      have hpull : (∫ τ in Ioo s t, ((t - τ) ^ (α - 1) / Real.Gamma α) *
          ((τ - s) ^ (-α) / Real.Gamma (1 - α))) =
          (Real.Gamma (1 - α))⁻¹ * riemannLiouvilleIntegral α s (fun τ ↦ (τ - s) ^ (-α)) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα0 (by linarith) hs.2,
        show -α + 1 = 1 - α by ring, show α + -α + 1 = 1 by ring, show α + -α = 0 by ring,
        Real.Gamma_one, div_one, Real.rpow_zero, mul_one, inv_mul_cancel₀ hG1α.ne']
    have hK_int : IntegrableOn K (Ioo a t ×ˢ Ioo a t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub_s : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
        have hslice : Integrable ((Ioo s t).indicator fun τ ↦
            (((t - τ) ^ (α - 1) / Real.Gamma α) *
              ((τ - s) ^ (-α) / Real.Gamma (1 - α))) • deriv x s) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub_s]
          exact (hbeta_int s hs).smul_const (deriv x s)
        refine hslice.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases hst : s < τ
        · simp [K, S, hst, show τ ∈ Ioo s t from ⟨hst, hτ.2⟩]
        · simp [K, S, hst, show τ ∉ Ioo s t from fun h ↦ hst h.1]
      · refine hderiv_int.norm.mono' hK_meas.norm.prod_swap.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub_s : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq_s : (∫ τ, ‖K (τ, s)‖ ∂μ) =
            (∫ τ in Ioo s t, ((t - τ) ^ (α - 1) / Real.Gamma α) *
              ((τ - s) ^ (-α) / Real.Gamma (1 - α))) * ‖deriv x s‖ := by
          calc ∫ τ, ‖K (τ, s)‖ ∂μ
              = ∫ τ, (Ioo s t).indicator (fun τ ↦ (((t - τ) ^ (α - 1) / Real.Gamma α) *
                  ((τ - s) ^ (-α) / Real.Gamma (1 - α))) * ‖deriv x s‖) τ ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
                by_cases hst : s < τ
                · have htτ : 0 < t - τ := sub_pos.mpr hτ.2
                  have hτs : 0 < τ - s := sub_pos.mpr hst
                  simp [K, S, hst, indicator_of_mem (show τ ∈ Ioo s t from ⟨hst, hτ.2⟩), norm_smul,
                    abs_of_pos (Real.rpow_pos_of_pos htτ _),
                    abs_of_pos (Real.rpow_pos_of_pos hτs _), abs_of_pos hGα, abs_of_pos hG1α,
                    mul_assoc]
                · simp [K, S, hst, show τ ∉ Ioo s t from fun h ↦ hst h.1]
            _ = _ := by
                rw [integral_indicator measurableSet_Ioo,
                  Measure.restrict_restrict_of_subset hsub_s, integral_mul_const]
        rw [heq_s, hbeta_val s hs, one_mul]
    have hlhs : riemannLiouvilleIntegral α a (caputoDeriv α a x) t =
        ∫ τ in Ioo a t, ∫ s in Ioo a t, K (τ, s) := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hsub_τ : Ioo a τ ⊆ Ioo a t := Ioo_subset_Ioo_right hτ.2.le
      have hslice : (∫ s in Ioo a t, K (τ, s)) = ∫ s in Ioo a t, (Ioo a τ).indicator
          (fun s ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) •
            (((τ - s) ^ (-α) / Real.Gamma (1 - α)) • deriv x s)) s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases hst : s < τ
        · simp [K, S, hst, indicator_of_mem (show s ∈ Ioo a τ from ⟨hs.1, hst⟩), smul_smul]
        · simp [K, S, hst, show s ∉ Ioo a τ from fun h ↦ hst h.2]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub_τ,
        integral_smul, caputoDeriv_def, riemannLiouvilleIntegral_def]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [show (1 : ℝ) - α - 1 = -α by ring]
    have hrhs : (∫ s in Ioo a t, ∫ τ in Ioo a t, K (τ, s)) = x t - x a := by
      have h1 : (∫ s in Ioo a t, ∫ τ in Ioo a t, K (τ, s)) = ∫ s in Ioo a t, deriv x s := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hsub_s : Ioo s t ⊆ Ioo a t := Ioo_subset_Ioo_left hs.1.le
        have hslice : (∫ τ in Ioo a t, K (τ, s)) = ∫ τ in Ioo a t, (Ioo s t).indicator
            (fun τ ↦ (((t - τ) ^ (α - 1) / Real.Gamma α) *
              ((τ - s) ^ (-α) / Real.Gamma (1 - α))) • deriv x s) τ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
          by_cases hst : s < τ
          · simp [K, S, hst, indicator_of_mem (show τ ∈ Ioo s t from ⟨hst, hτ.2⟩)]
          · simp [K, S, hst, show τ ∉ Ioo s t from fun h ↦ hst h.1]
        rw [hslice, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset hsub_s, integral_smul_const, hbeta_val s hs, one_smul]
      rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
      exact hac_t.integral_deriv_eq_sub_of_finiteDimensional
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
    exact hrhs

/-- Every Caputo solution on an order-connected interval $I$ ($a \in I \subseteq [a, \infty)$) in a
finite-dimensional space $E$ is a Volterra fractional integral solution on $I$ (requiring zero
regularity on $f$ beyond the Caputo solution predicate itself). -/
theorem IsCaputoSolutionOn.isVolterraCaputoSolutionOn [FiniteDimensional ℝ E] {α a : ℝ}
    {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : IsCaputoSolutionOn α a I Ω f x₀ x)
    (haI : a ∈ I) [hord : OrdConnected I] (hI : I ⊆ Ici a) :
    IsVolterraCaputoSolutionOn α a I Ω f x₀ x where
  continuousOn := hx.continuousOn hI
  init := hx.init
  mapsTo := hx.mapsTo
  volterra_eq t htI hat := by
    have hac : AbsolutelyContinuousOnInterval x a t := hx.ac_on t htI hat
    have hinv := riemannLiouvilleIntegral_caputoDeriv_of_ac hα0 hα1 hac ⟨hat, le_rfl⟩
    have hcongr : riemannLiouvilleIntegral α a (caputoDeriv α a x) t =
        riemannLiouvilleIntegral α a (f ∘ x) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        hx.caputoDeriv_eq s (hord.out haI htI (Ioo_subset_Icc_self hs)) hs.1
    rw [hcongr, hx.init] at hinv
    exact eq_add_of_sub_eq' hinv.symm

/-- **Uniqueness of Volterra fractional integral solutions**: if $f : E \to E$ is locally Lipschitz
on $\Omega \subseteq E$ and $x, y$ are Volterra fractional integral solutions on an order-connected
interval $I$ ($a \in I \subseteq [a, \infty)$) with the same initial condition $x_0$, then
$x$ and $y$ agree on $I$. -/
theorem IsVolterraCaputoSolutionOn.eqOn {α a : ℝ} {I : Set ℝ} {Ω : Set E} {f : E → E} {x₀ : E}
    {x y : ℝ → E} (hα : 0 < α) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a I Ω f x₀ x)
    (hy : IsVolterraCaputoSolutionOn α a I Ω f x₀ y)
    (haI : a ∈ I) [hord : OrdConnected I] (hI : I ⊆ Ici a) :
    EqOn x y I := by
  intro T hTI
  have haT : a ≤ T := hI hTI
  rcases eq_or_lt_of_le haT with rfl | hat
  · exact hx.init.trans hy.init.symm
  · have hsub : Icc a T ⊆ I := hord.out haI hTI
    let K : Set E := x '' Icc a T ∪ y '' Icc a T
    have hK_comp : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn (hx.continuousOn.mono hsub)).union
        (isCompact_Icc.image_of_continuousOn (hy.continuousOn.mono hsub))
    have hK_sub : K ⊆ Ω := union_subset
      (image_subset_iff.mpr fun s hs ↦ hx.mapsTo (hsub hs))
      (image_subset_iff.mpr fun s hs ↦ hy.mapsTo (hsub hs))
    obtain ⟨L, hLip⟩ := (hf.mono hK_sub).exists_lipschitzOnWith_of_compact hK_comp
    let b : ℝ := T - a
    have hb : 0 < b := sub_pos.mpr hat
    let u : ℝ → ℝ := fun s ↦ ‖x (a + s) - y (a + s)‖
    have hu_cont : ContinuousOn u (Icc 0 b) := by
      have hmap : MapsTo (fun s : ℝ ↦ a + s) (Icc 0 b) (Icc a T) := fun s hs ↦
        ⟨by linarith [hs.1], by dsimp [b] at hs; linarith [hs.2]⟩
      exact (((hx.continuousOn.mono hsub).comp (continuous_const.add continuous_id).continuousOn
        hmap).sub ((hy.continuousOn.mono hsub).comp
          (continuous_const.add continuous_id).continuousOn hmap)).norm
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hstep : ∀ r ∈ Ioc 0 b,
        u r ≤ (0 : ℝ) * r ^ (α - 1) +
          ((L : ℝ) / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
      intro r hr
      have har : a + r ∈ Icc a T := ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
      have harI : a + r ∈ I := hsub har
      have hfx_cont : ContinuousOn (f ∘ x) (Icc a (a + r)) :=
        (hLip.continuousOn.mono subset_union_left).comp
          (hx.continuousOn.mono (Icc_subset_Icc_right har.2 |>.trans hsub))
          fun s hs ↦ mem_image_of_mem x ⟨hs.1, hs.2.trans har.2⟩
      have hfy_cont : ContinuousOn (f ∘ y) (Icc a (a + r)) :=
        (hLip.continuousOn.mono subset_union_right).comp
          (hy.continuousOn.mono (Icc_subset_Icc_right har.2 |>.trans hsub))
          fun s hs ↦ mem_image_of_mem y ⟨hs.1, hs.2.trans har.2⟩
      have hint_fx := hfx_cont.riemannLiouvilleIntegrable hα
      have hint_fy := hfy_cont.riemannLiouvilleIntegrable hα
      have hdiff : x (a + r) - y (a + r) =
          riemannLiouvilleIntegral α a (f ∘ x - f ∘ y) (a + r) := by
        rw [hx.volterra_eq (a + r) harI har.1, hy.volterra_eq (a + r) harI har.1,
          add_sub_add_left_eq_sub, riemannLiouvilleIntegral_sub hint_fx hint_fy]
      have hu_r : ContinuousOn u (Icc 0 r) := hu_cont.mono (Icc_subset_Icc_right hr.2)
      have hdom_u : IntegrableOn
          (fun s : ℝ ↦ ((L : ℝ) / Real.Gamma α) * ((r - s) ^ (α - 1) * u s)) (Ioo 0 r) := by
        have h := hu_r.riemannLiouvilleIntegrable hα
        rw [riemannLiouvilleIntegrable_iff] at h
        exact IntegrableOn.congr_fun (h.smul (L : ℝ))
          (fun s _ ↦ by dsimp only [Pi.smul_apply]; rw [smul_eq_mul, smul_eq_mul]; ring)
          measurableSet_Ioo
      have hdom_τ : IntegrableOn
          (fun τ : ℝ ↦ ((L : ℝ) / Real.Gamma α) * ((a + r - τ) ^ (α - 1) * u (τ - a)))
          (Ioo a (a + r)) := by
        have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr hdom_u
        have h2 : IntervalIntegrable
            (fun τ : ℝ ↦ ((L : ℝ) / Real.Gamma α) * ((r - (τ - a)) ^ (α - 1) * u (τ - a)))
            volume a (a + r) := by
          simpa only [zero_add, add_comm r a] using h1.comp_sub_right a
        exact IntegrableOn.congr_fun
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le har.1).mp h2)
          (fun τ _ ↦ by rw [show r - (τ - a) = a + r - τ by ring]) measurableSet_Ioo
      have hnorm_le : u r ≤
          ∫ τ in Ioo a (a + r),
            ((L : ℝ) / Real.Gamma α) * ((a + r - τ) ^ (α - 1) * u (τ - a)) := by
        dsimp only [u]
        rw [hdiff, riemannLiouvilleIntegral_def]
        refine norm_integral_le_of_norm_le hdom_τ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hpos : 0 < a + r - τ := sub_pos.mpr hτ.2
        have hτ_mem : τ ∈ Icc a T := ⟨hτ.1.le, hτ.2.le.trans har.2⟩
        have hlip_τ : ‖f (x τ) - f (y τ)‖ ≤ (L : ℝ) * ‖x τ - y τ‖ := by
          simpa only [dist_eq_norm] using
            hLip.dist_le_mul (x τ) (Or.inl (mem_image_of_mem x hτ_mem))
              (y τ) (Or.inr (mem_image_of_mem y hτ_mem))
        dsimp only [Pi.sub_apply, Function.comp_apply]
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _),
          abs_of_pos hGα, show a + (τ - a) = τ by ring]
        calc (a + r - τ) ^ (α - 1) / Real.Gamma α * ‖f (x τ) - f (y τ)‖
            ≤ (a + r - τ) ^ (α - 1) / Real.Gamma α * ((L : ℝ) * ‖x τ - y τ‖) :=
              mul_le_mul_of_nonneg_left hlip_τ (by positivity)
          _ = (L : ℝ) / Real.Gamma α * ((a + r - τ) ^ (α - 1) * ‖x τ - y τ‖) := by ring
      have hcov : (∫ τ in Ioo a (a + r),
          ((L : ℝ) / Real.Gamma α) * ((a + r - τ) ^ (α - 1) * u (τ - a))) =
          ((L : ℝ) / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * u s := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le har.1]
        congr 1
        have hcomp := intervalIntegral.integral_comp_sub_right
          (fun s ↦ (r - s) ^ (α - 1) * u s) a (a := a) (b := a + r)
        simp only [sub_self, add_sub_cancel_left] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun τ _ ↦ by
          rw [show r - (τ - a) = a + r - τ by ring]
      rw [zero_mul, zero_add, ← hcov]
      exact hnorm_le
    have hgron := fractional_gronwall_rpow_mittagLeffler (β := α) (γ := α) (b := b) (c := 0)
      (w := (L : ℝ) / Real.Gamma α) (u := u) (g := fun _ ↦ (L : ℝ) / Real.Gamma α)
      hα hα le_rfl (fun s _ ↦ norm_nonneg _) (hu_cont.intervalIntegrable_of_Icc hb.le)
      (fun _ _ ↦ div_nonneg L.val_nonneg hGα.le) (monotoneOn_const) hstep ⟨hb, le_rfl⟩ le_rfl
    simp only [zero_mul] at hgron
    have hu0 : u b = 0 := le_antisymm hgron (norm_nonneg _)
    have hxb : x T = y T := sub_eq_zero.mp (norm_eq_zero.mp (by simpa [u, b] using hu0))
    exact hxb

/-- **Uniqueness of Caputo solutions** in finite dimension: if $0 < \alpha < 1$, $f : E \to E$ is
locally Lipschitz on $\Omega \subseteq E$, and $x, y$ are Caputo solutions on an order-connected
interval $I$ ($a \in I \subseteq [a, \infty)$) with the same initial state $x_0$, then $x$ and $y$
agree on $I$. -/
theorem IsCaputoSolutionOn.eqOn [FiniteDimensional ℝ E] {α a : ℝ} {I : Set ℝ} {Ω : Set E}
    {f : E → E} {x₀ : E} {x y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hf : LocallyLipschitzOn Ω f)
    (hx : IsCaputoSolutionOn α a I Ω f x₀ x) (hy : IsCaputoSolutionOn α a I Ω f x₀ y)
    (haI : a ∈ I) [OrdConnected I] (hI : I ⊆ Ici a) :
    EqOn x y I :=
  (hx.isVolterraCaputoSolutionOn hα0 hα1 haI hI).eqOn hα0 hf
    (hy.isVolterraCaputoSolutionOn hα0 hα1 haI hI) haI hI

end CaputoToVolterraAndUniqueness

/-! ### 3. Volterra-to-Caputo Regularity and Equivalence -/

section VolterraRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_rpow_Ioo {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

private lemma integral_rpow_Ioo {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    (∫ u in Ioo 0 b, u ^ (α - 1)) = b ^ α / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma ae_eq_Ioo_split {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    (Ioo a b : Set ℝ) =ᵐ[volume] Ioo a c ∪ Ioo c b := by
  refine (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right hcb.le)
    (Ioo_subset_Ioo_left hac.le)), measure_empty], measure_mono_null (fun u ⟨hu, hnot⟩ ↦ ?_)
    (measure_singleton c)⟩).symm
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact hnot.1.elim (not_lt_of_ge · hu.1) (not_lt_of_ge · h)
  · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hu.2)

private lemma riemannLiouvilleIntegral_eq_u_sub {α a t : ℝ} {g : ℝ → E}
    (hat : a ≤ t) :
    riemannLiouvilleIntegral α a g t =
      (Real.Gamma α)⁻¹ • ∫ u in Ioo 0 (t - a), u ^ (α - 1) • g (t - u) := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  · rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
      ← intervalIntegral.integral_of_le (sub_pos.mpr hlt).le, ← intervalIntegral.integral_smul]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (Real.Gamma α)⁻¹ • (u ^ (α - 1) • g (t - u))) t (a := a) (b := t)
    simp only [sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [sub_sub_cancel, smul_smul, div_eq_inv_mul]

/-- Uniform $\alpha$-Hölder increment bound for a Riemann–Liouville integral of a continuous
bounded function $g$ on $[a, T]$ ($0 < \alpha < 1$, $\|g(s)\| \le M$). -/
theorem norm_riemannLiouvilleIntegral_sub_le_holder {α a T M : ℝ} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : ContinuousOn g (Icc a T))
    (hM_nn : 0 ≤ M) (hM : ∀ s ∈ Icc a T, ‖g s‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : a ≤ t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ‖riemannLiouvilleIntegral α a g t₂ - riemannLiouvilleIntegral α a g t₁‖ ≤
      (2 * M / Real.Gamma (α + 1)) * (t₂ - t₁) ^ α := by
  rcases eq_or_lt_of_le ht12 with rfl | hlt12
  · simp [Real.zero_rpow hα0.ne']
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGα1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rcases eq_or_lt_of_le ht₁ with h_eq | hat₁
  · subst h_eq
    rw [riemannLiouvilleIntegral_same, sub_zero]
    calc ‖riemannLiouvilleIntegral α a g t₂‖
        ≤ M * (t₂ - a) ^ α / Real.Gamma (α + 1) :=
          norm_riemannLiouvilleIntegral_le hα0 ht12 fun s hs ↦
            hM s ⟨hs.1.le, hs.2.le.trans ht₂⟩
      _ ≤ (2 * M / Real.Gamma (α + 1)) * (t₂ - a) ^ α := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr ht12) _))
            hGα1.le
  · have hat₂ : a < t₂ := hat₁.trans hlt12
    have hg_t₂ : ContinuousOn g (Icc a t₂) := hg.mono (Icc_subset_Icc_right ht₂)
    have hint2_full : IntegrableOn (fun s ↦ ((t₂ - s) ^ (α - 1) / Real.Gamma α) • g s)
        (Ioo a t₂) := hg_t₂.riemannLiouvilleIntegrable hα0
    have hint2_left : IntegrableOn (fun s ↦ ((t₂ - s) ^ (α - 1) / Real.Gamma α) • g s)
        (Ioo a t₁) := hint2_full.mono_set (Ioo_subset_Ioo_right ht12)
    have hint2_right : IntegrableOn (fun s ↦ ((t₂ - s) ^ (α - 1) / Real.Gamma α) • g s)
        (Ioo t₁ t₂) := hint2_full.mono_set (Ioo_subset_Ioo_left ht₁)
    have hint1_left : IntegrableOn (fun s ↦ ((t₁ - s) ^ (α - 1) / Real.Gamma α) • g s)
        (Ioo a t₁) := (hg_t₂.mono (Icc_subset_Icc_right ht12)).riemannLiouvilleIntegrable hα0
    have hsplit : riemannLiouvilleIntegral α a g t₂ =
        (∫ s in Ioo a t₁, ((t₂ - s) ^ (α - 1) / Real.Gamma α) • g s) +
          riemannLiouvilleIntegral α t₁ g t₂ := by
      rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
        setIntegral_congr_set (ae_eq_Ioo_split hat₁ hlt12),
        setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
          measurableSet_Ioo hint2_left hint2_right]
    have hdiff_eq : riemannLiouvilleIntegral α a g t₂ - riemannLiouvilleIntegral α a g t₁ =
        (∫ s in Ioo a t₁, (((t₂ - s) ^ (α - 1) - (t₁ - s) ^ (α - 1)) / Real.Gamma α) • g s) +
          riemannLiouvilleIntegral α t₁ g t₂ := by
      rw [hsplit]
      nth_rw 2 [riemannLiouvilleIntegral_def]
      rw [add_sub_right_comm, ← integral_sub hint2_left hint1_left]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [← sub_smul, sub_div]
    have h1 : IntegrableOn (fun s : ℝ ↦ (t₁ - s) ^ (α - 1)) (Ioo a t₁) := by
      have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hat₁).le).mpr
        (integrableOn_rpow_Ioo hα0 (sub_pos.mpr hat₁).le)
      have h' : IntervalIntegrable (fun s : ℝ ↦ (t₁ - s) ^ (α - 1)) volume a t₁ := by
        simpa only [sub_sub_cancel, sub_zero] using h.comp_sub_left t₁ |>.symm
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat₁.le).mp h'
    have h2 : IntegrableOn (fun s : ℝ ↦ (t₂ - s) ^ (α - 1)) (Ioo a t₁) := by
      have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hat₂).le).mpr
        (integrableOn_rpow_Ioo hα0 (sub_pos.mpr hat₂).le)
      have h' : IntervalIntegrable (fun s : ℝ ↦ (t₂ - s) ^ (α - 1)) volume a t₂ := by
        simpa only [sub_sub_cancel, sub_zero] using h.comp_sub_left t₂ |>.symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat₂.le).mp h').mono_set
        (Ioo_subset_Ioo_right ht12)
    have hdom_left : IntegrableOn
        (fun s : ℝ ↦ (M / Real.Gamma α) * ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)))
        (Ioo a t₁) := (h1.sub h2).const_mul _
    have hleft_le : ‖∫ s in Ioo a t₁,
        (((t₂ - s) ^ (α - 1) - (t₁ - s) ^ (α - 1)) / Real.Gamma α) • g s‖ ≤
        M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) := by
      have hint_val1 : (∫ s in Ioo a t₁, (t₁ - s) ^ (α - 1)) = (t₁ - a) ^ α / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat₁.le,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) t₁, sub_self,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα0.ne', sub_zero]
      have hint_val2 : (∫ s in Ioo a t₁, (t₂ - s) ^ (α - 1)) =
          ((t₂ - a) ^ α - (t₂ - t₁) ^ α) / α := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat₁.le,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) t₂,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel]
      have hrpow_sub : (t₁ - a) ^ α - ((t₂ - a) ^ α - (t₂ - t₁) ^ α) ≤ (t₂ - t₁) ^ α := by
        have hle : (t₁ - a) ^ α ≤ (t₂ - a) ^ α :=
          Real.rpow_le_rpow (sub_pos.mpr hat₁).le (by linarith) hα0.le
        linarith
      calc ‖∫ s in Ioo a t₁,
              (((t₂ - s) ^ (α - 1) - (t₁ - s) ^ (α - 1)) / Real.Gamma α) • g s‖
          ≤ ∫ s in Ioo a t₁,
              (M / Real.Gamma α) * ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)) := by
            refine norm_integral_le_of_norm_le hdom_left ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs1 : 0 < t₁ - s := sub_pos.mpr hs.2
            have hs2 : t₁ - s ≤ t₂ - s := by linarith
            have hrp : (t₂ - s) ^ (α - 1) ≤ (t₁ - s) ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos hs1 hs2 (by linarith)
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hGα,
              abs_of_nonpos (sub_nonpos.mpr hrp), neg_sub]
            calc ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)) / Real.Gamma α * ‖g s‖
                ≤ ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)) / Real.Gamma α * M :=
                  mul_le_mul_of_nonneg_left
                    (hM s ⟨hs.1.le, hs.2.le.trans (ht12.trans ht₂)⟩)
                    (div_nonneg (sub_nonneg.mpr hrp) hGα.le)
              _ = (M / Real.Gamma α) * ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)) := by ring
        _ = (M / Real.Gamma α) *
              (((t₁ - a) ^ α - ((t₂ - a) ^ α - (t₂ - t₁) ^ α)) / α) := by
            rw [integral_const_mul, integral_sub h1 h2, hint_val1, hint_val2, ← sub_div]
        _ ≤ (M / Real.Gamma α) * ((t₂ - t₁) ^ α / α) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow_sub hα0.le)
              (div_nonneg hM_nn hGα.le)
        _ = M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) := by
            rw [Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', hGα.ne']
    have hright_le : ‖riemannLiouvilleIntegral α t₁ g t₂‖ ≤
        M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) :=
      norm_riemannLiouvilleIntegral_le hα0 ht12 fun s hs ↦
        hM s ⟨ht₁.trans hs.1.le, hs.2.le.trans ht₂⟩
    rw [hdiff_eq]
    calc ‖(∫ s in Ioo a t₁, (((t₂ - s) ^ (α - 1) - (t₁ - s) ^ (α - 1)) / Real.Gamma α) • g s) +
            riemannLiouvilleIntegral α t₁ g t₂‖
        ≤ ‖∫ s in Ioo a t₁, (((t₂ - s) ^ (α - 1) - (t₁ - s) ^ (α - 1)) / Real.Gamma α) • g s‖ +
            ‖riemannLiouvilleIntegral α t₁ g t₂‖ := norm_add_le _ _
      _ ≤ M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) + M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) :=
          add_le_add hleft_le hright_le
      _ = (2 * M / Real.Gamma (α + 1)) * (t₂ - t₁) ^ α := by ring

/-- Uniform $\alpha$-Hölder bound on compact intervals for any Volterra fractional integral
solution when $f$ is continuous on $\Omega$. -/
theorem IsVolterraCaputoSolutionOn.norm_sub_le_holder {α a T M : ℝ}
    {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : ContinuousOn f Ω)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x)
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a T, ‖f (x t)‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : a ≤ t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ‖x t₂ - x t₁‖ ≤ (2 * M / Real.Gamma (α + 1)) * (t₂ - t₁) ^ α := by
  rw [hx.volterra_eq t₂ ⟨ht₁.trans ht12, ht₂⟩ (ht₁.trans ht12),
    hx.volterra_eq t₁ ⟨ht₁, ht12.trans ht₂⟩ ht₁, add_sub_add_left_eq_sub]
  exact norm_riemannLiouvilleIntegral_sub_le_holder hα0 hα1
    (hf.comp hx.continuousOn hx.mapsTo) hM_nn hM ht₁ ht12 ht₂

/-- **Weighted fractional increment bound** for Volterra solutions on $[a, T]$ ($a < T$): if $f$ is
locally Lipschitz on $\Omega \subseteq E$, there exists a constant $C_T \ge 0$
such that $\|x(t_2) - x(t_1)\| \le \frac{C_T}{\alpha}\bigl((t_2 - a)^\alpha -
(t_1 - a)^\alpha\bigr)$ for all $a \le t_1 \le t_2 \le T$. -/
theorem IsVolterraCaputoSolutionOn.norm_sub_le_rpow_sub {α a T : ℝ}
    {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a < T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ t₁ t₂ : ℝ, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      ‖x t₂ - x t₁‖ ≤ (C_T / α) * ((t₂ - a) ^ α - (t₁ - a) ^ α) := by
  let K : Set E := x '' Icc a T
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hx.continuousOn
  have hK_sub : K ⊆ Ω := image_subset_iff.mpr hx.mapsTo
  obtain ⟨L, hLip⟩ := (hf.mono hK_sub).exists_lipschitzOnWith_of_compact hK_comp
  have hg_cont : ContinuousOn (f ∘ x) (Icc a T) :=
    hLip.continuousOn.comp hx.continuousOn (mapsTo_image x (Icc a T))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ t ∈ Icc a T, ‖f (x t)‖ ≤ M := fun t ht ↦ (hM₀ t ht).trans (le_max_left _ _)
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let C_T : ℝ := M * Real.mittagLeffler α α ((L : ℝ) * (T - a) ^ α)
  have hml_pos : 0 < Real.mittagLeffler α α ((L : ℝ) * (T - a) ^ α) :=
    Real.mittagLeffler_pos hα0 hα0
      (mul_nonneg L.val_nonneg (Real.rpow_nonneg (sub_pos.mpr haT).le _))
  have hCT_nn : 0 ≤ C_T := mul_nonneg hM_nn hml_pos.le
  have hq_bound : ∀ δ : ℝ, 0 < δ → δ < T - a → ∀ r ∈ Ioc 0 (T - a - δ),
      ‖x (a + r + δ) - x (a + r)‖ / δ ≤ C_T * r ^ (α - 1) := by
    intro δ hδ hδ_lt
    let b : ℝ := T - a - δ
    have hb : 0 < b := sub_pos.mpr hδ_lt
    let q : ℝ → ℝ := fun r ↦ ‖x (a + r + δ) - x (a + r)‖ / δ
    have hq_cont : ContinuousOn q (Icc 0 b) := by
      have hm1 : MapsTo (fun r : ℝ ↦ a + r + δ) (Icc 0 b) (Icc a T) := fun r hr ↦
        ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
      have hm2 : MapsTo (fun r : ℝ ↦ a + r) (Icc 0 b) (Icc a T) := fun r hr ↦
        ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
      exact ((hx.continuousOn.comp ((continuous_const.add continuous_id).add
        continuous_const).continuousOn hm1).sub
        (hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          hm2)).norm.div_const δ
    have hq_step : ∀ r ∈ Ioc 0 b,
        q r ≤ (M / Real.Gamma α) * r ^ (α - 1) +
          ((L : ℝ) / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * q s := by
      intro r hr
      have har : a + r ∈ Icc a T := ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
      have hard : a + r + δ ∈ Icc a T := ⟨by linarith [hr.1], by dsimp [b] at hr; linarith [hr.2]⟩
      have hx1 := hx.volterra_eq (a + r) har har.1
      have hx2 := hx.volterra_eq (a + r + δ) hard hard.1
      rw [riemannLiouvilleIntegral_eq_u_sub har.1, show a + r - a = r by ring] at hx1
      rw [riemannLiouvilleIntegral_eq_u_sub hard.1, show a + r + δ - a = r + δ by ring] at hx2
      let F₂ : ℝ → E := fun u ↦ u ^ (α - 1) • f (x (a + r + δ - u))
      let F₁ : ℝ → E := fun u ↦ u ^ (α - 1) • f (x (a + r - u))
      have hF₂_int : IntegrableOn F₂ (Ioo 0 (r + δ)) := by
        have hc : ContinuousOn (fun s ↦ f (x s)) (Icc a (a + r + δ)) :=
          hg_cont.mono (Icc_subset_Icc_right hard.2)
        have hrl := hc.riemannLiouvilleIntegrable hα0
        rw [riemannLiouvilleIntegrable_iff] at hrl
        have hcomp := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hard.1).mpr hrl).comp_sub_left
          (a + r + δ)
        have hcomp' : IntegrableOn
            (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • f (x (a + r + δ - u))) (Ioo 0 (r + δ)) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hr.1] : 0 ≤ r + δ)).mp
            (by simpa [show a + r + δ - a = r + δ by ring] using hcomp.symm)
        exact IntegrableOn.congr_fun (hcomp'.smul (Real.Gamma α))
          (fun u _ ↦ by
            dsimp only [F₂, Pi.smul_apply]; rw [smul_smul]; congr 1; field_simp [hGα.ne'])
          measurableSet_Ioo
      have hF₁_int : IntegrableOn F₁ (Ioo 0 r) := by
        have hc : ContinuousOn (fun s ↦ f (x s)) (Icc a (a + r)) :=
          hg_cont.mono (Icc_subset_Icc_right har.2)
        have hrl := hc.riemannLiouvilleIntegrable hα0
        rw [riemannLiouvilleIntegrable_iff] at hrl
        have hcomp := ((intervalIntegrable_iff_integrableOn_Ioo_of_le har.1).mpr hrl).comp_sub_left
          (a + r)
        have hcomp' : IntegrableOn
            (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • f (x (a + r - u))) (Ioo 0 r) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp
            (by simpa [show a + r - a = r by ring] using hcomp.symm)
        exact IntegrableOn.congr_fun (hcomp'.smul (Real.Gamma α))
          (fun u _ ↦ by
            dsimp only [F₁, Pi.smul_apply]; rw [smul_smul]; congr 1; field_simp [hGα.ne'])
          measurableSet_Ioo
      have hF₂_left : IntegrableOn F₂ (Ioo 0 r) :=
        hF₂_int.mono_set (Ioo_subset_Ioo_right (by linarith))
      have hF₂_right : IntegrableOn F₂ (Ioo r (r + δ)) :=
        hF₂_int.mono_set (Ioo_subset_Ioo_left hr.1.le)
      have hsplit_F₂ : (∫ u in Ioo 0 (r + δ), F₂ u) =
          (∫ u in Ioo 0 r, F₂ u) + ∫ u in Ioo r (r + δ), F₂ u := by
        rw [setIntegral_congr_set (ae_eq_Ioo_split hr.1 (by linarith : r < r + δ)),
          setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
            measurableSet_Ioo hF₂_left hF₂_right]
      have hdiff_x : x (a + r + δ) - x (a + r) =
          (Real.Gamma α)⁻¹ • ((∫ u in Ioo r (r + δ), F₂ u) + ∫ u in Ioo 0 r, (F₂ u - F₁ u)) := by
        rw [hx2, hx1, add_sub_add_left_eq_sub, ← smul_sub]
        congr 1
        change (∫ u in Ioo 0 (r + δ), F₂ u) - ∫ u in Ioo 0 r, F₁ u = _
        rw [hsplit_F₂, add_comm (∫ u in Ioo 0 r, F₂ u), add_sub_assoc,
          ← integral_sub hF₂_left hF₁_int]
      have htail_le : ‖∫ u in Ioo r (r + δ), F₂ u‖ ≤ M * r ^ (α - 1) * δ := by
        have hpt : ∀ u ∈ Ioo r (r + δ), ‖F₂ u‖ ≤ M * r ^ (α - 1) := fun u hu ↦ by
          have hu_pos : 0 < u := hr.1.trans hu.1
          have hrp : u ^ (α - 1) ≤ r ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hr.1 hu.1.le (by linarith)
          have hmem : a + r + δ - u ∈ Icc a T :=
            ⟨by linarith [hu.2], by dsimp [b] at hr; linarith [hu.1, hr.2]⟩
          dsimp only [F₂]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
          calc u ^ (α - 1) * ‖f (x (a + r + δ - u))‖
              ≤ r ^ (α - 1) * M :=
                mul_le_mul hrp (hM _ hmem) (norm_nonneg _) (Real.rpow_nonneg hr.1.le _)
            _ = M * r ^ (α - 1) := mul_comm _ _
        have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top (μ := volume)) hpt
        rw [Real.volume_real_Ioo_of_le (by linarith : r ≤ r + δ), add_sub_cancel_left] at hbd
        linarith
      have hhead_le : ‖∫ u in Ioo 0 r, (F₂ u - F₁ u)‖ ≤
          (L : ℝ) * δ * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * q s := by
        have hq_r : ContinuousOn q (Icc 0 r) := hq_cont.mono (Icc_subset_Icc_right hr.2)
        have hdom_s : IntegrableOn (fun s : ℝ ↦ (r - s) ^ (α - 1) * q s) (Ioo 0 r) := by
          have hrl := hq_r.riemannLiouvilleIntegrable hα0
          rw [riemannLiouvilleIntegrable_iff] at hrl
          exact IntegrableOn.congr_fun (hrl.smul (Real.Gamma α))
            (fun s _ ↦ by
              dsimp only [Pi.smul_apply]; rw [smul_eq_mul, smul_eq_mul]; field_simp [hGα.ne'])
            measurableSet_Ioo
        have hdom_u : IntegrableOn (fun u : ℝ ↦ ((L : ℝ) * δ) * (u ^ (α - 1) * q (r - u)))
            (Ioo 0 r) := by
          have h1 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mpr
            hdom_s).comp_sub_left r
          have h2 : IntegrableOn (fun u : ℝ ↦ (r - (r - u)) ^ (α - 1) * q (r - u)) (Ioo 0 r) :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp
              (by simpa [sub_self] using h1.symm)
          exact (IntegrableOn.congr_fun h2
            (fun u _ ↦ by rw [sub_sub_cancel]) measurableSet_Ioo).const_mul _
        have hle1 : ‖∫ u in Ioo 0 r, (F₂ u - F₁ u)‖ ≤
            ∫ u in Ioo 0 r, ((L : ℝ) * δ) * (u ^ (α - 1) * q (r - u)) := by
          refine norm_integral_le_of_norm_le hdom_u ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hm1 : a + r + δ - u ∈ Icc a T :=
            ⟨by linarith [hu.2, hδ], by dsimp [b] at hr; linarith [hu.1, hr.2]⟩
          have hm2 : a + r - u ∈ Icc a T :=
            ⟨by linarith [hu.2], by dsimp [b] at hr; linarith [hu.1, hr.2]⟩
          have hlip_u : ‖f (x (a + r + δ - u)) - f (x (a + r - u))‖ ≤
              (L : ℝ) * ‖x (a + r + δ - u) - x (a + r - u)‖ := by
            simpa only [dist_eq_norm] using
              hLip.dist_le_mul _ (mem_image_of_mem x hm1) _ (mem_image_of_mem x hm2)
          dsimp only [F₂, F₁, q]
          rw [← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
            show a + (r - u) + δ = a + r + δ - u by ring,
            show a + (r - u) = a + r - u by ring]
          calc u ^ (α - 1) * ‖f (x (a + r + δ - u)) - f (x (a + r - u))‖
              ≤ u ^ (α - 1) * ((L : ℝ) * ‖x (a + r + δ - u) - x (a + r - u)‖) :=
                mul_le_mul_of_nonneg_left hlip_u (Real.rpow_nonneg hu.1.le _)
            _ = ((L : ℝ) * δ) * (u ^ (α - 1) * (‖x (a + r + δ - u) - x (a + r - u)‖ / δ)) := by
                field_simp [hδ.ne']
        have hcov : (∫ u in Ioo 0 r, ((L : ℝ) * δ) * (u ^ (α - 1) * q (r - u))) =
            (L : ℝ) * δ * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * q s := by
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hr.1.le]
          congr 1
          have hcomp := intervalIntegral.integral_comp_sub_left
            (fun u ↦ u ^ (α - 1) * q (r - u)) r (a := 0) (b := r)
          simp only [sub_zero, sub_self] at hcomp
          rw [← hcomp]
          exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel]
        exact hle1.trans_eq hcov
      have hnorm_x : ‖x (a + r + δ) - x (a + r)‖ ≤
          (Real.Gamma α)⁻¹ * (M * r ^ (α - 1) * δ +
            (L : ℝ) * δ * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * q s) := by
        rw [hdiff_x, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hGα]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add htail_le hhead_le))
          (inv_nonneg.mpr hGα.le)
      dsimp only [q]
      rw [div_le_iff₀ hδ]
      calc ‖x (a + r + δ) - x (a + r)‖
          ≤ (Real.Gamma α)⁻¹ * (M * r ^ (α - 1) * δ +
              (L : ℝ) * δ * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * q s) := hnorm_x
        _ = ((M / Real.Gamma α) * r ^ (α - 1) +
              ((L : ℝ) / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * q s) * δ := by
            field_simp [hGα.ne']
    intro r hr
    have hgron := fractional_gronwall_rpow_mittagLeffler (β := α) (γ := α) (b := b)
      (c := M / Real.Gamma α) (w := (L : ℝ) / Real.Gamma α) (u := q)
      (g := fun _ ↦ (L : ℝ) / Real.Gamma α) hα0 hα0 (div_nonneg hM_nn hGα.le)
      (fun s _ ↦ div_nonneg (norm_nonneg _) hδ.le) (hq_cont.intervalIntegrable_of_Icc hb.le)
      (fun _ _ ↦ div_nonneg L.val_nonneg hGα.le) monotoneOn_const hq_step hr le_rfl
    have hsimp1 : M / Real.Gamma α * Real.Gamma α = M := div_mul_cancel₀ M hGα.ne'
    have hsimp2 : (L : ℝ) / Real.Gamma α * Real.Gamma α = (L : ℝ) := div_mul_cancel₀ _ hGα.ne'
    rw [hsimp1, hsimp2] at hgron
    have hmono : Real.mittagLeffler α α ((L : ℝ) * r ^ α) ≤
        Real.mittagLeffler α α ((L : ℝ) * (T - a) ^ α) :=
      mittagLeffler_mono_of_nonneg hα0 hα0 (mul_nonneg L.val_nonneg (Real.rpow_nonneg hr.1.le _))
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr.1.le (by linarith [hr.2, hδ]) hα0.le) L.val_nonneg)
    calc q r ≤ M * r ^ (α - 1) * Real.mittagLeffler α α ((L : ℝ) * r ^ α) := hgron
      _ ≤ M * r ^ (α - 1) * Real.mittagLeffler α α ((L : ℝ) * (T - a) ^ α) :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg hM_nn (Real.rpow_nonneg hr.1.le _))
      _ = C_T * r ^ (α - 1) := by ring
  have hinc_gt : ∀ t₁ t₂ : ℝ, a < t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      ‖x t₂ - x t₁‖ ≤ (C_T / α) * ((t₂ - a) ^ α - (t₁ - a) ^ α) := by
    intro t₁ t₂ hat₁ ht12 ht₂
    rcases eq_or_lt_of_le ht12 with rfl | hlt12
    · simp
    · have hN : ∀ n : ℕ, ‖x t₂ - x t₁‖ ≤
          (C_T / α) * ((t₂ - a) ^ α - (t₁ - a) ^ α) +
            C_T * ((t₁ - a) ^ (α - 1) - (t₂ - a) ^ (α - 1)) * ((t₂ - t₁) / ((n + 2 : ℕ) : ℝ)) := by
        intro n
        let N : ℕ := n + 2
        have hN_pos : 0 < (N : ℝ) := by positivity
        let δ : ℝ := (t₂ - t₁) / (N : ℝ)
        have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt12) hN_pos
        have hδ_lt : δ < T - a := by
          have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
          have : δ ≤ (t₂ - t₁) / 2 := div_le_div_of_nonneg_left (sub_pos.mpr hlt12).le two_pos h2
          linarith
        let τ : ℕ → ℝ := fun k ↦ t₁ + (k : ℝ) * δ
        have hτ0 : τ 0 = t₁ := by simp [τ]
        have hτN : τ N = t₂ := by
          dsimp [τ, δ]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
        have htel : x t₂ - x t₁ = ∑ k ∈ Finset.range N, (x (τ (k + 1)) - x (τ k)) := by
          rw [← hτ0, ← hτN]
          exact (Finset.sum_range_sub (fun k ↦ x (τ k)) N).symm
        have hstep_k : ∀ k ∈ Finset.range N,
            ‖x (τ (k + 1)) - x (τ k)‖ ≤
              (if k = 0 then C_T * (t₁ - a) ^ (α - 1) * δ
               else (C_T / α) * ((τ k - a) ^ α - (τ (k - 1) - a) ^ α)) := by
          intro k hk
          have hk_lt : k < N := Finset.mem_range.mp hk
          let r_k : ℝ := τ k - a
          have hr_k_pos : 0 < r_k := by
            dsimp [r_k, τ]; have : 0 ≤ (k : ℝ) * δ := by positivity
            linarith
          have hr_k_le : r_k ≤ T - a - δ := by
            dsimp [r_k, τ]
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_lt
            have hmul : ((k + 1 : ℕ) : ℝ) * δ ≤ t₂ - t₁ := by
              calc ((k + 1 : ℕ) : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδ_pos.le
                _ = t₂ - t₁ := mul_div_cancel₀ _ hN_pos.ne'
            have hcast : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
            linarith
          have hq_k := hq_bound δ hδ_pos hδ_lt r_k ⟨hr_k_pos, hr_k_le⟩
          have hrew1 : a + r_k + δ = τ (k + 1) := by dsimp [r_k, τ]; push_cast; ring
          have hrew2 : a + r_k = τ k := by dsimp [r_k]; ring
          rw [hrew1, hrew2, div_le_iff₀ hδ_pos] at hq_k
          split_ifs with hk0
          · subst hk0; simpa [r_k, τ] using hq_k
          · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hprev_pos : 0 < τ (k - 1) - a := by
              dsimp [τ]; have : 0 ≤ ((k - 1 : ℕ) : ℝ) * δ := by positivity
              linarith
            have hprev_eq : τ k - τ (k - 1) = δ := by
              dsimp [τ]; rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
            have hrpow_int : r_k ^ (α - 1) * δ ≤
                ((τ k - a) ^ α - (τ (k - 1) - a) ^ α) / α := by
              have hle_int : (∫ s in Ioo (τ (k - 1) - a) (τ k - a), r_k ^ (α - 1)) ≤
                  ∫ s in Ioo (τ (k - 1) - a) (τ k - a), s ^ (α - 1) := by
                have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1))
                    (Ioo (τ (k - 1) - a) (τ k - a)) := by
                  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_ |>.mono_set
                    Ioo_subset_Icc_self
                  exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (hprev_pos.trans_le hs.1).ne'
                refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hint_s
                  measurableSet_Ioo fun s hs ↦ ?_
                exact Real.rpow_le_rpow_of_nonpos (hprev_pos.trans hs.1) hs.2.le (by linarith)
              have hl : (∫ s in Ioo (τ (k - 1) - a) (τ k - a), r_k ^ (α - 1)) =
                  r_k ^ (α - 1) * δ := by
                rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [hprev_eq, hδ_pos]),
                  show (τ k - a) - (τ (k - 1) - a) = τ k - τ (k - 1) by ring, hprev_eq,
                  smul_eq_mul, mul_comm]
              have hr : (∫ s in Ioo (τ (k - 1) - a) (τ k - a), s ^ (α - 1)) =
                  ((τ k - a) ^ α - (τ (k - 1) - a) ^ α) / α := by
                rw [← integral_Ioc_eq_integral_Ioo,
                  ← intervalIntegral.integral_of_le (by linarith [hprev_eq, hδ_pos]),
                  integral_rpow (Or.inl (by linarith)), sub_add_cancel]
              rwa [hl, hr] at hle_int
            calc ‖x (τ (k + 1)) - x (τ k)‖ ≤ C_T * r_k ^ (α - 1) * δ := hq_k
              _ = C_T * (r_k ^ (α - 1) * δ) := mul_assoc _ _ _
              _ ≤ C_T * (((τ k - a) ^ α - (τ (k - 1) - a) ^ α) / α) :=
                  mul_le_mul_of_nonneg_left hrpow_int hCT_nn
              _ = (C_T / α) * ((τ k - a) ^ α - (τ (k - 1) - a) ^ α) := by ring
        have hlast_ge : C_T * (t₂ - a) ^ (α - 1) * δ ≤
            (C_T / α) * ((t₂ - a) ^ α - (τ (N - 1) - a) ^ α) := by
          have hN1 : 1 ≤ N := Nat.le_add_left 1 (n + 1)
          have hprev_pos : 0 < τ (N - 1) - a := by
            dsimp [τ]; have : 0 ≤ ((N - 1 : ℕ) : ℝ) * δ := by positivity
            linarith
          have hprev_eq : t₂ - τ (N - 1) = δ := by
            rw [← hτN]; dsimp [τ]; rw [Nat.cast_sub hN1, Nat.cast_one]; ring
          have hrpow_int : (t₂ - a) ^ (α - 1) * δ ≤
              ((t₂ - a) ^ α - (τ (N - 1) - a) ^ α) / α := by
            have hle_int : (∫ s in Ioo (τ (N - 1) - a) (t₂ - a), (t₂ - a) ^ (α - 1)) ≤
                ∫ s in Ioo (τ (N - 1) - a) (t₂ - a), s ^ (α - 1) := by
              have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1))
                  (Ioo (τ (N - 1) - a) (t₂ - a)) := by
                refine ContinuousOn.integrableOn_compact isCompact_Icc ?_ |>.mono_set
                  Ioo_subset_Icc_self
                exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (hprev_pos.trans_le hs.1).ne'
              refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hint_s
                measurableSet_Ioo fun s hs ↦ ?_
              exact Real.rpow_le_rpow_of_nonpos (hprev_pos.trans hs.1) hs.2.le (by linarith)
            have hl : (∫ s in Ioo (τ (N - 1) - a) (t₂ - a), (t₂ - a) ^ (α - 1)) =
                (t₂ - a) ^ (α - 1) * δ := by
              rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [hprev_eq, hδ_pos]),
                show (t₂ - a) - (τ (N - 1) - a) = t₂ - τ (N - 1) by ring, hprev_eq,
                smul_eq_mul, mul_comm]
            have hr : (∫ s in Ioo (τ (N - 1) - a) (t₂ - a), s ^ (α - 1)) =
                ((t₂ - a) ^ α - (τ (N - 1) - a) ^ α) / α := by
              rw [← integral_Ioc_eq_integral_Ioo,
                ← intervalIntegral.integral_of_le (by linarith [hprev_eq, hδ_pos]),
                integral_rpow (Or.inl (by linarith)), sub_add_cancel]
            rwa [hl, hr] at hle_int
          calc C_T * (t₂ - a) ^ (α - 1) * δ = C_T * ((t₂ - a) ^ (α - 1) * δ) := mul_assoc _ _ _
            _ ≤ C_T * (((t₂ - a) ^ α - (τ (N - 1) - a) ^ α) / α) :=
                mul_le_mul_of_nonneg_left hrpow_int hCT_nn
            _ = (C_T / α) * ((t₂ - a) ^ α - (τ (N - 1) - a) ^ α) := by ring
        have hsum_eval : (∑ k ∈ Finset.range N,
            (if k = 0 then C_T * (t₁ - a) ^ (α - 1) * δ
             else (C_T / α) * ((τ k - a) ^ α - (τ (k - 1) - a) ^ α))) =
            C_T * (t₁ - a) ^ (α - 1) * δ +
              (C_T / α) * ((τ (N - 1) - a) ^ α - (t₁ - a) ^ α) := by
          have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel (Nat.le_add_left 1 (n + 1))).symm
          rw [hN_eq, Finset.sum_range_succ']
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Finset.mul_sum]
          have htel_rpow := Finset.sum_range_sub (fun j ↦ (τ j - a) ^ α) (N - 1)
          rw [hτ0] at htel_rpow
          rw [htel_rpow]
          ring
        rw [htel]
        calc ‖∑ k ∈ Finset.range N, (x (τ (k + 1)) - x (τ k))‖
            ≤ ∑ k ∈ Finset.range N, ‖x (τ (k + 1)) - x (τ k)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range N,
                (if k = 0 then C_T * (t₁ - a) ^ (α - 1) * δ
                 else (C_T / α) * ((τ k - a) ^ α - (τ (k - 1) - a) ^ α)) :=
              Finset.sum_le_sum hstep_k
          _ = C_T * (t₁ - a) ^ (α - 1) * δ +
                (C_T / α) * ((τ (N - 1) - a) ^ α - (t₁ - a) ^ α) := hsum_eval
          _ ≤ (C_T / α) * ((t₂ - a) ^ α - (t₁ - a) ^ α) +
                C_T * ((t₁ - a) ^ (α - 1) - (t₂ - a) ^ (α - 1)) * δ := by
              linarith
      have htend : Tendsto (fun n : ℕ ↦ (C_T / α) * ((t₂ - a) ^ α - (t₁ - a) ^ α) +
          C_T * ((t₁ - a) ^ (α - 1) - (t₂ - a) ^ (α - 1)) * ((t₂ - t₁) / ((n + 2 : ℕ) : ℝ)))
          atTop (𝓝 ((C_T / α) * ((t₂ - a) ^ α - (t₁ - a) ^ α) + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hdiv : Tendsto (fun n : ℕ ↦ (t₂ - t₁) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          have h1 : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + 2 := by
            ext n; push_cast; rfl
          rw [h1]
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa only [mul_zero] using tendsto_const_nhds.mul hdiv
      rw [add_zero] at htend
      exact ge_of_tendsto' htend hN
  refine ⟨C_T, hCT_nn, fun t₁ t₂ ht₁ ht12 ht₂ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₁ with h_eq1 | hat₁
  · subst h_eq1
    rcases eq_or_lt_of_le ht12 with h_eq2 | hat₂
    · subst h_eq2; simp
    · have hlhs_tend : Tendsto (fun s ↦ ‖x t₂ - x s‖) (𝓝[Ioo a t₂] a) (𝓝 ‖x t₂ - x a‖) := by
        have hc : ContinuousWithinAt x (Icc a T) a := hx.continuousOn a ⟨le_rfl, haT.le⟩
        have hc' : ContinuousWithinAt x (Ioo a t₂) a :=
          hc.mono (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₂⟩)
        exact (continuousWithinAt_const.sub hc').norm
      have hrhs_tend : Tendsto (fun s ↦ (C_T / α) * ((t₂ - a) ^ α - (s - a) ^ α))
          (𝓝[Ioo a t₂] a) (𝓝 ((C_T / α) * ((t₂ - a) ^ α - (a - a) ^ α))) := by
        have hc : Continuous (fun s : ℝ ↦ (C_T / α) * ((t₂ - a) ^ α - (s - a) ^ α)) :=
          continuous_const.mul (continuous_const.sub
            ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hα0.le))
        exact hc.continuousWithinAt
      have hnhds_ne : (𝓝[Ioo a t₂] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hat₂.ne]
        exact ⟨le_rfl, hat₂.le⟩
      exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s (hs : s ∈ Ioo a t₂) ↦
          hinc_gt s t₂ hs.1 hs.2.le ht₂))
  · exact hinc_gt t₁ t₂ hat₁ ht12 ht₂

/-- Every Volterra fractional integral solution on $[a, T]$ ($a \le T$) with locally Lipschitz $f$
on $\Omega$ is absolutely continuous on $[a, T]$. -/
theorem IsVolterraCaputoSolutionOn.absolutelyContinuousOnInterval {α a T : ℝ}
    {Ω : Set E} {f : E → E} {x₀ : E} {x : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (haT : a ≤ T) (hf : LocallyLipschitzOn Ω f)
    (hx : IsVolterraCaputoSolutionOn α a (Icc a T) Ω f x₀ x) :
    AbsolutelyContinuousOnInterval x a T := by
  rcases eq_or_lt_of_le haT with rfl | hlt
  · exact .refl x a
  · obtain ⟨C_T, hCT_nn, hbound⟩ := hx.norm_sub_le_rpow_sub hα0 hα1 hlt hf
    let φ : ℝ → ℝ := fun t ↦ (C_T / α) * (t - a) ^ α
    have hφ_ac : AbsolutelyContinuousOnInterval φ a T := by
      have hφ_cont : ContinuousOn φ (uIcc a T) := by
        rw [uIcc_of_le haT]
        exact continuousOn_const.mul
          ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα0.le)
      have hφ_deriv : ∀ t ∈ Ioo (min a T) (max a T) \ (∅ : Set ℝ),
          HasDerivAt φ (C_T * (t - a) ^ (α - 1)) t := by
        intro t ht
        rw [min_eq_left haT, max_eq_right haT, sdiff_empty] at ht
        have hd := (((hasDerivAt_id' t).sub_const a).rpow_const
          (p := α) (Or.inl (sub_pos.mpr ht.1).ne')).const_mul (C_T / α)
        refine hd.congr_deriv ?_
        field_simp [hα0.ne']
      have hφ_int : IntervalIntegrable (fun t ↦ C_T * (t - a) ^ (α - 1)) volume a T := by
        have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (T - a) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact ((by simpa [sub_self] using h0.comp_sub_right a :
          IntervalIntegrable (fun t : ℝ ↦ (t - a) ^ (α - 1)) volume a T)).const_mul C_T
      exact hφ_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty hφ_deriv hφ_int
    rw [absolutelyContinuousOnInterval_iff] at hφ_ac ⊢
    intro ε hε
    obtain ⟨δ, hδ, hφ_δ⟩ := hφ_ac ε hε
    refine ⟨δ, hδ, fun P hP hlen ↦ (lt_of_le_of_lt ?_ (hφ_δ P hP hlen))⟩
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hp1, hp2⟩ := hP.1 i hi
    rw [uIcc_of_le haT] at hp1 hp2
    rcases le_total (P.2 i).1 (P.2 i).2 with h12 | h21
    · have hb := hbound (P.2 i).1 (P.2 i).2 hp1.1 h12 hp2.2
      have hsub_le : (P.2 i).1 - a ≤ (P.2 i).2 - a := sub_le_sub_right h12 a
      have hφ_le : 0 ≤ φ (P.2 i).2 - φ (P.2 i).1 := by
        dsimp only [φ]
        rw [← mul_sub]
        exact mul_nonneg (div_nonneg hCT_nn hα0.le)
          (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hp1.1) hsub_le hα0.le))
      rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg hφ_le]
      simpa [φ, mul_sub] using hb
    · have hb := hbound (P.2 i).2 (P.2 i).1 hp2.1 h21 hp1.2
      have hsub_le : (P.2 i).2 - a ≤ (P.2 i).1 - a := sub_le_sub_right h21 a
      have hφ_le : 0 ≤ φ (P.2 i).1 - φ (P.2 i).2 := by
        dsimp only [φ]
        rw [← mul_sub]
        exact mul_nonneg (div_nonneg hCT_nn hα0.le)
          (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hp2.1) hsub_le hα0.le))
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg hφ_le]
      simpa [φ, mul_sub] using hb

end VolterraRegularity

end ODE
