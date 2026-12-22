module

public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Circle.MapLift
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import PaperLib.Dynamics.Circle.VectorField
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.Deriv.AddCircle
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Smooth Expanding Circle Maps, Global Inverse Branches, and Multiplier Rigidity

Smooth ($C^r$, $1 \le r \le \omega$) expanding endomorphisms of `UnitAddCircle`, their quotient
derivatives and distortion extrema (`circleDeriv`, `circleMinExpansion`, `circleMaxDeriv`),
global $C^r$ real inverse branches (`expandingCircleLiftInv`, `expandingBranch`), arbitrary-$C^r$
circle diffeomorphisms from lifts (`diffeomorphOfCircleLift`), smooth conjugacy
(`IsSmoothlyConjugateCircleMap`) with degree-$+1$ normalization and affine conjugacy to
`circleMulMap`, fixed-point multiplier rigidity, and real-analytic non-linearizable witnesses.

## Main declarations

- `Dynamics.IsExpandingCircleMap`, `Dynamics.expandingDeg`: $C^r$ ($1 \le r$) expanding circle
  maps, regularity monotonicity, smooth lift extraction, openness, surjectivity, degree $\ge 2$,
  and closure under composition and iteration.
- `Dynamics.circleDeriv`, `Dynamics.circleMinExpansion`, `Dynamics.circleMaxDeriv`: quotient
  derivatives on `UnitAddCircle`, chain rule for compositions/iterates, and compact minimum/maximum
  derivative bounds.
- `Dynamics.expandingCircleLiftInv`, `Dynamics.expandingBranch`: global $C^r$ inverse lifts on
  $\mathbb{R}$, degree equivariance, exponential contraction bounds, and shifted inverse branches.
- `Dynamics.diffeomorphOfCircleLift`, `Dynamics.IsSmoothlyConjugateCircleMap`: circle
  diffeomorphisms of arbitrary regularity $r \ne 0$, smooth conjugacy equivalence relation,
  degree-$+1$ lift normalization, affine conjugacy to `circleMulMap`, and fixed-point multiplier
  rigidity.
- `Dynamics.isExpandingCircleMap_circleMulMap`, `Dynamics.not_isExpandingCircleMap_id`,
  `Dynamics.sinCosExpandingMap`, `Dynamics.isExpandingCircleMap_sinCosExpandingMap`,
  `Dynamics.not_isSmoothlyConjugate_sinCosExpandingMap`: linear, identity, and real-analytic
  non-linearizable witnesses.

## References

* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function Set
open scoped ContDiff Manifold Topology

section ExpandingDefinitions

private lemma differentiable_of_one_lt_deriv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) :
    Differentiable ℝ F := fun t ↦ by
  by_contra hnd
  have h0 := deriv_zero_of_not_differentiableAt hnd
  linarith [hderiv t]

private lemma contDiff_circleMapLift_of_contMDiff {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) r f) : ContDiff ℝ r (circleMapLift f) :=
  have hF := isCircleMapLift_circleMapLift hf.continuous
  AddCircle.contDiff_of_comp_coe_eq (funext fun t ↦ (hF.semiconj t).symm) hF.continuous_lift hf

private lemma contDiff_rightInverse_of_strictMono {r : ℕ∞ω} (hr : r ≠ 0) {F G : ℝ → ℝ}
    (hF : ContDiff ℝ r F) (hsm : StrictMono F) (hFG : RightInverse G F)
    (hpos : ∀ x : ℝ, 0 < deriv F x) : ContDiff ℝ r G := by
  rw [contDiff_iff_contDiffAt]
  intro y
  set a := G y
  have hFa : ContDiffAt ℝ r F a := hF.contDiffAt
  have hda : HasDerivAt F (deriv F a) a := ((hF.differentiable hr) a).hasDerivAt
  have hF' : HasFDerivAt F
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv F a) (hpos a).ne') :
        ℝ →L[ℝ] ℝ) a := hda.hasFDerivAt_equiv (hpos a).ne'
  have hloc : ContDiffAt ℝ r (hFa.localInverse hF' hr) (F a) := hFa.to_localInverse hF' hr
  have hev_right : ∀ᶠ z in 𝓝 (F a), F (hFa.localInverse hF' hr z) = z :=
    (hFa.hasStrictFDerivAt hF' hr).eventually_right_inverse
  have hev_eq : hFa.localInverse hF' hr =ᶠ[𝓝 (F a)] G := by
    filter_upwards [hev_right] with z hz
    exact hsm.injective (hz.trans (hFG z).symm)
  rw [← hFG y]
  exact hloc.congr_of_eventuallyEq hev_eq.symm

/-- A circle map $f : \mathbb{S} \to \mathbb{S}$ is a $C^r$ expanding circle map ($1 \le r$)
if it is `ContMDiff 𝓘(ℝ) 𝓘(ℝ) r` and admits a continuous lift $F$ with $F'(x) > 1$ everywhere. -/
def IsExpandingCircleMap (r : ℕ∞ω) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  (1 : ℕ∞ω) ≤ r ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ) r f ∧
    ∃ F : ℝ → ℝ, IsCircleMapLift F f ∧ ∀ x : ℝ, 1 < deriv F x

/-- Definitional equality for `Dynamics.IsExpandingCircleMap`. -/
lemma isExpandingCircleMap_def (r : ℕ∞ω) (f : UnitAddCircle → UnitAddCircle) :
    IsExpandingCircleMap r f = ((1 : ℕ∞ω) ≤ r ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ) r f ∧
      ∃ F : ℝ → ℝ, IsCircleMapLift F f ∧ ∀ x : ℝ, 1 < deriv F x) := by rfl

/-- Characterization of `Dynamics.IsExpandingCircleMap`. -/
@[simp, grind =] lemma isExpandingCircleMap_iff (r : ℕ∞ω) (f : UnitAddCircle → UnitAddCircle) :
    IsExpandingCircleMap r f ↔ (1 : ℕ∞ω) ≤ r ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ) r f ∧
      ∃ F : ℝ → ℝ, IsCircleMapLift F f ∧ ∀ x : ℝ, 1 < deriv F x := by rfl

/-- Positive integer degree of an expanding circle map, defined as `(circleMapDegree f).toNat`. -/
noncomputable def expandingDeg (f : UnitAddCircle → UnitAddCircle) : ℕ :=
  (circleMapDegree f).toNat

/-- Definitional equality for `Dynamics.expandingDeg`. -/
lemma expandingDeg_def (f : UnitAddCircle → UnitAddCircle) :
    expandingDeg f = (circleMapDegree f).toNat := by rfl

/-- Pointwise evaluation of `Dynamics.expandingDeg`. -/
@[simp, grind =] lemma expandingDeg_apply (f : UnitAddCircle → UnitAddCircle) :
    expandingDeg f = (circleMapDegree f).toNat := by rfl

namespace IsExpandingCircleMap

/-- A $C^r$ expanding circle map has regularity at least $1$. -/
theorem one_le {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    (1 : ℕ∞ω) ≤ r := hf.1

/-- The regularity exponent of a $C^r$ expanding circle map is nonzero. -/
theorem ne_zero {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    r ≠ 0 := (zero_lt_one.trans_le hf.1).ne'

/-- Manifold differentiability of order $r$ for a $C^r$ expanding circle map. -/
theorem contMDiff {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) r f := hf.2.1

/-- Manifold differentiability of order $1$ for any expanding circle map. -/
theorem contMDiff_one {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f :=
  hf.contMDiff.of_le hf.one_le

/-- Monotonicity in regularity: for $1 \le r_1 \le r_2$, $C^{r_2}$-expansion implies
$C^{r_1}$-expansion. -/
theorem mono_regularity {r₁ r₂ : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hr₁ : (1 : ℕ∞ω) ≤ r₁)
    (hr : r₁ ≤ r₂) (hf : IsExpandingCircleMap r₂ f) : IsExpandingCircleMap r₁ f :=
  ⟨hr₁, hf.contMDiff.of_le hr, hf.2.2⟩

/-- Every $C^r$ expanding circle map is continuous. -/
theorem continuous {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    Continuous f := hf.contMDiff.continuous

/-- Any continuous lift of a $C^r$ expanding circle map is `ContDiff ℝ r`. -/
theorem contDiff_of_isCircleMapLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) : ContDiff ℝ r F :=
  AddCircle.contDiff_of_comp_coe_eq (funext fun x ↦ (hF.semiconj x).symm) hF.continuous_lift
    hf.contMDiff

/-- Every continuous lift of an expanding circle map satisfies $F'(x) > 1$ everywhere. -/
theorem one_lt_deriv_of_isCircleMapLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (x : ℝ) :
    1 < deriv F x := by
  obtain ⟨F₀, hF₀, hderiv₀⟩ := hf.2.2
  obtain ⟨k, hk⟩ := hF.exists_int_sub_eq_of_isCircleMapLift hF₀
  have hfun : F = fun t ↦ F₀ t + (k : ℝ) := funext hk
  rw [hfun, deriv_add_const (f := F₀)]
  exact hderiv₀ x

/-- Every $C^r$ expanding circle map admits a $C^r$ lift $F$ with $F'(x) > 1$ everywhere. -/
theorem exists_lift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    ∃ F : ℝ → ℝ, ContDiff ℝ r F ∧ IsCircleMapLift F f ∧ ∀ x : ℝ, 1 < deriv F x := by
  obtain ⟨F, hF, hderiv⟩ := hf.2.2
  exact ⟨F, hf.contDiff_of_isCircleMapLift hF, hF, hderiv⟩

/-- The canonical lift `circleMapLift f` of a $C^r$ expanding circle map is `ContDiff ℝ r`. -/
theorem contDiff_circleMapLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : ContDiff ℝ r (circleMapLift f) :=
  hf.contDiff_of_isCircleMapLift (isCircleMapLift_circleMapLift hf.continuous)

/-- The canonical lift `circleMapLift f` of an expanding circle map satisfies $F'(x) > 1$. -/
theorem one_lt_deriv_circleMapLift {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (x : ℝ) : 1 < deriv (circleMapLift f) x :=
  hf.one_lt_deriv_of_isCircleMapLift (isCircleMapLift_circleMapLift hf.continuous) x

end IsExpandingCircleMap

private lemma sub_le_sub_of_one_lt_deriv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x)
    {x y : ℝ} (hxy : x ≤ y) : y - x ≤ F y - F x := by
  have hdiff := differentiable_of_one_lt_deriv hderiv
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt
      (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdiff t).hasDerivAt)
    have hmul : deriv F c * (y - x) = F y - F x := by
      rw [hc]
      exact div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    nlinarith [hderiv c, sub_pos.mpr hlt]

/-- Any function $F : \mathbb{R} \to \mathbb{R}$ with $F'(x) > 1$ everywhere is strictly
monotone. -/
theorem strictMono_of_one_lt_deriv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) : StrictMono F :=
  fun x y hxy ↦ by linarith [sub_le_sub_of_one_lt_deriv hderiv hxy.le]

/-- Any function $F : \mathbb{R} \to \mathbb{R}$ with $F'(x) > 1$ everywhere is bijective on
$\mathbb{R}$. -/
theorem bijective_of_one_lt_deriv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) : Bijective F := by
  have hcont := (differentiable_of_one_lt_deriv hderiv).continuous
  have htop : Tendsto F atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 (b - F 0),
    fun x hx ↦ by
      linarith [sub_le_sub_of_one_lt_deriv hderiv ((le_max_left _ _).trans hx),
        (le_max_right 0 (b - F 0)).trans hx]⟩
  have hbot : Tendsto F atBot atBot := tendsto_atBot_atBot.mpr fun b ↦ ⟨min 0 (b - F 0),
    fun x hx ↦ by
      linarith [sub_le_sub_of_one_lt_deriv hderiv (hx.trans (min_le_left _ _)),
        hx.trans (min_le_right 0 (b - F 0))]⟩
  exact ⟨(strictMono_of_one_lt_deriv hderiv).injective, hcont.surjective htop hbot⟩

namespace IsExpandingCircleMap

/-- Every expanding circle map is surjective on `UnitAddCircle`. -/
theorem surjective {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    Surjective f := by
  obtain ⟨F, -, hF, hderiv⟩ := hf.exists_lift
  intro z
  induction z using QuotientAddGroup.induction_on with | H y =>
  obtain ⟨x, hx⟩ := (bijective_of_one_lt_deriv hderiv).2 y
  exact ⟨(x : UnitAddCircle), by rw [← hF.semiconj x, hx]⟩

/-- Every expanding circle map is an open map on `UnitAddCircle`. -/
theorem isOpenMap {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) :
    IsOpenMap f := by
  obtain ⟨F, -, hF, hderiv⟩ := hf.exists_lift
  let e : ℝ ≃ₜ ℝ := ((strictMono_of_one_lt_deriv hderiv).orderIsoOfSurjective F
    (bijective_of_one_lt_deriv hderiv).2).toHomeomorph
  intro U hU
  have himg : f '' U = ((↑) : ℝ → UnitAddCircle) ''
      (e '' (((↑) : ℝ → UnitAddCircle) ⁻¹' U)) := by
    ext y
    simp only [mem_image, mem_preimage]
    refine ⟨fun ⟨z, hzU, hzy⟩ ↦ ?_, fun ⟨_, ⟨x, hxU, rfl⟩, hy⟩ ↦
      ⟨(x : UnitAddCircle), hxU, (hF.semiconj x).symm.trans hy⟩⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨e x, ⟨x, hzU, rfl⟩, (hF.semiconj x).trans hzy⟩
  rw [himg]
  exact QuotientAddGroup.isOpenMap_coe _
    (e.isOpenMap _ (hU.preimage (AddCircle.continuous_mk' 1)))

/-- Every expanding circle map has topological degree at least $2$. -/
theorem circleMapDegree_ge_two {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : 2 ≤ circleMapDegree f := by
  obtain ⟨F, hF_cd, hF, hderiv⟩ := hf.exists_lift
  have hdiff : Differentiable ℝ F := hF_cd.differentiable hf.ne_zero
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope F (deriv F) zero_lt_one
    (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdiff t).hasDerivAt)
  rw [sub_zero, div_one] at hc
  have h1 : (1 : ℝ) < (circleMapDegree f : ℝ) := by
    calc (1 : ℝ) < deriv F c := hderiv c
      _ = F 1 - F 0 := hc
      _ = (circleLiftDegree F : ℝ) := hF.sub_zero_eq_circleLiftDegree
      _ = (circleMapDegree f : ℝ) := by rw [← hF.circleMapDegree_eq]
  have h1_int : (1 : ℤ) < circleMapDegree f := by exact_mod_cast h1
  omega

/-- Every expanding circle map satisfies $2 \le \mathrm{expandingDeg}(f)$. -/
theorem two_le_expandingDeg {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : 2 ≤ expandingDeg f := by
  have := hf.circleMapDegree_ge_two; rw [expandingDeg_def]; omega

/-- For an expanding circle map, `(expandingDeg f : ℤ) = circleMapDegree f`. -/
theorem coe_expandingDeg {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : (expandingDeg f : ℤ) = circleMapDegree f := by
  have := hf.circleMapDegree_ge_two; rw [expandingDeg_def]; omega

/-- Composition of two $C^r$ expanding circle maps is a $C^r$ expanding circle map. -/
theorem comp {r : ℕ∞ω} {f g : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (hg : IsExpandingCircleMap r g) :
    IsExpandingCircleMap r (f ∘ g) := by
  obtain ⟨F, hF_cd, hF, hF_deriv⟩ := hf.exists_lift
  obtain ⟨G, hG_cd, hG, hG_deriv⟩ := hg.exists_lift
  refine ⟨hf.one_le, hf.contMDiff.comp hg.contMDiff, F ∘ G, hF.comp hG, fun x ↦ ?_⟩
  have hFd := (hF_cd.differentiable hf.ne_zero) (G x)
  have hGd := (hG_cd.differentiable hg.ne_zero) x
  rw [(hFd.hasDerivAt.comp x hGd.hasDerivAt).deriv]
  nlinarith [hF_deriv (G x), hG_deriv x]

/-- Every positive iterate $f^n$ ($n \ge 1$) of a $C^r$ expanding circle map is $C^r$ expanding. -/
theorem iterate {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {n : ℕ} (hn : 1 ≤ n) : IsExpandingCircleMap r (f^[n]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [Function.iterate_succ]; exact (ih (Nat.le_add_left 1 k)).comp hf

end IsExpandingCircleMap

end ExpandingDefinitions

section CircleDerivativeAndBounds

/-- The derivative `deriv (circleMapLift f)` is $1$-periodic for any $f : \mathbb{S} \to
\mathbb{S}$. -/
theorem periodic_deriv_circleMapLift (f : UnitAddCircle → UnitAddCircle) :
    Periodic (deriv (circleMapLift f)) 1 := by
  classical
  by_cases hcont : Continuous f
  · obtain ⟨d, hd⟩ := (isCircleMapLift_circleMapLift hcont).exists_int_add_one
    intro x
    have hfun : (fun u : ℝ ↦ circleMapLift f (u + 1)) = fun u ↦ circleMapLift f u + (d : ℝ) :=
      funext hd
    calc deriv (circleMapLift f) (x + 1)
        = deriv (fun u : ℝ ↦ circleMapLift f (u + 1)) x :=
          (deriv_comp_add_const (circleMapLift f) 1 x).symm
      _ = deriv (fun u ↦ circleMapLift f u + (d : ℝ)) x := by rw [hfun]
      _ = deriv (circleMapLift f) x := deriv_add_const (f := circleMapLift f) (d : ℝ)
  · have hno : ¬ ∃ F : ℝ → ℝ, IsCircleMapLift F f := fun ⟨F, hF⟩ ↦ hcont hF.continuous_circleMap
    have hzero : circleMapLift f = 0 := by
      rw [circleMapLift_def]
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hno
    intro x; simp [hzero]

/-- Quotient derivative $p \mapsto F'(x)$ on `UnitAddCircle` induced by
`deriv (circleMapLift f)`. -/
noncomputable def circleDeriv (f : UnitAddCircle → UnitAddCircle) : UnitAddCircle → ℝ :=
  (periodic_deriv_circleMapLift f).lift

/-- Definitional equality for `Dynamics.circleDeriv`. -/
lemma circleDeriv_def (f : UnitAddCircle → UnitAddCircle) :
    circleDeriv f = (periodic_deriv_circleMapLift f).lift := by rfl

/-- Evaluation of `Dynamics.circleDeriv f` on a projected point `(x : UnitAddCircle)`. -/
@[simp, grind =] lemma circleDeriv_coe (f : UnitAddCircle → UnitAddCircle) (x : ℝ) :
    circleDeriv f (x : UnitAddCircle) = deriv (circleMapLift f) x :=
  (periodic_deriv_circleMapLift f).lift_coe x

/-- For any continuous lift $F$ of $f$, `circleDeriv f (x : UnitAddCircle)` agrees with
`deriv F x`. -/
theorem eq_deriv_of_isCircleMapLift {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (x : ℝ) : circleDeriv f (x : UnitAddCircle) = deriv F x := by
  have hL := isCircleMapLift_circleMapLift hF.continuous_circleMap
  obtain ⟨k, hk⟩ := hL.exists_int_sub_eq_of_isCircleMapLift hF
  have hfun : circleMapLift f = fun u ↦ F u + (k : ℝ) := funext hk
  rw [circleDeriv_coe, hfun, deriv_add_const (f := F) (k : ℝ)]

/-- The quotient derivative of the identity map on `UnitAddCircle` is identically $1$. -/
@[simp] theorem circleDeriv_id (p : UnitAddCircle) : circleDeriv id p = 1 := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [eq_deriv_of_isCircleMapLift isCircleMapLift_id x, deriv_id]

/-- Chain rule for `Dynamics.circleDeriv` under composition of $C^1$ circle maps. -/
theorem circleDeriv_comp {f g : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 g) (p : UnitAddCircle) :
    circleDeriv (f ∘ g) p = circleDeriv f (g p) * circleDeriv g p := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hG := isCircleMapLift_circleMapLift hg.continuous
  have hFd := ((contDiff_circleMapLift_of_contMDiff hf).differentiable one_ne_zero
    (circleMapLift g x))
  have hGd := ((contDiff_circleMapLift_of_contMDiff hg).differentiable one_ne_zero x)
  rw [eq_deriv_of_isCircleMapLift (hF.comp hG) x, (hFd.hasDerivAt.comp x hGd.hasDerivAt).deriv,
    ← hG.semiconj x, circleDeriv_coe, circleDeriv_coe]

/-- Continuity of `Dynamics.circleDeriv f` for any $C^1$ circle map $f$. -/
theorem continuous_circleDeriv_of_contMDiff {f : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) : Continuous (circleDeriv f) :=
  continuous_coinduced_dom.mpr (contDiff_circleMapLift_of_contMDiff hf).continuous_deriv_one

/-- Continuity of `Dynamics.circleDeriv f` for any expanding circle map $f$. -/
theorem continuous_circleDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : Continuous (circleDeriv f) :=
  continuous_circleDeriv_of_contMDiff hf.contMDiff_one

/-- For every expanding circle map $f$, `1 < circleDeriv f p` everywhere on `UnitAddCircle`. -/
theorem one_lt_circleDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (p : UnitAddCircle) : 1 < circleDeriv f p := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [circleDeriv_coe]; exact hf.one_lt_deriv_circleMapLift x

/-- Chain rule for iterates:
`circleDeriv (f^[n]) p = ∏ k ∈ Finset.range n, circleDeriv f (f^[k] p)`. -/
theorem circleDeriv_iterate {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n : ℕ) (p : UnitAddCircle) :
    circleDeriv (f^[n]) p = ∏ k ∈ Finset.range n, circleDeriv f (f^[k] p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Function.iterate_succ', mul_comm,
      circleDeriv_comp hf.contMDiff_one (hf.contMDiff_one.iterate n)]

/-- On a $C^1$ circle map $f$, `circleDeriv f p` coincides with `mfderiv 𝓘(ℝ) 𝓘(ℝ) f p 1`. -/
theorem circleDeriv_eq_mfderiv_one {f : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) (p : UnitAddCircle) :
    circleDeriv f p = mfderiv 𝓘(ℝ) 𝓘(ℝ) f p (1 : ℝ) := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hFd := ((contDiff_circleMapLift_of_contMDiff hf).differentiable one_ne_zero x).hasDerivAt
  have hmf := AddCircle.hasMFDerivAt_of_comp_coe_eq (funext fun t ↦ (hF.semiconj t).symm)
    hFd.hasFDerivAt
  rw [circleDeriv_coe, hmf.mfderiv]
  exact (one_smul ℝ (deriv (circleMapLift f) x)).symm

/-- Minimum expansion rate $\lambda_*(f) = \inf_{p \in \mathbb{S}} \mathrm{circleDeriv}(f)(p)$. -/
noncomputable def circleMinExpansion (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  sInf (Set.range (circleDeriv f))

/-- Definitional equality for `Dynamics.circleMinExpansion`. -/
lemma circleMinExpansion_def (f : UnitAddCircle → UnitAddCircle) :
    circleMinExpansion f = sInf (Set.range (circleDeriv f)) := by rfl

/-- Compactness attainment of `Dynamics.circleMinExpansion` for any expanding circle map. -/
theorem exists_circleDeriv_eq_circleMinExpansion {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) :
    ∃ p : UnitAddCircle, circleDeriv f p = circleMinExpansion f := by
  obtain ⟨m, hm⟩ :=
    (isCompact_range (continuous_circleDeriv hf)).exists_isLeast (Set.range_nonempty _)
  obtain ⟨p, hp⟩ := hm.1
  exact ⟨p, hp.trans (IsLeast.csInf_eq hm).symm⟩

/-- Every `circleDeriv f p` is bounded below by `circleMinExpansion f`. -/
theorem circleMinExpansion_le_circleDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (p : UnitAddCircle) :
    circleMinExpansion f ≤ circleDeriv f p :=
  csInf_le (isCompact_range (continuous_circleDeriv hf)).bddBelow ⟨p, rfl⟩

/-- Every lift derivative `deriv F x` is bounded below by `circleMinExpansion f`. -/
theorem circleMinExpansion_le_deriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (x : ℝ) :
    circleMinExpansion f ≤ deriv F x := by
  rw [← eq_deriv_of_isCircleMapLift hF x]
  exact circleMinExpansion_le_circleDeriv hf (x : UnitAddCircle)

/-- Strict expansion bound `1 < circleMinExpansion f` for every expanding circle map. -/
theorem one_lt_circleMinExpansion {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : 1 < circleMinExpansion f := by
  obtain ⟨p, hp⟩ := exists_circleDeriv_eq_circleMinExpansion hf
  rw [← hp]; exact one_lt_circleDeriv hf p

/-- Maximum derivative $\Lambda^*(f) = \sup_{p \in \mathbb{S}} \mathrm{circleDeriv}(f)(p)$. -/
noncomputable def circleMaxDeriv (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  sSup (Set.range (circleDeriv f))

/-- Definitional equality for `Dynamics.circleMaxDeriv`. -/
lemma circleMaxDeriv_def (f : UnitAddCircle → UnitAddCircle) :
    circleMaxDeriv f = sSup (Set.range (circleDeriv f)) := by rfl

/-- Compactness attainment of `Dynamics.circleMaxDeriv` for any expanding circle map. -/
theorem exists_circleDeriv_eq_circleMaxDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : ∃ p : UnitAddCircle, circleDeriv f p = circleMaxDeriv f := by
  obtain ⟨m, hm⟩ :=
    (isCompact_range (continuous_circleDeriv hf)).exists_isGreatest (Set.range_nonempty _)
  obtain ⟨p, hp⟩ := hm.1
  exact ⟨p, hp.trans (IsGreatest.csSup_eq hm).symm⟩

/-- Every `circleDeriv f p` is bounded above by `circleMaxDeriv f`. -/
theorem circleDeriv_le_circleMaxDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (p : UnitAddCircle) :
    circleDeriv f p ≤ circleMaxDeriv f :=
  le_csSup (isCompact_range (continuous_circleDeriv hf)).bddAbove ⟨p, rfl⟩

/-- Every lift derivative `deriv F x` is bounded above by `circleMaxDeriv f`. -/
theorem deriv_le_circleMaxDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (x : ℝ) :
    deriv F x ≤ circleMaxDeriv f := by
  rw [← eq_deriv_of_isCircleMapLift hF x]
  exact circleDeriv_le_circleMaxDeriv hf (x : UnitAddCircle)

/-- Ordering `circleMinExpansion f ≤ circleMaxDeriv f` for every expanding circle map. -/
theorem circleMinExpansion_le_circleMaxDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) : circleMinExpansion f ≤ circleMaxDeriv f :=
  (circleMinExpansion_le_circleDeriv hf 0).trans (circleDeriv_le_circleMaxDeriv hf 0)

end CircleDerivativeAndBounds

section GlobalInverseBranches

/-- Global real inverse of an expanding lift $F : \mathbb{R} \to \mathbb{R}$, given by
`Function.invFun F`. -/
noncomputable def expandingCircleLiftInv (F : ℝ → ℝ) : ℝ → ℝ := Function.invFun F

/-- Definitional equality for `Dynamics.expandingCircleLiftInv`. -/
lemma expandingCircleLiftInv_def (F : ℝ → ℝ) :
    expandingCircleLiftInv F = Function.invFun F := by rfl

/-- Left-inverse law `expandingCircleLiftInv F (F x) = x` when $F'(x) > 1$ everywhere. -/
theorem leftInverse_expandingCircleLiftInv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) :
    LeftInverse (expandingCircleLiftInv F) F :=
  Function.leftInverse_invFun (bijective_of_one_lt_deriv hderiv).1

/-- Right-inverse law `F (expandingCircleLiftInv F y) = y` when $F'(x) > 1$ everywhere. -/
theorem rightInverse_expandingCircleLiftInv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) :
    RightInverse (expandingCircleLiftInv F) F :=
  Function.rightInverse_invFun (bijective_of_one_lt_deriv hderiv).2

/-- Characterization `expandingCircleLiftInv F y = x ↔ F x = y` when $F'(x) > 1$ everywhere. -/
theorem expandingCircleLiftInv_apply_eq {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x)
    {x y : ℝ} : expandingCircleLiftInv F y = x ↔ F x = y :=
  ⟨fun h ↦ h ▸ rightInverse_expandingCircleLiftInv hderiv y,
    fun h ↦ h ▸ leftInverse_expandingCircleLiftInv hderiv x⟩

/-- Degree equivariance `F⁻¹ (y + K) = F⁻¹ y + 1` whenever `F (x + 1) = F x + K`. -/
theorem expandingCircleLiftInv_add_degree {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x)
    {K : ℝ} (hper : ∀ x : ℝ, F (x + 1) = F x + K) (y : ℝ) :
    expandingCircleLiftInv F (y + K) = expandingCircleLiftInv F y + 1 :=
  (expandingCircleLiftInv_apply_eq hderiv).mpr
    (by rw [hper, rightInverse_expandingCircleLiftInv hderiv y])

/-- Integer-multiple degree equivariance `F⁻¹ (y + k * K) = F⁻¹ y + k` whenever
`F (x + 1) = F x + K`. -/
theorem expandingCircleLiftInv_add_mul_degree {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x)
    {K : ℝ} (hper : ∀ x : ℝ, F (x + 1) = F x + K) (y : ℝ) (k : ℤ) :
    expandingCircleLiftInv F (y + k * K) = expandingCircleLiftInv F y + k := by
  refine (expandingCircleLiftInv_apply_eq hderiv).mpr ?_
  have hmul : F (expandingCircleLiftInv F y + k * 1) = F (expandingCircleLiftInv F y) + k * K :=
    AddCircle.lift_add_int_mul (T := 1) hper (expandingCircleLiftInv F y) k
  simpa only [mul_one] using hmul.trans (by rw [rightInverse_expandingCircleLiftInv hderiv y])

/-- Differentiability and exact inverse derivative of `expandingCircleLiftInv F`. -/
theorem hasDerivAt_expandingCircleLiftInv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x)
    (y : ℝ) : HasDerivAt (expandingCircleLiftInv F) (deriv F (expandingCircleLiftInv F y))⁻¹ y := by
  have hdiff := differentiable_of_one_lt_deriv hderiv
  let e : ℝ ≃ₜ ℝ := ((strictMono_of_one_lt_deriv hderiv).orderIsoOfSurjective F
    (bijective_of_one_lt_deriv hderiv).2).toHomeomorph
  have he_eq : expandingCircleLiftInv F = ⇑e.symm := funext fun t ↦
    (expandingCircleLiftInv_apply_eq hderiv).mpr (e.apply_symm_apply t)
  have hcont : ContinuousAt (expandingCircleLiftInv F) y := by
    rw [he_eq]; exact e.symm.continuous.continuousAt
  exact HasDerivAt.of_local_left_inverse hcont (hdiff _).hasDerivAt
    (zero_lt_one.trans (hderiv _)).ne'
    (Eventually.of_forall (rightInverse_expandingCircleLiftInv hderiv))

/-- Pointwise derivative formula for `expandingCircleLiftInv F`. -/
theorem deriv_expandingCircleLiftInv {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) (y : ℝ) :
    deriv (expandingCircleLiftInv F) y = (deriv F (expandingCircleLiftInv F y))⁻¹ :=
  (hasDerivAt_expandingCircleLiftInv hderiv y).deriv

/-- Regularity preservation: if $F$ is `ContDiff ℝ r F` ($r \ne 0$) with $F'(x) > 1$ everywhere,
then `expandingCircleLiftInv F` is `ContDiff ℝ r`. -/
theorem contDiff_expandingCircleLiftInv {r : ℕ∞ω} (hr : r ≠ 0) {F : ℝ → ℝ}
    (hF : ContDiff ℝ r F) (hderiv : ∀ x : ℝ, 1 < deriv F x) :
    ContDiff ℝ r (expandingCircleLiftInv F) :=
  contDiff_rightInverse_of_strictMono hr hF (strictMono_of_one_lt_deriv hderiv)
    (rightInverse_expandingCircleLiftInv hderiv) fun x ↦ zero_lt_one.trans (hderiv x)

/-- Global contraction estimate: if $1 < \lambda \le F'(x)$ everywhere, then
$|F^{-1}(y_1) - F^{-1}(y_2)| \le \lambda^{-1} |y_1 - y_2|$. -/
theorem abs_expandingCircleLiftInv_sub_le {F : ℝ → ℝ} {lam : ℝ} (hlam : 1 < lam)
    (hderiv : ∀ x : ℝ, lam ≤ deriv F x) (y₁ y₂ : ℝ) :
    |expandingCircleLiftInv F y₁ - expandingCircleLiftInv F y₂| ≤ lam⁻¹ * |y₁ - y₂| := by
  have h1 : ∀ x : ℝ, 1 < deriv F x := fun x ↦ hlam.trans_le (hderiv x)
  have hdiff : ∀ y ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (expandingCircleLiftInv F) y :=
    fun y _ ↦ (hasDerivAt_expandingCircleLiftInv h1 y).differentiableAt
  have hbound : ∀ y ∈ (Set.univ : Set ℝ), ‖deriv (expandingCircleLiftInv F) y‖ ≤ lam⁻¹ := by
    intro y _
    rw [deriv_expandingCircleLiftInv h1 y, Real.norm_eq_abs, abs_inv,
      abs_of_pos (zero_lt_one.trans (h1 _))]
    exact inv_anti₀ (zero_lt_one.trans hlam) (hderiv _)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (mem_univ y₂) (mem_univ y₁)

/-- Global contraction estimate for `expandingCircleLiftInv F` with factor
`(circleMinExpansion f)⁻¹`. -/
theorem abs_expandingCircleLiftInv_sub_le_circleMinExpansion {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ}
    (hF : IsCircleMapLift F f) (y₁ y₂ : ℝ) :
    |expandingCircleLiftInv F y₁ - expandingCircleLiftInv F y₂| ≤
      (circleMinExpansion f)⁻¹ * |y₁ - y₂| :=
  abs_expandingCircleLiftInv_sub_le (one_lt_circleMinExpansion hf)
    (circleMinExpansion_le_deriv hf hF) y₁ y₂

/-- Commutation of inverse lifts with iteration: `(F^[n])⁻¹ = (F⁻¹)^[n]`. -/
theorem expandingCircleLiftInv_iterate {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) (n : ℕ) :
    expandingCircleLiftInv (F^[n]) = (expandingCircleLiftInv F)^[n] := by
  have hbij_n : Bijective (F^[n]) := (bijective_of_one_lt_deriv hderiv).iterate n
  have hright : ∀ k y, F^[k] ((expandingCircleLiftInv F)^[k] y) = y := fun k ↦ by
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        rightInverse_expandingCircleLiftInv hderiv, ih]
  ext y
  refine hbij_n.1 ?_
  rw [expandingCircleLiftInv_def, Function.invFun_eq (hbij_n.2 y), hright n y]

/-- Regularity preservation for iterated inverse lifts `(F^[n])⁻¹`. -/
theorem contDiff_expandingCircleLiftInv_iterate {r : ℕ∞ω} (hr : r ≠ 0) {F : ℝ → ℝ}
    (hF : ContDiff ℝ r F) (hderiv : ∀ x : ℝ, 1 < deriv F x) (n : ℕ) :
    ContDiff ℝ r (expandingCircleLiftInv (F^[n])) := by
  rw [expandingCircleLiftInv_iterate hderiv n]
  induction n with
  | zero => simpa using contDiff_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp (contDiff_expandingCircleLiftInv hr hF hderiv)

/-- Iterated contraction estimate `|(F^[n])⁻¹ y₁ - (F^[n])⁻¹ y₂| ≤ λ⁻¹ ^ n * |y₁ - y₂|`. -/
theorem abs_expandingCircleLiftInv_iterate_sub_le {F : ℝ → ℝ} {lam : ℝ} (hlam : 1 < lam)
    (hderiv : ∀ x : ℝ, lam ≤ deriv F x) (n : ℕ) (y₁ y₂ : ℝ) :
    |expandingCircleLiftInv (F^[n]) y₁ - expandingCircleLiftInv (F^[n]) y₂| ≤
      lam⁻¹ ^ n * |y₁ - y₂| := by
  have h1 : ∀ x : ℝ, 1 < deriv F x := fun x ↦ hlam.trans_le (hderiv x)
  rw [expandingCircleLiftInv_iterate h1 n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (abs_expandingCircleLiftInv_sub_le hlam hderiv _ _).trans
      (mul_le_mul_of_nonneg_left ih (inv_pos.mpr (zero_lt_one.trans hlam)).le)

/-- Iterated contraction estimate with factor `(circleMinExpansion f)⁻¹ ^ n`. -/
theorem abs_expandingCircleLiftInv_iterate_sub_le_circleMinExpansion {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ}
    (hF : IsCircleMapLift F f) (n : ℕ) (y₁ y₂ : ℝ) :
    |expandingCircleLiftInv (F^[n]) y₁ - expandingCircleLiftInv (F^[n]) y₂| ≤
      (circleMinExpansion f)⁻¹ ^ n * |y₁ - y₂| :=
  abs_expandingCircleLiftInv_iterate_sub_le (one_lt_circleMinExpansion hf)
    (circleMinExpansion_le_deriv hf hF) n y₁ y₂

/-- Degree-$K^n$ equivariance of the $n$-step inverse lift `(F^[n])⁻¹`. -/
theorem expandingCircleLiftInv_iterate_add_degree_pow {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (n : ℕ) (y : ℝ) :
    expandingCircleLiftInv (F^[n]) (y + (expandingDeg f : ℝ) ^ n) =
      expandingCircleLiftInv (F^[n]) y + 1 := by
  have hderiv : ∀ x : ℝ, 1 < deriv F x := hf.one_lt_deriv_of_isCircleMapLift hF
  have hFn := hF.iterate n
  have hdeg : (circleLiftDegree (F^[n]) : ℝ) = (expandingDeg f : ℝ) ^ n := by
    rw [hF.circleLiftDegree_iterate n, ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg]
    push_cast; rfl
  have hbij := (bijective_of_one_lt_deriv hderiv).iterate n
  refine hbij.1 ?_
  have hright : ∀ z, F^[n] (expandingCircleLiftInv (F^[n]) z) = z := fun z ↦ by
    rw [expandingCircleLiftInv_def]; exact Function.rightInverse_invFun hbij.2 z
  rw [hright, hFn.map_add_one_eq_add_degree, hdeg, hright]

/-- The $j$-th shifted inverse branch $x \mapsto (F^n)^{-1}(x + j)$ of $F^n$ on $\mathbb{R}$. -/
noncomputable def expandingBranch (F : ℝ → ℝ) (n : ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  expandingCircleLiftInv (F^[n]) (x + j)

/-- Definitional equality for `Dynamics.expandingBranch`. -/
lemma expandingBranch_def (F : ℝ → ℝ) (n : ℕ) (j : ℕ) :
    expandingBranch F n j = fun x ↦ expandingCircleLiftInv (F^[n]) (x + j) := by rfl

/-- Pointwise evaluation of `Dynamics.expandingBranch`. -/
@[simp, grind =] lemma expandingBranch_apply (F : ℝ → ℝ) (n : ℕ) (j : ℕ) (x : ℝ) :
    expandingBranch F n j x = expandingCircleLiftInv (F^[n]) (x + j) := by rfl

/-- Right-inverse property `F^[n] (expandingBranch F n j x) = x + j` on $\mathbb{R}$. -/
theorem iterate_expandingBranch {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) (n j : ℕ)
    (x : ℝ) : F^[n] (expandingBranch F n j x) = x + j := by
  have hbij := (bijective_of_one_lt_deriv hderiv).iterate n
  rw [expandingBranch_apply, expandingCircleLiftInv_def]
  exact Function.rightInverse_invFun hbij.2 (x + j)

/-- Circle projection right-inverse property `f^[n] (e (expandingBranch F n j x)) = e x`. -/
theorem coe_iterate_expandingBranch {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f) (n j : ℕ) (x : ℝ) :
    f^[n] ((expandingBranch F n j x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [← (hF.iterate n).semiconj (expandingBranch F n j x),
    iterate_expandingBranch (hf.one_lt_deriv_of_isCircleMapLift hF) n j x]
  simpa using UnitAddCircle.coe_add_int x j

/-- Smoothness (`ContDiff ℝ r`) of every shifted inverse branch `expandingBranch F n j`. -/
theorem contDiff_expandingBranch {r : ℕ∞ω} (hr : r ≠ 0) {F : ℝ → ℝ} (hF : ContDiff ℝ r F)
    (hderiv : ∀ x : ℝ, 1 < deriv F x) (n j : ℕ) : ContDiff ℝ r (expandingBranch F n j) :=
  (contDiff_expandingCircleLiftInv_iterate hr hF hderiv n).comp (contDiff_id.add contDiff_const)

/-- Strict monotonicity of every shifted inverse branch `expandingBranch F n j`. -/
theorem strictMono_expandingBranch {F : ℝ → ℝ} (hderiv : ∀ x : ℝ, 1 < deriv F x) (n j : ℕ) :
    StrictMono (expandingBranch F n j) := fun x y hxy ↦ by
  by_contra! hle
  have hFn := ((strictMono_of_one_lt_deriv hderiv).iterate n).monotone hle
  rw [iterate_expandingBranch hderiv, iterate_expandingBranch hderiv] at hFn
  linarith

/-- Uniform contraction bound for every shifted inverse branch `expandingBranch F n j`. -/
theorem abs_expandingBranch_sub_le {F : ℝ → ℝ} {lam : ℝ} (hlam : 1 < lam)
    (hderiv : ∀ x : ℝ, lam ≤ deriv F x) (n j : ℕ) (x₁ x₂ : ℝ) :
    |expandingBranch F n j x₁ - expandingBranch F n j x₂| ≤ lam⁻¹ ^ n * |x₁ - x₂| := by
  simpa [expandingBranch_apply] using
    abs_expandingCircleLiftInv_iterate_sub_le hlam hderiv n (x₁ + j) (x₂ + j)

/-- Uniform contraction bound for `expandingBranch F n j` with factor
`(circleMinExpansion f)⁻¹ ^ n`. -/
theorem abs_expandingBranch_sub_le_circleMinExpansion {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ}
    (hF : IsCircleMapLift F f) (n j : ℕ) (x₁ x₂ : ℝ) :
    |expandingBranch F n j x₁ - expandingBranch F n j x₂| ≤
      (circleMinExpansion f)⁻¹ ^ n * |x₁ - x₂| :=
  abs_expandingBranch_sub_le (one_lt_circleMinExpansion hf)
    (circleMinExpansion_le_deriv hf hF) n j x₁ x₂

end GlobalInverseBranches

section SmoothConjugacyAndRigidity

/-- Construct an orientation-preserving $C^r$ circle diffeomorphism in
`TauCeti.Diff 𝓘(ℝ) UnitAddCircle r` ($r \ne 0$) from a `ContDiff ℝ r` lift $F$ satisfying
$F(x + 1) = F(x) + 1$ and $F'(x) > 0$ for all $x \in \mathbb{R}$. -/
noncomputable def diffeomorphOfCircleLift (r : ℕ∞ω) (hr : r ≠ 0) (F : ℝ → ℝ)
    (hF : ContDiff ℝ r F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hpos : ∀ x : ℝ, 0 < deriv F x) : TauCeti.Diff 𝓘(ℝ) UnitAddCircle r :=
  let hF_diff : Differentiable ℝ F := hF.differentiable hr
  let hsm : StrictMono F := strictMono_of_deriv_pos hpos
  let φ₀ : UnitAddCircle → UnitAddCircle :=
    Function.Periodic.lift (f := fun x : ℝ ↦ (F x : UnitAddCircle)) fun x ↦ by
      dsimp; rw [hper, AddCircle.coe_add_period]
  let φ : UnitAddCircle ≃ₜ UnitAddCircle :=
    AddCircle.homeomorphOfLift φ₀ one_ne_zero hsm.injective hF.continuous hper fun _ ↦ rfl
  have hφ_coe : ∀ x : ℝ, φ (x : UnitAddCircle) = (F x : UnitAddCircle) := fun x ↦
    congrFun (AddCircle.coe_homeomorphOfLift (φ := φ₀) one_ne_zero hsm.injective hF.continuous
      hper fun _ ↦ rfl) x
  have hcont_symm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) r φ.symm := by
    obtain ⟨G, -, hFG, -, -⟩ := AddCircle.exists_lift_inverse (p := (1 : ℝ)) (q := (1 : ℝ))
      one_ne_zero (fun x ↦ (hF_diff x).hasDerivAt) hper fun x ↦ (hpos x).ne'
    have hψ_coe : ∀ y : ℝ, φ.symm (y : UnitAddCircle) = (G y : UnitAddCircle) := fun y ↦ by
      apply φ.injective; rw [φ.apply_symm_apply, hφ_coe (G y), hFG y]
    exact AddCircle.contMDiff_of_comp_coe_eq (funext hψ_coe)
      (contDiff_rightInverse_of_strictMono hr hF hsm hFG hpos)
  { toEquiv := φ.toEquiv
    contMDiff_toFun := AddCircle.contMDiff_of_comp_coe_eq (funext hφ_coe) hF
    contMDiff_invFun := hcont_symm }

/-- Pointwise evaluation of `Dynamics.diffeomorphOfCircleLift` on `(u : UnitAddCircle)`. -/
@[simp, grind =] lemma diffeomorphOfCircleLift_coe (r : ℕ∞ω) (hr : r ≠ 0) (F : ℝ → ℝ)
    (hF : ContDiff ℝ r F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hpos : ∀ x : ℝ, 0 < deriv F x) (u : ℝ) :
    diffeomorphOfCircleLift r hr F hF hper hpos (u : UnitAddCircle) = (F u : UnitAddCircle) := by
  dsimp only [diffeomorphOfCircleLift]
  exact congrFun
    (AddCircle.coe_homeomorphOfLift one_ne_zero (strictMono_of_deriv_pos hpos).injective
      hF.continuous hper fun _ ↦ rfl) u

/-- Two circle maps $f, g : \mathbb{S} \to \mathbb{S}$ are $C^r$ smoothly conjugate if there
exists $\varphi \in \mathrm{Diff}^r(\mathbb{S})$ satisfying $\varphi \circ f = g \circ \varphi$. -/
def IsSmoothlyConjugateCircleMap (r : ℕ∞ω) (f g : UnitAddCircle → UnitAddCircle) : Prop :=
  ∃ φ : TauCeti.Diff 𝓘(ℝ) UnitAddCircle r, φ ∘ f = g ∘ φ

/-- Definitional equality for `Dynamics.IsSmoothlyConjugateCircleMap`. -/
lemma isSmoothlyConjugateCircleMap_def (r : ℕ∞ω) (f g : UnitAddCircle → UnitAddCircle) :
    IsSmoothlyConjugateCircleMap r f g =
      ∃ φ : TauCeti.Diff 𝓘(ℝ) UnitAddCircle r, φ ∘ f = g ∘ φ := by rfl

/-- Characterization of `Dynamics.IsSmoothlyConjugateCircleMap`. -/
@[simp, grind =] lemma isSmoothlyConjugateCircleMap_iff (r : ℕ∞ω)
    (f g : UnitAddCircle → UnitAddCircle) :
    IsSmoothlyConjugateCircleMap r f g ↔
      ∃ φ : TauCeti.Diff 𝓘(ℝ) UnitAddCircle r, φ ∘ f = g ∘ φ := by rfl

namespace IsSmoothlyConjugateCircleMap

/-- Reflexivity of $C^r$ circle conjugacy. -/
theorem refl (r : ℕ∞ω) (f : UnitAddCircle → UnitAddCircle) : IsSmoothlyConjugateCircleMap r f f :=
  ⟨1, rfl⟩

/-- Symmetry of $C^r$ circle conjugacy. -/
theorem symm {r : ℕ∞ω} {f g : UnitAddCircle → UnitAddCircle}
    (h : IsSmoothlyConjugateCircleMap r f g) : IsSmoothlyConjugateCircleMap r g f := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, funext fun y ↦ ?_⟩
  have h' := congr_fun hφ (φ.symm y)
  simp only [comp_apply, Diffeomorph.apply_symm_apply] at h'
  exact (congr_arg φ.symm h'.symm).trans (φ.symm_apply_apply _)

/-- Transitivity of $C^r$ circle conjugacy. -/
theorem trans {r : ℕ∞ω} {f g h : UnitAddCircle → UnitAddCircle}
    (h₁ : IsSmoothlyConjugateCircleMap r f g) (h₂ : IsSmoothlyConjugateCircleMap r g h) :
    IsSmoothlyConjugateCircleMap r f h := by
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨φ₂ * φ₁, ?_⟩
  rw [Diffeomorph.coe_mul, comp_assoc, hφ₁, ← comp_assoc, hφ₂, comp_assoc]

/-- Regularity monotonicity for $C^r$ circle conjugacy ($r_1 \le r_2$). -/
theorem mono_regularity {r₁ r₂ : ℕ∞ω} {f g : UnitAddCircle → UnitAddCircle} (hr : r₁ ≤ r₂)
    (h : IsSmoothlyConjugateCircleMap r₂ f g) : IsSmoothlyConjugateCircleMap r₁ f g := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨{
    toEquiv := φ.toEquiv
    contMDiff_toFun := φ.contMDiff_toFun.of_le hr
    contMDiff_invFun := φ.contMDiff_invFun.of_le hr }, hφ⟩

end IsSmoothlyConjugateCircleMap

/-- Topological degree is invariant under $C^r$ circle conjugacy. -/
theorem circleMapDegree_eq_of_isSmoothlyConjugateCircleMap {r : ℕ∞ω}
    {f g : UnitAddCircle → UnitAddCircle} (hf : Continuous f) (hg : Continuous g)
    (h : IsSmoothlyConjugateCircleMap r f g) : circleMapDegree f = circleMapDegree g := by
  obtain ⟨φ, hφ⟩ := h
  have hcomp := congr_arg circleMapDegree hφ
  rw [circleMapDegree_comp φ.continuous hf, circleMapDegree_comp hg φ.continuous] at hcomp
  have hφ_lift := isCircleMapLift_circleMapLift φ.continuous
  have hdeg_pm := hφ_lift.circleLiftDegree_eq_one_or_neg_one_of_injective φ.injective
  rw [← hφ_lift.circleMapDegree_eq] at hdeg_pm
  rcases hdeg_pm with h1 | h1
  · rw [h1, one_mul, mul_one] at hcomp; exact hcomp
  · rw [h1] at hcomp; linarith

private noncomputable def negCircleDiffeo (r : ℕ∞ω) : TauCeti.Diff 𝓘(ℝ) UnitAddCircle r where
  toEquiv := ⟨(-·), (-·), neg_neg, neg_neg⟩
  contMDiff_toFun := contMDiff_neg 𝓘(ℝ) r
  contMDiff_invFun := contMDiff_neg 𝓘(ℝ) r

@[simp] private lemma negCircleDiffeo_apply (r : ℕ∞ω) (z : UnitAddCircle) :
    negCircleDiffeo r z = -z := rfl

private noncomputable def transCircleDiffeo (r : ℕ∞ω) (α : UnitAddCircle) :
    TauCeti.Diff 𝓘(ℝ) UnitAddCircle r where
  toEquiv := ⟨(· + α), (· - α), fun x ↦ add_sub_cancel_right x α, fun x ↦ sub_add_cancel x α⟩
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

@[simp] private lemma transCircleDiffeo_apply (r : ℕ∞ω) (α z : UnitAddCircle) :
    transCircleDiffeo r α z = z + α := rfl

/-- For $r \ne 0$, conjugacy to `circleMulMap K` is equivalent to conjugacy by a $C^r$ circle
diffeomorphism admitting a $C^r$ degree-$+1$ lift with strictly positive derivative. -/
theorem isSmoothlyConjugateCircleMap_circleMulMap_iff_pos {r : ℕ∞ω} (hr : r ≠ 0)
    (f : UnitAddCircle → UnitAddCircle) (K : ℕ) :
    IsSmoothlyConjugateCircleMap r f (circleMulMap K) ↔
      ∃ φ : TauCeti.Diff 𝓘(ℝ) UnitAddCircle r, φ ∘ f = circleMulMap K ∘ φ ∧
        ∃ Φ : ℝ → ℝ, ContDiff ℝ r Φ ∧ IsCircleMapLift Φ φ ∧
          (∀ x : ℝ, Φ (x + 1) = Φ x + 1) ∧ ∀ x : ℝ, 0 < deriv Φ x := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨φ, hφ, _⟩ ↦ ⟨φ, hφ⟩⟩
  obtain ⟨Φ, hΦ_cd, hΦ_coe, hcases⟩ := Diffeomorph.exists_addCircle_lift φ hr
  rcases hcases with ⟨hper, hpos⟩ | ⟨hper, hneg⟩
  · exact ⟨φ, hφ, Φ, hΦ_cd, ⟨hΦ_cd.continuous, fun x ↦ (hΦ_coe x).symm⟩, hper, hpos⟩
  · refine ⟨negCircleDiffeo r * φ, funext fun z ↦ ?_, -Φ, hΦ_cd.neg,
      ⟨hΦ_cd.neg.continuous, fun x ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hfz := congr_fun hφ z
      simp only [Diffeomorph.mul_apply, negCircleDiffeo_apply, comp_apply,
        circleMulMap_neg] at hfz ⊢
      rw [hfz]
    · simp only [Pi.neg_apply, AddCircle.coe_neg, Diffeomorph.mul_apply, negCircleDiffeo_apply,
        hΦ_coe x]
    · simp only [Pi.neg_apply, hper x]; ring
    · rw [deriv.neg]; exact neg_pos.mpr (hneg x)

/-- Exact conjugacy criterion for affine circle maps: $z \mapsto K z + c$ is $C^r$-conjugate to
$z \mapsto K z$ if and only if $K \ne 1 \vee c = 0$. -/
theorem isSmoothlyConjugateCircleMap_circleMulMap_add_const_iff (r : ℕ∞ω) (K : ℕ)
    (c : UnitAddCircle) :
    IsSmoothlyConjugateCircleMap r (fun z ↦ circleMulMap K z + c) (circleMulMap K) ↔
      K ≠ 1 ∨ c = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_cases hK : K = 1
    · right; subst hK
      have h0 := congr_fun hφ 0
      simp only [comp_apply, circleMulMap_one_left, zero_add] at h0
      exact φ.injective h0
    · exact Or.inl hK
  · rintro (hK | rfl)
    · rcases eq_or_ne K 0 with rfl | hK0
      · refine ⟨transCircleDiffeo r (-c), funext fun z ↦ ?_⟩
        simp
      · have hK2 : 2 ≤ K := by omega
        obtain ⟨c₀, rfl⟩ := QuotientAddGroup.mk_surjective c
        have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
          linarith
        let α : UnitAddCircle := ((c₀ / ((K : ℝ) - 1) : ℝ) : UnitAddCircle)
        refine ⟨transCircleDiffeo r α, funext fun z ↦ ?_⟩
        simp only [comp_apply, transCircleDiffeo_apply, circleMulMap_add]
        have hshift : (c₀ : UnitAddCircle) + α = circleMulMap K α := by
          dsimp only [α]
          rw [← AddCircle.coe_add, circleMulMap_coe]
          congr 1; field_simp [hK1_pos.ne']; ring
        rw [add_assoc, hshift]
    · simpa only [add_zero] using IsSmoothlyConjugateCircleMap.refl r (circleMulMap K)

/-- For $K \ge 2$ and any $c \in \mathbb{S}$, $z \mapsto K z + c$ is $C^r$-conjugate to
`circleMulMap K`. -/
theorem isSmoothlyConjugateCircleMap_circleMulMap_add_const {K : ℕ} (hK : 2 ≤ K) (r : ℕ∞ω)
    (c : UnitAddCircle) :
    IsSmoothlyConjugateCircleMap r (fun z ↦ circleMulMap K z + c) (circleMulMap K) :=
  (isSmoothlyConjugateCircleMap_circleMulMap_add_const_iff r K c).mpr (Or.inl (by omega))

/-- Multiplier invariance at fixed points under $C^r$ ($r \ge 1$) conjugacy. -/
theorem circleDeriv_eq_of_isSmoothlyConjugateCircleMap {r : ℕ∞ω} (hr : (1 : ℕ∞ω) ≤ r)
    {f g : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f)
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 g) (hconj : IsSmoothlyConjugateCircleMap r f g)
    {p : UnitAddCircle} (hp : f p = p) :
    ∃ q : UnitAddCircle, g q = q ∧ circleDeriv f p = circleDeriv g q := by
  obtain ⟨φ, hφ⟩ := hconj
  have hφ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 φ := φ.contMDiff_toFun.of_le hr
  have hφs1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 φ.symm := φ.contMDiff_invFun.of_le hr
  have hcomp_id : circleDeriv (⇑φ.symm ∘ ⇑φ) p = 1 := by
    have hfun : (⇑φ.symm ∘ ⇑φ : UnitAddCircle → UnitAddCircle) = id := funext φ.symm_apply_apply
    rw [hfun, circleDeriv_id]
  rw [circleDeriv_comp hφs1 hφ1 p] at hcomp_id
  have hφ_ne : circleDeriv φ p ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hcomp_id; exact zero_ne_one hcomp_id
  have hderiv_eq : circleDeriv (⇑φ ∘ f) p = circleDeriv (g ∘ ⇑φ) p := congr_arg (circleDeriv · p) hφ
  rw [circleDeriv_comp hφ1 hf p, circleDeriv_comp hg hφ1 p, hp,
    mul_comm (circleDeriv φ p)] at hderiv_eq
  refine ⟨φ p, ?_, mul_right_cancel₀ hφ_ne hderiv_eq⟩
  have hfp := congr_fun hφ p
  simp only [comp_apply, hp] at hfp
  exact hfp.symm

/-- Fixed-point multiplier obstruction: if $f$ is $C^r$-conjugate ($r \ge 1$) to `circleMulMap K`
and fixes $p \in \mathbb{S}$, then `circleDeriv f p = K`. -/
theorem circleDeriv_eq_of_isSmoothlyConjugateCircleMap_circleMulMap {r : ℕ∞ω} (hr : (1 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) {K : ℕ}
    (hconj : IsSmoothlyConjugateCircleMap r f (circleMulMap K)) {p : UnitAddCircle}
    (hp : f p = p) : circleDeriv f p = (K : ℝ) := by
  have hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (circleMulMap K) :=
    AddCircle.contMDiff_of_comp_coe_eq (funext fun x ↦ circleMulMap_coe K x)
      (contDiff_const.mul contDiff_id)
  obtain ⟨q, -, hq⟩ := circleDeriv_eq_of_isSmoothlyConjugateCircleMap hr hf hg hconj hp
  rw [hq]
  induction q using QuotientAddGroup.induction_on with | H x =>
  have hlift : IsCircleMapLift (fun t : ℝ ↦ (K : ℝ) * t) (circleMulMap K) :=
    ⟨continuous_const.mul continuous_id, fun t ↦ (circleMulMap_coe K t).symm⟩
  rw [eq_deriv_of_isCircleMapLift hlift x]
  simp

/-- Fixed-point multiplier obstruction specialized to an expanding circle map and its degree
`(circleMapDegree f).toNat`. -/
theorem circleDeriv_eq_deg_of_isSmoothlyConjugateCircleMap {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hconj : IsSmoothlyConjugateCircleMap r f (circleMulMap (circleMapDegree f).toNat))
    {p : UnitAddCircle} (hp : f p = p) :
    circleDeriv f p = ((circleMapDegree f).toNat : ℝ) :=
  circleDeriv_eq_of_isSmoothlyConjugateCircleMap_circleMulMap hf.one_le hf.contMDiff_one hconj hp

end SmoothConjugacyAndRigidity

section Witnesses

/-- Every `circleMulMap m` has constant quotient derivative $m$. -/
@[simp] theorem circleDeriv_circleMulMap (m : ℕ) (p : UnitAddCircle) :
    circleDeriv (circleMulMap m) p = (m : ℝ) := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  have hlift : IsCircleMapLift (fun t : ℝ ↦ (m : ℝ) * t) (circleMulMap m) :=
    ⟨continuous_const.mul continuous_id, fun t ↦ (circleMulMap_coe m t).symm⟩
  rw [eq_deriv_of_isCircleMapLift hlift x]
  simp

/-- Positive witness: `circleMulMap m` is $C^r$ expanding for $m \ge 2$ and $r \ge 1$. -/
theorem isExpandingCircleMap_circleMulMap {m : ℕ} (hm : 2 ≤ m) (r : ℕ∞ω) (hr : 1 ≤ r) :
    IsExpandingCircleMap r (circleMulMap m) := by
  refine ⟨hr, AddCircle.contMDiff_of_comp_coe_eq (funext fun x ↦ circleMulMap_coe m x)
      (contDiff_const.mul contDiff_id), fun x : ℝ ↦ (m : ℝ) * x,
    ⟨continuous_const.mul continuous_id, fun x ↦ (circleMulMap_coe m x).symm⟩, fun x ↦ ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ (m : ℝ) * t) x = (m : ℝ) := by simp
  rw [hderiv]
  exact_mod_cast (by omega : 1 < m)

/-- Negative witness: `id` is not an expanding circle map at any regularity $r$. -/
theorem not_isExpandingCircleMap_id (r : ℕ∞ω) : ¬ IsExpandingCircleMap r id := fun hid ↦ by
  have hdeg := hid.circleMapDegree_ge_two
  have h1 : circleMapDegree id = 1 := by
    rw [isCircleMapLift_id.circleMapDegree_eq, isCircleDeg1MapLift_id.circleLiftDegree_eq_one]
  omega

/-- Negative witness: `circleMulMap m` is not an expanding circle map for $m \le 1$. -/
theorem not_isExpandingCircleMap_circleMulMap_of_le_one {m : ℕ} (hm : m ≤ 1) (r : ℕ∞ω) :
    ¬ IsExpandingCircleMap r (circleMulMap m) := fun h ↦ by
  have hgt := one_lt_circleDeriv h 0
  rw [circleDeriv_circleMulMap m 0] at hgt
  have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  linarith

private noncomputable def sinCosLift (x : ℝ) : ℝ :=
  2 * x + (1 / 100 : ℝ) * (CircleC1VectorField.sinTwoPi x - CircleC1VectorField.oneSubCosTwoPi x)

private lemma sinCosLift_eq (x : ℝ) :
    sinCosLift x =
      2 * x + (1 / 100 : ℝ) * (Real.sin (2 * Real.pi * x) + Real.cos (2 * Real.pi * x) - 1) := by
  simp only [sinCosLift, CircleC1VectorField.sinTwoPi_apply,
    CircleC1VectorField.oneSubCosTwoPi_apply]
  ring

private lemma periodic_coe_sinCosLift :
    Periodic (fun x : ℝ ↦ (sinCosLift x : UnitAddCircle)) 1 := fun x ↦ by
  have hper : sinCosLift (x + 1) = sinCosLift x + (2 : ℤ) := by
    dsimp only [sinCosLift]
    rw [CircleC1VectorField.sinTwoPi.map_add_one x,
      CircleC1VectorField.oneSubCosTwoPi.map_add_one x]
    push_cast; ring
  dsimp only; rw [hper, UnitAddCircle.coe_add_int]

private lemma contDiff_sinCosLift : ContDiff ℝ ω sinCosLift := by
  have heq : sinCosLift = fun x : ℝ ↦
      2 * x + (1 / 100 : ℝ) * (Real.sin (2 * Real.pi * x) + Real.cos (2 * Real.pi * x) - 1) :=
    funext sinCosLift_eq
  rw [heq]
  have hlin : ContDiff ℝ ω (fun x : ℝ ↦ 2 * Real.pi * x) := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (((Real.contDiff_sin.comp hlin).add (Real.contDiff_cos.comp hlin)).sub
      contDiff_const))

private lemma hasDerivAt_sinCosLift (x : ℝ) :
    HasDerivAt sinCosLift
      (2 + (2 * Real.pi / 100) * (Real.cos (2 * Real.pi * x) - Real.sin (2 * Real.pi * x))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have hsin := CircleC1VectorField.sinTwoPi.hasDerivAt_coe x
  have hcos := CircleC1VectorField.oneSubCosTwoPi.hasDerivAt_coe x
  rw [CircleC1VectorField.deriv_sinTwoPi] at hsin
  rw [CircleC1VectorField.deriv_oneSubCosTwoPi] at hcos
  exact (h1.add ((hsin.sub hcos).const_mul (1 / 100 : ℝ))).congr_deriv (by ring)

private lemma one_lt_deriv_sinCosLift (x : ℝ) : 1 < deriv sinCosLift x := by
  rw [(hasDerivAt_sinCosLift x).deriv]
  nlinarith [Real.neg_one_le_cos (2 * Real.pi * x), Real.sin_le_one (2 * Real.pi * x),
    Real.pi_pos, Real.pi_le_four]

/-- Real-analytic non-linearizable degree-$2$ expanding circle map induced by
$x \mapsto 2 x + \frac{1}{100}(\sin(2\pi x) + \cos(2\pi x) - 1)$. -/
noncomputable def sinCosExpandingMap : UnitAddCircle → UnitAddCircle :=
  periodic_coe_sinCosLift.lift

/-- Evaluation of `Dynamics.sinCosExpandingMap` on real representatives. -/
@[simp, grind =] theorem sinCosExpandingMap_coe (x : ℝ) :
    sinCosExpandingMap (x : UnitAddCircle) =
      ((2 * x + (1 / 100 : ℝ) *
        (Real.sin (2 * Real.pi * x) + Real.cos (2 * Real.pi * x) - 1) : ℝ) : UnitAddCircle) := by
  change periodic_coe_sinCosLift.lift (x : UnitAddCircle) = _
  rw [periodic_coe_sinCosLift.lift_coe x, sinCosLift_eq]

/-- `Dynamics.sinCosExpandingMap` fixes $0 \in \mathbb{S}$. -/
@[simp] theorem sinCosExpandingMap_zero : sinCosExpandingMap 0 = 0 := by
  rw [← AddCircle.coe_zero (1 : ℝ), sinCosExpandingMap_coe]; simp

/-- `Dynamics.sinCosExpandingMap` is a real-analytic ($C^\omega$) expanding circle map. -/
theorem isExpandingCircleMap_sinCosExpandingMap : IsExpandingCircleMap ω sinCosExpandingMap := by
  have hlift : IsCircleMapLift sinCosLift sinCosExpandingMap :=
    ⟨contDiff_sinCosLift.continuous, fun x ↦ by rw [sinCosExpandingMap_coe, sinCosLift_eq]⟩
  refine ⟨le_top, AddCircle.contMDiff_of_comp_coe_eq (funext fun x ↦ (hlift.semiconj x).symm)
    contDiff_sinCosLift, sinCosLift, hlift, one_lt_deriv_sinCosLift⟩

/-- `Dynamics.sinCosExpandingMap` is not $C^r$-conjugate to `circleMulMap 2` for any $r \ge 1$,
as its multiplier at the fixed point $0$ is $2 + 2\pi / 100 \ne 2$. -/
theorem not_isSmoothlyConjugate_sinCosExpandingMap (r : ℕ∞ω) (hr : 1 ≤ r) :
    ¬ IsSmoothlyConjugateCircleMap r sinCosExpandingMap (circleMulMap 2) := by
  intro hconj
  have hmul := circleDeriv_eq_of_isSmoothlyConjugateCircleMap_circleMulMap hr
    isExpandingCircleMap_sinCosExpandingMap.contMDiff_one hconj sinCosExpandingMap_zero
  have hlift : IsCircleMapLift sinCosLift sinCosExpandingMap :=
    ⟨contDiff_sinCosLift.continuous, fun x ↦ by rw [sinCosExpandingMap_coe, sinCosLift_eq]⟩
  have hval : circleDeriv sinCosExpandingMap 0 = 2 + 2 * Real.pi / 100 := by
    rw [← AddCircle.coe_zero (1 : ℝ), eq_deriv_of_isCircleMapLift hlift 0,
      (hasDerivAt_sinCosLift 0).deriv]
    simp
  rw [hval] at hmul
  linarith [Real.pi_pos]

end Witnesses

end Dynamics

end
