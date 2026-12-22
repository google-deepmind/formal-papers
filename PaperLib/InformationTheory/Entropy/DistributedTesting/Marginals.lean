module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Letter Joint Distributions, Marginals, and Channel KL Invariance

Single-letter product distributions `jointWithChannel P W` representing
$P_{UXY}(u, x, y) = P_{XY}(x, y) W(u \mid x)$ under $U - X - Y$, coordinate marginals
(`marginalXY`, `marginalUX`, `marginalUY`, `marginalU`, `marginalX`, `marginalY`), marginal
preservation identities, and relative-entropy invariance (`klDiv_jointWithChannel`).

## Main declarations

- `PaperLib.InformationTheory.jointWithChannel`,
  `PaperLib.InformationTheory.jointWithChannel_apply`,
  `PaperLib.InformationTheory.jointWithChannel_apply_prod`.
- `PaperLib.InformationTheory.marginalXY`, `PaperLib.InformationTheory.marginalUX`,
  `PaperLib.InformationTheory.marginalUY`, `PaperLib.InformationTheory.marginalU`,
  `PaperLib.InformationTheory.marginalX`, `PaperLib.InformationTheory.marginalY`.
- `PaperLib.InformationTheory.marginalXY_jointWithChannel`,
  `PaperLib.InformationTheory.marginalX_jointWithChannel`,
  `PaperLib.InformationTheory.marginalY_jointWithChannel`,
  `PaperLib.InformationTheory.marginalUX_jointWithChannel_apply`.
- `PaperLib.InformationTheory.klDiv_jointWithChannel`.

## References

* Shun Watanabe, *On Sub-optimality of Random Binning for Distributed Hypothesis Testing*,
  arXiv:2201.13005 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace PaperLib.InformationTheory

section SingleLetterJointAndMarginals

variable {U X Y : Type*}

/-- Single-letter joint law $P_{UXY}(u, x, y) = P_{XY}(x, y) W(u \mid x)$ on `U × X × Y`. -/
@[expose] def jointWithChannel (P : PMF (X × Y)) (W : X → PMF U) : PMF (U × X × Y) :=
  P.bind fun z ↦ (W z.1).map fun u ↦ (u, z)

/-- Definitional unfolding of `jointWithChannel`. -/
lemma jointWithChannel_def (P : PMF (X × Y)) (W : X → PMF U) :
    jointWithChannel P W = P.bind fun z ↦ (W z.1).map fun u ↦ (u, z) := rfl

/-- Pointwise evaluation of `jointWithChannel P W` at `(u, x, y)`. -/
@[simp, grind =]
theorem jointWithChannel_apply (P : PMF (X × Y)) (W : X → PMF U) (u : U) (x : X) (y : Y) :
    jointWithChannel P W (u, x, y) = P (x, y) * W x u := by
  classical
  rw [jointWithChannel_def, PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [PMF.map_apply, tsum_eq_single u] <;> [simp; (intro u' hu'; simp [hu'.symm])]
  · intro z hz
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
      have hne : (u, x, y) ≠ (u', z) := fun h ↦ hz (Prod.ext_iff.mp h).2.symm
      rw [ite_eq_right hne], mul_zero]

/-- Product-element evaluation of `jointWithChannel P W` at `z : U × X × Y`. -/
theorem jointWithChannel_apply_prod (P : PMF (X × Y)) (W : X → PMF U) (z : U × X × Y) :
    jointWithChannel P W z = P (z.2.1, z.2.2) * W z.2.1 z.1 :=
  jointWithChannel_apply P W z.1 z.2.1 z.2.2

/-- The `(X, Y)`-marginal of a joint distribution `π : PMF (U × X × Y)`. -/
@[expose] def marginalXY (π : PMF (U × X × Y)) : PMF (X × Y) := π.map Prod.snd

/-- Definitional unfolding of `marginalXY`. -/
lemma marginalXY_def (π : PMF (U × X × Y)) : marginalXY π = π.map Prod.snd := rfl

/-- Pointwise evaluation of `marginalXY π` on a finite alphabet `U`. -/
@[simp, grind =]
theorem marginalXY_apply [Fintype U] (π : PMF (U × X × Y)) (x : X) (y : Y) :
    marginalXY π (x, y) = ∑ u : U, π (u, x, y) := by
  classical
  rw [marginalXY_def, PMF.map_apply, _root_.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tsum_eq_single (x, y)] <;> [simp; (intro p hp; exact ite_eq_right hp.symm)]

/-- The `(U, X)`-marginal of a joint distribution `π : PMF (U × X × Y)`. -/
@[expose] def marginalUX (π : PMF (U × X × Y)) : PMF (U × X) := π.map fun z ↦ (z.1, z.2.1)

/-- Definitional unfolding of `marginalUX`. -/
lemma marginalUX_def (π : PMF (U × X × Y)) : marginalUX π = π.map fun z ↦ (z.1, z.2.1) := rfl

/-- Pointwise evaluation of `marginalUX π` on a finite alphabet `Y`. -/
@[simp, grind =]
theorem marginalUX_apply [Fintype Y] (π : PMF (U × X × Y)) (u : U) (x : X) :
    marginalUX π (u, x) = ∑ y : Y, π (u, x, y) := by
  classical
  rw [marginalUX_def, PMF.map_apply, _root_.tsum_prod', tsum_eq_single u]
  · rw [_root_.tsum_prod', tsum_eq_single x, tsum_fintype] <;>
      [simp; (intro x' hx'; exact tsum_eq_zero_iff.mpr fun y ↦ by simp [hx'.symm])]
  · intro u' hu'; rw [_root_.tsum_prod']
    exact tsum_eq_zero_iff.mpr fun x' ↦ tsum_eq_zero_iff.mpr fun y ↦ by simp [hu'.symm]

/-- The `(U, Y)`-marginal of a joint distribution `π : PMF (U × X × Y)`. -/
@[expose] def marginalUY (π : PMF (U × X × Y)) : PMF (U × Y) := π.map fun z ↦ (z.1, z.2.2)

/-- Definitional unfolding of `marginalUY`. -/
lemma marginalUY_def (π : PMF (U × X × Y)) : marginalUY π = π.map fun z ↦ (z.1, z.2.2) := rfl

/-- Pointwise evaluation of `marginalUY π` on a finite alphabet `X`. -/
@[simp, grind =]
theorem marginalUY_apply [Fintype X] (π : PMF (U × X × Y)) (u : U) (y : Y) :
    marginalUY π (u, y) = ∑ x : X, π (u, x, y) := by
  classical
  rw [marginalUY_def, PMF.map_apply, _root_.tsum_prod', tsum_eq_single u]
  · rw [_root_.tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_eq_single y] <;>
      [simp; (intro y' hy'; exact ite_eq_right fun h ↦ hy' (Prod.ext_iff.mp h).2.symm)]
  · intro u' hu'; rw [_root_.tsum_prod']
    exact tsum_eq_zero_iff.mpr fun x ↦ tsum_eq_zero_iff.mpr fun y' ↦ by simp [hu'.symm]

/-- The `U`-marginal of a joint distribution `π : PMF (U × X × Y)`. -/
@[expose] def marginalU (π : PMF (U × X × Y)) : PMF U := π.map Prod.fst

/-- Definitional unfolding of `marginalU`. -/
lemma marginalU_def (π : PMF (U × X × Y)) : marginalU π = π.map Prod.fst := rfl

/-- Pointwise evaluation of `marginalU π` on finite alphabets `X` and `Y`. -/
@[simp, grind =]
theorem marginalU_apply [Fintype X] [Fintype Y] (π : PMF (U × X × Y)) (u : U) :
    marginalU π u = ∑ x : X, ∑ y : Y, π (u, x, y) := by
  classical
  rw [marginalU_def, PMF.map_apply, _root_.tsum_prod', tsum_eq_single u]
  · rw [tsum_fintype, Fintype.sum_prod_type]; simp
  · intro u' hu'; exact tsum_eq_zero_iff.mpr fun p ↦ by simp [hu'.symm]

/-- The `X`-marginal of a joint distribution `π : PMF (U × X × Y)`. -/
@[expose] def marginalX (π : PMF (U × X × Y)) : PMF X := π.map fun z ↦ z.2.1

/-- Definitional unfolding of `marginalX`. -/
lemma marginalX_def (π : PMF (U × X × Y)) : marginalX π = π.map fun z ↦ z.2.1 := rfl

/-- Pointwise evaluation of `marginalX π` on finite alphabets `U` and `Y`. -/
@[simp, grind =]
theorem marginalX_apply [Fintype U] [Fintype Y] (π : PMF (U × X × Y)) (x : X) :
    marginalX π x = ∑ u : U, ∑ y : Y, π (u, x, y) := by
  classical
  rw [marginalX_def, PMF.map_apply, _root_.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [_root_.tsum_prod', tsum_eq_single x, tsum_fintype] <;>
    [simp; (intro x' hx'; exact tsum_eq_zero_iff.mpr fun y ↦ by simp [hx'.symm])]

/-- The `Y`-marginal of a joint distribution `π : PMF (U × X × Y)`. -/
@[expose] def marginalY (π : PMF (U × X × Y)) : PMF Y := π.map fun z ↦ z.2.2

/-- Definitional unfolding of `marginalY`. -/
lemma marginalY_def (π : PMF (U × X × Y)) : marginalY π = π.map fun z ↦ z.2.2 := rfl

/-- Pointwise evaluation of `marginalY π` on finite alphabets `U` and `X`. -/
@[simp, grind =]
theorem marginalY_apply [Fintype U] [Fintype X] (π : PMF (U × X × Y)) (y : Y) :
    marginalY π y = ∑ u : U, ∑ x : X, π (u, x, y) := by
  classical
  rw [marginalY_def, PMF.map_apply, _root_.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [_root_.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_eq_single y] <;> [simp; (intro y' hy'; exact ite_eq_right hy'.symm)]

@[simp] theorem map_fst_marginalUX (π : PMF (U × X × Y)) :
    (marginalUX π).map Prod.fst = marginalU π := by
  rw [marginalUX_def, marginalU_def, PMF.map_comp]; rfl

@[simp] theorem map_snd_marginalUX (π : PMF (U × X × Y)) :
    (marginalUX π).map Prod.snd = marginalX π := by
  rw [marginalUX_def, marginalX_def, PMF.map_comp]; rfl

@[simp] theorem map_fst_marginalUY (π : PMF (U × X × Y)) :
    (marginalUY π).map Prod.fst = marginalU π := by
  rw [marginalUY_def, marginalU_def, PMF.map_comp]; rfl

@[simp] theorem map_snd_marginalUY (π : PMF (U × X × Y)) :
    (marginalUY π).map Prod.snd = marginalY π := by
  rw [marginalUY_def, marginalY_def, PMF.map_comp]; rfl

@[simp] theorem map_fst_marginalXY (π : PMF (U × X × Y)) :
    (marginalXY π).map Prod.fst = marginalX π := by
  rw [marginalXY_def, marginalX_def, PMF.map_comp]; rfl

@[simp] theorem map_snd_marginalXY (π : PMF (U × X × Y)) :
    (marginalXY π).map Prod.snd = marginalY π := by
  rw [marginalXY_def, marginalY_def, PMF.map_comp]; rfl

/-- Marginalizing `jointWithChannel P W` over `U` recovers the source distribution `P`. -/
@[simp, grind =]
theorem marginalXY_jointWithChannel (P : PMF (X × Y)) (W : X → PMF U) :
    marginalXY (jointWithChannel P W) = P := by
  rw [marginalXY_def, jointWithChannel_def, PMF.map_bind]
  have hrow : (fun z : X × Y ↦ ((W z.1).map fun u ↦ (u, z)).map Prod.snd) = PMF.pure :=
    funext fun z ↦ by
      rw [PMF.map_comp, show Prod.snd ∘ (fun u : U ↦ (u, z)) = Function.const U z from rfl,
        PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- The `X`-marginal of `jointWithChannel P W` equals `P.map Prod.fst`. -/
@[simp, grind =]
theorem marginalX_jointWithChannel (P : PMF (X × Y)) (W : X → PMF U) :
    marginalX (jointWithChannel P W) = P.map Prod.fst := by
  rw [← map_fst_marginalXY, marginalXY_jointWithChannel]

/-- The `Y`-marginal of `jointWithChannel P W` equals `P.map Prod.snd`. -/
@[simp, grind =]
theorem marginalY_jointWithChannel (P : PMF (X × Y)) (W : X → PMF U) :
    marginalY (jointWithChannel P W) = P.map Prod.snd := by
  rw [← map_snd_marginalXY, marginalXY_jointWithChannel]

/-- Pointwise evaluation of `marginalUX (jointWithChannel P W)` on a finite alphabet `Y`. -/
theorem marginalUX_jointWithChannel_apply [Finite Y] (P : PMF (X × Y)) (W : X → PMF U)
    (u : U) (x : X) :
    marginalUX (jointWithChannel P W) (u, x) = P.map Prod.fst x * W x u := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [marginalUX_apply]
  simp_rw [jointWithChannel_apply, ← Finset.sum_mul, PMF.map_fst_apply_fintype]

private lemma pmf_ac_iff_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support :=
  ⟨fun hac a ha ↦ (q.mem_support_iff a).2 fun hqa ↦ (p.mem_support_iff a).1 ha <| by
    have h0 := hac (by rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), hqa])
    rwa [p.toMeasure_apply_singleton a (measurableSet_singleton a)] at h0,
   fun hsub ↦ pmf_absolutelyContinuous_of_support_subset fun a ha ↦
    (q.mem_support_iff a).1 (hsub ((p.mem_support_iff a).2 ha))⟩

private lemma klDiv_pmf_of_not_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : ¬ p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure = ∞ :=
  klDiv_of_not_ac fun hac ↦ hsub ((pmf_ac_iff_support_subset p q).1 hac)

/-- **Channel invariance of Kullback–Leibler divergence**: passing two source laws `P` and `Q`
through the same discrete channel `W : X → PMF U` preserves relative entropy,
$D(P_{UXY} \Vert Q_{UXY}) = D(P_{XY} \Vert Q_{XY})$. -/
theorem klDiv_jointWithChannel [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) :
    klDiv (jointWithChannel P W).toMeasure (jointWithChannel Q W).toMeasure =
      klDiv P.toMeasure Q.toMeasure := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  by_cases hsub : P.support ⊆ Q.support
  · have hsub' : (jointWithChannel P W).support ⊆ (jointWithChannel Q W).support := by
      rintro ⟨u, x, y⟩ hmem
      rw [PMF.mem_support_iff, jointWithChannel_apply, mul_ne_zero_iff] at hmem ⊢
      exact ⟨(Q.mem_support_iff (x, y)).1 (hsub ((P.mem_support_iff (x, y)).2 hmem.1)), hmem.2⟩
    rw [klDiv_pmf_eq_ofReal_sum fun z hz ↦
          ((jointWithChannel Q W).mem_support_iff z).1
            (hsub' (((jointWithChannel P W).mem_support_iff z).2 hz)),
      klDiv_pmf_eq_ofReal_sum fun z hz ↦
          (Q.mem_support_iff z).1 (hsub ((P.mem_support_iff z).2 hz))]
    congr 1
    simp_rw [Fintype.sum_prod_type (γ := ℝ)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hterm : ∀ u : U,
        (jointWithChannel P W (u, x, y)).toReal *
          Real.log ((jointWithChannel P W (u, x, y)).toReal /
            (jointWithChannel Q W (u, x, y)).toReal) =
        (W x u).toReal * ((P (x, y)).toReal *
          Real.log ((P (x, y)).toReal / (Q (x, y)).toReal)) := fun u ↦ by
      rw [jointWithChannel_apply, jointWithChannel_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
      by_cases hpxy : P (x, y) = 0
      · simp [hpxy]
      · by_cases hwxu : W x u = 0
        · simp [hwxu]
        · have hwxu_pos : 0 < (W x u).toReal := ENNReal.toReal_pos hwxu ((W x).apply_ne_top u)
          have hdiv : ((P (x, y)).toReal * (W x u).toReal) /
              ((Q (x, y)).toReal * (W x u).toReal) = (P (x, y)).toReal / (Q (x, y)).toReal := by
            have := hwxu_pos.ne'; field_simp
          rw [hdiv]; ring
    simp_rw [hterm, ← Finset.sum_mul, (W x).sum_toReal_eq_one, one_mul]
  · rw [klDiv_pmf_of_not_support hsub, klDiv_pmf_of_not_support]
    intro hsub'; apply hsub; rintro ⟨x, y⟩ hxy
    obtain ⟨u, hu⟩ := (W x).support_nonempty
    have hmem : (u, x, y) ∈ (jointWithChannel P W).support := by
      rw [PMF.mem_support_iff, jointWithChannel_apply, mul_ne_zero_iff]
      exact ⟨(P.mem_support_iff (x, y)).1 hxy, (W x).mem_support_iff u |>.1 hu⟩
    have hq := hsub' hmem
    rw [PMF.mem_support_iff, jointWithChannel_apply, mul_ne_zero_iff] at hq
    exact (Q.mem_support_iff (x, y)).2 hq.1

end SingleLetterJointAndMarginals

end PaperLib.InformationTheory

end
