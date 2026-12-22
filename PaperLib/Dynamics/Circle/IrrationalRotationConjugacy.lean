module

public import PaperLib.Dynamics.Circle.PoincareSemiconjugacy
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Centralizer, Conjugacy Uniqueness, and Rotation Number Continuity for Irrational Rotations

Rigidity and $C^0$-continuity results for orientation-preserving circle homeomorphisms on
`UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$):
- Density of forward and two-sided orbits of irrational rigid rotations `Dynamics.circleRotation α`
  and rigidity of their $C^0$-centralizer (`Dynamics.apply_eq_add_zero_of_commute_circleRotation`,
  `Dynamics.circleRotation_eq_of_commute_irrational`), with sharpness witnesses for rational angles.
- Uniqueness of conjugacies to an irrational rotation up to post-composition by a rigid rotation
  (`Dynamics.comp_symm_eq_add_of_semiconj_irrational`,
  `Dynamics.exists_circleRotation_comp_eq_of_semiconj_irrational`), unique normalization fixing $0$
  (`Dynamics.conj_irrational_rotation_unique_of_map_zero`), and existence and uniqueness of a
  basepoint-preserving conjugacy between any two circle maps conjugate to the same irrational
  rotation (`Dynamics.existsUnique_conj_of_conj_irrational_rotation`).
- $C^0$-continuity of `CircleDeg1Lift.translationNumber` under uniform convergence of monotone
  degree-one lifts (`CircleDeg1Lift.tendsto_translationNumber_of_tendstoUniformly`) and
  $C^0$-continuity of `Dynamics.circleRotationNumber` in `UnitAddCircle` and in $\mathbb{R}$
  (`Dynamics.tendsto_coe_circleRotationNumber_of_tendsto_uniform`,
  `Dynamics.tendsto_circleRotationNumber_of_tendsto_uniform`,
  `Dynamics.circleRotationNumber_eq_of_tendsto_uniform`).

## Main declarations
- `Dynamics.denseRange_nsmul_unitAddCircle_of_irrational`,
  `Dynamics.denseRange_zsmul_unitAddCircle_of_irrational`,
  `Dynamics.apply_eq_add_zero_of_commute_circleRotation`,
  `Dynamics.eq_addLeft_zero_of_commute_circleRotation`,
  `Dynamics.circleRotation_eq_of_commute_irrational`,
  `Dynamics.exists_circleRotation_eq_of_commute_irrational`: orbit density and $C^0$-centralizer
  of irrational rigid rotations.
- `Dynamics.comp_symm_eq_add_of_semiconj_irrational`,
  `Dynamics.exists_circleRotation_comp_eq_of_semiconj_irrational`,
  `Dynamics.conj_irrational_rotation_unique_of_map_eq`,
  `Dynamics.conj_irrational_rotation_unique_of_map_zero`,
  `Dynamics.existsUnique_conj_of_conj_irrational_rotation`,
  `Dynamics.existsUnique_conj_comp_symm_of_conj_irrational_rotation`: uniqueness of conjugacies
  to an irrational rotation and between maps conjugate to an irrational rotation.
- `CircleDeg1Lift.tendsto_iterate_zero_of_tendstoUniformly`,
  `CircleDeg1Lift.tendsto_translationNumber_of_tendstoUniformly`,
  `Dynamics.tendsto_coe_circleRotationNumber_of_tendsto_uniform`,
  `Dynamics.tendsto_circleRotationNumber_of_tendsto_uniform`,
  `Dynamics.tendsto_circleRotationNumber_of_tendsto_uniform_of_irrational`,
  `Dynamics.coe_circleRotationNumber_eq_of_tendsto_uniform`,
  `Dynamics.circleRotationNumber_eq_of_tendsto_uniform`: $C^0$-continuity of translation and
  Poincaré rotation numbers.

## Source correspondence

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, Chapter 11 (Propositions 11.1.4, 11.1.6, 11.2.1).
- M.-R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, *Publications Mathématiques de l'IHÉS* 49 (1979), 5–233, Chapter III.3.

## References

* Philipp Kunde, *There is no complete numerical invariant for smooth conjugacy of circle
  diffeomorphisms*, arXiv:2209.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped Topology

section OrbitDensityAndCentralizer

namespace Dynamics

/-- For an irrational angle $\alpha \in \mathbb{R}$, the forward orbit
$n \mapsto e(n \alpha)$ is dense in `UnitAddCircle`. -/
theorem denseRange_nsmul_unitAddCircle_of_irrational {α : ℝ} (hα : Irrational α) :
    DenseRange (fun n : ℕ ↦ ((n : ℝ) * α : UnitAddCircle)) := by
  have h0 : IsTransitivePoint (circleRotation α) 0 := isTransitivePoint_circleRotation hα 0
  rw [isTransitivePoint_iff] at h0
  have hfun : (fun n : ℕ ↦ (circleRotation α)^[n] (0 : UnitAddCircle)) =
      (fun n : ℕ ↦ ((n : ℝ) * α : UnitAddCircle)) := by
    ext n
    have hzero : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
    rw [hzero, circleRotation_iterate_coe, add_zero]
  rwa [hfun] at h0

/-- For an irrational angle $\alpha \in \mathbb{R}$, the two-sided orbit
$n \mapsto e(n \alpha)$ ($n \in \mathbb{Z}$) is dense in `UnitAddCircle`. -/
theorem denseRange_zsmul_unitAddCircle_of_irrational {α : ℝ} (hα : Irrational α) :
    DenseRange (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) := by
  have h0 := UnitAddCircle.denseRange_zsmul_coe_iff.mpr hα
  have hfun : (fun n : ℤ ↦ n • (α : UnitAddCircle)) =
      (fun n : ℤ ↦ ((n : ℝ) * α : UnitAddCircle)) := by
    ext n
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rwa [hfun] at h0

private lemma circleRotation_iterate_eq_add (α : ℝ) (n : ℕ) (y : UnitAddCircle) :
    (circleRotation α)^[n] y = ((n : ℝ) * α : UnitAddCircle) + y := by
  induction y using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotation_iterate_coe, AddCircle.coe_add]

/-- Every continuous map $h : \mathbb{S} \to \mathbb{S}$ commuting with an irrational rigid
rotation $R_\alpha$ satisfies $h(x) = x + h(0)$ for all $x \in \mathbb{S}$. -/
theorem apply_eq_add_zero_of_commute_circleRotation {α : ℝ} (hα : Irrational α)
    {h : UnitAddCircle → UnitAddCircle} (hh : Continuous h)
    (hcomm : Function.Commute h (circleRotation α)) (x : UnitAddCircle) :
    h x = x + h 0 := by
  have hagree : ∀ n : ℕ, h ((n : ℝ) * α : UnitAddCircle) = ((n : ℝ) * α : UnitAddCircle) + h 0 := by
    intro n
    have h0 : ((n : ℝ) * α : UnitAddCircle) = (circleRotation α)^[n] 0 := by
      rw [circleRotation_iterate_eq_add, add_zero]
    nth_rw 1 [h0]
    rw [(hcomm.iterate_right n).eq 0, circleRotation_iterate_eq_add]
  have heq : h = fun z : UnitAddCircle ↦ z + h 0 :=
    (denseRange_nsmul_unitAddCircle_of_irrational hα).equalizer hh
      (continuous_id.add continuous_const) (funext hagree)
  exact congrFun heq x

/-- Function-equality form of `Dynamics.apply_eq_add_zero_of_commute_circleRotation`. -/
theorem eq_addLeft_zero_of_commute_circleRotation {α : ℝ} (hα : Irrational α)
    {h : UnitAddCircle → UnitAddCircle} (hh : Continuous h)
    (hcomm : Function.Commute h (circleRotation α)) :
    h = fun x : UnitAddCircle ↦ x + h 0 :=
  funext (apply_eq_add_zero_of_commute_circleRotation hα hh hcomm)

/-- If a continuous map $h : \mathbb{S} \to \mathbb{S}$ commutes with an irrational rotation
$R_\alpha$ and satisfies $h(0) = e(\theta)$, then $h = R_\theta$. -/
theorem circleRotation_eq_of_commute_irrational {α θ : ℝ} (hα : Irrational α)
    {h : UnitAddCircle → UnitAddCircle} (hh : Continuous h)
    (hcomm : Function.Commute h (circleRotation α)) (h0 : h 0 = (θ : UnitAddCircle)) :
    h = circleRotation θ := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [apply_eq_add_zero_of_commute_circleRotation hα hh hcomm, h0, circleRotation_coe,
    AddCircle.coe_add, add_comm]

/-- Every continuous map $h : \mathbb{S} \to \mathbb{S}$ commuting with an irrational rotation
$R_\alpha$ equals `circleRotation θ` for some $\theta \in \mathbb{R}$ lifting $h(0)$. -/
theorem exists_circleRotation_eq_of_commute_irrational {α : ℝ} (hα : Irrational α)
    {h : UnitAddCircle → UnitAddCircle} (hh : Continuous h)
    (hcomm : Function.Commute h (circleRotation α)) :
    ∃ θ : ℝ, (θ : UnitAddCircle) = h 0 ∧ h = circleRotation θ := by
  refine ⟨circleNearestLift 0 (h 0), coe_circleNearestLift 0 (h 0), ?_⟩
  exact circleRotation_eq_of_commute_irrational hα hh hcomm (coe_circleNearestLift 0 (h 0)).symm

/-- Positive witness: any two rigid rotations on `UnitAddCircle` commute. -/
theorem commute_circleRotation (θ α : ℝ) :
    Function.Commute (circleRotation θ) (circleRotation α) := by
  intro z
  induction z using QuotientAddGroup.induction_on with | H x =>
  simp only [circleRotation_coe]
  congr 1
  ring

/-- Sharpness witness: for rational $\alpha = 1/2$, negation $x \mapsto -x$ is continuous and
commutes with $R_{1/2}$, yet does not coincide with $x \mapsto x + (-0)$. -/
theorem not_apply_eq_add_zero_of_commute_rational :
    ∃ h : UnitAddCircle → UnitAddCircle,
      Continuous h ∧ Function.Commute h (circleRotation (1 / 2)) ∧
        ¬ (∀ x : UnitAddCircle, h x = x + h 0) := by
  refine ⟨Neg.neg, continuous_neg, fun z ↦ ?_, fun hall ↦ ?_⟩
  · induction z using QuotientAddGroup.induction_on with | H x =>
    simp only [circleRotation_coe, ← AddCircle.coe_neg]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨-1, by push_cast; ring⟩
  · have hq := hall ((1 / 4 : ℝ) : UnitAddCircle)
    rw [neg_zero, add_zero, ← AddCircle.coe_neg] at hq
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp hq
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hk] : (-1 : ℝ) < (k : ℝ))
    have hk2 : k < (0 : ℤ) := by exact_mod_cast (by linarith [hk] : (k : ℝ) < (0 : ℝ))
    omega

end Dynamics

end OrbitDensityAndCentralizer

section ConjugacyUniqueness

namespace Dynamics

private lemma commute_comp_symm_of_semiconj {f g : UnitAddCircle → UnitAddCircle}
    {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem₁ : Semiconj h₁ f g) (hsem₂ : Semiconj h₂ f g) :
    Function.Commute (⇑h₁ ∘ ⇑h₂.symm) g := by
  intro y
  have h2y : g y = h₂ (f (h₂.symm y)) := by
    calc g y = g (h₂ (h₂.symm y)) := by rw [h₂.apply_symm_apply]
      _ = h₂ (f (h₂.symm y)) := (hsem₂.eq (h₂.symm y)).symm
  simp only [comp_apply]
  rw [h2y, h₂.symm_apply_apply, hsem₁.eq (h₂.symm y)]

/-- If two homeomorphisms $h_1, h_2 : \mathbb{S} \simeq_t \mathbb{S}$ both conjugate $f$ to the
same irrational rotation $R_\alpha$, then $h_1 \circ h_2^{-1}$ is the rigid rotation
$x \mapsto x + h_1(h_2^{-1}(0))$. -/
theorem comp_symm_eq_add_of_semiconj_irrational {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hα : Irrational α) {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem₁ : Semiconj h₁ f (circleRotation α))
    (hsem₂ : Semiconj h₂ f (circleRotation α)) :
    ⇑h₁ ∘ ⇑h₂.symm = fun x : UnitAddCircle ↦ x + h₁ (h₂.symm 0) :=
  eq_addLeft_zero_of_commute_circleRotation hα (h₁.continuous.comp h₂.symm.continuous)
    (commute_comp_symm_of_semiconj hsem₁ hsem₂)

/-- If two homeomorphisms $h_1, h_2 : \mathbb{S} \simeq_t \mathbb{S}$ both conjugate $f$ to the
same irrational rotation $R_\alpha$, then $h_1 \circ h_2^{-1} = R_\theta$ for some
$\theta \in \mathbb{R}$ lifting $h_1(h_2^{-1}(0))$. -/
theorem exists_circleRotation_comp_eq_of_semiconj_irrational
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ} (hα : Irrational α)
    {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem₁ : Semiconj h₁ f (circleRotation α))
    (hsem₂ : Semiconj h₂ f (circleRotation α)) :
    ∃ θ : ℝ, (θ : UnitAddCircle) = h₁ (h₂.symm 0) ∧ ⇑h₁ ∘ ⇑h₂.symm = circleRotation θ :=
  exists_circleRotation_eq_of_commute_irrational hα (h₁.continuous.comp h₂.symm.continuous)
    (commute_comp_symm_of_semiconj hsem₁ hsem₂)

/-- Two conjugacies $h_1, h_2 : \mathbb{S} \simeq_t \mathbb{S}$ from $f$ to an irrational
rotation $R_\alpha$ that agree at a single point $x_0 \in \mathbb{S}$ are identical. -/
theorem conj_irrational_rotation_unique_of_map_eq
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ} (hα : Irrational α)
    {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem₁ : Semiconj h₁ f (circleRotation α))
    (hsem₂ : Semiconj h₂ f (circleRotation α))
    {x₀ : UnitAddCircle} (hx₀ : h₁ x₀ = h₂ x₀) :
    h₁ = h₂ := by
  have hcomp := comp_symm_eq_add_of_semiconj_irrational hα hsem₁ hsem₂
  have h0_eval := congrFun hcomp (h₂ x₀)
  simp only [comp_apply, h₂.symm_apply_apply] at h0_eval
  have hc0 : h₁ (h₂.symm 0) = 0 := by
    have hsum : h₂ x₀ + h₁ (h₂.symm 0) = h₂ x₀ + 0 := by rw [← h0_eval, hx₀, add_zero]
    exact add_left_cancel hsum
  ext y
  have hy := congrFun hcomp (h₂ y)
  simp only [comp_apply, h₂.symm_apply_apply, hc0, add_zero] at hy
  exact hy

/-- Uniqueness of normalized conjugacy: if $h_1, h_2 : \mathbb{S} \simeq_t \mathbb{S}$ both
conjugate $f$ to an irrational rotation $R_\alpha$ and satisfy $h_1(0) = 0$ and $h_2(0) = 0$,
then $h_1 = h_2$. -/
theorem conj_irrational_rotation_unique_of_map_zero
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ} (hα : Irrational α)
    {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hsem₁ : Semiconj h₁ f (circleRotation α))
    (hsem₂ : Semiconj h₂ f (circleRotation α))
    (h0₁ : h₁ 0 = 0) (h0₂ : h₂ 0 = 0) :
    h₁ = h₂ :=
  conj_irrational_rotation_unique_of_map_eq hα hsem₁ hsem₂ (h0₁.trans h0₂.symm)

/-- If $S, T : \mathbb{S} \to \mathbb{S}$ are each conjugate via homeomorphisms
$h_S, h_T : \mathbb{S} \simeq_t \mathbb{S}$ to the same irrational rotation $R_\alpha$, then
there exists a unique homeomorphism $g : \mathbb{S} \simeq_t \mathbb{S}$ such that
$g \circ S = T \circ g$ and $g(0) = 0$. -/
theorem existsUnique_conj_of_conj_irrational_rotation
    {S T : UnitAddCircle → UnitAddCircle} {α : ℝ} (hα : Irrational α)
    {hS hT : UnitAddCircle ≃ₜ UnitAddCircle}
    (hconjS : Semiconj hS S (circleRotation α))
    (hconjT : Semiconj hT T (circleRotation α)) :
    ∃! g : UnitAddCircle ≃ₜ UnitAddCircle, Semiconj g S T ∧ g 0 = 0 := by
  let c : UnitAddCircle := hT 0 - hS 0
  let g₀ : UnitAddCircle ≃ₜ UnitAddCircle := (hS.trans (Homeomorph.addLeft c)).trans hT.symm
  have hg₀_zero : g₀ 0 = 0 := by
    simp only [g₀, c, Homeomorph.trans_apply, Homeomorph.coe_addLeft]
    rw [sub_add_cancel, hT.symm_apply_apply]
  have hg₀_sem : Semiconj g₀ S T := by
    intro x
    apply hT.injective
    simp only [g₀, Homeomorph.trans_apply, Homeomorph.coe_addLeft, hT.apply_symm_apply]
    rw [hconjS.eq x, hconjT.eq, hT.apply_symm_apply, circleRotation_eq_coe_addLeft]
    simp only [Homeomorph.coe_addLeft]
    abel
  refine ⟨g₀, ⟨hg₀_sem, hg₀_zero⟩, fun g ⟨hg_sem, hg_zero⟩ ↦ ?_⟩
  have hk₁ : Semiconj (g.trans hT) S (circleRotation α) := fun x ↦ by
    simp only [Homeomorph.trans_apply]
    rw [hg_sem.eq x, hconjT.eq]
  have hk₂ : Semiconj (g₀.trans hT) S (circleRotation α) := fun x ↦ by
    simp only [Homeomorph.trans_apply]
    rw [hg₀_sem.eq x, hconjT.eq]
  have h0_eq : (g.trans hT) 0 = (g₀.trans hT) 0 := by
    simp only [Homeomorph.trans_apply, hg_zero, hg₀_zero]
  have hk_eq : g.trans hT = g₀.trans hT :=
    conj_irrational_rotation_unique_of_map_eq hα hk₁ hk₂ h0_eq
  ext x
  exact hT.injective (DFunLike.congr_fun hk_eq x)

/-- Conjugation-formula variant of `Dynamics.existsUnique_conj_of_conj_irrational_rotation`
written in terms of `⇑g ∘ S ∘ ⇑g.symm = T`. -/
theorem existsUnique_conj_comp_symm_of_conj_irrational_rotation
    {S T : UnitAddCircle → UnitAddCircle} {α : ℝ} (hα : Irrational α)
    {hS hT : UnitAddCircle ≃ₜ UnitAddCircle}
    (hconjS : ⇑hS ∘ S ∘ ⇑hS.symm = circleRotation α)
    (hconjT : ⇑hT ∘ T ∘ ⇑hT.symm = circleRotation α) :
    ∃! g : UnitAddCircle ≃ₜ UnitAddCircle, ⇑g ∘ S ∘ ⇑g.symm = T ∧ g 0 = 0 := by
  have hS' : Semiconj hS S (circleRotation α) :=
    (Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := hS) (f := S)
      (g := circleRotation α)).mpr hconjS.symm
  have hT' : Semiconj hT T (circleRotation α) :=
    (Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := hT) (f := T)
      (g := circleRotation α)).mpr hconjT.symm
  obtain ⟨g, ⟨hg_sem, hg0⟩, huniq⟩ :=
    existsUnique_conj_of_conj_irrational_rotation hα hS' hT'
  refine ⟨g,
    ⟨((Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := g) (f := S) (g := T)).mp hg_sem).symm,
      hg0⟩, ?_⟩
  intro g' ⟨hg'_comp, hg'0⟩
  exact huniq g'
    ⟨(Homeomorph.isTopologicalConjugacy_iff_comp_symm (h := g') (f := S) (g := T)).mpr
      hg'_comp.symm, hg'0⟩

end Dynamics

end ConjugacyUniqueness

section RotationNumberContinuity

namespace CircleDeg1Lift

/-- If $F : \mathbb{R} \to \mathbb{R}$ is continuous and $(G_n)$ converges uniformly to $F$ on
$\mathbb{R}$, then for every fixed $N \in \mathbb{N}$ one has $G_n^{[N]}(0) \to F^{[N]}(0)$. -/
theorem tendsto_iterate_zero_of_tendstoUniformly {Gₙ : ℕ → CircleDeg1Lift} {F : CircleDeg1Lift}
    (hF : Continuous F) (hunif : TendstoUniformly (fun n ↦ (Gₙ n : ℝ → ℝ)) F atTop) (N : ℕ) :
    Tendsto (fun n ↦ (Gₙ n)^[N] 0) atTop (nhds (F^[N] 0)) := by
  induction N with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    rw [Metric.tendsto_atTop] at ih ⊢
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := F^[k] 0))
      (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := ih η hη_pos
    have hG_ev := (Metric.tendstoUniformly_iff.mp hunif) (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop] at hG_ev
    obtain ⟨N₂, hN₂⟩ := hG_ev
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [iterate_succ_apply', iterate_succ_apply']
    have h1 : dist (F ((Gₙ n)^[k] 0)) (Gₙ n ((Gₙ n)^[k] 0)) < ε / 2 :=
      hN₂ n (le_of_max_le_right hn) ((Gₙ n)^[k] 0)
    have h2 : dist (F ((Gₙ n)^[k] 0)) (F (F^[k] 0)) < ε / 2 :=
      hη (hN₁ n (le_of_max_le_left hn))
    calc dist (Gₙ n ((Gₙ n)^[k] 0)) (F (F^[k] 0))
        ≤ dist (Gₙ n ((Gₙ n)^[k] 0)) (F ((Gₙ n)^[k] 0)) +
            dist (F ((Gₙ n)^[k] 0)) (F (F^[k] 0)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) h2
      _ = ε := add_halves ε

/-- If $F : \mathbb{R} \to \mathbb{R}$ is a continuous `CircleDeg1Lift` and $(G_n)$ converges
uniformly to $F$ on $\mathbb{R}$, then $(G_n).\mathrm{translationNumber} \to
F.\mathrm{translationNumber}$. -/
theorem tendsto_translationNumber_of_tendstoUniformly {Gₙ : ℕ → CircleDeg1Lift}
    {F : CircleDeg1Lift} (hF : Continuous F)
    (hunif : TendstoUniformly (fun n ↦ (Gₙ n : ℝ → ℝ)) F atTop) :
    Tendsto (fun n ↦ (Gₙ n).translationNumber) atTop (nhds F.translationNumber) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let N : ℕ := ⌈3 / ε⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h3N : 3 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have hceil : 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hN_gt : 3 / ε < (N : ℝ) := by dsimp [N]; push_cast; linarith
    have hmul_lt : 3 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith [mul_comm (N : ℝ) ε]
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
    (tendsto_iterate_zero_of_tendstoUniformly hF hunif N) 1 zero_lt_one
  refine ⟨M, fun n hn ↦ ?_⟩
  have hGn_orb : |(Gₙ n)^[N] 0 - (N : ℝ) * (Gₙ n).translationNumber| ≤ 1 := by
    simpa only [Real.dist_eq, (Gₙ n).coe_pow] using
      (Gₙ n).dist_pow_map_zero_mul_translationNumber_le N
  have hF_orb : |F^[N] 0 - (N : ℝ) * F.translationNumber| ≤ 1 := by
    simpa only [Real.dist_eq, F.coe_pow] using F.dist_pow_map_zero_mul_translationNumber_le N
  have hiter : |(Gₙ n)^[N] 0 - F^[N] 0| < 1 := by
    simpa only [Real.dist_eq] using hM n hn
  have hmul : |(N : ℝ) * ((Gₙ n).translationNumber - F.translationNumber)| < 3 := by
    have hdecomp :
        (N : ℝ) * ((Gₙ n).translationNumber - F.translationNumber) =
          (((N : ℝ) * (Gₙ n).translationNumber - (Gₙ n)^[N] 0) +
            ((Gₙ n)^[N] 0 - F^[N] 0)) +
            (F^[N] 0 - (N : ℝ) * F.translationNumber) := by ring
    rw [hdecomp]
    calc |(((N : ℝ) * (Gₙ n).translationNumber - (Gₙ n)^[N] 0) +
            ((Gₙ n)^[N] 0 - F^[N] 0)) +
            (F^[N] 0 - (N : ℝ) * F.translationNumber)|
        ≤ |((N : ℝ) * (Gₙ n).translationNumber - (Gₙ n)^[N] 0) +
            ((Gₙ n)^[N] 0 - F^[N] 0)| +
            |F^[N] 0 - (N : ℝ) * F.translationNumber| := abs_add_le _ _
      _ ≤ |(N : ℝ) * (Gₙ n).translationNumber - (Gₙ n)^[N] 0| +
            |(Gₙ n)^[N] 0 - F^[N] 0| +
            |F^[N] 0 - (N : ℝ) * F.translationNumber| := by
            linarith [abs_add_le ((N : ℝ) * (Gₙ n).translationNumber - (Gₙ n)^[N] 0)
              ((Gₙ n)^[N] 0 - F^[N] 0)]
      _ < 1 + 1 + 1 := by
            rw [abs_sub_comm ((N : ℝ) * (Gₙ n).translationNumber)]
            linarith
      _ = 3 := by norm_num
  rw [abs_mul, abs_of_pos hN_pos] at hmul
  rw [Real.dist_eq]
  calc |(Gₙ n).translationNumber - F.translationNumber|
      < 3 / (N : ℝ) := (lt_div_iff₀' hN_pos).mpr hmul
    _ < ε := h3N

end CircleDeg1Lift

namespace Dynamics

private lemma coe_intCast_eq_zero (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩

private noncomputable def nearbyCircleLift (F : CircleDeg1Lift)
    (g : UnitAddCircle → UnitAddCircle) (hg : IsOrientationPreservingCircleHomeo g) :
    CircleDeg1Lift :=
  (CircleDeg1Lift.translate (Multiplicative.ofAdd ((-round (hg.lift 0 - F 0) : ℤ) : ℝ))) *
    hg.lift

private lemma bijective_nearbyCircleLift (F : CircleDeg1Lift)
    {g : UnitAddCircle → UnitAddCircle} (hg : IsOrientationPreservingCircleHomeo g) :
    Bijective (nearbyCircleLift F g hg) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · simp only [nearbyCircleLift, CircleDeg1Lift.mul_apply, CircleDeg1Lift.translate_apply] at hxy
    exact hg.bijective_lift.1 (add_left_cancel hxy)
  · obtain ⟨x, hx⟩ := hg.bijective_lift.2 (y - (-round (hg.lift 0 - F 0) : ℤ))
    refine ⟨x, ?_⟩
    simp only [nearbyCircleLift, CircleDeg1Lift.mul_apply, CircleDeg1Lift.translate_apply, hx]
    ring

private lemma toCircle_nearbyCircleLift (F : CircleDeg1Lift)
    {g : UnitAddCircle → UnitAddCircle} (hg : IsOrientationPreservingCircleHomeo g) :
    (nearbyCircleLift F g hg).toCircle = g := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [CircleDeg1Lift.toCircle_coe]
  simp only [nearbyCircleLift, CircleDeg1Lift.mul_apply, CircleDeg1Lift.translate_apply]
  rw [AddCircle.coe_add, coe_intCast_eq_zero, zero_add, ← CircleDeg1Lift.toCircle_coe,
    hg.toCircle_lift]

private lemma abs_nearbyCircleLift_zero_sub_le_half (F : CircleDeg1Lift)
    {g : UnitAddCircle → UnitAddCircle} (hg : IsOrientationPreservingCircleHomeo g) :
    |nearbyCircleLift F g hg 0 - F 0| ≤ 1 / 2 := by
  have heq : nearbyCircleLift F g hg 0 - F 0 =
      (hg.lift 0 - F 0) - round (hg.lift 0 - F 0) := by
    simp only [nearbyCircleLift, CircleDeg1Lift.mul_apply, CircleDeg1Lift.translate_apply,
      Int.cast_neg]
    ring
  rw [heq]
  exact abs_sub_round (hg.lift 0 - F 0)

private lemma dist_nearbyCircleLift_lt_of_forall_dist_lt {F : CircleDeg1Lift}
    {f g : UnitAddCircle → UnitAddCircle} (hF : Continuous F) (hF_to : F.toCircle = f)
    (hg : IsOrientationPreservingCircleHomeo g) {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hdist : ∀ z : UnitAddCircle, dist (g z) (f z) < δ) (x : ℝ) :
    dist (nearbyCircleLift F g hg x) (F x) < δ := by
  let G := nearbyCircleLift F g hg
  have hG : Continuous G :=
    G.continuous_iff_surjective.mpr (bijective_nearbyCircleLift F hg).2
  let φ : ℝ → ℝ := fun t ↦ G t - F t
  have hφ_cont : Continuous φ := hG.sub hF
  have hφ_norm : ∀ t : ℝ, ‖(φ t : UnitAddCircle)‖ < δ := fun t ↦ by
    have hcoe : (φ t : UnitAddCircle) = g (t : UnitAddCircle) - f (t : UnitAddCircle) := by
      dsimp only [φ]
      rw [AddCircle.coe_sub, ← G.toCircle_coe, toCircle_nearbyCircleLift, ← F.toCircle_coe, hF_to]
    rw [hcoe, ← dist_eq_norm]
    exact hdist (t : UnitAddCircle)
  have hφ_ne_half : ∀ (t : ℝ) (m : ℤ), φ t ≠ (m : ℝ) + 1 / 2 := by
    intro t m htm
    obtain ⟨k, hk⟩ := (UnitAddCircle.norm_coe_lt_iff (φ t) δ).mp (hφ_norm t)
    rw [htm] at hk
    have hsum : ((m : ℝ) + 1 / 2) + (k : ℝ) = ((m + k : ℤ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [hsum] at hk
    have hge : 1 / 2 ≤ |((m + k : ℤ) : ℝ) + 1 / 2| := by
      rcases le_or_gt (0 : ℤ) (m + k) with hnonneg | hneg
      · have hcast : (0 : ℝ) ≤ ((m + k : ℤ) : ℝ) := by exact_mod_cast hnonneg
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hle_neg1 : ((m + k : ℤ) : ℝ) ≤ -1 := by
          exact_mod_cast (Int.le_sub_one_of_lt hneg : m + k ≤ -1)
        rw [abs_of_neg (by linarith)]
        linarith
    linarith
  have hφ0_abs : |φ 0| ≤ 1 / 2 := abs_nearbyCircleLift_zero_sub_le_half F hg
  have hφ0_lt : φ 0 < 1 / 2 :=
    lt_of_le_of_ne (abs_le.mp hφ0_abs).2 (fun h ↦ hφ_ne_half 0 0 (by push_cast; linarith))
  have hφ0_gt : -1 / 2 < φ 0 :=
    lt_of_le_of_ne (by linarith [(abs_le.mp hφ0_abs).1])
      (fun h ↦ hφ_ne_half 0 (-1) (by push_cast; linarith))
  have hφx_lt : φ x < 1 / 2 := by
    by_contra! hge
    have hmem : (1 / 2 : ℝ) ∈ uIcc (φ 0) (φ x) :=
      Set.mem_uIcc.mpr (Or.inl ⟨hφ0_lt.le, hge⟩)
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hφ_cont.continuousOn hmem
    exact hφ_ne_half t 0 (by push_cast; linarith)
  have hφx_gt : -1 / 2 < φ x := by
    by_contra! hle
    have hmem : (-1 / 2 : ℝ) ∈ uIcc (φ 0) (φ x) :=
      Set.mem_uIcc.mpr (Or.inr ⟨hle, hφ0_gt.le⟩)
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hφ_cont.continuousOn hmem
    exact hφ_ne_half t (-1) (by push_cast; linarith)
  have hle_half : dist (G x) (F x) ≤ 1 / 2 := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← UnitAddCircle.dist_coe_eq_dist_of_le_half hle_half, ← G.toCircle_coe,
    toCircle_nearbyCircleLift, ← F.toCircle_coe, hF_to]
  exact hdist (x : UnitAddCircle)

/-- **$C^0$-continuity of the rotation number in $\mathbb{S} = \mathbb{R}/\mathbb{Z}$.** If
$(f_n)$ is a sequence of orientation-preserving circle homeomorphisms converging uniformly on
`UnitAddCircle` to an orientation-preserving circle homeomorphism $f$, then
$e(\rho(f_n)) \to e(\rho(f))$ in `UnitAddCircle`. -/
theorem tendsto_coe_circleRotationNumber_of_tendsto_uniform
    {fₙ : ℕ → UnitAddCircle → UnitAddCircle} {f : UnitAddCircle → UnitAddCircle}
    (hfₙ : ∀ n, IsOrientationPreservingCircleHomeo (fₙ n))
    (hf : IsOrientationPreservingCircleHomeo f)
    (hunif : TendstoUniformly fₙ f atTop) :
    Tendsto (fun n ↦ (circleRotationNumber (fₙ n) : UnitAddCircle))
      atTop (nhds (circleRotationNumber f : UnitAddCircle)) := by
  let F : CircleDeg1Lift := hf.lift
  have hF : Continuous F := F.continuous_iff_surjective.mpr hf.bijective_lift.2
  let Gₙ : ℕ → CircleDeg1Lift := fun n ↦ nearbyCircleLift F (fₙ n) (hfₙ n)
  have hG_unif : TendstoUniformly (fun n ↦ (Gₙ n : ℝ → ℝ)) F atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif ⊢
    intro ε hε
    let δ : ℝ := min ε (1 / 4)
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    filter_upwards [hunif δ hδ_pos] with n hn x
    rw [dist_comm]
    exact (dist_nearbyCircleLift_lt_of_forall_dist_lt hF hf.toCircle_lift (hfₙ n)
      (min_le_right _ _) (fun z ↦ by rw [dist_comm]; exact hn z) x).trans_le
      (min_le_left _ _)
  have htau := CircleDeg1Lift.tendsto_translationNumber_of_tendstoUniformly hF hG_unif
  have hcoe_tau : Tendsto (fun n ↦ ((Gₙ n).translationNumber : UnitAddCircle))
      atTop (nhds (F.translationNumber : UnitAddCircle)) :=
    (UnitAddCircle.uniformContinuous_coe.continuous.tendsto _).comp htau
  have hfn_eq : ∀ n, (circleRotationNumber (fₙ n) : UnitAddCircle) =
      ((Gₙ n).translationNumber : UnitAddCircle) := fun n ↦ by
    have hrot : circleRotationNumber (fₙ n) = Int.fract (Gₙ n).translationNumber := by
      rw [← toCircle_nearbyCircleLift F (hfₙ n)]
      exact CircleDeg1Lift.circleRotationNumber_toCircle (bijective_nearbyCircleLift F (hfₙ n))
    rw [hrot, Int.fract, AddCircle.coe_sub, coe_intCast_eq_zero, sub_zero]
  have hf_eq : (circleRotationNumber f : UnitAddCircle) =
      (F.translationNumber : UnitAddCircle) := by
    have hrot : circleRotationNumber f = Int.fract F.translationNumber := by
      nth_rw 1 [← hf.toCircle_lift]
      exact CircleDeg1Lift.circleRotationNumber_toCircle hf.bijective_lift
    rw [hrot, Int.fract, AddCircle.coe_sub, coe_intCast_eq_zero, sub_zero]
  simpa only [hfn_eq, hf_eq] using hcoe_tau

/-- **$C^0$-continuity of the rotation number in $\mathbb{R}$ away from $0 \bmod 1$.** If $(f_n)$
converges uniformly to $f$ among orientation-preserving circle homeomorphisms and
$\rho(f) \in (0, 1)$, then $\rho(f_n) \to \rho(f)$ in $\mathbb{R}$. -/
theorem tendsto_circleRotationNumber_of_tendsto_uniform
    {fₙ : ℕ → UnitAddCircle → UnitAddCircle} {f : UnitAddCircle → UnitAddCircle}
    (hfₙ : ∀ n, IsOrientationPreservingCircleHomeo (fₙ n))
    (hf : IsOrientationPreservingCircleHomeo f)
    (hunif : TendstoUniformly fₙ f atTop)
    (hmem : circleRotationNumber f ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ circleRotationNumber (fₙ n)) atTop (nhds (circleRotationNumber f)) := by
  let F : CircleDeg1Lift := hf.lift
  have hF : Continuous F := F.continuous_iff_surjective.mpr hf.bijective_lift.2
  let Gₙ : ℕ → CircleDeg1Lift := fun n ↦ nearbyCircleLift F (fₙ n) (hfₙ n)
  have hG_unif : TendstoUniformly (fun n ↦ (Gₙ n : ℝ → ℝ)) F atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif ⊢
    intro ε hε
    let δ : ℝ := min ε (1 / 4)
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    filter_upwards [hunif δ hδ_pos] with n hn x
    rw [dist_comm]
    exact (dist_nearbyCircleLift_lt_of_forall_dist_lt hF hf.toCircle_lift (hfₙ n)
      (min_le_right _ _) (fun z ↦ by rw [dist_comm]; exact hn z) x).trans_le
      (min_le_left _ _)
  have htau := CircleDeg1Lift.tendsto_translationNumber_of_tendstoUniformly hF hG_unif
  have hf_rot : circleRotationNumber f = Int.fract F.translationNumber := by
    nth_rw 1 [← hf.toCircle_lift]
    exact CircleDeg1Lift.circleRotationNumber_toCircle hf.bijective_lift
  let m : ℤ := ⌊F.translationNumber⌋
  have hm_lt : (m : ℝ) < F.translationNumber := by
    have h0 : 0 < Int.fract F.translationNumber := hf_rot ▸ hmem.1
    rw [Int.fract] at h0
    dsimp [m]
    linarith
  have hm_gt : F.translationNumber < (m : ℝ) + 1 := by
    have h := Int.lt_floor_add_one F.translationNumber
    dsimp [m]
    linarith
  have hev_floor : ∀ᶠ n in atTop, ⌊(Gₙ n).translationNumber⌋ = m := by
    have hev_mem : ∀ᶠ n in atTop, (Gₙ n).translationNumber ∈ Ioo (m : ℝ) ((m : ℝ) + 1) :=
      htau (Ioo_mem_nhds hm_lt hm_gt)
    filter_upwards [hev_mem] with n hn
    exact Int.floor_eq_iff.mpr ⟨hn.1.le, hn.2⟩
  have hev_eq : (fun n ↦ circleRotationNumber (fₙ n)) =ᶠ[atTop]
      (fun n ↦ (Gₙ n).translationNumber - (m : ℝ)) := by
    filter_upwards [hev_floor] with n hn
    have hrot : circleRotationNumber (fₙ n) = Int.fract (Gₙ n).translationNumber := by
      rw [← toCircle_nearbyCircleLift F (hfₙ n)]
      exact CircleDeg1Lift.circleRotationNumber_toCircle (bijective_nearbyCircleLift F (hfₙ n))
    rw [hrot, Int.fract, hn]
  have hlim : Tendsto (fun n ↦ (Gₙ n).translationNumber - (m : ℝ))
      atTop (nhds (circleRotationNumber f)) := by
    rw [hf_rot, Int.fract]
    exact htau.sub tendsto_const_nhds
  exact hlim.congr' hev_eq.symm

/-- **$C^0$-continuity of the rotation number in $\mathbb{R}$ at irrational limits.** If $(f_n)$
converges uniformly to $f$ among orientation-preserving circle homeomorphisms and $\rho(f)$ is
irrational, then $\rho(f_n) \to \rho(f)$ in $\mathbb{R}$. -/
theorem tendsto_circleRotationNumber_of_tendsto_uniform_of_irrational
    {fₙ : ℕ → UnitAddCircle → UnitAddCircle} {f : UnitAddCircle → UnitAddCircle}
    (hfₙ : ∀ n, IsOrientationPreservingCircleHomeo (fₙ n))
    (hf : IsOrientationPreservingCircleHomeo f)
    (hunif : TendstoUniformly fₙ f atTop)
    (hirr : Irrational (circleRotationNumber f)) :
    Tendsto (fun n ↦ circleRotationNumber (fₙ n)) atTop (nhds (circleRotationNumber f)) := by
  refine tendsto_circleRotationNumber_of_tendsto_uniform hfₙ hf hunif
    ⟨?_, circleRotationNumber_lt_one f⟩
  exact lt_of_le_of_ne (circleRotationNumber_nonneg f) hirr.ne_zero.symm

/-- If $(f_n)$ converges uniformly to $f$ among orientation-preserving circle homeomorphisms and
$e(\rho(f_n)) = e(\alpha)$ for all $n$, then $e(\rho(f)) = e(\alpha)$. -/
theorem coe_circleRotationNumber_eq_of_tendsto_uniform
    {fₙ : ℕ → UnitAddCircle → UnitAddCircle} {f : UnitAddCircle → UnitAddCircle}
    {α : ℝ}
    (hfₙ : ∀ n, IsOrientationPreservingCircleHomeo (fₙ n))
    (hf : IsOrientationPreservingCircleHomeo f)
    (hunif : TendstoUniformly fₙ f atTop)
    (hrot : ∀ n, (circleRotationNumber (fₙ n) : UnitAddCircle) = (α : UnitAddCircle)) :
    (circleRotationNumber f : UnitAddCircle) = (α : UnitAddCircle) := by
  have ht := tendsto_coe_circleRotationNumber_of_tendsto_uniform hfₙ hf hunif
  simp only [hrot] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- If $(f_n)$ converges uniformly to $f$ among orientation-preserving circle homeomorphisms and
$\rho(f_n) = \alpha$ for all $n$, then $\rho(f) = \alpha$. -/
theorem circleRotationNumber_eq_of_tendsto_uniform
    {fₙ : ℕ → UnitAddCircle → UnitAddCircle} {f : UnitAddCircle → UnitAddCircle}
    {α : ℝ}
    (hfₙ : ∀ n, IsOrientationPreservingCircleHomeo (fₙ n))
    (hf : IsOrientationPreservingCircleHomeo f)
    (hunif : TendstoUniformly fₙ f atTop)
    (hrot : ∀ n, circleRotationNumber (fₙ n) = α) :
    circleRotationNumber f = α := by
  have hcoe : (circleRotationNumber f : UnitAddCircle) = (α : UnitAddCircle) :=
    coe_circleRotationNumber_eq_of_tendsto_uniform hfₙ hf hunif fun n ↦ by rw [hrot n]
  have hα_mem : α ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add, ← hrot 0]
    exact circleRotationNumber_mem_Ico (fₙ 0)
  have hf_mem : circleRotationNumber f ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact circleRotationNumber_mem_Ico f
  exact UnitAddCircle.injOn_coe_Ico (0 : ℝ) hf_mem hα_mem hcoe

end Dynamics

end RotationNumberContinuity
