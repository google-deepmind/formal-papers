module

public import PaperLib.Dynamics.NBody.Homothetic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Central-Force Kepler Equations, Vis-Viva Energy, and Period Calculus

Coordinate-free foundations of the inverse-square Kepler problem $g_\mu(r) = -(\mu / \|r\|^3) r$
on real normed and inner-product spaces: central acceleration, collision-free Keplerian
trajectories, kinematic symmetries, reduction and barycentric reconstruction of the Newtonian
two-body problem, vis-viva energy conservation, velocity-interpolation convexity, semi-major axis
and orbital period calculus, and explicit circular Keplerian orbits.

## Main declarations

- `Dynamics.keplerAccel`, `Dynamics.IsKeplerSolutionOn`: Keplerian central gravitational
  acceleration and solution predicate on $I \subseteq \mathbb{R}$, with evaluation, symmetry, and
  homogeneity APIs (`Dynamics.keplerAccel_smul`, `Dynamics.IsKeplerSolutionOn.shift`,
  `Dynamics.IsKeplerSolutionOn.neg_time`,
  `Dynamics.IsKeplerSolutionOn.comp_linearIsometry_of_isOpen`,
  `Dynamics.IsKeplerSolutionOn.comp_linearIsometry`,
  `Dynamics.IsKeplerSolutionOn.comp_linearIsometryEquiv`,
  `Dynamics.IsKeplerSolutionOn.smul_comp_div`).
- `Dynamics.barycentricTwoBodyPair`, `Dynamics.IsNewtonianSolutionOn.isKeplerSolutionOn_sub`,
  `Dynamics.IsKeplerSolutionOn.isNewtonianSolutionOn_barycentricTwoBodyPair`,
  `Dynamics.barycenter_barycentricTwoBodyPair`: relative-coordinate reduction of Newtonian two-body
  trajectories to the Kepler problem with $\mu = m_0 + m_1$ and converse barycentric reconstruction.
- `Dynamics.visVivaEnergy`, `Dynamics.IsKeplerSolutionOn.hasDerivAt_visVivaEnergy`,
  `Dynamics.IsKeplerSolutionOn.visVivaEnergy_eq_of_convex`: specific mechanical (vis-viva) energy
  and its conservation along Keplerian trajectories.
- `Dynamics.visVivaEnergy_add_smul`, `Dynamics.visVivaEnergy_add_smul_convexComb`,
  `Dynamics.convexOn_visVivaEnergy_add_smul`, `Dynamics.visVivaEnergy_add_smul_neg`: quadratic
  expansion, convex-combination defect formula, convexity, and preservation of bound negativity
  under collinear velocity interpolation.
- `Dynamics.keplerSemiMajorAxis`, `Dynamics.keplerPeriodOfSma`, `Dynamics.keplerStatePeriod`,
  `Dynamics.keplerSemiMajorAxis_pos`, `Dynamics.visVivaEnergy_eq_neg_div_two_keplerSemiMajorAxis`,
  `Dynamics.keplerStatePeriod_pos`, `Dynamics.keplerStatePeriod_eq_rpow`,
  `Dynamics.keplerStatePeriod_eq_two_pi_mul_sqrt`,
  `Dynamics.keplerStatePeriod_lt_of_visVivaEnergy_lt`,
  `Dynamics.keplerStatePeriod_lt_iff_visVivaEnergy_lt`,
  `Dynamics.keplerStatePeriod_eq_iff_visVivaEnergy_eq`, `Dynamics.keplerStatePeriod_eq_iff`:
  semi-major axis, Kepler's third-law period formulas, strict monotonicity in negative energy, and
  quadratic speed-radius inversion for a target period.
- `Dynamics.circularKeplerOrbit`, `Dynamics.norm_circularKeplerOrbit`,
  `Dynamics.deriv_circularKeplerOrbit`, `Dynamics.isKeplerSolutionOn_circularKeplerOrbit`,
  `Dynamics.visVivaEnergy_circularKeplerOrbit`, `Dynamics.keplerSemiMajorAxis_circularKeplerOrbit`,
  `Dynamics.keplerStatePeriod_circularKeplerOrbit`: explicit global circular Keplerian trajectories
  and their orbital invariants.

## References

* Keziban Saloglu, Ehsan Taheri, *Classification and Feasibility Assessment of Infinitely Many
  Iso-Impulse Three-Dimensional Trajectories*, arXiv:2501.01583 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Central gravitational acceleration and Keplerian solutions -/

section KeplerAccelModule

variable {E F : Type*} [NormedAddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [Module ℝ F]

/-- Keplerian central gravitational acceleration $g_\mu(r) = -(\mu / \|r\|^3) r$ on a real normed
module $E$, taking the totalized value $0$ at $r = 0$. -/
noncomputable def keplerAccel (mu : ℝ) (r : E) : E :=
  -(mu / ‖r‖ ^ 3) • r

lemma keplerAccel_def (mu : ℝ) (r : E) : keplerAccel mu r = -(mu / ‖r‖ ^ 3) • r := by rfl

@[simp, grind =] lemma keplerAccel_zero (mu : ℝ) : keplerAccel mu (0 : E) = 0 := by
  rw [keplerAccel_def, smul_zero]

@[simp, grind =] lemma keplerAccel_zero_left (r : E) : keplerAccel 0 r = 0 := by
  rw [keplerAccel_def, zero_div, neg_zero, zero_smul]

@[simp, grind =] lemma keplerAccel_neg (mu : ℝ) (r : E) :
    keplerAccel mu (-r) = -keplerAccel mu r := by
  rw [keplerAccel_def, keplerAccel_def, norm_neg, smul_neg]

@[simp, grind =] lemma map_keplerAccel (U : E →ₗᵢ[ℝ] F) (mu : ℝ) (r : E) :
    U (keplerAccel mu r) = keplerAccel mu (U r) := by
  rw [keplerAccel_def, keplerAccel_def, map_smul, U.norm_map]

@[simp, grind =] lemma map_keplerAccel_equiv (U : E ≃ₗᵢ[ℝ] F) (mu : ℝ) (r : E) :
    U (keplerAccel mu r) = keplerAccel mu (U r) :=
  map_keplerAccel U.toLinearIsometry mu r

lemma keplerAccel_mul_left (c mu : ℝ) (r : E) :
    keplerAccel (c * mu) r = c • keplerAccel mu r := by
  rw [keplerAccel_def, keplerAccel_def, smul_smul]; congr 1; ring

end KeplerAccelModule

section KeplerAccelNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inverse-square homogeneity of `Dynamics.keplerAccel` under positive spatial dilations $c > 0$:
$g_\mu(c r) = c^{-2} g_\mu(r)$. -/
@[simp, grind =]
theorem keplerAccel_smul (mu : ℝ) {c : ℝ} (hc : 0 < c) (r : E) :
    keplerAccel mu (c • r) = (1 / c ^ 2) • keplerAccel mu r := by
  rw [keplerAccel_def, keplerAccel_def, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
  congr 1
  field_simp [hc.ne']

/-- Combined parameter and spatial scaling of `Dynamics.keplerAccel` for $\lambda > 0$:
$g_{\kappa \mu}(\lambda r) = (\kappa / \lambda^2) g_\mu(r)$. -/
theorem keplerAccel_mul_smul (kap mu : ℝ) {lam : ℝ} (hlam : 0 < lam) (r : E) :
    keplerAccel (kap * mu) (lam • r) = (kap / lam ^ 2) • keplerAccel mu r := by
  rw [keplerAccel_smul (kap * mu) hlam r, keplerAccel_mul_left, smul_smul, one_div_mul_eq_div]

/-- A trajectory $r : \mathbb{R} \to E$ is a **Keplerian solution** on $I \subseteq \mathbb{R}$ for
gravitational parameter $\mu \in \mathbb{R}$ if at every $t \in I$ one has $r(t) \ne 0$, $r$ is
differentiable at $t$, and the velocity curve $\dot{r}$ has derivative
`Dynamics.keplerAccel mu (r t)` at $t$. -/
def IsKeplerSolutionOn (mu : ℝ) (r : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧ HasDerivAt (deriv r) (keplerAccel mu (r t)) t

lemma isKeplerSolutionOn_def (mu : ℝ) (r : ℝ → E) (I : Set ℝ) :
    IsKeplerSolutionOn mu r I =
      (∀ t ∈ I, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧
        HasDerivAt (deriv r) (keplerAccel mu (r t)) t) := by rfl

@[simp, grind =] lemma isKeplerSolutionOn_iff {mu : ℝ} {r : ℝ → E} {I : Set ℝ} :
    IsKeplerSolutionOn mu r I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ DifferentiableAt ℝ r t ∧
        HasDerivAt (deriv r) (keplerAccel mu (r t)) t := by rfl

lemma IsKeplerSolutionOn.ne_zero {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) {t : ℝ} (ht : t ∈ I) : r t ≠ 0 := (hr t ht).1

lemma IsKeplerSolutionOn.differentiableAt {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ r t :=
  (hr t ht).2.1

lemma IsKeplerSolutionOn.hasDerivAt {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) {t : ℝ} (ht : t ∈ I) : HasDerivAt r (deriv r t) t :=
  (hr.differentiableAt ht).hasDerivAt

lemma IsKeplerSolutionOn.hasDerivAt_deriv {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (deriv r) (keplerAccel mu (r t)) t := (hr t ht).2.2

lemma IsKeplerSolutionOn.mono {mu : ℝ} {r : ℝ → E} {I J : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (hJI : J ⊆ I) : IsKeplerSolutionOn mu r J :=
  fun t ht ↦ hr t (hJI ht)

/-! ### Kinematic symmetries of Keplerian solutions -/

/-- **Time-translation invariance** of `Dynamics.IsKeplerSolutionOn`: shifting time by $t_0 \in
\mathbb{R}$ maps a Keplerian solution on $I$ to a Keplerian solution on $\{t \mid t + t_0 \in I\}$.
-/
theorem IsKeplerSolutionOn.shift {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (t₀ : ℝ) :
    IsKeplerSolutionOn mu (fun t ↦ r (t + t₀)) {t | t + t₀ ∈ I} := by
  intro t ht
  refine ⟨hr.ne_zero ht, (hr.differentiableAt ht).comp t ((differentiableAt_id).add_const t₀), ?_⟩
  have hd := (hr.hasDerivAt_deriv ht).scomp t ((hasDerivAt_id t).add_const t₀)
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv
    (one_smul ℝ (keplerAccel mu (r (t + t₀))))
  dsimp only [Function.comp_apply, id_eq]
  exact deriv_comp_add_const r t₀ s

/-- **Time-reversal invariance** of `Dynamics.IsKeplerSolutionOn`: reversing time $t \mapsto r(-t)$
maps a Keplerian solution on $I$ to a Keplerian solution on $\{t \mid -t \in I\}$. -/
theorem IsKeplerSolutionOn.neg_time {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) :
    IsKeplerSolutionOn mu (fun t ↦ r (-t)) {t | -t ∈ I} := by
  intro t ht
  refine ⟨hr.ne_zero ht, (hr.differentiableAt ht).comp t differentiableAt_id.neg, ?_⟩
  have hd := ((hr.hasDerivAt_deriv ht).scomp t (hasDerivAt_id t).neg).neg
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv (by simp)
  dsimp only [Function.comp_apply, Pi.neg_apply]
  exact deriv_comp_neg r s

/-- **Linear-isometry equivariance** of `Dynamics.IsKeplerSolutionOn` on an open set $I \subseteq
\mathbb{R}$: post-composing with any real linear isometry $U : E \to_{\ell i} F$ preserves
Keplerian solutions for parameter $\mu$. -/
theorem IsKeplerSolutionOn.comp_linearIsometry_of_isOpen {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {mu : ℝ} {r : ℝ → E} {I : Set ℝ} (hr : IsKeplerSolutionOn mu r I)
    (hI : IsOpen I) (U : E →ₗᵢ[ℝ] F) :
    IsKeplerSolutionOn mu (fun t ↦ U (r t)) I := by
  intro t ht
  have hev : deriv (fun u ↦ U (r u)) =ᶠ[nhds t] fun s ↦ U (deriv r s) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hr.hasDerivAt hs)).deriv
  refine ⟨(map_ne_zero_iff U U.injective).mpr (hr.ne_zero ht),
    (U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hr.hasDerivAt ht)).differentiableAt,
    ?_⟩
  have hd : HasDerivAt (fun s ↦ U (deriv r s)) (keplerAccel mu (U (r t))) t := by
    rw [← map_keplerAccel U mu (r t)]
    exact U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hr.hasDerivAt_deriv ht)
  exact hd.congr_of_eventuallyEq hev

private lemma deriv_comp_linearIsometry [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : E →ₗᵢ[ℝ] F) (r : ℝ → E) (s : ℝ) :
    deriv (fun u ↦ U (r u)) s = U (deriv r s) := by
  by_cases hr : DifferentiableAt ℝ r s
  · exact (U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hr.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hr, map_zero]
    refine deriv_zero_of_not_differentiableAt fun hU ↦ hr ?_
    have hw := hU.hasDerivAt
    have hclosed : IsClosed (Set.range U) := U.isometry.isUniformInducing.isComplete_range.isClosed
    have hinv_zero : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : Filter.Tendsto (fun n : ℕ ↦ s + ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds s) := by
      simpa only [one_div, add_zero] using tendsto_const_nhds.add hinv_zero
    have hlim := (hasDerivAt_iff_tendsto.mp hw).comp hseq
    have hnorm_tendsto : Filter.Tendsto
        (fun n : ℕ ↦ ‖U (((n : ℝ) + 1) • (r (s + ((n : ℝ) + 1)⁻¹) - r s)) -
          deriv (fun u ↦ U (r u)) s‖) Filter.atTop (nhds 0) := by
      refine hlim.congr fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_ne : (n : ℝ) + 1 ≠ 0 := hn_pos.ne'
      dsimp only [Function.comp_apply]
      have hvec : ((n : ℝ) + 1) • (U (r (s + ((n : ℝ) + 1)⁻¹)) - U (r s)) -
          deriv (fun u ↦ U (r u)) s =
          ((n : ℝ) + 1) • (U (r (s + ((n : ℝ) + 1)⁻¹)) - U (r s) -
            ((n : ℝ) + 1)⁻¹ • deriv (fun u ↦ U (r u)) s) := by
        rw [smul_sub, smul_sub, smul_inv_smul₀ hn_ne]
        module
      rw [add_sub_cancel_left, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_inv, map_smul,
        map_sub, hvec, norm_smul, Real.norm_of_nonneg hn_pos.le]
    obtain ⟨v, hv⟩ : deriv (fun u ↦ U (r u)) s ∈ Set.range U :=
      hclosed.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto)
        (Filter.Eventually.of_forall fun n ↦ ⟨_, rfl⟩)
    rw [← hv] at hw
    have hdr : HasDerivAt r v s := hasDerivAt_iff_tendsto.mpr <|
      (hasDerivAt_iff_tendsto.mp hw).congr fun x ↦ by
        rw [← map_smul, ← map_sub, ← map_sub, U.norm_map]
    exact hdr.differentiableAt

/-- **Linear-isometry equivariance** of `Dynamics.IsKeplerSolutionOn` on any subset $I \subseteq
\mathbb{R}$ when the source space $E$ is complete. -/
theorem IsKeplerSolutionOn.comp_linearIsometry [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (U : E →ₗᵢ[ℝ] F) :
    IsKeplerSolutionOn mu (fun t ↦ U (r t)) I := by
  intro t ht
  refine ⟨(map_ne_zero_iff U U.injective).mpr (hr.ne_zero ht),
    (U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hr.hasDerivAt ht)).differentiableAt,
    ?_⟩
  have hd : HasDerivAt (fun s ↦ U (deriv r s)) (keplerAccel mu (U (r t))) t := by
    rw [← map_keplerAccel U mu (r t)]
    exact U.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hr.hasDerivAt_deriv ht)
  exact hd.congr_of_eventuallyEq (.of_forall (deriv_comp_linearIsometry U r))

/-- **Linear-isometric equivalence invariance** of `Dynamics.IsKeplerSolutionOn` on any subset
$I \subseteq \mathbb{R}$. -/
theorem IsKeplerSolutionOn.comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (U : E ≃ₗᵢ[ℝ] F) :
    IsKeplerSolutionOn mu (fun t ↦ U (r t)) I := by
  intro t ht
  have hderiv : ∀ s : ℝ, deriv (fun u ↦ U (r u)) s = U (deriv r s) := by
    intro s
    simp only [deriv, ← Function.comp_def U r, U.comp_fderiv, ContinuousLinearMap.comp_apply]
    rfl
  refine ⟨(map_ne_zero_iff U U.injective).mpr (hr.ne_zero ht),
    (U.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hr.hasDerivAt ht)).differentiableAt, ?_⟩
  have hd : HasDerivAt (fun s ↦ U (deriv r s)) (keplerAccel mu (U (r t))) t := by
    rw [← map_keplerAccel_equiv U mu (r t)]
    exact U.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hr.hasDerivAt_deriv ht)
  exact hd.congr_of_eventuallyEq (.of_forall hderiv)

/-- **Kepler spatiotemporal scaling symmetry**: if $r$ is a Keplerian solution on $I$ for parameter
$\mu$, and $\lambda > 0$, $\tau > 0$, $\kappa \in \mathbb{R}$ satisfy $\lambda^3 = \kappa \tau^2$,
then $t \mapsto \lambda r(t / \tau)$ is a Keplerian solution on $\{t \mid t / \tau \in I\}$ for
parameter $\kappa \mu$. -/
theorem IsKeplerSolutionOn.smul_comp_div {mu lam tau kap : ℝ} (hlam : 0 < lam) (htau : 0 < tau)
    (hscale : lam ^ 3 = kap * tau ^ 2) {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) :
    IsKeplerSolutionOn (kap * mu) (fun t ↦ lam • r (t / tau)) {t | t / tau ∈ I} := by
  intro t ht
  have hderiv : ∀ s : ℝ,
      deriv (fun u ↦ lam • r (u / tau)) s = (lam / tau) • deriv r (s / tau) := by
    intro s
    have hmul : (fun u : ℝ ↦ lam • r (u / tau)) = fun u ↦ lam • r (tau⁻¹ * u) := by
      funext u; rw [div_eq_inv_mul]
    rw [hmul, deriv_fun_const_smul_field, deriv_comp_mul_left, smul_smul, inv_mul_eq_div,
      ← div_eq_mul_inv]
  refine ⟨smul_ne_zero hlam.ne' (hr.ne_zero ht),
    ((hr.differentiableAt ht).comp t (differentiableAt_id.div_const tau)).const_smul lam, ?_⟩
  have hinner := (hasDerivAt_id t).div_const tau
  have hd := ((hr.hasDerivAt_deriv ht).scomp t hinner).const_smul (lam / tau)
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply, id_eq]
    exact hderiv s
  · rw [keplerAccel_mul_smul kap mu hlam (r (t / tau)), smul_smul]
    congr 1
    have hkap : kap = lam ^ 3 / tau ^ 2 := by
      field_simp [htau.ne']
      linarith
    rw [hkap]
    field_simp [hlam.ne', htau.ne']

end KeplerAccelNormedSpace

/-! ### Two-body reduction and barycentric reconstruction -/

section BarycentricTwoBodyAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Barycentric two-body trajectory $q_0(t) = -\frac{m_1}{m_0 + m_1} r(t)$,
$q_1(t) = \frac{m_0}{m_0 + m_1} r(t)$ reconstructed from a relative separation curve
$r : \mathbb{R} \to E$ and mass pair $m : \mathrm{Fin}\, 2 \to \mathbb{R}$. -/
noncomputable def barycentricTwoBodyPair (m : Fin 2 → ℝ) (r : ℝ → E) (t : ℝ) (i : Fin 2) : E :=
  if i = 0 then -(m 1 / (m 0 + m 1)) • r t else (m 0 / (m 0 + m 1)) • r t

lemma barycentricTwoBodyPair_def (m : Fin 2 → ℝ) (r : ℝ → E) (t : ℝ) (i : Fin 2) :
    barycentricTwoBodyPair m r t i =
      if i = 0 then -(m 1 / (m 0 + m 1)) • r t else (m 0 / (m 0 + m 1)) • r t := by rfl

@[simp, grind =] lemma barycentricTwoBodyPair_zero (m : Fin 2 → ℝ) (r : ℝ → E) (t : ℝ) :
    barycentricTwoBodyPair m r t 0 = -(m 1 / (m 0 + m 1)) • r t := by
  simp [barycentricTwoBodyPair_def]

@[simp, grind =] lemma barycentricTwoBodyPair_one (m : Fin 2 → ℝ) (r : ℝ → E) (t : ℝ) :
    barycentricTwoBodyPair m r t 1 = (m 0 / (m 0 + m 1)) • r t := by
  simp [barycentricTwoBodyPair_def]

/-- Relative separation recovery $q_1(t) - q_0(t) = r(t)$ for `Dynamics.barycentricTwoBodyPair` when
$m_0 + m_1 \ne 0$. -/
@[grind =] theorem barycentricTwoBodyPair_one_sub_zero {m : Fin 2 → ℝ} (hm : m 0 + m 1 ≠ 0)
    (r : ℝ → E) (t : ℝ) :
    barycentricTwoBodyPair m r t 1 - barycentricTwoBodyPair m r t 0 = r t := by
  rw [barycentricTwoBodyPair_one, barycentricTwoBodyPair_zero, ← sub_smul]
  have hcoef : m 0 / (m 0 + m 1) - -(m 1 / (m 0 + m 1)) = 1 := by field_simp [hm]; ring
  rw [hcoef, one_smul]

/-- The barycenter of `Dynamics.barycentricTwoBodyPair m r t` vanishes identically at every time
$t \in \mathbb{R}$. -/
@[simp, grind =] theorem barycenter_barycentricTwoBodyPair (m : Fin 2 → ℝ) (r : ℝ → E) (t : ℝ) :
    barycenter m (barycentricTwoBodyPair m r t) = 0 := by
  rw [barycenter_def, Fin.sum_univ_two, barycentricTwoBodyPair_zero, barycentricTwoBodyPair_one,
    smul_smul, smul_smul, ← add_smul]
  have hcoef : m 0 * -(m 1 / (m 0 + m 1)) + m 1 * (m 0 / (m 0 + m 1)) = 0 := by ring
  rw [hcoef, zero_smul, smul_zero]

end BarycentricTwoBodyAlgebra

section TwoBodyReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma newtonianGrad_fin_two_zero (m : Fin 2 → ℝ) (q : Fin 2 → E) :
    newtonianGrad m q 0 = (m 1 / ‖q 1 - q 0‖ ^ 3) • (q 1 - q 0) := by
  rw [newtonianGrad_apply, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    Finset.sum_singleton, norm_sub_rev]

lemma newtonianGrad_fin_two_one (m : Fin 2 → ℝ) (q : Fin 2 → E) :
    newtonianGrad m q 1 = -(m 0 / ‖q 1 - q 0‖ ^ 3) • (q 1 - q 0) := by
  rw [newtonianGrad_apply, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    Finset.sum_singleton, ← neg_sub (q 1) (q 0), smul_neg, neg_smul]

lemma newtonianGrad_fin_two_sub (m : Fin 2 → ℝ) (q : Fin 2 → E) :
    newtonianGrad m q 1 - newtonianGrad m q 0 = keplerAccel (m 0 + m 1) (q 1 - q 0) := by
  rw [newtonianGrad_fin_two_one, newtonianGrad_fin_two_zero, keplerAccel_def, ← sub_smul]
  congr 1
  ring

/-- **Forward reduction of the Newtonian two-body problem**: on an open set $I \subseteq
\mathbb{R}$, the relative separation $r(t) = q_1(t) - q_0(t)$ of any Newtonian $2$-body solution $q$
for masses $m = (m_0, m_1)$ is a Keplerian solution on $I$ for gravitational parameter
$\mu = m_0 + m_1$. -/
theorem IsNewtonianSolutionOn.isKeplerSolutionOn_sub {m : Fin 2 → ℝ} {q : ℝ → Fin 2 → E}
    {I : Set ℝ} (hq : IsNewtonianSolutionOn m q I) (hI : IsOpen I) :
    IsKeplerSolutionOn (m 0 + m 1) (fun t ↦ q t 1 - q t 0) I := by
  intro t ht
  have hev : deriv (fun u ↦ q u 1 - q u 0) =ᶠ[nhds t]
      fun s ↦ deriv (fun u ↦ q u 1) s - deriv (fun u ↦ q u 0) s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact ((hq.differentiableAt hs 1).hasDerivAt.sub (hq.differentiableAt hs 0).hasDerivAt).deriv
  refine ⟨(hq.isCollisionFree ht).sub_ne_zero (by decide),
    (hq.differentiableAt ht 1).sub (hq.differentiableAt ht 0), ?_⟩
  have hd := (hq.hasDerivAt_deriv ht 1).sub (hq.hasDerivAt_deriv ht 0)
  rw [newtonianGrad_fin_two_sub] at hd
  exact hd.congr_of_eventuallyEq hev

/-- **Converse barycentric reconstruction of the Newtonian two-body problem**: if $m_0 + m_1 \ne 0$
and $r$ is a Keplerian solution on $I$ for parameter $\mu = m_0 + m_1$, then
`Dynamics.barycentricTwoBodyPair m r` is a Newtonian $2$-body solution on $I$ for $m$. -/
theorem IsKeplerSolutionOn.isNewtonianSolutionOn_barycentricTwoBodyPair {m : Fin 2 → ℝ}
    (hm : m 0 + m 1 ≠ 0) {r : ℝ → E} {I : Set ℝ} (hr : IsKeplerSolutionOn (m 0 + m 1) r I) :
    IsNewtonianSolutionOn m (barycentricTwoBodyPair m r) I := by
  rw [isNewtonianSolutionOn_iff]
  intro t ht
  have hsub : barycentricTwoBodyPair m r t 1 - barycentricTwoBodyPair m r t 0 = r t :=
    barycentricTwoBodyPair_one_sub_zero hm r t
  have hne10 : barycentricTwoBodyPair m r t 1 ≠ barycentricTwoBodyPair m r t 0 :=
    sub_ne_zero.mp (hsub.symm ▸ hr.ne_zero ht)
  have hcf : IsCollisionFree (barycentricTwoBodyPair m r t) := by
    rw [isCollisionFree_iff]
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hne10.symm
    · exact hne10
    · exact absurd rfl hab
  refine ⟨hcf, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · have hfun : (fun s ↦ barycentricTwoBodyPair m r s 0) =
        fun s ↦ (-(m 1 / (m 0 + m 1))) • r s :=
      funext fun s ↦ barycentricTwoBodyPair_zero m r s
    rw [hfun]
    refine ⟨(hr.differentiableAt ht).const_smul _, ?_⟩
    have hderiv : (fun s ↦ deriv (fun u ↦ (-(m 1 / (m 0 + m 1))) • r u) s) =
        fun s ↦ (-(m 1 / (m 0 + m 1))) • deriv r s :=
      funext fun s ↦ deriv_fun_const_smul_field _ r
    rw [hderiv, newtonianGrad_fin_two_zero, hsub]
    refine ((hr.hasDerivAt_deriv ht).const_smul (-(m 1 / (m 0 + m 1)))).congr_deriv ?_
    rw [keplerAccel_def, smul_smul]
    congr 1
    field_simp [hm]
  · have hfun : (fun s ↦ barycentricTwoBodyPair m r s 1) =
        fun s ↦ (m 0 / (m 0 + m 1)) • r s :=
      funext fun s ↦ barycentricTwoBodyPair_one m r s
    rw [hfun]
    refine ⟨(hr.differentiableAt ht).const_smul _, ?_⟩
    have hderiv : (fun s ↦ deriv (fun u ↦ (m 0 / (m 0 + m 1)) • r u) s) =
        fun s ↦ (m 0 / (m 0 + m 1)) • deriv r s :=
      funext fun s ↦ deriv_fun_const_smul_field _ r
    rw [hderiv, newtonianGrad_fin_two_one, hsub]
    refine ((hr.hasDerivAt_deriv ht).const_smul (m 0 / (m 0 + m 1))).congr_deriv ?_
    rw [keplerAccel_def, smul_smul]
    congr 1
    field_simp [hm]

end TwoBodyReduction

/-! ### Specific mechanical (vis-viva) energy, semi-major axis, and orbital period -/

section EnergyAndPeriodDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Specific mechanical (vis-viva) energy $\mathcal{E}_\mu(r, v) = \frac{1}{2}\|v\|^2 - \mu / \|r\|$
of a state $(r, v) \in E \times E$. -/
noncomputable def visVivaEnergy (mu : ℝ) (r v : E) : ℝ :=
  ‖v‖ ^ 2 / 2 - mu / ‖r‖

lemma visVivaEnergy_def (mu : ℝ) (r v : E) :
    visVivaEnergy mu r v = ‖v‖ ^ 2 / 2 - mu / ‖r‖ := by rfl

@[simp, grind =] lemma visVivaEnergy_zero_vel (mu : ℝ) (r : E) :
    visVivaEnergy mu r (0 : E) = -(mu / ‖r‖) := by simp [visVivaEnergy_def]

@[simp, grind =] lemma visVivaEnergy_zero_pos (mu : ℝ) (v : E) :
    visVivaEnergy mu (0 : E) v = ‖v‖ ^ 2 / 2 := by simp [visVivaEnergy_def]

@[simp, grind =] lemma visVivaEnergy_zero_mu (r v : E) :
    visVivaEnergy 0 r v = ‖v‖ ^ 2 / 2 := by simp [visVivaEnergy_def]

@[simp, grind =] lemma visVivaEnergy_neg_left (mu : ℝ) (r v : E) :
    visVivaEnergy mu (-r) v = visVivaEnergy mu r v := by
  rw [visVivaEnergy_def, visVivaEnergy_def, norm_neg]

@[simp, grind =] lemma visVivaEnergy_neg_right (mu : ℝ) (r v : E) :
    visVivaEnergy mu r (-v) = visVivaEnergy mu r v := by
  rw [visVivaEnergy_def, visVivaEnergy_def, norm_neg]

/-- Negative specific mechanical energy forces a nonzero position vector $r \ne 0$. -/
lemma ne_zero_of_visVivaEnergy_neg {mu : ℝ} {r v : E} (hE : visVivaEnergy mu r v < 0) :
    r ≠ 0 := by
  rintro rfl; rw [visVivaEnergy_zero_pos] at hE; linarith [sq_nonneg ‖v‖]

/-- Keplerian semi-major axis $a_\mu(r, v) = -\mu / (2 \mathcal{E}_\mu(r, v))$ associated with state
$(r, v) \in E \times E$ and gravitational parameter $\mu \in \mathbb{R}$. -/
noncomputable def keplerSemiMajorAxis (mu : ℝ) (r v : E) : ℝ :=
  -mu / (2 * visVivaEnergy mu r v)

lemma keplerSemiMajorAxis_def (mu : ℝ) (r v : E) :
    keplerSemiMajorAxis mu r v = -mu / (2 * visVivaEnergy mu r v) := by rfl

@[simp, grind =] lemma keplerSemiMajorAxis_zero_mu (r v : E) :
    keplerSemiMajorAxis 0 r v = 0 := by simp [keplerSemiMajorAxis_def]

@[simp, grind =] lemma keplerSemiMajorAxis_neg_left (mu : ℝ) (r v : E) :
    keplerSemiMajorAxis mu (-r) v = keplerSemiMajorAxis mu r v := by
  rw [keplerSemiMajorAxis_def, keplerSemiMajorAxis_def, visVivaEnergy_neg_left]

@[simp, grind =] lemma keplerSemiMajorAxis_neg_right (mu : ℝ) (r v : E) :
    keplerSemiMajorAxis mu r (-v) = keplerSemiMajorAxis mu r v := by
  rw [keplerSemiMajorAxis_def, keplerSemiMajorAxis_def, visVivaEnergy_neg_right]

/-- Orbital period $T_{\mathrm{sma}}(\mu, a) = 2\pi \sqrt{a^3 / \mu}$ associated with gravitational
parameter $\mu \in \mathbb{R}$ and semi-major axis $a \in \mathbb{R}$. -/
noncomputable def keplerPeriodOfSma (mu a : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (a ^ 3 / mu)

lemma keplerPeriodOfSma_def (mu a : ℝ) :
    keplerPeriodOfSma mu a = 2 * Real.pi * Real.sqrt (a ^ 3 / mu) := by rfl

@[simp, grind =] lemma keplerPeriodOfSma_zero_right (mu : ℝ) :
    keplerPeriodOfSma mu 0 = 0 := by simp [keplerPeriodOfSma_def]

@[simp, grind =] lemma keplerPeriodOfSma_zero_left (a : ℝ) :
    keplerPeriodOfSma 0 a = 0 := by simp [keplerPeriodOfSma_def]

/-- Strict positivity of `Dynamics.keplerPeriodOfSma` for $\mu > 0$ and $a > 0$. -/
theorem keplerPeriodOfSma_pos {mu a : ℝ} (hmu : 0 < mu) (ha : 0 < a) :
    0 < keplerPeriodOfSma mu a := by
  rw [keplerPeriodOfSma_def]
  exact mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr (div_pos (pow_pos ha 3) hmu))

/-- Fractional-power form $T_{\mathrm{sma}}(\mu, a) = 2\pi \mu^{-1/2} a^{3/2}$ for $\mu > 0$ and
$a \ge 0$. -/
theorem keplerPeriodOfSma_eq_rpow {mu a : ℝ} (hmu : 0 < mu) (ha : 0 ≤ a) :
    keplerPeriodOfSma mu a = 2 * Real.pi * mu ^ (-(1 / 2 : ℝ)) * a ^ (3 / 2 : ℝ) := by
  rw [keplerPeriodOfSma_def, Real.sqrt_div (pow_nonneg ha 3), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast a 3, ← Real.rpow_mul ha, div_eq_mul_inv, ← Real.rpow_neg hmu.le]
  norm_num; ring

/-- State orbital period $T_\mu(r, v) = T_{\mathrm{sma}}(\mu, a_\mu(r, v))$ of a state
$(r, v) \in E \times E$ for gravitational parameter $\mu \in \mathbb{R}$. -/
noncomputable def keplerStatePeriod (mu : ℝ) (r v : E) : ℝ :=
  keplerPeriodOfSma mu (keplerSemiMajorAxis mu r v)

lemma keplerStatePeriod_def (mu : ℝ) (r v : E) :
    keplerStatePeriod mu r v = keplerPeriodOfSma mu (keplerSemiMajorAxis mu r v) := by rfl

@[simp, grind =] lemma keplerStatePeriod_zero_mu (r v : E) :
    keplerStatePeriod 0 r v = 0 := by simp [keplerStatePeriod_def]

@[simp, grind =] lemma keplerStatePeriod_neg_left (mu : ℝ) (r v : E) :
    keplerStatePeriod mu (-r) v = keplerStatePeriod mu r v := by
  rw [keplerStatePeriod_def, keplerStatePeriod_def, keplerSemiMajorAxis_neg_left]

@[simp, grind =] lemma keplerStatePeriod_neg_right (mu : ℝ) (r v : E) :
    keplerStatePeriod mu r (-v) = keplerStatePeriod mu r v := by
  rw [keplerStatePeriod_def, keplerStatePeriod_def, keplerSemiMajorAxis_neg_right]

/-! ### Vis-viva, semi-major axis, and radical period identities -/

/-- For $\mu > 0$ and bound negative vis-viva energy $\mathcal{E}_\mu(r, v) < 0$, the semi-major
axis $a_\mu(r, v)$ is strictly positive. -/
theorem keplerSemiMajorAxis_pos {mu : ℝ} {r v : E} (hmu : 0 < mu)
    (hE : visVivaEnergy mu r v < 0) :
    0 < keplerSemiMajorAxis mu r v := by
  rw [keplerSemiMajorAxis_def]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hmu) (by linarith)

/-- Inversion of the vis-viva relation: for $\mu > 0$ and $\mathcal{E}_\mu(r, v) < 0$,
$\mathcal{E}_\mu(r, v) = -\mu / (2 a_\mu(r, v))$. -/
theorem visVivaEnergy_eq_neg_div_two_keplerSemiMajorAxis {mu : ℝ} {r v : E} (hmu : 0 < mu)
    (hE : visVivaEnergy mu r v < 0) :
    visVivaEnergy mu r v = -mu / (2 * keplerSemiMajorAxis mu r v) := by
  rw [keplerSemiMajorAxis_def]
  field_simp [hmu.ne', hE.ne]

/-- For $\mu > 0$ and $\mathcal{E}_\mu(r, v) < 0$, the state orbital period $T_\mu(r, v)$ is
strictly positive. -/
theorem keplerStatePeriod_pos {mu : ℝ} {r v : E} (hmu : 0 < mu)
    (hE : visVivaEnergy mu r v < 0) :
    0 < keplerStatePeriod mu r v :=
  keplerPeriodOfSma_pos hmu (keplerSemiMajorAxis_pos hmu hE)

/-- Fractional-power Kepler third-law representation
$T_\mu(r, v) = 2\pi \mu^{-1/2} a_\mu(r, v)^{3/2}$ for $\mu > 0$ and $\mathcal{E}_\mu(r, v) < 0$. -/
theorem keplerStatePeriod_eq_rpow {mu : ℝ} {r v : E} (hmu : 0 < mu)
    (hE : visVivaEnergy mu r v < 0) :
    keplerStatePeriod mu r v =
      2 * Real.pi * mu ^ (-(1 / 2 : ℝ)) * keplerSemiMajorAxis mu r v ^ (3 / 2 : ℝ) :=
  keplerPeriodOfSma_eq_rpow hmu (keplerSemiMajorAxis_pos hmu hE).le

/-- Radical energy representation
$T_\mu(r, v) = 2\pi \mu \sqrt{-1 / (8 \mathcal{E}_\mu(r, v)^3)}$ for $\mu > 0$. -/
theorem keplerStatePeriod_eq_two_pi_mul_sqrt {mu : ℝ} (hmu : 0 < mu) (r v : E) :
    keplerStatePeriod mu r v =
      2 * Real.pi * mu * Real.sqrt (-1 / (8 * visVivaEnergy mu r v ^ 3)) := by
  rw [keplerStatePeriod_def, keplerPeriodOfSma_def, keplerSemiMajorAxis_def]
  have harg : (-mu / (2 * visVivaEnergy mu r v)) ^ 3 / mu =
      mu ^ 2 * (-1 / (8 * visVivaEnergy mu r v ^ 3)) := by
    field_simp [hmu.ne']
    ring
  rw [harg, Real.sqrt_mul (sq_nonneg mu), Real.sqrt_sq hmu.le]
  ring

/-- **Strict monotonicity of orbital period in negative energy**: for $\mu > 0$ and
$\mathcal{E}_\mu(r_1, v_1) < \mathcal{E}_\mu(r_2, v_2) < 0$, one has
$T_\mu(r_1, v_1) < T_\mu(r_2, v_2)$. -/
theorem keplerStatePeriod_lt_of_visVivaEnergy_lt {mu : ℝ} (hmu : 0 < mu) {r₁ v₁ : E}
    {r₂ v₂ : F} (h₁₂ : visVivaEnergy mu r₁ v₁ < visVivaEnergy mu r₂ v₂)
    (h₂ : visVivaEnergy mu r₂ v₂ < 0) :
    keplerStatePeriod mu r₁ v₁ < keplerStatePeriod mu r₂ v₂ := by
  have h₁ : visVivaEnergy mu r₁ v₁ < 0 := h₁₂.trans h₂
  have ha₁ : 0 < keplerSemiMajorAxis mu r₁ v₁ := keplerSemiMajorAxis_pos hmu h₁
  have ha_lt : keplerSemiMajorAxis mu r₁ v₁ < keplerSemiMajorAxis mu r₂ v₂ := by
    have hrew₁ : keplerSemiMajorAxis mu r₁ v₁ = mu / (-2 * visVivaEnergy mu r₁ v₁) := by
      rw [keplerSemiMajorAxis_def]; ring
    have hrew₂ : keplerSemiMajorAxis mu r₂ v₂ = mu / (-2 * visVivaEnergy mu r₂ v₂) := by
      rw [keplerSemiMajorAxis_def]; ring
    rw [hrew₁, hrew₂]
    exact div_lt_div_of_pos_left hmu (by linarith) (by linarith)
  rw [keplerStatePeriod_def, keplerStatePeriod_def, keplerPeriodOfSma_def, keplerPeriodOfSma_def]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos two_pos Real.pi_pos)
  refine Real.sqrt_lt_sqrt (div_nonneg (pow_nonneg ha₁.le 3) hmu.le) ?_
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ ha_lt ha₁.le (by decide)) hmu

/-- Equivalence of strict orbital-period ordering and strict vis-viva energy ordering on negative
energies ($\mu > 0$). -/
theorem keplerStatePeriod_lt_iff_visVivaEnergy_lt {mu : ℝ} (hmu : 0 < mu) {r₁ v₁ : E}
    {r₂ v₂ : F} (h₁ : visVivaEnergy mu r₁ v₁ < 0) (h₂ : visVivaEnergy mu r₂ v₂ < 0) :
    keplerStatePeriod mu r₁ v₁ < keplerStatePeriod mu r₂ v₂ ↔
      visVivaEnergy mu r₁ v₁ < visVivaEnergy mu r₂ v₂ := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ keplerStatePeriod_lt_of_visVivaEnergy_lt hmu hlt h₂⟩
  rcases lt_trichotomy (visVivaEnergy mu r₁ v₁) (visVivaEnergy mu r₂ v₂) with h | heq | hgt
  · exact h
  · exfalso
    have hpeq : keplerStatePeriod mu r₁ v₁ = keplerStatePeriod mu r₂ v₂ := by
      rw [keplerStatePeriod_def, keplerStatePeriod_def, keplerSemiMajorAxis_def,
        keplerSemiMajorAxis_def, heq]
    exact hlt.ne hpeq
  · exact absurd (keplerStatePeriod_lt_of_visVivaEnergy_lt hmu hgt h₁) (not_lt_of_gt hlt)

/-- Equivalence of non-strict orbital-period ordering and vis-viva energy ordering on negative
energies ($\mu > 0$). -/
theorem keplerStatePeriod_le_iff_visVivaEnergy_le {mu : ℝ} (hmu : 0 < mu) {r₁ v₁ : E}
    {r₂ v₂ : F} (h₁ : visVivaEnergy mu r₁ v₁ < 0) (h₂ : visVivaEnergy mu r₂ v₂ < 0) :
    keplerStatePeriod mu r₁ v₁ ≤ keplerStatePeriod mu r₂ v₂ ↔
      visVivaEnergy mu r₁ v₁ ≤ visVivaEnergy mu r₂ v₂ := by
  rw [← not_lt, keplerStatePeriod_lt_iff_visVivaEnergy_lt hmu h₂ h₁, not_lt]

/-- On bound negative-energy states ($\mu > 0$), two states have the same orbital period if and
only if they have the same specific mechanical energy. -/
theorem keplerStatePeriod_eq_iff_visVivaEnergy_eq {mu : ℝ} (hmu : 0 < mu) {r₁ v₁ : E}
    {r₂ v₂ : F} (h₁ : visVivaEnergy mu r₁ v₁ < 0) (h₂ : visVivaEnergy mu r₂ v₂ < 0) :
    keplerStatePeriod mu r₁ v₁ = keplerStatePeriod mu r₂ v₂ ↔
      visVivaEnergy mu r₁ v₁ = visVivaEnergy mu r₂ v₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, keplerStatePeriod_le_iff_visVivaEnergy_le hmu h₁ h₂,
    keplerStatePeriod_le_iff_visVivaEnergy_le hmu h₂ h₁]

/-- **Target orbital-period quadratic criterion**: for $\mu > 0$ and target period $T > 0$,
$T_\mu(r, v) = T$ if and only if
$\|v\|^2 + 2(\mu^2 \pi^2 / (2 T^2))^{1/3} - 2\mu / \|r\| = 0$. -/
theorem keplerStatePeriod_eq_iff {mu T : ℝ} (hmu : 0 < mu) (hT : 0 < T) (r v : E) :
    keplerStatePeriod mu r v = T ↔
      ‖v‖ ^ 2 + 2 * (mu ^ 2 * Real.pi ^ 2 / (2 * T ^ 2)) ^ (1 / 3 : ℝ) - 2 * mu / ‖r‖ = 0 := by
  set C : ℝ := (mu ^ 2 * Real.pi ^ 2 / (2 * T ^ 2)) ^ (1 / 3 : ℝ)
  have hbase_pos : 0 < mu ^ 2 * Real.pi ^ 2 / (2 * T ^ 2) := by positivity
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hbase_pos _
  have hC3 : C ^ 3 = mu ^ 2 * Real.pi ^ 2 / (2 * T ^ 2) := by
    dsimp only [C]; rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]; norm_num
  have hquad_iff : ‖v‖ ^ 2 + 2 * C - 2 * mu / ‖r‖ = 0 ↔ visVivaEnergy mu r v = -C := by
    rw [visVivaEnergy_def, mul_div_assoc]; constructor <;> intro h <;> linarith
  rw [hquad_iff, keplerStatePeriod_eq_two_pi_mul_sqrt hmu]
  have h2pimu : 0 < 2 * Real.pi * mu := by positivity
  constructor
  · intro hperiod
    have hsqrt_pos : 0 < Real.sqrt (-1 / (8 * visVivaEnergy mu r v ^ 3)) := by
      have hdiv : Real.sqrt (-1 / (8 * visVivaEnergy mu r v ^ 3)) = T / (2 * Real.pi * mu) := by
        rw [eq_div_iff h2pimu.ne']; linarith
      rw [hdiv]; positivity
    have hrad_pos : 0 < -1 / (8 * visVivaEnergy mu r v ^ 3) := Real.sqrt_pos.mp hsqrt_pos
    have hE_neg : visVivaEnergy mu r v < 0 := by
      by_contra hge; push Not at hge
      have hle : -1 / (8 * visVivaEnergy mu r v ^ 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      linarith
    have hE_ne : visVivaEnergy mu r v ≠ 0 := hE_neg.ne
    have hsq : (2 * Real.pi * mu) ^ 2 * (-1 / (8 * visVivaEnergy mu r v ^ 3)) = T ^ 2 := by
      calc (2 * Real.pi * mu) ^ 2 * (-1 / (8 * visVivaEnergy mu r v ^ 3))
          = (2 * Real.pi * mu * Real.sqrt (-1 / (8 * visVivaEnergy mu r v ^ 3))) ^ 2 := by
              rw [mul_pow (2 * Real.pi * mu), Real.sq_sqrt hrad_pos.le]
        _ = T ^ 2 := by rw [hperiod]
    have hcube : (-visVivaEnergy mu r v) ^ 3 = C ^ 3 := by
      rw [hC3]; field_simp [hT.ne', hE_ne] at hsq ⊢; linarith
    have hneg_eq : -visVivaEnergy mu r v = C :=
      (pow_left_inj₀ (neg_nonneg.mpr hE_neg.le) hC_pos.le (by decide : 3 ≠ 0)).mp hcube
    linarith
  · intro hE
    rw [hE]
    have hrad : -1 / (8 * (-C) ^ 3) = (T / (2 * Real.pi * mu)) ^ 2 := by
      have hneg_pow : (-C) ^ 3 = -C ^ 3 := by ring
      rw [hneg_pow, hC3]; field_simp [hmu.ne', Real.pi_pos.ne', hT.ne']; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    field_simp [hmu.ne', Real.pi_pos.ne']

end EnergyAndPeriodDefs

section EnergyLinearIsometry

variable {E F : Type*} [NormedAddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [Module ℝ F]

@[simp, grind =] lemma visVivaEnergy_linearIsometry (U : E →ₗᵢ[ℝ] F) (mu : ℝ) (r v : E) :
    visVivaEnergy mu (U r) (U v) = visVivaEnergy mu r v := by
  rw [visVivaEnergy_def, visVivaEnergy_def, U.norm_map, U.norm_map]

@[simp, grind =] lemma keplerSemiMajorAxis_linearIsometry (U : E →ₗᵢ[ℝ] F) (mu : ℝ) (r v : E) :
    keplerSemiMajorAxis mu (U r) (U v) = keplerSemiMajorAxis mu r v := by
  rw [keplerSemiMajorAxis_def, keplerSemiMajorAxis_def, visVivaEnergy_linearIsometry]

@[simp, grind =] lemma keplerStatePeriod_linearIsometry (U : E →ₗᵢ[ℝ] F) (mu : ℝ) (r v : E) :
    keplerStatePeriod mu (U r) (U v) = keplerStatePeriod mu r v := by
  rw [keplerStatePeriod_def, keplerStatePeriod_def, keplerSemiMajorAxis_linearIsometry]

end EnergyLinearIsometry

/-! ### Vis-viva energy conservation and collinear velocity convexity -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pointwise conservation of vis-viva energy**: along any Keplerian solution $r$ on $I \subseteq
\mathbb{R}$, the specific mechanical energy $s \mapsto \mathcal{E}_\mu(r(s), \dot{r}(s))$ has
derivative $0$ at every $t \in I$. -/
theorem IsKeplerSolutionOn.hasDerivAt_visVivaEnergy {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ visVivaEnergy mu (r s) (deriv r s)) 0 t := by
  have hnorm_ne : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (hr.ne_zero ht)
  have hkin : HasDerivAt (fun s ↦ ‖deriv r s‖ ^ 2 / 2)
      ⟪deriv r t, keplerAccel mu (r t)⟫_ℝ t := by
    have hsq := (hasStrictFDerivAt_norm_sq (deriv r t)).hasFDerivAt.comp_hasDerivAt t
      (hr.hasDerivAt_deriv ht)
    refine (hsq.div_const 2).congr_deriv ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hnorm_deriv := (TauCeti.hasFDerivAt_norm_of_ne (hr.ne_zero ht)).comp_hasDerivAt t
    (hr.hasDerivAt ht)
  have hpot : HasDerivAt (fun s ↦ mu / ‖r s‖) (-(mu / ‖r t‖ ^ 3) * ⟪r t, deriv r t⟫_ℝ) t := by
    have hinv := ((hasDerivAt_inv hnorm_ne).scomp t hnorm_deriv).const_mul mu
    refine (hinv.congr_of_eventuallyEq (.of_forall fun s ↦ (div_eq_mul_inv mu ‖r s‖).symm))
      |>.congr_deriv ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hnorm_ne]
  refine (hkin.sub hpot).congr_deriv ?_
  rw [keplerAccel_def, real_inner_smul_right, real_inner_comm (r t) (deriv r t), sub_self]

/-- **Constancy of vis-viva energy on convex time domains**: if $r$ is a Keplerian solution on a
convex set $I \subseteq \mathbb{R}$, then $\mathcal{E}_\mu(r(t_1), \dot{r}(t_1)) =
\mathcal{E}_\mu(r(t_2), \dot{r}(t_2))$ for all $t_1, t_2 \in I$. -/
theorem IsKeplerSolutionOn.visVivaEnergy_eq_of_convex {mu : ℝ} {r : ℝ → E} {I : Set ℝ}
    (hr : IsKeplerSolutionOn mu r I) (hI : Convex ℝ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) :
    visVivaEnergy mu (r t₁) (deriv r t₁) = visVivaEnergy mu (r t₂) (deriv r t₂) := by
  have hle := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ visVivaEnergy mu (r s) (deriv r s)) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
    (fun s hs ↦ (hr.hasDerivAt_visVivaEnergy hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₂ ht₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- **Quadratic velocity expansion of vis-viva energy**:
$\mathcal{E}_\mu(r, v_0 + \alpha \Delta v) = \mathcal{E}_\mu(r, v_0) +
\alpha \langle v_0, \Delta v\rangle + \frac{1}{2}\alpha^2 \|\Delta v\|^2$. -/
theorem visVivaEnergy_add_smul (mu : ℝ) (r v₀ dv : E) (α : ℝ) :
    visVivaEnergy mu r (v₀ + α • dv) =
      visVivaEnergy mu r v₀ + α * ⟪v₀, dv⟫_ℝ + (α ^ 2 / 2) * ‖dv‖ ^ 2 := by
  rw [visVivaEnergy_def, visVivaEnergy_def, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Convex-combination defect identity** for vis-viva energy along a velocity segment:
$\mathcal{E}_\mu(r, v_0 + \alpha \Delta v) = (1 - \alpha)\mathcal{E}_\mu(r, v_0) +
\alpha \mathcal{E}_\mu(r, v_0 + \Delta v) - \frac{1}{2}\alpha(1 - \alpha)\|\Delta v\|^2$. -/
theorem visVivaEnergy_add_smul_convexComb (mu : ℝ) (r v₀ dv : E) (α : ℝ) :
    visVivaEnergy mu r (v₀ + α • dv) =
      (1 - α) * visVivaEnergy mu r v₀ + α * visVivaEnergy mu r (v₀ + dv) -
        (α * (1 - α) / 2) * ‖dv‖ ^ 2 := by
  have h1 : visVivaEnergy mu r (v₀ + dv) =
      visVivaEnergy mu r v₀ + 1 * ⟪v₀, dv⟫_ℝ + (1 ^ 2 / 2) * ‖dv‖ ^ 2 := by
    simpa only [one_smul] using visVivaEnergy_add_smul mu r v₀ dv 1
  rw [visVivaEnergy_add_smul, h1]
  ring

/-- **Convexity of vis-viva energy** along any affine velocity line $\alpha \mapsto v_0 +
\alpha \Delta v$. -/
theorem convexOn_visVivaEnergy_add_smul (mu : ℝ) (r v₀ dv : E) :
    ConvexOn ℝ Set.univ (fun α : ℝ ↦ visVivaEnergy mu r (v₀ + α • dv)) := by
  refine ⟨convex_univ, fun α₁ _ α₂ _ a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  have hvec : v₀ + (a * α₁ + b * α₂) • dv = (v₀ + α₁ • dv) + b • ((α₂ - α₁) • dv) := by
    rw [ha_eq]
    module
  have hend : (v₀ + α₁ • dv) + (α₂ - α₁) • dv = v₀ + α₂ • dv := by module
  dsimp only [smul_eq_mul]
  rw [hvec, visVivaEnergy_add_smul_convexComb, hend, ← ha_eq]
  have hnonneg : 0 ≤ (b * a / 2) * ‖(α₂ - α₁) • dv‖ ^ 2 := by positivity
  linarith

/-- **Preservation of bound negative energy under velocity interpolation**: if both endpoints $v_0$
and $v_0 + \Delta v$ have negative vis-viva energy at $r$, then $v_0 + \alpha \Delta v$ has
negative vis-viva energy for every $\alpha \in [0, 1]$. -/
theorem visVivaEnergy_add_smul_neg {mu : ℝ} {r v₀ dv : E}
    (h₀ : visVivaEnergy mu r v₀ < 0) (h₁ : visVivaEnergy mu r (v₀ + dv) < 0)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    visVivaEnergy mu r (v₀ + α • dv) < 0 := by
  rw [visVivaEnergy_add_smul_convexComb]
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hquad_nonneg : 0 ≤ (α * (1 - α) / 2) * ‖dv‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hα.1 hsub_nonneg) zero_le_two) (sq_nonneg ‖dv‖)
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · linarith
  · have hleft : (1 - α) * visVivaEnergy mu r v₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsub_nonneg h₀.le
    have hright : α * visVivaEnergy mu r (v₀ + dv) < 0 :=
      mul_neg_of_pos_of_neg hα_pos h₁
    linarith

end InnerProductSpace

/-! ### Circular Keplerian orbits -/

section CircularOrbitAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Circular Keplerian orbit
$r(t) = R \cos(\sqrt{\mu / R^3}\, t)\, p + R \sin(\sqrt{\mu / R^3}\, t)\, q$ of radius $R$ and
gravitational parameter $\mu$ in the plane spanned by $p, q \in E$. -/
noncomputable def circularKeplerOrbit (mu R : ℝ) (p q : E) (t : ℝ) : E :=
  (R * Real.cos (Real.sqrt (mu / R ^ 3) * t)) • p +
    (R * Real.sin (Real.sqrt (mu / R ^ 3) * t)) • q

lemma circularKeplerOrbit_def (mu R : ℝ) (p q : E) (t : ℝ) :
    circularKeplerOrbit mu R p q t =
      (R * Real.cos (Real.sqrt (mu / R ^ 3) * t)) • p +
        (R * Real.sin (Real.sqrt (mu / R ^ 3) * t)) • q := by rfl

@[simp, grind =] lemma circularKeplerOrbit_zero (mu R : ℝ) (p q : E) :
    circularKeplerOrbit mu R p q 0 = R • p := by simp [circularKeplerOrbit_def]

end CircularOrbitAlgebra

section CircularOrbitCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise velocity derivative of `Dynamics.circularKeplerOrbit`. -/
theorem hasDerivAt_circularKeplerOrbit (mu R : ℝ) (p q : E) (t : ℝ) :
    HasDerivAt (circularKeplerOrbit mu R p q)
      (-(R * Real.sqrt (mu / R ^ 3) * Real.sin (Real.sqrt (mu / R ^ 3) * t)) • p +
        (R * Real.sqrt (mu / R ^ 3) * Real.cos (Real.sqrt (mu / R ^ 3) * t)) • q) t := by
  set ω : ℝ := Real.sqrt (mu / R ^ 3)
  have hθ := ((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω)
  have hcos : HasDerivAt (fun s : ℝ ↦ R * Real.cos (ω * s))
      (-(R * ω * Real.sin (ω * t))) t := by
    refine ((Real.hasDerivAt_cos (ω * t)).comp t hθ).const_mul R |>.congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun s : ℝ ↦ R * Real.sin (ω * s))
      (R * ω * Real.cos (ω * t)) t := by
    refine ((Real.hasDerivAt_sin (ω * t)).comp t hθ).const_mul R |>.congr_deriv ?_
    ring
  exact (hcos.smul_const p).add (hsin.smul_const q)

/-- Velocity formula for `Dynamics.circularKeplerOrbit` at time $t \in \mathbb{R}$. -/
theorem deriv_circularKeplerOrbit (mu R : ℝ) (p q : E) (t : ℝ) :
    deriv (circularKeplerOrbit mu R p q) t =
      -(R * Real.sqrt (mu / R ^ 3) * Real.sin (Real.sqrt (mu / R ^ 3) * t)) • p +
        (R * Real.sqrt (mu / R ^ 3) * Real.cos (Real.sqrt (mu / R ^ 3) * t)) • q :=
  (hasDerivAt_circularKeplerOrbit mu R p q t).deriv

/-- Second derivative of `Dynamics.circularKeplerOrbit` at time $t \in \mathbb{R}$. -/
lemma hasDerivAt_deriv_circularKeplerOrbit (mu R : ℝ) (p q : E) (t : ℝ) :
    HasDerivAt (deriv (circularKeplerOrbit mu R p q))
      (-(Real.sqrt (mu / R ^ 3) ^ 2) • circularKeplerOrbit mu R p q t) t := by
  set ω : ℝ := Real.sqrt (mu / R ^ 3)
  have hev : deriv (circularKeplerOrbit mu R p q) =
      fun s ↦ (-(R * ω * Real.sin (ω * s))) • p + (R * ω * Real.cos (ω * s)) • q := by
    funext s
    rw [deriv_circularKeplerOrbit]
  rw [hev]
  have hθ := ((hasDerivAt_id t).const_mul ω).congr_deriv (mul_one ω)
  have h1 : HasDerivAt (fun s : ℝ ↦ -(R * ω * Real.sin (ω * s)))
      (-(ω ^ 2 * (R * Real.cos (ω * t)))) t := by
    refine (((Real.hasDerivAt_sin (ω * t)).comp t hθ).const_mul (R * ω)).neg.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ R * ω * Real.cos (ω * s))
      (-(ω ^ 2 * (R * Real.sin (ω * t)))) t := by
    refine (((Real.hasDerivAt_cos (ω * t)).comp t hθ).const_mul (R * ω)).congr_deriv ?_
    ring
  refine ((h1.smul_const p).add (h2.smul_const q)).congr_deriv ?_
  rw [circularKeplerOrbit_def]
  dsimp only [ω]
  module

end CircularOrbitCalculus

section CircularOrbitInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_orthog_linComb {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) (a b : ℝ) :
    ‖a • p + b • q‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hpq, mul_zero, mul_zero,
    mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hp, hq, mul_one,
    mul_one, sq_abs, sq_abs]

/-- Along a circular orbit spanned by orthonormal vectors $p, q \in E$ with radius $R > 0$, the
orbital radius is identically $\|r(t)\| = R$. -/
theorem norm_circularKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0)
    {R : ℝ} (hR : 0 < R) (mu t : ℝ) :
    ‖circularKeplerOrbit mu R p q t‖ = R := by
  have hsq : ‖circularKeplerOrbit mu R p q t‖ ^ 2 = R ^ 2 := by
    rw [circularKeplerOrbit_def, norm_sq_orthog_linComb hp hq hpq]
    calc (R * Real.cos (Real.sqrt (mu / R ^ 3) * t)) ^ 2 +
          (R * Real.sin (Real.sqrt (mu / R ^ 3) * t)) ^ 2
        = R ^ 2 * (Real.cos (Real.sqrt (mu / R ^ 3) * t) ^ 2 +
            Real.sin (Real.sqrt (mu / R ^ 3) * t) ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (pow_left_inj₀ (norm_nonneg _) hR.le (by decide : 2 ≠ 0)).mp hsq

/-- **Global circular Keplerian solution**: for orthonormal $p, q \in E$, radius $R > 0$, and
parameter $\mu > 0$, `Dynamics.circularKeplerOrbit mu R p q` is a global Keplerian solution on
$\mathbb{R}$. -/
theorem isKeplerSolutionOn_circularKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {R mu : ℝ} (hR : 0 < R) (hmu : 0 < mu) :
    IsKeplerSolutionOn mu (circularKeplerOrbit mu R p q) Set.univ := by
  intro t _
  have hnorm : ‖circularKeplerOrbit mu R p q t‖ = R :=
    norm_circularKeplerOrbit hp hq hpq hR mu t
  refine ⟨norm_ne_zero_iff.mp (hnorm.symm ▸ hR.ne'),
    (hasDerivAt_circularKeplerOrbit mu R p q t).differentiableAt, ?_⟩
  refine (hasDerivAt_deriv_circularKeplerOrbit mu R p q t).congr_deriv ?_
  rw [keplerAccel_def, hnorm, Real.sq_sqrt (div_nonneg hmu.le (pow_nonneg hR.le 3))]

/-- Specific mechanical energy $\mathcal{E}_\mu(r(t), \dot{r}(t)) = -\mu / (2 R)$ along
`Dynamics.circularKeplerOrbit` ($R > 0$, $\mu > 0$). -/
theorem visVivaEnergy_circularKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {R mu : ℝ} (hR : 0 < R) (hmu : 0 < mu) (t : ℝ) :
    visVivaEnergy mu (circularKeplerOrbit mu R p q t)
      (deriv (circularKeplerOrbit mu R p q) t) = -mu / (2 * R) := by
  set ω : ℝ := Real.sqrt (mu / R ^ 3)
  have hvel_sq : ‖deriv (circularKeplerOrbit mu R p q) t‖ ^ 2 = mu / R := by
    rw [deriv_circularKeplerOrbit, norm_sq_orthog_linComb hp hq hpq]
    calc (-(R * ω * Real.sin (ω * t))) ^ 2 + (R * ω * Real.cos (ω * t)) ^ 2
        = R ^ 2 * ω ^ 2 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by ring
      _ = R ^ 2 * (mu / R ^ 3) := by
          rw [Real.sin_sq_add_cos_sq, mul_one,
            Real.sq_sqrt (div_nonneg hmu.le (pow_nonneg hR.le 3))]
      _ = mu / R := by field_simp [hR.ne']
  rw [visVivaEnergy_def, hvel_sq, norm_circularKeplerOrbit hp hq hpq hR mu t]
  field_simp [hR.ne']
  ring

/-- Semi-major axis $a_\mu(r(t), \dot{r}(t)) = R$ along `Dynamics.circularKeplerOrbit`
($R > 0$, $\mu > 0$). -/
theorem keplerSemiMajorAxis_circularKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {R mu : ℝ} (hR : 0 < R) (hmu : 0 < mu) (t : ℝ) :
    keplerSemiMajorAxis mu (circularKeplerOrbit mu R p q t)
      (deriv (circularKeplerOrbit mu R p q) t) = R := by
  rw [keplerSemiMajorAxis_def, visVivaEnergy_circularKeplerOrbit hp hq hpq hR hmu t]
  field_simp [hmu.ne', hR.ne']

/-- State orbital period $T_\mu(r(t), \dot{r}(t)) = 2\pi / \sqrt{\mu / R^3}$ along
`Dynamics.circularKeplerOrbit` ($R > 0$, $\mu > 0$). -/
theorem keplerStatePeriod_circularKeplerOrbit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫_ℝ = 0) {R mu : ℝ} (hR : 0 < R) (hmu : 0 < mu) (t : ℝ) :
    keplerStatePeriod mu (circularKeplerOrbit mu R p q t)
      (deriv (circularKeplerOrbit mu R p q) t) = 2 * Real.pi / Real.sqrt (mu / R ^ 3) := by
  rw [keplerStatePeriod_def, keplerSemiMajorAxis_circularKeplerOrbit hp hq hpq hR hmu t,
    keplerPeriodOfSma_def, show R ^ 3 / mu = (mu / R ^ 3)⁻¹ by rw [inv_div], Real.sqrt_inv,
    ← div_eq_mul_inv]

end CircularOrbitInnerProduct

end Dynamics
