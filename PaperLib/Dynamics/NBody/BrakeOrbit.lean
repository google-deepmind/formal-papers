module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Brake Orbits and Symmetries of Autonomous Second-Order ODEs

Coordinate-free qualitative theory of autonomous second-order ordinary differential equations
$\ddot{q}(t) = F(q(t))$ on arbitrary real normed vector spaces (requiring neither completeness nor
finite dimensionality), together with harmonic-oscillator brake and dropped orbit witnesses:

- **Second-order ODEs and brake orbits**: `Dynamics.IsSecondOrderSolOn` with time-shift
  (`Dynamics.isSecondOrderSolOn_add_const`), time-reversal (`Dynamics.isSecondOrderSolOn_neg`),
  point-reflection time-reversal (`Dynamics.isSecondOrderSolOn_two_mul_sub`), and continuous-affine
  equivariance (`Dynamics.isSecondOrderSolOn_comp_affine`); brake instants `Dynamics.IsBrakeAt`,
  brake orbits `Dynamics.IsBrakeOrbit`, and dropped orbits `Dynamics.IsDroppedOrbit`.
- **Cauchy–Lipschitz uniqueness and brake time-reversal**: connected-open uniqueness of positions
  and velocities `Dynamics.eqOn_of_isSecondOrderSolOn` and global uniqueness
  `Dynamics.eq_of_isSecondOrderSolOn_univ`; local brake reflection of positions and velocities
  (`Dynamics.eq_sub_of_isBrakeAt_Ioo`, `Dynamics.deriv_add_eq_neg_deriv_sub_of_isBrakeAt_Ioo`); and
  global evenness of positions and oddness of velocities for dropped orbits
  (`Dynamics.apply_neg_eq_of_isDroppedOrbit`, `Dynamics.deriv_neg_eq_neg_of_isDroppedOrbit`).
- **Periodic brake shuttling**: half-period reflection symmetry and second brake instant
  (`Dynamics.half_period_add_eq_sub_of_periodic_isDroppedOrbit`,
  `Dynamics.isBrakeAt_half_period_of_periodic_isDroppedOrbit`), together with the period-halving
  criterion and minimal-period endpoint distinctness
  (`Dynamics.periodic_half_of_eq_zero_of_periodic_isDroppedOrbit`,
  `Dynamics.ne_half_period_of_minimal_period_isDroppedOrbit`).
- **Harmonic-oscillator witnesses**: positive dropped/brake witnesses `Real.cos` and `Real.sin`
  together with the negative witness `Dynamics.not_isDroppedOrbit_sin` separating brake orbits from
  dropped orbits.

## Main declarations

- `Dynamics.IsSecondOrderSolOn`, `Dynamics.isSecondOrderSolOn_add_const`,
  `Dynamics.isSecondOrderSolOn_neg`, `Dynamics.isSecondOrderSolOn_two_mul_sub`,
  `Dynamics.isSecondOrderSolOn_comp_affine`, `Dynamics.IsBrakeAt`, `Dynamics.IsBrakeOrbit`,
  `Dynamics.IsDroppedOrbit`, `Dynamics.IsDroppedOrbit.isBrakeOrbit`,
  `Dynamics.isDroppedOrbit_add_const_of_isBrakeAt`.
- `Dynamics.eqOn_of_isSecondOrderSolOn`, `Dynamics.eq_of_isSecondOrderSolOn_univ`,
  `Dynamics.eq_sub_of_isBrakeAt_Ioo`, `Dynamics.deriv_add_eq_neg_deriv_sub_of_isBrakeAt_Ioo`,
  `Dynamics.apply_neg_eq_of_isDroppedOrbit`, `Dynamics.deriv_neg_eq_neg_of_isDroppedOrbit`.
- `Dynamics.half_period_add_eq_sub_of_periodic_isDroppedOrbit`,
  `Dynamics.isBrakeAt_half_period_of_periodic_isDroppedOrbit`,
  `Dynamics.periodic_half_of_eq_zero_of_periodic_isDroppedOrbit`,
  `Dynamics.ne_half_period_of_minimal_period_isDroppedOrbit`.
- `Dynamics.isSecondOrderSolOn_cos`, `Dynamics.isDroppedOrbit_cos`, `Dynamics.isBrakeOrbit_cos`,
  `Dynamics.isSecondOrderSolOn_sin`, `Dynamics.isBrakeOrbit_sin`, `Dynamics.not_isDroppedOrbit_sin`.

## References

* Richard Montgomery, *Dropping Bodies*, arXiv:2207.02582 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped Topology

/-! ### Autonomous second-order ODEs, brake instants, and dropped orbits -/

section SecondOrderODE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A curve $q : \mathbb{R} \to X$ solves the autonomous second-order differential equation
$\ddot{q}(t) = F(q(t))$ on $I \subseteq \mathbb{R}$ if at every $t \in I$ the curve $q$ is
differentiable at $t$ and `deriv q` has derivative $F(q(t))$ at $t$. -/
def IsSecondOrderSolOn (F : X → X) (q : ℝ → X) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ q t ∧ HasDerivAt (deriv q) (F (q t)) t

lemma isSecondOrderSolOn_def (F : X → X) (q : ℝ → X) (I : Set ℝ) :
    IsSecondOrderSolOn F q I =
      (∀ t ∈ I, DifferentiableAt ℝ q t ∧ HasDerivAt (deriv q) (F (q t)) t) := by rfl

@[simp, grind =]
lemma isSecondOrderSolOn_iff {F : X → X} {q : ℝ → X} {I : Set ℝ} :
    IsSecondOrderSolOn F q I ↔
      ∀ t ∈ I, DifferentiableAt ℝ q t ∧ HasDerivAt (deriv q) (F (q t)) t := by rfl

lemma IsSecondOrderSolOn.differentiableAt {F : X → X} {q : ℝ → X} {I : Set ℝ}
    (hq : IsSecondOrderSolOn F q I) {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ q t := (hq t ht).1

lemma IsSecondOrderSolOn.hasDerivAt {F : X → X} {q : ℝ → X} {I : Set ℝ}
    (hq : IsSecondOrderSolOn F q I) {t : ℝ} (ht : t ∈ I) : HasDerivAt q (deriv q t) t :=
  (hq.differentiableAt ht).hasDerivAt

lemma IsSecondOrderSolOn.hasDerivAt_deriv {F : X → X} {q : ℝ → X} {I : Set ℝ}
    (hq : IsSecondOrderSolOn F q I) {t : ℝ} (ht : t ∈ I) : HasDerivAt (deriv q) (F (q t)) t :=
  (hq t ht).2

lemma IsSecondOrderSolOn.mono {F : X → X} {q : ℝ → X} {I J : Set ℝ}
    (hq : IsSecondOrderSolOn F q I) (hJI : J ⊆ I) : IsSecondOrderSolOn F q J :=
  fun t ht ↦ hq t (hJI ht)

/-- **Time-translation invariance** of `Dynamics.IsSecondOrderSolOn`: shifting time by $t_0 \in
\mathbb{R}$ maps a solution on $I$ to a solution on $\{t \mid t + t_0 \in I\}$. -/
theorem isSecondOrderSolOn_add_const {F : X → X} {q : ℝ → X} {I : Set ℝ}
    (hq : IsSecondOrderSolOn F q I) (t₀ : ℝ) :
    IsSecondOrderSolOn F (fun t ↦ q (t + t₀)) {t | t + t₀ ∈ I} := by
  intro t ht
  refine ⟨((hq.hasDerivAt ht).comp_add_const t t₀).differentiableAt, ?_⟩
  rw [show deriv (fun s ↦ q (s + t₀)) = fun s ↦ deriv q (s + t₀) from
    funext fun s ↦ deriv_comp_add_const q t₀ s]
  exact (hq.hasDerivAt_deriv ht).comp_add_const t t₀

/-- **Time-reversal invariance** of `Dynamics.IsSecondOrderSolOn`: reversing time $t \mapsto -t$
maps a solution on $I$ to a solution on $\{t \mid -t \in I\}$. -/
theorem isSecondOrderSolOn_neg {F : X → X} {q : ℝ → X} {I : Set ℝ}
    (hq : IsSecondOrderSolOn F q I) :
    IsSecondOrderSolOn F (fun t ↦ q (-t)) {t | -t ∈ I} := by
  intro t ht
  have hd : HasDerivAt (fun s ↦ q (-s)) (-deriv q (-t)) t := by
    simpa [Function.comp_def] using (hq.hasDerivAt ht).scomp t (hasDerivAt_neg t)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show deriv (fun s ↦ q (-s)) = fun s ↦ -deriv q (-s) from funext fun s ↦ deriv_comp_neg q s]
  have hd2 : HasDerivAt (fun s ↦ deriv q (-s)) (-F (q (-t))) t := by
    simpa [Function.comp_def] using (hq.hasDerivAt_deriv ht).scomp t (hasDerivAt_neg t)
  exact hd2.neg.congr_deriv (neg_neg _)

/-- **Point-reflection time-reversal invariance** of `Dynamics.IsSecondOrderSolOn`: reflecting time
about $t_0 \in \mathbb{R}$ via $t \mapsto 2 t_0 - t$ maps a solution on $I$ to a solution on
$\{t \mid 2 t_0 - t \in I\}$. -/
theorem isSecondOrderSolOn_two_mul_sub {F : X → X} {q : ℝ → X} {I : Set ℝ}
    (hq : IsSecondOrderSolOn F q I) (t₀ : ℝ) :
    IsSecondOrderSolOn F (fun t ↦ q (2 * t₀ - t)) {t | 2 * t₀ - t ∈ I} := by
  have hrev := isSecondOrderSolOn_neg (isSecondOrderSolOn_add_const hq (2 * t₀))
  simpa [sub_eq_neg_add] using hrev

/-- **Continuous-affine equivariance** of `Dynamics.IsSecondOrderSolOn`: on an open set $I$,
post-composing a solution $q$ with $x \mapsto L(x) + c$ for $L : X \to_L X$ yields a solution
whenever $F(L(q(t)) + c) = L(F(q(t)))$ on $I$. -/
theorem isSecondOrderSolOn_comp_affine {F : X → X} {q : ℝ → X} {I : Set ℝ}
    (hI : IsOpen I) (hq : IsSecondOrderSolOn F q I) (L : X →L[ℝ] X) (c : X)
    (heq : ∀ t ∈ I, F (L (q t) + c) = L (F (q t))) :
    IsSecondOrderSolOn F (fun t ↦ L (q t) + c) I := by
  intro t ht
  have hd1 : ∀ s ∈ I, HasDerivAt (fun u ↦ L (q u) + c) (L (deriv q s)) s := fun s hs ↦ by
    simpa using (L.hasFDerivAt.comp_hasDerivAt s (hq.hasDerivAt hs)).add_const c
  refine ⟨(hd1 t ht).differentiableAt, ?_⟩
  have hev : deriv (fun u ↦ L (q u) + c) =ᶠ[𝓝 t] fun s ↦ L (deriv q s) := by
    filter_upwards [hI.mem_nhds ht] with s hs using (hd1 s hs).deriv
  rw [heq t ht]
  exact (L.hasFDerivAt.comp_hasDerivAt t (hq.hasDerivAt_deriv ht)).congr_of_eventuallyEq hev

/-- A curve $q : \mathbb{R} \to X$ has a **brake instant** at $t_0 \in \mathbb{R}$ if its velocity
`deriv q t₀` vanishes. -/
def IsBrakeAt (q : ℝ → X) (t₀ : ℝ) : Prop := deriv q t₀ = 0

lemma isBrakeAt_def (q : ℝ → X) (t₀ : ℝ) : IsBrakeAt q t₀ = (deriv q t₀ = 0) := by rfl

@[simp, grind =]
lemma isBrakeAt_iff {q : ℝ → X} {t₀ : ℝ} : IsBrakeAt q t₀ ↔ deriv q t₀ = 0 := by rfl

/-- A **brake orbit** of $\ddot{q} = F(q)$ is a global solution $q : \mathbb{R} \to X$ admitting at
least one brake instant $t_0 \in \mathbb{R}$ with $\dot{q}(t_0) = 0$. -/
def IsBrakeOrbit (F : X → X) (q : ℝ → X) : Prop :=
  IsSecondOrderSolOn F q Set.univ ∧ ∃ t₀, IsBrakeAt q t₀

lemma isBrakeOrbit_def (F : X → X) (q : ℝ → X) :
    IsBrakeOrbit F q = (IsSecondOrderSolOn F q Set.univ ∧ ∃ t₀, IsBrakeAt q t₀) := by rfl

@[simp, grind =]
lemma isBrakeOrbit_iff {F : X → X} {q : ℝ → X} :
    IsBrakeOrbit F q ↔ IsSecondOrderSolOn F q Set.univ ∧ ∃ t₀, IsBrakeAt q t₀ := by rfl

lemma IsBrakeOrbit.isSecondOrderSolOn {F : X → X} {q : ℝ → X} (hq : IsBrakeOrbit F q) :
    IsSecondOrderSolOn F q Set.univ := hq.1

/-- A **dropped orbit** (or free-fall orbit from $t = 0$) of $\ddot{q} = F(q)$ is a global solution
$q : \mathbb{R} \to X$ released from rest at $t = 0$ ($\dot{q}(0) = 0$). -/
def IsDroppedOrbit (F : X → X) (q : ℝ → X) : Prop :=
  IsSecondOrderSolOn F q Set.univ ∧ IsBrakeAt q 0

lemma isDroppedOrbit_def (F : X → X) (q : ℝ → X) :
    IsDroppedOrbit F q = (IsSecondOrderSolOn F q Set.univ ∧ IsBrakeAt q 0) := by rfl

@[simp, grind =]
lemma isDroppedOrbit_iff {F : X → X} {q : ℝ → X} :
    IsDroppedOrbit F q ↔ IsSecondOrderSolOn F q Set.univ ∧ IsBrakeAt q 0 := by rfl

lemma IsDroppedOrbit.isSecondOrderSolOn {F : X → X} {q : ℝ → X} (hq : IsDroppedOrbit F q) :
    IsSecondOrderSolOn F q Set.univ := hq.1

lemma IsDroppedOrbit.isBrakeAt_zero {F : X → X} {q : ℝ → X} (hq : IsDroppedOrbit F q) :
    IsBrakeAt q 0 := hq.2

/-- Every dropped orbit is a brake orbit (with brake instant $t_0 = 0$). -/
theorem IsDroppedOrbit.isBrakeOrbit {F : X → X} {q : ℝ → X} (hq : IsDroppedOrbit F q) :
    IsBrakeOrbit F q := ⟨hq.1, 0, hq.2⟩

/-- Translating time to a brake instant $t_0$ converts any global solution into a dropped orbit. -/
theorem isDroppedOrbit_add_const_of_isBrakeAt {F : X → X} {q : ℝ → X} {t₀ : ℝ}
    (hq : IsSecondOrderSolOn F q Set.univ) (hb : IsBrakeAt q t₀) :
    IsDroppedOrbit F (fun t ↦ q (t + t₀)) := by
  refine ⟨by simpa using isSecondOrderSolOn_add_const hq t₀, ?_⟩
  rw [isBrakeAt_iff, deriv_comp_add_const, zero_add]
  exact hb

end SecondOrderODE

/-! ### Cauchy–Lipschitz uniqueness and brake time-reversal -/

section Uniqueness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Cauchy–Lipschitz uniqueness for $C^1$ autonomous second-order ODEs**: if $\Omega \subseteq X$
is open, $F$ is $C^1$ at every point of $\Omega$, and $q_1, q_2$ solve $\ddot{q} = F(q)$ on an open
preconnected set $I \subseteq \mathbb{R}$ with values in $\Omega$ and matching position and velocity
at $t_0 \in I$, then $q_1$ and $q_2$ (together with their velocities) agree on all of $I$. -/
theorem eqOn_of_isSecondOrderSolOn {F : X → X} {Ω : Set X} {q₁ q₂ : ℝ → X} {I : Set ℝ} {t₀ : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq₁ : IsSecondOrderSolOn F q₁ I) (hq₂ : IsSecondOrderSolOn F q₂ I)
    (hmem₁ : ∀ t ∈ I, q₁ t ∈ Ω) (hmem₂ : ∀ t ∈ I, q₂ t ∈ Ω)
    (heq_pos : q₁ t₀ = q₂ t₀) (heq_vel : deriv q₁ t₀ = deriv q₂ t₀) :
    Set.EqOn q₁ q₂ I ∧ Set.EqOn (deriv q₁) (deriv q₂) I := by
  let V : X × X → X × X := fun p ↦ (p.2, F p.1)
  let γ₁ : ℝ → X × X := fun t ↦ (q₁ t, deriv q₁ t)
  let γ₂ : ℝ → X × X := fun t ↦ (q₂ t, deriv q₂ t)
  have hd₁ : ∀ t ∈ I, HasDerivAt γ₁ (V (γ₁ t)) t :=
    fun t ht ↦ (hq₁.hasDerivAt ht).prodMk (hq₁.hasDerivAt_deriv ht)
  have hd₂ : ∀ t ∈ I, HasDerivAt γ₂ (V (γ₂ t)) t :=
    fun t ht ↦ (hq₂.hasDerivAt ht).prodMk (hq₂.hasDerivAt_deriv ht)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI_conn
  let g₁ : I → X × X := fun x ↦ γ₁ x.val
  let g₂ : I → X × X := fun x ↦ γ₂ x.val
  have hcont₁ : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp
    fun t ht ↦ (hd₁ t ht).continuousAt.continuousWithinAt
  have hcont₂ : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp
    fun t ht ↦ (hd₂ t ht).continuousAt.continuousWithinAt
  let A : Set I := {x | g₁ x = g₂ x}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    have hV_cd : ContDiffAt ℝ 1 V (γ₁ x.val) :=
      contDiffAt_snd.prodMk ((hF (q₁ x.val) (hmem₁ x.val x.property)).comp
        (γ₁ x.val) contDiffAt_fst)
    obtain ⟨K, s, hs_nhds, hLip⟩ := hV_cd.exists_lipschitzOnWith
    let sΩ : Set (X × X) := s ∩ (Ω ×ˢ Set.univ)
    have hsΩ₁ : sΩ ∈ 𝓝 (γ₁ x.val) :=
      Filter.inter_mem hs_nhds ((hΩ.prod isOpen_univ).mem_nhds ⟨hmem₁ x.val x.property, trivial⟩)
    have hsΩ₂ : sΩ ∈ 𝓝 (γ₂ x.val) := by
      have hx' : γ₁ x.val = γ₂ x.val := hx
      exact Filter.inter_mem (hx' ▸ hs_nhds)
        ((hΩ.prod isOpen_univ).mem_nhds ⟨hmem₂ x.val x.property, trivial⟩)
    have hev₁ : ∀ᶠ t in 𝓝 x.val, HasDerivAt γ₁ (V (γ₁ t)) t ∧ γ₁ t ∈ sΩ := by
      filter_upwards [hI_open.mem_nhds x.property,
        (hd₁ x.val x.property).continuousAt.eventually hsΩ₁]
        with t htI hts using ⟨hd₁ t htI, hts⟩
    have hev₂ : ∀ᶠ t in 𝓝 x.val, HasDerivAt γ₂ (V (γ₂ t)) t ∧ γ₂ t ∈ sΩ := by
      filter_upwards [hI_open.mem_nhds x.property,
        (hd₂ x.val x.property).continuousAt.eventually hsΩ₂]
        with t htI hts using ⟨hd₂ t htI, hts⟩
    exact continuous_subtypeVal.continuousAt.eventually <|
      ODE_solution_unique_of_eventually (.of_forall fun _ ↦ hLip.mono Set.inter_subset_left)
        hev₁ hev₂ hx
  have hA_univ : A = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hcont₁ hcont₂, hA_open⟩ ⟨⟨t₀, ht₀⟩, Prod.ext heq_pos heq_vel⟩
  exact ⟨fun t ht ↦ congr_arg Prod.fst (Set.eq_univ_iff_forall.mp hA_univ ⟨t, ht⟩),
    fun t ht ↦ congr_arg Prod.snd (Set.eq_univ_iff_forall.mp hA_univ ⟨t, ht⟩)⟩

/-- **Global Cauchy–Lipschitz uniqueness** for $C^1$ autonomous second-order ODEs on $\mathbb{R}$.
-/
theorem eq_of_isSecondOrderSolOn_univ {F : X → X} {Ω : Set X} {q₁ q₂ : ℝ → X} {t₀ : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hq₁ : IsSecondOrderSolOn F q₁ Set.univ) (hq₂ : IsSecondOrderSolOn F q₂ Set.univ)
    (hmem₁ : ∀ t, q₁ t ∈ Ω) (hmem₂ : ∀ t, q₂ t ∈ Ω)
    (heq_pos : q₁ t₀ = q₂ t₀) (heq_vel : deriv q₁ t₀ = deriv q₂ t₀) : q₁ = q₂ :=
  funext fun t ↦ (eqOn_of_isSecondOrderSolOn hΩ hF isOpen_univ isPreconnected_univ
    (Set.mem_univ t₀) hq₁ hq₂ (fun s _ ↦ hmem₁ s) (fun s _ ↦ hmem₂ s) heq_pos heq_vel).1
    (Set.mem_univ t)

private lemma eqOn_two_mul_sub_of_isBrakeAt_Ioo {F : X → X} {Ω : Set X} {q : ℝ → X} {t₀ R : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x) (hR : 0 < R)
    (hq : IsSecondOrderSolOn F q (Set.Ioo (t₀ - R) (t₀ + R)))
    (hmem : ∀ t ∈ Set.Ioo (t₀ - R) (t₀ + R), q t ∈ Ω) (hb : IsBrakeAt q t₀) :
    Set.EqOn q (fun t ↦ q (2 * t₀ - t)) (Set.Ioo (t₀ - R) (t₀ + R)) ∧
      Set.EqOn (deriv q) (deriv (fun t ↦ q (2 * t₀ - t))) (Set.Ioo (t₀ - R) (t₀ + R)) := by
  let I : Set ℝ := Set.Ioo (t₀ - R) (t₀ + R)
  have hrefl : ∀ t ∈ I, 2 * t₀ - t ∈ I := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hq₂ : IsSecondOrderSolOn F (fun t ↦ q (2 * t₀ - t)) I :=
    (isSecondOrderSolOn_two_mul_sub hq t₀).mono hrefl
  have ht₀ : t₀ ∈ I := ⟨by linarith, by linarith⟩
  have hvel : deriv q t₀ = deriv (fun t ↦ q (2 * t₀ - t)) t₀ := by
    rw [deriv_comp_const_sub, show 2 * t₀ - t₀ = t₀ by ring, hb, neg_zero]
  exact eqOn_of_isSecondOrderSolOn hΩ hF isOpen_Ioo isPreconnected_Ioo ht₀ hq hq₂ hmem
    (fun t ht ↦ hmem (2 * t₀ - t) (hrefl t ht)) (by congr 1; ring) hvel

/-- **Local brake reflection symmetry**: if $q$ solves $\ddot{q} = F(q)$ on $(t_0 - R, t_0 + R)$
with values in $\Omega$ and brakes at $t_0$, then $q(t_0 + h) = q(t_0 - h)$ for all $|h| < R$. -/
theorem eq_sub_of_isBrakeAt_Ioo {F : X → X} {Ω : Set X} {q : ℝ → X} {t₀ R h : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hq : IsSecondOrderSolOn F q (Set.Ioo (t₀ - R) (t₀ + R)))
    (hmem : ∀ t ∈ Set.Ioo (t₀ - R) (t₀ + R), q t ∈ Ω)
    (hb : IsBrakeAt q t₀) (hh : |h| < R) : q (t₀ + h) = q (t₀ - h) := by
  have hR : 0 < R := (abs_nonneg h).trans_lt hh
  obtain ⟨hh_gt, hh_lt⟩ := abs_lt.mp hh
  have heq := (eqOn_two_mul_sub_of_isBrakeAt_Ioo hΩ hF hR hq hmem hb).1
    (x := t₀ + h) ⟨by linarith, by linarith⟩
  simpa [show 2 * t₀ - (t₀ + h) = t₀ - h by ring] using heq

/-- **Local brake velocity antisymmetry**: if $\Omega \subseteq X$ is open, $F$ is $C^1$ at every
point of $\Omega$, and $q$ solves $\ddot{q} = F(q)$ on $(t_0 - R, t_0 + R)$ with values in $\Omega$
and brakes at $t_0$, then $\dot{q}(t_0 + h) = -\dot{q}(t_0 - h)$ for all $|h| < R$. -/
theorem deriv_add_eq_neg_deriv_sub_of_isBrakeAt_Ioo {F : X → X} {Ω : Set X} {q : ℝ → X}
    {t₀ R h : ℝ} (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hq : IsSecondOrderSolOn F q (Set.Ioo (t₀ - R) (t₀ + R)))
    (hmem : ∀ t ∈ Set.Ioo (t₀ - R) (t₀ + R), q t ∈ Ω)
    (hb : IsBrakeAt q t₀) (hh : |h| < R) : deriv q (t₀ + h) = -deriv q (t₀ - h) := by
  have hR : 0 < R := (abs_nonneg h).trans_lt hh
  obtain ⟨hh_gt, hh_lt⟩ := abs_lt.mp hh
  have heq := (eqOn_two_mul_sub_of_isBrakeAt_Ioo hΩ hF hR hq hmem hb).2
    (x := t₀ + h) ⟨by linarith, by linarith⟩
  rwa [deriv_comp_const_sub, show 2 * t₀ - (t₀ + h) = t₀ - h by ring] at heq

/-- **Global time-reversal symmetry of dropped orbits**: any dropped orbit taking values in an open
set $\Omega$ on which $F$ is $C^1$ is an even function of time, $q(-t) = q(t)$ for all
$t \in \mathbb{R}$. -/
theorem apply_neg_eq_of_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q) (t : ℝ) : q (-t) = q t := by
  have hq_neg : IsSecondOrderSolOn F (fun s ↦ q (-s)) Set.univ := by
    simpa using isSecondOrderSolOn_neg hq.isSecondOrderSolOn
  have hvel : deriv (fun s ↦ q (-s)) 0 = deriv q 0 := by
    rw [deriv_comp_neg, neg_zero, hq.isBrakeAt_zero, neg_zero]
  exact congr_fun (eq_of_isSecondOrderSolOn_univ hΩ hF hq_neg hq.isSecondOrderSolOn
    (fun s ↦ hmem (-s)) hmem (by simp) hvel) t

/-- **Global velocity oddness of dropped orbits**: for any dropped orbit $q$ taking values in an
open set $\Omega$ on which $F$ is $C^1$, the velocity is an odd function of time,
$\dot{q}(-t) = -\dot{q}(t)$ for all $t \in \mathbb{R}$. -/
theorem deriv_neg_eq_neg_of_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q) (t : ℝ) : deriv q (-t) = -deriv q t := by
  have h := deriv_add_eq_neg_deriv_sub_of_isBrakeAt_Ioo hΩ hF
    (hq.isSecondOrderSolOn.mono (Set.subset_univ _)) (fun s _ ↦ hmem s) hq.isBrakeAt_zero
    (R := |t| + 1) (h := -t) (by rw [abs_neg]; linarith)
  simpa using h

end Uniqueness

/-! ### Periodic brake shuttling and dyadic subperiod dichotomy -/

section PeriodicBrake

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Half-period reflection symmetry**: if a dropped orbit $q$ is periodic with period $T$, then
$q(T / 2 + h) = q(T / 2 - h)$ for all $h \in \mathbb{R}$. -/
theorem half_period_add_eq_sub_of_periodic_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    {T : ℝ} (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q) (hper : Function.Periodic q T) (h : ℝ) :
    q (T / 2 + h) = q (T / 2 - h) := by
  calc q (T / 2 + h) = q ((h - T / 2) + T) := by ring_nf
    _ = q (h - T / 2) := hper (h - T / 2)
    _ = q (-(h - T / 2)) := (apply_neg_eq_of_isDroppedOrbit hΩ hF hmem hq (h - T / 2)).symm
    _ = q (T / 2 - h) := by ring_nf

/-- **Half-period brake theorem**: every $T$-periodic dropped orbit has a second brake instant at
$T / 2$, shuttling back and forth between $q(0)$ and $q(T / 2)$. -/
theorem isBrakeAt_half_period_of_periodic_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    {T : ℝ} (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q) (hper : Function.Periodic q T) :
    IsBrakeAt q (T / 2) := by
  rw [isBrakeAt_iff]
  have hd : HasDerivAt q (deriv q (T / 2)) (T / 2) :=
    hq.isSecondOrderSolOn.hasDerivAt (Set.mem_univ (T / 2))
  have hd_pos : HasDerivAt (fun h ↦ q (T / 2 + h)) (deriv q (T / 2)) 0 :=
    HasDerivAt.comp_const_add (T / 2) 0 (by simpa using hd)
  have hd_neg : HasDerivAt (fun h ↦ q (T / 2 - h)) (-deriv q (T / 2)) 0 :=
    HasDerivAt.comp_const_sub (T / 2) 0 (by simpa using hd)
  rw [funext (half_period_add_eq_sub_of_periodic_isDroppedOrbit hΩ hF hmem hq hper)] at hd_pos
  have hv : deriv q (T / 2) = -deriv q (T / 2) := hd_pos.unique hd_neg
  have htwo : (2 : ℝ) • deriv q (T / 2) = 0 := by
    rw [two_smul]; nth_rw 2 [hv]; exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Period-halving criterion**: if a $T$-periodic dropped orbit satisfies $q(T / 2) = q(0)$, then
$T / 2$ is also a period of $q$. -/
theorem periodic_half_of_eq_zero_of_periodic_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    {T : ℝ} (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q) (hper : Function.Periodic q T)
    (heq : q (T / 2) = q 0) : Function.Periodic q (T / 2) := by
  have hshift : IsSecondOrderSolOn F (fun t ↦ q (t + T / 2)) Set.univ := by
    simpa using isSecondOrderSolOn_add_const hq.isSecondOrderSolOn (T / 2)
  have hb_half : deriv q (T / 2) = 0 :=
    isBrakeAt_half_period_of_periodic_isDroppedOrbit hΩ hF hmem hq hper
  have hvel : deriv (fun t ↦ q (t + T / 2)) 0 = deriv q 0 := by
    rw [deriv_comp_add_const, zero_add, hb_half, hq.isBrakeAt_zero]
  intro t
  exact congr_fun (eq_of_isSecondOrderSolOn_univ hΩ hF hshift hq.isSecondOrderSolOn
    (fun s ↦ hmem (s + T / 2)) hmem (by simpa using heq) hvel) t

/-- **Minimal-period brake distinctness**: if $T > 0$ is the minimal positive period of a dropped
orbit $q$, then the two brake configurations $q(T / 2)$ and $q(0)$ are distinct. -/
theorem ne_half_period_of_minimal_period_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    {T : ℝ} (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q) (hper : Function.Periodic q T)
    (hT : 0 < T) (hmin : ∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic q T') : q (T / 2) ≠ q 0 :=
  fun heq ↦ hmin (T / 2) ⟨by linarith, by linarith⟩
    (periodic_half_of_eq_zero_of_periodic_isDroppedOrbit hΩ hF hmem hq hper heq)

end PeriodicBrake

/-! ### Concrete positive and negative witnesses -/

section SineCosineWitnesses

/-- `Real.cos` is a global solution of the one-dimensional harmonic oscillator $\ddot{q} = -q$. -/
theorem isSecondOrderSolOn_cos : IsSecondOrderSolOn (-id) Real.cos Set.univ := fun t _ ↦ by
  refine ⟨Real.differentiableAt_cos, ?_⟩
  rw [show deriv Real.cos = -Real.sin from funext fun _ ↦ by simp]
  simpa using (Real.hasDerivAt_sin t).neg

/-- Positive witness: `Real.cos` is a dropped orbit for the harmonic oscillator $\ddot{q} = -q$. -/
theorem isDroppedOrbit_cos : IsDroppedOrbit (-id) Real.cos :=
  ⟨isSecondOrderSolOn_cos, by rw [isBrakeAt_iff]; simp⟩

/-- Positive witness: `Real.cos` is a brake orbit for the harmonic oscillator $\ddot{q} = -q$. -/
theorem isBrakeOrbit_cos : IsBrakeOrbit (-id) Real.cos := isDroppedOrbit_cos.isBrakeOrbit

/-- `Real.sin` is a global solution of the one-dimensional harmonic oscillator $\ddot{q} = -q$. -/
theorem isSecondOrderSolOn_sin : IsSecondOrderSolOn (-id) Real.sin Set.univ := fun t _ ↦ by
  refine ⟨Real.differentiableAt_sin, ?_⟩
  rw [show deriv Real.sin = Real.cos from funext fun _ ↦ by simp]
  simpa using Real.hasDerivAt_cos t

/-- `Real.sin` is a brake orbit for $\ddot{q} = -q$ (braking at $t_0 = \pi / 2$). -/
theorem isBrakeOrbit_sin : IsBrakeOrbit (-id) Real.sin :=
  ⟨isSecondOrderSolOn_sin, Real.pi / 2, by rw [isBrakeAt_iff]; simp⟩

/-- Negative witness distinguishing `Dynamics.IsBrakeOrbit` from `Dynamics.IsDroppedOrbit`:
`Real.sin` is a brake orbit of $\ddot{q} = -q$, but is **not** a dropped orbit since
$\dot{q}(0) = \cos(0) = 1 \ne 0$. -/
theorem not_isDroppedOrbit_sin : ¬ IsDroppedOrbit (-id) Real.sin := by
  rw [isDroppedOrbit_iff, isBrakeAt_iff]
  rintro ⟨_, h0⟩
  simp at h0

end SineCosineWitnesses

end Dynamics
