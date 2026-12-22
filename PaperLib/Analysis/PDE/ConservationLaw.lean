module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.PDE.HopfLax.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Scalar Conservation Laws, Rankine–Hugoniot Shocks, Kružkov Entropies, and Hamilton–Jacobi Duality

This module develops the analytical calculus of first-order nonlinear scalar conservation laws
$\partial_t u + \partial_x(f(u)) = 0$, Rankine–Hugoniot jump speeds, strict Lax shock admissibility,
smooth and Kružkov entropy–flux pairs, and the Legendre–Fenchel Hamilton–Jacobi differential
subsolution inequality for the Hopf–Lax value function `TauCeti.hopfLax`.

## Main declarations

* `TauCeti.PDE.IsClassicalConservationSolution`: classical solutions of the scalar conservation law
  $\partial_t u + \partial_x(f(u)) = 0$ on $I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}$.
* `TauCeti.PDE.IsQuasilinearTransportSolution`: classical solutions of the quasilinear transport
  equation $\partial_t u + f'(u) \partial_x u = 0$ on $I \times \Omega$.
* `TauCeti.PDE.rankineHugoniotSpeed`: the Rankine–Hugoniot secant jump speed
  $(f(u_+) - f(u_-)) / (u_+ - u_-)$ between left and right states $u_-, u_+ \in \mathbb{R}$.
* `TauCeti.PDE.IsStrictLaxShock`: strict Lax entropy shock admissibility
  $f'(u_+) < \sigma_f(u_-, u_+) < f'(u_-)$ for distinct states $u_- \neq u_+$.
* `TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution`: equivalence
  between conservation and quasilinear transport forms for differentiable fluxes.
* `TauCeti.PDE.IsQuasilinearTransportSolution.hasDerivAt_along_characteristic` and
  `TauCeti.PDE.IsQuasilinearTransportSolution.const_along_characteristic`: zero derivative and
  constancy of smooth quasilinear solutions along characteristic curves on arbitrary convex time
  sets.
* `TauCeti.PDE.isStrictLaxShock_iff_lt_of_strictConvexOn`: for a differentiable strictly convex
  flux on $\mathbb{R}$, $(u_-, u_+)$ is a strict Lax shock if and only if $u_+ < u_-$.
* `TauCeti.PDE.burgersFlux`: the inviscid Burgers flux $f_{\mathrm{B}}(v) = \frac{1}{2} v^2$, its
  strict convexity, Rankine–Hugoniot midpoint speed, and strict Lax shock characterization.
* `TauCeti.PDE.IsSmoothConvexEntropyPair` and
  `TauCeti.PDE.IsSmoothConvexEntropyPair.entropy_conservation` /
  `TauCeti.PDE.IsSmoothConvexEntropyPair.isClassicalConservationSolution_comp`: smooth convex
  entropy–flux pairs $(\eta, q)$ satisfying $q' = \eta' f'$ and classical conservation
  $\partial_t(\eta(u)) + \partial_x(q(u)) = 0$.
* `TauCeti.PDE.kruzkovEntropy` and `TauCeti.PDE.kruzkovFlux`: Kružkov's modulus entropy
  $\eta_k(v) = |v - k|$ and entropy flux $q_k(v) = \mathrm{sgn}(v - k)(f(v) - f(k))$, together with
  convexity, $1$-Lipschitz continuity, doubling symmetries, and $L$-Lipschitz flux estimates.
* `TauCeti.PDE.legendreHamiltonian`: the Legendre–Fenchel Hamiltonian
  $H_L(p) = \sup_{w \in E} (\langle p, w \rangle - L(w))$ on a real inner product space, together
  with the guarded Fenchel–Young inequality and convexity on bounded-above domains.
* `TauCeti.PDE.hopfLax_deriv_add_inner_le`, `TauCeti.PDE.bddAbove_inner_sub_of_hopfLax_hasFDerivAt`,
  `TauCeti.PDE.hopfLax_deriv_add_legendreHamiltonian_le_zero`, and
  `TauCeti.PDE.hopfLax_deriv_add_legendreHamiltonian_toDual_le_zero`: the Hamilton–Jacobi
  differential subsolution inequality $\partial_t U(t, x) + H_L(\nabla_x U(t, x)) \le 0$ for
  `TauCeti.hopfLax` at points of Fréchet differentiability.

## References

* Evgeny Yu. Panov, *On entropy solutions of scalar conservation laws with discontinuous flux*,
  arXiv:2205.07971 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology RealInnerProductSpace

/-! ### Scalar conservation laws, Rankine–Hugoniot speed, and strict Lax shocks -/

section ScalarConservation

/-- A function `u : ℝ × ℝ → ℝ` is a classical solution of the scalar conservation law
`∂ₜ u + ∂ₓ (f (u)) = 0` on `I × Ω ⊆ ℝ × ℝ` if at every `(t, x) ∈ I × Ω` the temporal slice
`s ↦ u (s, x)` is differentiable at `t`, the spatial flux composite `y ↦ f (u (t, y))` is
differentiable at `x`, and the sum of their derivatives vanishes. -/
def IsClassicalConservationSolution (f : ℝ → ℝ) (I Ω : Set ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
      deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ f (u (t, y))) x = 0

/-- Pointwise differentiability and PDE unfolding of `IsClassicalConservationSolution`. -/
@[grind =]
theorem isClassicalConservationSolution_iff {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalConservationSolution f I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          DifferentiableAt ℝ (fun y ↦ f (u (t, y))) x ∧
          deriv (fun s ↦ u (s, x)) t + deriv (fun y ↦ f (u (t, y))) x = 0 :=
  (Iff.rfl)

/-- Domain monotonicity for classical solutions of scalar conservation laws. -/
theorem IsClassicalConservationSolution.mono {f : ℝ → ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsClassicalConservationSolution f I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalConservationSolution f I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- A function `u : ℝ × ℝ → ℝ` satisfies the quasilinear transport equation
`∂ₜ u + f'(u) ∂ₓ u = 0` on `I × Ω ⊆ ℝ × ℝ` if at every `(t, x) ∈ I × Ω` the slices
`s ↦ u (s, x)` and `y ↦ u (t, y)` are differentiable at `t` and `x`, `f` is differentiable at
`u (t, x)`, and `∂ₜ u (t, x) + f'(u (t, x)) ∂ₓ u (t, x) = 0`. -/
def IsQuasilinearTransportSolution (f : ℝ → ℝ) (I Ω : Set ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ u (t, y)) x ∧
      DifferentiableAt ℝ f (u (t, x)) ∧
      deriv (fun s ↦ u (s, x)) t + deriv f (u (t, x)) * deriv (fun y ↦ u (t, y)) x = 0

/-- Pointwise differentiability and PDE unfolding of `IsQuasilinearTransportSolution`. -/
@[grind =]
theorem isQuasilinearTransportSolution_iff {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsQuasilinearTransportSolution f I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          DifferentiableAt ℝ (fun y ↦ u (t, y)) x ∧
          DifferentiableAt ℝ f (u (t, x)) ∧
          deriv (fun s ↦ u (s, x)) t + deriv f (u (t, x)) * deriv (fun y ↦ u (t, y)) x = 0 :=
  (Iff.rfl)

/-- Domain monotonicity for solutions of the quasilinear transport equation. -/
theorem IsQuasilinearTransportSolution.mono {f : ℝ → ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsQuasilinearTransportSolution f I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsQuasilinearTransportSolution f I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Every solution of the quasilinear transport equation is a classical solution of the scalar
conservation law `∂ₜ u + ∂ₓ (f (u)) = 0`. -/
theorem IsQuasilinearTransportSolution.isClassicalConservationSolution
    {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsQuasilinearTransportSolution f I Ω u) :
    IsClassicalConservationSolution f I Ω u := by
  intro t ht x hx
  obtain ⟨hut, hux, hfu, heq⟩ := h t ht x hx
  have hcomp : HasDerivAt (fun y ↦ f (u (t, y)))
      (deriv f (u (t, x)) * deriv (fun y ↦ u (t, y)) x) x :=
    hfu.hasDerivAt.comp x hux.hasDerivAt
  exact ⟨hut, hcomp.differentiableAt, by rwa [hcomp.deriv]⟩

/-- The linear traveling wave `(t, x) ↦ x - c * t` is a global quasilinear transport solution for
the linear advection flux `v ↦ c * v`. -/
theorem isQuasilinearTransportSolution_linear_travelingWave (c : ℝ) :
    IsQuasilinearTransportSolution (fun v ↦ c * v) univ univ (fun q ↦ q.2 - c * q.1) := by
  intro t _ x _
  have ht : HasDerivAt (fun s : ℝ ↦ x - c * s) (0 - c * 1) t :=
    (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)
  have hx : HasDerivAt (fun y : ℝ ↦ y - c * t) (1 - 0) x :=
    (hasDerivAt_id x).sub (hasDerivAt_const x (c * t))
  have hf : HasDerivAt (fun v : ℝ ↦ c * v) (c * 1) (x - c * t) :=
    (hasDerivAt_id (x - c * t)).const_mul c
  refine ⟨ht.differentiableAt, hx.differentiableAt, hf.differentiableAt, ?_⟩
  rw [ht.deriv, hf.deriv, hx.deriv]
  ring

/-- The linear traveling wave `(t, x) ↦ x - c * t` is a global classical conservation solution for
the linear advection flux `v ↦ c * v`. -/
theorem isClassicalConservationSolution_linear_travelingWave (c : ℝ) :
    IsClassicalConservationSolution (fun v ↦ c * v) univ univ (fun q ↦ q.2 - c * q.1) :=
  (isQuasilinearTransportSolution_linear_travelingWave c).isClassicalConservationSolution

/-- The purely temporal linear growth `(t, x) ↦ t` is not a classical conservation solution on
`ℝ × ℝ` for any linear advection flux `v ↦ c * v`. -/
theorem not_isClassicalConservationSolution_fst (c : ℝ) :
    ¬ IsClassicalConservationSolution (fun v ↦ c * v) univ univ Prod.fst := by
  intro h
  obtain ⟨_, _, heq⟩ := h 0 (mem_univ 0) 0 (mem_univ 0)
  have ht : deriv (fun s : ℝ ↦ s) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hx : deriv (fun _ : ℝ ↦ c * (0 : ℝ)) 0 = 0 := (hasDerivAt_const (0 : ℝ) (c * 0)).deriv
  change deriv (fun s : ℝ ↦ s) 0 + deriv (fun _ : ℝ ↦ c * (0 : ℝ)) 0 = 0 at heq
  rw [ht, hx] at heq
  norm_num at heq

/-- The purely temporal linear growth `(t, x) ↦ t` is not a quasilinear transport solution on
`ℝ × ℝ` for any linear advection flux `v ↦ c * v`. -/
theorem not_isQuasilinearTransportSolution_fst (c : ℝ) :
    ¬ IsQuasilinearTransportSolution (fun v ↦ c * v) univ univ Prod.fst :=
  fun h ↦ not_isClassicalConservationSolution_fst c h.isClassicalConservationSolution

/-- The Rankine–Hugoniot jump speed `(f uPlus - f uMinus) / (uPlus - uMinus)` between left and
right states `uMinus, uPlus ∈ ℝ` (equal to `0` on the diagonal `uMinus = uPlus` by division by
zero). -/
def rankineHugoniotSpeed (f : ℝ → ℝ) (uMinus uPlus : ℝ) : ℝ :=
  (f uPlus - f uMinus) / (uPlus - uMinus)

/-- Evaluation formula for the Rankine–Hugoniot secant speed `rankineHugoniotSpeed`. -/
@[simp, grind =]
theorem rankineHugoniotSpeed_apply (f : ℝ → ℝ) (uMinus uPlus : ℝ) :
    rankineHugoniotSpeed f uMinus uPlus = (f uPlus - f uMinus) / (uPlus - uMinus) :=
  (rfl)

/-- The Rankine–Hugoniot speed vanishes on the diagonal `uMinus = uPlus` (by division by zero). -/
theorem rankineHugoniotSpeed_self (f : ℝ → ℝ) (u : ℝ) :
    rankineHugoniotSpeed f u u = 0 := by
  rw [rankineHugoniotSpeed_apply, sub_self, zero_div]

/-- Symmetry of the Rankine–Hugoniot secant speed under exchanging left and right states. -/
theorem rankineHugoniotSpeed_comm (f : ℝ → ℝ) (uMinus uPlus : ℝ) :
    rankineHugoniotSpeed f uMinus uPlus = rankineHugoniotSpeed f uPlus uMinus := by
  rw [rankineHugoniotSpeed_apply, rankineHugoniotSpeed_apply,
    show f uPlus - f uMinus = -(f uMinus - f uPlus) by ring,
    show uPlus - uMinus = -(uMinus - uPlus) by ring, neg_div_neg_eq]

/-- A pair `(uMinus, uPlus) ∈ ℝ × ℝ` is a strict Lax entropy shock for a scalar flux `f` if
`uMinus ≠ uPlus`, `f` is differentiable at both `uMinus` and `uPlus`, and the Rankine–Hugoniot
speed lies strictly between the characteristic speeds `f'(uPlus) < σ_f(uMinus, uPlus) < f'(uMinus)`.
-/
def IsStrictLaxShock (f : ℝ → ℝ) (uMinus uPlus : ℝ) : Prop :=
  uMinus ≠ uPlus ∧
    DifferentiableAt ℝ f uMinus ∧
    DifferentiableAt ℝ f uPlus ∧
    deriv f uPlus < rankineHugoniotSpeed f uMinus uPlus ∧
    rankineHugoniotSpeed f uMinus uPlus < deriv f uMinus

/-- Definitional characterization of strict Lax entropy shock admissibility `IsStrictLaxShock`. -/
@[grind =]
theorem isStrictLaxShock_iff {f : ℝ → ℝ} {uMinus uPlus : ℝ} :
    IsStrictLaxShock f uMinus uPlus ↔
      uMinus ≠ uPlus ∧
        DifferentiableAt ℝ f uMinus ∧
        DifferentiableAt ℝ f uPlus ∧
        deriv f uPlus < rankineHugoniotSpeed f uMinus uPlus ∧
        rankineHugoniotSpeed f uMinus uPlus < deriv f uMinus :=
  (Iff.rfl)

/-- Equal left and right states `(u, u)` never form a strict Lax entropy shock. -/
theorem not_isStrictLaxShock_self (f : ℝ → ℝ) (u : ℝ) :
    ¬ IsStrictLaxShock f u u :=
  fun h ↦ h.1 rfl

end ScalarConservation

/-! ### Quasilinear equivalence, characteristic constancy, and convex Lax shocks -/

section CharacteristicsAndLax

/-- For a differentiable flux `f : ℝ → ℝ` and a function `u : ℝ × ℝ → ℝ` that is spatially
differentiable at every `(t, x) ∈ I × Ω`, `u` is a classical solution of `∂ₜ u + ∂ₓ (f (u)) = 0`
on `I × Ω` if and only if `u` satisfies the quasilinear transport equation
`∂ₜ u + f'(u) ∂ₓ u = 0` on `I × Ω`. -/
theorem isClassicalConservationSolution_iff_isQuasilinearTransportSolution
    {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hux : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ u (t, y)) x) :
    IsClassicalConservationSolution f I Ω u ↔ IsQuasilinearTransportSolution f I Ω u := by
  refine ⟨fun h t ht x hx ↦ ?_, IsQuasilinearTransportSolution.isClassicalConservationSolution⟩
  obtain ⟨hut, _, heq⟩ := h t ht x hx
  have hux_tx := hux t ht x hx
  have hfu := hf (u (t, x))
  have hcomp : HasDerivAt (fun y ↦ f (u (t, y)))
      (deriv f (u (t, x)) * deriv (fun y ↦ u (t, y)) x) x :=
    hfu.hasDerivAt.comp x hux_tx.hasDerivAt
  exact ⟨hut, hux_tx, hfu, by rwa [← hcomp.deriv]⟩

/-- Characteristic derivative vanishing: if `u : ℝ × ℝ → ℝ` is Fréchet differentiable on `I × Ω`
and satisfies the quasilinear transport equation on `I × Ω`, and `γ : ℝ → ℝ` maps `I` into `Ω` with
`γ'(t) = f'(u(t, γ(t)))` for every `t ∈ I`, then `s ↦ u(s, γ(s))` has derivative `0` at every
`t ∈ I`. -/
theorem IsQuasilinearTransportSolution.hasDerivAt_along_characteristic
    {f γ : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u (t, x))
    (hsol : IsQuasilinearTransportSolution f I Ω u)
    (hγ : ∀ t ∈ I, γ t ∈ Ω ∧ HasDerivAt γ (deriv f (u (t, γ t))) t)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ u (s, γ s)) 0 t := by
  obtain ⟨hγ_mem, hγ_deriv⟩ := hγ t ht
  have hut := hu t ht (γ t) hγ_mem
  have hcomp : HasDerivAt (fun s ↦ u (s, γ s))
      (fderiv ℝ u (t, γ t) (1, deriv f (u (t, γ t)))) t :=
    hut.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ_deriv)
  have h1 : HasDerivAt (fun s ↦ u (s, γ t)) (fderiv ℝ u (t, γ t) (1, 0)) t :=
    hut.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t)))
  have h2 : HasDerivAt (fun y ↦ u (t, y)) (fderiv ℝ u (t, γ t) (0, 1)) (γ t) :=
    hut.hasFDerivAt.comp_hasDerivAt (γ t)
      ((hasDerivAt_const (γ t) t).prodMk (hasDerivAt_id (γ t)))
  have hdecomp :
      (1, deriv f (u (t, γ t))) = (1, (0 : ℝ)) + deriv f (u (t, γ t)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : fderiv ℝ u (t, γ t) (1, deriv f (u (t, γ t))) = 0 := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
    exact (hsol t ht (γ t) hγ_mem).2.2.2
  rwa [hval] at hcomp

/-- Characteristic constancy on convex time sets: under the hypotheses of
`IsQuasilinearTransportSolution.hasDerivAt_along_characteristic`, if `I ⊆ ℝ` is convex, then
`t ↦ u(t, γ(t))` is constant across all `t₁, t₂ ∈ I`. -/
theorem IsQuasilinearTransportSolution.const_along_characteristic
    {f γ : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hI : Convex ℝ I)
    (hu : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ u (t, x))
    (hsol : IsQuasilinearTransportSolution f I Ω u)
    (hγ : ∀ t ∈ I, γ t ∈ Ω ∧ HasDerivAt γ (deriv f (u (t, γ t))) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    u (t₁, γ t₁) = u (t₂, γ t₂) := by
  let g : ℝ → ℝ := fun s ↦ u (s, γ s)
  have hg : ∀ t ∈ I, HasDerivAt g 0 t :=
    fun t ht ↦ hsol.hasDerivAt_along_characteristic hu hγ ht
  have hb : ∀ t ∈ I, ‖deriv g t‖ ≤ 0 := fun t ht ↦ by simp [(hg t ht).deriv]
  have hle := hI.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hg t ht).differentiableAt) hb ht₂ ht₁
  simpa [g, sub_eq_zero] using norm_le_zero_iff.mp (hle.trans_eq (zero_mul _))

/-- Lax shock characterization for strictly convex fluxes: if `f : ℝ → ℝ` is differentiable and
strictly convex on `ℝ`, then `(uMinus, uPlus)` is a strict Lax entropy shock for `f` if and only if
`uPlus < uMinus`. -/
theorem isStrictLaxShock_iff_lt_of_strictConvexOn {f : ℝ → ℝ} {uMinus uPlus : ℝ}
    (hf : Differentiable ℝ f) (hfc : StrictConvexOn ℝ univ f) :
    IsStrictLaxShock f uMinus uPlus ↔ uPlus < uMinus := by
  constructor
  · rintro ⟨_, _, _, h1, h2⟩
    have hmono : StrictMono (deriv f) := fun a b hab ↦
      hfc.strictMonoOn_deriv (fun x _ ↦ hf x) (mem_univ a) (mem_univ b) hab
    exact hmono.lt_iff_lt.mp (h1.trans h2)
  · intro hlt
    refine ⟨hlt.ne', hf uMinus, hf uPlus, ?_, ?_⟩
    · have h1 := hfc.deriv_lt_slope (mem_univ uPlus) (mem_univ uMinus) hlt (hf uPlus)
      rwa [slope_comm, slope_def_field, ← rankineHugoniotSpeed_apply] at h1
    · have h2 := hfc.slope_lt_deriv (mem_univ uPlus) (mem_univ uMinus) hlt (hf uMinus)
      rwa [slope_comm, slope_def_field, ← rankineHugoniotSpeed_apply] at h2

/-- The inviscid Burgers quadratic flux `f_B(v) = (1 / 2) * v ^ 2`. -/
def burgersFlux (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * v ^ 2

/-- Evaluation formula for the inviscid Burgers flux `burgersFlux`. -/
@[simp, grind =]
theorem burgersFlux_apply (v : ℝ) : burgersFlux v = (1 / 2 : ℝ) * v ^ 2 :=
  (rfl)

/-- Differentiability of the inviscid Burgers flux on `ℝ`. -/
theorem differentiable_burgersFlux : Differentiable ℝ burgersFlux := by
  rw [show burgersFlux = fun v ↦ (1 / 2 : ℝ) * v ^ 2 from funext burgersFlux_apply]
  fun_prop

/-- The derivative of the inviscid Burgers flux `v ↦ (1 / 2) * v ^ 2` is the identity `v ↦ v`. -/
@[simp]
theorem deriv_burgersFlux (v : ℝ) : deriv burgersFlux v = v := by
  have hd : HasDerivAt burgersFlux ((1 / 2 : ℝ) * ((2 : ℝ) * v ^ (2 - 1))) v := by
    rw [show burgersFlux = fun w ↦ (1 / 2 : ℝ) * w ^ 2 from funext burgersFlux_apply]
    exact (hasDerivAt_pow 2 v).const_mul (1 / 2 : ℝ)
  rw [hd.deriv]
  ring

/-- Strict convexity of the inviscid Burgers flux on `ℝ`. -/
theorem strictConvexOn_burgersFlux : StrictConvexOn ℝ univ burgersFlux := by
  refine StrictMono.strictConvexOn_univ_of_deriv differentiable_burgersFlux.continuous ?_
  intro a b h
  simpa [deriv_burgersFlux] using h

/-- For distinct left and right states `uMinus ≠ uPlus`, the Rankine–Hugoniot jump speed of the
inviscid Burgers flux is the arithmetic mean `(uMinus + uPlus) / 2`. -/
theorem rankineHugoniotSpeed_burgersFlux {uMinus uPlus : ℝ} (hne : uMinus ≠ uPlus) :
    rankineHugoniotSpeed burgersFlux uMinus uPlus = (uMinus + uPlus) / 2 := by
  rw [rankineHugoniotSpeed_apply, burgersFlux_apply, burgersFlux_apply]
  have hsub : uPlus - uMinus ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp
  ring

/-- A pair `(uMinus, uPlus)` is a strict Lax entropy shock for the inviscid Burgers flux if and
only if `uPlus < uMinus`. -/
theorem isStrictLaxShock_burgersFlux_iff {uMinus uPlus : ℝ} :
    IsStrictLaxShock burgersFlux uMinus uPlus ↔ uPlus < uMinus :=
  isStrictLaxShock_iff_lt_of_strictConvexOn differentiable_burgersFlux strictConvexOn_burgersFlux

/-- Compressive states `(1, -1)` form a strict Lax entropy shock for the inviscid Burgers flux. -/
theorem isStrictLaxShock_burgersFlux_one_neg_one :
    IsStrictLaxShock burgersFlux 1 (-1) := by
  rw [isStrictLaxShock_burgersFlux_iff]
  norm_num

/-- Expansive states `(-1, 1)` do not form a strict Lax entropy shock for the inviscid Burgers
flux. -/
theorem not_isStrictLaxShock_burgersFlux_neg_one_one :
    ¬ IsStrictLaxShock burgersFlux (-1) 1 := by
  rw [isStrictLaxShock_burgersFlux_iff]
  norm_num

end CharacteristicsAndLax

/-! ### Smooth convex entropy pairs and Kružkov entropy–flux calculus -/

section KruzkovEntropy

/-- Functions `(η, q)` form a smooth convex entropy pair for a scalar flux `f : ℝ → ℝ` if `η` is
convex and differentiable on `ℝ`, `f` and `q` are differentiable on `ℝ`, and the entropy flux
compatibility relation `q'(v) = η'(v) f'(v)` holds for all `v ∈ ℝ`. -/
def IsSmoothConvexEntropyPair (f η q : ℝ → ℝ) : Prop :=
  ConvexOn ℝ univ η ∧
    Differentiable ℝ η ∧
    Differentiable ℝ f ∧
    Differentiable ℝ q ∧
    ∀ v, deriv q v = deriv η v * deriv f v

/-- Definitional characterization of a smooth convex entropy–flux pair
`IsSmoothConvexEntropyPair`. -/
@[grind =]
theorem isSmoothConvexEntropyPair_iff {f η q : ℝ → ℝ} :
    IsSmoothConvexEntropyPair f η q ↔
      ConvexOn ℝ univ η ∧
        Differentiable ℝ η ∧
        Differentiable ℝ f ∧
        Differentiable ℝ q ∧
        ∀ v, deriv q v = deriv η v * deriv f v :=
  (Iff.rfl)

/-- Smooth entropy conservation: if `(η, q)` is a smooth convex entropy pair for `f` and `u`
satisfies the quasilinear transport equation `∂ₜ u + f'(u) ∂ₓ u = 0` on `I × Ω`, then at every
`(t, x) ∈ I × Ω` the temporal entropy slice `s ↦ η(u(s, x))` and spatial entropy-flux slice
`y ↦ q(u(t, y))` are differentiable and satisfy the classical conservation law
`∂ₜ(η(u)) + ∂ₓ(q(u)) = 0`. -/
theorem IsSmoothConvexEntropyPair.entropy_conservation
    {f η q : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hent : IsSmoothConvexEntropyPair f η q)
    (hsol : IsQuasilinearTransportSolution f I Ω u) :
    ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ η (u (s, x))) t ∧
        DifferentiableAt ℝ (fun y ↦ q (u (t, y))) x ∧
        deriv (fun s ↦ η (u (s, x))) t + deriv (fun y ↦ q (u (t, y))) x = 0 := by
  obtain ⟨_, hη_diff, _, hq_diff, hcompat⟩ := hent
  intro t ht x hx
  obtain ⟨hut, hux, _, heq⟩ := hsol t ht x hx
  have hηt : HasDerivAt (fun s ↦ η (u (s, x)))
      (deriv η (u (t, x)) * deriv (fun s ↦ u (s, x)) t) t :=
    (hη_diff (u (t, x))).hasDerivAt.comp t hut.hasDerivAt
  have hqx : HasDerivAt (fun y ↦ q (u (t, y)))
      (deriv q (u (t, x)) * deriv (fun y ↦ u (t, y)) x) x :=
    (hq_diff (u (t, x))).hasDerivAt.comp x hux.hasDerivAt
  refine ⟨hηt.differentiableAt, hqx.differentiableAt, ?_⟩
  rw [hηt.deriv, hqx.deriv, hcompat (u (t, x))]
  linear_combination deriv η (u (t, x)) * heq

/-- Smooth entropy conservation packaged via `IsClassicalConservationSolution`: for any smooth
convex entropy pair `(η, q)` of `f`, any reduced flux `g` factoring `q` through `η` (`g ∘ η = q`),
and any quasilinear solution `u`, `η ∘ u` satisfies `IsClassicalConservationSolution g I Ω (η ∘ u)`.
-/
theorem IsSmoothConvexEntropyPair.isClassicalConservationSolution_of_comp_eq
    {f η q g : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hent : IsSmoothConvexEntropyPair f η q)
    (hg : ∀ v, g (η v) = q v)
    (hsol : IsQuasilinearTransportSolution f I Ω u) :
    IsClassicalConservationSolution g I Ω (η ∘ u) := by
  intro t ht x hx
  obtain ⟨h1, h2, h3⟩ := hent.entropy_conservation hsol t ht x hx
  have hgeq : (fun y ↦ g ((η ∘ u) (t, y))) = fun y ↦ q (u (t, y)) :=
    funext fun y ↦ hg (u (t, y))
  exact ⟨h1, hgeq ▸ h2, by rwa [hgeq]⟩

/-- Smooth entropy conservation when the entropy flux is expressed as `q ∘ η`: if `(η, q ∘ η)` is a
smooth convex entropy pair for `f`, then every quasilinear solution `u` on `I × Ω` satisfies
`IsClassicalConservationSolution q I Ω (η ∘ u)`. -/
theorem IsSmoothConvexEntropyPair.isClassicalConservationSolution_comp
    {f η q : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hent : IsSmoothConvexEntropyPair f η (q ∘ η))
    (hsol : IsQuasilinearTransportSolution f I Ω u) :
    IsClassicalConservationSolution q I Ω (η ∘ u) :=
  hent.isClassicalConservationSolution_of_comp_eq (fun _ ↦ rfl) hsol

/-- For the inviscid Burgers flux `v ↦ (1 / 2) * v ^ 2`, the quadratic energy `v ↦ (1 / 2) * v ^ 2`
and cubic energy flux `v ↦ (1 / 3) * v ^ 3` form a smooth convex entropy pair. -/
theorem isSmoothConvexEntropyPair_burgersFlux_quadratic_cubic :
    IsSmoothConvexEntropyPair burgersFlux burgersFlux (fun v ↦ (1 / 3 : ℝ) * v ^ 3) := by
  refine ⟨strictConvexOn_burgersFlux.convexOn, differentiable_burgersFlux,
    differentiable_burgersFlux, by fun_prop, fun v ↦ ?_⟩
  rw [((hasDerivAt_pow 3 v).const_mul (1 / 3 : ℝ)).deriv, deriv_burgersFlux]
  ring

/-- Negating the cubic flux breaks the compatibility identity `q' = η' f'` for quadratic Burgers
entropy, yielding a non-example of `IsSmoothConvexEntropyPair`. -/
theorem not_isSmoothConvexEntropyPair_burgersFlux_quadratic_neg_cubic :
    ¬ IsSmoothConvexEntropyPair burgersFlux burgersFlux (fun v ↦ -((1 / 3 : ℝ) * v ^ 3)) := by
  intro h
  have h1 := h.2.2.2.2 1
  have hq : HasDerivAt (fun w : ℝ ↦ -((1 / 3 : ℝ) * w ^ 3))
      (-((1 / 3 : ℝ) * ((3 : ℝ) * (1 : ℝ) ^ (3 - 1)))) 1 :=
    ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (1 / 3 : ℝ)).neg
  rw [hq.deriv, deriv_burgersFlux] at h1
  norm_num at h1

/-- Kružkov's family of scalar entropies `η_k(v) = |v - k|` parameterized by `k ∈ ℝ`. -/
def kruzkovEntropy (k v : ℝ) : ℝ :=
  |v - k|

/-- Evaluation formula for Kružkov's modulus entropy `kruzkovEntropy`. -/
@[simp, grind =]
theorem kruzkovEntropy_apply (k v : ℝ) : kruzkovEntropy k v = |v - k| :=
  (rfl)

/-- Kružkov's entropy `η_k` vanishes at `v = k`. -/
theorem kruzkovEntropy_self (k : ℝ) : kruzkovEntropy k k = 0 := by
  rw [kruzkovEntropy_apply, sub_self, abs_zero]

/-- Kružkov's family of scalar entropy fluxes `q_k(v) = f(v) - f(k)` for `k ≤ v` and
`f(k) - f(v)` for `v < k`. -/
def kruzkovFlux (f : ℝ → ℝ) (k v : ℝ) : ℝ :=
  if k ≤ v then f v - f k else f k - f v

/-- Evaluation formula for Kružkov's entropy flux `kruzkovFlux`. -/
@[simp, grind =]
theorem kruzkovFlux_apply (f : ℝ → ℝ) (k v : ℝ) :
    kruzkovFlux f k v = if k ≤ v then f v - f k else f k - f v :=
  (rfl)

/-- Kružkov's entropy flux `q_k` vanishes at `v = k`. -/
theorem kruzkovFlux_self (f : ℝ → ℝ) (k : ℝ) : kruzkovFlux f k k = 0 := by
  rw [kruzkovFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self]

/-- For every parameter `k ∈ ℝ`, the Kružkov entropy `v ↦ |v - k|` is convex on `ℝ`. -/
theorem convexOn_kruzkovEntropy (k : ℝ) : ConvexOn ℝ univ (kruzkovEntropy k) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [kruzkovEntropy_apply, smul_eq_mul]
  have hid : a * u + b * v - k = a * (u - k) + b * (v - k) := by linear_combination k * hab
  rw [hid]
  exact (abs_add_le _ _).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- The Kružkov entropy `η_k` is `1`-Lipschitz in its state argument:
`|η_k(u) - η_k(v)| ≤ |u - v|`. -/
theorem abs_kruzkovEntropy_sub_le (k u v : ℝ) :
    |kruzkovEntropy k u - kruzkovEntropy k v| ≤ |u - v| := by
  rw [kruzkovEntropy_apply, kruzkovEntropy_apply]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)

/-- Bundled `LipschitzWith 1` continuity of `kruzkovEntropy k` on `ℝ`. -/
theorem lipschitzWith_kruzkovEntropy (k : ℝ) : LipschitzWith 1 (kruzkovEntropy k) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq] using abs_kruzkovEntropy_sub_le k u v

/-- Doubling symmetry of the Kružkov entropy: `η_k(v) = η_v(k)`. -/
theorem kruzkovEntropy_comm (k v : ℝ) :
    kruzkovEntropy k v = kruzkovEntropy v k := by
  rw [kruzkovEntropy_apply, kruzkovEntropy_apply, abs_sub_comm]

/-- Doubling symmetry of the Kružkov entropy flux: `q_k(v) = q_v(k)`. -/
theorem kruzkovFlux_comm (f : ℝ → ℝ) (k v : ℝ) :
    kruzkovFlux f k v = kruzkovFlux f v k := by
  rw [kruzkovFlux_apply, kruzkovFlux_apply]
  rcases lt_trichotomy k v with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
      ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]

/-- Helper bound for opposite-sign branches of `abs_kruzkovFlux_sub_le` when `v < k ≤ u`. -/
private lemma abs_kruzkovFlux_sub_le_of_lt_le {f : ℝ → ℝ} {L k u v : ℝ}
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (hvk : v < k) (hku : k ≤ u) :
    |(f u - f k) - (f k - f v)| ≤ L * |u - v| := by
  rw [show (f u - f k) - (f k - f v) = (f u - f k) + (f v - f k) by ring]
  calc |(f u - f k) + (f v - f k)|
      ≤ |f u - f k| + |f v - f k| := abs_add_le _ _
    _ ≤ L * |u - k| + L * |v - k| := add_le_add (hf u k) (hf v k)
    _ = L * |u - v| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hku), abs_of_neg (sub_neg.mpr hvk),
          abs_of_pos (sub_pos.mpr (hvk.trans_le hku))]
        ring

/-- If the flux `f : ℝ → ℝ` satisfies the Lipschitz bound `|f a - f b| ≤ L * |a - b|` for all
`a, b ∈ ℝ`, then for every parameter `k ∈ ℝ` the Kružkov entropy flux `q_k` satisfies the same
Lipschitz bound `|q_k(u) - q_k(v)| ≤ L * |u - v|`. -/
theorem abs_kruzkovFlux_sub_le {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (k u v : ℝ) :
    |kruzkovFlux f k u - kruzkovFlux f k v| ≤ L * |u - v| := by
  rw [kruzkovFlux_apply, kruzkovFlux_apply]
  by_cases hku : k ≤ u <;> by_cases hkv : k ≤ v
  · simp only [hku, hkv, ↓reduceIte, sub_sub_sub_cancel_right]
    exact hf u v
  · simp only [hku, hkv, ↓reduceIte]
    exact abs_kruzkovFlux_sub_le_of_lt_le hf (not_le.mp hkv) hku
  · simp only [hku, hkv, ↓reduceIte]
    rw [abs_sub_comm, abs_sub_comm u v]
    exact abs_kruzkovFlux_sub_le_of_lt_le hf (not_le.mp hku) hkv
  · simp only [hku, hkv, ↓reduceIte]
    rw [show (f k - f u) - (f k - f v) = -(f u - f v) by ring, abs_neg]
    exact hf u v

end KruzkovEntropy

/-! ### Legendre–Fenchel Hamiltonian and Hopf–Lax Hamilton–Jacobi subsolution inequality -/

section HamiltonJacobi

section SeminormedInnerProduct

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Legendre–Fenchel Hamiltonian `H_L(p) = sup_{w ∈ E} (⟪p, w⟫ - L w)` associated to a
Lagrangian `L : E → ℝ` on a real inner product space `E`. The supremum is taken in `ℝ` and is the
least upper bound whenever `w ↦ ⟪p, w⟫ - L w` is bounded above. -/
def legendreHamiltonian (L : E → ℝ) (p : E) : ℝ :=
  ⨆ w : E, ⟪p, w⟫ - L w

/-- Evaluation formula for the Legendre–Fenchel Hamiltonian `legendreHamiltonian`. -/
@[simp, grind =]
theorem legendreHamiltonian_apply (L : E → ℝ) (p : E) :
    legendreHamiltonian L p = ⨆ w : E, ⟪p, w⟫ - L w :=
  (rfl)

/-- Guarded Fenchel–Young inequality: if `w ↦ ⟪p, w⟫ - L w` is bounded above on `E`, then
`⟪p, w⟫ ≤ L w + legendreHamiltonian L p` for every velocity `w ∈ E`. -/
theorem inner_le_add_legendreHamiltonian {L : E → ℝ} {p : E}
    (hbdd : BddAbove (range fun w : E ↦ ⟪p, w⟫ - L w)) (w : E) :
    ⟪p, w⟫ ≤ L w + legendreHamiltonian L p := by
  linarith [show ⟪p, w⟫ - L w ≤ legendreHamiltonian L p from le_ciSup hbdd w]

/-- Convexity of the Legendre–Fenchel Hamiltonian on any convex set `K ⊆ E` where the conjugate
family `w ↦ ⟪p, w⟫ - L w` is bounded above at every `p ∈ K`. -/
theorem convexOn_legendreHamiltonian {L : E → ℝ} {K : Set E}
    (hK : Convex ℝ K) (hbdd : ∀ p ∈ K, BddAbove (range fun w : E ↦ ⟪p, w⟫ - L w)) :
    ConvexOn ℝ K (legendreHamiltonian L) := by
  refine ⟨hK, fun p₀ hp₀ p₁ hp₁ a b ha hb hab ↦ ?_⟩
  rw [legendreHamiltonian_apply]
  refine ciSup_le fun w ↦ ?_
  have h0 : ⟪p₀, w⟫ - L w ≤ legendreHamiltonian L p₀ := le_ciSup (hbdd p₀ hp₀) w
  have h1 : ⟪p₁, w⟫ - L w ≤ legendreHamiltonian L p₁ := le_ciSup (hbdd p₁ hp₁) w
  have hid : ⟪a • p₀ + b • p₁, w⟫ - L w =
      a * (⟪p₀, w⟫ - L w) + b * (⟪p₁, w⟫ - L w) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination L w * hab
  rw [smul_eq_mul, smul_eq_mul, hid]
  exact add_le_add (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h1 hb)

/-- Directional subsolution inequality for the Hopf–Lax value function `TauCeti.hopfLax`: if `φ`
and `L` are bounded below, `L` is convex on `E`, `t > 0`, `TauCeti.hopfLax L φ` has Fréchet
derivative `DUt` at `(t, x)`, and `gradX ∈ E` represents the spatial derivative via
`⟪gradX, v⟫ = DUt (0, v)`, then `DUt (1, 0) + ⟪gradX, w⟫ ≤ L w` for every velocity `w ∈ E`. -/
theorem hopfLax_deriv_add_inner_le
    {L φ : E → ℝ} {t : ℝ} {x gradX : E} {DUt : ℝ × E →L[ℝ] ℝ}
    (hφ : BddBelow (range φ)) (hL : BddBelow (range L)) (hLc : ConvexOn ℝ univ L)
    (ht : 0 < t)
    (hU : HasFDerivAt (fun q : ℝ × E ↦ TauCeti.hopfLax L φ q.1 q.2) DUt (t, x))
    (hgrad : ∀ v : E, ⟪gradX, v⟫ = DUt (0, v))
    (w : E) :
    DUt (1, 0) + ⟪gradX, w⟫ ≤ L w := by
  let g : ℝ → ℝ × E := fun h ↦ (t + h, x + h • w)
  have hg_cont : Continuous g := by fun_prop
  have hcomp : HasDerivAt (fun h : ℝ ↦ TauCeti.hopfLax L φ (t + h) (x + h • w))
      (DUt (1, w)) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have hlo := hU.isLittleO.comp_tendsto (hg_cont.tendsto' 0 (t, x) (by simp [g]))
    have hbig : (fun h : ℝ ↦ g h - (t, x)) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ h - 0 := by
      refine Asymptotics.isBigO_iff.mpr ⟨max 1 ‖w‖, ?_⟩
      filter_upwards with h
      simp only [g, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero, Prod.norm_mk,
        norm_smul, Real.norm_eq_abs]
      exact max_le
        ((one_mul |h|).symm.trans_le
          (mul_le_mul_of_nonneg_right (le_max_left 1 ‖w‖) (abs_nonneg h)))
        ((mul_comm |h| ‖w‖).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right 1 ‖w‖) (abs_nonneg h)))
    refine (hlo.trans_isBigO hbig).congr'
      (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, g, add_zero, zero_smul, Prod.mk_sub_mk,
      add_sub_cancel_left, sub_zero]
    congr 1
    have hsm : ((h, h • w) : ℝ × E) = h • ((1, w) : ℝ × E) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ *
      (TauCeti.hopfLax L φ (t + h) (x + h • w) - TauCeti.hopfLax L φ t x))
      (𝓝[>] 0) (𝓝 (DUt (1, w))) := by
    simpa [slope_def_field] using hcomp.tendsto_slope_zero_right
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] 0,
      h⁻¹ * (TauCeti.hopfLax L φ (t + h) (x + h • w) - TauCeti.hopfLax L φ t x) ≤ L w := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [inv_mul_le_iff₀ hh]
    linarith [TauCeti.hopfLax_add_add_smul_le
      (TauCeti.bddBelow_range_hopfLax_penalty hφ hL (by linarith) (x + h • w)) hLc ht hh.le]
  have hsplit : DUt (1, w) = DUt (1, 0) + ⟪gradX, w⟫ := by
    rw [hgrad w, ← map_add]
    congr 1; ext <;> simp
  linarith [le_of_tendsto hslope hbound]

/-- At any point `(t, x)` with `t > 0` where `TauCeti.hopfLax L φ` is Fréchet differentiable with
spatial gradient representative `gradX`, the Legendre–Fenchel family `w ↦ ⟪gradX, w⟫ - L w` is
automatically bounded above (by `-DUt (1, 0)`). -/
theorem bddAbove_inner_sub_of_hopfLax_hasFDerivAt
    {L φ : E → ℝ} {t : ℝ} {x gradX : E} {DUt : ℝ × E →L[ℝ] ℝ}
    (hφ : BddBelow (range φ)) (hL : BddBelow (range L)) (hLc : ConvexOn ℝ univ L)
    (ht : 0 < t)
    (hU : HasFDerivAt (fun q : ℝ × E ↦ TauCeti.hopfLax L φ q.1 q.2) DUt (t, x))
    (hgrad : ∀ v : E, ⟪gradX, v⟫ = DUt (0, v)) :
    BddAbove (range fun w : E ↦ ⟪gradX, w⟫ - L w) :=
  ⟨-DUt (1, 0), forall_mem_range.2 fun w ↦ by
    linarith [hopfLax_deriv_add_inner_le hφ hL hLc ht hU hgrad w]⟩

/-- Classical Hamilton–Jacobi differential subsolution inequality for `TauCeti.hopfLax`: at any
point `(t, x)` (`t > 0`) where `TauCeti.hopfLax L φ` has Fréchet derivative `DUt` with spatial
gradient representative `gradX`, one has `∂ₜ U(t, x) + H_L(∇ₓ U(t, x)) ≤ 0`. -/
theorem hopfLax_deriv_add_legendreHamiltonian_le_zero
    {L φ : E → ℝ} {t : ℝ} {x gradX : E} {DUt : ℝ × E →L[ℝ] ℝ}
    (hφ : BddBelow (range φ)) (hL : BddBelow (range L)) (hLc : ConvexOn ℝ univ L)
    (ht : 0 < t)
    (hU : HasFDerivAt (fun q : ℝ × E ↦ TauCeti.hopfLax L φ q.1 q.2) DUt (t, x))
    (hgrad : ∀ v : E, ⟪gradX, v⟫ = DUt (0, v)) :
    DUt (1, 0) + legendreHamiltonian L gradX ≤ 0 := by
  have hsup : legendreHamiltonian L gradX ≤ -DUt (1, 0) := by
    rw [legendreHamiltonian_apply]
    exact ciSup_le fun w ↦ by linarith [hopfLax_deriv_add_inner_le hφ hL hLc ht hU hgrad w]
  linarith

/-- For the quadratic Lagrangian `L(w) = (1 / 2) * ‖w‖ ^ 2`, the Legendre–Fenchel Hamiltonian is
the quadratic Hamiltonian `H_L(p) = (1 / 2) * ‖p‖ ^ 2`. -/
theorem legendreHamiltonian_half_norm_sq (p : E) :
    legendreHamiltonian (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) p = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  rw [legendreHamiltonian_apply]
  have hident : ∀ w : E, ⟪p, w⟫ - (1 / 2 : ℝ) * ‖w‖ ^ 2 =
      (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖p - w‖ ^ 2 := fun w ↦ by
    rw [norm_sub_sq_real p w]; ring
  have hbdd : BddAbove (range fun w : E ↦ ⟪p, w⟫ - (1 / 2 : ℝ) * ‖w‖ ^ 2) :=
    ⟨(1 / 2 : ℝ) * ‖p‖ ^ 2, forall_mem_range.2 fun w ↦ by
      rw [hident w]; linarith [show 0 ≤ (1 / 2 : ℝ) * ‖p - w‖ ^ 2 by positivity]⟩
  refine le_antisymm (ciSup_le fun w ↦ ?_) ?_
  · rw [hident w]
    linarith [show 0 ≤ (1 / 2 : ℝ) * ‖p - w‖ ^ 2 by positivity]
  · have hle := le_ciSup hbdd p
    rw [hident p, sub_self, norm_zero] at hle
    nlinarith

/-- Explicit Hopf–Lax value for quadratic Lagrangian `L(w) = (1 / 2) * ‖w‖ ^ 2` and quadratic
initial datum `φ(y) = (1 / 2) * ‖y‖ ^ 2` at `t > 0`: `U(t, x) = ‖x‖ ^ 2 / (2 * (1 + t))`. -/
theorem hopfLax_half_norm_sq_eq {t : ℝ} (ht : 0 < t) (x : E) :
    TauCeti.hopfLax (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) t x = ‖x‖ ^ 2 / (2 * (1 + t)) := by
  have ht1 : 0 < 1 + t := by linarith
  have hident : ∀ y : E,
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + t * ((1 / 2 : ℝ) * ‖t⁻¹ • (x - y)‖ ^ 2) =
        ‖x‖ ^ 2 / (2 * (1 + t)) +
          ((1 + t) / (2 * t)) * ‖y - (1 / (1 + t)) • x‖ ^ 2 := fun y ↦ by
    have hy : ‖t⁻¹ • (x - y)‖ ^ 2 = t⁻¹ ^ 2 * ‖x - y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), mul_pow]
    rw [hy, norm_sub_sq_real x y, norm_sub_sq_real y ((1 / (1 + t)) • x),
      real_inner_smul_right, real_inner_comm x y, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow]
    have htne : t ≠ 0 := ht.ne'
    have ht1ne : 1 + t ≠ 0 := ht1.ne'
    field_simp; ring
  refine le_antisymm ?_ (TauCeti.le_hopfLax fun y ↦ ?_)
  · have hL : BddBelow (range fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) :=
      ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩
    have hle := TauCeti.hopfLax_le
      (L := fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (φ := fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (TauCeti.bddBelow_range_hopfLax_penalty hL hL ht.le x) ((1 / (1 + t)) • x)
    rw [hident] at hle
    simpa using hle
  · rw [hident y]
    linarith [show 0 ≤ ((1 + t) / (2 * t)) * ‖y - (1 / (1 + t)) • x‖ ^ 2 by positivity]

end SeminormedInnerProduct

section CompleteInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Complete-space Hilbert gradient specialization of the Hopf–Lax Hamilton–Jacobi differential
subsolution inequality, using the Riesz dual representative
`(InnerProductSpace.toDual ℝ E).symm (DUt.comp (ContinuousLinearMap.inr ℝ ℝ E))` of the spatial
Fréchet derivative. -/
theorem hopfLax_deriv_add_legendreHamiltonian_toDual_le_zero
    {L φ : E → ℝ} {t : ℝ} {x : E} {DUt : ℝ × E →L[ℝ] ℝ}
    (hφ : BddBelow (range φ)) (hL : BddBelow (range L)) (hLc : ConvexOn ℝ univ L)
    (ht : 0 < t)
    (hU : HasFDerivAt (fun q : ℝ × E ↦ TauCeti.hopfLax L φ q.1 q.2) DUt (t, x)) :
    DUt (1, 0) +
      legendreHamiltonian L
        ((InnerProductSpace.toDual ℝ E).symm (DUt.comp (ContinuousLinearMap.inr ℝ ℝ E))) ≤ 0 :=
  hopfLax_deriv_add_legendreHamiltonian_le_zero hφ hL hLc ht hU fun v ↦ by
    simp [InnerProductSpace.toDual_symm_apply]

end CompleteInnerProduct

section ActiveWitness

/-- Joint Fréchet derivative of the quadratic Hopf–Lax solution `U(t, x) = ‖x‖ ^ 2 / (2 * (1 + t))`
at any `(t, x) ∈ (0, ∞) × E` on a normed real inner product space `E`. -/
private lemma hasFDerivAt_hopfLax_half_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt
      (fun q : ℝ × E ↦
        TauCeti.hopfLax (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
          (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) q.1 q.2)
      ((-(‖x‖ ^ 2 / (2 * (1 + t) ^ 2))) • ContinuousLinearMap.fst ℝ ℝ E +
        ((1 + t)⁻¹ • (innerSL ℝ x)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) := by
  have hev : (fun q : ℝ × E ↦
      TauCeti.hopfLax (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
        (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) q.1 q.2) =ᶠ[𝓝 (t, x)]
      fun q : ℝ × E ↦ ‖q.2‖ ^ 2 * (2 * (1 + q.1))⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with q hq
    rw [hopfLax_half_norm_sq_eq hq, div_eq_mul_inv]
  have hnum := ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := (t, x))).norm_sq
  have hden := (((hasFDerivAt_const (1 : ℝ) (t, x)).add
    ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := (t, x)))).const_mul (2 : ℝ))
  have hinv := HasFDerivAt.comp (t, x)
    (hasFDerivAt_inv (by positivity : (2 : ℝ) * (1 + (t, x).1) ≠ 0)) hden
  have hprod : HasFDerivAt (fun q : ℝ × E ↦ ‖q.2‖ ^ 2 * (2 * (1 + q.1))⁻¹)
      (‖(t, x).2‖ ^ 2 •
        (ContinuousLinearMap.toSpanSingleton ℝ (-((2 * (1 + (t, x).1)) ^ 2)⁻¹)).comp
          ((2 : ℝ) • ((0 : ℝ × E →L[ℝ] ℝ) + ContinuousLinearMap.fst ℝ ℝ E)) +
        ((2 * (1 + (t, x).1))⁻¹) •
          ((2 • innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ E))) (t, x) :=
    hnum.mul hinv
  have hf_eq :
      ‖(t, x).2‖ ^ 2 •
        (ContinuousLinearMap.toSpanSingleton ℝ (-((2 * (1 + (t, x).1)) ^ 2)⁻¹)).comp
          ((2 : ℝ) • ((0 : ℝ × E →L[ℝ] ℝ) + ContinuousLinearMap.fst ℝ ℝ E)) +
        ((2 * (1 + (t, x).1))⁻¹) •
          ((2 • innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ E)) =
      ((-(‖x‖ ^ 2 / (2 * (1 + t) ^ 2))) • ContinuousLinearMap.fst ℝ ℝ E +
        ((1 + t)⁻¹ • (innerSL ℝ x)).comp (ContinuousLinearMap.snd ℝ ℝ E)) := by
    have ht1 : 1 + t ≠ 0 := by linarith
    apply ContinuousLinearMap.ext; intro q
    simp only [zero_add, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,
      ContinuousLinearMap.smul_comp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      ContinuousLinearMap.coe_snd', coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  exact (hf_eq ▸ hprod).congr_of_eventuallyEq hev

/-- Active non-degenerate witness on `EuclideanSpace ℝ (Fin 1)` for the Hopf–Lax Hamilton–Jacobi
theorem: for `L(w) = φ(w) = (1 / 2) * ‖w‖ ^ 2` at `t = 1` and `x = e₀ ≠ 0`, `TauCeti.hopfLax L φ`
is Fréchet differentiable with nonzero spatial gradient `(1 / 2) • e₀` and satisfies the exact
Hamilton–Jacobi equation `∂ₜ U(1, e₀) + H_L(∇ₓ U(1, e₀)) = 0`. -/
theorem exists_active_hopfLax_hamiltonJacobi_fin_one :
    ∃ (L φ : EuclideanSpace ℝ (Fin 1) → ℝ) (x gradX : EuclideanSpace ℝ (Fin 1))
      (DUt : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ),
      BddBelow (range φ) ∧ BddBelow (range L) ∧ ConvexOn ℝ univ L ∧ gradX ≠ 0 ∧
      HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ TauCeti.hopfLax L φ q.1 q.2)
        DUt (1, x) ∧
      (∀ v, ⟪gradX, v⟫ = DUt (0, v)) ∧
      DUt (1, 0) + legendreHamiltonian L gradX = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let gradX : EuclideanSpace ℝ (Fin 1) := (1 + (1 : ℝ))⁻¹ • e₀
  let DUt : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (-(‖e₀‖ ^ 2 / (2 * (1 + (1 : ℝ)) ^ 2))) • ContinuousLinearMap.fst ℝ ℝ _ +
      ((1 + (1 : ℝ))⁻¹ • (innerSL ℝ e₀)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hL_bdd : BddBelow (range L) := ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩
  have hgrad_ne : gradX ≠ 0 := fun h0 ↦ by
    have hnorm : ‖gradX‖ = 0 := by simp [h0]
    rw [norm_smul, he₀_norm] at hnorm; norm_num at hnorm
  refine ⟨L, L, e₀, gradX, DUt, hL_bdd, hL_bdd,
    by simpa [L] using
      TauCeti.convexOn_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) convex_univ zero_le_one 0,
    hgrad_ne, hasFDerivAt_hopfLax_half_norm_sq one_pos e₀, fun v ↦ ?_, ?_⟩
  · simp [gradX, DUt, real_inner_smul_left]
  · rw [legendreHamiltonian_half_norm_sq gradX]
    simp only [DUt, gradX, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_zero, smul_eq_mul,
      norm_smul, he₀_norm]
    norm_num

end ActiveWitness

end HamiltonJacobi

end TauCeti.PDE
