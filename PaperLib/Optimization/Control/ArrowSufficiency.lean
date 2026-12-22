module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Arrow Sufficiency, Infinite-Horizon Transversality, and Tsur–Zemel Equilibria

- This module develops Arrow-type convex control sufficiency, sharp infinite-horizon transversality,
  Tsur–Zemel stationary equilibrium characterization, and integrating-factor costate complementarity
  on real Hilbert and Banach spaces, building on
  `PaperLib.Optimization.Control.MaximumPrinciple`:

- **Minimized Hamiltonian**: `Dynamics.minimizedHamiltonian` defining
  `sInf ((fun u ↦ pontryaginHamiltonian f L t x p u) '' Ω)` together with upper/lower infimum
  bounds and exact attainment from `IsMinOn`.
- **Convex Fréchet tangent inequality**: `ConvexOn.hasFDerivAt_sub_le`,
  `ConvexOn.hasFDerivAt_inner_sub_le`, and `ConvexOn.hasDerivAt_sub_le` on arbitrary convex
  domains.
- **Finite-horizon Arrow sufficiency**: `Dynamics.intervalIntegral_sub_ge_inner_of_arrow`,
  `Dynamics.bolzaCost_le_of_arrow_conic_transversality`,
  `Dynamics.bolzaCost_le_of_arrow_free_endpoint`,
  `Dynamics.bolzaCost_le_of_arrow_fixed_endpoint`, and
  `Dynamics.bolzaCost_le_of_arrow_convex_hasFDerivAt`.
- **Infinite-horizon Arrow sufficiency and sharpness**: `Dynamics.IsInfiniteHorizonProcess`,
  `Dynamics.improperIntegral_le_of_arrow_frequently`,
  `Dynamics.improperIntegral_le_of_arrow_liminf`, `Dynamics.improperIntegral_le_of_arrow_tendsto`,
  `Dynamics.improperIntegral_le_of_arrow_tendsto_zero`,
  `Dynamics.improperIntegral_le_of_arrow_convex_hasDerivAt_real`, the positive discounted
  witness `Dynamics.witness_arrow_infiniteHorizon_discount`, and the positivity-only
  transversality counterexample
  `Dynamics.sharpness_infiniteHorizon_positivity_transversality_fails`.
- **Tsur–Zemel steady-state characterization and integrating-factor complementarity**:
  `Dynamics.tsurZemelValue`, `Dynamics.tsurZemelEvolution`,
  `Dynamics.tsurZemelEvolution_eq_add_mul_div`,
  `Dynamics.tsurZemelEvolution_eq_zero_iff_discounted_extremal`, `Dynamics.coordFunctional`,
  `Dynamics.integratingFactor_adjoint_identity`,
  `Dynamics.coordFunctional_complementarity_of_neg_f_u`,
  `Dynamics.lam_zero_pos_of_integral_identity`, and `Dynamics.lam_zero_pos_of_tendsto_zero`.

## Main declarations

- `Dynamics.minimizedHamiltonian`, `Dynamics.minimizedHamiltonian_le`,
  `Dynamics.le_minimizedHamiltonian`, `Dynamics.eq_minimizedHamiltonian_of_isMinOn`: minimized
  Pontryagin Hamiltonian and attainment identities.
- `ConvexOn.hasFDerivAt_sub_le`, `ConvexOn.hasFDerivAt_inner_sub_le`,
  `ConvexOn.hasDerivAt_sub_le`: first-order subgradient inequalities for differentiable convex
  functions on convex sets.
- `Dynamics.intervalIntegral_sub_ge_inner_of_arrow`,
  `Dynamics.bolzaCost_le_of_arrow_conic_transversality`,
  `Dynamics.bolzaCost_le_of_arrow_free_endpoint`,
  `Dynamics.bolzaCost_le_of_arrow_fixed_endpoint`,
  `Dynamics.bolzaCost_le_of_arrow_convex_hasFDerivAt`: domain-restricted finite-horizon Arrow
  sufficiency theorems.
- `Dynamics.IsInfiniteHorizonProcess`, `Dynamics.improperIntegral_le_of_arrow_frequently`,
  `Dynamics.improperIntegral_le_of_arrow_liminf`, `Dynamics.improperIntegral_le_of_arrow_tendsto`,
  `Dynamics.improperIntegral_le_of_arrow_tendsto_zero`,
  `Dynamics.improperIntegral_le_of_arrow_convex_hasDerivAt_real`,
  `Dynamics.witness_arrow_infiniteHorizon_discount`,
  `Dynamics.sharpness_infiniteHorizon_positivity_transversality_fails`: infinite-horizon Arrow
  sufficiency theorems and sharp positivity-transversality counterexample.
- `Dynamics.tsurZemelValue`, `Dynamics.tsurZemelEvolution`,
  `Dynamics.tsurZemelEvolution_eq_add_mul_div`,
  `Dynamics.tsurZemelEvolution_eq_zero_iff_discounted_extremal`, `Dynamics.coordFunctional`,
  `Dynamics.integratingFactor_adjoint_identity`,
  `Dynamics.coordFunctional_complementarity_of_neg_f_u`,
  `Dynamics.lam_zero_pos_of_integral_identity`, `Dynamics.lam_zero_pos_of_tendsto_zero`:
  Tsur–Zemel steady-state characterization and integrating-factor complementarity.

## References

* L. Bayon, P. Fortuny Ayuso, P. J. Garcia-Nieto, J. M. Grau, M. M. Ruiz, *Optimal control of
  counter-terrorism tactics*, arXiv:2501.08706 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Convex Fréchet tangent inequality on convex domains -/

namespace ConvexOn

section ConvexTangent

/-- **First-order tangent inequality for Fréchet-differentiable convex functions on a convex
domain.** If `φ : E → ℝ` is convex on convex `S ⊆ E` and has Fréchet derivative `Λ` at `x ∈ S`,
then `Λ (y - x) ≤ φ y - φ x` for every `y ∈ S`. -/
theorem hasFDerivAt_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {φ : E → ℝ} (hφ_conv : ConvexOn ℝ S φ) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {Λ : E →L[ℝ] ℝ} (hΛ : HasFDerivAt φ Λ x) :
    Λ (y - x) ≤ φ y - φ x := by
  let v : E := y - x
  have hline : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (Λ v) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hΛ' : HasFDerivAt φ Λ (x + (0 : ℝ) • v) := by simpa using hΛ
    have hcomp := hΛ'.comp_hasDerivAt 0 haff
    simpa [Function.comp_def] using hcomp
  have hslope := hline.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ (x + t • v) - φ x) ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcombo : x + t • v = (1 - t) • x + t • y := by
      simp only [v, smul_sub, sub_smul, one_smul]
      abel
    have hcvx := hφ_conv.2 hx hy h1t ht0.le (by ring)
    rw [← hcombo] at hcvx
    have hcvx' : φ (x + t • v) ≤ (1 - t) * φ x + t * φ y := by
      simpa [smul_eq_mul] using hcvx
    have hle : φ (x + t • v) - φ x ≤ t * (φ y - φ x) := by linarith
    calc
      t⁻¹ * (φ (x + t • v) - φ x) ≤ t⁻¹ * (t * (φ y - φ x)) :=
        mul_le_mul_of_nonneg_left hle (inv_pos.mpr ht0).le
      _ = φ y - φ x := by field_simp [ht0.ne']
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (x + t • v) - φ x)) (𝓝[>] 0) (𝓝 (Λ v)) := by
    simpa [smul_eq_mul, add_sub_cancel_left] using hslope
  exact le_of_tendsto htend (hev.mono fun t ht ↦ ht)

/-- **Inner-product specialization of `ConvexOn.hasFDerivAt_sub_le`.** When the Fréchet
derivative of `φ` at `x ∈ S` is given by `innerSL ℝ g`, `inner ℝ g (y - x) ≤ φ y - φ x` for all
`y ∈ S`. -/
theorem hasFDerivAt_inner_sub_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} {φ : H → ℝ} (hφ_conv : ConvexOn ℝ S φ) {x y g : H} (hx : x ∈ S) (hy : y ∈ S)
    (hg : HasFDerivAt φ (innerSL ℝ g) x) :
    inner ℝ g (y - x) ≤ φ y - φ x :=
  hφ_conv.hasFDerivAt_sub_le hx hy hg

/-- **Scalar specialization of `ConvexOn.hasFDerivAt_sub_le`.** If `φ : ℝ → ℝ` is convex on
convex `S ⊆ ℝ` and has ordinary derivative `φ'` at `x ∈ S`, then `φ' * (y - x) ≤ φ y - φ x` for
every `y ∈ S`. -/
theorem hasDerivAt_sub_le {S : Set ℝ} {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ S φ)
    {x y φ' : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hderiv : HasDerivAt φ φ' x) :
    φ' * (y - x) ≤ φ y - φ x := by
  have hle := hφ_conv.hasFDerivAt_sub_le hx hy hderiv.hasFDerivAt
  simpa [smul_eq_mul, mul_comm] using hle

end ConvexTangent

end ConvexOn

namespace Dynamics

/-! ### Minimized Pontryagin Hamiltonian -/

section MinimizedHamiltonian

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **minimized (derived) Pontryagin Hamiltonian**
`minimizedHamiltonian f L Ω t x p = sInf ((fun u ↦ pontryaginHamiltonian f L t x p u) '' Ω)`. -/
noncomputable def minimizedHamiltonian (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (Ω : Set U) (t : ℝ) (x p : H) : ℝ :=
  sInf ((fun u ↦ pontryaginHamiltonian f L t x p u) '' Ω)

/-- Definitional unfolding of `Dynamics.minimizedHamiltonian`. -/
lemma minimizedHamiltonian_def (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U) :
    minimizedHamiltonian f L Ω =
      fun t x p ↦ sInf ((fun u ↦ pontryaginHamiltonian f L t x p u) '' Ω) :=
  rfl

/-- Pointwise evaluation of `Dynamics.minimizedHamiltonian`. -/
@[simp, grind =]
lemma minimizedHamiltonian_apply (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (t : ℝ) (x p : H) :
    minimizedHamiltonian f L Ω t x p =
      sInf ((fun u ↦ pontryaginHamiltonian f L t x p u) '' Ω) :=
  rfl

/-- Whenever the Hamiltonian image over `Ω` is bounded below, `minimizedHamiltonian f L Ω t x p` is
at most `pontryaginHamiltonian f L t x p u` for every `u ∈ Ω`. -/
theorem minimizedHamiltonian_le {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {t : ℝ} {x p : H} {u : U}
    (hbdd : BddBelow ((fun v ↦ pontryaginHamiltonian f L t x p v) '' Ω)) (hu : u ∈ Ω) :
    minimizedHamiltonian f L Ω t x p ≤ pontryaginHamiltonian f L t x p u :=
  csInf_le hbdd ⟨u, hu, rfl⟩

/-- Any lower bound for `pontryaginHamiltonian f L t x p` over nonempty `Ω` bounds
`minimizedHamiltonian f L Ω t x p` from below. -/
theorem le_minimizedHamiltonian {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {t : ℝ} {x p : H} {m : ℝ} (hne : Ω.Nonempty)
    (hm : ∀ u ∈ Ω, m ≤ pontryaginHamiltonian f L t x p u) :
    m ≤ minimizedHamiltonian f L Ω t x p :=
  le_csInf (hne.image _) (fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hm u hu)

/-- If `u_star ∈ Ω` minimizes `u ↦ pontryaginHamiltonian f L t x p u` on `Ω`, then
`minimizedHamiltonian f L Ω t x p = pontryaginHamiltonian f L t x p u_star`. -/
theorem eq_minimizedHamiltonian_of_isMinOn {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {t : ℝ} {x p : H} {u_star : U} (hu_star : u_star ∈ Ω)
    (hmin : IsMinOn (fun u ↦ pontryaginHamiltonian f L t x p u) Ω u_star) :
    minimizedHamiltonian f L Ω t x p = pontryaginHamiltonian f L t x p u_star := by
  refine le_antisymm (minimizedHamiltonian_le ⟨pontryaginHamiltonian f L t x p u_star, ?_⟩ hu_star)
    (le_minimizedHamiltonian ⟨u_star, hu_star⟩ fun _ hv ↦ hmin hv)
  rintro _ ⟨v, hv, rfl⟩
  exact hmin hv

end MinimizedHamiltonian

/-! ### Finite-horizon domain-restricted Arrow sufficiency -/

section FiniteHorizonArrow

/-- **Core finite-horizon running-cost Arrow estimate.** If `(x_star, u_star)` and `(x, u)` are
piecewise admissible processes on `[a, b]` (`a ≤ b`) starting from `x₀`, `u_star` minimizes the
Hamiltonian on `(a, b)`, and `p` satisfies the minimized-Hamiltonian adjoint subgradient
inequality along `x`, then `inner ℝ (p b) (x_star b - x b)` is at most
`(∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, L t (x_star t) (u_star t)`. -/
theorem intervalIntegral_sub_ge_inner_of_arrow
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hx_star_S : ∀ t ∈ Ioo a b, x_star t ∈ S)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hx_S : ∀ t ∈ Ioo a b, x t ∈ S) :
    inner ℝ (p b) (x_star b - x b) ≤
      (∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, L t (x_star t) (u_star t) := by
  classical
  obtain ⟨hx_star_a, hx_star_cont, hu_star_mem, hf_star_int, hL_star_int, F_star, hdx_star⟩ :=
    hadm_star
  obtain ⟨hx_a, hx_cont, hu_mem, hf_int, hL_int, F_x, hdx⟩ := hadm
  let F : Finset ℝ := F_x ∪ F_star ∪ F_p
  have hx_sub_cont : ContinuousOn (fun s ↦ x s - x_star s) (Icc a b) := hx_cont.sub hx_star_cont
  have hdx_sub : ∀ t ∈ Ioo a b \ (F : Set ℝ),
      HasDerivAt (fun s ↦ x s - x_star s) (f t (x t) (u t) - f t (x_star t) (u_star t)) t :=
    fun t ht ↦ (hdx t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_union_left F_p (Finset.mem_union_left F_star h)))⟩).sub
      (hdx_star t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_union_left F_p (Finset.mem_union_right F_x h)))⟩)
  have hdp_F : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt p (p' t) t := fun t ht ↦
    hp_deriv t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    hab hx_sub_cont hp_cont (hf_int.sub hf_star_int) hp'_int hdx_sub hdp_F
  rw [hx_a, hx_star_a, sub_self, inner_zero_right, sub_zero] at hibp
  have hint_rhs := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
    hab hx_sub_cont hp_cont (hf_int.sub hf_star_int) hp'_int
  have hrun_le : -inner ℝ (p b) (x b - x_star b) ≤
      (∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, L t (x_star t) (u_star t) := by
    rw [← intervalIntegral.integral_sub hL_int hL_star_int, ← hibp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab hint_rhs.neg
      (hL_int.sub hL_star_int) fun t ht_Ioo ↦ ?_
    have hut : u t ∈ Ω := hu_mem t (Ioo_subset_Icc_self ht_Ioo)
    have hustar : u_star t ∈ Ω := hu_star_mem t (Ioo_subset_Icc_self ht_Ioo)
    have hmin_eq : minimizedHamiltonian f L Ω t (x_star t) (p t) =
        pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) :=
      eq_minimizedHamiltonian_of_isMinOn hustar (fun v hv ↦ hmin t ht_Ioo v hv)
    have hmin_le : minimizedHamiltonian f L Ω t (x t) (p t) ≤
        pontryaginHamiltonian f L t (x t) (p t) (u t) :=
      minimizedHamiltonian_le (hbdd t ht_Ioo (x t) (hx_S t ht_Ioo)) hut
    have hadj_t := hadj t ht_Ioo (x t) (hx_S t ht_Ioo)
    have hx_star_in : x_star t ∈ S := hx_star_S t ht_Ioo
    rw [hmin_eq] at hadj_t
    have hH_le : -inner ℝ (p' t) (x t - x_star t) ≤
        pontryaginHamiltonian f L t (x t) (p t) (u t) -
          pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) := by linarith
    simp only [pontryaginHamiltonian_apply] at hH_le
    linarith [inner_sub_right (𝕜 := ℝ) (p t) (f t (x t) (u t)) (f t (x_star t) (u_star t))]
  simpa only [← inner_neg_right, neg_sub] using hrun_le

/-- **Domain-restricted Arrow sufficiency theorem with conic terminal transversality.** Under
pointwise Hamiltonian minimization, boundedness below and the minimized-Hamiltonian adjoint
subgradient inequality on a state domain `S`, together with terminal convexity and conic
transversality against `K : ProperCone ℝ H`, `(x_star, u_star)` minimizes `bolzaCost L Φ a b`
among all piecewise admissible processes remaining in `S` on `(a, b)` with `x b - x_ref ∈ K`. -/
theorem bolzaCost_le_of_arrow_conic_transversality
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ x_ref : H} {K : ProperCone ℝ H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hx_star_S : ∀ t ∈ Ioo a b, x_star t ∈ S)
    (hterm_star : x_star b - x_ref ∈ K)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    {ξ : H}
    (hΦ_sub : ∀ y : H, y - x_ref ∈ K →
      inner ℝ ξ (y - x_star b) ≤ Φ y - Φ (x_star b))
    (hpolar : p b - ξ ∈ K.polar)
    (hcomp : inner ℝ (p b - ξ) (x_star b - x_ref) = 0)
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hx_S : ∀ t ∈ Ioo a b, x t ∈ S)
    (hterm : x b - x_ref ∈ K) :
    bolzaCost L Φ a b x_star u_star ≤ bolzaCost L Φ a b x u := by
  have hrun_le := intervalIntegral_sub_ge_inner_of_arrow hab hadm_star hx_star_S hp_cont hp'_int
    hp_deriv hmin hbdd hadj hadm hx_S
  have hrun_neg : -inner ℝ (p b) (x b - x_star b) ≤
      (∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, L t (x_star t) (u_star t) := by
    simpa only [← inner_neg_right, neg_sub] using hrun_le
  have hproj_eq : x_star b - x_ref = K.proj ((x_star b - x_ref) + (p b - ξ)) := by
    rw [ProperCone.eq_proj_iff, add_sub_cancel_left]
    exact ⟨hterm_star, hcomp, hpolar⟩
  have hdiff : inner ℝ (p b - ξ) (x b - x_star b) ≤ 0 := by
    have hobtuse : inner ℝ (((x_star b - x_ref) + (p b - ξ)) -
        K.proj ((x_star b - x_ref) + (p b - ξ)))
        ((x b - x_ref) - K.proj ((x_star b - x_ref) + (p b - ξ))) ≤ 0 :=
      ProperCone.inner_sub_proj_le_zero hterm
    rwa [← hproj_eq, add_sub_cancel_left, sub_sub_sub_cancel_right] at hobtuse
  have hterm_ineq : inner ℝ (p b) (x b - x_star b) ≤ Φ (x b) - Φ (x_star b) := by
    rw [inner_sub_left] at hdiff
    linarith [hΦ_sub (x b) hterm]
  simp only [bolzaCost_apply]
  linarith

/-- **Domain-restricted Arrow sufficiency with free right endpoint.** -/
theorem bolzaCost_le_of_arrow_free_endpoint
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hx_star_S : ∀ t ∈ Ioo a b, x_star t ∈ S)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    (hΦ_sub : ∀ y : H, inner ℝ (p b) (y - x_star b) ≤ Φ y - Φ (x_star b))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hx_S : ∀ t ∈ Ioo a b, x t ∈ S) :
    bolzaCost L Φ a b x_star u_star ≤ bolzaCost L Φ a b x u := by
  have hrun_le := intervalIntegral_sub_ge_inner_of_arrow hab hadm_star hx_star_S hp_cont hp'_int
    hp_deriv hmin hbdd hadj hadm hx_S
  rw [← neg_sub (x b), inner_neg_right] at hrun_le
  have hΦ := hΦ_sub (x b)
  simp only [bolzaCost_apply]
  linarith

/-- **Domain-restricted Arrow sufficiency with fixed right endpoint `x_ref`.** -/
theorem bolzaCost_le_of_arrow_fixed_endpoint
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ x_ref : H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hx_star_S : ∀ t ∈ Ioo a b, x_star t ∈ S)
    (hterm_star : x_star b = x_ref)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hx_S : ∀ t ∈ Ioo a b, x t ∈ S)
    (hterm : x b = x_ref) :
    bolzaCost L Φ a b x_star u_star ≤ bolzaCost L Φ a b x u := by
  have hrun_le := intervalIntegral_sub_ge_inner_of_arrow hab hadm_star hx_star_S hp_cont hp'_int
    hp_deriv hmin hbdd hadj hadm hx_S
  rw [hterm_star, hterm, sub_self, inner_zero_right] at hrun_le
  simp only [bolzaCost_apply, hterm_star, hterm]
  linarith

/-- **Convex Fréchet-differentiable Arrow sufficiency with conic terminal transversality.** When
`y ↦ minimizedHamiltonian f L Ω t y (p t)` is convex on `S` and Fréchet-differentiable at
`x_star t` with gradient `-p' t` for each `t ∈ (a, b)`, `ConvexOn.hasFDerivAt_inner_sub_le`
supplies the adjoint subgradient inequality in `bolzaCost_le_of_arrow_conic_transversality`. -/
theorem bolzaCost_le_of_arrow_convex_hasFDerivAt
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ} {Ω : Set U}
    {a b : ℝ} (hab : a ≤ b) {x₀ x_ref : H} {K : ProperCone ℝ H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x_star u_star)
    (hx_star_S : ∀ t ∈ Ioo a b, x_star t ∈ S)
    (hterm_star : x_star b - x_ref ∈ K)
    {p p' : ℝ → H} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ t ∈ Ioo a b \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hconv : ∀ t ∈ Ioo a b, ConvexOn ℝ S (fun y ↦ minimizedHamiltonian f L Ω t y (p t)))
    (hgrad : ∀ t ∈ Ioo a b,
      HasFDerivAt (fun y ↦ minimizedHamiltonian f L Ω t y (p t))
        (innerSL ℝ (-p' t)) (x_star t))
    {ξ : H}
    (hΦ_sub : ∀ y : H, y - x_ref ∈ K →
      inner ℝ ξ (y - x_star b) ≤ Φ y - Φ (x_star b))
    (hpolar : p b - ξ ∈ K.polar)
    (hcomp : inner ℝ (p b - ξ) (x_star b - x_ref) = 0)
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hx_S : ∀ t ∈ Ioo a b, x t ∈ S)
    (hterm : x b - x_ref ∈ K) :
    bolzaCost L Φ a b x_star u_star ≤ bolzaCost L Φ a b x u :=
  bolzaCost_le_of_arrow_conic_transversality hab hadm_star hx_star_S hterm_star hp_cont hp'_int
    hp_deriv hmin hbdd
    (fun t ht y hy ↦ by
      simpa only [inner_neg_left] using
        (hconv t ht).hasFDerivAt_inner_sub_le (hx_star_S t ht) hy (hgrad t ht))
    hΦ_sub hpolar hcomp hadm hx_S hterm

end FiniteHorizonArrow

/-! ### Infinite-horizon processes, sharp Arrow sufficiency, and counterexample -/

section InfiniteHorizonArrow

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An **infinite-horizon piecewise admissible control process** on `[a, ∞)`: a pair `(x, u)`
that is a `Dynamics.IsPiecewiseAdmissibleProcess` on every finite horizon `[a, T]` with `a ≤ T`. -/
def IsInfiniteHorizonProcess (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (a : ℝ) (x₀ : H) (x : ℝ → H) (u : ℝ → U) : Prop :=
  ∀ T : ℝ, a ≤ T → IsPiecewiseAdmissibleProcess f L Ω a T x₀ x u

/-- Definitional unfolding of `Dynamics.IsInfiniteHorizonProcess`. -/
lemma isInfiniteHorizonProcess_def (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Ω : Set U)
    (a : ℝ) (x₀ : H) (x : ℝ → H) (u : ℝ → U) :
    IsInfiniteHorizonProcess f L Ω a x₀ x u =
      ∀ T : ℝ, a ≤ T → IsPiecewiseAdmissibleProcess f L Ω a T x₀ x u :=
  rfl

/-- Equivalence characterizing `Dynamics.IsInfiniteHorizonProcess`. -/
@[simp, grind =]
lemma isInfiniteHorizonProcess_iff {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a : ℝ} {x₀ : H} {x : ℝ → H} {u : ℝ → U} :
    IsInfiniteHorizonProcess f L Ω a x₀ x u ↔
      ∀ T : ℝ, a ≤ T → IsPiecewiseAdmissibleProcess f L Ω a T x₀ x u :=
  Iff.rfl

/-- Any infinite-horizon piecewise admissible process restricts to any finite horizon `[a, T]`
(`a ≤ T`). -/
theorem IsInfiniteHorizonProcess.isPiecewiseAdmissibleProcess
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a T : ℝ} {x₀ : H} {x : ℝ → H} {u : ℝ → U}
    (h : IsInfiniteHorizonProcess f L Ω a x₀ x u) (haT : a ≤ T) :
    IsPiecewiseAdmissibleProcess f L Ω a T x₀ x u :=
  h T haT

/-- **Infinite-horizon Arrow sufficiency under frequent `-ε` transversality.** If improper costs
converge to `J_star` and `J`, the Arrow conditions hold on `(a, ∞)`, and for every `ε > 0`
there exist arbitrarily large `T ≥ a` with `-ε ≤ inner ℝ (p T) (x_star T - x T)`, then
`J_star ≤ J`. -/
theorem improperIntegral_le_of_arrow_frequently
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a : ℝ} {x₀ : H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsInfiniteHorizonProcess f L Ω a x₀ x_star u_star)
    (hx_star_S : ∀ t > a, x_star t ∈ S)
    {p p' : ℝ → H} {F_p : ℝ → Finset ℝ}
    (hp_cont : ∀ T : ℝ, a ≤ T → ContinuousOn p (Icc a T))
    (hp'_int : ∀ T : ℝ, a ≤ T → IntervalIntegrable p' volume a T)
    (hp_deriv : ∀ T : ℝ, a ≤ T → ∀ t ∈ Ioo a T \ (F_p T : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t > a, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t > a, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t > a, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsInfiniteHorizonProcess f L Ω a x₀ x u)
    (hx_S : ∀ t > a, x t ∈ S)
    {J_star J : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in a..T, L t (x_star t) (u_star t)) atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in a..T, L t (x t) (u t)) atTop (𝓝 J))
    (htrans : ∀ ε > 0, ∃ᶠ T in atTop, -ε ≤ inner ℝ (p T) (x_star T - x T)) :
    J_star ≤ J := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hΔJ : Tendsto
      (fun T ↦ (∫ t in a..T, L t (x t) (u t)) - ∫ t in a..T, L t (x_star t) (u_star t))
      atTop (𝓝 (J - J_star)) := hJ.sub hJ_star
  have hev_ΔJ : ∀ᶠ T in atTop,
      (∫ t in a..T, L t (x t) (u t)) - ∫ t in a..T, L t (x_star t) (u_star t) <
        J - J_star + ε / 2 :=
    hΔJ (Iio_mem_nhds (by linarith))
  have hev_a : ∀ᶠ T in atTop, a ≤ T := eventually_ge_atTop a
  obtain ⟨T, ⟨hTa, hTΔ⟩, hTtr⟩ :=
    ((hev_a.and hev_ΔJ).and_frequently (htrans (ε / 2) (half_pos hε))).exists
  have hinner := intervalIntegral_sub_ge_inner_of_arrow hTa (hadm_star T hTa)
    (fun t ht ↦ hx_star_S t ht.1) (hp_cont T hTa) (hp'_int T hTa) (hp_deriv T hTa)
    (fun t ht ↦ hmin t ht.1) (fun t ht ↦ hbdd t ht.1) (fun t ht ↦ hadj t ht.1)
    (hadm T hTa) (fun t ht ↦ hx_S t ht.1)
  linarith

/-- **Infinite-horizon Arrow sufficiency under nonnegative `liminf` transversality.** -/
theorem improperIntegral_le_of_arrow_liminf
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a : ℝ} {x₀ : H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsInfiniteHorizonProcess f L Ω a x₀ x_star u_star)
    (hx_star_S : ∀ t > a, x_star t ∈ S)
    {p p' : ℝ → H} {F_p : ℝ → Finset ℝ}
    (hp_cont : ∀ T : ℝ, a ≤ T → ContinuousOn p (Icc a T))
    (hp'_int : ∀ T : ℝ, a ≤ T → IntervalIntegrable p' volume a T)
    (hp_deriv : ∀ T : ℝ, a ≤ T → ∀ t ∈ Ioo a T \ (F_p T : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t > a, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t > a, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t > a, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsInfiniteHorizonProcess f L Ω a x₀ x u)
    (hx_S : ∀ t > a, x t ∈ S)
    {J_star J : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in a..T, L t (x_star t) (u_star t)) atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in a..T, L t (x t) (u t)) atTop (𝓝 J))
    (hbdd_below : atTop.IsBoundedUnder (· ≥ ·) (fun T ↦ inner ℝ (p T) (x_star T - x T)))
    (hliminf : 0 ≤ liminf (fun T ↦ inner ℝ (p T) (x_star T - x T)) atTop) :
    J_star ≤ J := by
  refine improperIntegral_le_of_arrow_frequently hadm_star hx_star_S hp_cont hp'_int hp_deriv hmin
    hbdd hadj hadm hx_S hJ_star hJ fun ε hε ↦ ?_
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hev : ∀ᶠ T in atTop, inner ℝ (p T) (x_star T - x T) ≤ -ε :=
    hnot.mono fun _ h ↦ (lt_of_not_ge h).le
  have hlim_le : liminf (fun T ↦ inner ℝ (p T) (x_star T - x T)) atTop ≤ -ε :=
    liminf_le_of_frequently_le hev.frequently hbdd_below
  linarith

/-- **Infinite-horizon Arrow sufficiency when `inner ℝ (p T) (x_star T - x T) → M` with `0 ≤ M`.**
-/
theorem improperIntegral_le_of_arrow_tendsto
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a : ℝ} {x₀ : H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsInfiniteHorizonProcess f L Ω a x₀ x_star u_star)
    (hx_star_S : ∀ t > a, x_star t ∈ S)
    {p p' : ℝ → H} {F_p : ℝ → Finset ℝ}
    (hp_cont : ∀ T : ℝ, a ≤ T → ContinuousOn p (Icc a T))
    (hp'_int : ∀ T : ℝ, a ≤ T → IntervalIntegrable p' volume a T)
    (hp_deriv : ∀ T : ℝ, a ≤ T → ∀ t ∈ Ioo a T \ (F_p T : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t > a, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t > a, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t > a, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsInfiniteHorizonProcess f L Ω a x₀ x u)
    (hx_S : ∀ t > a, x t ∈ S)
    {J_star J M : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in a..T, L t (x_star t) (u_star t)) atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in a..T, L t (x t) (u t)) atTop (𝓝 J))
    (hM_tend : Tendsto (fun T ↦ inner ℝ (p T) (x_star T - x T)) atTop (𝓝 M))
    (hM_nonneg : 0 ≤ M) :
    J_star ≤ J := by
  refine improperIntegral_le_of_arrow_frequently hadm_star hx_star_S hp_cont hp'_int hp_deriv
    hmin hbdd hadj hadm hx_S hJ_star hJ fun ε hε ↦ ?_
  have hev : ∀ᶠ T in atTop, (-ε : ℝ) < inner ℝ (p T) (x_star T - x T) :=
    hM_tend (Ioi_mem_nhds (by linarith))
  exact (hev.mono fun _ h ↦ h.le).frequently

/-- **Infinite-horizon Arrow sufficiency under vanishing costate `p T → 0` and bounded state
differences `‖x_star T - x T‖ ≤ B`.** -/
theorem improperIntegral_le_of_arrow_tendsto_zero
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U}
    {a : ℝ} {x₀ : H} {S : Set H}
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsInfiniteHorizonProcess f L Ω a x₀ x_star u_star)
    (hx_star_S : ∀ t > a, x_star t ∈ S)
    {p p' : ℝ → H} {F_p : ℝ → Finset ℝ}
    (hp_cont : ∀ T : ℝ, a ≤ T → ContinuousOn p (Icc a T))
    (hp'_int : ∀ T : ℝ, a ≤ T → IntervalIntegrable p' volume a T)
    (hp_deriv : ∀ T : ℝ, a ≤ T → ∀ t ∈ Ioo a T \ (F_p T : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t > a, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t > a, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t > a, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        minimizedHamiltonian f L Ω t y (p t) -
          minimizedHamiltonian f L Ω t (x_star t) (p t))
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsInfiniteHorizonProcess f L Ω a x₀ x u)
    (hx_S : ∀ t > a, x t ∈ S)
    {J_star J B : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in a..T, L t (x_star t) (u_star t)) atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in a..T, L t (x t) (u t)) atTop (𝓝 J))
    (hp_zero : Tendsto p atTop (𝓝 0))
    (hx_bdd : ∀ᶠ T in atTop, ‖x_star T - x T‖ ≤ B) :
    J_star ≤ J := by
  have hinner_zero : Tendsto (fun T ↦ inner ℝ (p T) (x_star T - x T)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hp_zero ⊢
    intro ε hε
    obtain ⟨B', hB'0, hB'⟩ : ∃ B' : ℝ, 0 < B' ∧ B ≤ B' := ⟨max 1 B, by positivity, le_max_right 1 B⟩
    obtain ⟨T₁, hT₁⟩ := hp_zero (ε / B') (div_pos hε hB'0)
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hx_bdd
    refine ⟨max T₁ T₂, fun T hT ↦ ?_⟩
    have hnorm : ‖inner ℝ (p T) (x_star T - x T)‖ ≤ ‖p T‖ * ‖x_star T - x T‖ :=
      norm_inner_le_norm (p T) (x_star T - x T)
    have hpT : ‖p T‖ < ε / B' := by
      simpa only [dist_zero_right] using hT₁ T ((le_max_left T₁ T₂).trans hT)
    have hxT : ‖x_star T - x T‖ ≤ B' := (hT₂ T ((le_max_right T₁ T₂).trans hT)).trans hB'
    have hmul : ‖p T‖ * ‖x_star T - x T‖ < ε := by
      calc
        ‖p T‖ * ‖x_star T - x T‖ ≤ ‖p T‖ * B' :=
          mul_le_mul_of_nonneg_left hxT (norm_nonneg _)
        _ < (ε / B') * B' := (mul_lt_mul_iff_left₀ hB'0).mpr hpT
        _ = ε := div_mul_cancel₀ ε hB'0.ne'
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs] using hnorm.trans_lt hmul
  exact improperIntegral_le_of_arrow_tendsto hadm_star hx_star_S hp_cont hp'_int hp_deriv hmin
    hbdd hadj hadm hx_S hJ_star hJ hinner_zero le_rfl

/-- **Scalar convex differentiable infinite-horizon Arrow sufficiency.** When `H = ℝ`,
`y ↦ minimizedHamiltonian f L Ω t y (p t)` is convex on convex `S ⊆ ℝ` and differentiable at
`x_star t` with derivative `-p' t`, frequent `-ε` transversality implies `J_star ≤ J`. -/
theorem improperIntegral_le_of_arrow_convex_hasDerivAt_real
    {U : Type*} {f : ℝ → ℝ → U → ℝ} {L : ℝ → ℝ → U → ℝ} {Ω : Set U}
    {a : ℝ} {x₀ : ℝ} {S : Set ℝ}
    {x_star : ℝ → ℝ} {u_star : ℝ → U}
    (hadm_star : IsInfiniteHorizonProcess f L Ω a x₀ x_star u_star)
    (hx_star_S : ∀ t > a, x_star t ∈ S)
    {p p' : ℝ → ℝ} {F_p : ℝ → Finset ℝ}
    (hp_cont : ∀ T : ℝ, a ≤ T → ContinuousOn p (Icc a T))
    (hp'_int : ∀ T : ℝ, a ≤ T → IntervalIntegrable p' volume a T)
    (hp_deriv : ∀ T : ℝ, a ≤ T → ∀ t ∈ Ioo a T \ (F_p T : Set ℝ), HasDerivAt p (p' t) t)
    (hmin : ∀ t > a, ∀ u ∈ Ω,
      pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t > a, ∀ y ∈ S,
      BddBelow ((fun u ↦ pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hconv : ∀ t > a, ConvexOn ℝ S (fun y ↦ minimizedHamiltonian f L Ω t y (p t)))
    (hgrad : ∀ t > a,
      HasDerivAt (fun y ↦ minimizedHamiltonian f L Ω t y (p t)) (-p' t) (x_star t))
    {x : ℝ → ℝ} {u : ℝ → U}
    (hadm : IsInfiniteHorizonProcess f L Ω a x₀ x u)
    (hx_S : ∀ t > a, x t ∈ S)
    {J_star J : ℝ}
    (hJ_star : Tendsto (fun T ↦ ∫ t in a..T, L t (x_star t) (u_star t)) atTop (𝓝 J_star))
    (hJ : Tendsto (fun T ↦ ∫ t in a..T, L t (x t) (u t)) atTop (𝓝 J))
    (htrans : ∀ ε > 0, ∃ᶠ T in atTop, -ε ≤ p T * (x_star T - x T)) :
    J_star ≤ J :=
  improperIntegral_le_of_arrow_frequently hadm_star hx_star_S hp_cont hp'_int hp_deriv hmin hbdd
    (fun t ht y hy ↦ by
      simpa only [Real.inner_apply, neg_mul] using
        (hconv t ht).hasDerivAt_sub_le (hx_star_S t ht) hy (hgrad t ht))
    hadm hx_S hJ_star hJ (by simpa only [Real.inner_apply] using htrans)

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    have hd : HasDerivAt (fun s : ℝ ↦ c * s) (0 * t + c * 1) t :=
      (hasDerivAt_const t c).mul (hasDerivAt_id' t)
    simpa using hd
  have hexp := (Real.hasDerivAt_exp (c * t)).comp t hlin
  simpa only [Function.comp_def, mul_comm] using hexp

private lemma intervalIntegral_exp_neg_mul {c T : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.exp (-c * t) = (1 - Real.exp (-c * T)) / c := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-c * s) / c) (Real.exp (-c * t)) t := fun t _ ↦ by
    have hd := ((hasDerivAt_exp_const_mul (-c) t).neg).div_const c
    convert hd using 1
    field_simp [hc]
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)
  rw [hid]
  have h0 : -c * 0 = 0 := by ring
  rw [h0, Real.exp_zero]
  ring

private lemma tendsto_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ Real.exp (-c * T)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

/-- **Positive discounted infinite-horizon Arrow witness.** For dynamics `ẋ = -x + u`, running
cost `(x^2 + u^2) e^{-t}`, control set `Ω = [0, ∞)`, initial state `x₀ = 1`, zero control
`u_star ≡ 0`, trajectory `x_star t = e^{-t}`, and costate `p t = (2 / 3) e^{-2 t}`,
`(x_star, u_star)` attains cost `1 / 3` and minimizes cost among all infinite-horizon admissible
processes satisfying the frequent `-ε` Arrow transversality condition. -/
theorem witness_arrow_infiniteHorizon_discount :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ -x + u
    let L : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ (x ^ 2 + u ^ 2) * Real.exp (-t)
    let Ω : Set ℝ := Ici 0
    let x_star : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let u_star : ℝ → ℝ := fun _ ↦ 0
    let p : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * Real.exp (-2 * t)
    IsInfiniteHorizonProcess f L Ω 0 1 x_star u_star ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_star t) (u_star t)) atTop (𝓝 (1 / 3 : ℝ)) ∧
      ∀ (x u : ℝ → ℝ) (J : ℝ),
        IsInfiniteHorizonProcess f L Ω 0 1 x u →
        Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x t) (u t)) atTop (𝓝 J) →
        (∀ ε > 0, ∃ᶠ T in atTop, -ε ≤ p T * (x_star T - x T)) →
        (1 / 3 : ℝ) ≤ J := by
  dsimp only
  let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ -x + u
  let L : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ (x ^ 2 + u ^ 2) * Real.exp (-t)
  let Ω : Set ℝ := Ici 0
  let x_star : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let u_star : ℝ → ℝ := fun _ ↦ 0
  let p : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * Real.exp (-2 * t)
  let p' : ℝ → ℝ := fun t ↦ -(4 / 3 : ℝ) * Real.exp (-2 * t)
  have hadm_star : IsInfiniteHorizonProcess f L Ω 0 1 x_star u_star := by
    intro T _
    refine ⟨by simp [x_star], (Real.continuous_exp.comp continuous_neg).continuousOn,
      fun _ _ ↦ le_rfl, ?_, ?_, ∅, fun t _ ↦ ?_⟩
    · exact ((Real.continuous_exp.comp continuous_neg).neg.add continuous_const).intervalIntegrable
        0 T
    · have hcont : Continuous (fun t : ℝ ↦ ((Real.exp (-t)) ^ 2 + 0 ^ 2) * Real.exp (-t)) := by
        fun_prop
      exact hcont.intervalIntegrable 0 T
    · have hdx := hasDerivAt_exp_const_mul (-1) t
      have hdx' : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa only [neg_one_mul] using hdx
      convert hdx' using 1
      simp only [f, x_star, u_star]; ring
  have hJ_star :
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_star t) (u_star t)) atTop (𝓝 (1 / 3 : ℝ)) := by
    have heq (T : ℝ) : (∫ t in (0 : ℝ)..T, L t (x_star t) (u_star t)) =
        (1 - Real.exp (-3 * T)) / 3 := by
      have hcongr : ∀ t : ℝ, L t (x_star t) (u_star t) = Real.exp (-3 * t) := fun t ↦ by
        simp only [L, x_star, u_star, sq, mul_zero, add_zero, ← Real.exp_add]
        congr 1; ring
      simp_rw [hcongr]
      exact intervalIntegral_exp_neg_mul (by norm_num)
    simp_rw [heq]
    have hdiv : Tendsto (fun T ↦ (1 - Real.exp (-3 * T)) / 3) atTop (𝓝 ((1 - 0) / 3)) :=
      (tendsto_const_nhds.sub (tendsto_exp_neg_mul_zero (by norm_num))).div_const 3
    simpa using hdiv
  refine ⟨hadm_star, hJ_star, fun x u J hadm hJ htrans ↦ ?_⟩
  have hmin_pt (t y v : ℝ) (hv : v ∈ Ω) :
      pontryaginHamiltonian f L t y (p t) 0 ≤ pontryaginHamiltonian f L t y (p t) v := by
    have hp0 : 0 ≤ p t := mul_nonneg (by norm_num) (Real.exp_pos _).le
    have hsq : 0 ≤ v ^ 2 * Real.exp (-t) := mul_nonneg (sq_nonneg v) (Real.exp_pos _).le
    have hpu : 0 ≤ p t * v := mul_nonneg hp0 hv
    have hdiff : pontryaginHamiltonian f L t y (p t) v -
        pontryaginHamiltonian f L t y (p t) 0 = v ^ 2 * Real.exp (-t) + p t * v := by
      simp only [pontryaginHamiltonian_apply, Real.inner_apply, L, f]
      ring
    linarith
  have hmin_eq (t y : ℝ) :
      minimizedHamiltonian f L Ω t y (p t) = y ^ 2 * Real.exp (-t) - p t * y := by
    rw [eq_minimizedHamiltonian_of_isMinOn (u_star := 0) (le_rfl : (0 : ℝ) ∈ Ω)
      (fun v hv ↦ hmin_pt t y v hv)]
    simp only [pontryaginHamiltonian_apply, Real.inner_apply, L, f]
    ring
  refine improperIntegral_le_of_arrow_convex_hasDerivAt_real (S := univ) (p := p) (p' := p')
    hadm_star (fun _ _ ↦ mem_univ _)
    (fun T _ ↦ (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn)
    (fun T _ ↦ (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T)
    (F_p := fun _ ↦ ∅) (fun T _ t _ ↦ ?_)
    (fun t _ v hv ↦ hmin_pt t (x_star t) v hv)
    (fun t _ y _ ↦ ⟨pontryaginHamiltonian f L t y (p t) 0,
      fun _ ⟨v, hv, heq⟩ ↦ heq ▸ hmin_pt t y v hv⟩)
    (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    hadm (fun _ _ ↦ mem_univ _) hJ_star hJ htrans
  · have hid := (hasDerivAt_exp_const_mul (-2) t).const_mul (2 / 3 : ℝ)
    convert hid using 1
    simp only [p']; ring
  · have hcongr : (fun y : ℝ ↦ minimizedHamiltonian f L Ω t y (p t)) =
        fun y : ℝ ↦ Real.exp (-t) * y ^ 2 + (-p t) * y := by
      ext y; rw [hmin_eq]; ring
    rw [hcongr]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hexp0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hsq : 0 ≤ a * b * (x - y) ^ 2 * Real.exp (-t) := by positivity
    have h1 :
        a * (Real.exp (-t) * x ^ 2 + (-p t) * x) +
            b * (Real.exp (-t) * y ^ 2 + (-p t) * y) -
          (Real.exp (-t) * (a * x + b * y) ^ 2 + (-p t) * (a * x + b * y)) =
          (a + b) * (Real.exp (-t) * (a * x ^ 2 + b * y ^ 2)) -
            Real.exp (-t) * (a * x + b * y) ^ 2 := by
      rw [hab]; ring
    have h2 :
        (a + b) * (Real.exp (-t) * (a * x ^ 2 + b * y ^ 2)) -
          Real.exp (-t) * (a * x + b * y) ^ 2 =
          a * b * (x - y) ^ 2 * Real.exp (-t) := by
      ring
    linarith
  · have hcongr : (fun y : ℝ ↦ minimizedHamiltonian f L Ω t y (p t)) =
        fun y : ℝ ↦ y ^ 2 * Real.exp (-t) - p t * y := by
      ext y; exact hmin_eq t y
    rw [hcongr]
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.exp (-t)) (2 * x_star t * Real.exp (-t))
        (x_star t) := by
      have hm := (hasDerivAt_id' (x_star t)).mul (hasDerivAt_id' (x_star t))
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x_star t) (x_star t) :=
        (hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simp only [Pi.mul_apply, sq])).congr_deriv (by ring)
      exact hd.mul_const (Real.exp (-t))
    have hlin : HasDerivAt (fun y : ℝ ↦ p t * y) (p t) (x_star t) := by
      simpa only [mul_one] using (hasDerivAt_id' (x_star t)).const_mul (p t)
    convert hsq.sub hlin using 1
    simp only [x_star, p, p']
    have hexp : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hexp]
    ring

/-- **Positivity-only transversality fails for infinite-horizon minimization.** With `Ω = [0, 1]`,
`x₀ = 1`, `f(t, x, u) = x - u`, and `L(t, x, u) = (x + u^2) e^{-2 t}`, the extremal
`(x_star ≡ 1, u_star ≡ 1)` with `p(t) = e^{-2 t} + e^{-t}` satisfies all Pontryagin necessary and
Arrow convex-Hamiltonian conditions with `p(t) → 0` and `lim_{T → ∞} p(T) x(T) ≥ 0` for every
infinite-horizon admissible process `(x, u)`, yet `u_comp ≡ 1/2` achieves strictly smaller cost
`7 / 8 < 1`. -/
theorem sharpness_infiniteHorizon_positivity_transversality_fails :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ x - u
    let L : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ (x + u ^ 2) * Real.exp (-2 * t)
    let Ω : Set ℝ := Icc 0 1
    let x_star : ℝ → ℝ := fun _ ↦ 1
    let u_star : ℝ → ℝ := fun _ ↦ 1
    let p : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) + Real.exp (-t)
    let x_comp : ℝ → ℝ := fun t ↦ (1 + Real.exp t) / 2
    let u_comp : ℝ → ℝ := fun _ ↦ 1 / 2
    IsInfiniteHorizonProcess f L Ω 0 1 x_star u_star ∧
      (∀ t ≥ 0, HasDerivAt p (-Real.exp (-2 * t) - p t) t) ∧
      (∀ t ≥ 0, ∀ u ∈ Ω,
        pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
          pontryaginHamiltonian f L t (x_star t) (p t) u) ∧
      (∀ t ≥ 0, ConvexOn ℝ univ (fun y ↦ minimizedHamiltonian f L Ω t y (p t))) ∧
      Tendsto p atTop (𝓝 0) ∧
      (∀ x u : ℝ → ℝ, IsInfiniteHorizonProcess f L Ω 0 1 x u →
        ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun T ↦ p T * x T) atTop (𝓝 M)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_star t) (u_star t)) atTop (𝓝 (1 : ℝ)) ∧
      IsInfiniteHorizonProcess f L Ω 0 1 x_comp u_comp ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_comp t) (u_comp t)) atTop (𝓝 (7 / 8 : ℝ)) ∧
      (7 / 8 : ℝ) < 1 := by
  dsimp only
  let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ x - u
  let L : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ (x + u ^ 2) * Real.exp (-2 * t)
  let Ω : Set ℝ := Icc 0 1
  let x_star : ℝ → ℝ := fun _ ↦ 1
  let u_star : ℝ → ℝ := fun _ ↦ 1
  let p : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) + Real.exp (-t)
  let x_comp : ℝ → ℝ := fun t ↦ (1 + Real.exp t) / 2
  let u_comp : ℝ → ℝ := fun _ ↦ 1 / 2
  have hp_ge (t : ℝ) (ht : 0 ≤ t) : 2 * Real.exp (-2 * t) ≤ p t := by
    have hexp_le : Real.exp (-2 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    simp only [p]
    linarith
  have hmin_pt (t y : ℝ) (ht : 0 ≤ t) {u : ℝ} (hu : u ∈ Ω) :
      pontryaginHamiltonian f L t y (p t) 1 ≤ pontryaginHamiltonian f L t y (p t) u := by
    simp only [pontryaginHamiltonian_apply, Real.inner_apply, L, f]
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hcoeff : (1 + u) * Real.exp (-2 * t) ≤ p t := by
      have hmul : (1 + u) * Real.exp (-2 * t) ≤ 2 * Real.exp (-2 * t) :=
        mul_le_mul_of_nonneg_right (by linarith [hu.2]) (Real.exp_pos _).le
      exact hmul.trans (hp_ge t ht)
    have hprod : 0 ≤ (1 - u) * (p t - (1 + u) * Real.exp (-2 * t)) :=
      mul_nonneg h1u (sub_nonneg.mpr hcoeff)
    linarith
  have hadm_star : IsInfiniteHorizonProcess f L Ω 0 1 x_star u_star := by
    intro T _
    refine ⟨rfl, continuousOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_, ∅, fun t _ ↦ ?_⟩
    · simp only [f, x_star, u_star]; exact continuous_const.intervalIntegrable 0 T
    · simp only [L, x_star, u_star]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    · simpa [f, x_star, u_star] using hasDerivAt_const t (1 : ℝ)
  have hdp : ∀ t ≥ 0, HasDerivAt p (-Real.exp (-2 * t) - p t) t := fun t _ ↦ by
    have h1 := hasDerivAt_exp_const_mul (-2) t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [neg_one_mul] using hasDerivAt_exp_const_mul (-1) t
    convert h1.add h2 using 1
    simp only [p]; ring
  have hconv : ∀ t ≥ 0, ConvexOn ℝ univ (fun y ↦ minimizedHamiltonian f L Ω t y (p t)) := by
    intro t ht
    have hcongr : (fun y : ℝ ↦ minimizedHamiltonian f L Ω t y (p t)) =
        fun y : ℝ ↦ (Real.exp (-2 * t) + p t) * y + (Real.exp (-2 * t) - p t) := by
      ext y
      rw [eq_minimizedHamiltonian_of_isMinOn (u_star := (1 : ℝ))
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Ω) (fun u hu ↦ hmin_pt t y ht hu)]
      simp only [pontryaginHamiltonian_apply, Real.inner_apply, L, f]
      ring
    rw [hcongr]
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by
      calc
        (Real.exp (-2 * t) + p t) * (a * x + b * y) + (Real.exp (-2 * t) - p t)
          = (Real.exp (-2 * t) + p t) * (a * x + b * y) +
              (a + b) * (Real.exp (-2 * t) - p t) := by rw [hab, one_mul]
        _ = _ := by ring)
  have hp_zero : Tendsto p atTop (𝓝 0) := by
    have hadd := (tendsto_exp_neg_mul_zero (by norm_num : (0 : ℝ) < 2)).add
      (by simpa only [neg_one_mul] using tendsto_exp_neg_mul_zero zero_lt_one)
    simpa [p] using hadd
  have hpos_trans : ∀ x u : ℝ → ℝ, IsInfiniteHorizonProcess f L Ω 0 1 x u →
      ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun T ↦ p T * x T) atTop (𝓝 M) := by
    intro x u hadm
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * u t
    have hg_int (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable g volume 0 T := by
      obtain ⟨_, hx_cont, _, hf_int, _, _, _⟩ := hadm T hT
      have hu_int : IntervalIntegrable u volume 0 T := by
        have hsub := (hx_cont.intervalIntegrable_of_Icc hT).sub hf_int
        convert hsub using 1
        ext t; simp [f]
      have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (uIcc 0 T) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn
      exact hu_int.continuousOn_mul hexp_cont
    have hg_identity (T : ℝ) (hT : 0 ≤ T) :
        Real.exp (-T) * x T = 1 - ∫ t in (0 : ℝ)..T, g t := by
      obtain ⟨hx0, hx_cont, _, _, _, F, hdx⟩ := hadm T hT
      have hψ_cont : ContinuousOn (fun t ↦ Real.exp (-t) * x t) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul hx_cont
      have hψ_deriv : ∀ t ∈ Ioo (min 0 T) (max 0 T) \ (F : Set ℝ),
          HasDerivAt (fun s ↦ Real.exp (-s) * x s) (-g t) t := fun t ht ↦ by
        rw [min_eq_left hT, max_eq_right hT] at ht
        have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa only [neg_one_mul] using hasDerivAt_exp_const_mul (-1) t
        have hmul := hexp_d.mul (hdx t ht)
        convert hmul using 1
        simp only [f, g]; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hψ_cont
        hψ_deriv (hg_int T hT).neg
      rw [intervalIntegral.integral_neg, neg_zero, Real.exp_zero, hx0, mul_one] at hftc
      linarith
    have hg_le (T : ℝ) (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, g t ≤ 1 - Real.exp (-T) := by
      obtain ⟨_, _, hu_mem, _, _, _, _⟩ := hadm T hT
      have hexp_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 0 T :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T
      have hmono := intervalIntegral.integral_mono_on hT (hg_int T hT) hexp_int fun t ht ↦ by
        have hu1 : u t ≤ 1 := (hu_mem t ht).2
        have hg_le_exp : g t ≤ Real.exp (-t) * 1 :=
          mul_le_mul_of_nonneg_left hu1 (Real.exp_pos _).le
        simpa [g] using hg_le_exp
      have hexp_eq : ∫ t in (0 : ℝ)..T, Real.exp (-t) = 1 - Real.exp (-T) := by
        simpa [neg_one_mul, div_one] using intervalIntegral_exp_neg_mul (c := 1) one_ne_zero
      linarith
    have hg_Ioi : IntegrableOn g (Ioi 0) volume := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 : ℝ) 0 (fun T ↦ ?_)
        (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop) ?_
      · rcases le_or_gt T 0 with hT0 | hT0
        · simp [Ioc_eq_empty_of_le hT0]
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).mp (hg_int T hT0.le)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        obtain ⟨_, _, hu_mem, _, _, _, _⟩ := hadm T hT
        have hexp_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 0 T :=
          (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T
        have hnorm_le : ∫ t in (0 : ℝ)..T, ‖g t‖ ≤ ∫ t in (0 : ℝ)..T, Real.exp (-t) := by
          refine intervalIntegral.integral_mono_on hT (hg_int T hT).norm hexp_int fun t ht ↦ ?_
          have hu0 : 0 ≤ u t := (hu_mem t ht).1
          have hu1 : u t ≤ 1 := (hu_mem t ht).2
          have hg0 : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le hu0
          rw [Real.norm_of_nonneg hg0]
          simpa [g] using mul_le_mul_of_nonneg_left hu1 (Real.exp_pos _).le
        have hexp_eq : ∫ t in (0 : ℝ)..T, Real.exp (-t) = 1 - Real.exp (-T) := by
          simpa [neg_one_mul, div_one] using intervalIntegral_exp_neg_mul (c := 1) one_ne_zero
        have hexp_pos : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
        change (∫ t in (0 : ℝ)..T, ‖g t‖) ≤ 1
        linarith
    have hg_tend : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, g t) atTop
        (𝓝 (∫ t in Ioi 0, g t)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hg_Ioi tendsto_id
    have hg_Ioi_le : ∫ t in Ioi 0, g t ≤ 1 := by
      refine le_of_tendsto hg_tend ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hexp_pos : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
      linarith [hg_le T hT]
    refine ⟨1 - ∫ t in Ioi 0, g t, sub_nonneg.mpr hg_Ioi_le, ?_⟩
    have hprod_ev : (fun T ↦ p T * x T) =ᶠ[atTop]
        fun T ↦ (Real.exp (-T) + 1) * (1 - ∫ t in (0 : ℝ)..T, g t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hexp : Real.exp (-2 * T) = Real.exp (-T) * Real.exp (-T) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        p T * x T = (Real.exp (-T) * Real.exp (-T) + Real.exp (-T)) * x T := by
          simp only [p, hexp]
        _ = (Real.exp (-T) + 1) * (Real.exp (-T) * x T) := by ring
        _ = (Real.exp (-T) + 1) * (1 - ∫ t in (0 : ℝ)..T, g t) := by rw [hg_identity T hT]
    refine Tendsto.congr' hprod_ev.symm ?_
    have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-T)) atTop (𝓝 0) := by
      simpa [neg_one_mul] using tendsto_exp_neg_mul_zero zero_lt_one
    have hfac : Tendsto (fun T : ℝ ↦ Real.exp (-T) + 1) atTop (𝓝 (0 + 1)) :=
      hexp0.add tendsto_const_nhds
    simpa using hfac.mul (tendsto_const_nhds.sub hg_tend)
  have hJ_star :
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_star t) (u_star t)) atTop (𝓝 (1 : ℝ)) := by
    have heq (T : ℝ) : (∫ t in (0 : ℝ)..T, L t (x_star t) (u_star t)) = 1 - Real.exp (-2 * T) := by
      have hcongr : ∀ t : ℝ, L t (x_star t) (u_star t) = 2 * Real.exp (-2 * t) := fun t ↦ by
        simp only [L, x_star, u_star]; ring
      simp_rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral_exp_neg_mul two_ne_zero]
      ring
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub (tendsto_exp_neg_mul_zero (by norm_num : (0 : ℝ) < 2))
  have hadm_comp : IsInfiniteHorizonProcess f L Ω 0 1 x_comp u_comp := by
    intro T _
    refine ⟨by norm_num [x_comp], ?_, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, ∅,
      fun t _ ↦ ?_⟩
    · exact ((continuous_const.add Real.continuous_exp).div_const 2).continuousOn
    · simp only [f, x_comp, u_comp]
      exact (((continuous_const.add Real.continuous_exp).div_const 2).sub
        continuous_const).intervalIntegrable 0 T
    · simp only [L, x_comp, u_comp]
      exact ((((continuous_const.add Real.continuous_exp).div_const 2).add continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
    · have hdx := (((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t)).div_const 2)
      convert hdx using 1
      simp only [f, x_comp, u_comp]; ring
  have hJ_comp :
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, L t (x_comp t) (u_comp t)) atTop (𝓝 (7 / 8 : ℝ)) := by
    have heq (T : ℝ) : (∫ t in (0 : ℝ)..T, L t (x_comp t) (u_comp t)) =
        (3 / 8 : ℝ) * (1 - Real.exp (-2 * T)) + (1 / 2 : ℝ) * (1 - Real.exp (-T)) := by
      have hcongr : ∀ t : ℝ, L t (x_comp t) (u_comp t) =
          (3 / 4 : ℝ) * Real.exp (-2 * t) + (1 / 2 : ℝ) * Real.exp (-t) := fun t ↦ by
        simp only [L, x_comp, u_comp]
        have hexp : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [hexp]
      simp_rw [hcongr]
      have h1 : IntervalIntegrable (fun t ↦ (3 / 4 : ℝ) * Real.exp (-2 * t)) volume 0 T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 T
      have h2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * Real.exp (-t)) volume 0 T :=
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 T
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul two_ne_zero]
      have h1_eq : ∫ t in (0 : ℝ)..T, Real.exp (-t) = 1 - Real.exp (-T) := by
        simpa [neg_one_mul, div_one] using intervalIntegral_exp_neg_mul (c := 1) one_ne_zero
      rw [h1_eq]
      ring
    simp_rw [heq]
    have ht1 : Tendsto (fun T ↦ (3 / 8 : ℝ) * (1 - Real.exp (-2 * T))) atTop
        (𝓝 ((3 / 8 : ℝ) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_exp_neg_mul_zero (by norm_num)))
    have ht2 : Tendsto (fun T ↦ (1 / 2 : ℝ) * (1 - Real.exp (-T))) atTop
        (𝓝 ((1 / 2 : ℝ) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (by simpa [neg_one_mul] using tendsto_exp_neg_mul_zero zero_lt_one))
    convert ht1.add ht2 using 2
    norm_num
  exact ⟨hadm_star, hdp, fun t ht u hu ↦ hmin_pt t (x_star t) ht hu, hconv, hp_zero,
    hpos_trans, hJ_star, hadm_comp, hJ_comp, by norm_num⟩

end InfiniteHorizonArrow

/-! ### Tsur–Zemel steady-state characterization and integrating-factor complementarity -/

section TsurZemel

/-- The **Tsur–Zemel steady-state value function** `W_{r, G, R}(x) = G(x, R(x)) / r`. -/
noncomputable def tsurZemelValue (r : ℝ) (G : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  G x (R x) / r

/-- Definitional unfolding of `Dynamics.tsurZemelValue`. -/
lemma tsurZemelValue_def (r : ℝ) (G : ℝ → ℝ → ℝ) (R : ℝ → ℝ) :
    tsurZemelValue r G R = fun x ↦ G x (R x) / r :=
  rfl

/-- Pointwise evaluation of `Dynamics.tsurZemelValue`. -/
@[simp, grind =]
lemma tsurZemelValue_apply (r : ℝ) (G : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (x : ℝ) :
    tsurZemelValue r G R x = G x (R x) / r :=
  rfl

/-- The **Tsur–Zemel evolution function**
`L_{r, G, R, G_u, f_u}(x) = r * (G_u x / f_u x + deriv (tsurZemelValue r G R) x)`. -/
noncomputable def tsurZemelEvolution (r : ℝ) (G : ℝ → ℝ → ℝ) (R G_u f_u : ℝ → ℝ) (x : ℝ) : ℝ :=
  r * (G_u x / f_u x + deriv (tsurZemelValue r G R) x)

/-- Definitional unfolding of `Dynamics.tsurZemelEvolution`. -/
lemma tsurZemelEvolution_def (r : ℝ) (G : ℝ → ℝ → ℝ) (R G_u f_u : ℝ → ℝ) :
    tsurZemelEvolution r G R G_u f_u =
      fun x ↦ r * (G_u x / f_u x + deriv (tsurZemelValue r G R) x) :=
  rfl

/-- Pointwise evaluation of `Dynamics.tsurZemelEvolution`. -/
@[simp, grind =]
lemma tsurZemelEvolution_apply (r : ℝ) (G : ℝ → ℝ → ℝ) (R G_u f_u : ℝ → ℝ) (x : ℝ) :
    tsurZemelEvolution r G R G_u f_u x = r * (G_u x / f_u x + deriv (tsurZemelValue r G R) x) :=
  rfl

/-- **Tsur–Zemel evolution algebraic identity.** At an equilibrium state `x_s` where `r ≠ 0`,
`f_u x_s ≠ 0`, `f_x + f_u x_s * R' = 0`, and `tsurZemelValue r G R` has derivative
`(G_x + G_u x_s * R') / r`,
`tsurZemelEvolution r G R G_u f_u x_s = G_x + (r - f_x) * (G_u x_s / f_u x_s)`. -/
theorem tsurZemelEvolution_eq_add_mul_div
    {r : ℝ} {G : ℝ → ℝ → ℝ} {R G_u f_u : ℝ → ℝ} {x_s f_x G_x R' : ℝ}
    (hr : r ≠ 0) (hfu : f_u x_s ≠ 0) (hf_eq : f_x + f_u x_s * R' = 0)
    (hW : HasDerivAt (tsurZemelValue r G R) ((G_x + G_u x_s * R') / r) x_s) :
    tsurZemelEvolution r G R G_u f_u x_s = G_x + (r - f_x) * (G_u x_s / f_u x_s) := by
  have hR' : R' = -(f_x / f_u x_s) := by
    apply eq_of_sub_eq_zero
    field_simp [hfu]
    linarith
  rw [tsurZemelEvolution_apply, hW.deriv, hR']
  field_simp [hr, hfu]
  ring

/-- **Tsur–Zemel steady-state equivalence.** Under the hypotheses of
`tsurZemelEvolution_eq_add_mul_div`, if `m_s` solves `G_u x_s + m_s * f_u x_s = 0`, then the
discounted constant-control costate `λ(t) = m_s * exp (-r * t)` solves the adjoint ODE
`λ'(t) = -G_x * exp (-r * t) - λ(t) * f_x` for all `t ∈ ℝ` if and only if
`tsurZemelEvolution r G R G_u f_u x_s = 0`. -/
theorem tsurZemelEvolution_eq_zero_iff_discounted_extremal
    {r : ℝ} {G : ℝ → ℝ → ℝ} {R G_u f_u : ℝ → ℝ} {x_s f_x G_x R' m_s : ℝ}
    (hr : r ≠ 0) (hfu : f_u x_s ≠ 0) (hf_eq : f_x + f_u x_s * R' = 0)
    (hW : HasDerivAt (tsurZemelValue r G R) ((G_x + G_u x_s * R') / r) x_s)
    (hm_s : G_u x_s + m_s * f_u x_s = 0) :
    tsurZemelEvolution r G R G_u f_u x_s = 0 ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ m_s * Real.exp (-r * s))
        (-G_x * Real.exp (-r * t) - (m_s * Real.exp (-r * t)) * f_x) t := by
  have hevol := tsurZemelEvolution_eq_add_mul_div hr hfu hf_eq hW
  have hm_eq : m_s = -(G_u x_s / f_u x_s) := by
    apply eq_of_sub_eq_zero
    field_simp [hfu]
    linarith
  have hevol' : tsurZemelEvolution r G R G_u f_u x_s = G_x + m_s * f_x - r * m_s := by
    rw [hevol, hm_eq]; ring
  constructor
  · intro hzero t
    have hbal : -r * m_s = -G_x - m_s * f_x := by linarith
    have hd := (hasDerivAt_exp_const_mul (-r) t).const_mul m_s
    convert hd using 1
    calc
      -G_x * Real.exp (-r * t) - m_s * Real.exp (-r * t) * f_x
        = (-G_x - m_s * f_x) * Real.exp (-r * t) := by ring
      _ = (-r * m_s) * Real.exp (-r * t) := by rw [hbal]
      _ = m_s * (-r * Real.exp (-r * t)) := by ring
  · intro hode
    have hd0 := hode 0
    have hd0_std : HasDerivAt (fun s ↦ m_s * Real.exp (-r * s)) (-r * m_s) 0 := by
      have hd := (hasDerivAt_exp_const_mul (-r) 0).const_mul m_s
      convert hd using 1
      simp only [mul_zero, Real.exp_zero]; ring
    have heq := hd0.unique hd0_std
    simp only [mul_zero, Real.exp_zero, mul_one] at heq
    linarith

end TsurZemel

section IntegratingFactorCoord

/-- The **integrating-factor coordinate functional**
`coordFunctional F_x F_u f_x f_u t = -(F_u t / f_u t) * exp (∫ 0..t, f_x)` plus
`∫ 0..t, F_x s * exp (∫ 0..s, f_x)`. -/
noncomputable def coordFunctional (F_x F_u f_x f_u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(F_u t / f_u t) * Real.exp (∫ s in (0 : ℝ)..t, f_x s) +
    ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z)

/-- Definitional unfolding of `Dynamics.coordFunctional`. -/
lemma coordFunctional_def (F_x F_u f_x f_u : ℝ → ℝ) :
    coordFunctional F_x F_u f_x f_u = fun t ↦
      -(F_u t / f_u t) * Real.exp (∫ s in (0 : ℝ)..t, f_x s) +
        ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z) :=
  rfl

/-- Pointwise evaluation of `Dynamics.coordFunctional`. -/
@[simp, grind =]
lemma coordFunctional_apply (F_x F_u f_x f_u : ℝ → ℝ) (t : ℝ) :
    coordFunctional F_x F_u f_x f_u t =
      -(F_u t / f_u t) * Real.exp (∫ s in (0 : ℝ)..t, f_x s) +
        ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z) :=
  rfl

/-- **Integrating-factor adjoint identity.** If `lam` is continuous on `[0, T]` and solves the
linear adjoint ODE `lam'(s) = -F_x s - lam s * f_x s` on `(0, T) \ F` for finite `F`, with `F_x`
and `f_x` continuous on `[0, T]`, then for all `t ∈ [0, T]`,
`lam t * exp (∫ 0..t, f_x) = lam 0 - ∫ 0..t, F_x s * exp (∫ 0..s, f_x)`. -/
theorem integratingFactor_adjoint_identity
    {F_x f_x lam : ℝ → ℝ} {T : ℝ} {F : Finset ℝ} (hT : 0 ≤ T)
    (hFx_cont : ContinuousOn F_x (Icc 0 T)) (hfx_cont : ContinuousOn f_x (Icc 0 T))
    (hlam_cont : ContinuousOn lam (Icc 0 T))
    (hlam_deriv : ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt lam (-F_x t - lam t * f_x t) t) :
    ∀ t ∈ Icc 0 T,
      lam t * Real.exp (∫ s in (0 : ℝ)..t, f_x s) =
        lam 0 - ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z) := by
  let A : ℝ → ℝ := fun s ↦ ∫ z in (0 : ℝ)..s, f_x z
  have hfx_int : IntervalIntegrable f_x volume 0 T := hfx_cont.intervalIntegrable_of_Icc hT
  have hA_cont : ContinuousOn A (Icc 0 T) := by
    have hA_u : ContinuousOn A (uIcc 0 T) :=
      intervalIntegral.continuousOn_primitive_interval' hfx_int left_mem_uIcc
    rwa [uIcc_of_le hT] at hA_u
  have hprod_cont : ContinuousOn (fun s ↦ lam s * Real.exp (A s)) (Icc 0 T) :=
    hlam_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hint_full :
      IntervalIntegrable (fun s ↦ F_x s * Real.exp (A s)) volume 0 T :=
    (hFx_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)).intervalIntegrable_of_Icc hT
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans htT⟩
  have hprod_cont_t : ContinuousOn (fun s ↦ lam s * Real.exp (A s)) (uIcc 0 t) := by
    rw [uIcc_of_le ht0]; exact hprod_cont.mono hsub
  have huIcc_sub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht0, uIcc_of_le hT]; exact hsub
  have hint_t : IntervalIntegrable (fun s ↦ -(F_x s * Real.exp (A s))) volume 0 t :=
    (hint_full.mono_set huIcc_sub).neg
  have hderiv_t : ∀ s ∈ Ioo (min 0 t) (max 0 t) \ (F : Set ℝ),
      HasDerivAt (fun z ↦ lam z * Real.exp (A z)) (-(F_x s * Real.exp (A s))) s := by
    intro s hs
    rw [min_eq_left ht0, max_eq_right ht0] at hs
    have hsT : s ∈ Ioo 0 T \ (F : Set ℝ) := ⟨⟨hs.1.1, hs.1.2.trans_le htT⟩, hs.2⟩
    have huIcc_s : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hsT.1.1.le, uIcc_of_le hT]
      exact fun z hz ↦ ⟨hz.1, hz.2.trans hsT.1.2.le⟩
    have hfx_s_int : IntervalIntegrable f_x volume 0 s := hfx_int.mono_set huIcc_s
    have hfx_sm : StronglyMeasurableAtFilter f_x (𝓝 s) := by
      rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hsT.1.1 hsT.1.2)]
      exact hfx_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    have hfx_ca : ContinuousAt f_x s :=
      hfx_cont.continuousAt (Icc_mem_nhds hsT.1.1 hsT.1.2)
    have hA_d : HasDerivAt A (f_x s) s :=
      intervalIntegral.integral_hasDerivAt_right hfx_s_int hfx_sm hfx_ca
    have hexp_d : HasDerivAt (fun z ↦ Real.exp (A z)) (Real.exp (A s) * f_x s) s := hA_d.exp
    have hmul := (hlam_deriv s hsT).mul hexp_d
    convert hmul using 1
    ring
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hprod_cont_t hderiv_t hint_t
  rw [intervalIntegral.integral_neg] at hftc
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, Real.exp_zero, mul_one] at hftc
  linarith

/-- **Coordinate functional complementarity under negative control derivative `f_u t < 0`.** -/
theorem coordFunctional_complementarity_of_neg_f_u
    {F_x F_u f_x f_u lam u : ℝ → ℝ} {t K : ℝ}
    (hid : lam t * Real.exp (∫ s in (0 : ℝ)..t, f_x s) =
      K - ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z))
    (hfu_neg : f_u t < 0)
    (hKT : 0 ≤ F_u t + lam t * f_u t)
    (hKT_pos : 0 < u t → F_u t + lam t * f_u t = 0) :
    (0 < u t → coordFunctional F_x F_u f_x f_u t = K) ∧
      (u t = 0 → K ≤ coordFunctional F_x F_u f_x f_u t) := by
  let E : ℝ := Real.exp (∫ s in (0 : ℝ)..t, f_x s)
  have hE_pos : 0 < E := Real.exp_pos _
  have hK : K = lam t * E + ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z) := by
    dsimp [E]; linarith [hid]
  constructor
  · intro hu_pos
    have hstat : F_u t + lam t * f_u t = 0 := hKT_pos hu_pos
    have hdiv : -(F_u t / f_u t) = lam t := by
      apply eq_of_sub_eq_zero
      field_simp [hfu_neg.ne]
      linarith
    rw [coordFunctional_apply, hdiv]
    exact hK.symm
  · intro _
    have hdiv : lam t ≤ -(F_u t / f_u t) := by
      rw [le_neg, div_le_iff_of_neg hfu_neg]
      linarith
    have hmul : lam t * E ≤ -(F_u t / f_u t) * E :=
      mul_le_mul_of_nonneg_right hdiv hE_pos.le
    rw [coordFunctional_apply, hK]
    dsimp [E] at hmul
    linarith

/-- **Positivity of the limit of the improper integral of a continuous nonnegative function that
is strictly positive at some point.** -/
theorem lam_zero_pos_of_integral_identity
    {g : ℝ → ℝ} {t₀ K : ℝ} (ht₀ : 0 ≤ t₀)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg_pos : 0 < g t₀)
    (hlim : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 K)) :
    0 < K := by
  let b : ℝ := t₀ + 1
  have hb0 : 0 < b := by linarith
  have hsub : Icc 0 b ⊆ Ici 0 := fun s hs ↦ hs.1
  have hpos_int : 0 < ∫ s in (0 : ℝ)..b, g s :=
    intervalIntegral.integral_pos hb0 (hg_cont.mono hsub) (fun s hs ↦ hg_nonneg s hs.1.le)
      ⟨t₀, ⟨ht₀, by linarith⟩, hg_pos⟩
  have hmono : ∀ t ≥ b, ∫ s in (0 : ℝ)..b, g s ≤ ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    have hint_0b : IntervalIntegrable g volume 0 b :=
      (hg_cont.mono hsub).intervalIntegrable_of_Icc hb0.le
    have hsub_bt : Icc b t ⊆ Ici 0 := fun s hs ↦ hb0.le.trans hs.1
    have hint_bt : IntervalIntegrable g volume b t :=
      (hg_cont.mono hsub_bt).intervalIntegrable_of_Icc ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_0b hint_bt
    have hbt_nonneg : 0 ≤ ∫ s in b..t, g s :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ hg_nonneg s (hb0.le.trans hs.1)
    linarith
  have hle_K : ∫ s in (0 : ℝ)..b, g s ≤ K := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    exact hmono t ht
  exact hpos_int.trans_le hle_K

/-- **Strict positivity of `lam 0`** when the integrating-factor identity holds on `[0, ∞)`,
`F_x` is continuous, nonnegative, and strictly positive at some `t₀ ≥ 0`, `f_x` is continuous
on `[0, ∞)`, and `lam t * exp (∫ 0..t, f_x) → 0`. -/
theorem lam_zero_pos_of_tendsto_zero
    {F_x f_x lam : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hFx_cont : ContinuousOn F_x (Ici 0)) (hfx_cont : ContinuousOn f_x (Ici 0))
    (hFx_nonneg : ∀ t ≥ 0, 0 ≤ F_x t) (hFx_pos : 0 < F_x t₀)
    (hid : ∀ t ≥ 0,
      lam t * Real.exp (∫ s in (0 : ℝ)..t, f_x s) =
        lam 0 - ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z))
    (htend : Tendsto (fun t ↦ lam t * Real.exp (∫ s in (0 : ℝ)..t, f_x s)) atTop (𝓝 0)) :
    0 < lam 0 := by
  let A : ℝ → ℝ := fun s ↦ ∫ z in (0 : ℝ)..s, f_x z
  let g : ℝ → ℝ := fun s ↦ F_x s * Real.exp (A s)
  have hA_cont : ContinuousOn A (Ici 0) := fun T hT ↦ by
    have hT0 : 0 ≤ T := hT
    let b : ℝ := T + 1
    have hb0 : 0 ≤ b := by linarith
    have hsub_0b : Icc 0 b ⊆ Ici 0 := fun s hs ↦ hs.1
    have hfx_int : IntervalIntegrable f_x volume 0 b :=
      (hfx_cont.mono hsub_0b).intervalIntegrable_of_Icc hb0
    have hA_b : ContinuousOn A (Icc 0 b) := by
      have hA_u : ContinuousOn A (uIcc 0 b) :=
        intervalIntegral.continuousOn_primitive_interval' hfx_int left_mem_uIcc
      rwa [uIcc_of_le hb0] at hA_u
    have hnhds : Icc 0 b ∈ 𝓝[Ici 0] T :=
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, lt_add_one T, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩
    exact (hA_b T ⟨hT0, (lt_add_one T).le⟩).mono_left (nhdsWithin_le_iff.mpr hnhds)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hFx_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 (lam 0)) := by
    have hev : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) =ᶠ[atTop]
        fun t ↦ lam 0 - lam t * Real.exp (A t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      linarith [hid t ht]
    refine Tendsto.congr' hev.symm ?_
    simpa using tendsto_const_nhds.sub htend
  exact lam_zero_pos_of_integral_identity ht₀ hg_cont
    (fun t ht ↦ mul_nonneg (hFx_nonneg t ht) (Real.exp_pos _).le)
    (mul_pos hFx_pos (Real.exp_pos _)) hlim_int

end IntegratingFactorCoord

end Dynamics
