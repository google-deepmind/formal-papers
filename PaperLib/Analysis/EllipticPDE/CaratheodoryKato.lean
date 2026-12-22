module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Carathéodory `p`-Elliptic Operators, Local `W^{1,p}` Calculus, and Generalized Kato Inequality

Domain-agnostic theory under standard Lean axioms for quasilinear divergence-form elliptic
inequalities driven by Carathéodory $p$-elliptic operators
$A : \Omega \times \mathbb{R}^N \to \mathbb{R}^N$ ($1 < p < \infty$):

1. **Carathéodory $p$-elliptic operators**: `IsCaratheodoryPElliptic` requiring $1 < p$,
   $C_1, C_2 > 0$, measurable sections $x \mapsto A(x, \xi)$, and a.e. continuity, coercivity
   $C_1 \|\xi\|^p \le \langle \xi, A(x, \xi) \rangle$, and growth
   $\|A(x, \xi)\| \le C_2 \|\xi\|^{p - 1}$, together with domain restriction, sign-symmetry duality,
   vanishing at $\xi = 0$, superposition measurability, the $p$-Laplacian witness, and the negative
   $-I$ witness.
2. **Local $W^{1,p}_{\mathrm{loc}}(\Omega)$ calculus and Hölder testing**: `IsLocW1pOn` with
   domain restriction, a.e. congruence, extraction of `TauCeti.W1p` on relatively compact
   subdomains, negation, constant shift, positive part truncation, $C^1(\Omega)$ inclusion, Hölder
   integrability of $\langle A(x, \nabla u), g \rangle$, nonnegative bounded test-function
   approximation `exists_nonneg_testFunction_tendsto_w1p`, and
   $C_c^1(\Omega) \times C^1(\mathbb{R})$ testing lemmas `caratheodory_supersol_test_cut_comp`
   and `caratheodory_subsol_test_cut_comp`.
3. **Weak divergence subsolutions and supersolutions**: `IsCaratheodoryDivSubsol`
   ($\mathrm{div}\, A(x, \nabla v) \ge a$) and `IsCaratheodoryEllipticSupersol`
   ($-\mathrm{div}\, A(x, \nabla u) \ge a$), their duality under
   $(A, u) \mapsto (-A(\cdot, -\cdot), -u)$, and non-vacuity/negative witnesses.
4. **Generalized Kato inequality and constant-level truncation**: `caratheodory_generalized_kato`
   showing $v_+ = \max(v, 0)$ satisfies
   $\mathrm{div}\, A(x, \nabla v_+) \ge \mathbf{1}_{\{v > 0\}} a$, and
   `caratheodory_supersol_min_const` showing $\min(u, \varepsilon)$ satisfies
   $-\mathrm{div}\, A(x, \nabla(\min(u, \varepsilon))) \ge \mathbf{1}_{\{u < \varepsilon\}} a$.

## Main declarations

* `EllipticPDE.IsCaratheodoryPElliptic`, `EllipticPDE.IsCaratheodoryPElliptic.mono`,
  `EllipticPDE.IsCaratheodoryPElliptic.neg_symm`, `EllipticPDE.IsCaratheodoryPElliptic.ae_zero`,
  `EllipticPDE.IsCaratheodoryPElliptic.aestronglyMeasurable_comp`,
  `EllipticPDE.isCaratheodoryPElliptic_pLaplace`,
  `EllipticPDE.not_isCaratheodoryPElliptic_neg_id`
* `EllipticPDE.IsLocW1pOn`, `EllipticPDE.IsLocW1pOn.mono`, `EllipticPDE.IsLocW1pOn.congr_ae`,
  `EllipticPDE.IsLocW1pOn.exists_w1p`, `EllipticPDE.IsLocW1pOn.neg`,
  `EllipticPDE.IsLocW1pOn.sub_const`, `EllipticPDE.IsLocW1pOn.posPart`,
  `EllipticPDE.IsLocW1pOn.of_contDiffOn`
* `EllipticPDE.memLp_caratheodory_comp`, `EllipticPDE.integrableOn_inner_caratheodory_of_memLp`,
  `EllipticPDE.exists_nonneg_testFunction_tendsto_w1p`,
  `EllipticPDE.caratheodory_supersol_test_cut_comp`,
  `EllipticPDE.caratheodory_subsol_test_cut_comp`
* `EllipticPDE.IsCaratheodoryDivSubsol`, `EllipticPDE.IsCaratheodoryEllipticSupersol`,
  `EllipticPDE.isCaratheodoryEllipticSupersol_iff_divSubsol_neg`,
  `EllipticPDE.IsCaratheodoryEllipticSupersol.sub_const_supersol`,
  `EllipticPDE.exists_isCaratheodoryEllipticSupersol_and_not`
* `EllipticPDE.caratheodory_generalized_kato`, `EllipticPDE.caratheodory_supersol_min_const`

## References

* A. A. Kon'kov, A. E. Shishkov, *On global solutions of quasilinear second-order elliptic
  inequalities*, arXiv:2401.07095 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace Topology

namespace EllipticPDE

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Carathéodory `p`-elliptic vector fields -/

section CaratheodoryPElliptic

/-- A vector field `A : ℝ^[N] → ℝ^[N] → ℝ^[N]` is Carathéodory `p`-elliptic on `Ω` with
constants `C₁, C₂ > 0` (`1 < p`) if `x ↦ A x ξ` is a.e. strongly measurable on `Ω` for each `ξ`,
and for a.e. `x ∈ Ω`, `ξ ↦ A x ξ` is continuous with coercivity `C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x ξ⟫_ℝ`
and growth `‖A x ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1)`. -/
def IsCaratheodoryPElliptic {N : ℕ} (Ω : Set ℝ^[N]) (A : ℝ^[N] → ℝ^[N] → ℝ^[N])
    (p C₁ C₂ : ℝ) : Prop :=
  1 < p ∧ 0 < C₁ ∧ 0 < C₂ ∧
    (∀ ξ, AEStronglyMeasurable (fun x ↦ A x ξ) (volume.restrict Ω)) ∧
    (∀ᵐ x ∂(volume.restrict Ω), Continuous (A x) ∧
      ∀ ξ, C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x ξ⟫_ℝ ∧ ‖A x ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1))

/-- Definitional equality for `IsCaratheodoryPElliptic`. -/
theorem isCaratheodoryPElliptic_def {N : ℕ} (Ω : Set ℝ^[N]) (A : ℝ^[N] → ℝ^[N] → ℝ^[N])
    (p C₁ C₂ : ℝ) :
    IsCaratheodoryPElliptic Ω A p C₁ C₂ =
      (1 < p ∧ 0 < C₁ ∧ 0 < C₂ ∧
        (∀ ξ, AEStronglyMeasurable (fun x ↦ A x ξ) (volume.restrict Ω)) ∧
        (∀ᵐ x ∂(volume.restrict Ω), Continuous (A x) ∧
          ∀ ξ, C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x ξ⟫_ℝ ∧ ‖A x ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1))) := by rfl

/-- Characterization of `IsCaratheodoryPElliptic`. -/
@[simp, grind =]
theorem isCaratheodoryPElliptic_iff {N : ℕ} {Ω : Set ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    {p C₁ C₂ : ℝ} :
    IsCaratheodoryPElliptic Ω A p C₁ C₂ ↔
      1 < p ∧ 0 < C₁ ∧ 0 < C₂ ∧
        (∀ ξ, AEStronglyMeasurable (fun x ↦ A x ξ) (volume.restrict Ω)) ∧
        (∀ᵐ x ∂(volume.restrict Ω), Continuous (A x) ∧
          ∀ ξ, C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x ξ⟫_ℝ ∧ ‖A x ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1)) := by rfl

/-- Carathéodory `p`-ellipticity restricts to any subset `Ω' ⊆ Ω`. -/
theorem IsCaratheodoryPElliptic.mono {N : ℕ} {Ω Ω' : Set ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (h : IsCaratheodoryPElliptic Ω A p C₁ C₂) (hΩ : Ω' ⊆ Ω) :
    IsCaratheodoryPElliptic Ω' A p C₁ C₂ :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun ξ ↦ (h.2.2.2.1 ξ).mono_measure (Measure.restrict_mono hΩ le_rfl),
    ae_mono (Measure.restrict_mono hΩ le_rfl) h.2.2.2.2⟩

/-- Sign-conjugation `fun x ξ ↦ -A x (-ξ)` preserves Carathéodory `p`-ellipticity with the
same exponent and structural constants. -/
theorem IsCaratheodoryPElliptic.neg_symm {N : ℕ} {Ω : Set ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (h : IsCaratheodoryPElliptic Ω A p C₁ C₂) :
    IsCaratheodoryPElliptic Ω (fun x ξ ↦ -A x (-ξ)) p C₁ C₂ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun ξ ↦ (h.2.2.2.1 (-ξ)).neg, ?_⟩
  filter_upwards [h.2.2.2.2] with x ⟨hcont, hbd⟩
  refine ⟨(hcont.comp continuous_neg).neg, fun ξ ↦ ?_⟩
  obtain ⟨hcoer, hgrow⟩ := hbd (-ξ)
  rw [norm_neg] at hcoer hgrow
  exact ⟨by simpa only [inner_neg_right, inner_neg_left, neg_neg] using hcoer,
    by simpa only [norm_neg] using hgrow⟩

/-- A Carathéodory `p`-elliptic vector field vanishes at `ξ = 0` almost everywhere on `Ω`. -/
theorem IsCaratheodoryPElliptic.ae_zero {N : ℕ} {Ω : Set ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (h : IsCaratheodoryPElliptic Ω A p C₁ C₂) :
    ∀ᵐ x ∂(volume.restrict Ω), A x 0 = 0 := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr h.1).ne'
  filter_upwards [h.2.2.2.2] with x ⟨_, hbd⟩
  have hle := (hbd 0).2
  rw [norm_zero, Real.zero_rpow hp1, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

/-- Superposition measurability: if `g : ℝ^[N] → ℝ^[N]` is a.e. strongly measurable on `Ω`,
then `x ↦ A x (g x)` is a.e. strongly measurable on `Ω`. -/
theorem IsCaratheodoryPElliptic.aestronglyMeasurable_comp {N : ℕ} {Ω : Set ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (h : IsCaratheodoryPElliptic Ω A p C₁ C₂) {g : ℝ^[N] → ℝ^[N]}
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x ↦ A x (g x)) (volume.restrict Ω) :=
  hg.apply_of_forall_of_continuousAt h.2.2.2.1 (h.2.2.2.2.mono fun _ hx ↦ hx.1.continuousAt)

/-- The canonical `p`-Laplace vector field `ξ ↦ ‖ξ‖ ^ (p - 2) • ξ` is Carathéodory
`p`-elliptic on any set `Ω ⊆ ℝ^[N]` with constants `C₁ = 1`, `C₂ = 1` whenever `1 < p`. -/
theorem isCaratheodoryPElliptic_pLaplace {N : ℕ} (Ω : Set ℝ^[N]) {p : ℝ} (hp : 1 < p) :
    IsCaratheodoryPElliptic Ω (fun _ ξ : ℝ^[N] ↦ ‖ξ‖ ^ (p - 2) • ξ) p 1 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnorm (ξ : ℝ^[N]) : ‖‖ξ‖ ^ (p - 2) • ξ‖ = ‖ξ‖ ^ (p - 1) := by
    rcases eq_or_ne ξ 0 with rfl | hξ; · simp [Real.zero_rpow hp1.ne']
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_add_one (norm_pos_iff.mpr hξ).ne', show p - 2 + 1 = p - 1 by ring]
  refine ⟨hp, zero_lt_one, zero_lt_one, fun _ ↦ aestronglyMeasurable_const,
    Eventually.of_forall fun _ ↦ ⟨continuous_iff_continuousAt.mpr fun ξ ↦ ?_,
      fun ξ ↦ ⟨?_, by simpa using (hnorm ξ).le⟩⟩⟩
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · dsimp only; rw [ContinuousAt, norm_zero, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
      simpa [hnorm, Real.zero_rpow hp1.ne'] using
        (continuous_norm.continuousAt.rpow_const (.inr hp1.le) : ContinuousAt _ (0 : ℝ^[N])).tendsto
    exact (continuous_norm.continuousAt.rpow_const (.inl (by simp [hξ]))).smul continuousAt_id
  · rcases eq_or_ne ξ 0 with rfl | hξ; · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
    rw [one_mul, real_inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖ξ‖ 2,
      ← Real.rpow_add (norm_pos_iff.mpr hξ), show p - 2 + (2 : ℕ) = p by push_cast; ring]

/-- Negative witness: for `1 ≤ N`, the negated identity `fun _ ξ ↦ -ξ` is not Carathéodory
`p`-elliptic on `ℝ^[N]` for any `p, C₁, C₂`. -/
theorem not_isCaratheodoryPElliptic_neg_id {N : ℕ} (hN : 1 ≤ N) (p C₁ C₂ : ℝ) :
    ¬ IsCaratheodoryPElliptic (univ : Set ℝ^[N]) (fun _ ξ : ℝ^[N] ↦ -ξ) p C₁ C₂ := by
  intro h
  obtain ⟨_, _, hbd⟩ := h.2.2.2.2.exists
  let e : ℝ^[N] := EuclideanSpace.single ⟨0, hN⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hcoer := (hbd e).1
  rw [inner_neg_right, real_inner_self_eq_norm_sq, he, one_pow, Real.one_rpow, mul_one] at hcoer
  linarith [h.2.1]

end CaratheodoryPElliptic

/-! ### 2. Local `W^{1,p}` spaces, Hölder integrability, and test-function approximation -/

section LocW1pAndTesting

/-- A function `u : ℝ^[N] → ℝ` belongs to `W^{1,p}_{\mathrm{loc}}(Ω)` with weak gradient
`grad_u` if `u` has weak Fréchet derivative `innerSL ℝ ∘ grad_u` on `Ω` and both `u` and
`grad_u` lie in `L^p(V)` for every relatively compact open subdomain `V` with
`closure V ⊆ Ω`. -/
def IsLocW1pOn {N : ℕ} (p : ℝ) (Ω : Opens ℝ^[N]) (u : ℝ^[N] → ℝ)
    (grad_u : ℝ^[N] → ℝ^[N]) : Prop :=
  HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (grad_u x)) ∧
    ∀ V : Opens ℝ^[N], IsCompact (closure (V : Set ℝ^[N])) → closure (V : Set ℝ^[N]) ⊆ Ω →
      MemLp u (ENNReal.ofReal p) (volume.restrict V) ∧
      MemLp grad_u (ENNReal.ofReal p) (volume.restrict V)

/-- Definitional equality for `IsLocW1pOn`. -/
theorem isLocW1pOn_def {N : ℕ} (p : ℝ) (Ω : Opens ℝ^[N]) (u : ℝ^[N] → ℝ)
    (grad_u : ℝ^[N] → ℝ^[N]) :
    IsLocW1pOn p Ω u grad_u =
      (HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (grad_u x)) ∧
        ∀ V : Opens ℝ^[N], IsCompact (closure (V : Set ℝ^[N])) →
          closure (V : Set ℝ^[N]) ⊆ Ω →
          MemLp u (ENNReal.ofReal p) (volume.restrict V) ∧
          MemLp grad_u (ENNReal.ofReal p) (volume.restrict V)) := by rfl

/-- Characterization of `IsLocW1pOn`. -/
@[simp, grind =]
theorem isLocW1pOn_iff {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]} {u : ℝ^[N] → ℝ}
    {grad_u : ℝ^[N] → ℝ^[N]} :
    IsLocW1pOn p Ω u grad_u ↔
      HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (grad_u x)) ∧
        ∀ V : Opens ℝ^[N], IsCompact (closure (V : Set ℝ^[N])) →
          closure (V : Set ℝ^[N]) ⊆ Ω →
          MemLp u (ENNReal.ofReal p) (volume.restrict V) ∧
          MemLp grad_u (ENNReal.ofReal p) (volume.restrict V) := by rfl

/-- Local `W^{1,p}` membership restricts to smaller open subsets `Ω' ≤ Ω`. -/
theorem IsLocW1pOn.mono {N : ℕ} {p : ℝ} {Ω Ω' : Opens ℝ^[N]} {u : ℝ^[N] → ℝ}
    {grad_u : ℝ^[N] → ℝ^[N]} (h : IsLocW1pOn p Ω u grad_u) (hΩ : Ω' ≤ Ω) :
    IsLocW1pOn p Ω' u grad_u :=
  ⟨h.1.mono hΩ, fun V hVc hVO ↦ h.2 V hVc (hVO.trans hΩ)⟩

/-- Almost-everywhere congruence of `IsLocW1pOn` in `(u, grad_u)` on `Ω`. -/
theorem IsLocW1pOn.congr_ae {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]} {u₁ u₂ : ℝ^[N] → ℝ}
    {g₁ g₂ : ℝ^[N] → ℝ^[N]} (h : IsLocW1pOn p Ω u₁ g₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂) :
    IsLocW1pOn p Ω u₂ g₂ := by
  refine ⟨(h.1.congr_ae hu).congr_ae_deriv (hg.mono fun _ hx ↦ congrArg (innerSL ℝ) hx),
    fun V hVc hVO ↦ ?_⟩
  have hsub : (V : Set ℝ^[N]) ⊆ Ω := subset_closure.trans hVO
  have hmono : ae (volume.restrict (V : Set ℝ^[N])) ≤ ae (volume.restrict (Ω : Set ℝ^[N])) :=
    ae_mono (Measure.restrict_mono hsub le_rfl)
  exact ⟨(h.2 V hVc hVO).1.ae_eq (hu.filter_mono hmono),
    (h.2 V hVc hVO).2.ae_eq (hg.filter_mono hmono)⟩

/-- For `1 ≤ p`, restricting a `W^{1,p}_{\mathrm{loc}}(Ω)` function to any relatively compact
open subdomain `V` with `closure V ⊆ Ω` produces an element of `TauCeti.W1p`. -/
theorem IsLocW1pOn.exists_w1p {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]} {u : ℝ^[N] → ℝ}
    {grad_u : ℝ^[N] → ℝ^[N]} (h : IsLocW1pOn p Ω u grad_u) (hp : 1 ≤ p)
    {V : Opens ℝ^[N]} (hVc : IsCompact (closure (V : Set ℝ^[N])))
    (hVO : closure (V : Set ℝ^[N]) ⊆ Ω) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ∃ W : W1p volume V (ENNReal.ofReal p),
      W1p.value W =ᵐ[volume.restrict (V : Set ℝ^[N])] u ∧
      W1p.gradient W =ᵐ[volume.restrict (V : Set ℝ^[N])] grad_u := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hVΩ : V ≤ Ω := subset_closure.trans hVO
  obtain ⟨hu_lp, hg_lp⟩ := h.2 V hVc hVO
  let D : ℝ^[N] → ℝ^[N] →L[ℝ] ℝ := fun x ↦ innerSL ℝ (grad_u x)
  have hD_lp : MemLp D (ENNReal.ofReal p) (volume.restrict V) :=
    hg_lp.of_le ((innerSL ℝ (E := ℝ^[N])).continuous.comp_aestronglyMeasurable
      hg_lp.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp [D])
  obtain ⟨W, hWv, hWg⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_lp hD_lp (h.1.mono hVΩ)
  refine ⟨W, hWv, hWg.mono fun x hx ↦ ?_⟩
  rw [hx]
  apply (innerSL_inj (𝕜 := ℝ) (E := ℝ^[N])).mp
  ext y
  simp [D, InnerProductSpace.toDual_symm_apply]

/-- Negation preserves `IsLocW1pOn`. -/
theorem IsLocW1pOn.neg {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]} {u : ℝ^[N] → ℝ}
    {grad_u : ℝ^[N] → ℝ^[N]} (h : IsLocW1pOn p Ω u grad_u) :
    IsLocW1pOn p Ω (-u) (-grad_u) := by
  refine ⟨?_, fun V hVc hVO ↦ ⟨(h.2 V hVc hVO).1.neg, (h.2 V hVc hVO).2.neg⟩⟩
  simpa [Pi.neg_def, map_neg] using h.1.neg

/-- Subtracting a real constant preserves `IsLocW1pOn` and leaves the weak gradient unchanged. -/
theorem IsLocW1pOn.sub_const {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]} {u : ℝ^[N] → ℝ}
    {grad_u : ℝ^[N] → ℝ^[N]} (h : IsLocW1pOn p Ω u grad_u) (c : ℝ) :
    IsLocW1pOn p Ω (fun x ↦ u x - c) grad_u := by
  have hconst : HasWeakFDerivOn volume Ω (fun _ : ℝ^[N] ↦ c) 0 :=
    hasWeakFDerivOn_iff.mpr fun _ ↦ hasWeakLineDerivOn_const c
  refine ⟨?_, fun V hVc hVO ↦ ?_⟩
  · simpa only [Pi.sub_def, Pi.zero_apply, sub_zero] using h.1.sub hconst
  · have hfin : (volume.restrict (V : Set ℝ^[N])) univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hVc.measure_lt_top
    have : IsFiniteMeasure (volume.restrict (V : Set ℝ^[N])) := ⟨hfin⟩
    exact ⟨(h.2 V hVc hVO).1.sub (memLp_const c), (h.2 V hVc hVO).2⟩

/-- Positive-part truncation preserves `IsLocW1pOn` for `1 ≤ p`, with weak gradient
`{x ∈ Ω | 0 < u x}.indicator grad_u`. -/
theorem IsLocW1pOn.posPart {N : ℕ} {p : ℝ} {Ω : Opens ℝ^[N]} {u : ℝ^[N] → ℝ}
    {grad_u : ℝ^[N] → ℝ^[N]} (h : IsLocW1pOn p Ω u grad_u) (hp : 1 ≤ p) :
    IsLocW1pOn p Ω (fun x ↦ max (u x) 0) ({x ∈ (Ω : Set ℝ^[N]) | 0 < u x}.indicator grad_u) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let S : Set ℝ^[N] := {x ∈ (Ω : Set ℝ^[N]) | 0 < u x}
  have hV_loc : ∀ V : Opens ℝ^[N], IsCompact (closure (V : Set ℝ^[N])) →
      closure (V : Set ℝ^[N]) ⊆ Ω →
      HasWeakFDerivOn volume V (fun x ↦ max (u x) 0)
        (fun x ↦ innerSL ℝ (S.indicator grad_u x)) ∧
      MemLp (fun x ↦ max (u x) 0) (ENNReal.ofReal p) (volume.restrict V) ∧
      MemLp (S.indicator grad_u) (ENNReal.ofReal p) (volume.restrict V) := by
    intro V hVc hVO
    obtain ⟨W, hWv, hWg⟩ := h.exists_w1p hp hVc hVO
    let Wp := W1p.posPart (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞)) W
    have hv_ae : (fun x ↦ max (W1p.value W x) 0) =ᵐ[volume.restrict V] fun x ↦ max (u x) 0 :=
      hWv.mono fun x hx ↦ by dsimp only; rw [hx]
    have hg_ae : ({x | 0 < W1p.value W x}.indicator (W1p.gradient W : ℝ^[N] → ℝ^[N]))
        =ᵐ[volume.restrict V] (S.indicator grad_u) := by
      filter_upwards [hWv, hWg, ae_restrict_mem V.isOpen.measurableSet] with x hxv hxg hxV
      have hxΩ : x ∈ (Ω : Set ℝ^[N]) := hVO (subset_closure hxV)
      by_cases hpos : 0 < u x
      · have hposW : 0 < W1p.value W x := by rwa [hxv]
        rw [indicator_of_mem hposW, indicator_of_mem (s := S) ⟨hxΩ, hpos⟩, hxg]
      · have hposW : ¬ 0 < W1p.value W x := by rwa [hxv]
        rw [indicator_of_notMem hposW, indicator_of_notMem (s := S) fun hm ↦ hpos hm.2]
    have hweakV := ((W1p.hasWeakFDerivOn_posPart ENNReal.ofReal_ne_top W).congr_ae
      hv_ae).congr_ae_deriv (hg_ae.mono fun x hx ↦ congrArg (innerSL ℝ) hx)
    have hvp_lp : MemLp (fun x ↦ max (u x) 0) (ENNReal.ofReal p) (volume.restrict V) :=
      ((Lp.memLp (W1p.value Wp)).ae_eq (by
        filter_upwards [Lp.coeFn_posPart (W1p.value W), hv_ae] with x h1 h2
        rw [W1p.value_posPart, h1, ← h2])).mono_measure le_rfl
    have hgp_lp : MemLp (S.indicator grad_u) (ENNReal.ofReal p) (volume.restrict V) :=
      (Lp.memLp (W1p.gradient Wp)).ae_eq
        ((W1p.gradient_posPart_ae ENNReal.ofReal_ne_top W).trans hg_ae)
    exact ⟨hweakV, hvp_lp, hgp_lp⟩
  refine ⟨hasWeakFDerivOn_iff_forall_isCompact_closure.mpr fun V hVc hVO ↦ (hV_loc V hVc hVO).1,
    fun V hVc hVO ↦ (hV_loc V hVc hVO).2⟩

/-- Every `C¹` function on `Ω` belongs to `W^{1,p}_{\mathrm{loc}}(Ω)` (`1 ≤ p`) with weak
gradient `∇ u`. -/
theorem IsLocW1pOn.of_contDiffOn {N : ℕ} {p : ℝ} (hp : 1 ≤ p) {Ω : Opens ℝ^[N]}
    {u : ℝ^[N] → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    IsLocW1pOn p Ω u (∇ u) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  refine ⟨hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hu, fun V hVc hVO ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (closure V)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVc.measure_lt_top (μ := volume)⟩
  have hmem_of_cont : ∀ {F : Type} [NormedAddCommGroup F] {f : ℝ^[N] → F},
      ContinuousOn f (closure V) → MemLp f (ENNReal.ofReal p) (volume.restrict V) := by
    intro F _ f hf
    obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hf
    exact (MemLp.of_bound (hf.aestronglyMeasurable isClosed_closure.measurableSet) C
      ((ae_restrict_iff' isClosed_closure.measurableSet).mpr (ae_of_all _ hC))).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have hgrad_cont : ContinuousOn (∇ u) (closure V) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp_continuousOn
      ((hu.fderiv_of_isOpen Ω.isOpen (m := 0) le_rfl).continuousOn.mono hVO)
  exact ⟨hmem_of_cont (hu.continuousOn.mono hVO), hmem_of_cont hgrad_cont⟩

private lemma real_holderConjugate {p : ℝ} (hp : 1 < p) :
    Real.HolderConjugate (p / (p - 1)) p :=
  Real.holderConjugate_iff.mpr ⟨(one_lt_div (sub_pos.mpr hp)).mpr (by linarith), by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    field_simp [hp0.ne', hp1.ne']; ring⟩

private lemma holderConjugate_ofReal {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) := by
  have hrc := real_holderConjugate hp
  refine ⟨?_⟩
  rw [inv_one, ← ENNReal.ofReal_inv_of_pos hrc.pos, ← ENNReal.ofReal_inv_of_pos hrc.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hrc.pos.le) (inv_nonneg.mpr hrc.symm.pos.le),
    hrc.inv_add_inv_eq_one, ENNReal.ofReal_one]

/-- Under `IsCaratheodoryPElliptic V A p C₁ C₂`, if `grad_u ∈ L^p(V)`, then `x ↦ A x (grad_u x)`
belongs to `L^{p / (p - 1)}(V)`. -/
theorem memLp_caratheodory_comp {N : ℕ} {V : Set ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    {p C₁ C₂ : ℝ} (hA : IsCaratheodoryPElliptic V A p C₁ C₂) {grad_u : ℝ^[N] → ℝ^[N]}
    (hgrad : MemLp grad_u (ENNReal.ofReal p) (volume.restrict V)) :
    MemLp (fun x ↦ A x (grad_u x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict V) := by
  have hp0 : 0 < p := zero_lt_one.trans hA.1
  have hp1 : 0 < p - 1 := sub_pos.mpr hA.1
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hm := hA.aestronglyMeasurable_comp hgrad.aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero hq_ne0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hq0.le]
  have hgrad_fin : ∫⁻ x in V, ‖grad_u x‖ₑ ^ p ∂volume < ⊤ := by
    have hlt := hgrad.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hgrad.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hlt
    have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  have hpt : ∀ᵐ x ∂(volume.restrict V),
      ‖A x (grad_u x)‖ₑ ^ q ≤ ENNReal.ofReal C₂ ^ q * ‖grad_u x‖ₑ ^ p := by
    filter_upwards [hA.2.2.2.2] with x ⟨_, hbd⟩
    have hle : ‖A x (grad_u x)‖ₑ ≤ ENNReal.ofReal C₂ * ‖grad_u x‖ₑ ^ (p - 1) := by
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp1.le,
        ← ENNReal.ofReal_mul hA.2.2.1.le]
      exact ENNReal.ofReal_le_ofReal (hbd (grad_u x)).2
    calc ‖A x (grad_u x)‖ₑ ^ q
        ≤ (ENNReal.ofReal C₂ * ‖grad_u x‖ₑ ^ (p - 1)) ^ q := ENNReal.rpow_le_rpow hle hq0.le
      _ = ENNReal.ofReal C₂ ^ q * (‖grad_u x‖ₑ ^ (p - 1)) ^ q :=
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le
      _ = ENNReal.ofReal C₂ ^ q * ‖grad_u x‖ₑ ^ p := by
          rw [← ENNReal.rpow_mul, show (p - 1) * q = p by dsimp only [q]; field_simp [hp1.ne']]
  have hlint_le : ∫⁻ x in V, ‖A x (grad_u x)‖ₑ ^ q ∂volume ≤
      ENNReal.ofReal C₂ ^ q * ∫⁻ x in V, ‖grad_u x‖ₑ ^ p ∂volume := by
    calc ∫⁻ x in V, ‖A x (grad_u x)‖ₑ ^ q ∂volume
        ≤ ∫⁻ x in V, ENNReal.ofReal C₂ ^ q * ‖grad_u x‖ₑ ^ p ∂volume := lintegral_mono_ae hpt
      _ = ENNReal.ofReal C₂ ^ q * ∫⁻ x in V, ‖grad_u x‖ₑ ^ p ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le)
    (lt_of_le_of_lt hlint_le (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) hgrad_fin)).ne

/-- Hölder integrability of the Carathéodory flux pairing `⟪A x (grad_u x), g x⟫_ℝ` on `V`
when both `grad_u` and `g` lie in `L^p(V)`. -/
theorem integrableOn_inner_caratheodory_of_memLp {N : ℕ} {V : Set ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ} (hA : IsCaratheodoryPElliptic V A p C₁ C₂)
    {grad_u g : ℝ^[N] → ℝ^[N]}
    (hgrad : MemLp grad_u (ENNReal.ofReal p) (volume.restrict V))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict V)) :
    IntegrableOn (fun x ↦ ⟪A x (grad_u x), g x⟫_ℝ) V volume := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    holderConjugate_ofReal hA.1
  have hF := memLp_caratheodory_comp hA hgrad
  have hdual : MemLp (fun x ↦ innerSL ℝ (A x (grad_u x))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict V) :=
    hF.of_le ((innerSL ℝ (E := ℝ^[N])).continuous.comp_aestronglyMeasurable
      hF.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp)
  rw [IntegrableOn]
  simpa only [innerSL_apply_apply] using hdual.integrable_apply hg

private lemma memLp_gradient_testFunction {N : ℕ} {Ω V : Opens ℝ^[N]} (p : ℝ≥0∞)
    (φ : 𝓓(Ω, ℝ)) :
    MemLp (∇ (φ : ℝ^[N] → ℝ)) p (volume.restrict V) := by
  have hcd : ContDiff ℝ 1 (∇ (φ : ℝ^[N] → ℝ)) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.contDiff.comp
      ((φ.contDiff.of_le (by simp)).fderiv_right le_rfl)
  have hsupp : HasCompactSupport (∇ (φ : ℝ^[N] → ℝ)) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
  exact (hcd.continuous.memLp_of_hasCompactSupport (μ := volume) (p := p) hsupp).restrict V

private lemma memLp_top_of_restrict_eq_zero {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {V : Opens ℝ^[N]} {K : Set ℝ^[N]} (hKV : K ⊆ (V : Set ℝ^[N])) {p : ℝ≥0∞}
    {f : ℝ^[N] → F} (hfV : MemLp f p (volume.restrict V)) (hf0 : ∀ x ∉ K, f x = 0) :
    MemLp f p (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
  have heq : (V : Set ℝ^[N]).indicator f = f := by
    ext x; by_cases hx : x ∈ (V : Set ℝ^[N])
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf0 x fun h ↦ hx (hKV h)]
  rw [Opens.coe_top, Measure.restrict_univ, ← heq,
    memLp_indicator_iff_restrict V.isOpen.measurableSet.nullMeasurableSet]
  exact hfV

private lemma integrable_restrict_of_subset_eq_zero {N : ℕ} {V Ω : Opens ℝ^[N]}
    (hVΩ : (V : Set ℝ^[N]) ⊆ Ω) {f : ℝ^[N] → ℝ}
    (hfV : Integrable f (volume.restrict V)) (hf0 : ∀ x ∉ (V : Set ℝ^[N]), f x = 0) :
    Integrable f (volume.restrict Ω) := by
  have heq : f = (V : Set ℝ^[N]).indicator f := by
    ext x; by_cases hx : x ∈ (V : Set ℝ^[N])
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf0 x hx]
  rw [heq, integrable_indicator_iff V.isOpen.measurableSet, IntegrableOn,
    Measure.restrict_restrict V.isOpen.measurableSet, inter_eq_left.mpr hVΩ]
  exact hfV

private lemma setIntegral_restrict_eq_of_subset_eq_zero {N : ℕ} {V Ω : Opens ℝ^[N]}
    (hVΩ : (V : Set ℝ^[N]) ⊆ Ω) {f : ℝ^[N] → ℝ} (hf0 : ∀ x ∉ (V : Set ℝ^[N]), f x = 0) :
    ∫ x in (Ω : Set ℝ^[N]), f x ∂volume = ∫ x in (V : Set ℝ^[N]), f x ∂volume := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set ℝ^[N]))
      fun x hx ↦ hf0 x fun h ↦ hx (hVΩ h),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set ℝ^[N])) hf0]

private lemma tendsto_eLpNorm_sub_restrict_of_tendsto_Lp {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] {V : Opens ℝ^[N]} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {seq : ℕ → Lp F p (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]))}
    {lim : Lp F p (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]))}
    (htend : Tendsto seq atTop (𝓝 lim))
    {fSeq : ℕ → ℝ^[N] → F} {f : ℝ^[N] → F}
    (hseq_ae : ∀ k, (seq k : ℝ^[N] → F) =ᵐ[volume] fSeq k)
    (hlim_ae : (lim : ℝ^[N] → F) =ᵐ[volume] f) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ fSeq k x - f x) p (volume.restrict V)) atTop (𝓝 0) := by
  have hsub_tend : Tendsto (fun k ↦ eLpNorm (fun x ↦ seq k x - lim x) p volume) atTop (𝓝 0) := by
    have heq : (fun k ↦ eLpNorm (fun x ↦ seq k x - lim x) p volume) =
        fun k ↦ ‖seq k - lim‖ₑ := by
      ext k
      have hsub_ae : (fun x ↦ seq k x - lim x) =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])]
          ⇑(seq k - lim) :=
        (Lp.coeFn_sub (seq k) lim).symm.mono fun _ h ↦ h
      have h1 : eLpNorm (fun x ↦ seq k x - lim x) p
          (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) = ‖seq k - lim‖ₑ :=
        (eLpNorm_congr_ae hsub_ae).trans (MeasureTheory.Lp.eNorm_def (seq k - lim)).symm
      have h2 : eLpNorm (fun x ↦ seq k x - lim x) p volume =
          eLpNorm (fun x ↦ seq k x - lim x) p
            (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
        congr 1; rw [Opens.coe_top, Measure.restrict_univ]
      exact h2.trans h1
    rw [heq]
    simpa only [sub_self, eNorm_zero] using (htend.sub_const lim).eNorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub_tend
    (fun _ ↦ zero_le) fun k ↦ ?_
  have hmono : ae (volume.restrict (V : Set ℝ^[N])) ≤ ae volume :=
    ae_mono Measure.restrict_le_self
  have hcongr : eLpNorm (fun x ↦ fSeq k x - f x) p (volume.restrict V) =
      eLpNorm (fun x ↦ seq k x - lim x) p (volume.restrict V) :=
    eLpNorm_congr_ae ((hseq_ae k).filter_mono hmono |>.symm.sub (hlim_ae.filter_mono hmono).symm)
  rw [hcongr]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma tendsto_setIntegral_inner_of_tendsto_Lp {N : ℕ} {V : Set ℝ^[N]} {p : ℝ}
    (hp : 1 < p) {F : ℝ^[N] → ℝ^[N]}
    (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict V))
    {gSeq : ℕ → ℝ^[N] → ℝ^[N]} {g : ℝ^[N] → ℝ^[N]}
    (hgSeq : ∀ k, MemLp (gSeq k) (ENNReal.ofReal p) (volume.restrict V))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict V))
    (htend : Tendsto (fun k ↦ eLpNorm (fun x ↦ gSeq k x - g x) (ENNReal.ofReal p)
      (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in V, ⟪F x, gSeq k x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in V, ⟪F x, g x⟫_ℝ ∂volume)) := by
  have hrc := real_holderConjugate hp
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    holderConjugate_ofReal hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := hrc.pos
  have hdual : MemLp (fun x ↦ innerSL ℝ (F x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict V) :=
    hF.of_le ((innerSL ℝ (E := ℝ^[N])).continuous.comp_aestronglyMeasurable
      hF.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp)
  have hint_g : Integrable (fun x ↦ ⟪F x, g x⟫_ℝ) (volume.restrict V) := by
    simpa only [innerSL_apply_apply] using hdual.integrable_apply hg
  have hint_k : ∀ k, Integrable (fun x ↦ ⟪F x, gSeq k x⟫_ℝ) (volume.restrict V) := fun k ↦ by
    simpa only [innerSL_apply_apply] using hdual.integrable_apply (hgSeq k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC_ne : eLpNorm F (ENNReal.ofReal (p / (p - 1))) (volume.restrict V) ≠ ⊤ :=
    hF.eLpNorm_lt_top.ne
  have hprod : Tendsto (fun k ↦ eLpNorm F (ENNReal.ofReal (p / (p - 1))) (volume.restrict V) *
      eLpNorm (fun x ↦ gSeq k x - g x) (ENNReal.ofReal p) (volume.restrict V)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend (Or.inr hC_ne)
  obtain ⟨K₀, hK₀⟩ := (ENNReal.tendsto_atTop_zero.mp hprod) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint_k k) hint_g]
  have hsub : ∀ x, ⟪F x, gSeq k x⟫_ℝ - ⟪F x, g x⟫_ℝ = ⟪F x, gSeq k x - g x⟫_ℝ := fun x ↦ by
    rw [inner_sub_right]
  simp_rw [hsub]
  have hnorm_le : ‖∫ x in V, ⟪F x, gSeq k x - g x⟫_ℝ ∂volume‖ₑ ≤
      eLpNorm F (ENNReal.ofReal (p / (p - 1))) (volume.restrict V) *
        eLpNorm (fun x ↦ gSeq k x - g x) (ENNReal.ofReal p) (volume.restrict V) := by
    have hm1 : AEStronglyMeasurable (fun x ↦ ‖F x‖ₑ) (volume.restrict V) :=
      hF.aestronglyMeasurable.eNorm.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x ↦ ‖gSeq k x - g x‖ₑ) (volume.restrict V) :=
      ((hgSeq k).aestronglyMeasurable.sub hg.aestronglyMeasurable).eNorm.aestronglyMeasurable
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict V) hrc
      hm1.aemeasurable hm2.aemeasurable
    have hq_eq : eLpNorm F (ENNReal.ofReal (p / (p - 1))) (volume.restrict V) =
        (∫⁻ x in V, ‖F x‖ₑ ^ (p / (p - 1)) ∂volume) ^ (1 / (p / (p - 1))) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    have hp_eq : eLpNorm (fun x ↦ gSeq k x - g x) (ENNReal.ofReal p) (volume.restrict V) =
        (∫⁻ x in V, ‖gSeq k x - g x‖ₑ ^ p ∂volume) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x ↦ gSeq k x - g x)
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          ((hgSeq k).aestronglyMeasurable.sub hg.aestronglyMeasurable),
        ENNReal.toReal_ofReal hp0.le]
    rw [← hq_eq, ← hp_eq] at hhol
    calc ‖∫ x in V, ⟪F x, gSeq k x - g x⟫_ℝ ∂volume‖ₑ
        ≤ ∫⁻ x in V, ‖⟪F x, gSeq k x - g x⟫_ℝ‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x in V, ‖F x‖ₑ * ‖gSeq k x - g x‖ₑ ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
      _ ≤ _ := hhol
  have hle_real : |∫ x in V, ⟪F x, gSeq k x - g x⟫_ℝ ∂volume| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le, ofReal_norm]
    exact hnorm_le.trans (hK₀ k hk)
  linarith

private lemma ae_open_eq_zero_of_ae_zero {N : ℕ} {U : Set ℝ^[N]} (hU : IsOpen U)
    {φ : ℝ^[N] → ℝ} (hcont : Continuous φ) (hzero : ∀ᵐ x ∂volume, x ∈ U → φ x = 0)
    {x : ℝ^[N]} (hx : x ∈ U) : φ x = 0 := by
  by_contra hne
  have hopen : IsOpen {y : ℝ^[N] | y ∈ U ∧ φ y ≠ 0} :=
    hU.inter (isOpen_ne_fun hcont continuous_const)
  have hpos : 0 < volume {y : ℝ^[N] | y ∈ U ∧ φ y ≠ 0} := hopen.measure_pos volume ⟨x, hx, hne⟩
  have hnull : volume {y : ℝ^[N] | y ∈ U ∧ φ y ≠ 0} = 0 := by
    refine measure_mono_null (t := {y : ℝ^[N] | ¬ (y ∈ U → φ y = 0)})
      (fun y hy h ↦ hy.2 (h hy.1)) (ae_iff.mp hzero)
  exact hpos.ne' hnull

/-- Smooth nonnegative bounded test-function approximation of a nonnegative bounded compactly
supported whole-space Sobolev function `w ∈ W^{1,p}(ℝ^N)` (`1 ≤ p`), via `TauCeti.W1p.normedBumpL`:
each `φ k ∈ 𝓓(Ω, ℝ)` satisfies `0 ≤ φ k x ≤ M`, `tsupport (φ k) ⊆ Ω`, and `φ k → w` in
`W^{1,p}(ℝ^N)`. -/
theorem exists_nonneg_testFunction_tendsto_w1p {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {Ω : Opens ℝ^[N]} {K : Set ℝ^[N]} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℝ^[N]))
    {M : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : W1p volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p))
    (hw_nn : 0 ≤ᵐ[volume] W1p.value w)
    (hw_bdd : ∀ᵐ x ∂volume, W1p.value w x ≤ M)
    (hw_supp : ∀ᵐ x ∂volume, x ∉ K → W1p.value w x = 0) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ),
      (∀ k x, 0 ≤ φ k x ∧ φ k x ≤ M) ∧
      (∀ k, tsupport (φ k : ℝ^[N] → ℝ) ⊆ (Ω : Set ℝ^[N])) ∧
      Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p)
        ⟨φ k, (φ k).contDiff, (φ k).hasCompactSupport,
          (φ k).tsupport_subset.trans (subset_univ _)⟩) atTop (𝓝 w) := by
  have hp_ne_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨_, hx_nn, hx_le⟩ := (hw_nn.and hw_bdd).exists
  have hM0 : 0 ≤ M := hx_nn.trans hx_le
  rcases K.eq_empty_or_nonempty with rfl | _
  · have hw_val0 : W1p.value w = 0 := by
      apply Lp.ext
      filter_upwards [hw_supp.filter_mono (ae_mono Measure.restrict_le_self),
        Lp.coeFn_zero ℝ (ENNReal.ofReal p)
          (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]))] with x hx hz
      simpa [hz] using hx (notMem_empty x)
    have hw0 : w = 0 := W1p.ext_value (by
      simpa only [map_zero] using hw_val0)
    refine ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, hM0⟩, fun _ ↦ by simp, ?_⟩
    have heq : (fun k : ℕ ↦ W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p)
        ⟨((fun _ : ℕ ↦ (0 : 𝓓(Ω, ℝ))) k : ℝ^[N] → ℝ),
          ((fun _ : ℕ ↦ (0 : 𝓓(Ω, ℝ))) k).contDiff,
          ((fun _ : ℕ ↦ (0 : 𝓓(Ω, ℝ))) k).hasCompactSupport,
          ((fun _ : ℕ ↦ (0 : 𝓓(Ω, ℝ))) k).tsupport_subset.trans (subset_univ _)⟩) =
        fun _ ↦ 0 := by
      ext1 k
      change W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p) 0 = 0
      exact map_zero _
    rw [heq, hw0]
    exact tendsto_const_nhds
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  let bumps : ℕ → ContDiffBump (0 : ℝ^[N]) := ContDiffBump.shrinking hδ
  have hbumps_tend : Tendsto (fun k ↦ (bumps k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hδ
  have hw_supp_top : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])),
      x ∉ K → W1p.value w x = 0 := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hw_supp
  have hw_grad_supp :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed hK.isClosed hw_supp_top
  have hw_jet_supp : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])),
      x ∉ K → (w : Sobolev1JetLp volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p)) x = 0 := by
    filter_upwards [hw_supp_top, hw_grad_supp, W1p.value_apply_ae w,
      W1p.gradient_apply_ae w] with x hxv hxg hv hg hxK
    exact (WithLp.ext_iff _).mpr (Prod.ext (hv.symm.trans (hxv hxK)) (hg.symm.trans (hxg hxK)))
  let f : ℝ^[N] → ℝ := K.indicator fun y ↦ max 0 (min M (W1p.value w y))
  have hf_ae_vol : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] f := by
    filter_upwards [hw_nn, hw_bdd, hw_supp] with x hnn hle hsp
    by_cases hxK : x ∈ K
    · have hnn' : (0 : ℝ) ≤ W1p.value w x := hnn
      dsimp only [f]; rw [indicator_of_mem hxK, min_eq_right hle, max_eq_right hnn']
    · simp only [f, indicator_of_notMem hxK, hsp hxK]
  have hf_ae : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])] f :=
    by simpa only [Opens.coe_top, Measure.restrict_univ] using hf_ae_vol
  have hf_mem : MemLp f (ENNReal.ofReal p) (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) :=
    (Lp.memLp (W1p.value w)).ae_eq hf_ae
  have hf_mem_vol : MemLp f (ENNReal.ofReal p) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf_mem
  have hf_toLp : hf_mem.toLp f = W1p.value w := Lp.ext (hf_mem.coeFn_toLp.trans hf_ae.symm)
  have hf_Icc : ∀ᵐ y ∂volume, f y ∈ Icc 0 M := Eventually.of_forall fun y ↦ by
    by_cases hy : y ∈ K
    · simp only [f, indicator_of_mem hy, mem_Icc]
      exact ⟨le_max_left _ _, max_le hM0 (min_le_left _ _)⟩
    · simp only [f, indicator_of_notMem hy, mem_Icc]
      exact ⟨le_rfl, hM0⟩
  have htsupp_f : tsupport f ⊆ K :=
    closure_minimal (Function.support_subset_iff'.mpr fun y hy ↦ indicator_of_notMem hy _)
      hK.isClosed
  have hΦ_ex : ∀ k : ℕ, ∃ Φ : 𝓓((⊤ : Opens ℝ^[N]), ℝ),
      W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p) Φ =
        W1p.normedBumpL hp_ne_top (bumps k) w :=
    fun k ↦ W1p.normedBumpL_mem_range_of_ae_eq_zero hp_ne_top (bumps k) hK hw_jet_supp
  choose Φ hΦ using hΦ_ex
  have hΦ_conv : ∀ k : ℕ, (Φ k : ℝ^[N] → ℝ) =ᵐ[volume]
      (bumps k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := fun k ↦ by
    have h1 : W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p) (Φ k)) =
        normedBumpLp hp_ne_top (bumps k)
          (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) (hf_mem.toLp f) := by
      rw [hΦ k, W1p.value_normedBumpL, hf_toLp]
    have h2 := normedBumpLp_ae_eq_convolution hp_ne_top (bumps k) hf_mem
    rw [← h1] at h2
    have h2' : (W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N])
        (ENNReal.ofReal p) (Φ k)) : ℝ^[N] → ℝ) =ᵐ[volume]
        (bumps k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h2
    exact (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal p)
      (Φ k)).symm.trans h2'
  have hΦ_bounds : ∀ k x, 0 ≤ Φ k x ∧ Φ k x ≤ M := fun k ↦ by
    have hconv_Icc : ∀ x,
        ((bumps k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x ∈ Icc 0 M :=
      fun x ↦ ContDiffBump.normed_convolution_mem_Icc (bumps k)
        (hf_mem_vol.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)) hf_Icc x
    have hΦ_ae_ge : ∀ᵐ x ∂volume, 0 ≤ Φ k x := (hΦ_conv k).mono fun x hx ↦ hx ▸ (hconv_Icc x).1
    have hΦ_ae_le : ∀ᵐ x ∂volume, Φ k x ≤ M := (hΦ_conv k).mono fun x hx ↦ hx ▸ (hconv_Icc x).2
    intro x
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hpos : 0 < volume {y : ℝ^[N] | Φ k y < 0} :=
        (isOpen_lt (Φ k).contDiff.continuous continuous_const).measure_pos volume ⟨x, hlt⟩
      have hnull : volume {y : ℝ^[N] | Φ k y < 0} = 0 := by
        rw [show {y : ℝ^[N] | Φ k y < 0} = {y : ℝ^[N] | 0 ≤ Φ k y}ᶜ by ext y; simp]
        exact ae_iff.mp hΦ_ae_ge
      exact hpos.ne' hnull
    · by_contra hlt
      push Not at hlt
      have hpos : 0 < volume {y : ℝ^[N] | M < Φ k y} :=
        (isOpen_lt continuous_const (Φ k).contDiff.continuous).measure_pos volume ⟨x, hlt⟩
      have hnull : volume {y : ℝ^[N] | M < Φ k y} = 0 := by
        rw [show {y : ℝ^[N] | M < Φ k y} = {y : ℝ^[N] | Φ k y ≤ M}ᶜ by ext y; simp]
        exact ae_iff.mp hΦ_ae_le
      exact hpos.ne' hnull
  have hΦ_supp : ∀ k, tsupport (Φ k : ℝ^[N] → ℝ) ⊆ (Ω : Set ℝ^[N]) := fun k ↦ by
    have hconv_supp : tsupport ((bumps k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
        ⊆ cthickening δ K := by
      refine (ContDiffBump.tsupport_normed_convolution_subset (bumps k)).trans fun z hz ↦ ?_
      rcases Set.mem_add.mp hz with ⟨y, hy, z₀, hz₀, rfl⟩
      refine mem_cthickening_of_dist_le (y + z₀) z₀ δ K (htsupp_f hz₀) ?_
      rw [dist_eq_norm, add_sub_cancel_right]
      exact (mem_closedBall_zero_iff.mp hy).trans <| by
        dsimp only [bumps]; rw [ContDiffBump.rOut_shrinking]
        exact div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have hzero_ae : ∀ᵐ x ∂volume, x ∈ (cthickening δ K)ᶜ → Φ k x = 0 := by
      filter_upwards [hΦ_conv k] with x hx hmem
      rw [hx]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (hconv_supp hm)
    exact (closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦
      ae_open_eq_zero_of_ae_zero isClosed_cthickening.isOpen_compl
        (Φ k).contDiff.continuous hzero_ae hx) isClosed_cthickening).trans hδΩ
  let φΩ : ℕ → 𝓓(Ω, ℝ) := fun k ↦ ⟨Φ k, (Φ k).contDiff, (Φ k).hasCompactSupport, hΦ_supp k⟩
  refine ⟨φΩ, fun k x ↦ hΦ_bounds k x, hΦ_supp, ?_⟩
  have heq : (fun k ↦ W1p.ofTestFunctionₗ volume (⊤ : Opens ℝ^[N]) (ENNReal.ofReal p)
      ⟨φΩ k, (φΩ k).contDiff, (φΩ k).hasCompactSupport,
        (φΩ k).tsupport_subset.trans (subset_univ _)⟩) =
      fun k ↦ W1p.normedBumpL hp_ne_top (bumps k) w := funext fun k ↦ hΦ k
  rw [heq]
  exact W1p.tendsto_normedBumpL hp_ne_top hbumps_tend w

end LocW1pAndTesting

/-! ### 3. Carathéodory subsolutions, supersolutions, and `C^1` cut-composition testing -/

section SubSupersolutions

/-- Weak divergence subsolution of `div A(x, ∇v) ≥ a(x)` on an open set `Ω ⊆ ℝ^[N]`:
`v ∈ W^{1,p}_{\mathrm{loc}}(Ω)`, `a ∈ L^1_{\mathrm{loc}}(Ω)`, and for every nonnegative
test function `φ ∈ 𝓓(Ω, ℝ)`,
`∫ x in Ω, ⟪A x (grad_v x), ∇φ x⟫_ℝ ≤ -∫ x in Ω, a x * φ x`. -/
def IsCaratheodoryDivSubsol {N : ℕ} (Ω : Opens ℝ^[N]) (A : ℝ^[N] → ℝ^[N] → ℝ^[N])
    (p : ℝ) (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) (a : ℝ^[N] → ℝ) : Prop :=
  IsLocW1pOn p Ω v grad_v ∧ LocallyIntegrableOn a Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
      Integrable (fun x ↦ ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) (volume.restrict Ω) ∧
      Integrable (fun x ↦ a x * φ x) (volume.restrict Ω) ∧
      ∫ x in Ω, ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume ≤
        -∫ x in Ω, a x * φ x ∂volume

/-- Definitional equality for `IsCaratheodoryDivSubsol`. -/
theorem isCaratheodoryDivSubsol_def {N : ℕ} (Ω : Opens ℝ^[N]) (A : ℝ^[N] → ℝ^[N] → ℝ^[N])
    (p : ℝ) (v : ℝ^[N] → ℝ) (grad_v : ℝ^[N] → ℝ^[N]) (a : ℝ^[N] → ℝ) :
    IsCaratheodoryDivSubsol Ω A p v grad_v a =
      (IsLocW1pOn p Ω v grad_v ∧ LocallyIntegrableOn a Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
          Integrable (fun x ↦ ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) (volume.restrict Ω) ∧
          Integrable (fun x ↦ a x * φ x) (volume.restrict Ω) ∧
          ∫ x in Ω, ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume ≤
            -∫ x in Ω, a x * φ x ∂volume) := by rfl

/-- Characterization of `IsCaratheodoryDivSubsol`. -/
@[simp, grind =]
theorem isCaratheodoryDivSubsol_iff {N : ℕ} {Ω : Opens ℝ^[N]} {A : ℝ^[N] → ℝ^[N] → ℝ^[N]}
    {p : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ} :
    IsCaratheodoryDivSubsol Ω A p v grad_v a ↔
      IsLocW1pOn p Ω v grad_v ∧ LocallyIntegrableOn a Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
          Integrable (fun x ↦ ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) (volume.restrict Ω) ∧
          Integrable (fun x ↦ a x * φ x) (volume.restrict Ω) ∧
          ∫ x in Ω, ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume ≤
            -∫ x in Ω, a x * φ x ∂volume := by rfl

/-- Weak elliptic supersolution of `-div A(x, ∇u) ≥ a(x)` on an open set `Ω ⊆ ℝ^[N]`:
`u ∈ W^{1,p}_{\mathrm{loc}}(Ω)`, `a ∈ L^1_{\mathrm{loc}}(Ω)`, and for every nonnegative
test function `φ ∈ 𝓓(Ω, ℝ)`,
`∫ x in Ω, a x * φ x ≤ ∫ x in Ω, ⟪A x (grad_u x), ∇φ x⟫_ℝ`. -/
def IsCaratheodoryEllipticSupersol {N : ℕ} (Ω : Opens ℝ^[N]) (A : ℝ^[N] → ℝ^[N] → ℝ^[N])
    (p : ℝ) (u : ℝ^[N] → ℝ) (grad_u : ℝ^[N] → ℝ^[N]) (a : ℝ^[N] → ℝ) : Prop :=
  IsLocW1pOn p Ω u grad_u ∧ LocallyIntegrableOn a Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
      Integrable (fun x ↦ ⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) (volume.restrict Ω) ∧
      Integrable (fun x ↦ a x * φ x) (volume.restrict Ω) ∧
      ∫ x in Ω, a x * φ x ∂volume ≤
        ∫ x in Ω, ⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume

/-- Definitional equality for `IsCaratheodoryEllipticSupersol`. -/
theorem isCaratheodoryEllipticSupersol_def {N : ℕ} (Ω : Opens ℝ^[N])
    (A : ℝ^[N] → ℝ^[N] → ℝ^[N]) (p : ℝ) (u : ℝ^[N] → ℝ) (grad_u : ℝ^[N] → ℝ^[N])
    (a : ℝ^[N] → ℝ) :
    IsCaratheodoryEllipticSupersol Ω A p u grad_u a =
      (IsLocW1pOn p Ω u grad_u ∧ LocallyIntegrableOn a Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
          Integrable (fun x ↦ ⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) (volume.restrict Ω) ∧
          Integrable (fun x ↦ a x * φ x) (volume.restrict Ω) ∧
          ∫ x in Ω, a x * φ x ∂volume ≤
            ∫ x in Ω, ⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume) := by rfl

/-- Characterization of `IsCaratheodoryEllipticSupersol`. -/
@[simp, grind =]
theorem isCaratheodoryEllipticSupersol_iff {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    {a : ℝ^[N] → ℝ} :
    IsCaratheodoryEllipticSupersol Ω A p u grad_u a ↔
      IsLocW1pOn p Ω u grad_u ∧ LocallyIntegrableOn a Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
          Integrable (fun x ↦ ⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) (volume.restrict Ω) ∧
          Integrable (fun x ↦ a x * φ x) (volume.restrict Ω) ∧
          ∫ x in Ω, a x * φ x ∂volume ≤
            ∫ x in Ω, ⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume := by rfl

/-- Duality between elliptic supersolutions `-div A(x, ∇u) ≥ a` and divergence subsolutions
`div (-A(x, -∇(-u))) ≥ a`. -/
theorem isCaratheodoryEllipticSupersol_iff_divSubsol_neg {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    {a : ℝ^[N] → ℝ} :
    IsCaratheodoryEllipticSupersol Ω A p u grad_u a ↔
      IsCaratheodoryDivSubsol Ω (fun x ξ ↦ -A x (-ξ)) p (-u) (-grad_u) a := by
  have hneg : IsLocW1pOn p Ω u grad_u ↔ IsLocW1pOn p Ω (-u) (-grad_u) :=
    ⟨fun h ↦ h.neg, fun h ↦ by simpa only [neg_neg] using h.neg⟩
  constructor
  · rintro ⟨hw, ha, htest⟩
    refine ⟨hneg.mp hw, ha, fun φ hφ ↦ ?_⟩
    obtain ⟨h1, h2, hle⟩ := htest φ hφ
    have h1' : Integrable (fun x ↦ -⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ)
        (volume.restrict Ω) := h1.neg.congr (Eventually.of_forall fun _ ↦ rfl)
    refine ⟨by simpa only [Pi.neg_apply, neg_neg, inner_neg_left] using h1', h2, ?_⟩
    simpa only [Pi.neg_apply, neg_neg, inner_neg_left, integral_neg, neg_le_neg_iff] using hle
  · rintro ⟨hw, ha, htest⟩
    refine ⟨hneg.mpr hw, ha, fun φ hφ ↦ ?_⟩
    obtain ⟨h1, h2, hle⟩ := htest φ hφ
    have h1' : Integrable (fun x ↦ -(-⟪A x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ))
        (volume.restrict Ω) := h1.neg.congr (Eventually.of_forall fun x ↦ by simp)
    refine ⟨by simpa only [neg_neg] using h1', h2, ?_⟩
    simpa only [Pi.neg_apply, neg_neg, inner_neg_left, integral_neg, neg_le_neg_iff] using hle

/-- Weak divergence subsolutions restrict to smaller open subsets `Ω' ≤ Ω`. -/
theorem IsCaratheodoryDivSubsol.mono {N : ℕ} {Ω Ω' : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]}
    {a : ℝ^[N] → ℝ} (h : IsCaratheodoryDivSubsol Ω A p v grad_v a) (hΩ : Ω' ≤ Ω) :
    IsCaratheodoryDivSubsol Ω' A p v grad_v a := by
  have hsub : (Ω' : Set ℝ^[N]) ⊆ Ω := SetLike.coe_subset_coe.mpr hΩ
  refine ⟨h.1.mono hΩ, h.2.1.mono_set hΩ, fun φ hφ ↦ ?_⟩
  obtain ⟨hiA, hia, hle⟩ :=
    h.2.2 ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩ hφ
  refine ⟨IntegrableOn.mono_set hiA hΩ, IntegrableOn.mono_set hia hΩ, ?_⟩
  have hzA : ∀ x ∉ (Ω' : Set ℝ^[N]), ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : ℝ^[N] → ℝ) := fun hm ↦ hx (φ.tsupport_subset hm)
    simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
  have hza : ∀ x ∉ (Ω' : Set ℝ^[N]), a x * φ x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : ℝ^[N] → ℝ) := fun hm ↦ hx (φ.tsupport_subset hm)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  change ∫ x in (Ω : Set ℝ^[N]), ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume ≤
      -∫ x in (Ω : Set ℝ^[N]), a x * φ x ∂volume at hle
  rwa [setIntegral_restrict_eq_of_subset_eq_zero hsub hzA,
    setIntegral_restrict_eq_of_subset_eq_zero hsub hza] at hle

/-- Weak elliptic supersolutions restrict to smaller open subsets `Ω' ≤ Ω`. -/
theorem IsCaratheodoryEllipticSupersol.mono {N : ℕ} {Ω Ω' : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    {a : ℝ^[N] → ℝ} (h : IsCaratheodoryEllipticSupersol Ω A p u grad_u a) (hΩ : Ω' ≤ Ω) :
    IsCaratheodoryEllipticSupersol Ω' A p u grad_u a :=
  isCaratheodoryEllipticSupersol_iff_divSubsol_neg.mpr
    ((isCaratheodoryEllipticSupersol_iff_divSubsol_neg.mp h).mono hΩ)

private lemma locallyIntegrableOn_congr_ae {N : ℕ} {Ω : Opens ℝ^[N]} {a₁ a₂ : ℝ^[N] → ℝ}
    (ha : LocallyIntegrableOn a₁ Ω volume) (heq : a₁ =ᵐ[volume.restrict Ω] a₂) :
    LocallyIntegrableOn a₂ Ω volume := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro k hkΩ hk
  have hmono : ae (volume.restrict k) ≤ ae (volume.restrict (Ω : Set ℝ^[N])) :=
    ae_mono (Measure.restrict_mono hkΩ le_rfl)
  exact Integrable.congr (ha.integrableOn_compact_subset hkΩ hk) (heq.filter_mono hmono)

/-- Almost-everywhere congruence of weak divergence subsolutions in `(A, v, grad_v, a)`. -/
theorem IsCaratheodoryDivSubsol.congr_ae_op {N : ℕ} {Ω : Opens ℝ^[N]}
    {A₁ A₂ : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {v₁ v₂ : ℝ^[N] → ℝ}
    {g₁ g₂ : ℝ^[N] → ℝ^[N]} {a₁ a₂ : ℝ^[N] → ℝ}
    (h : IsCaratheodoryDivSubsol Ω A₁ p v₁ g₁ a₁)
    (hv : v₁ =ᵐ[volume.restrict Ω] v₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂)
    (ha : a₁ =ᵐ[volume.restrict Ω] a₂)
    (hA : (fun x ↦ A₁ x (g₁ x)) =ᵐ[volume.restrict Ω] fun x ↦ A₂ x (g₂ x)) :
    IsCaratheodoryDivSubsol Ω A₂ p v₂ g₂ a₂ := by
  refine ⟨h.1.congr_ae hv hg, locallyIntegrableOn_congr_ae h.2.1 ha, fun φ hφ ↦ ?_⟩
  obtain ⟨hiA, hia, hle⟩ := h.2.2 φ hφ
  have hAφ : (fun x ↦ ⟪A₁ x (g₁ x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪A₂ x (g₂ x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ :=
    hA.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have haφ : (fun x ↦ a₁ x * φ x) =ᵐ[volume.restrict Ω] fun x ↦ a₂ x * φ x :=
    ha.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  refine ⟨hiA.congr hAφ, hia.congr haφ, ?_⟩
  rw [← integral_congr_ae hAφ, ← integral_congr_ae haφ]
  exact hle

/-- Almost-everywhere congruence of weak divergence subsolutions in `(v, grad_v, a)`. -/
theorem IsCaratheodoryDivSubsol.congr_ae {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {v₁ v₂ : ℝ^[N] → ℝ}
    {g₁ g₂ : ℝ^[N] → ℝ^[N]} {a₁ a₂ : ℝ^[N] → ℝ}
    (h : IsCaratheodoryDivSubsol Ω A p v₁ g₁ a₁)
    (hv : v₁ =ᵐ[volume.restrict Ω] v₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂)
    (ha : a₁ =ᵐ[volume.restrict Ω] a₂) :
    IsCaratheodoryDivSubsol Ω A p v₂ g₂ a₂ :=
  h.congr_ae_op hv hg ha (hg.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere congruence of weak elliptic supersolutions in `(A, u, grad_u, a)`. -/
theorem IsCaratheodoryEllipticSupersol.congr_ae_op {N : ℕ} {Ω : Opens ℝ^[N]}
    {A₁ A₂ : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {u₁ u₂ : ℝ^[N] → ℝ}
    {g₁ g₂ : ℝ^[N] → ℝ^[N]} {a₁ a₂ : ℝ^[N] → ℝ}
    (h : IsCaratheodoryEllipticSupersol Ω A₁ p u₁ g₁ a₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂)
    (ha : a₁ =ᵐ[volume.restrict Ω] a₂)
    (hA : (fun x ↦ A₁ x (g₁ x)) =ᵐ[volume.restrict Ω] fun x ↦ A₂ x (g₂ x)) :
    IsCaratheodoryEllipticSupersol Ω A₂ p u₂ g₂ a₂ :=
  isCaratheodoryEllipticSupersol_iff_divSubsol_neg.mpr
    ((isCaratheodoryEllipticSupersol_iff_divSubsol_neg.mp h).congr_ae_op
      (hu.mono fun _ hx ↦ by simp [hx]) (hg.mono fun _ hx ↦ by simp [hx]) ha
      (hA.mono fun x hx ↦ by simp [hx]))

/-- Almost-everywhere congruence of weak elliptic supersolutions in `(u, grad_u, a)`. -/
theorem IsCaratheodoryEllipticSupersol.congr_ae {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {u₁ u₂ : ℝ^[N] → ℝ}
    {g₁ g₂ : ℝ^[N] → ℝ^[N]} {a₁ a₂ : ℝ^[N] → ℝ}
    (h : IsCaratheodoryEllipticSupersol Ω A p u₁ g₁ a₁)
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hg : g₁ =ᵐ[volume.restrict Ω] g₂)
    (ha : a₁ =ᵐ[volume.restrict Ω] a₂) :
    IsCaratheodoryEllipticSupersol Ω A p u₂ g₂ a₂ :=
  h.congr_ae_op hu hg ha (hg.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Subtracting a real constant from a weak elliptic supersolution preserves the supersolution
inequality with the same gradient and right-hand side. -/
theorem IsCaratheodoryEllipticSupersol.sub_const_supersol {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p : ℝ} {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]}
    {a : ℝ^[N] → ℝ} (h : IsCaratheodoryEllipticSupersol Ω A p u grad_u a) (c : ℝ) :
    IsCaratheodoryEllipticSupersol Ω A p (fun x ↦ u x - c) grad_u a :=
  ⟨h.1.sub_const c, h.2⟩

/-- Non-vacuity and negative witnesses for `IsCaratheodoryEllipticSupersol` on `B₁(0) ⊆ ℝ¹`
with the `p`-Laplace operator (`p = 2`): `u ≡ 0` solves `-Δ u ≥ 0`, while `u ≡ 0` does not solve
`-Δ u ≥ 1`. -/
theorem exists_isCaratheodoryEllipticSupersol_and_not :
    let Ω : Opens ℝ^[1] := ⟨ball 0 1, isOpen_ball⟩
    let A : ℝ^[1] → ℝ^[1] → ℝ^[1] := fun _ ξ ↦ ‖ξ‖ ^ ((2 : ℝ) - 2) • ξ
    IsCaratheodoryEllipticSupersol Ω A 2 0 0 0 ∧
      ¬ IsCaratheodoryEllipticSupersol Ω A 2 0 0 1 := by
  intro Ω A
  have hloc0 : IsLocW1pOn 2 Ω (0 : ℝ^[1] → ℝ) 0 := by
    have hcd := IsLocW1pOn.of_contDiffOn (N := 1) (p := 2) (by norm_num)
      (contDiffOn_const (c := (0 : ℝ)) (s := (Ω : Set ℝ^[1])))
    have hg0 : ∇ (fun _ : ℝ^[1] ↦ (0 : ℝ)) = 0 := by ext x; simp [gradient]
    rw [hg0] at hcd
    exact hcd.congr_ae (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl
  refine ⟨⟨hloc0, locallyIntegrableOn_const 0, fun φ _ ↦ ?_⟩, fun hbad ↦ ?_⟩
  · have hA0 : ∀ x, A x 0 = 0 := fun x ↦ by simp [A]
    simp [hA0]
  · let b : ContDiffBump (0 : ℝ^[1]) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    have hsupp : tsupport (b : ℝ^[1] → ℝ) ⊆ (Ω : Set ℝ^[1]) :=
      b.tsupport_eq ▸ closedBall_subset_ball (by norm_num)
    obtain ⟨_, _, hle⟩ := hbad.2.2 ⟨b, b.contDiff, b.hasCompactSupport, hsupp⟩ fun x ↦ b.nonneg
    have hA0 : ∀ x, A x 0 = 0 := fun x ↦ by simp [A]
    have hpos : 0 < ∫ x in (Ω : Set ℝ^[1]), (b x : ℝ) ∂volume := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]
      exact b.integral_pos
    simp only [Pi.zero_apply, hA0, inner_zero_left, integral_zero, Pi.one_apply, one_mul] at hle
    exact hpos.not_ge hle

/-- Testing a Carathéodory elliptic supersolution `-div A(x, ∇u) ≥ a` against a localized
composition `η * Φ(u)`, where `η ∈ C_c^1(ℝ^[N])` has `tsupport η ⊆ Ω`, `Φ ∈ C^1(ℝ)` has
globally bounded derivative `|deriv Φ| ≤ L`, and `0 ≤ η * Φ(u) ≤ M` a.e. on `tsupport η`. -/
theorem caratheodory_supersol_test_cut_comp {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsol : IsCaratheodoryEllipticSupersol Ω A p u grad_u a)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ (Ω : Set ℝ^[N]))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L) (hΦ' : ∀ t, |deriv Φ t| ≤ L)
    {M : ℝ} (hbound : ∀ᵐ x ∂(volume.restrict (tsupport η)),
      0 ≤ η x * Φ (u x) ∧ η x * Φ (u x) ≤ M) :
    Integrable (fun x ↦ a x * (η x * Φ (u x))) (volume.restrict Ω) ∧
    Integrable (fun x ↦ ⟪A x (grad_u x),
      η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x⟫_ℝ) (volume.restrict Ω) ∧
    ∫ x in Ω, a x * (η x * Φ (u x)) ∂volume ≤
      ∫ x in Ω, ⟪A x (grad_u x),
        η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x⟫_ℝ ∂volume := by
  have hp1 : 1 ≤ p := hA.1.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  by_cases hη0 : ∀ x, η x = 0
  · have hgrad0 : ∀ x, ∇ η x = 0 := fun x ↦ by
      have heq : η = 0 := funext hη0
      simp [heq, gradient]
    simp [hη0, hgrad0]
  push Not at hη0
  obtain ⟨x₀, hx₀⟩ := hη0
  have hsupp_pos : 0 < volume (tsupport η) := by
    have hopen : IsOpen (Function.support η) := isOpen_ne_fun hη.continuous continuous_const
    exact (hopen.measure_pos volume ⟨x₀, hx₀⟩).trans_le (measure_mono subset_closure)
  have hM0 : 0 ≤ M := by
    have : (ae (volume.restrict (tsupport η))).NeBot := ae_restrict_neBot.mpr hsupp_pos.ne'
    obtain ⟨x, hx0, hxM⟩ := hbound.exists
    exact hx0.trans hxM
  set K : Set ℝ^[N] := tsupport η
  obtain ⟨V₀, hV₀_open, hKV₀, hV₀Ω, hV₀c⟩ :=
    exists_open_between_and_isCompact_closure hηc Ω.isOpen hηΩ
  let V : Opens ℝ^[N] := ⟨V₀, hV₀_open⟩
  have hVΩ : (V : Set ℝ^[N]) ⊆ Ω := subset_closure.trans hV₀Ω
  obtain ⟨U, hUv, hUg⟩ := hsol.1.exists_w1p hp1 (V := V) hV₀c hV₀Ω
  let Ψ : ℝ → ℝ := fun t ↦ Φ t - Φ 0
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.sub contDiff_const
  have hΨ' : ∀ t, deriv Ψ t = deriv Φ t := fun t ↦ by
    simpa only [Ψ] using ((hΦ.differentiable one_ne_zero t).hasDerivAt.sub_const (Φ 0)).deriv
  have hΨ_nn : ∀ t, ‖deriv Ψ t‖₊ ≤ Real.toNNReal L := fun t ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal L hL, coe_nnNorm, Real.norm_eq_abs, hΨ' t]
    exact hΦ' t
  let W₁ := W1p.contDiffComp (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞)) hΨ hΨ_nn
    (sub_self (Φ 0)) U
  have hW₁_v : (W1p.value W₁ : ℝ^[N] → ℝ) =ᵐ[volume.restrict V] fun x ↦ Ψ (u x) := by
    filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofReal_ne_top hΨ hΨ_nn (sub_self (Φ 0)) U,
      hUv] with x h1 h2; rw [h1, h2]
  have hW₁_g : (W1p.gradient W₁ : ℝ^[N] → ℝ^[N]) =ᵐ[volume.restrict V]
      fun x ↦ deriv Φ (u x) • grad_u x := by
    filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofReal_ne_top hΨ hΨ_nn
      (sub_self (Φ 0)) U, hUv, hUg] with x h1 h2 h3; rw [h1, h2, h3, hΨ']
  have hV_fin : IsFiniteMeasure (volume.restrict (V : Set ℝ^[N])) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hV₀c.measure_lt_top
  have hΦu_lp : MemLp (fun x ↦ Φ (u x)) (ENNReal.ofReal p) (volume.restrict V) := by
    have hsum : (fun x ↦ Φ (u x)) = fun x ↦ Ψ (u x) + Φ 0 := by ext x; dsimp only [Ψ]; ring
    rw [hsum]; exact ((Lp.memLp (W1p.value W₁)).ae_eq hW₁_v).add (memLp_const (Φ 0))
  have hdΦg_lp : MemLp (fun x ↦ deriv Φ (u x) • grad_u x) (ENNReal.ofReal p)
      (volume.restrict V) := (Lp.memLp (W1p.gradient W₁)).ae_eq hW₁_g
  have hΦu_weak : HasWeakFDerivOn volume V (fun x ↦ Φ (u x))
      (fun x ↦ innerSL ℝ (deriv Φ (u x) • grad_u x)) := by
    have hconst : HasWeakFDerivOn volume V (fun _ : ℝ^[N] ↦ Φ 0) 0 :=
      hasWeakFDerivOn_iff.mpr fun _ ↦ hasWeakLineDerivOn_const (Φ 0)
    have hsum_w := ((W1p.hasWeakFDerivOn W₁).congr_ae hW₁_v).congr_ae_deriv
      (hW₁_g.mono fun x hx ↦ congrArg (innerSL ℝ) hx) |>.add hconst
    refine (hsum_w.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    · simp [Ψ]
    · simp
  let f : ℝ^[N] → ℝ := fun x ↦ η x * Φ (u x)
  let gf : ℝ^[N] → ℝ^[N] := fun x ↦ η x • (deriv Φ (u x) • grad_u x) + Φ (u x) • ∇ η x
  have hf_weakV : HasWeakFDerivOn volume V f (fun x ↦ innerSL ℝ (gf x)) := by
    refine (hΦu_weak.contDiffOn_smul_of_ne_zero hη.contDiffOn one_ne_zero).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    ext y; simp [gf, inner_gradient_left (𝕜 := ℝ) (f := η), mul_comm]
  have hf_supp : ∀ x ∉ K, f x = 0 := fun x hx ↦ by simp [f, image_eq_zero_of_notMem_tsupport hx]
  have hgf_supp : ∀ x ∉ K, gf x = 0 := fun x hx ↦ by
    have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hgηx : ∇ η x = 0 := by
      rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h),
        map_zero]
    simp [gf, hηx, hgηx]
  have hf_weak_top : HasWeakFDerivOn volume (⊤ : Opens ℝ^[N]) f (fun x ↦ innerSL ℝ (gf x)) := by
    have hind := hf_weakV.indicator_of_isCompact hηc hKV₀
      (Eventually.of_forall fun x hx ↦ hf_supp x hx)
      (Eventually.of_forall fun x hx ↦ by simp [hgf_supp x hx])
    refine (hind.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ (V : Set ℝ^[N])
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hf_supp x fun h ↦ hx (hKV₀ h)]
    · by_cases hx : x ∈ (V : Set ℝ^[N])
      · rw [indicator_of_mem hx]
      · dsimp only; rw [indicator_of_notMem hx, hgf_supp x fun h ↦ hx (hKV₀ h), map_zero]
  obtain ⟨M₀, hM₀_le⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hgη_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  obtain ⟨M₁, hM₁_le⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
  have hf_lpV : MemLp f (ENNReal.ofReal p) (volume.restrict V) :=
    (hΦu_lp.norm.const_mul (max M₀ 0)).mono'
      (hη.continuous.aestronglyMeasurable.restrict.mul hΦu_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hM₀_le x).trans (le_max_left _ _)) (abs_nonneg _))
  have hgf_lpV : MemLp gf (ENNReal.ofReal p) (volume.restrict V) := by
    have h1 : MemLp (fun x ↦ η x • (deriv Φ (u x) • grad_u x)) (ENNReal.ofReal p)
        (volume.restrict V) :=
      (hdΦg_lp.norm.const_mul (max M₀ 0)).mono'
        (hη.continuous.aestronglyMeasurable.restrict.smul hdΦg_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hM₀_le x).trans (le_max_left _ _)) (norm_nonneg _))
    have h2 : MemLp (fun x ↦ Φ (u x) • ∇ η x) (ENNReal.ofReal p) (volume.restrict V) :=
      (hΦu_lp.norm.const_mul (max M₁ 0)).mono'
        (hΦu_lp.aestronglyMeasurable.smul hgη_cont.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM₁_le x).trans (le_max_left _ _)) (abs_nonneg _))
    exact h1.add h2
  have hf_lp_top := memLp_top_of_restrict_eq_zero hKV₀ hf_lpV hf_supp
  have hgf_lp_top := memLp_top_of_restrict_eq_zero hKV₀ hgf_lpV hgf_supp
  have hD_lp_top : MemLp (fun x ↦ innerSL ℝ (gf x)) (ENNReal.ofReal p)
      (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) :=
    hgf_lp_top.of_le ((innerSL ℝ (E := ℝ^[N])).continuous.comp_aestronglyMeasurable
      hgf_lp_top.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp)
  obtain ⟨w, hw_v, hw_g⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf_lp_top hD_lp_top hf_weak_top
  have hw_v_vol : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] f := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hw_v
  have hw_g_vol : (W1p.gradient w : ℝ^[N] → ℝ^[N]) =ᵐ[volume] gf := by
    have hw_g' : (W1p.gradient w : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
        fun x ↦ (InnerProductSpace.toDual ℝ ℝ^[N]).symm (innerSL ℝ (gf x)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hw_g
    refine hw_g'.mono fun x hx ↦ ?_
    rw [hx]; apply (innerSL_inj (𝕜 := ℝ) (E := ℝ^[N])).mp; ext y
    simp [InnerProductSpace.toDual_symm_apply]
  have hf_bound_vol : ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ M := by
    refine ae_iff.mpr ?_
    have hK_null : volume ({x : ℝ^[N] | ¬ (0 ≤ f x ∧ f x ≤ M)} ∩ K) = 0 := by
      have hsub := ae_iff.mp hbound
      rwa [Measure.restrict_apply' hηc.isClosed.measurableSet] at hsub
    refine measure_mono_null (t := {x : ℝ^[N] | ¬ (0 ≤ f x ∧ f x ≤ M)} ∩ K)
      (fun x hx ↦ ⟨hx, by_contra fun hxK ↦ hx ⟨by rw [hf_supp x hxK],
        by rw [hf_supp x hxK]; exact hM0⟩⟩) hK_null
  have hw_nn : 0 ≤ᵐ[volume] W1p.value w :=
    (hw_v_vol.and hf_bound_vol).mono fun _ ⟨h1, h2⟩ ↦ h1.symm ▸ h2.1
  have hw_bdd : ∀ᵐ x ∂volume, W1p.value w x ≤ M :=
    (hw_v_vol.and hf_bound_vol).mono fun _ ⟨h1, h2⟩ ↦ h1.symm ▸ h2.2
  have hw_supp : ∀ᵐ x ∂volume, x ∉ K → W1p.value w x = 0 :=
    hw_v_vol.mono fun x h1 hxK ↦ h1.trans (hf_supp x hxK)
  obtain ⟨φ, hφ_bdd, hφ_tsupp, hφ_tend⟩ :=
    exists_nonneg_testFunction_tendsto_w1p hp1 (Ω := V) hηc hKV₀ w hw_nn hw_bdd hw_supp
  let φΩ : ℕ → 𝓓(Ω, ℝ) := fun k ↦
    ⟨φ k, (φ k).contDiff, (φ k).hasCompactSupport, (hφ_tsupp k).trans hVΩ⟩
  have hval_eLp := tendsto_eLpNorm_sub_restrict_of_tendsto_Lp (V := V)
    (W1p.tendsto_iff_value_gradient.mp hφ_tend).1
    (fun _ ↦ W1p.value_ofTestFunctionₗ_top_ae _) hw_v_vol
  have hgrad_eLp := tendsto_eLpNorm_sub_restrict_of_tendsto_Lp (V := V)
    (W1p.tendsto_iff_value_gradient.mp hφ_tend).2
    (fun _ ↦ W1p.gradient_ofTestFunctionₗ_top_ae _) hw_g_vol
  have hp_pos : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hA.1)).ne'
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp_pos hval_eLp).exists_seq_tendsto_ae
  have ha_intV : IntegrableOn a V volume :=
    hsol.2.1.integrableOn_compact_subset hV₀Ω hV₀c |>.mono_set subset_closure
  have ha_dom : Integrable (fun x ↦ M * |a x|) (volume.restrict V) := ha_intV.abs.const_mul M
  have ha_f_intV : Integrable (fun x ↦ a x * f x) (volume.restrict V) := by
    refine ha_dom.mono' (ha_intV.aestronglyMeasurable.mul hf_lpV.aestronglyMeasurable) ?_
    filter_upwards [hf_bound_vol.filter_mono (ae_mono Measure.restrict_le_self)] with x ⟨hx0, hxM⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0, mul_comm]
    exact mul_le_mul_of_nonneg_right hxM (abs_nonneg _)
  have ha_f_intΩ := integrable_restrict_of_subset_eq_zero hVΩ ha_f_intV
    fun x hx ↦ by rw [hf_supp x fun h ↦ hx (hKV₀ h), mul_zero]
  have hA_gf_intΩ := integrable_restrict_of_subset_eq_zero hVΩ
    (integrableOn_inner_caratheodory_of_memLp (hA.mono hVΩ) (hsol.1.2 V hV₀c hV₀Ω).2 hgf_lpV)
    fun x hx ↦ by rw [hgf_supp x fun h ↦ hx (hKV₀ h), inner_zero_right]
  have ha_tend : Tendsto (fun j ↦ ∫ x in V, a x * φ (ns j) x ∂volume) atTop
      (𝓝 (∫ x in V, a x * f x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * |a x|)
      (fun j ↦ ha_intV.aestronglyMeasurable.mul
        ((φ (ns j)).contDiff.continuous.aestronglyMeasurable.restrict))
      ha_dom (fun j ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bdd (ns j) x).1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hφ_bdd (ns j) x).2 (abs_nonneg _)
    · filter_upwards [hns_ae] with x hx; exact tendsto_const_nhds.mul hx
  have hA_F := memLp_caratheodory_comp (hA.mono hVΩ) (hsol.1.2 V hV₀c hV₀Ω).2
  have hA_tend : Tendsto (fun j ↦ ∫ x in V, ⟪A x (grad_u x), ∇ (φ (ns j) : ℝ^[N] → ℝ) x⟫_ℝ ∂volume)
      atTop (𝓝 (∫ x in V, ⟪A x (grad_u x), gf x⟫_ℝ ∂volume)) :=
    (tendsto_setIntegral_inner_of_tendsto_Lp hA.1 hA_F
      (fun k ↦ memLp_gradient_testFunction (ENNReal.ofReal p) (φ k)) hgf_lpV hgrad_eLp).comp
      hns_mono.tendsto_atTop
  have hstep : ∀ j, ∫ x in V, a x * φ (ns j) x ∂volume ≤
      ∫ x in V, ⟪A x (grad_u x), ∇ (φ (ns j) : ℝ^[N] → ℝ) x⟫_ℝ ∂volume := fun j ↦ by
    have hsub_le := (hsol.2.2 (φΩ (ns j)) fun x ↦ (hφ_bdd (ns j) x).1).2.2
    have hL_eq : ∫ x in (Ω : Set ℝ^[N]), a x * (φΩ (ns j) x) ∂volume =
        ∫ x in (V : Set ℝ^[N]), a x * φ (ns j) x ∂volume :=
      setIntegral_restrict_eq_of_subset_eq_zero hVΩ fun x hx ↦ by
        change a x * φ (ns j) x = 0
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφ_tsupp (ns j) h), mul_zero]
    have hR_eq : ∫ x in (Ω : Set ℝ^[N]), ⟪A x (grad_u x), ∇ (φΩ (ns j) : ℝ^[N] → ℝ) x⟫_ℝ ∂volume =
        ∫ x in (V : Set ℝ^[N]), ⟪A x (grad_u x), ∇ (φ (ns j) : ℝ^[N] → ℝ) x⟫_ℝ ∂volume :=
      setIntegral_restrict_eq_of_subset_eq_zero hVΩ fun x hx ↦ by
        have hnot : x ∉ tsupport (φ (ns j) : ℝ^[N] → ℝ) := fun h ↦ hx (hφ_tsupp (ns j) h)
        change ⟪A x (grad_u x), ∇ (φ (ns j) : ℝ^[N] → ℝ) x⟫_ℝ = 0
        simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
    rwa [← hL_eq, ← hR_eq]
  refine ⟨ha_f_intΩ, hA_gf_intΩ, ?_⟩
  have hlim := le_of_tendsto_of_tendsto ha_tend hA_tend (Eventually.of_forall hstep)
  rw [setIntegral_restrict_eq_of_subset_eq_zero hVΩ fun x hx ↦ show a x * f x = 0 from by
      rw [hf_supp x fun h ↦ hx (hKV₀ h), mul_zero],
    setIntegral_restrict_eq_of_subset_eq_zero hVΩ fun x hx ↦
      show ⟪A x (grad_u x), gf x⟫_ℝ = 0 from by
      rw [hgf_supp x fun h ↦ hx (hKV₀ h), inner_zero_right]]
  exact hlim

/-- Testing a Carathéodory divergence subsolution `div A(x, ∇v) ≥ a` against a localized
composition `η * Φ(v)`, where `η ∈ C_c^1(ℝ^[N])` has `tsupport η ⊆ Ω`, `Φ ∈ C^1(ℝ)` has
globally bounded derivative `|deriv Φ| ≤ L`, and `0 ≤ η * Φ(v) ≤ M` a.e. on `tsupport η`. -/
theorem caratheodory_subsol_test_cut_comp {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsol : IsCaratheodoryDivSubsol Ω A p v grad_v a)
    {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ (Ω : Set ℝ^[N]))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L) (hΦ' : ∀ t, |deriv Φ t| ≤ L)
    {M : ℝ} (hbound : ∀ᵐ x ∂(volume.restrict (tsupport η)),
      0 ≤ η x * Φ (v x) ∧ η x * Φ (v x) ≤ M) :
    Integrable (fun x ↦ ⟪A x (grad_v x),
      η x • (deriv Φ (v x) • grad_v x) + Φ (v x) • ∇ η x⟫_ℝ) (volume.restrict Ω) ∧
    Integrable (fun x ↦ a x * (η x * Φ (v x))) (volume.restrict Ω) ∧
    ∫ x in Ω, ⟪A x (grad_v x),
      η x • (deriv Φ (v x) • grad_v x) + Φ (v x) • ∇ η x⟫_ℝ ∂volume ≤
      -∫ x in Ω, a x * (η x * Φ (v x)) ∂volume := by
  let Ψ : ℝ → ℝ := fun t ↦ Φ (-t)
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.comp contDiff_neg
  have hΨ_deriv : ∀ t, deriv Ψ t = -deriv Φ (-t) := fun t ↦ by
    have hd := ((hΦ.differentiable one_ne_zero (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).deriv
    simpa [Ψ, Function.comp_def] using hd
  have hΨ' : ∀ t, |deriv Ψ t| ≤ L := fun t ↦ by rw [hΨ_deriv t, abs_neg]; exact hΦ' (-t)
  have hsup : IsCaratheodoryEllipticSupersol Ω (fun x ξ ↦ -A x (-ξ)) p (-v) (-grad_v) a :=
    isCaratheodoryEllipticSupersol_iff_divSubsol_neg.mpr <| hsol.congr_ae_op
      (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by simp)
  have hbound' : ∀ᵐ x ∂(volume.restrict (tsupport η)),
      0 ≤ η x * Ψ ((-v) x) ∧ η x * Ψ ((-v) x) ≤ M := by
    simpa only [Ψ, Pi.neg_apply, neg_neg] using hbound
  obtain ⟨hia, hiA, hle⟩ := caratheodory_supersol_test_cut_comp hA.neg_symm hsup hη hηc hηΩ
    hΨ hL hΨ' hbound'
  have hval : ∀ x, Ψ ((-v) x) = Φ (v x) := fun x ↦ by simp [Ψ]
  have hid : ∀ x, ⟪-A x (-((-grad_v) x)),
      η x • (deriv Ψ ((-v) x) • (-grad_v) x) + Ψ ((-v) x) • ∇ η x⟫_ℝ =
      -⟪A x (grad_v x), η x • (deriv Φ (v x) • grad_v x) + Φ (v x) • ∇ η x⟫_ℝ := fun x ↦ by
    simp [Ψ, hΨ_deriv]
  simp_rw [hid] at hiA hle
  simp_rw [hval] at hia hle
  have hiA' : Integrable (fun x ↦ -(-⟪A x (grad_v x),
      η x • (deriv Φ (v x) • grad_v x) + Φ (v x) • ∇ η x⟫_ℝ)) (volume.restrict Ω) :=
    hiA.neg.congr (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨by simpa only [neg_neg] using hiA', hia, ?_⟩
  rw [integral_neg] at hle; linarith

end SubSupersolutions

/-! ### 4. Generalized Kato inequality and supersolution constant truncation -/

section KatoAndTruncation

private lemma locallyIntegrableOn_indicator_of_aestronglyMeasurable_lt {N : ℕ} {Ω : Opens ℝ^[N]}
    {v a : ℝ^[N] → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Ω))
    (ha : LocallyIntegrableOn a Ω volume) :
    LocallyIntegrableOn ({x ∈ (Ω : Set ℝ^[N]) | 0 < v x}.indicator a) Ω volume := by
  let v₀ := hv.mk v
  have hv₀_m : Measurable v₀ := hv.stronglyMeasurable_mk.measurable
  let Ωpos_m : Set ℝ^[N] := {x ∈ (Ω : Set ℝ^[N]) | 0 < v₀ x}
  let Ωpos : Set ℝ^[N] := {x ∈ (Ω : Set ℝ^[N]) | 0 < v x}
  have hS_m : MeasurableSet Ωpos_m :=
    Ω.isOpen.measurableSet.inter (measurableSet_lt measurable_const hv₀_m)
  have hloc_m : LocallyIntegrableOn (Ωpos_m.indicator a) Ω volume := by
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro k hkΩ hk
    exact (ha.integrableOn_compact_subset hkΩ hk).indicator hS_m
  refine locallyIntegrableOn_congr_ae hloc_m ?_
  filter_upwards [hv.ae_eq_mk, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  by_cases hpos : 0 < v₀ x
  · have hpos' : 0 < v x := by rwa [hx]
    rw [indicator_of_mem (s := Ωpos_m) ⟨hxΩ, hpos⟩, indicator_of_mem (s := Ωpos) ⟨hxΩ, hpos'⟩]
  · have hpos' : ¬ 0 < v x := by rwa [hx]
    rw [indicator_of_notMem (s := Ωpos_m) fun h ↦ hpos h.2,
      indicator_of_notMem (s := Ωpos) fun h ↦ hpos' h.2]

/-- **Generalized Kato inequality** for Carathéodory `p`-elliptic divergence subsolutions:
if `div A(x, ∇v) ≥ a` in `Ω`, then `v_+ = max v 0` satisfies
`div A(x, ∇v_+) ≥ 1_{Ω ∩ {v > 0}} a` in `Ω`. -/
theorem caratheodory_generalized_kato {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {v : ℝ^[N] → ℝ} {grad_v : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsub : IsCaratheodoryDivSubsol Ω A p v grad_v a) :
    IsCaratheodoryDivSubsol Ω A p (fun x ↦ max (v x) 0)
      ({x ∈ (Ω : Set ℝ^[N]) | 0 < v x}.indicator grad_v)
      ({x ∈ (Ω : Set ℝ^[N]) | 0 < v x}.indicator a) := by
  have hp1 : 1 ≤ p := hA.1.le
  set Ωpos : Set ℝ^[N] := {x ∈ (Ω : Set ℝ^[N]) | 0 < v x}
  have hv_m : AEStronglyMeasurable v (volume.restrict Ω) :=
    hsub.1.1.locallyIntegrableOn.aestronglyMeasurable
  have hloc_a : LocallyIntegrableOn (Ωpos.indicator a) Ω volume :=
    locallyIntegrableOn_indicator_of_aestronglyMeasurable_lt hv_m hsub.2.1
  have hpos_W1p : IsLocW1pOn p Ω (fun x ↦ max (v x) 0) (Ωpos.indicator grad_v) :=
    hsub.1.posPart hp1
  refine ⟨hpos_W1p, hloc_a, fun φ hφ ↦ ?_⟩
  obtain ⟨V₀, hV₀_open, hKV₀, hV₀Ω, hV₀c⟩ :=
    exists_open_between_and_isCompact_closure φ.hasCompactSupport Ω.isOpen φ.tsupport_subset
  let V : Opens ℝ^[N] := ⟨V₀, hV₀_open⟩
  have hVΩ : (V : Set ℝ^[N]) ⊆ Ω := subset_closure.trans hV₀Ω
  have hφ_grad_lp := memLp_gradient_testFunction (V := V) (ENNReal.ofReal p) φ
  have hA_gpos_intΩ := integrable_restrict_of_subset_eq_zero hVΩ
    (integrableOn_inner_caratheodory_of_memLp (hA.mono hVΩ) (hpos_W1p.2 V hV₀c hV₀Ω).2 hφ_grad_lp)
    fun x hx ↦ by
      have hnot : x ∉ tsupport (φ : ℝ^[N] → ℝ) := fun h ↦ hx (hKV₀ h)
      simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
  have ha_pos_intΩ : Integrable (fun x ↦ Ωpos.indicator a x * φ x) (volume.restrict Ω) := by
    have hsmul := (φ.integrable_smul hloc_a).integrableOn (s := (Ω : Set ℝ^[N]))
    rw [IntegrableOn] at hsmul
    simpa only [smul_eq_mul, mul_comm] using hsmul
  refine ⟨hA_gpos_intΩ, ha_pos_intΩ, ?_⟩
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  have hM₀_nn : 0 ≤ M₀ := (hφ 0).trans ((abs_of_nonneg (hφ 0)).symm.trans_le (hM₀ 0))
  obtain ⟨L_s, hL_s⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL_s_nn : 0 ≤ L_s := (norm_nonneg _).trans (hL_s 0)
  let Φ : ℕ → ℝ → ℝ := fun k t ↦ Real.smoothTransition (((k : ℝ) + 1) * t)
  have hΦ_cd : ∀ k, ContDiff ℝ 1 (Φ k) := fun k ↦
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.mul contDiff_id)
  have hΦ_deriv : ∀ k t, deriv (Φ k) t =
      ((k : ℝ) + 1) * deriv Real.smoothTransition (((k : ℝ) + 1) * t) := fun k t ↦ by
    have hder : HasDerivAt (Φ k)
        (deriv Real.smoothTransition (((k : ℝ) + 1) * t) * ((k : ℝ) + 1)) t :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable
        one_ne_zero (((k : ℝ) + 1) * t)).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).const_mul ((k : ℝ) + 1)))
    rw [hder.deriv, mul_comm]
  have hΦ_bdd : ∀ k t, |deriv (Φ k) t| ≤ ((k : ℝ) + 1) * L_s := fun k t ↦ by
    rw [hΦ_deriv k t, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hL_s _) (by positivity)
  have hΦ_deriv_nn : ∀ k t, 0 ≤ deriv (Φ k) t := fun k t ↦ by
    rw [hΦ_deriv k t]
    exact mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg
  have hΦ_01 : ∀ k t, 0 ≤ Φ k t ∧ Φ k t ≤ 1 := fun k t ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨hiA_v, hia_v, _⟩ := hsub.2.2 φ hφ
  have hA_g_intV := integrableOn_inner_caratheodory_of_memLp (hA.mono hVΩ)
    (hsub.1.2 V hV₀c hV₀Ω).2 (hsub.1.2 V hV₀c hV₀Ω).2
  have hstep : ∀ k : ℕ, ∫ x in Ω, Φ k (v x) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume ≤
      -∫ x in Ω, a x * (φ x * Φ k (v x)) ∂volume := fun k ↦ by
    have hbound : ∀ᵐ x ∂(volume.restrict (tsupport (φ : ℝ^[N] → ℝ))),
        0 ≤ φ x * Φ k (v x) ∧ φ x * Φ k (v x) ≤ M₀ :=
      Eventually.of_forall fun x ↦ ⟨mul_nonneg (hφ x) (hΦ_01 k (v x)).1,
        (mul_le_of_le_one_right (hφ x) (hΦ_01 k (v x)).2).trans
          ((abs_of_nonneg (hφ x)).symm.trans_le (hM₀ x))⟩
    obtain ⟨_, _, hle_k⟩ := caratheodory_subsol_test_cut_comp hA hsub
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
      (hΦ_cd k) (mul_nonneg (by positivity) hL_s_nn) (hΦ_bdd k) hbound
    have h1_int : Integrable (fun x ↦ (φ x * deriv (Φ k) (v x)) * ⟪A x (grad_v x), grad_v x⟫_ℝ)
        (volume.restrict Ω) := by
      have hv_meas : AEStronglyMeasurable (fun x ↦ φ x * deriv (Φ k) (v x)) (volume.restrict V) :=
        (φ.contDiff.continuous.aestronglyMeasurable.restrict).mul
          (((hΦ_cd k).continuous_deriv le_rfl).comp_aestronglyMeasurable
            (hv_m.mono_measure (Measure.restrict_mono hVΩ le_rfl)))
      have h1V : Integrable (fun x ↦ (φ x * deriv (Φ k) (v x)) * ⟪A x (grad_v x), grad_v x⟫_ℝ)
          (volume.restrict V) := by
        refine (hA_g_intV.norm.const_mul (M₀ * (((k : ℝ) + 1) * L_s))).mono'
          (hv_meas.mul hA_g_intV.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_mul, abs_of_nonneg (hφ x)]
        exact mul_le_mul ((abs_of_nonneg (hφ x)).symm.trans_le (hM₀ x))
          (hΦ_bdd k (v x)) (abs_nonneg _) hM₀_nn
      exact integrable_restrict_of_subset_eq_zero hVΩ h1V fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : ℝ^[N] → ℝ) := fun h ↦ hx (hKV₀ h)
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
    have h2_int : Integrable (fun x ↦ Φ k (v x) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ)
        (volume.restrict Ω) := by
      have hm : AEStronglyMeasurable
          (fun x ↦ Φ k (v x) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) (volume.restrict Ω) :=
        ((hΦ_cd k).continuous.comp_aestronglyMeasurable hv_m).mul hiA_v.aestronglyMeasurable
      refine hiA_v.norm.mono' hm (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_01 k (v x)).1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hΦ_01 k (v x)).2
    have hsplit : ∫ x in Ω, ⟪A x (grad_v x),
          φ x • (deriv (Φ k) (v x) • grad_v x) + Φ k (v x) • ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume =
        ∫ x in Ω, (φ x * deriv (Φ k) (v x)) * ⟪A x (grad_v x), grad_v x⟫_ℝ ∂volume +
          ∫ x in Ω, Φ k (v x) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume := by
      rw [← integral_add h1_int h2_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, mul_assoc]
    have h1_nn : 0 ≤ ∫ x in Ω,
        (φ x * deriv (Φ k) (v x)) * ⟪A x (grad_v x), grad_v x⟫_ℝ ∂volume := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hA.2.2.2.2] with x ⟨_, hbd⟩
      have hcoer : 0 ≤ ⟪A x (grad_v x), grad_v x⟫_ℝ := by
        rw [real_inner_comm]
        exact (mul_nonneg hA.2.1.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hbd (grad_v x)).1
      exact mul_nonneg (mul_nonneg (hφ x) (hΦ_deriv_nn k (v x))) hcoer
    rw [hsplit] at hle_k
    linarith
  have hΦ_tend : ∀ t : ℝ, Tendsto (fun k : ℕ ↦ Φ k t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · simp only [not_lt.mpr ht, ↓reduceIte]
      have hz : ∀ k : ℕ, Φ k t = 0 := fun k ↦
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
      simp_rw [hz]; exact tendsto_const_nhds
    · simp only [ht, ↓reduceIte]
      have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ ((k : ℝ) + 1) * t :=
        (Tendsto.atTop_mul_const ht (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds)).eventually_ge_atTop 1
      exact tendsto_const_nhds.congr'
        (hev.mono fun k hk ↦ (Real.smoothTransition.one_of_one_le hk).symm)
  have hL_tend : Tendsto (fun k ↦ ∫ x in Ω, Φ k (v x) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ
      ∂volume) atTop
      (𝓝 (∫ x in Ω, ⟪A x (Ωpos.indicator grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ‖)
      (fun k ↦ (((hΦ_cd k).continuous.comp_aestronglyMeasurable hv_m).mul
        hiA_v.aestronglyMeasurable))
      hiA_v.norm (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_01 k (v x)).1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hΦ_01 k (v x)).2
    · filter_upwards [hA.ae_zero, ae_restrict_mem Ω.isOpen.measurableSet] with x hA0 hxΩ
      have hmul : Tendsto (fun k ↦ Φ k (v x) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) atTop
          (𝓝 ((if 0 < v x then (1 : ℝ) else 0) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ)) :=
        (hΦ_tend (v x)).mul tendsto_const_nhds
      have hlim_eq : (if 0 < v x then (1 : ℝ) else 0) * ⟪A x (grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ =
          ⟪A x (Ωpos.indicator grad_v x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ := by
        by_cases hpos : 0 < v x
        · simp only [hpos, ↓reduceIte, one_mul]; rw [indicator_of_mem (s := Ωpos) ⟨hxΩ, hpos⟩]
        · simp only [hpos, ↓reduceIte, zero_mul]
          rw [indicator_of_notMem (s := Ωpos) fun h ↦ hpos h.2, hA0, inner_zero_left]
      rwa [hlim_eq] at hmul
  have hR_tend : Tendsto (fun k ↦ -∫ x in Ω, a x * (φ x * Φ k (v x)) ∂volume) atTop
      (𝓝 (-∫ x in Ω, Ωpos.indicator a x * φ x ∂volume)) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖a x * φ x‖)
      (fun k ↦ ?_) hia_v.norm (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · have hm : AEStronglyMeasurable (fun x ↦ (a x * φ x) * Φ k (v x)) (volume.restrict Ω) :=
        hia_v.aestronglyMeasurable.mul ((hΦ_cd k).continuous.comp_aestronglyMeasurable hv_m)
      simpa only [mul_assoc] using hm
    · rw [← mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_01 k (v x)).1, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hΦ_01 k (v x)).2
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      have hmul : Tendsto (fun k ↦ a x * (φ x * Φ k (v x))) atTop
          (𝓝 (a x * (φ x * if 0 < v x then (1 : ℝ) else 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul (hΦ_tend (v x)))
      have hlim_eq : a x * (φ x * if 0 < v x then (1 : ℝ) else 0) = Ωpos.indicator a x * φ x := by
        by_cases hpos : 0 < v x
        · simp only [hpos, ↓reduceIte, mul_one]; rw [indicator_of_mem (s := Ωpos) ⟨hxΩ, hpos⟩]
        · simp only [hpos, ↓reduceIte, mul_zero]
          rw [indicator_of_notMem (s := Ωpos) fun h ↦ hpos h.2, zero_mul]
      rwa [hlim_eq] at hmul
  exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall hstep)

/-- Constant-level truncation of a Carathéodory `p`-elliptic supersolution: if
`-div A(x, ∇u) ≥ a` in `Ω` and `ε : ℝ`, then `u_ε = min u ε` satisfies
`-div A(x, ∇u_ε) ≥ 1_{Ω ∩ {u < ε}} a` in `Ω`. -/
theorem caratheodory_supersol_min_const {N : ℕ} {Ω : Opens ℝ^[N]}
    {A : ℝ^[N] → ℝ^[N] → ℝ^[N]} {p C₁ C₂ : ℝ}
    (hA : IsCaratheodoryPElliptic (Ω : Set ℝ^[N]) A p C₁ C₂)
    {u : ℝ^[N] → ℝ} {grad_u : ℝ^[N] → ℝ^[N]} {a : ℝ^[N] → ℝ}
    (hsup : IsCaratheodoryEllipticSupersol Ω A p u grad_u a) (ε : ℝ) :
    IsCaratheodoryEllipticSupersol Ω A p (fun x ↦ min (u x) ε)
      ({x ∈ (Ω : Set ℝ^[N]) | u x < ε}.indicator grad_u)
      ({x ∈ (Ω : Set ℝ^[N]) | u x < ε}.indicator a) := by
  let S₁ : Set ℝ^[N] := {x ∈ (Ω : Set ℝ^[N]) | 0 < ε - u x}
  let S₂ : Set ℝ^[N] := {x ∈ (Ω : Set ℝ^[N]) | u x < ε}
  have hsub : IsCaratheodoryDivSubsol Ω (fun x ξ ↦ -A x (-ξ)) p (fun x ↦ ε - u x) (-grad_u) a := by
    have hshift := hsup.sub_const_supersol ε
    have hneg := isCaratheodoryEllipticSupersol_iff_divSubsol_neg.mp hshift
    exact hneg.congr_ae (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; ring)
      EventuallyEq.rfl EventuallyEq.rfl
  have hkato := caratheodory_generalized_kato hA.neg_symm hsub
  have hsup_trunc : IsCaratheodoryEllipticSupersol Ω A p
      (fun x ↦ -(max (ε - u x) 0) + ε) (-(S₁.indicator (-grad_u))) (S₁.indicator a) := by
    have hk2 : IsCaratheodoryDivSubsol Ω (fun x ξ ↦ -A x (-ξ)) p
        (fun x ↦ -(-(max (ε - u x) 0))) (-(-(S₁.indicator (-grad_u)))) (S₁.indicator a) := by
      simpa only [neg_neg] using hkato
    have hsup0 := isCaratheodoryEllipticSupersol_iff_divSubsol_neg.mpr hk2
    have hsup1 := hsup0.sub_const_supersol (-ε)
    simpa only [sub_neg_eq_add] using hsup1
  have hS : S₁ = S₂ := by ext x; simp [S₁, S₂, sub_pos]
  refine hsup_trunc.congr_ae (Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ by rw [hS])
  · dsimp only
    rcases le_total (u x) ε with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  · dsimp only [Pi.neg_apply]
    rw [hS]
    by_cases hx : x ∈ S₂
    · rw [indicator_of_mem (s := S₂) hx, Pi.neg_apply, neg_neg]
      exact (indicator_of_mem hx grad_u).symm
    · rw [indicator_of_notMem (s := S₂) hx, neg_zero]
      exact (indicator_of_notMem hx grad_u).symm

end KatoAndTruncation

end EllipticPDE

end
