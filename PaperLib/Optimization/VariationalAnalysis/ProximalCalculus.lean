module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Hilbert-Space Proximal Operators, Moreau Decomposition, and Proximal Point Convergence

Hilbert-space proximal calculus, Moreau's conjugate decomposition, $C^{1,1}$ smoothness of the
Moreau–Yosida envelope, Martinet–Rockafellar weak convergence of relaxed and exact proximal point
iterations, and block soft-thresholding of the Hilbert norm, built on `TauCeti.moreauYosida`,
`TauCeti.moreauYosidaResolvent`, `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`,
`VariationalAnalysis.infConv`, `IsFirmlyNonexpansive`, `IsCocoercive`, `krasnoselskiiMann`, and
`Metric.IsFejerMonotone`.

## Main declarations

- `VariationalAnalysis.IsProperPotential`, `VariationalAnalysis.proximalOp`,
  `VariationalAnalysis.mem_moreauYosidaResolvent_iff_mem_subdifferential`,
  `VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent`,
  `VariationalAnalysis.isFirmlyNonexpansive_proximalOp`,
  `VariationalAnalysis.fixedPoints_proximalOp`.
- `VariationalAnalysis.moreau_decomposition_proximalOp`,
  `VariationalAnalysis.toReal_moreauYosida_add_fenchelConjugate`,
  `VariationalAnalysis.hasGradientAt_toReal_moreauYosida`,
  `VariationalAnalysis.isCocoercive_gradient_toReal_moreauYosida`,
  `VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida`.
- `VariationalAnalysis.existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_proximalOp`,
  `VariationalAnalysis.existsUnique_tendsto_toWeakSpace_iterate_proximalOp`,
  `VariationalAnalysis.proximalOp_norm`.

## References

* Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, *Forward-Backward
  algorithms for weakly convex problems*, arXiv:2303.14021 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Proper potentials and the proximal operator -/

section ProperAndProximalDefs

/-- An extended-real functional $\varphi : E \to \overline{\mathbb{R}}$ is *proper* if it never
takes $-\infty$ and attains a value strictly below $+\infty$ at some point. -/
def IsProperPotential {E : Type*} (φ : E → EReal) : Prop := (∀ z, φ z ≠ ⊥) ∧ ∃ z₀, φ z₀ ≠ ⊤

/-- Definitional unfolding of `IsProperPotential`. -/
theorem isProperPotential_def {E : Type*} (φ : E → EReal) :
    IsProperPotential φ = ((∀ z, φ z ≠ ⊥) ∧ ∃ z₀, φ z₀ ≠ ⊤) := rfl

/-- Logical equivalence characterizing `IsProperPotential`. -/
@[simp, grind =] theorem isProperPotential_iff {E : Type*} {φ : E → EReal} :
    IsProperPotential φ ↔ (∀ z, φ z ≠ ⊥) ∧ ∃ z₀, φ z₀ ≠ ⊤ := Iff.rfl

/-- A proper potential never takes the value $-\infty$. -/
theorem IsProperPotential.ne_bot {E : Type*} {φ : E → EReal}
    (hφ : IsProperPotential φ) (z : E) : φ z ≠ ⊥ := hφ.1 z

/-- A proper potential has nonempty effective domain. -/
theorem IsProperPotential.exists_ne_top {E : Type*} {φ : E → EReal}
    (hφ : IsProperPotential φ) : ∃ z₀, φ z₀ ≠ ⊤ := hφ.2

/-- On any nontrivial type $E$, there exists a non-constant proper potential. -/
theorem exists_nontrivial_isProperPotential (E : Type*) [Nontrivial E] :
    ∃ (φ : E → EReal) (a b : E), a ≠ b ∧ φ a ≠ φ b ∧ IsProperPotential φ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨charIndicator {a}, a, b, hab, by simp [hab.symm], charIndicator_ne_bot {a}, a, by simp⟩

/-- On any nontrivial type $E$, there exists a non-constant non-proper functional. -/
theorem exists_nontrivial_not_isProperPotential (E : Type*) [Nontrivial E] :
    ∃ (φ : E → EReal) (a b : E), a ≠ b ∧ φ a ≠ φ b ∧ ¬ IsProperPotential φ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  refine ⟨fun z ↦ if z = a then 0 else ⊥, a, b, hab, by simp [hab.symm], ?_⟩
  rintro ⟨hbot, -⟩; exact hbot b (by simp [hab.symm])

/-- Unconstrained Fermat optimality rule for proper potentials over $(E, F, B)$:
$0 \in \partial_B \varphi(x)$ if and only if $x$ globally minimizes $\varphi$. -/
theorem zero_mem_subdifferential_iff_isMinOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {φ : E → EReal}
    (hφ : IsProperPotential φ) {x : E} :
    (0 : F) ∈ TauCeti.subdifferential B φ x ↔ IsMinOn φ Set.univ x := by
  rw [TauCeti.mem_subdifferential_iff, isMinOn_univ_iff]
  refine ⟨fun h z ↦ by simpa using h.2.2 z, fun hmin ↦ ⟨hφ.ne_bot x, ?_, fun z ↦ ?_⟩⟩
  · obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top; exact ne_top_of_le_ne_top hz₀ (hmin z₀)
  · simpa using hmin z

/-- The *proximal operator* $\mathrm{prox}_{\tau \varphi} : H \to H$ selecting an element of
$J_\tau \varphi(x)$ when nonempty and returning $x$ otherwise. -/
noncomputable def proximalOp {H : Type*} [PseudoEMetricSpace H]
    (φ : H → EReal) (τ : ℝ≥0) (x : H) : H := by
  classical exact if h : (TauCeti.moreauYosidaResolvent φ τ x).Nonempty then h.some else x

/-- Definitional unfolding of `proximalOp`. -/
theorem proximalOp_def {H : Type*} [PseudoEMetricSpace H] (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    proximalOp φ τ x =
      (by classical exact if h : (TauCeti.moreauYosidaResolvent φ τ x).Nonempty then h.some else x)
    := rfl

/-- When $J_\tau \varphi(x)$ is nonempty, `proximalOp φ τ x` belongs to $J_\tau \varphi(x)$. -/
theorem proximalOp_mem_moreauYosidaResolvent_of_nonempty {H : Type*} [PseudoEMetricSpace H]
    {φ : H → EReal} {τ : ℝ≥0} {x : H} (h : (TauCeti.moreauYosidaResolvent φ τ x).Nonempty) :
    proximalOp φ τ x ∈ TauCeti.moreauYosidaResolvent φ τ x := by
  rw [proximalOp_def]; classical simp only [h, ↓reduceDIte]; exact h.some_mem

/-- If $J_\tau \varphi(x) = \{p\}$, then $\mathrm{prox}_{\tau \varphi}(x) = p$. -/
theorem proximalOp_eq_of_moreauYosidaResolvent_eq_singleton {H : Type*} [PseudoEMetricSpace H]
    {φ : H → EReal} {τ : ℝ≥0} {x p : H} (h : TauCeti.moreauYosidaResolvent φ τ x = {p}) :
    proximalOp φ τ x = p := by
  have hmem := proximalOp_mem_moreauYosidaResolvent_of_nonempty (h ▸ singleton_nonempty p)
  rwa [h, mem_singleton_iff] at hmem

/-- For any proper potential $\varphi$, $\varphi(\mathrm{prox}_{\tau \varphi}(x)) \neq -\infty$. -/
theorem apply_proximalOp_ne_bot {H : Type*} [PseudoEMetricSpace H] {φ : H → EReal}
    (hφ : IsProperPotential φ) (τ : ℝ≥0) (x : H) : φ (proximalOp φ τ x) ≠ ⊥ :=
  hφ.ne_bot (proximalOp φ τ x)

/-- Global infimum preservation: $\inf_{x} e_\tau \varphi(x) = \inf_{x} \varphi(x)$. -/
theorem iInf_moreauYosida {X : Type*} [PseudoEMetricSpace X] (φ : X → EReal) (τ : ℝ≥0) :
    (⨅ x, TauCeti.moreauYosida φ τ x) = ⨅ x, φ x :=
  le_antisymm (iInf_mono fun x ↦ TauCeti.moreauYosida_le_self φ τ x)
    (le_iInf fun _ ↦ TauCeti.le_moreauYosida_iff.2 fun y _ ↦
      (iInf_le φ y).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)))

/-- On a pseudometric space, $e_\tau \varphi(x) \neq +\infty$ for proper $\varphi$ ($\tau > 0$). -/
theorem moreauYosida_ne_top {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {τ : ℝ≥0}
    (hφ : IsProperPotential φ) (hτ : 0 < τ) (x : X) : TauCeti.moreauYosida φ τ x ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  have hle := TauCeti.moreauYosida_le φ τ (x := x) (y := z₀) (edist_ne_top x z₀)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z₀] at hle
  exact ne_top_of_le_ne_top (EReal.add_ne_top hz₀ (EReal.coe_ne_top _)) hle

end ProperAndProximalDefs

/-! ### Resolvent–subdifferential equivalence and envelope convexity -/

section EnvelopeInfConv

/-- On any seminormed additive commutative group, $e_\tau \varphi$ ($\tau > 0$) coincides with
the infimal convolution $\varphi \mathbin{\square} \frac{\|\cdot\|^2}{2\tau}$. -/
theorem moreauYosida_eq_infConv {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) {τ : ℝ≥0} (hτ : 0 < τ) :
    TauCeti.moreauYosida φ τ = infConv φ (fun z ↦ ((‖z‖ ^ 2 / (2 * τ) : ℝ) : EReal)) := by
  ext x; rw [TauCeti.moreauYosida_eq_iInf, infConv_apply]
  exact iInf_congr fun y ↦ by rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_eq_norm]

private lemma convex_epigraph_norm_sq_div {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ≥0} (hτ : 0 < τ) :
    Convex ℝ {q : E × ℝ | ((‖q.1‖ ^ 2 / (2 * τ) : ℝ) : EReal) ≤ q.2} := by
  have hτ_pos : (0 : ℝ) < 2 * τ := by have := NNReal.coe_pos.2 hτ; positivity
  have hconv_on : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ ^ 2 / (2 * τ)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
    calc ‖a • x + b • y‖ ^ 2 / (2 * τ) ≤ (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) / (2 * τ) := by gcongr
      _ = a * (‖x‖ ^ 2 / (2 * τ)) + b * (‖y‖ ^ 2 / (2 * τ)) := by ring
  convert hconv_on.convex_epigraph using 1; ext ⟨z, r⟩; simp [EReal.coe_le_coe_iff]

/-- On any real seminormed space, if $\varphi > -\infty$ has convex real epigraph and $\tau > 0$,
then $e_\tau \varphi$ has convex real epigraph. -/
theorem convex_epigraph_moreauYosida {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {τ : ℝ≥0} (hbot : ∀ z, φ z ≠ ⊥)
    (hconv : Convex ℝ {q : E × ℝ | φ q.1 ≤ q.2}) (hτ : 0 < τ) :
    Convex ℝ {q : E × ℝ | TauCeti.moreauYosida φ τ q.1 ≤ q.2} := by
  rw [moreauYosida_eq_infConv φ hτ]
  exact convex_epigraph_infConv hbot (fun _ ↦ EReal.coe_ne_bot _) hconv
    (convex_epigraph_norm_sq_div hτ)

end EnvelopeInfConv
section InnerProductSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {τ : ℝ≥0}

/-- Every $p \in H$ with $\tau^{-1}(x - p) \in \partial \varphi(p)$ ($\tau > 0$) belongs to
$J_\tau \varphi(x)$. -/
theorem mem_moreauYosidaResolvent_of_mem_subdifferential {x p : H} (hτ : 0 < τ)
    (hsub : (τ : ℝ)⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ H) φ p) :
    p ∈ TauCeti.moreauYosidaResolvent φ τ x := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne (φ z) ⊤ with hz_top | hz_top
  · rw [hz_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hz_top
  rw [innerₗ_apply_apply, real_inner_smul_right] at hineq
  have hpol : ‖x - z‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪z - p, x - p⟫_ℝ + ‖z - p‖ ^ 2 := by
    rw [show x - z = (x - p) - (z - p) by abel, norm_sub_sq_real (x - p) (z - p), real_inner_comm]
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have h1 : -(2 * ⟪z - p, x - p⟫_ℝ) / (2 * τ) ≤ (‖x - z‖ ^ 2 - ‖x - p‖ ^ 2) / (2 * τ) := by
    gcongr; linarith [sq_nonneg ‖z - p‖]
  have h2 : -(2 * ⟪z - p, x - p⟫_ℝ) / (2 * τ) = -((τ : ℝ)⁻¹ * ⟪z - p, x - p⟫_ℝ) := by
    field_simp [hτ_pos.ne']
  rw [h2, sub_div] at h1
  rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hsub),
    ← EReal.coe_toReal hz_top (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hsub z),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- On a real inner product space, if $\varphi > -\infty$ has convex real epigraph and nonempty
effective domain ($\tau > 0$), then $p \in J_\tau \varphi(x) \implies \tau^{-1}(x - p) \in
\partial \varphi(p)$. -/
theorem mem_subdifferential_of_mem_moreauYosidaResolvent {x p : H} (hτ : 0 < τ)
    (hbot : ∀ z, φ z ≠ ⊥) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (hp : p ∈ TauCeti.moreauYosidaResolvent φ τ x) :
    (τ : ℝ)⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ H) φ p := by
  obtain ⟨z₀, hz₀⟩ := hdom
  have hp_top : φ p ≠ ⊤ := fun hpt ↦ by
    have hmin0 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hp z₀
    rw [hpt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hmin0
    exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _) hmin0
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot hp_top).2
    fun z hz ↦ ?_
  rw [innerₗ_apply_apply, real_inner_smul_right]; have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hstep {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
      (φ p).toReal + (τ : ℝ)⁻¹ * ⟪z - p, x - p⟫_ℝ ≤
        (φ z).toReal + t * ‖z - p‖ ^ 2 / (2 * τ) := by
    set w : H := (1 - t) • p + t • z
    have hcomb := TauCeti.le_coe_of_convex_epigraph hconv hp_top hz
      (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    have hminw := (TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hp w).trans
      (add_le_add_left hcomb _)
    conv_lhs at hminw => rw [← EReal.coe_toReal hp_top (hbot p)]
    rw [dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hminw
    have hnorm : ‖x - w‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * t * ⟪z - p, x - p⟫_ℝ + t ^ 2 * ‖z - p‖ ^ 2 := by
      rw [show x - w = (x - p) - t • (z - p) by dsimp only [w]; module,
        norm_sub_sq_real (x - p) (t • (z - p)), real_inner_smul_right,
        real_inner_comm (x - p) (z - p), norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]; ring
    have hmul : 0 ≤ t * ((φ z).toReal - (φ p).toReal - (τ : ℝ)⁻¹ * ⟪z - p, x - p⟫_ℝ +
        t * ‖z - p‖ ^ 2 / (2 * τ)) := by
      have hcalc : (1 - t) * (φ p).toReal + t * (φ z).toReal + ‖x - w‖ ^ 2 / (2 * τ) -
          ((φ p).toReal + ‖x - p‖ ^ 2 / (2 * τ)) =
            t * ((φ z).toReal - (φ p).toReal - (τ : ℝ)⁻¹ * ⟪z - p, x - p⟫_ℝ +
              t * ‖z - p‖ ^ 2 / (2 * τ)) := by rw [hnorm]; field_simp [hτ_pos.ne']; ring
      linarith
    linarith [nonneg_of_mul_nonneg_right hmul ht0]
  by_contra! hgt; set δ : ℝ := (φ p).toReal + (τ : ℝ)⁻¹ * ⟪z - p, x - p⟫_ℝ - (φ z).toReal
  have hδ : 0 < δ := sub_pos.2 hgt; set t : ℝ := min (1 / 2) (δ * τ / (‖z - p‖ ^ 2 + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (mul_pos hδ hτ_pos) (by positivity))
  have hle2 : t * (‖z - p‖ ^ 2 + 1) ≤ δ * τ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hle3 : t * ‖z - p‖ ^ 2 ≤ δ * τ := by nlinarith
  have ht_bound : t * ‖z - p‖ ^ 2 / (2 * τ) ≤ δ / 2 :=
    (by gcongr : t * ‖z - p‖ ^ 2 / (2 * τ) ≤ (δ * τ) / (2 * τ)).trans_eq
      (by field_simp [hτ_pos.ne'])
  linarith [hstep ht0 ((min_le_left _ _).trans_lt (by norm_num))]

/-- **Subdifferential characterization of the Moreau–Yosida resolvent**:
$p \in J_\tau \varphi(x) \iff \tau^{-1}(x - p) \in \partial \varphi(p)$. -/
theorem mem_moreauYosidaResolvent_iff_mem_subdifferential {x p : H} (hτ : 0 < τ)
    (hbot : ∀ z, φ z ≠ ⊥) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) :
    p ∈ TauCeti.moreauYosidaResolvent φ τ x ↔
      (τ : ℝ)⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ H) φ p :=
  ⟨mem_subdifferential_of_mem_moreauYosidaResolvent hτ hbot hconv hdom,
    mem_moreauYosidaResolvent_of_mem_subdifferential hτ⟩

/-- On any real inner product space, $J_\tau \varphi(x)$ ($\tau > 0$) has at most one element
whenever $\varphi > -\infty$ has convex real epigraph and nonempty effective domain. -/
theorem subsingleton_moreauYosidaResolvent (hτ : 0 < τ)
    (hbot : ∀ z, φ z ≠ ⊥) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hdom : ∃ z₀, φ z₀ ≠ ⊤) (x : H) :
    (TauCeti.moreauYosidaResolvent φ τ x).Subsingleton := fun p₁ hp₁ p₂ hp₂ ↦ by
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (mem_subdifferential_of_mem_moreauYosidaResolvent hτ hbot hconv hdom hp₁)
    (mem_subdifferential_of_mem_moreauYosidaResolvent hτ hbot hconv hdom hp₂)
  rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right,
    real_inner_smul_right] at hmono
  have hinner := le_of_mul_le_mul_left hmono (inv_pos.2 (NNReal.coe_pos.2 hτ))
  have hid : ⟪p₂ - p₁, x - p₂⟫_ℝ - ⟪p₂ - p₁, x - p₁⟫_ℝ = -‖p₂ - p₁‖ ^ 2 := by
    rw [← inner_sub_right, show (x - p₂) - (x - p₁) = -(p₂ - p₁) by abel,
      inner_neg_right, real_inner_self_eq_norm_sq]
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (p₂ - p₁)]))).symm

/-- On a real inner product space, $e_\tau \varphi(x) \neq -\infty$ for proper, convex,
lower-semicontinuous $\varphi$ and $\tau > 0$. -/
theorem moreauYosida_ne_bot (hφ : IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (hτ : 0 < τ) (x : H) : TauCeti.moreauYosida φ τ x ≠ ⊥ := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top; set r₀ : ℝ := (φ z₀).toReal
  have hlt₀ : ((r₀ - 1 : ℝ) : EReal) < φ z₀ := by
    rw [← EReal.coe_toReal hz₀ (hφ.ne_bot z₀), EReal.coe_lt_coe_iff]; dsimp only [r₀]; linarith
  obtain ⟨ℓ, c, hminor, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hφ.ne_bot hlt₀
  set B : ℝ := ℓ x + c - (τ : ℝ) * ‖ℓ‖ ^ 2 / 2
  have hB_le : (B : EReal) ≤ TauCeti.moreauYosida φ τ x := by
    refine TauCeti.le_moreauYosida_iff.2 fun z _ ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, dist_eq_norm]
    have hnorm : |ℓ (z - x)| ≤ ‖ℓ‖ * ‖x - z‖ := by
      simpa only [Real.norm_eq_abs, norm_sub_rev] using ℓ.le_opNorm (z - x)
    have hℓz : ℓ x - ‖ℓ‖ * ‖x - z‖ ≤ ℓ z := by
      have heq : ℓ z = ℓ x + ℓ (z - x) := by rw [← map_add, add_sub_cancel]
      linarith [neg_abs_le (ℓ (z - x))]
    have hdiv : 0 ≤ (‖x - z‖ - (τ : ℝ) * ‖ℓ‖) ^ 2 / (2 * τ) := by positivity
    have hexp : (‖x - z‖ - (τ : ℝ) * ‖ℓ‖) ^ 2 / (2 * τ) =
        ‖x - z‖ ^ 2 / (2 * τ) - ‖ℓ‖ * ‖x - z‖ + (τ : ℝ) * ‖ℓ‖ ^ 2 / 2 := by
      field_simp [hτ_pos.ne']; ring
    refine (?_ : (B : EReal) ≤ ((ℓ z + c : ℝ) : EReal) + _).trans (add_le_add_left (hminor z) _)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [B]; linarith
  exact fun hb ↦ EReal.coe_ne_bot B (le_bot_iff.1 (hB_le.trans_eq hb))

/-- Convexity of the finite real-valued Moreau–Yosida envelope $x \mapsto \mathrm{re}(e_\tau
\varphi(x))$ on a real inner product space. -/
theorem convexOn_toReal_moreauYosida (hφ : IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    ConvexOn ℝ Set.univ (fun x ↦ (TauCeti.moreauYosida φ τ x).toReal) := by
  have hdom : {x : H | TauCeti.moreauYosida φ τ x ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall (moreauYosida_ne_top hφ hτ)
  exact hdom ▸ TauCeti.convexOn_toReal (convex_epigraph_moreauYosida hφ.ne_bot hconv hτ)
    (moreauYosida_ne_bot hφ hconv hlsc hτ)

end InnerProductSubdiff

/-! ### Hilbert-space existence, firm nonexpansiveness, and Moreau decomposition -/

section HilbertProximalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

section ConjugateRegularity

variable (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
  (hlsc : LowerSemicontinuous φ)
include hφ hconv hlsc

/-- **Properness of the Legendre–Fenchel conjugate** on a Hilbert space. -/
theorem isProperPotential_fenchelConjugate_innerₗ :
    IsProperPotential (TauCeti.fenchelConjugate (innerₗ H) φ) := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  refine ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ H) hz₀, ?_⟩; by_contra htop; push Not at htop
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hφ.ne_bot
  refine hφ.ne_bot z₀ ?_
  rw [← hbiconj, show TauCeti.fenchelConjugate (innerₗ H) φ = ⊤ from funext htop]
  exact TauCeti.fenchelConjugate_top (innerₗ H) z₀

/-- Joint properness, epigraphical convexity, and lower semicontinuity of $\varphi^\star$. -/
theorem fenchelConjugate_innerₗ_regularity :
    IsProperPotential (TauCeti.fenchelConjugate (innerₗ H) φ) ∧
      Convex ℝ {q : H × ℝ | TauCeti.fenchelConjugate (innerₗ H) φ q.1 ≤ q.2} ∧
      LowerSemicontinuous (TauCeti.fenchelConjugate (innerₗ H) φ) :=
  ⟨isProperPotential_fenchelConjugate_innerₗ hφ hconv hlsc,
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) φ,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ⟩

end ConjugateRegularity
section StepCalculus

variable {τ : ℝ≥0} (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
  (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
include hφ hconv hlsc hτ

private lemma exists_mem_moreauYosidaResolvent (x : H) :
    ∃ p : H, p ∈ TauCeti.moreauYosidaResolvent φ τ x := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set m : ℝ := (TauCeti.moreauYosida φ τ x).toReal
  have hm_eq : (m : EReal) = TauCeti.moreauYosida φ τ x :=
    EReal.coe_toReal (moreauYosida_ne_top hφ hτ x) (moreauYosida_ne_bot hφ hconv hlsc hτ x)
  have hex_seq (n : ℕ) : ∃ y : H,
      φ y ≠ ⊤ ∧ (φ y).toReal + ‖x - y‖ ^ 2 / (2 * τ) < m + 1 / (n + 1 : ℝ) := by
    have hlt : TauCeti.moreauYosida φ τ x < ((m + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
      rw [← hm_eq, EReal.coe_lt_coe_iff]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    rw [TauCeti.moreauYosida_eq_iInf, iInf_lt_iff] at hlt; obtain ⟨y, hy⟩ := hlt
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_eq_norm] at hy
    have hy_top : φ y ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hy
      exact EReal.coe_ne_top _ (top_le_iff.1 hy.le)
    rw [← EReal.coe_toReal hy_top (hφ.ne_bot y), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
    exact ⟨y, hy_top, hy⟩
  classical
  let z : ℕ → H := fun n ↦ (hex_seq n).choose
  have hz_top (n : ℕ) : φ (z n) ≠ ⊤ := (hex_seq n).choose_spec.1
  have hz_real (n : ℕ) : (φ (z n)).toReal + ‖x - z n‖ ^ 2 / (2 * τ) < m + 1 / (n + 1 : ℝ) :=
    (hex_seq n).choose_spec.2
  have hm_le_real {y : H} (hy : φ y ≠ ⊤) : m ≤ (φ y).toReal + ‖x - y‖ ^ 2 / (2 * τ) := by
    have hle := TauCeti.moreauYosida_le φ τ (x := x) (y := y) (edist_ne_top x y)
    rwa [← hm_eq, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_eq_norm,
      ← EReal.coe_toReal hy (hφ.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hpair (n k : ℕ) :
      ‖z n - z k‖ ^ 2 ≤ 4 * (τ : ℝ) * (1 / (n + 1 : ℝ) + 1 / (k + 1 : ℝ)) := by
    set mid : H := (1 / 2 : ℝ) • z n + (1 / 2 : ℝ) • z k
    have hcomb := TauCeti.le_coe_of_convex_epigraph hconv (hz_top n) (hz_top k)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_top : φ mid ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    have hmid_φ : (φ mid).toReal ≤ ((φ (z n)).toReal + (φ (z k)).toReal) / 2 := by
      rw [← EReal.coe_toReal hmid_top (hφ.ne_bot mid), EReal.coe_le_coe_iff] at hcomb; linarith
    have hdiv_par : ‖x - mid‖ ^ 2 / (2 * τ) + ‖z n - z k‖ ^ 2 / (8 * τ) =
        (‖x - z n‖ ^ 2 / (2 * τ) + ‖x - z k‖ ^ 2 / (2 * τ)) / 2 := by
      have hu : (x - z n) + (x - z k) = (2 : ℝ) • (x - mid) := by dsimp only [mid]; module
      have h1 := norm_add_sq_real (x - z n) (x - z k)
      have h2 := norm_sub_sq_real (x - z n) (x - z k)
      rw [hu, norm_smul, Real.norm_ofNat, mul_pow] at h1
      rw [show (x - z n) - (x - z k) = z k - z n by abel, norm_sub_rev (z k) (z n)] at h2
      field_simp [hτ_pos.ne']; linarith
    have hbound8 : ‖z n - z k‖ ^ 2 / (8 * τ) ≤ (1 / (n + 1 : ℝ) + 1 / (k + 1 : ℝ)) / 2 := by
      linarith [hm_le_real hmid_top, hz_real n, hz_real k]
    have hmul8 := mul_le_mul_of_nonneg_left hbound8 (show (0 : ℝ) ≤ 8 * τ by positivity)
    have hlhs : (8 * (τ : ℝ)) * (‖z n - z k‖ ^ 2 / (8 * τ)) = ‖z n - z k‖ ^ 2 := by
      field_simp [hτ_pos.ne']
    linarith
  have hcauchy : CauchySeq z := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (τ : ℝ) / ε ^ 2); refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hn_le : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hk_le : 1 / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).1 (hN.trans (show (N : ℝ) < N + 1 by linarith))
    have hN_lt : 8 * (τ : ℝ) / (N + 1 : ℝ) < ε ^ 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    have hsq_lt : ‖z n - z k‖ ^ 2 < ε ^ 2 :=
      (hpair n k).trans_lt <| (by gcongr : _ ≤ 4 * (τ : ℝ) * (1 / (N + 1 : ℝ) +
        1 / (N + 1 : ℝ))).trans_lt (by ring_nf at hN_lt ⊢; exact hN_lt)
    rw [dist_eq_norm]; nlinarith [norm_nonneg (z n - z k)]
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨p, TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.2 ⟨edist_ne_top x p,
    le_antisymm ?_ (TauCeti.moreauYosida_le φ τ (edist_ne_top x p))⟩⟩
  rw [← hm_eq, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p, dist_eq_norm]
  by_contra! hgt; set qp : ℝ := ‖x - p‖ ^ 2 / (2 * τ)
  have hqp_lim : Tendsto (fun n ↦ ‖x - z n‖ ^ 2 / (2 * τ)) atTop (𝓝 qp) :=
    ((((continuous_const.sub continuous_id).norm.pow 2).div_const _).tendsto p).comp hp_lim
  obtain ⟨r, ε, hε, hr_lt, hr_eq⟩ : ∃ r ε : ℝ, 0 < ε ∧ (r : EReal) < φ p ∧ r + qp = m + ε := by
    rcases eq_or_ne (φ p) ⊤ with hpt | hpt
    · exact ⟨m - qp + 1, 1, zero_lt_one, hpt ▸ EReal.coe_lt_top _, by ring⟩
    · set sp : ℝ := (φ p).toReal; have hsp := EReal.coe_toReal hpt (hφ.ne_bot p)
      rw [← hsp, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hgt
      exact ⟨(sp + (m - qp)) / 2, (sp + qp - m) / 2, by linarith,
        by rw [← hsp, EReal.coe_lt_coe_iff]; linarith, by ring⟩
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < ε / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε); filter_upwards [eventually_ge_atTop N] with n hn
    have h2 : 3 < (n + 1 : ℝ) * ε :=
      (div_lt_iff₀ hε).1 (hN.trans_le (by exact_mod_cast le_trans hn (Nat.le_succ n)))
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hev_φ : ∀ᶠ n in atTop, (r : EReal) < φ (z n) := hp_lim (hlsc p r hr_lt)
  obtain ⟨n, hn_φ, hn_q, hn_inv⟩ :=
    (hev_φ.and (((tendsto_order.1 hqp_lim).1 (qp - ε / 3) (by linarith)).and hev_n)).exists
  rw [← EReal.coe_toReal (hz_top n) (hφ.ne_bot (z n)), EReal.coe_lt_coe_iff] at hn_φ
  linarith [hz_real n]

/-- **Existence and uniqueness of the Moreau–Yosida resolvent in Hilbert space**. -/
theorem existsUnique_mem_moreauYosidaResolvent (x : H) :
    ∃! p : H, p ∈ TauCeti.moreauYosidaResolvent φ τ x :=
  let ⟨p, hp⟩ := exists_mem_moreauYosidaResolvent hφ hconv hlsc hτ x
  ⟨p, hp, fun _ hy ↦ subsingleton_moreauYosidaResolvent hτ hφ.ne_bot hconv hφ.exists_ne_top x hy hp⟩

/-- On a Hilbert space, $\mathrm{prox}_{\tau \varphi}(x) \in J_\tau \varphi(x)$. -/
theorem proximalOp_mem_moreauYosidaResolvent (x : H) :
    proximalOp φ τ x ∈ TauCeti.moreauYosidaResolvent φ τ x :=
  proximalOp_mem_moreauYosidaResolvent_of_nonempty
    (exists_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)

/-- On a Hilbert space, $J_\tau \varphi(x) = \{\mathrm{prox}_{\tau \varphi}(x)\}$. -/
theorem moreauYosidaResolvent_eq_singleton_proximalOp (x : H) :
    TauCeti.moreauYosidaResolvent φ τ x = {proximalOp φ τ x} := by
  have hprox := proximalOp_mem_moreauYosidaResolvent hφ hconv hlsc hτ x
  ext y; rw [mem_singleton_iff]
  exact ⟨fun hy ↦ subsingleton_moreauYosidaResolvent hτ hφ.ne_bot hconv hφ.exists_ne_top x hy hprox,
    fun h ↦ h ▸ hprox⟩

/-- Characterization of $\mathrm{prox}_{\tau \varphi}(x)$ via membership in $J_\tau \varphi(x)$. -/
theorem eq_proximalOp_iff_mem_moreauYosidaResolvent {x p : H} :
    p = proximalOp φ τ x ↔ p ∈ TauCeti.moreauYosidaResolvent φ τ x := by
  rw [moreauYosidaResolvent_eq_singleton_proximalOp hφ hconv hlsc hτ x, mem_singleton_iff]

/-- **Subdifferential resolvent characterization of the proximal operator**. -/
theorem eq_proximalOp_iff_mem_subdifferential {x p : H} :
    p = proximalOp φ τ x ↔ (τ : ℝ)⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ H) φ p := by
  rw [eq_proximalOp_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hτ hφ.ne_bot hconv hφ.exists_ne_top]

/-- Euler–Lagrange subgradient inclusion for $\mathrm{prox}_{\tau \varphi}(x)$. -/
theorem smul_sub_proximalOp_mem_subdifferential (x : H) :
    (τ : ℝ)⁻¹ • (x - proximalOp φ τ x) ∈
      TauCeti.subdifferential (innerₗ H) φ (proximalOp φ τ x) :=
  (eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc hτ).mp rfl

/-- The potential value $\varphi(\mathrm{prox}_{\tau \varphi}(x))$ is strictly below $+\infty$. -/
theorem apply_proximalOp_ne_top (x : H) : φ (proximalOp φ τ x) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ x)

/-- Exact attainment of the Moreau–Yosida envelope at $\mathrm{prox}_{\tau \varphi}(x)$. -/
theorem moreauYosida_eq_apply_proximalOp_add (x : H) :
    TauCeti.moreauYosida φ τ x =
      φ (proximalOp φ τ x) + ((‖x - proximalOp φ τ x‖ ^ 2 / (2 * τ) : ℝ) : EReal) := by
  have hmem := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (proximalOp_mem_moreauYosidaResolvent hφ hconv hlsc hτ x)).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm] at hmem; exact hmem.symm

/-- Real-valued evaluation formula for the Moreau–Yosida envelope at $x \in H$. -/
theorem toReal_moreauYosida_eq (x : H) :
    (TauCeti.moreauYosida φ τ x).toReal =
      (φ (proximalOp φ τ x)).toReal + ‖x - proximalOp φ τ x‖ ^ 2 / (2 * τ) := by
  have heq := moreauYosida_eq_apply_proximalOp_add hφ hconv hlsc hτ x
  have hp_top := apply_proximalOp_ne_top hφ hconv hlsc hτ x
  conv_lhs => rw [heq, ← EReal.coe_toReal hp_top (apply_proximalOp_ne_bot hφ τ x), ← EReal.coe_add]
  exact EReal.toReal_coe _

/-- **Firm nonexpansiveness of the proximal operator** $\mathrm{prox}_{\tau \varphi}$. -/
theorem isFirmlyNonexpansive_proximalOp : IsFirmlyNonexpansive (proximalOp φ τ) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]; intro x y
  set px := proximalOp φ τ x; set py := proximalOp φ τ y
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ y)
    (smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ x)
  rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right,
    real_inner_smul_right] at hmono
  have hinner := le_of_mul_le_mul_left hmono (inv_pos.2 (NNReal.coe_pos.2 hτ))
  have hid : ⟪px - py, x - px⟫_ℝ - ⟪px - py, y - py⟫_ℝ = ⟪px - py, x - y⟫_ℝ - ‖px - py‖ ^ 2 := by
    rw [← inner_sub_right, show (x - px) - (y - py) = (x - y) - (px - py) by abel,
      inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Firm nonexpansiveness of the proximal complement $I - \mathrm{prox}_{\tau \varphi}$. -/
theorem isFirmlyNonexpansive_id_sub_proximalOp :
    IsFirmlyNonexpansive (fun x ↦ x - proximalOp φ τ x) :=
  isFirmlyNonexpansive_sub_id_iff.mpr (isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ)

/-- Nonexpansiveness ($1$-Lipschitz continuity) of $\mathrm{prox}_{\tau \varphi}$. -/
theorem lipschitzWith_one_proximalOp : LipschitzWith 1 (proximalOp φ τ) :=
  (isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ).lipschitzWith_one

/-- Monotonicity of the proximal operator $\mathrm{prox}_{\tau \varphi}$. -/
theorem isMonotoneOperator_proximalOp : IsMonotoneOperator (proximalOp φ τ) :=
  (isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ).isMonotoneOperator

/-- Fixed points of $\mathrm{prox}_{\tau \varphi}$ coincide with zeros of $\partial \varphi$. -/
theorem proximalOp_eq_self_iff_zero_mem_subdifferential {x : H} :
    proximalOp φ τ x = x ↔ (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ x := by
  rw [eq_comm, eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc hτ, sub_self, smul_zero]

/-- Fixed points of $\mathrm{prox}_{\tau \varphi}$ coincide with global minimizers of $\varphi$. -/
theorem proximalOp_eq_self_iff_isMinOn {x : H} : proximalOp φ τ x = x ↔ IsMinOn φ Set.univ x :=
  (proximalOp_eq_self_iff_zero_mem_subdifferential hφ hconv hlsc hτ).trans
    (zero_mem_subdifferential_iff_isMinOn (innerₗ H) hφ)

/-- **Three-way fixed-point optimality equivalence** for $\mathrm{prox}_{\tau \varphi}(x)$. -/
theorem proximalOp_eq_self_tfae (x : H) :
    List.TFAE [proximalOp φ τ x = x, (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ x,
      IsMinOn φ Set.univ x] := by
  refine List.tfae_of_forall (b := proximalOp φ τ x = x) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (proximalOp_eq_self_iff_zero_mem_subdifferential hφ hconv hlsc hτ).symm
  · exact (proximalOp_eq_self_iff_isMinOn hφ hconv hlsc hτ).symm

/-- The fixed-point set of $\mathrm{prox}_{\tau \varphi}$ equals $\arg\min_H \varphi$. -/
theorem fixedPoints_proximalOp :
    Function.fixedPoints (proximalOp φ τ) = {x : H | IsMinOn φ Set.univ x} :=
  Set.ext fun _ ↦ proximalOp_eq_self_iff_isMinOn hφ hconv hlsc hτ

/-! ### Moreau's conjugate decomposition and $C^{1,1}$ smoothness of the Moreau envelope -/

private lemma eq_proximalOp_fenchelConjugate_inv (x : H) :
    (τ : ℝ)⁻¹ • (x - proximalOp φ τ x) =
      proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) := by
  have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  set p := proximalOp φ τ x; set q := (τ : ℝ)⁻¹ • (x - p)
  have hp_sub : p ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) φ) q := by
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H)
        (smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ x)
  rw [eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_fenchelConjugate_innerₗ hφ hconv hlsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) φ)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ) (inv_pos.2 hτ)]
  have hp_eq : ((τ⁻¹ : ℝ≥0) : ℝ)⁻¹ • ((τ : ℝ)⁻¹ • x - q) = p := by
    dsimp only [q]; rw [NNReal.coe_inv, inv_inv, ← smul_sub, smul_smul, mul_inv_cancel₀ hτ_ne,
      one_smul, sub_sub_cancel]
  rwa [hp_eq]

/-- **Moreau's proximal decomposition** at step size $\tau > 0$. -/
theorem moreau_decomposition_proximalOp (x : H) :
    x = proximalOp φ τ x +
      (τ : ℝ) • proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹ ((τ : ℝ)⁻¹ • x) := by
  rw [← eq_proximalOp_fenchelConjugate_inv hφ hconv hlsc hτ x, smul_smul,
    mul_inv_cancel₀ (NNReal.coe_pos.2 hτ).ne', one_smul, add_sub_cancel]

/-- **Moreau's envelope decomposition**: $\mathrm{re}(e_\tau \varphi(x)) +
\mathrm{re}(e_{\tau^{-1}} \varphi^\star(\tau^{-1} x)) = \frac{\|x\|^2}{2\tau}$. -/
theorem toReal_moreauYosida_add_fenchelConjugate (x : H) :
    (TauCeti.moreauYosida φ τ x).toReal +
        (TauCeti.moreauYosida (TauCeti.fenchelConjugate (innerₗ H) φ) τ⁻¹
          ((τ : ℝ)⁻¹ • x)).toReal = ‖x‖ ^ 2 / (2 * τ) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set φs := TauCeti.fenchelConjugate (innerₗ H) φ
  set p := proximalOp φ τ x; set q := proximalOp φs τ⁻¹ ((τ : ℝ)⁻¹ • x)
  have hq_eq : (τ : ℝ)⁻¹ • (x - p) = q := eq_proximalOp_fenchelConjugate_inv hφ hconv hlsc hτ x
  have hxp : x - p = (τ : ℝ) • q := by
    rw [← hq_eq, smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul]
  have hxq : (τ : ℝ)⁻¹ • x - q = (τ : ℝ)⁻¹ • p := by rw [← hq_eq, smul_sub, sub_sub_cancel]
  have hfy : (φ p).toReal + (φs q).toReal = ⟪p, q⟫_ℝ := by
    simpa only [innerₗ_apply_apply] using
      TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H)
        (hq_eq ▸ smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ x)
  have hx_norm : ‖x‖ ^ 2 = ‖p‖ ^ 2 + 2 * (τ : ℝ) * ⟪p, q⟫_ℝ + (τ : ℝ) ^ 2 * ‖q‖ ^ 2 := by
    conv_lhs => rw [moreau_decomposition_proximalOp hφ hconv hlsc hτ x]
    rw [norm_add_sq_real p ((τ : ℝ) • q), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hτ_pos.le, mul_pow]; ring
  rw [toReal_moreauYosida_eq hφ hconv hlsc hτ x,
    toReal_moreauYosida_eq (isProperPotential_fenchelConjugate_innerₗ hφ hconv hlsc)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) φ)
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ) (inv_pos.2 hτ) ((τ : ℝ)⁻¹ • x)]
  change (φ p).toReal + ‖x - p‖ ^ 2 / (2 * τ) +
    ((φs q).toReal + ‖(τ : ℝ)⁻¹ • x - q‖ ^ 2 / (2 * ((τ⁻¹ : ℝ≥0) : ℝ))) = ‖x‖ ^ 2 / (2 * τ)
  rw [hxp, hxq, NNReal.coe_inv, norm_smul, norm_smul, Real.norm_of_nonneg hτ_pos.le,
    Real.norm_of_nonneg (inv_nonneg.2 hτ_pos.le), mul_pow, mul_pow, hx_norm]
  field_simp [hτ_pos.ne']; linear_combination 2 * (τ : ℝ) * hfy

/-- Global minimizer preservation for $\mathrm{re}(e_\tau \varphi)$ and $\varphi$. -/
theorem isMinOn_toReal_moreauYosida_iff {x : H} :
    IsMinOn (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal) Set.univ x ↔ IsMinOn φ Set.univ x := by
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ isMinOn_univ_iff.2 fun y ↦ ?_⟩
  · rw [← proximalOp_eq_self_iff_isMinOn hφ hconv hlsc hτ]; set p := proximalOp φ τ x
    have hMx := toReal_moreauYosida_eq hφ hconv hlsc hτ x
    have hMp_le := EReal.toReal_le_toReal (TauCeti.moreauYosida_le_self φ τ p)
      (moreauYosida_ne_bot hφ hconv hlsc hτ p) (apply_proximalOp_ne_top hφ hconv hlsc hτ x)
    have hdiv_nonpos : ‖x - p‖ ^ 2 / (2 * τ) ≤ 0 := by
      dsimp only [p] at *; linarith [isMinOn_univ_iff.mp hmin p]
    have hτ_pos : (0 : ℝ) < 2 * τ := by have := NNReal.coe_pos.2 hτ; positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv_nonpos hτ_pos.le
    have hsimp : (2 * (τ : ℝ)) * (‖x - p‖ ^ 2 / (2 * τ)) = ‖x - p‖ ^ 2 := by
      field_simp [hτ_pos.ne']
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - p)]))).symm
  · have hpx : proximalOp φ τ x = x := (proximalOp_eq_self_iff_isMinOn hφ hconv hlsc hτ).mpr hmin
    have hMx : (TauCeti.moreauYosida φ τ x).toReal = (φ x).toReal := by
      have h := toReal_moreauYosida_eq hφ hconv hlsc hτ x
      rw [hpx, sub_self, norm_zero] at h; ring_nf at h; exact h
    have hMy := toReal_moreauYosida_eq hφ hconv hlsc hτ y
    have hφ_le := EReal.toReal_le_toReal (isMinOn_univ_iff.mp hmin (proximalOp φ τ y))
      (hφ.ne_bot x) (apply_proximalOp_ne_top hφ hconv hlsc hτ y)
    linarith [show (0 : ℝ) ≤ ‖y - proximalOp φ τ y‖ ^ 2 / (2 * τ) by positivity]

/-- Equality of global minimizer sets $\arg\min_H \mathrm{re}(e_\tau \varphi) = \arg\min_H
\varphi$. -/
theorem setOf_isMinOn_toReal_moreauYosida :
    {x : H | IsMinOn (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal) Set.univ x} =
      {x : H | IsMinOn φ Set.univ x} :=
  Set.ext fun _ ↦ isMinOn_toReal_moreauYosida_iff hφ hconv hlsc hτ

private lemma isCocoercive_smul_sub_proximalOp :
    IsCocoercive (τ : ℝ) (fun z : H ↦ (τ : ℝ)⁻¹ • (z - proximalOp φ τ z)) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hc1 := isFirmlyNonexpansive_iff_isCocoercive_one.mp
    (isFirmlyNonexpansive_id_sub_proximalOp hφ hconv hlsc hτ)
  rw [isCocoercive_iff] at hc1 ⊢; intro x y
  set sx := x - proximalOp φ τ x; set sy := y - proximalOp φ τ y
  rw [← smul_sub (τ : ℝ)⁻¹ sx sy, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ_pos.le),
    mul_pow, real_inner_smul_left]
  have hcoef : (τ : ℝ) * (((τ : ℝ)⁻¹) ^ 2 * ‖sx - sy‖ ^ 2) =
      (τ : ℝ)⁻¹ * (1 * ‖sx - sy‖ ^ 2) := by field_simp [hτ_pos.ne']
  rw [hcoef]; exact mul_le_mul_of_nonneg_left (hc1 x y) (inv_nonneg.2 hτ_pos.le)

private lemma toReal_moreauYosida_sub_le (x y : H) :
    (TauCeti.moreauYosida φ τ y).toReal - (TauCeti.moreauYosida φ τ x).toReal -
        ⟪(τ : ℝ)⁻¹ • (x - proximalOp φ τ x), y - x⟫_ℝ ≤ ‖y - x‖ ^ 2 / (2 * τ) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; set px := proximalOp φ τ x
  have hle_ereal := TauCeti.moreauYosida_le φ τ (x := y) (y := px) (edist_ne_top y px)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ y px, dist_eq_norm,
    ← EReal.coe_toReal (apply_proximalOp_ne_top hφ hconv hlsc hτ x)
      (apply_proximalOp_ne_bot hφ τ x), ← EReal.coe_add] at hle_ereal
  have hMy_le : (TauCeti.moreauYosida φ τ y).toReal ≤ (φ px).toReal + ‖y - px‖ ^ 2 / (2 * τ) := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hle_ereal (moreauYosida_ne_bot hφ hconv hlsc hτ y)
        (EReal.coe_ne_top _)
  have hMx := toReal_moreauYosida_eq hφ hconv hlsc hτ x
  have hdiv : (‖y - px‖ ^ 2 - ‖x - px‖ ^ 2) / (2 * τ) =
      ⟪(τ : ℝ)⁻¹ • (x - px), y - x⟫_ℝ + ‖y - x‖ ^ 2 / (2 * τ) := by
    have hnorm : ‖y - px‖ ^ 2 - ‖x - px‖ ^ 2 = 2 * ⟪x - px, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      rw [show y - px = (x - px) + (y - x) by abel, norm_add_sq_real (x - px) (y - x)]; ring
    rw [hnorm, real_inner_smul_left]; field_simp [hτ_pos.ne']
  linarith [show (TauCeti.moreauYosida φ τ y).toReal - (TauCeti.moreauYosida φ τ x).toReal ≤
    (‖y - px‖ ^ 2 - ‖x - px‖ ^ 2) / (2 * τ) by rw [sub_div]; dsimp only [px] at *; linarith]

/-- **Fréchet differentiability and gradient formula of the Moreau–Yosida envelope**:
$\nabla M_\tau(x) = \tau^{-1}(x - \mathrm{prox}_{\tau \varphi}(x))$. -/
theorem hasGradientAt_toReal_moreauYosida (x : H) :
    HasGradientAt (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal)
      ((τ : ℝ)⁻¹ • (x - proximalOp φ τ x)) x := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set M : H → ℝ := fun z ↦ (TauCeti.moreauYosida φ τ z).toReal
  set g : H → H := fun z ↦ (τ : ℝ)⁻¹ • (z - proximalOp φ τ z)
  have hmono := (isCocoercive_smul_sub_proximalOp hφ hconv hlsc hτ).isMonotoneOperator hτ_pos.le
  have hsand (y : H) : |M y - M x - ⟪g x, y - x⟫_ℝ| ≤ (2 * (τ : ℝ))⁻¹ * ‖y - x‖ ^ 2 := by
    have hupper := toReal_moreauYosida_sub_le hφ hconv hlsc hτ x y
    have hswap := toReal_moreauYosida_sub_le hφ hconv hlsc hτ y x
    rw [norm_sub_rev x y] at hswap
    have hgyx : ⟪g y, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ - ⟪g y - g x, y - x⟫_ℝ := by
      rw [show x - y = -(y - x) by abel, inner_neg_right, inner_sub_left]; ring
    have hdiv_eq : ‖y - x‖ ^ 2 / (2 * τ) = (2 * (τ : ℝ))⁻¹ * ‖y - x‖ ^ 2 := by ring
    exact abs_le.2 ⟨by linarith [hmono y x], by linarith⟩
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  set C : ℝ := (2 * (τ : ℝ))⁻¹; have hC : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hc hC)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy; rw [Real.norm_eq_abs]
  calc |M y - M x - ⟪g x, y - x⟫_ℝ| ≤ C * ‖y - x‖ ^ 2 := hsand y
    _ = (C * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right (((lt_div_iff₀' hC).1 hy).le) (norm_nonneg _)

/-- Pointwise formula for `gradient` of the real Moreau–Yosida envelope. -/
theorem gradient_toReal_moreauYosida (x : H) :
    gradient (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal) x =
      (τ : ℝ)⁻¹ • (x - proximalOp φ τ x) :=
  (hasGradientAt_toReal_moreauYosida hφ hconv hlsc hτ x).gradient

/-- **$\tau$-cocoercivity of the Moreau envelope gradient** $\nabla M_\tau$. -/
theorem isCocoercive_gradient_toReal_moreauYosida :
    IsCocoercive (τ : ℝ) (gradient (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal)) := by
  rw [funext (gradient_toReal_moreauYosida hφ hconv hlsc hτ)]
  exact isCocoercive_smul_sub_proximalOp hφ hconv hlsc hτ

/-- **$\tau^{-1}$-Lipschitz continuity ($C^{1,1}$ smoothness) of the Moreau envelope gradient**. -/
theorem lipschitzWith_gradient_toReal_moreauYosida :
    LipschitzWith τ⁻¹ (gradient (fun z ↦ (TauCeti.moreauYosida φ τ z).toReal)) := by
  have hlip := (isCocoercive_gradient_toReal_moreauYosida hφ hconv hlsc hτ).lipschitzWith
    (NNReal.coe_pos.2 hτ)
  rwa [← NNReal.coe_inv, Real.toNNReal_coe] at hlip

end StepCalculus
section UnitStepDecomposition

variable (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
  (hlsc : LowerSemicontinuous φ)
include hφ hconv hlsc

/-- Unit-step ($\tau = 1$) Moreau proximal decomposition. -/
theorem moreau_decomposition_proximalOp_one (x : H) :
    x = proximalOp φ 1 x + proximalOp (TauCeti.fenchelConjugate (innerₗ H) φ) 1 x := by
  simpa using moreau_decomposition_proximalOp hφ hconv hlsc zero_lt_one x

/-- Unit-step ($\tau = 1$) Moreau envelope decomposition. -/
theorem toReal_moreauYosida_add_fenchelConjugate_one (x : H) :
    (TauCeti.moreauYosida φ 1 x).toReal +
        (TauCeti.moreauYosida (TauCeti.fenchelConjugate (innerₗ H) φ) 1 x).toReal =
      ‖x‖ ^ 2 / 2 := by
  simpa using toReal_moreauYosida_add_fenchelConjugate hφ hconv hlsc zero_lt_one x

end UnitStepDecomposition
end HilbertProximalCalculus

/-! ### Martinet–Rockafellar proximal point convergence and block soft-thresholding -/

section ProximalPointConvergence

/-- Reflection rescaling of Krasnoselskii–Mann iterations: iterating $T$ with schedule $\alpha_n$
coincides with iterating $2T - I$ with halved schedule $\alpha_n / 2$. -/
theorem krasnoselskiiMann_two_smul_sub_id {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (α : ℕ → ℝ) (x₀ : F) :
    krasnoselskiiMann T α x₀ =
      krasnoselskiiMann (fun x ↦ (2 : ℝ) • T x - x) (fun n ↦ α n / 2) x₀ := by
  ext n; induction n with
  | zero => rw [krasnoselskiiMann_zero, krasnoselskiiMann_zero]
  | succ n ih => rw [krasnoselskiiMann_succ, krasnoselskiiMann_succ, ← ih]; module

private lemma krasnoselskiiMann_const_one {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : F → F) (x₀ : F) (n : ℕ) : krasnoselskiiMann T (fun _ ↦ 1) x₀ n = T^[n] x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [krasnoselskiiMann_succ, sub_self, zero_smul, zero_add, one_smul, ih,
      Function.iterate_succ_apply']

private lemma fixedPoints_two_smul_sub_id {F : Type*} [AddCommGroup F] [Module ℝ F] (T : F → F) :
    Function.fixedPoints (fun x ↦ (2 : ℝ) • T x - x) = Function.fixedPoints T := by
  ext z; change (2 : ℝ) • T z - z = z ↔ T z = z
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; module⟩
  have h2 : (2 : ℝ) • (T z - z) = 0 := by
    calc (2 : ℝ) • (T z - z) = ((2 : ℝ) • T z - z) - z := by module
      _ = 0 := by rw [h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

private lemma not_summable_mul_two_sub_of_mul_one_sub {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc 0 1) (hdiv : ¬ Summable (fun n ↦ α n * (1 - α n))) :
    ¬ Summable (fun n ↦ α n * (2 - α n)) := fun hsum ↦ hdiv <|
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hα n).1 (sub_nonneg.2 (hα n).2))
    (fun n ↦ mul_le_mul_of_nonneg_left (by linarith) (hα n).1) hsum

private lemma not_summable_const_one_two_sub :
    ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (2 - 1)) := fun hsum ↦ by
  have hlim := hsum.tendsto_atTop_zero
  simp only [show (1 : ℝ) * (2 - 1) = 1 by norm_num] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ : ℝ≥0} (hφ : IsProperPotential φ)
  (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
include hφ hconv hlsc hτ

private lemma isFejerMonotone_krasnoselskiiMann_proximalOp {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc 0 1) (x₀ : H) :
    Metric.IsFejerMonotone {z : H | IsMinOn φ Set.univ z}
      (krasnoselskiiMann (proximalOp φ τ) α x₀) := by
  have hR_lip := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ)
  have hf := isFejerMonotone_fixedPoints_krasnoselskiiMann hR_lip
    (μ := fun n ↦ α n / 2) (fun n ↦ div_nonneg (hα n).1 zero_le_two)
    (fun n ↦ by linarith [(hα n).2]) x₀
  rwa [← krasnoselskiiMann_two_smul_sub_id (proximalOp φ τ) α x₀, fixedPoints_two_smul_sub_id,
    fixedPoints_proximalOp hφ hconv hlsc hτ] at hf

/-- **Asymptotic regularity of relaxed proximal point iterations**. -/
theorem tendsto_norm_sub_krasnoselskiiMann_proximalOp {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc 0 1)
    (hdiv : ¬ Summable (fun n ↦ α n * (2 - α n))) (hmin : ∃ z, IsMinOn φ Set.univ z) (x₀ : H) :
    Tendsto (fun n ↦ ‖krasnoselskiiMann (proximalOp φ τ) α x₀ n -
      proximalOp φ τ (krasnoselskiiMann (proximalOp φ τ) α x₀ n)‖) atTop (𝓝 0) := by
  set T := proximalOp φ τ; set R : H → H := fun x ↦ (2 : ℝ) • T x - x
  have hR_lip := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ)
  have hβ_div : ¬ Summable (fun n ↦ (α n / 2) * (1 - α n / 2)) := fun hsum ↦ hdiv <|
    (hsum.mul_left 4).congr fun n ↦ by ring
  have hfix_R : (Function.fixedPoints R).Nonempty := by
    rw [fixedPoints_two_smul_sub_id, fixedPoints_proximalOp hφ hconv hlsc hτ]
    obtain ⟨z₀, hz₀⟩ := hmin; exact ⟨z₀, hz₀⟩
  have hlim_R := tendsto_norm_sub_krasnoselskiiMann_zero hR_lip
    (fun n ↦ div_nonneg (hα n).1 zero_le_two) (fun n ↦ by linarith [(hα n).2]) hβ_div x₀ hfix_R
  rw [← krasnoselskiiMann_two_smul_sub_id T α x₀] at hlim_R
  have hhalf := hlim_R.const_mul (2⁻¹ : ℝ); rw [mul_zero] at hhalf
  refine hhalf.congr fun n ↦ ?_; set un := krasnoselskiiMann T α x₀ n
  rw [show un - R un = (2 : ℝ) • (un - T un) by dsimp only [R]; module, norm_smul, Real.norm_ofNat]
  ring

/-- **Martinet–Rockafellar weak convergence of relaxed proximal point iterations** to a unique
global minimizer $u_\star \in \arg\min_H \varphi$. -/
theorem existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_proximalOp {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc 0 1) (hdiv : ¬ Summable (fun n ↦ α n * (2 - α n)))
    (hmin : ∃ z, IsMinOn φ Set.univ z) (x₀ : H) :
    ∃! u_star : H, IsMinOn φ Set.univ u_star ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (krasnoselskiiMann (proximalOp φ τ) α x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H u_star)) := by
  obtain ⟨z₀, hz₀⟩ := hmin
  have hres := tendsto_norm_sub_krasnoselskiiMann_proximalOp hφ hconv hlsc hτ hα hdiv ⟨z₀, hz₀⟩ x₀
  refine Metric.IsFejerMonotone.existsUnique_mem_and_tendsto_toWeakSpace ⟨z₀, hz₀⟩
    (isFejerMonotone_krasnoselskiiMann_proximalOp hφ hconv hlsc hτ hα x₀) fun ν hν z hweak ↦ ?_
  exact (proximalOp_eq_self_iff_isMinOn hφ hconv hlsc hτ).mp
    (isFixedPt_of_tendsto_toWeakSpace_of_tendsto_sub_zero
      (lipschitzWith_one_proximalOp hφ hconv hlsc hτ) hweak (hres.comp hν.tendsto_atTop)).eq

/-- Asymptotic regularity of Krasnoselskii–Mann proximal sequences under
$\sum_{n=0}^\infty \alpha_n(1 - \alpha_n) = +\infty$. -/
theorem tendsto_norm_sub_krasnoselskiiMann_proximalOp_of_mul_one_sub {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc 0 1) (hdiv : ¬ Summable (fun n ↦ α n * (1 - α n)))
    (hmin : ∃ z, IsMinOn φ Set.univ z) (x₀ : H) :
    Tendsto (fun n ↦ ‖krasnoselskiiMann (proximalOp φ τ) α x₀ n -
      proximalOp φ τ (krasnoselskiiMann (proximalOp φ τ) α x₀ n)‖) atTop (𝓝 0) :=
  tendsto_norm_sub_krasnoselskiiMann_proximalOp hφ hconv hlsc hτ hα
    (not_summable_mul_two_sub_of_mul_one_sub hα hdiv) hmin x₀

/-- Weak convergence of Krasnoselskii–Mann proximal sequences under
$\sum_{n=0}^\infty \alpha_n(1 - \alpha_n) = +\infty$. -/
theorem existsUnique_tendsto_toWeakSpace_proximalOp_of_mul_one_sub {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc 0 1) (hdiv : ¬ Summable (fun n ↦ α n * (1 - α n)))
    (hmin : ∃ z, IsMinOn φ Set.univ z) (x₀ : H) :
    ∃! u_star : H, IsMinOn φ Set.univ u_star ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (krasnoselskiiMann (proximalOp φ τ) α x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H u_star)) :=
  existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_proximalOp hφ hconv hlsc hτ hα
    (not_summable_mul_two_sub_of_mul_one_sub hα hdiv) hmin x₀

/-- **Asymptotic regularity of the exact proximal point algorithm**. -/
theorem tendsto_norm_sub_iterate_proximalOp (hmin : ∃ z, IsMinOn φ Set.univ z) (x₀ : H) :
    Tendsto (fun n ↦ ‖(proximalOp φ τ)^[n] x₀ - proximalOp φ τ ((proximalOp φ τ)^[n] x₀)‖)
      atTop (𝓝 0) := by
  simpa only [krasnoselskiiMann_const_one] using
    tendsto_norm_sub_krasnoselskiiMann_proximalOp hφ hconv hlsc hτ
      (α := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) not_summable_const_one_two_sub hmin x₀

/-- **Martinet–Rockafellar weak convergence of the exact proximal point algorithm**. -/
theorem existsUnique_tendsto_toWeakSpace_iterate_proximalOp
    (hmin : ∃ z, IsMinOn φ Set.univ z) (x₀ : H) :
    ∃! v_star : H, IsMinOn φ Set.univ v_star ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H ((proximalOp φ τ)^[n] x₀))
        atTop (𝓝 (toWeakSpace ℝ H v_star)) := by
  simpa only [krasnoselskiiMann_const_one] using
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_proximalOp hφ hconv hlsc hτ
      (α := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) not_summable_const_one_two_sub hmin x₀

end ProximalPointConvergence

/-! ### Block soft-thresholding of the Hilbert norm -/

section BlockSoftThresholding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {τ : ℝ≥0}

private lemma convex_epigraph_coe_norm :
    Convex ℝ {q : H × ℝ | ((‖q.1‖ : ℝ) : EReal) ≤ q.2} := by
  have hconv_on : ConvexOn ℝ Set.univ (fun z : H ↦ ‖z‖) := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (norm_add_le _ _).trans_eq <| by
      simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
  convert hconv_on.convex_epigraph using 1; ext ⟨z, r⟩; simp [EReal.coe_le_coe_iff]

/-- Closed-form Moreau–Yosida resolvent of the Hilbert norm $z \mapsto \|z\|$ ($\tau > 0$). -/
theorem moreauYosidaResolvent_norm (hτ : 0 < τ) (x : H) :
    TauCeti.moreauYosidaResolvent (fun z : H ↦ (‖z‖ : EReal)) τ x =
      {if ‖x‖ ≤ τ then 0 else (1 - (τ : ℝ) / ‖x‖) • x} := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p : H := if ‖x‖ ≤ τ then 0 else (1 - (τ : ℝ) / ‖x‖) • x
  have hsub : (τ : ℝ)⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) norm]; intro z; rw [innerₗ_apply_apply]
    by_cases hx : ‖x‖ ≤ τ
    · have hp : p = 0 := by simp [p, hx]
      rw [hp, norm_zero, zero_add, sub_zero, sub_zero, real_inner_smul_right]
      have hle := (real_inner_le_norm z x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg z))
      calc (τ : ℝ)⁻¹ * ⟪z, x⟫_ℝ ≤ (τ : ℝ)⁻¹ * (‖z‖ * τ) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hτ_pos.le)
        _ = ‖z‖ := by field_simp [hτ_pos.ne']
    · have hp : p = (1 - (τ : ℝ) / ‖x‖) • x := by simp [p, hx]
      have hlt : (τ : ℝ) < ‖x‖ := not_le.1 hx; have hx_pos : 0 < ‖x‖ := hτ_pos.trans hlt
      have hp_norm : ‖p‖ = ‖x‖ - τ := by
        rw [hp, norm_smul, Real.norm_of_nonneg (sub_pos.2 ((div_lt_one hx_pos).2 hlt)).le]
        field_simp [hx_pos.ne']
      have hg : (τ : ℝ)⁻¹ • (x - p) = ‖x‖⁻¹ • x := by
        rw [show x - p = ((τ : ℝ) / ‖x‖) • x by rw [hp]; module, smul_smul]; congr 1
        field_simp [hτ_pos.ne', hx_pos.ne']
      have hpg : ⟪p, ‖x‖⁻¹ • x⟫_ℝ = ‖p‖ := by
        rw [hp_norm, hp, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hx_pos.ne']
      rw [hg, inner_sub_left, hpg, add_sub_cancel, real_inner_smul_right]
      calc ‖x‖⁻¹ * ⟪z, x⟫_ℝ ≤ ‖x‖⁻¹ * (‖z‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm z x) (inv_nonneg.2 hx_pos.le)
        _ = ‖z‖ := by field_simp [hx_pos.ne']
  have hp_mem := mem_moreauYosidaResolvent_of_mem_subdifferential hτ hsub
  have hsubsing := subsingleton_moreauYosidaResolvent (φ := fun z : H ↦ (‖z‖ : EReal)) hτ
    (fun _ ↦ EReal.coe_ne_bot _) convex_epigraph_coe_norm ⟨0, EReal.coe_ne_top _⟩ x
  ext y; rw [mem_singleton_iff]; exact ⟨fun hy ↦ hsubsing hy hp_mem, fun h ↦ h ▸ hp_mem⟩

/-- **Block soft-thresholding of the Hilbert norm** ($\tau > 0$). -/
theorem proximalOp_norm (hτ : 0 < τ) (x : H) :
    proximalOp (fun z : H ↦ (‖z‖ : EReal)) τ x =
      if ‖x‖ ≤ τ then 0 else (1 - (τ : ℝ) / ‖x‖) • x :=
  proximalOp_eq_of_moreauYosidaResolvent_eq_singleton (moreauYosidaResolvent_norm hτ x)

/-- Dead-zone vanishing of block soft-thresholding when $\|x\| \le \tau$ ($\tau > 0$). -/
theorem proximalOp_norm_of_norm_le (hτ : 0 < τ) {x : H} (hx : ‖x‖ ≤ τ) :
    proximalOp (fun z : H ↦ (‖z‖ : EReal)) τ x = 0 := by simp [proximalOp_norm hτ x, hx]

/-- Radial shrinkage formula for block soft-thresholding when $\|x\| > \tau$ ($\tau > 0$). -/
theorem proximalOp_norm_of_lt_norm (hτ : 0 < τ) {x : H} (hx : (τ : ℝ) < ‖x‖) :
    proximalOp (fun z : H ↦ (‖z‖ : EReal)) τ x = (1 - (τ : ℝ) / ‖x‖) • x := by
  simp [proximalOp_norm hτ x, not_le.2 hx]

end BlockSoftThresholding

end VariationalAnalysis

end
