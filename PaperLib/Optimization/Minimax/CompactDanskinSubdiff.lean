/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Convex.MaxAffineEnvelope
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Compact Danskin Subdifferential, Weighted-Sum Calculus, and Constrained Convex Optimality

Coordinate-free nonsmooth convex subdifferential calculus and constrained first-order optimality on
real inner product spaces, combining `TauCeti.subdifferential`, `Optimization.normalCone`, and
Moreau–Rockafellar sum rules:

1. **Constrained convex minimization (Pshenichnyi–Rockafellar)**: exact equivalences between
   `IsMinOn f X x₀` and `0 ∈ ∂f(x₀) + N_X(x₀)` (plus existential and two-summand forms).
2. **Nonnegative scaling and finite weighted sums**: exact subdifferentials of `c * f` (`0 ≤ c`)
   and `∑ ω, p ω * f ω x`, plus zero-weight support congruence.
3. **Compact Danskin / Hiriart-Urruty–Lemaréchal subdifferential theorem**: supremum envelope
   `Optimization.supEnvelope` and active set `Optimization.activeSupSet` over a nonempty compact
   parameter space, with exact convex-hull subdifferential equality in finite dimensions.
4. **Expectation-envelope specialization**: subdifferential and constrained optimality equivalence
   for worst-case finite-scenario expectations `g x + sup_{p ∈ P} ∑ ω, p ω * Q ω x`.
5. **Parametric partial-minimization convexity**: convexity preservation under `IsLeast` and
   compact `sInf` partial minimization.
6. **Witnesses and sharpness (internal)**: a compact-interval kink witness on
   `EuclideanSpace ℝ (Fin 2)` and a noncompact parameter-set counterexample showing compactness of
   `P` is indispensable.

## Main declarations

* `Optimization.isMinOn_iff_zero_mem_subdifferential_add_erealIndicator`,
  `Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone`,
  `Optimization.isMinOn_iff_exists_neg_mem_normalCone`,
  `Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional`,
  `Optimization.isMinOn_iff_exists_neg_mem_normalCone_of_finiteDimensional`,
  `Optimization.isMinOn_add_iff_zero_mem_subdifferential_add_normalCone`,
  `Optimization.isMinOn_add_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional`.
* `Optimization.subdifferential_innerₗ_const_mul_pos`,
  `Optimization.subdifferential_innerₗ_const_mul`, `Optimization.convexOn_finset_sum_mul`,
  `Optimization.subdifferential_innerₗ_finset_sum_mul`,
  `Optimization.subdifferential_innerₗ_sum_mul`,
  `Optimization.subdifferential_innerₗ_sum_mul_of_finiteDimensional`,
  `Optimization.weightedSubdifferential_congr_of_ne_zero`,
  `Optimization.weightedSubdifferential_congr_of_ne_zero_of_finiteDimensional`.
* `Optimization.supEnvelope`, `Optimization.activeSupSet`, `Optimization.le_supEnvelope`,
  `Optimization.supEnvelope_le_iff`, `Optimization.exists_mem_supEnvelope_eq`,
  `Optimization.nonempty_activeSupSet`, `Optimization.isCompact_activeSupSet`,
  `Optimization.mem_activeSupSet_iff_isMaxOn`, `Optimization.convexOn_supEnvelope`,
  `Optimization.continuous_supEnvelope`,
  `Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull`.
* `Optimization.subdifferential_innerₗ_supEnvelope_sum_mul_eq`,
  `Optimization.isMinOn_add_supEnvelope_sum_mul_iff`.
* `Optimization.convexOn_of_isLeast_partialMin`, `Optimization.isLeast_sInf_partialMin`,
  `Optimization.convexOn_sInf_partialMin`.

## References

* Hamed Rahimian, Guzin Bayraksan, Tito Homem-de-Mello, *Effective Scenarios in Multistage
  Distributionally Robust Optimization with a Focus on Total Variation Distance*,
  arXiv:2109.06791 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Optimization

/-! ### Private epigraph, filter, and separation helpers -/

section PrivateHelpers

private lemma convex_epigraph_erealIndicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) : Convex ℝ {p : E × ℝ | erealIndicator X p.1 ≤ p.2} := by
  classical
  have heq : {p : E × ℝ | erealIndicator X p.1 ≤ p.2} =
      {p : E × ℝ | (if p.1 ∈ X then ((0 : ℝ) : EReal) else ⊤) ≤ p.2} := by
    ext p; by_cases hp : p.1 ∈ X <;> simp [hp]
  rw [heq]
  exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := X) (u := fun _ ↦ (0 : ℝ))).1
    (convexOn_const 0 hX)

private lemma qualification_of_continuousAt_coe {H : Type*} [TopologicalSpace H]
    {g : H → EReal} {f : H → ℝ} {x₀ : H}
    (hgx₀ : g x₀ ≠ ⊤) (hcont : ContinuousAt f x₀) :
    ∃ z₀ : H, g z₀ ≠ ⊤ ∧ (f z₀ : EReal) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (f w : EReal) ≤ M :=
  ⟨x₀, hgx₀, EReal.coe_ne_top (f x₀), f x₀ + 1,
    (hcont.eventually (isOpen_Iio.mem_nhds (lt_add_one (f x₀)))).mono fun _ hw ↦
      EReal.coe_le_coe_iff.2 hw.le⟩

private lemma subdifferential_innerₗ_add_coe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) {x₀ : H} (hg_cont : ContinuousAt g x₀) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ((f x + g x : ℝ) : EReal)) x₀ =
      TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ +
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (g x : EReal)) x₀ := by
  have hsum : (fun x ↦ ((f x + g x : ℝ) : EReal)) =
      (fun x ↦ (f x : EReal)) + (fun x ↦ (g x : EReal)) := funext fun x ↦ EReal.coe_add (f x) (g x)
  rw [hsum]
  exact TauCeti.subdifferential_innerₗ_add_eq hf.convex_epigraph_coe hg.convex_epigraph_coe
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    (qualification_of_continuousAt_coe (g := fun x ↦ (f x : EReal)) (EReal.coe_ne_top _) hg_cont) x₀

private lemma continuousAt_finset_sum_mul {Ω H : Type*} [TopologicalSpace H] (s : Finset Ω)
    (p : Ω → ℝ) {f : Ω → H → ℝ} {x₀ : H} (hcont : ∀ ω ∈ s, ContinuousAt (f ω) x₀) :
    ContinuousAt (fun x ↦ ∑ ω ∈ s, p ω * f ω x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a t hat ih =>
    have heq : (fun x ↦ ∑ ω ∈ insert a t, p ω * f ω x) =
        fun x ↦ p a * f a x + ∑ ω ∈ t, p ω * f ω x := funext fun x ↦ Finset.sum_insert hat
    rw [heq]
    exact (continuousAt_const.mul (hcont a (Finset.mem_insert_self a t))).add
      (ih fun ω hω ↦ hcont ω (Finset.mem_insert_of_mem hω))

private lemma neBot_inf_comap_of_clusterPt {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {f : ι → α} {a : α} (h : ClusterPt a (Filter.map f l)) :
    (l ⊓ Filter.comap f (𝓝 a)).NeBot := by
  have : (𝓝 a ⊓ Filter.map f l).NeBot := h
  refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : U ⊆ f ⁻¹' Wᶜ := fun x hx hfx ↦ by
    have hmem : x ∈ U ∩ V := ⟨hx, hWV hfx⟩; rwa [hemp] at hmem
  have hWc : Wᶜ ∈ Filter.map f l := Filter.mem_map.2 (Filter.mem_of_superset hU hdisj)
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map f l)
    (by simpa [Set.inter_compl_self] using Filter.inter_mem_inf hW hWc)

private lemma exists_strict_sep_margin_of_notMem_compact_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Set H} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {g : H} (hg : g ∉ K) :
    ∃ v : H, ∃ ε > 0, ∀ u ∈ K, ⟪u, v⟫ ≤ ⟪g, v⟫ - ε := by
  obtain ⟨y₀, hy₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  have hv_pos : 0 < ‖g - y₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hg (h ▸ hy₀K)))
  refine ⟨g - y₀, ‖g - y₀‖ ^ 2, hv_pos, fun u huK ↦ ?_⟩
  have hproj : ⟪g - y₀, u - y₀⟫ ≤ 0 := by
    by_contra hpos; push Not at hpos
    set t := min (1 : ℝ) (⟪g - y₀, u - y₀⟫ / (‖u - y₀‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle : ‖g - y₀‖ ^ 2 ≤ ‖g - ((1 - t) • y₀ + t • u)‖ ^ 2 :=
      hmin (hK_conv hy₀K huK (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring))
    rw [show g - ((1 - t) • y₀ + t • u) = (g - y₀) - t • (u - y₀) by module,
      norm_sub_sq_real (g - y₀) (t • (u - y₀)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
    have htb : t * (‖u - y₀‖ ^ 2 + 1) ≤ ⟪g - y₀, u - y₀⟫ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [sq_nonneg ‖u - y₀‖]
  have hid : ⟪g, g - y₀⟫ - ⟪u, g - y₀⟫ = ‖g - y₀‖ ^ 2 - ⟪g - y₀, u - y₀⟫ := by
    rw [← inner_sub_left, show g - u = (g - y₀) - (u - y₀) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (u - y₀) (g - y₀)]
  linarith

private lemma subdifferential_innerₗ_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) x₀ = {0} := by
  ext u
  rw [show (fun _ : H ↦ (0 : EReal)) = fun _ : H ↦ ((0 : ℝ) : EReal) from rfl,
    TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hu y ↦ by simp [hu]⟩
  have h1 := h (x₀ + u)
  rw [add_sub_cancel_left, zero_add, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u))

end PrivateHelpers

/-! ### Constrained convex minimization via subdifferential and normal cone -/

section ConstrainedOptimality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unconditional indicator-sum Fermat characterization: `x₀ ∈ X` minimizes `f : H → ℝ` on `X`
if and only if `0 ∈ ∂(f + ι_X)(x₀)`. -/
theorem isMinOn_iff_zero_mem_subdifferential_add_erealIndicator {X : Set H} {f : H → ℝ} {x₀ : H}
    (hx₀ : x₀ ∈ X) :
    IsMinOn f X x₀ ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H)
        (fun x ↦ (f x : EReal) + erealIndicator X x) x₀ := by
  rw [isMinOn_iff, TauCeti.mem_subdifferential_iff]
  simp only [erealIndicator_of_mem hx₀, add_zero, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, map_zero, EReal.coe_zero]
  refine ⟨fun h y ↦ ?_, fun h y hy ↦ ?_⟩
  · by_cases hy : y ∈ X
    · rw [erealIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff]; exact h y hy
    · rw [erealIndicator_of_notMem hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hy' := h y; rwa [erealIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff] at hy'

/-- **Pshenichnyi–Rockafellar constrained optimality** on a real Hilbert space: for convex `X`,
`x₀ ∈ X`, and convex `f : H → ℝ` continuous at `x₀`, `x₀` minimizes `f` on `X` if and only if
`0 ∈ ∂f(x₀) + N_X(x₀)`. -/
theorem isMinOn_iff_zero_mem_subdifferential_add_normalCone [CompleteSpace H] {X : Set H}
    (hX : Convex ℝ X) {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : H} (hx₀ : x₀ ∈ X)
    (hcont : ContinuousAt f x₀) :
    IsMinOn f X x₀ ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ +
        normalCone X x₀ := by
  rw [isMinOn_iff_zero_mem_subdifferential_add_erealIndicator hx₀]
  have hsum : (fun x ↦ (f x : EReal) + erealIndicator X x) =
      (erealIndicator X) + (fun x ↦ (f x : EReal)) := funext fun x ↦ add_comm _ _
  have hqual := qualification_of_continuousAt_coe (g := erealIndicator X) (by simp [hx₀]) hcont
  have hmr := TauCeti.subdifferential_innerₗ_add_eq (convex_epigraph_erealIndicator hX)
    hf.convex_epigraph_coe (erealIndicator_ne_bot X) (fun z ↦ EReal.coe_ne_bot (f z)) hqual x₀
  rw [hsum, hmr, ← erealSubdifferential_def, erealSubdifferential_erealIndicator_eq_normalCone,
    add_comm]

/-- Existential form of Pshenichnyi–Rockafellar constrained optimality on a real Hilbert space. -/
theorem isMinOn_iff_exists_neg_mem_normalCone [CompleteSpace H] {X : Set H} (hX : Convex ℝ X)
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : H} (hx₀ : x₀ ∈ X) (hcont : ContinuousAt f x₀) :
    IsMinOn f X x₀ ↔
      ∃ g ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀,
        -g ∈ normalCone X x₀ := by
  rw [isMinOn_iff_zero_mem_subdifferential_add_normalCone hX hf hx₀ hcont, Set.mem_add]
  exact ⟨fun ⟨g, hg, v, hv, hgv⟩ ↦ ⟨g, hg, (eq_neg_of_add_eq_zero_right hgv) ▸ hv⟩,
    fun ⟨g, hg, hng⟩ ↦ ⟨g, hg, -g, hng, by simp⟩⟩

/-- Finite-dimensional Pshenichnyi–Rockafellar constrained optimality without continuity. -/
theorem isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
    [FiniteDimensional ℝ H] {X : Set H} (hX : Convex ℝ X) {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x₀ : H} (hx₀ : x₀ ∈ X) :
    IsMinOn f X x₀ ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ +
        normalCone X x₀ :=
  isMinOn_iff_zero_mem_subdifferential_add_normalCone hX hf hx₀
    hf.locallyLipschitz.continuous.continuousAt

/-- Existential finite-dimensional Pshenichnyi–Rockafellar constrained optimality. -/
theorem isMinOn_iff_exists_neg_mem_normalCone_of_finiteDimensional [FiniteDimensional ℝ H]
    {X : Set H} (hX : Convex ℝ X) {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : H}
    (hx₀ : x₀ ∈ X) :
    IsMinOn f X x₀ ↔
      ∃ g ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀,
        -g ∈ normalCone X x₀ :=
  isMinOn_iff_exists_neg_mem_normalCone hX hf hx₀ hf.locallyLipschitz.continuous.continuousAt

/-- **Two-summand constrained Fermat rule** on a real Hilbert space: for convex `X`, `x₀ ∈ X`,
and convex `g, v : H → ℝ` continuous at `x₀`, `x₀` minimizes `g + v` on `X` if and only if
`0 ∈ ∂g(x₀) + ∂v(x₀) + N_X(x₀)`. -/
theorem isMinOn_add_iff_zero_mem_subdifferential_add_normalCone [CompleteSpace H] {X : Set H}
    (hX : Convex ℝ X) {g v : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (hv : ConvexOn ℝ Set.univ v)
    {x₀ : H} (hx₀ : x₀ ∈ X) (hg_cont : ContinuousAt g x₀) (hv_cont : ContinuousAt v x₀) :
    IsMinOn (fun x ↦ g x + v x) X x₀ ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (g x : EReal)) x₀ +
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (v x : EReal)) x₀ + normalCone X x₀ := by
  have hmin := isMinOn_iff_zero_mem_subdifferential_add_normalCone hX (hg.add hv) hx₀
    (hg_cont.add hv_cont)
  change IsMinOn (fun x ↦ g x + v x) X x₀ ↔ _ at hmin
  rw [hmin]
  change (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ ((g x + v x : ℝ) : EReal)) x₀ +
    normalCone X x₀ ↔ _
  rw [subdifferential_innerₗ_add_coe hg hv hv_cont]

/-- Finite-dimensional two-summand constrained Fermat rule without continuity hypotheses. -/
theorem isMinOn_add_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
    [FiniteDimensional ℝ H] {X : Set H} (hX : Convex ℝ X) {g v : H → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hv : ConvexOn ℝ Set.univ v) {x₀ : H} (hx₀ : x₀ ∈ X) :
    IsMinOn (fun x ↦ g x + v x) X x₀ ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (g x : EReal)) x₀ +
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (v x : EReal)) x₀ + normalCone X x₀ :=
  isMinOn_add_iff_zero_mem_subdifferential_add_normalCone hX hg hv hx₀
    hg.locallyLipschitz.continuous.continuousAt hv.locallyLipschitz.continuous.continuousAt
end ConstrainedOptimality

/-! ### Nonnegative scaling and finite weighted sums -/

section WeightedSums

/-- A nonnegatively weighted finite sum of functions convex on a convex set `C` is convex on `C`. -/
theorem convexOn_finset_sum_mul {Ω E : Type*} [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) (s : Finset Ω) {p : Ω → ℝ} (hp : ∀ ω ∈ s, 0 ≤ p ω) {f : Ω → E → ℝ}
    (hf : ∀ ω ∈ s, ConvexOn ℝ C (f ω)) :
    ConvexOn ℝ C (fun x ↦ ∑ ω ∈ s, p ω * f ω x) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω hω ↦ ?_
  have hωc := (hf ω hω).2 hx hy ha hb hab; simp only [smul_eq_mul] at hωc
  nlinarith [hp ω hω]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive scalar homogeneity: for `c > 0` and any `f : H → ℝ`, `∂(c * f)(x₀) = c • ∂f(x₀)`. -/
theorem subdifferential_innerₗ_const_mul_pos {c : ℝ} (hc : 0 < c) (f : H → ℝ) (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ((c * f x : ℝ) : EReal)) x₀ =
      c • TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ := by
  ext u
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne',
    TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    rwa [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, one_mul] at hmul
  · have hmul := mul_le_mul_of_nonneg_left h hc.le
    rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul

/-- Nonnegative scalar homogeneity on a real Hilbert space: for `c ≥ 0` and convex `f : H → ℝ`
continuous at `x₀`, `∂(c * f)(x₀) = c • ∂f(x₀)` (including `c = 0`). -/
theorem subdifferential_innerₗ_const_mul [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x₀ : H} (hcont : ContinuousAt f x₀) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ((c * f x : ℝ) : EReal)) x₀ =
      c • TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_mul, EReal.coe_zero, subdifferential_innerₗ_zero]
    obtain ⟨g, hg⟩ := TauCeti.nonempty_subdifferential_innerₗ_coe hf hcont
    ext u; simp only [Set.mem_singleton_iff, Set.mem_smul_set, zero_smul]
    exact ⟨fun hu ↦ ⟨g, hg, hu.symm⟩, fun ⟨_, _, h0⟩ ↦ h0.symm⟩
  · exact subdifferential_innerₗ_const_mul_pos hpos f x₀

/-- **Subdifferential of a nonnegatively weighted finite sum** on a real Hilbert space. -/
theorem subdifferential_innerₗ_finset_sum_mul {Ω : Type*} [CompleteSpace H] (s : Finset Ω)
    {p : Ω → ℝ} (hp : ∀ ω ∈ s, 0 ≤ p ω) {f : Ω → H → ℝ}
    (hf : ∀ ω ∈ s, ConvexOn ℝ Set.univ (f ω)) {x₀ : H} (hcont : ∀ ω ∈ s, ContinuousAt (f ω) x₀) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ((∑ ω ∈ s, p ω * f ω x : ℝ) : EReal)) x₀ =
      {u : H | ∃ ξ : Ω → H,
        (∀ ω ∈ s, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f ω x : EReal)) x₀) ∧
        u = ∑ ω ∈ s, p ω • ξ ω} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, EReal.coe_zero, subdifferential_innerₗ_zero, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, true_and, exists_const]
    ext u; simp
  | insert a t hat ih =>
    have hpa : 0 ≤ p a := hp a (Finset.mem_insert_self a t)
    have hpt : ∀ ω ∈ t, 0 ≤ p ω := fun ω hω ↦ hp ω (Finset.mem_insert_of_mem hω)
    have hfa : ConvexOn ℝ Set.univ (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ ω ∈ t, ConvexOn ℝ Set.univ (f ω) := fun ω hω ↦ hf ω (Finset.mem_insert_of_mem hω)
    have hca : ContinuousAt (f a) x₀ := hcont a (Finset.mem_insert_self a t)
    have hct : ∀ ω ∈ t, ContinuousAt (f ω) x₀ := fun ω hω ↦ hcont ω (Finset.mem_insert_of_mem hω)
    have hsum_eq : (fun x ↦ ((∑ ω ∈ insert a t, p ω * f ω x : ℝ) : EReal)) =
        fun x ↦ ((p a * f a x + ∑ ω ∈ t, p ω * f ω x : ℝ) : EReal) :=
      funext fun x ↦ by rw [Finset.sum_insert hat]
    have hfa_mul : ConvexOn ℝ Set.univ (fun x ↦ p a * f a x) := by
      simpa only [smul_eq_mul] using hfa.smul hpa
    rw [hsum_eq,
      subdifferential_innerₗ_add_coe hfa_mul (convexOn_finset_sum_mul convex_univ t hpt hft)
        (continuousAt_finset_sum_mul t p hct),
      subdifferential_innerₗ_const_mul hpa hfa hca, ih hpt hft hct]
    ext u; simp only [Set.mem_add, Set.mem_smul_set, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨ξa, hξa, rfl⟩, _, ⟨ξt, hξt, rfl⟩, rfl⟩
      refine ⟨fun ω ↦ if ω = a then ξa else ξt ω, fun ω hω ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hω with rfl | hωt
        · simpa using hξa
        · have hne : ω ≠ a := fun h ↦ hat (h ▸ hωt); simpa [hne] using hξt ω hωt
      · rw [Finset.sum_insert hat]; simp only [ite_true]; congr 1
        refine Finset.sum_congr rfl fun ω hωt ↦ ?_
        have hne : ω ≠ a := fun h ↦ hat (h ▸ hωt); simp [hne]
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨p a • ξ a, ⟨ξ a, hξ a (Finset.mem_insert_self a t), rfl⟩,
        ∑ ω ∈ t, p ω • ξ ω, ⟨ξ, fun ω hω ↦ hξ ω (Finset.mem_insert_of_mem hω), rfl⟩,
        (Finset.sum_insert (f := fun ω ↦ p ω • ξ ω) hat).symm⟩

/-- Fintype specialization of `subdifferential_innerₗ_finset_sum_mul` on a real Hilbert space. -/
theorem subdifferential_innerₗ_sum_mul {Ω : Type*} [Fintype Ω] [CompleteSpace H] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {f : Ω → H → ℝ} (hf : ∀ ω, ConvexOn ℝ Set.univ (f ω)) {x₀ : H}
    (hcont : ∀ ω, ContinuousAt (f ω) x₀) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ((∑ ω, p ω * f ω x : ℝ) : EReal)) x₀ =
      {u : H | ∃ ξ : Ω → H,
        (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f ω x : EReal)) x₀) ∧
        u = ∑ ω, p ω • ξ ω} := by
  simpa using subdifferential_innerₗ_finset_sum_mul Finset.univ (fun ω _ ↦ hp ω)
    (fun ω _ ↦ hf ω) (fun ω _ ↦ hcont ω)

/-- Finite-dimensional specialization of `subdifferential_innerₗ_sum_mul`. -/
theorem subdifferential_innerₗ_sum_mul_of_finiteDimensional {Ω : Type*} [Fintype Ω]
    [FiniteDimensional ℝ H] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {f : Ω → H → ℝ}
    (hf : ∀ ω, ConvexOn ℝ Set.univ (f ω)) (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ ((∑ ω, p ω * f ω x : ℝ) : EReal)) x₀ =
      {u : H | ∃ ξ : Ω → H,
        (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f ω x : EReal)) x₀) ∧
        u = ∑ ω, p ω • ξ ω} :=
  subdifferential_innerₗ_sum_mul hp hf fun ω ↦ (hf ω).locallyLipschitz.continuous.continuousAt

/-- **Zero-weight support congruence**: weighted subdifferential combinations depend only on the
coordinates `ω` where `p ω ≠ 0`, provided each summand has a nonempty subdifferential at `x₀`. -/
theorem weightedSubdifferential_congr_of_ne_zero {Ω : Type*} [Fintype Ω] [CompleteSpace H]
    (p : Ω → ℝ) {f₁ f₂ : Ω → H → ℝ} {x₀ : H} (hf₁ : ∀ ω, ConvexOn ℝ Set.univ (f₁ ω))
    (hf₂ : ∀ ω, ConvexOn ℝ Set.univ (f₂ ω)) (hc₁ : ∀ ω, ContinuousAt (f₁ ω) x₀)
    (hc₂ : ∀ ω, ContinuousAt (f₂ ω) x₀) (heq : ∀ ω, p ω ≠ 0 → f₁ ω = f₂ ω) :
    {u : H | ∃ ξ : Ω → H,
      (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f₁ ω x : EReal)) x₀) ∧
      u = ∑ ω, p ω • ξ ω} =
    {u : H | ∃ ξ : Ω → H,
      (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f₂ ω x : EReal)) x₀) ∧
      u = ∑ ω, p ω • ξ ω} := by
  classical
  have hsub : ∀ {g₁ g₂ : Ω → H → ℝ}, (∀ ω, ConvexOn ℝ Set.univ (g₂ ω)) →
      (∀ ω, ContinuousAt (g₂ ω) x₀) → (∀ ω, p ω ≠ 0 → g₁ ω = g₂ ω) →
      {u : H | ∃ ξ : Ω → H,
        (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (g₁ ω x : EReal)) x₀) ∧
        u = ∑ ω, p ω • ξ ω} ⊆
      {u : H | ∃ ξ : Ω → H,
        (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (g₂ ω x : EReal)) x₀) ∧
        u = ∑ ω, p ω • ξ ω} := by
    intro g₁ g₂ hg₂ hcg₂ hagree u ⟨ξ, hξ, hu⟩
    choose ζ hζ using fun ω ↦ TauCeti.nonempty_subdifferential_innerₗ_coe (hg₂ ω) (hcg₂ ω)
    refine ⟨fun ω ↦ if p ω = 0 then ζ ω else ξ ω, fun ω ↦ ?_, ?_⟩
    · by_cases hp0 : p ω = 0
      · simp [hp0, hζ ω]
      · simpa [hp0, hagree ω hp0] using hξ ω
    · rw [hu]; refine Finset.sum_congr rfl fun ω _ ↦ ?_; by_cases hp0 : p ω = 0 <;> simp [hp0]
  exact Set.Subset.antisymm (hsub hf₂ hc₂ heq) (hsub hf₁ hc₁ fun ω hω ↦ (heq ω hω).symm)

/-- Finite-dimensional specialization of `weightedSubdifferential_congr_of_ne_zero`. -/
theorem weightedSubdifferential_congr_of_ne_zero_of_finiteDimensional {Ω : Type*} [Fintype Ω]
    [FiniteDimensional ℝ H] (p : Ω → ℝ) {f₁ f₂ : Ω → H → ℝ} (x₀ : H)
    (hf₁ : ∀ ω, ConvexOn ℝ Set.univ (f₁ ω)) (hf₂ : ∀ ω, ConvexOn ℝ Set.univ (f₂ ω))
    (heq : ∀ ω, p ω ≠ 0 → f₁ ω = f₂ ω) :
    {u : H | ∃ ξ : Ω → H,
      (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f₁ ω x : EReal)) x₀) ∧
      u = ∑ ω, p ω • ξ ω} =
    {u : H | ∃ ξ : Ω → H,
      (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f₂ ω x : EReal)) x₀) ∧
      u = ∑ ω, p ω • ξ ω} :=
  weightedSubdifferential_congr_of_ne_zero p hf₁ hf₂
    (fun ω ↦ (hf₁ ω).locallyLipschitz.continuous.continuousAt)
    (fun ω ↦ (hf₂ ω).locallyLipschitz.continuous.continuousAt) heq
end WeightedSums

/-! ### Compact Danskin / Hiriart-Urruty–Lemaréchal subdifferential theorem -/

section CompactDanskin

/-- Pointwise supremum envelope `x ↦ sSup ((fun p ↦ Φ p x) '' P)` over a parameter set `P`. -/
@[expose]
noncomputable def supEnvelope {α H : Type*} (P : Set α) (Φ : α → H → ℝ) (x : H) : ℝ :=
  sSup ((fun p ↦ Φ p x) '' P)

theorem supEnvelope_def {α H : Type*} (P : Set α) (Φ : α → H → ℝ) (x : H) :
    supEnvelope P Φ x = sSup ((fun p ↦ Φ p x) '' P) := rfl

@[simp, grind =] theorem supEnvelope_singleton {α H : Type*} (p : α) (Φ : α → H → ℝ) (x : H) :
    supEnvelope {p} Φ x = Φ p x := by rw [supEnvelope_def, Set.image_singleton, csSup_singleton]

/-- Active parameter set `{p ∈ P | Φ p x = supEnvelope P Φ x}` attaining the supremum at `x`. -/
@[expose]
def activeSupSet {α H : Type*} (P : Set α) (Φ : α → H → ℝ) (x : H) : Set α :=
  {p ∈ P | Φ p x = supEnvelope P Φ x}

theorem activeSupSet_def {α H : Type*} (P : Set α) (Φ : α → H → ℝ) (x : H) :
    activeSupSet P Φ x = {p ∈ P | Φ p x = supEnvelope P Φ x} := rfl

@[simp, grind =] theorem mem_activeSupSet_iff {α H : Type*} {P : Set α} {Φ : α → H → ℝ} {x : H}
    {p : α} : p ∈ activeSupSet P Φ x ↔ p ∈ P ∧ Φ p x = supEnvelope P Φ x := Iff.rfl

theorem activeSupSet_subset {α H : Type*} (P : Set α) (Φ : α → H → ℝ) (x : H) :
    activeSupSet P Φ x ⊆ P := fun _ hp ↦ hp.1

section CompactSupAPI
variable {α H : Type*} [TopologicalSpace α]

/-- Upper bound property for `supEnvelope` over a compact parameter set `P`. -/
theorem le_supEnvelope {P : Set α} (hP_comp : IsCompact P) {Φ : α → H → ℝ} {x : H}
    (hcont : ContinuousOn (fun p ↦ Φ p x) P) {p : α} (hp : p ∈ P) :
    Φ p x ≤ supEnvelope P Φ x :=
  le_csSup (hP_comp.image_of_continuousOn hcont).bddAbove ⟨p, hp, rfl⟩

/-- Upper-bound equivalence for `supEnvelope` over a nonempty compact parameter set `P`. -/
theorem supEnvelope_le_iff {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    {Φ : α → H → ℝ} {x : H} (hcont : ContinuousOn (fun p ↦ Φ p x) P) {b : ℝ} :
    supEnvelope P Φ x ≤ b ↔ ∀ p ∈ P, Φ p x ≤ b := by
  refine ⟨fun h p hp ↦ (le_supEnvelope hP_comp hcont hp).trans h,
    fun h ↦ csSup_le (hP_ne.image _) ?_⟩
  rintro _ ⟨q, hq, rfl⟩; exact h q hq

/-- Attainment of `supEnvelope` on a nonempty compact parameter set `P`. -/
theorem exists_mem_supEnvelope_eq {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    {Φ : α → H → ℝ} {x : H} (hcont : ContinuousOn (fun p ↦ Φ p x) P) :
    ∃ p ∈ P, Φ p x = supEnvelope P Φ x := by
  obtain ⟨p, hpP, hmax⟩ := hP_comp.exists_isMaxOn hP_ne hcont
  exact ⟨p, hpP, le_antisymm (le_supEnvelope hP_comp hcont hpP)
    ((supEnvelope_le_iff hP_ne hP_comp hcont).2 fun _ hq ↦ hmax hq)⟩

/-- On a nonempty compact parameter set `P`, `activeSupSet P Φ x` is nonempty. -/
theorem nonempty_activeSupSet {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    {Φ : α → H → ℝ} {x : H} (hcont : ContinuousOn (fun p ↦ Φ p x) P) :
    (activeSupSet P Φ x).Nonempty :=
  let ⟨p, hpP, heq⟩ := exists_mem_supEnvelope_eq hP_ne hP_comp hcont; ⟨p, hpP, heq⟩

/-- On a compact parameter set `P`, `activeSupSet P Φ x` is compact (requiring no `T2Space α`). -/
theorem isCompact_activeSupSet {P : Set α} (hP_comp : IsCompact P) {Φ : α → H → ℝ} {x : H}
    (hcont : ContinuousOn (fun p ↦ Φ p x) P) : IsCompact (activeSupSet P Φ x) := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP_comp
  have hcl : IsClosed {p : P | Φ p.val x = supEnvelope P Φ x} :=
    isClosed_singleton.preimage hcont.domRestrict
  have himg : Subtype.val '' {p : P | Φ p.val x = supEnvelope P Φ x} = activeSupSet P Φ x := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, exists_prop, mem_activeSupSet_iff]
  exact himg ▸ hcl.isCompact.image continuous_subtypeVal

/-- Membership in `activeSupSet P Φ x` is equivalent to being a maximizer of `Φ · x` on `P`. -/
theorem mem_activeSupSet_iff_isMaxOn {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    {Φ : α → H → ℝ} {x : H} (hcont : ContinuousOn (fun p ↦ Φ p x) P) {p : α} :
    p ∈ activeSupSet P Φ x ↔ p ∈ P ∧ IsMaxOn (fun q ↦ Φ q x) P p :=
  ⟨fun ⟨hpP, heq⟩ ↦ ⟨hpP, fun _ hq ↦ (le_supEnvelope hP_comp hcont hq).trans_eq heq.symm⟩,
    fun ⟨hpP, hmax⟩ ↦ ⟨hpP, le_antisymm (le_supEnvelope hP_comp hcont hpP)
      ((supEnvelope_le_iff hP_ne hP_comp hcont).2 fun _ hq ↦ hmax hq)⟩⟩

/-- Pointwise supremum over a nonempty compact parameter set preserves convexity on `C`. -/
theorem convexOn_supEnvelope {E : Type*} [AddCommMonoid E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ C (Φ p))
    (hcont : ∀ x ∈ C, ContinuousOn (fun p ↦ Φ p x) P) : ConvexOn ℝ C (supEnvelope P Φ) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [supEnvelope_le_iff hP_ne hP_comp (hcont _ (hC hx hy ha hb hab))]
  intro p hp
  have h1 := (hconv p hp).2 hx hy ha hb hab; simp only [smul_eq_mul] at h1 ⊢
  nlinarith [le_supEnvelope hP_comp (hcont x hx) hp, le_supEnvelope hP_comp (hcont y hy) hp]

/-- In finite dimensions, a global compact supremum of convex functions is continuous. -/
theorem continuous_supEnvelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ∀ x : E, ContinuousOn (fun p ↦ Φ p x) P) : Continuous (supEnvelope P Φ) :=
  (convexOn_supEnvelope convex_univ hP_ne hP_comp hconv fun x _ ↦ hcont x)
    |>.locallyLipschitz.continuous
end CompactSupAPI

private lemma norm_le_two_div_of_active_subgrad {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Set α} (hP_comp : IsCompact P)
    {Φ : α → H → ℝ} (hcont : ∀ x : H, ContinuousOn (fun p ↦ Φ p x) P) {x₀ : H} {r : ℝ}
    (hr : 0 < r)
    (hosc : ∀ y ∈ Metric.closedBall x₀ (2 * r), |supEnvelope P Φ y - supEnvelope P Φ x₀| ≤ 1)
    {x : H} (hx : x ∈ Metric.closedBall x₀ r) {p : α} (hp : p ∈ activeSupSet P Φ x) {g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (Φ p z : EReal)) x) : ‖g‖ ≤ 2 / r := by
  by_cases hg0 : g = 0
  · rw [hg0, norm_zero]; positivity
  · have hgn_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
    set y : H := x + (r / ‖g‖) • g
    have hyx : dist y x = r := by
      rw [dist_eq_norm, show y - x = (r / ‖g‖) • g by simp [y], norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hgn_pos.le), div_mul_cancel₀ _ hgn_pos.ne']
    have hx2 : x ∈ Metric.closedBall x₀ (2 * r) := by rw [Metric.mem_closedBall] at hx ⊢; linarith
    have hy2 : y ∈ Metric.closedBall x₀ (2 * r) := by
      rw [Metric.mem_closedBall] at hx ⊢; linarith [dist_triangle y x x₀]
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (Φ p)).1 hg y
    rw [show y - x = (r / ‖g‖) • g by simp [y], innerₗ_apply_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hp.2] at hsub
    have hinner : r / ‖g‖ * ‖g‖ ^ 2 = r * ‖g‖ := by field_simp [hgn_pos.ne']
    have hle_env : Φ p y ≤ supEnvelope P Φ y := le_supEnvelope hP_comp (hcont y) hp.1
    have hox := abs_le.1 (hosc x hx2); have hoy := abs_le.1 (hosc y hy2)
    rw [le_div_iff₀ hr, mul_comm]; linarith

private lemma isClosed_biUnion_active_subdifferential {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Set α} (hP_comp : IsCompact P)
    {Φ : α → H → ℝ} (hcont : ∀ x : H, ContinuousOn (fun p ↦ Φ p x) P) (x₀ : H) :
    IsClosed (⋃ p ∈ activeSupSet P Φ x₀,
      TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ p x : EReal)) x₀) := by
  classical
  set A := activeSupSet P Φ x₀
  set U := ⋃ p ∈ A, TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ p x : EReal)) x₀
  rw [← closure_subset_iff_isClosed]; intro g hg
  have hF_ne : (𝓝 g ⊓ 𝓟 U).NeBot := mem_closure_iff_clusterPt.1 hg
  let 𝓕' : Filter U := Filter.comap Subtype.val (𝓝 g ⊓ 𝓟 U)
  have hF'_ne : 𝓕'.NeBot := Filter.comap_neBot_iff.2 fun {t} ht ↦ by
    obtain ⟨w, hwt, hwU⟩ := hF_ne.nonempty_of_mem
      (Filter.inter_mem ht (Filter.mem_inf_of_right (Filter.mem_principal_self U)))
    exact ⟨⟨w, hwU⟩, hwt⟩
  have hsel_ex : ∀ u : U, ∃ p ∈ A,
      u.val ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ p x : EReal)) x₀ := fun u ↦
    let ⟨p, hp, hsub⟩ := Set.mem_iUnion₂.1 u.property; ⟨p, hp, hsub⟩
  choose sel hselA hselSub using hsel_ex
  obtain ⟨pstar, hpstarA, hcl⟩ := isCompact_activeSupSet hP_comp (hcont x₀) (f := Filter.map sel 𝓕')
    (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hselA))
  let 𝓖 : Filter U := 𝓕' ⊓ Filter.comap sel (𝓝 pstar)
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt hcl
  have htend_val : Tendsto (fun u : U ↦ u.val) 𝓖 (𝓝 g) :=
    (Filter.tendsto_comap.mono_right inf_le_left).mono_left inf_le_left
  have htend_selP : Tendsto sel 𝓖 (𝓝[P] pstar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sel
      (Filter.tendsto_comap.mono_left inf_le_right)
      (Filter.Eventually.of_forall fun u ↦ (hselA u).1)
  have htend_Φ (y : H) : Tendsto (fun u : U ↦ Φ (sel u) y) 𝓖 (𝓝 (Φ pstar y)) :=
    ((hcont y pstar hpstarA.1).tendsto).comp htend_selP
  refine Set.mem_iUnion₂.2 ⟨pstar, hpstarA, (TauCeti.mem_subdifferential_coe_iff (innerₗ H) _).2
    fun y ↦ ?_⟩
  have hle : ∀ u : U, Φ (sel u) x₀ + ⟪y - x₀, u.val⟫ ≤ Φ (sel u) y := fun u ↦ by
    simpa only [innerₗ_apply_apply] using
      (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (Φ (sel u))).1 (hselSub u) y
  simpa only [innerₗ_apply_apply] using le_of_tendsto_of_tendsto
    ((htend_Φ x₀).add (tendsto_const_nhds.inner htend_val)) (htend_Φ y)
    (Filter.Eventually.of_forall hle)

/-- **Compact Danskin / Hiriart-Urruty–Lemaréchal subdifferential theorem**: on a
finite-dimensional real inner product space `H`, for a nonempty compact parameter set `P` in any
topological space `α` and a family `Φ : α → H → ℝ` convex in `x` on `Set.univ` for each `p ∈ P`
and continuous in `p` on `P` for each `x : H`,
`∂(supEnvelope P Φ)(x₀) = convexHull ℝ (⋃ p ∈ activeSupSet P Φ x₀, ∂(Φ p)(x₀))`. -/
theorem subdifferential_innerₗ_supEnvelope_eq_convexHull {α H : Type*} [TopologicalSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {P : Set α}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) {Φ : α → H → ℝ}
    (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ∀ x : H, ContinuousOn (fun p ↦ Φ p x) P) (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (supEnvelope P Φ x : EReal)) x₀ =
      convexHull ℝ (⋃ p ∈ activeSupSet P Φ x₀,
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ p x : EReal)) x₀) := by
  classical
  set f := supEnvelope P Φ
  set U := ⋃ p ∈ activeSupSet P Φ x₀,
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ p x : EReal)) x₀
  set K := convexHull ℝ U
  have hsub_supset : K ⊆ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ := by
    refine convexHull_min ?_ (TauCeti.convex_subdifferential (innerₗ H) _ x₀)
    intro g hg; obtain ⟨p, hpA, hgp⟩ := Set.mem_iUnion₂.1 hg
    rw [TauCeti.mem_subdifferential_coe_iff] at hgp ⊢
    exact fun y ↦ (hpA.2 ▸ hgp y).trans (le_supEnvelope hP_comp (hcont y) hpA.1)
  refine Set.Subset.antisymm ?_ hsub_supset
  have hf_cont : Continuous f := continuous_supEnvelope hP_ne hP_comp hconv hcont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.1 (hf_cont.continuousAt (x := x₀)) 1 zero_lt_one
  set r : ℝ := δ / 3; have hr_pos : 0 < r := by positivity
  have hosc : ∀ y ∈ Metric.closedBall x₀ (2 * r), |f y - f x₀| ≤ 1 := fun y hy ↦ by
    rw [Metric.mem_closedBall] at hy
    have hlt : dist y x₀ < δ := by dsimp only [r] at hy; linarith
    exact le_of_lt (by simpa [Real.dist_eq] using hδ_ball hlt)
  have hU_ne : U.Nonempty := by
    obtain ⟨p, hpA⟩ := nonempty_activeSupSet hP_ne hP_comp (hcont x₀)
    obtain ⟨g, hg⟩ := TauCeti.nonempty_subdifferential_innerₗ_coe (hconv p hpA.1)
      (hconv p hpA.1).locallyLipschitz.continuous.continuousAt
    exact ⟨g, Set.mem_iUnion₂.2 ⟨p, hpA, hg⟩⟩
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
    refine ⟨2 / r, fun g hg ↦ ?_⟩
    obtain ⟨p, hpA, hgp⟩ := Set.mem_iUnion₂.1 hg
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_two_div_of_active_subgrad hP_comp hcont hr_pos hosc
      (Metric.mem_closedBall_self hr_pos.le) hpA hgp
  have hK_comp : IsCompact K := (Metric.isCompact_of_isClosed_isBounded
    (isClosed_biUnion_active_subdifferential hP_comp hcont x₀) hU_bdd).convexHull
  intro g₀ hg₀; by_contra hg₀K
  obtain ⟨v, ε, hε_pos, hsep⟩ := exists_strict_sep_margin_of_notMem_compact_convex
    hU_ne.convexHull hK_comp (convex_convexHull ℝ U) hg₀K
  let t : ℕ → ℝ := fun n ↦ r / ((‖v‖ + 1) * ((n : ℝ) + 1))
  let x : ℕ → H := fun n ↦ x₀ + t n • v
  have ht_pos (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have hx_ball (n : ℕ) : x n ∈ Metric.closedBall x₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, show x n - x₀ = t n • v by simp [x], norm_smul,
      Real.norm_of_nonneg (ht_pos n).le]
    have hden : ‖v‖ ≤ (‖v‖ + 1) * ((n : ℝ) + 1) := by
      nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) n]
    calc t n * ‖v‖ = r * (‖v‖ / ((‖v‖ + 1) * ((n : ℝ) + 1))) := by dsimp only [t]; ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hden) hr_pos.le
      _ = r := mul_one r
  choose p hpA using fun n ↦ nonempty_activeSupSet hP_ne hP_comp (hcont (x n))
  choose u huSub using fun n ↦ TauCeti.nonempty_subdifferential_innerₗ_coe (hconv (p n) (hpA n).1)
    (hconv (p n) (hpA n).1).locallyLipschitz.continuous.continuousAt
  have hu_ball (n : ℕ) : u n ∈ Metric.closedBall (0 : H) (2 / r) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_two_div_of_active_subgrad hP_comp hcont hr_pos hosc (hx_ball n) (hpA n) (huSub n)
  have hstep_lower (n : ℕ) : f (x n) - t n * ⟪u n, v⟫ ≤ Φ (p n) x₀ := by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (Φ (p n))).1 (huSub n) x₀
    rw [show x₀ - x n = -(t n • v) by simp [x], innerₗ_apply_apply, inner_neg_left,
      real_inner_smul_left, real_inner_comm (u n) v, (hpA n).2] at h1
    linarith
  have hinner_ge (n : ℕ) : ⟪g₀, v⟫ ≤ ⟪u n, v⟫ := by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).1 hg₀ (x n)
    rw [show x n - x₀ = t n • v by simp [x], innerₗ_apply_apply,
      real_inner_smul_left, real_inner_comm g₀ v] at h1
    have h2 : Φ (p n) x₀ ≤ f x₀ := le_supEnvelope hP_comp (hcont x₀) (hpA n).1
    nlinarith [ht_pos n, hstep_lower n]
  obtain ⟨⟨pstar, ustar⟩, ⟨hpstarP, _⟩, hcl⟩ :=
    (hP_comp.prod (isCompact_closedBall (0 : H) (2 / r)))
      (f := Filter.map (fun n ↦ (p n, u n)) Filter.atTop)
      (Filter.tendsto_principal.2 (Filter.Eventually.of_forall fun n ↦ ⟨(hpA n).1, hu_ball n⟩))
  let 𝓖 : Filter ℕ := Filter.atTop ⊓ Filter.comap (fun n ↦ (p n, u n)) (𝓝 (pstar, ustar))
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt hcl
  have ht_lim : Tendsto t 𝓖 (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (r / (‖v‖ + 1)) * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht_eq : t = fun n : ℕ ↦ (r / (‖v‖ + 1)) * (1 / ((n : ℝ) + 1)) := funext fun n ↦
      (div_mul_eq_div_div r (‖v‖ + 1) ((n : ℝ) + 1)).trans (mul_one_div _ _).symm
    exact (ht_eq ▸ h0).mono_left inf_le_left
  have hx_lim : Tendsto x 𝓖 (𝓝 x₀) := by
    simpa [x] using tendsto_const_nhds.add (ht_lim.smul_const v)
  have hf_lim : Tendsto (fun n ↦ f (x n)) 𝓖 (𝓝 (f x₀)) := hf_cont.continuousAt.tendsto.comp hx_lim
  have hpair_lim : Tendsto (fun n ↦ (p n, u n)) 𝓖 (𝓝 (pstar, ustar)) :=
    Filter.tendsto_comap.mono_left inf_le_right
  have hp_limP : Tendsto p 𝓖 (𝓝[P] pstar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within p
      (continuous_fst.continuousAt.tendsto.comp hpair_lim)
      (Filter.Eventually.of_forall fun n ↦ (hpA n).1)
  have hu_lim : Tendsto u 𝓖 (𝓝 ustar) := continuous_snd.continuousAt.tendsto.comp hpair_lim
  have hΦ_lim (y : H) : Tendsto (fun n ↦ Φ (p n) y) 𝓖 (𝓝 (Φ pstar y)) :=
    ((hcont y pstar hpstarP).tendsto).comp hp_limP
  have hpstar_act : pstar ∈ activeSupSet P Φ x₀ := by
    refine ⟨hpstarP, le_antisymm (le_supEnvelope hP_comp (hcont x₀) hpstarP) ?_⟩
    exact le_of_tendsto_of_tendsto (by simpa using hf_lim.sub (ht_lim.mul
      (hu_lim.inner tendsto_const_nhds))) (hΦ_lim x₀) (Filter.Eventually.of_forall hstep_lower)
  have hustar_sub :
      ustar ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (Φ pstar z : EReal)) x₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    have hle : ∀ n : ℕ, f (x n) + ⟪y - x n, u n⟫ ≤ Φ (p n) y := fun n ↦ by
      simpa only [innerₗ_apply_apply, (hpA n).2] using
        (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (Φ (p n))).1 (huSub n) y
    simpa only [innerₗ_apply_apply, hpstar_act.2] using le_of_tendsto_of_tendsto
      (hf_lim.add ((tendsto_const_nhds.sub hx_lim).inner hu_lim)) (hΦ_lim y)
      (Filter.Eventually.of_forall hle)
  have hge_lim : ⟪g₀, v⟫ ≤ ⟪ustar, v⟫ := le_of_tendsto_of_tendsto tendsto_const_nhds
    (hu_lim.inner tendsto_const_nhds) (Filter.Eventually.of_forall hinner_ge)
  linarith [hsep ustar (subset_convexHull ℝ U (Set.mem_iUnion₂.2 ⟨pstar, hpstar_act, hustar_sub⟩))]

end CompactDanskin

/-! ### Expectation-envelope specialization and constrained optimality -/

section ExpectationEnvelope
variable {Ω H : Type*} [Fintype Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

/-- Exact subdifferential of the worst-case finite-scenario expectation envelope
`x ↦ sup_{p ∈ P} ∑ ω, p ω * Q ω x` over a nonempty compact set `P` of nonnegative weights. -/
theorem subdifferential_innerₗ_supEnvelope_sum_mul_eq {P : Set (Ω → ℝ)} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) (hP_nn : ∀ p ∈ P, ∀ ω, 0 ≤ p ω) {Q : Ω → H → ℝ}
    (hQ : ∀ ω, ConvexOn ℝ Set.univ (Q ω)) (x₀ : H) :
    TauCeti.subdifferential (innerₗ H)
        (fun x ↦ (supEnvelope P (fun p y ↦ ∑ ω, p ω * Q ω y) x : EReal)) x₀ =
      convexHull ℝ (⋃ p ∈ activeSupSet P (fun p y ↦ ∑ ω, p ω * Q ω y) x₀,
        {u : H | ∃ ξ : Ω → H,
          (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (Q ω y : EReal)) x₀) ∧
          u = ∑ ω, p ω • ξ ω}) := by
  have hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (fun y ↦ ∑ ω, p ω * Q ω y) := fun p hp ↦
    convexOn_finset_sum_mul convex_univ Finset.univ (fun ω _ ↦ hP_nn p hp ω) (fun ω _ ↦ hQ ω)
  have hcont : ∀ x : H, ContinuousOn (fun p : Ω → ℝ ↦ ∑ ω, p ω * Q ω x) P := fun x ↦
    (by fun_prop : Continuous fun p : Ω → ℝ ↦ ∑ ω, p ω * Q ω x).continuousOn
  rw [subdifferential_innerₗ_supEnvelope_eq_convexHull hP_ne hP_comp hconv hcont x₀]
  congr 1
  exact Set.iUnion₂_congr fun p hpA ↦
    subdifferential_innerₗ_sum_mul_of_finiteDimensional (hP_nn p hpA.1) hQ x₀

/-- **Constrained optimality equivalence for worst-case expectation-envelope minimization**:
for convex `X`, `x₀ ∈ X`, convex `g`, nonempty compact nonnegative weight set `P`, and convex
scenario functions `Q ω`, `x₀` minimizes `g x + sup_{p ∈ P} ∑ ω, p ω * Q ω x` on `X` if and only
if `0 ∈ ∂g(x₀) + N_X(x₀) + convexHull ℝ (⋃ p ∈ activeSupSet ..., {∑ ω, p ω • ξ ω})`. -/
theorem isMinOn_add_supEnvelope_sum_mul_iff {X : Set H} (hX : Convex ℝ X) {g : H → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {P : Set (Ω → ℝ)} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hP_nn : ∀ p ∈ P, ∀ ω, 0 ≤ p ω) {Q : Ω → H → ℝ} (hQ : ∀ ω, ConvexOn ℝ Set.univ (Q ω))
    {x₀ : H} (hx₀ : x₀ ∈ X) :
    IsMinOn (fun x ↦ g x + supEnvelope P (fun p y ↦ ∑ ω, p ω * Q ω y) x) X x₀ ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (g x : EReal)) x₀ +
        normalCone X x₀ +
        convexHull ℝ (⋃ p ∈ activeSupSet P (fun p y ↦ ∑ ω, p ω * Q ω y) x₀,
          {u : H | ∃ ξ : Ω → H,
            (∀ ω, ξ ω ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (Q ω y : EReal)) x₀) ∧
            u = ∑ ω, p ω • ξ ω}) := by
  have hconvP : ∀ p ∈ P, ConvexOn ℝ Set.univ (fun y ↦ ∑ ω, p ω * Q ω y) := fun p hp ↦
    convexOn_finset_sum_mul convex_univ Finset.univ (fun ω _ ↦ hP_nn p hp ω) (fun ω _ ↦ hQ ω)
  have hcontP : ∀ x : H, ContinuousOn (fun p : Ω → ℝ ↦ ∑ ω, p ω * Q ω x) P := fun x ↦
    (by fun_prop : Continuous fun p : Ω → ℝ ↦ ∑ ω, p ω * Q ω x).continuousOn
  have hv_conv : ConvexOn ℝ Set.univ (supEnvelope P (fun p y ↦ ∑ ω, p ω * Q ω y)) :=
    convexOn_supEnvelope convex_univ hP_ne hP_comp hconvP fun x _ ↦ hcontP x
  rw [isMinOn_add_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
      hX hg hv_conv hx₀,
    subdifferential_innerₗ_supEnvelope_sum_mul_eq hP_ne hP_comp hP_nn hQ x₀, add_right_comm]
end ExpectationEnvelope

/-! ### Parametric partial-minimization convexity -/

section PartialMinimization

/-- **Partial-minimization convexity** on general real vector spaces: if `φ : E × F → ℝ` is convex
on `C ⊆ E × F`, `X ⊆ E` is convex, and `V x` is the least value of `y ↦ φ (x, y)` over
`{y | (x, y) ∈ C}` for every `x ∈ X`, then `V` is convex on `X`. -/
theorem convexOn_of_isLeast_partialMin {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {C : Set (E × F)} {φ : E × F → ℝ} (hφ : ConvexOn ℝ C φ)
    {X : Set E} (hX : Convex ℝ X) {V : E → ℝ}
    (hV : ∀ x ∈ X, IsLeast ((fun y : F ↦ φ (x, y)) '' {y : F | (x, y) ∈ C}) (V x)) :
    ConvexOn ℝ X V := by
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨y₁, hy₁C, hy₁_eq⟩ := (hV x₁ hx₁).1; obtain ⟨y₂, hy₂C, hy₂_eq⟩ := (hV x₂ hx₂).1
  dsimp only at hy₁_eq hy₂_eq
  have hle : V (a • x₁ + b • x₂) ≤ φ (a • x₁ + b • x₂, a • y₁ + b • y₂) :=
    (hV _ (hX hx₁ hx₂ ha hb hab)).2 ⟨a • y₁ + b • y₂, hφ.1 hy₁C hy₂C ha hb hab, rfl⟩
  have hconv := hφ.2 hy₁C hy₂C ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv ⊢
  rw [hy₁_eq, hy₂_eq] at hconv; exact hle.trans hconv

/-- Attainment of the parametric partial infimum `sInf ((φ x) '' K)` over nonempty compact `K`. -/
theorem isLeast_sInf_partialMin {E F : Type*} [TopologicalSpace F] {K : Set F}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {φ : E → F → ℝ}
    (hcont : ∀ x : E, ContinuousOn (φ x) K) (x : E) :
    IsLeast ((φ x) '' K) (sInf ((φ x) '' K)) := by
  obtain ⟨y₀, hy₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne (hcont x)
  have hleast : IsLeast ((φ x) '' K) (φ x y₀) :=
    ⟨⟨y₀, hy₀K, rfl⟩, fun _ ⟨y, hyK, hr⟩ ↦ hr ▸ hmin hyK⟩
  rwa [hleast.csInf_eq]

/-- **Compact partial-minimization convexity (`sInf` form)**: if `K ⊆ F` is nonempty, compact, and
convex, `φ : E → F → ℝ` is jointly convex on `E × F`, and `φ x` is continuous on `K` for each `x`,
then `x ↦ sInf ((φ x) '' K)` is globally convex on `E`. -/
theorem convexOn_sInf_partialMin {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] {K : Set F} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {φ : E → F → ℝ}
    (hφ : ConvexOn ℝ Set.univ (Function.uncurry φ)) (hcont : ∀ x : E, ContinuousOn (φ x) K) :
    ConvexOn ℝ Set.univ (fun x ↦ sInf ((φ x) '' K)) := by
  refine convexOn_of_isLeast_partialMin (C := Set.univ ×ˢ K) (φ := Function.uncurry φ)
    (hφ.subset (Set.subset_univ _) (convex_univ.prod hK_conv)) convex_univ fun x _ ↦ ?_
  simpa [Set.mem_prod, Function.uncurry] using isLeast_sInf_partialMin hK_ne hK_comp hcont x
end PartialMinimization

/-! ### Domain-authentic positive and sharpness witnesses -/

section Witnesses

/-- Positive compact-Danskin witness on `EuclideanSpace ℝ (Fin 2)`: for `P = [-1, 1]` and
`Φ p x = p * x 0 + x 1`, `supEnvelope P Φ x = |x 0| + x 1`, the active set at `0` is all of
`[-1, 1]`, and the subdifferential at the kink `0` contains two distinct vectors `(-1, 1)` and
`(1, 1)` together with their midpoint `(0, 1)`. -/
private theorem supEnvelope_kink_witness_fin2 :
    let P : Set ℝ := Set.Icc (-1) 1
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun p x ↦ p * x 0 + x 1
    let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let g₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let gm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (∀ x : EuclideanSpace ℝ (Fin 2), supEnvelope P Φ x = |x 0| + x 1) ∧
      activeSupSet P Φ 0 = P ∧ g₁ ≠ g₂ ∧
      g₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (supEnvelope P Φ x : EReal)) 0 ∧
      g₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (supEnvelope P Φ x : EReal)) 0 ∧
      gm ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (supEnvelope P Φ x : EReal)) 0 := by
  intro P Φ g₁ g₂ gm
  have hP_ne : P.Nonempty := ⟨0, by norm_num [P]⟩
  have hP_comp : IsCompact P := isCompact_Icc
  have hcont (x : EuclideanSpace ℝ (Fin 2)) : ContinuousOn (fun p ↦ Φ p x) P :=
    ((continuous_id.mul continuous_const).add continuous_const).continuousOn
  have hsup (x : EuclideanSpace ℝ (Fin 2)) : supEnvelope P Φ x = |x 0| + x 1 := by
    refine le_antisymm ((supEnvelope_le_iff hP_ne hP_comp (hcont x)).2 fun p hp ↦ ?_) ?_
    · have hp_abs : |p| ≤ 1 := abs_le.2 hp
      have hmul : p * x 0 ≤ |x 0| :=
        (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (x 0)])
      linarith
    · by_cases hx0 : 0 ≤ x 0
      · simpa [Φ, abs_of_nonneg hx0] using
          le_supEnvelope hP_comp (hcont x) (p := (1 : ℝ)) (by norm_num [P])
      · simpa [Φ, abs_of_neg (not_le.1 hx0)] using
          le_supEnvelope hP_comp (hcont x) (p := (-1 : ℝ)) (by norm_num [P])
  have hact : activeSupSet P Φ 0 = P := by ext p; simp [mem_activeSupSet_iff, hsup, Φ]
  have hne : g₁ ≠ g₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [g₁, g₂] at h0
  have hconv (p : ℝ) (_ : p ∈ P) : ConvexOn ℝ Set.univ (Φ p) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have hsub_eq := subdifferential_innerₗ_supEnvelope_eq_convexHull hP_ne hP_comp hconv hcont 0
  have hmem_env (p : ℝ) (hp : p ∈ P) : WithLp.toLp 2 ![p, 1] ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (supEnvelope P Φ x : EReal)) 0 := by
    rw [hsub_eq, hact]
    refine subset_convexHull ℝ _ (Set.mem_iUnion₂.2 ⟨p, hp, ?_⟩)
    rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    rw [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Φ, dotProduct, Fin.sum_univ_two]
  have hg₁ := hmem_env (-1) (by norm_num [P]); have hg₂ := hmem_env 1 (by norm_num [P])
  have hgm : gm ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (supEnvelope P Φ x : EReal)) 0 := by
    have hmid : gm = (1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂ := by
      ext i; fin_cases i <;> norm_num [gm, g₁, g₂]
    rw [hmid]
    exact TauCeti.convex_subdifferential (innerₗ _) _ 0 hg₁ hg₂ (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨hsup, hact, hne, hg₁, hg₂, hgm⟩

/-- **Compactness sharpness witness**: on any real inner product space `H`, for the nonempty
bounded noncompact interval `P = (0, 1)` and `Φ p x = p`, every `Φ p` is globally convex and every
`p ↦ Φ p x` is continuous on `P`, yet `activeSupSet P Φ x₀ = ∅` while `0 ∈ ∂(supEnvelope P Φ)(x₀)`,
so the compact Danskin identity fails without compactness of `P`. -/
private theorem activeSupSet_noncompact_empty_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₀ : H) :
    let P : Set ℝ := Set.Ioo 0 1
    let Φ : ℝ → H → ℝ := fun p _ ↦ p
    P.Nonempty ∧ (∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p)) ∧
      (∀ x : H, ContinuousOn (fun p ↦ Φ p x) P) ∧ activeSupSet P Φ x₀ = ∅ ∧
      TauCeti.subdifferential (innerₗ H) (fun x ↦ (supEnvelope P Φ x : EReal)) x₀ ≠
        convexHull ℝ (⋃ p ∈ activeSupSet P Φ x₀,
          TauCeti.subdifferential (innerₗ H) (fun x ↦ (Φ p x : EReal)) x₀) := by
  intro P Φ
  have hsup (x : H) : supEnvelope P Φ x = 1 := by
    rw [supEnvelope_def, Set.image_id', csSup_Ioo zero_lt_one]
  have hact : activeSupSet P Φ x₀ = ∅ := by
    ext p
    simp only [mem_activeSupSet_iff, hsup, Set.mem_empty_iff_false, iff_false, not_and, Φ]
    exact fun hp ↦ hp.2.ne
  have hzero : (0 : H) ∈ TauCeti.subdifferential (innerₗ H)
      (fun x ↦ (supEnvelope P Φ x : EReal)) x₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro y; simp [hsup]
  refine ⟨⟨1 / 2, by norm_num [P]⟩, fun _ _ ↦ convexOn_const _ convex_univ,
    fun _ ↦ continuous_id.continuousOn, hact, fun heq ↦ ?_⟩
  rw [hact] at heq; simp [heq] at hzero
end Witnesses

end Optimization
