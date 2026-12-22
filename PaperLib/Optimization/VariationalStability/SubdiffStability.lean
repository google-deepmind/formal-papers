module

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalStability.GraphicalConvergence
public import PaperLib.Optimization.VariationalStability.TruncatedExcess

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent

/-!
# Quantitative Attouch–Wets Subdifferential Stability and Sharpness

Quantitative Attouch–Wets Hölder stability for convex subdifferentials in $\Gamma_0(H)$ on real
Hilbert spaces $H$, one-sided excess stability for a fixed target $g \in \Gamma_0(H)$ without
conjugate bounds on $f$, and one-dimensional sharpness counterexamples:

1. **Convex and $\Gamma_0(H)$ subdifferential-graph bridges**:
   `VariationalAnalysis.setValuedGraph_innerLimitingSubdiff_eq_of_convex_epigraph` and
   `VariationalAnalysis.InGamma0.setValuedGraph_innerLimitingSubdiff_eq` identify the graph of
   `VariationalAnalysis.innerLimitingSubdiff` with the graph of
   `TauCeti.subdifferential (innerₗ H)` whenever `epigraph f` is convex.
2. **Two-sided quantitative Attouch–Wets stability**: universal `ρ`-only constants
   `VariationalAnalysis.attouchWetsRadius` and `VariationalAnalysis.attouchWetsConst` control the
   `ρ`-truncated Hausdorff distance between subdifferential graphs at rate $O(\sqrt{\hat{d}})$ when
   origin distances to `epigraph f`, `epigraph g`, `epigraph f⋆`, and `epigraph g⋆` are `< ρ`.
3. **One-sided excess stability for fixed $g \in \Gamma_0(H)$**: constants $(\alpha, \bar{\rho})$
   depending only on $(\rho, g)$ bound the `ρ`-truncated excess of $\mathrm{gph}\,\partial f$ over
   $\mathrm{gph}\,\partial g$ for all $f \in \Gamma_0(H)$ with origin epigraph distances `< ρ`.
4. **Sharpness counterexamples on $\mathbb{R}$**: $f_n(z) = -(n + 1)z$ vs $g(z) = 0$ refutes
   $f$-independent two-sided bounds, while $g(z) = -M$ and $f(z) = -M + \frac{1}{2}z$ achieve zero
   $\bar{\rho}$-truncated epigraphical distance with $1$-truncated subdifferential excess $1 / 2$.

## Main declarations

- `VariationalAnalysis.setValuedGraph_innerLimitingSubdiff_eq_of_convex_epigraph`,
  `VariationalAnalysis.InGamma0.setValuedGraph_innerLimitingSubdiff_eq`.
- `VariationalAnalysis.attouchWetsRadius`, `VariationalAnalysis.attouchWetsConst`,
  `VariationalAnalysis.truncEdistExcess_graph_innerLimitingSubdiff_le`,
  `VariationalAnalysis.truncHausdorffEDist_graph_innerLimitingSubdiff_le`,
  `VariationalAnalysis.attouch_wets_subdiff_stability`,
  `VariationalAnalysis.truncHausdorffEDist_graph_innerLimitingSubdiff_le_ofReal_sqrt`,
  `VariationalAnalysis.truncHausdorffEDist_graph_innerLimitingSubdiff_coe_le_iSup`,
  `VariationalAnalysis.truncHausdorffEDist_graph_innerLimitingSubdiff_coe_le_ofReal_sqrt`.
- `VariationalAnalysis.exists_truncEdistExcess_graph_innerLimitingSubdiff_le`,
  `VariationalAnalysis.exists_truncEdistExcess_graph_innerLimitingSubdiff_le_ofReal_sqrt`,
  `VariationalAnalysis.exists_truncEdistExcess_graph_innerLimitingSubdiff_coe_le_ofReal_sqrt`.
- `VariationalAnalysis.attouchWets_sharpness_twoSided_seq`,
  `VariationalAnalysis.not_exists_truncHausdorffEDist_graph_bound_without_conjugate`,
  `VariationalAnalysis.attouchWets_sharpness_oneSided_of_le`,
  `VariationalAnalysis.attouchWets_sharpness_oneSided`,
  `VariationalAnalysis.not_exists_truncEdistExcess_graph_bound_without_conjugate`.

## References

* Johannes O. Royset, *Consistent approximations in composite optimization*, arXiv:2201.05250
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Part 1: Convex and $\Gamma_0(H)$ Bridges for `innerLimitingSubdiff` and `epigraph` -/

section SubdiffAndEpigraphBridges

/-- Every proper extended-real potential has a nonempty real epigraph. -/
theorem IsProperPotential.nonempty_epigraph {E : Type*} {f : E → EReal}
    (hf : IsProperPotential f) : (epigraph f).Nonempty :=
  let ⟨z₀, hz₀⟩ := hf.exists_ne_top
  ⟨(z₀, (f z₀).toReal), mem_epigraph_iff.2 (EReal.coe_toReal hz₀ (hf.ne_bot z₀)).symm.le⟩

/-- Every functional in $\Gamma_0(E)$ has a nonempty real epigraph. -/
theorem InGamma0.nonempty_epigraph {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {f : E → EReal} (hf : InGamma0 f) : (epigraph f).Nonempty :=
  hf.isProperPotential.nonempty_epigraph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph {f : H → EReal}
    (hconv : Convex ℝ (epigraph f)) (x : H) :
    innerLimitingSubdiff f x = TauCeti.subdifferential (innerₗ H) f x := by
  rw [epigraph_def] at hconv; ext v
  rw [mem_innerLimitingSubdiff_iff, limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv,
    TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  simp only [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply, innerₗ_apply_apply,
    real_inner_comm v]

/-- On any real inner product space `H`, when `epigraph f` is convex, the graph of
`innerLimitingSubdiff f` coincides with the graph of `TauCeti.subdifferential (innerₗ H) f`. -/
theorem setValuedGraph_innerLimitingSubdiff_eq_of_convex_epigraph {f : H → EReal}
    (hconv : Convex ℝ (epigraph f)) :
    setValuedGraph (innerLimitingSubdiff f) =
      setValuedGraph (TauCeti.subdifferential (innerₗ H) f) := by
  ext ⟨x, v⟩; simp only [mem_setValuedGraph_iff,
    innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph hconv]

private lemma InGamma0.innerLimitingSubdiff_eq_subdifferential {f : H → EReal}
    (hf : InGamma0 f) (x : H) :
    innerLimitingSubdiff f x = TauCeti.subdifferential (innerₗ H) f x :=
  innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph
    (by rw [epigraph_def]; exact hf.convex_epigraph) x

/-- For $f \in \Gamma_0(H)$, `setValuedGraph (innerLimitingSubdiff f)` equals
`setValuedGraph (TauCeti.subdifferential (innerₗ H) f)`. -/
theorem InGamma0.setValuedGraph_innerLimitingSubdiff_eq {f : H → EReal} (hf : InGamma0 f) :
    setValuedGraph (innerLimitingSubdiff f) =
      setValuedGraph (TauCeti.subdifferential (innerₗ H) f) := by
  ext ⟨x, v⟩
  simp only [mem_setValuedGraph_iff, hf.innerLimitingSubdiff_eq_subdifferential]

end SubdiffAndEpigraphBridges

/-! ### Part 2: Universal $\rho$-Only Constants for Quantitative Attouch–Wets Stability -/

section UniversalConstants

/-- Explicit dimension-free epigraphical truncation radius
$\bar{\rho}(\rho) = 9 \max(\rho, 0)^2 + 9 \max(\rho, 0) + 3$. -/
def attouchWetsRadius (ρ : ℝ) : ℝ := 9 * max ρ 0 ^ 2 + 9 * max ρ 0 + 3

/-- Definitional unfolding of `VariationalAnalysis.attouchWetsRadius`. -/
theorem attouchWetsRadius_def (ρ : ℝ) : attouchWetsRadius ρ = 9 * max ρ 0 ^ 2 + 9 * max ρ 0 + 3 :=
  rfl

@[grind =] theorem attouchWetsRadius_apply (ρ : ℝ) :
    attouchWetsRadius ρ = 9 * max ρ 0 ^ 2 + 9 * max ρ 0 + 3 := rfl

@[simp] theorem attouchWetsRadius_zero : attouchWetsRadius 0 = 3 := by
  rw [attouchWetsRadius_def]; norm_num

/-- For `0 ≤ ρ`, `attouchWetsRadius ρ = 9 * ρ ^ 2 + 9 * ρ + 3`. -/
theorem attouchWetsRadius_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    attouchWetsRadius ρ = 9 * ρ ^ 2 + 9 * ρ + 3 := by rw [attouchWetsRadius_def, max_eq_left hρ]

/-- `attouchWetsRadius ρ` is strictly positive for every `ρ : ℝ`. -/
theorem attouchWetsRadius_pos (ρ : ℝ) : 0 < attouchWetsRadius ρ := by
  rw [attouchWetsRadius_def]; have := le_max_right ρ 0; positivity

/-- `attouchWetsRadius ρ` is nonnegative for every `ρ : ℝ`. -/
theorem attouchWetsRadius_nonneg (ρ : ℝ) : 0 ≤ attouchWetsRadius ρ := (attouchWetsRadius_pos ρ).le

/-- Monotonicity of `attouchWetsRadius`. -/
theorem attouchWetsRadius_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    attouchWetsRadius ρ₁ ≤ attouchWetsRadius ρ₂ := by
  rw [attouchWetsRadius_def, attouchWetsRadius_def]
  nlinarith [max_le_max_right 0 h, le_max_right ρ₁ 0]

/-- Explicit dimension-free Hölder prefactor
$\alpha(\rho) = 18 \max(\rho, 0)^2 + 18 \max(\rho, 0) + 6$. -/
def attouchWetsConst (ρ : ℝ) : ℝ := 18 * max ρ 0 ^ 2 + 18 * max ρ 0 + 6

/-- Definitional unfolding of `VariationalAnalysis.attouchWetsConst`. -/
theorem attouchWetsConst_def (ρ : ℝ) : attouchWetsConst ρ = 18 * max ρ 0 ^ 2 + 18 * max ρ 0 + 6 :=
  rfl

@[grind =] theorem attouchWetsConst_apply (ρ : ℝ) :
    attouchWetsConst ρ = 18 * max ρ 0 ^ 2 + 18 * max ρ 0 + 6 := rfl

@[simp] theorem attouchWetsConst_zero : attouchWetsConst 0 = 6 := by
  rw [attouchWetsConst_def]; norm_num

/-- For `0 ≤ ρ`, `attouchWetsConst ρ = 18 * ρ ^ 2 + 18 * ρ + 6`. -/
theorem attouchWetsConst_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    attouchWetsConst ρ = 18 * ρ ^ 2 + 18 * ρ + 6 := by rw [attouchWetsConst_def, max_eq_left hρ]

/-- `attouchWetsConst ρ` is strictly positive for every `ρ : ℝ`. -/
theorem attouchWetsConst_pos (ρ : ℝ) : 0 < attouchWetsConst ρ := by
  rw [attouchWetsConst_def]; have := le_max_right ρ 0; positivity

/-- `attouchWetsConst ρ` is nonnegative for every `ρ : ℝ`. -/
theorem attouchWetsConst_nonneg (ρ : ℝ) : 0 ≤ attouchWetsConst ρ := (attouchWetsConst_pos ρ).le

/-- Monotonicity of `attouchWetsConst`. -/
theorem attouchWetsConst_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    attouchWetsConst ρ₁ ≤ attouchWetsConst ρ₂ := by
  rw [attouchWetsConst_def, attouchWetsConst_def]
  nlinarith [max_le_max_right 0 h, le_max_right ρ₁ 0]
end UniversalConstants

/-! ### Private Proximal Strong-Convexity and Epigraphical Stability Helpers -/

section PrivateNormedHelpers

private lemma le_mul_of_forall_pos_le_one {a c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → a ≤ c * (t + ε)) : a ≤ c * t := by
  by_contra! hgt; set δ : ℝ := a - c * t; have hδ : 0 < δ := sub_pos.2 hgt
  set ε : ℝ := min 1 (δ / (2 * (c + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hε_bound : ε * (2 * (c + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hcε : c * ε < δ := by nlinarith
  have hineq := h ε hε_pos (min_le_left _ _); dsimp only [δ] at hcε; linarith

private lemma ofReal_mul_sqrt_eq_rpow {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) :
    ENNReal.ofReal (α * Real.sqrt M) = ENNReal.ofReal α * ENNReal.ofReal M ^ (1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_mul hα, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg hM (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma mul_rpow_half_le_ofReal_sqrt {α M : ℝ} {η : ℝ≥0∞} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hη : η ≤ ENNReal.ofReal M) :
    ENNReal.ofReal α * η ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (α * Real.sqrt M) :=
  (ofReal_mul_sqrt_eq_rpow hα hM).symm ▸
    mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hη (by norm_num)) zero_le

private lemma epigraph_coe_eq {X : Type*} (f : X → ℝ) :
    epigraph (fun z ↦ (f z : EReal)) = {p : X × ℝ | f p.1 ≤ p.2} := by
  ext ⟨z, r⟩; simp [mem_epigraph_iff]

variable {E : Type*} [NormedAddCommGroup E]

private lemma half_norm_sub_sq_sub_le (p a b : E) {t : ℝ} (ht : ‖a - b‖ ≤ t) :
    (1 / 2 : ℝ) * (‖p - b‖ ^ 2 - ‖p - a‖ ^ 2) ≤ (‖p - a‖ + (1 / 2 : ℝ) * t) * t := by
  have h1 : ‖p - b‖ ≤ ‖p - a‖ + ‖a - b‖ := sub_add_sub_cancel p a b ▸ norm_add_le (p - a) (a - b)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (show ‖p - b‖ ≤ ‖p - a‖ + t by linarith) 2
  nlinarith [norm_nonneg (a - b)]

private lemma exists_epigraph_lt_of_infDist_lt {φ : E → EReal} {r : ℝ}
    (hφ : IsProperPotential φ) (hr : infDist (0 : E × ℝ) (epigraph φ) < r) :
    0 < r ∧ ∃ u : E, ‖u‖ ≤ r ∧ φ u ≠ ⊤ ∧ (φ u).toReal ≤ r := by
  obtain ⟨⟨u, β⟩, hmem, hd⟩ := (infDist_lt_iff hφ.nonempty_epigraph).1 hr
  rw [dist_zero_left, Prod.norm_def, Real.norm_eq_abs] at hd; rw [mem_epigraph_iff] at hmem
  have hu_top : φ u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top β) hmem
  have hu_le_β : (φ u).toReal ≤ β :=
    EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hu_top (hφ.ne_bot u)).trans_le hmem)
  exact ⟨infDist_nonneg.trans_lt hr, u, ((le_max_left _ _).trans_lt hd).le, hu_top,
    hu_le_β.trans ((le_abs_self β).trans ((le_max_right _ _).trans_lt hd).le)⟩

end PrivateNormedHelpers

section PrivateInnerProductHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma f_toReal_abs_le_radius {f g : H → EReal} {σ : ℝ} (hf : InGamma0 f) (hg : InGamma0 g)
    (hσ : 0 < σ) {z₀ v₀ u_f : H} (hz₀ : ‖z₀‖ ≤ σ) (hv₀ : ‖v₀‖ ≤ σ)
    (hsub₀ : v₀ ∈ TauCeti.subdifferential (innerₗ H) f z₀) (huf_norm : ‖u_f‖ ≤ σ)
    (huf_top : f u_f ≠ ⊤) (huf_val : (f u_f).toReal ≤ σ)
    (hmin_g : ∀ y : H, g y ≠ ⊤ → -σ * ‖y‖ - σ ≤ (g y).toReal)
    (hη : truncHausdorffEDist (attouchWetsRadius σ) (epigraph f) (epigraph g) ≤ 1) :
    |(f z₀).toReal| ≤ attouchWetsRadius σ := by
  have hR_eq : attouchWetsRadius σ = 9 * σ ^ 2 + 9 * σ + 3 := attouchWetsRadius_of_nonneg hσ.le
  have hfz₀_top : f z₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub₀
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub₀ huf_top
  rw [innerₗ_apply_apply] at hineq
  have hcs : -(2 * σ ^ 2) ≤ ⟪u_f - z₀, v₀⟫_ℝ := by
    have h2 : ‖u_f - z₀‖ ≤ 2 * σ := (norm_sub_le u_f z₀).trans (by linarith)
    nlinarith [(abs_le.1 (abs_real_inner_le_norm (u_f - z₀) v₀)).1, norm_nonneg v₀]
  set B₀ : ℝ := σ ^ 2 + 3 * σ + 2
  have hlower : -B₀ ≤ (f z₀).toReal := by
    by_contra! hlt
    have hq_epi : (z₀, -B₀) ∈ epigraph f := by
      rw [mem_epigraph_iff, ← EReal.coe_toReal hfz₀_top (hf.ne_bot z₀), EReal.coe_le_coe_iff]
      exact hlt.le
    have hq_ball : dist (z₀, -B₀) (0 : H × ℝ) ≤ attouchWetsRadius σ := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by dsimp only [B₀]; positivity), hR_eq]
      exact max_le (hz₀.trans (by nlinarith)) (by dsimp only [B₀]; nlinarith)
    have hlt_32 : (1 : ℝ≥0∞) < ENNReal.ofReal (3 / 2) :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by norm_num)
    obtain ⟨⟨y, β⟩, hy_epi, hdist⟩ := infEDist_lt_iff.1
      (((infEDist_le_truncEdistExcess hq_epi hq_ball).trans
        ((truncEdistExcess_le_truncHausdorffEDist_left _ _ _).trans hη)).trans_lt hlt_32)
    rw [edist_dist] at hdist
    have hd_real := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hdist
    rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hd_real
    have hyz₀ : ‖z₀ - y‖ < 3 / 2 := (le_max_left _ _).trans_lt hd_real
    have hβ_lt : β < -B₀ + 3 / 2 := by linarith [(abs_lt.1 ((le_max_right _ _).trans_lt hd_real)).1]
    have hy_norm : ‖y‖ ≤ σ + 3 / 2 :=
      (sub_sub_cancel z₀ y ▸ norm_sub_le z₀ (z₀ - y)).trans (by linarith)
    rw [mem_epigraph_iff] at hy_epi
    have hy_top : g y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top β) hy_epi
    have hgy_le_β : (g y).toReal ≤ β :=
      EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hy_top (hg.ne_bot y)).trans_le hy_epi)
    have hgy_min := hmin_g y hy_top; dsimp only [B₀] at hβ_lt; nlinarith
  rw [hR_eq]; exact abs_le.2 ⟨by dsimp only [B₀] at hlower; nlinarith, by nlinarith⟩
end PrivateInnerProductHelpers

section PrivateHilbertHelpers
private lemma sq_le_two_mul_of_le_two {u s : ℝ} (hu0 : 0 ≤ u) (hus : u ≤ s) (hs2 : s ≤ 2) :
    u ^ 2 ≤ 2 * s := by nlinarith

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by nlinarith

private lemma quad_lip_step_le {a b s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hab : a ≤ b) :
    (a + (1 / 2 : ℝ) * s) * s ≤ (b + 1) * s := mul_le_mul_of_nonneg_right (by linarith) hs0

private lemma norm_sub_sq_le_two_add {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖z - y‖ ^ 2 := by
  have h1 : ‖x - z‖ ≤ ‖x - y‖ + ‖z - y‖ :=
    (sub_add_sub_cancel x y z ▸ norm_add_le (x - y) (y - z)).trans_eq (by rw [norm_sub_rev y z])
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x - y‖ - ‖z - y‖)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma radial_minorant_of_conjugate_epigraph {g : H → EReal} {σ : ℝ} (hg : InGamma0 g)
    (hg_conj : infDist (0 : H × ℝ) (epigraph (TauCeti.fenchelConjugate (innerₗ H) g)) < σ) :
    0 < σ ∧ ∀ y : H, g y ≠ ⊤ → -σ * ‖y‖ - σ ≤ (g y).toReal := by
  obtain ⟨hσ_pos, w, hw_norm, hw_top, hw_val⟩ :=
    exists_epigraph_lt_of_infDist_lt hg.fenchelConjugate.isProperPotential hg_conj
  refine ⟨hσ_pos, fun y hy ↦ ?_⟩
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hy hw_top
  rw [innerₗ_apply_apply] at hfy
  nlinarith [(abs_le.1 (abs_real_inner_le_norm y w)).1, norm_nonneg y]

private lemma proximalOp_one_strong_convex_le {φ : H → EReal} (hφ : InGamma0 φ) (p₀ : H)
    {y : H} {α : ℝ} (hy : (y, α) ∈ epigraph φ) :
    (1 / 2 : ℝ) * ‖proximalOp φ 1 p₀ - y‖ ^ 2 + (φ (proximalOp φ 1 p₀)).toReal +
        (1 / 2 : ℝ) * ‖p₀ - proximalOp φ 1 p₀‖ ^ 2 ≤ α + (1 / 2 : ℝ) * ‖p₀ - y‖ ^ 2 := by
  set z := proximalOp φ 1 p₀
  have hsub := smul_sub_proximalOp_mem_subdifferential hφ.isProperPotential hφ.convex_epigraph
    hφ.lowerSemicontinuous zero_lt_one p₀
  simp only [NNReal.coe_one, inv_one, one_smul] at hsub; rw [mem_epigraph_iff] at hy
  have hy_top : φ y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top α) hy
  have hy_real : (φ y).toReal ≤ α :=
    EReal.coe_le_coe_iff.1 ((EReal.coe_toReal hy_top (hφ.ne_bot y)).trans_le hy)
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hy_top
  rw [innerₗ_apply_apply] at hineq
  have hpol : ‖p₀ - y‖ ^ 2 = ‖p₀ - z‖ ^ 2 - 2 * ⟪y - z, p₀ - z⟫_ℝ + ‖z - y‖ ^ 2 := by
    rw [show p₀ - y = (p₀ - z) - (y - z) by abel, norm_sub_sq_real (p₀ - z) (y - z),
      real_inner_comm (p₀ - z) (y - z), norm_sub_rev y z]
  linarith

private lemma proximalOp_one_norm_and_val_le {g : H → EReal} {σ : ℝ} (hg : InGamma0 g) (hσ : 0 < σ)
    {p₀ u_g : H} (hp₀ : ‖p₀‖ ≤ 2 * σ) (hu_norm : ‖u_g‖ ≤ σ) (hu_top : g u_g ≠ ⊤)
    (hu_val : (g u_g).toReal ≤ σ) (hmin : ∀ y : H, g y ≠ ⊤ → -σ * ‖y‖ - σ ≤ (g y).toReal) :
    ‖proximalOp g 1 p₀‖ ≤ 9 * σ ^ 2 + 9 * σ + 1 ∧
      |(g (proximalOp g 1 p₀)).toReal| ≤ 9 * σ ^ 2 + 9 * σ + 1 := by
  set z₁ := proximalOp g 1 p₀
  have hz₁_top : g z₁ ≠ ⊤ := apply_proximalOp_ne_top hg.isProperPotential hg.convex_epigraph
    hg.lowerSemicontinuous zero_lt_one p₀
  have hu_epi : (u_g, (g u_g).toReal) ∈ epigraph g :=
    mem_epigraph_iff.2 (EReal.coe_toReal hu_top (hg.ne_bot u_g)).symm.le
  have hsc := proximalOp_one_strong_convex_le hg p₀ hu_epi
  have hp_ug_sq : ‖p₀ - u_g‖ ^ 2 ≤ 9 * σ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le p₀ u_g).trans (show ‖p₀‖ + ‖u_g‖ ≤ 3 * σ by linarith)) 2; nlinarith
  set d : ℝ := ‖z₁ - u_g‖; have hd_nn : 0 ≤ d := norm_nonneg _
  have hz₁_le_d : ‖z₁‖ ≤ σ + d :=
    (add_sub_cancel u_g z₁ ▸ norm_add_le u_g (z₁ - u_g)).trans (add_le_add_left hu_norm d)
  have hm := hmin z₁ hz₁_top
  have hd_quad : (1 / 2 : ℝ) * d ^ 2 - σ * (σ + d) - σ ≤ σ + (9 / 2 : ℝ) * σ ^ 2 := by
    nlinarith [sq_nonneg ‖p₀ - z₁‖]
  have hd_sq : d ^ 2 ≤ (6 * σ + 1) ^ 2 := by nlinarith [sq_nonneg (d / 2 - σ)]
  have hd_le : d ≤ 6 * σ + 1 := by nlinarith
  exact ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith [sq_nonneg d, sq_nonneg ‖p₀ - z₁‖]⟩⟩

private lemma norm_sub_proximalOp_le_of_le_one {f g : H → EReal} {σ t : ℝ} (hf : InGamma0 f)
    (hg : InGamma0 g) (hσ : 0 < σ) (ht_nn : 0 ≤ t) (ht_le : t ≤ 1) {z₀ v₀ : H}
    (hz₀_σ : ‖z₀‖ ≤ σ) (hv₀_σ : ‖v₀‖ ≤ σ) (hsub₀ : v₀ ∈ TauCeti.subdifferential (innerₗ H) f z₀)
    (hz₀_prox : z₀ = proximalOp f 1 (z₀ + v₀))
    (hz₁_R₁ : ‖proximalOp g 1 (z₀ + v₀)‖ ≤ 9 * σ ^ 2 + 9 * σ + 1)
    (hgz₁_R₁ : |(g (proximalOp g 1 (z₀ + v₀))).toReal| ≤ 9 * σ ^ 2 + 9 * σ + 1)
    (hfz₀_abs : |(f z₀).toReal| ≤ attouchWetsRadius σ) (hη_ofReal : ENNReal.ofReal t =
      truncHausdorffEDist (attouchWetsRadius σ) (epigraph f) (epigraph g)) :
    ‖proximalOp g 1 (z₀ + v₀) - z₀‖ ≤ attouchWetsConst σ * Real.sqrt t := by
  set p₀ : H := z₀ + v₀; set z₁ : H := proximalOp g 1 p₀
  set RBar : ℝ := attouchWetsRadius σ; set A : ℝ := attouchWetsConst σ
  have hRBar_eq : RBar = 9 * σ ^ 2 + 9 * σ + 3 := attouchWetsRadius_of_nonneg hσ.le
  have hA_pos : 0 < A := attouchWetsConst_pos σ
  have hcoef : 36 * σ ^ 2 + 48 * σ + 24 ≤ A ^ 2 := by
    refine sub_nonneg.1 ?_; dsimp only [A]; rw [attouchWetsConst_of_nonneg hσ.le]
    ring_nf; positivity
  have hfz₀_top : f z₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub₀
  have hgz₁_top : g z₁ ≠ ⊤ := apply_proximalOp_ne_top hg.isProperPotential hg.convex_epigraph
    hg.lowerSemicontinuous zero_lt_one p₀
  have hz₀_epi : (z₀, (f z₀).toReal) ∈ epigraph f :=
    mem_epigraph_iff.2 (EReal.coe_toReal hfz₀_top (hf.ne_bot z₀)).symm.le
  have hz₁_epi : (z₁, (g z₁).toReal) ∈ epigraph g :=
    mem_epigraph_iff.2 (EReal.coe_toReal hgz₁_top (hg.ne_bot z₁)).symm.le
  have hz₀_ball : dist (z₀, (f z₀).toReal) (0 : H × ℝ) ≤ RBar := by
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hz₀_σ.trans (by rw [hRBar_eq]; nlinarith)) hfz₀_abs
  have hz₁_ball : dist (z₁, (g z₁).toReal) (0 : H × ℝ) ≤ RBar := by
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, hRBar_eq]
    exact max_le (by linarith) (by linarith)
  have hsq_bound : ‖z₁ - z₀‖ ^ 2 ≤ A ^ 2 * t := by
    refine le_mul_of_forall_pos_le_one (sq_nonneg A) fun ε hε hε1 ↦ ?_
    have htε_pos : 0 < t + ε := by linarith
    have htε_le : t + ε ≤ 2 := by linarith
    have hlt_tε : truncHausdorffEDist RBar (epigraph f) (epigraph g) < ENNReal.ofReal (t + ε) := by
      rw [← hη_ofReal]; exact (ENNReal.ofReal_lt_ofReal_iff htε_pos).2 (by linarith)
    obtain ⟨⟨y₀, α₀⟩, hy₀_epi, hd₀⟩ := infEDist_lt_iff.1
      ((infEDist_le_truncEdistExcess hz₀_epi hz₀_ball).trans_lt
        ((truncEdistExcess_le_truncHausdorffEDist_left _ _ _).trans_lt hlt_tε))
    obtain ⟨⟨y₁, α₁⟩, hy₁_epi, hd₁⟩ := infEDist_lt_iff.1
      ((infEDist_le_truncEdistExcess hz₁_epi hz₁_ball).trans_lt
        ((truncEdistExcess_le_truncHausdorffEDist_right _ _ _).trans_lt hlt_tε))
    rw [edist_dist] at hd₀ hd₁
    have hd₀_r := ((ENNReal.ofReal_lt_ofReal_iff htε_pos).1 hd₀).le
    have hd₁_r := ((ENNReal.ofReal_lt_ofReal_iff htε_pos).1 hd₁).le
    rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hd₀_r hd₁_r
    have hz₀y₀ : ‖z₀ - y₀‖ ≤ t + ε := (le_max_left _ _).trans hd₀_r
    have hα₀_le : α₀ - (f z₀).toReal ≤ t + ε := by
      linarith [(abs_le.1 ((le_max_right _ _).trans hd₀_r)).1]
    have hz₁y₁ : ‖z₁ - y₁‖ ≤ t + ε := (le_max_left _ _).trans hd₁_r
    have hα₁_le : α₁ - (g z₁).toReal ≤ t + ε := by
      linarith [(abs_le.1 ((le_max_right _ _).trans hd₁_r)).1]
    have hsc_g := proximalOp_one_strong_convex_le hg p₀ hy₀_epi
    have hsc_f := proximalOp_one_strong_convex_le hf p₀ hy₁_epi; rw [← hz₀_prox] at hsc_f
    have hpz₀ : ‖p₀ - z₀‖ ≤ σ := by rw [show p₀ - z₀ = v₀ by dsimp only [p₀]; abel]; exact hv₀_σ
    have hpz₁ : ‖p₀ - z₁‖ ≤ 9 * σ ^ 2 + 11 * σ + 1 :=
      (norm_sub_le p₀ z₁).trans (by have := norm_add_le z₀ v₀; linarith)
    have hq₀ : (1 / 2 : ℝ) * (‖p₀ - y₀‖ ^ 2 - ‖p₀ - z₀‖ ^ 2) ≤ (σ + 1) * (t + ε) :=
      (half_norm_sub_sq_sub_le p₀ z₀ y₀ hz₀y₀).trans (quad_lip_step_le htε_pos.le htε_le hpz₀)
    have hq₁ : (1 / 2 : ℝ) * (‖p₀ - y₁‖ ^ 2 - ‖p₀ - z₁‖ ^ 2) ≤
        (9 * σ ^ 2 + 11 * σ + 2) * (t + ε) :=
      (half_norm_sub_sq_sub_le p₀ z₁ y₁ hz₁y₁).trans
        ((quad_lip_step_le htε_pos.le htε_le hpz₁).trans_eq (by ring))
    have hhalf_z₁y₀ : (1 / 2 : ℝ) * ‖z₁ - y₀‖ ^ 2 ≤ (9 * σ ^ 2 + 12 * σ + 5) * (t + ε) := by
      have h0 : 0 ≤ (1 / 2 : ℝ) * ‖z₀ - y₁‖ ^ 2 := by positivity
      dsimp only [z₁] at hsc_g ⊢; linarith
    have htri_z₁z₀ := norm_sub_sq_le_two_add z₁ y₀ z₀
    have hy₀_sq := sq_le_two_mul_of_le_two (norm_nonneg _) hz₀y₀ htε_le
    exact (show ‖z₁ - z₀‖ ^ 2 ≤ (36 * σ ^ 2 + 48 * σ + 24) * (t + ε) by linarith).trans
      (mul_le_mul_of_nonneg_right hcoef htε_pos.le)
  exact le_of_sq_le_sq_nonneg (mul_nonneg hA_pos.le (Real.sqrt_nonneg t))
    (hsq_bound.trans_eq (by rw [mul_pow, Real.sq_sqrt ht_nn]))
end PrivateHilbertHelpers

/-! ### Part 3: Quantitative Two-Sided Attouch–Wets Subdifferential Stability -/

section TwoSidedAttouchWets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Master one-sided quantitative Attouch–Wets proximal excess bound**: for $f, g \in \Gamma_0(H)$
and radii $\rho \le \sigma$ with $\mathrm{dist}(0, \mathrm{epi}\,f) < \rho$,
$\mathrm{dist}(0, \mathrm{epi}\,g) < \rho$, and $\mathrm{dist}(0, \mathrm{epi}\,g^\star) < \sigma$
(no conjugate bound on $f$), the $\rho$-truncated excess of $\mathrm{gph}\,\partial f$ over
$\mathrm{gph}\,\partial g$ is bounded by `ENNReal.ofReal (attouchWetsConst σ) *
(truncHausdorffEDist (attouchWetsRadius σ) (epigraph f) (epigraph g)) ^ (1 / 2 : ℝ)`. -/
theorem truncEdistExcess_graph_innerLimitingSubdiff_le {f g : H → EReal} {ρ σ : ℝ}
    (hf : InGamma0 f) (hg : InGamma0 g) (hρσ : ρ ≤ σ)
    (hf_epi : infDist (0 : H × ℝ) (epigraph f) < ρ) (hg_epi : infDist (0 : H × ℝ) (epigraph g) < ρ)
    (hg_conj : infDist (0 : H × ℝ) (epigraph (TauCeti.fenchelConjugate (innerₗ H) g)) < σ) :
    truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) ≤ ENNReal.ofReal (attouchWetsConst σ) *
        truncHausdorffEDist (attouchWetsRadius σ) (epigraph f) (epigraph g) ^ (1 / 2 : ℝ) := by
  obtain ⟨_, u_f, huf_norm, huf_top, huf_val⟩ :=
    exists_epigraph_lt_of_infDist_lt hf.isProperPotential hf_epi
  obtain ⟨_, u_g, hug_norm, hug_top, hug_val⟩ :=
    exists_epigraph_lt_of_infDist_lt hg.isProperPotential hg_epi
  obtain ⟨hσ_pos, hmin_g⟩ := radial_minorant_of_conjugate_epigraph hg hg_conj
  set RBar : ℝ := attouchWetsRadius σ; set A : ℝ := attouchWetsConst σ
  set η : ℝ≥0∞ := truncHausdorffEDist RBar (epigraph f) (epigraph g)
  have hA_pos : 0 < A := attouchWetsConst_pos σ
  rcases eq_top_or_lt_top η with hη_top | hη_fin
  · rw [hη_top, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hA_pos).ne']; exact le_top
  rw [hf.setValuedGraph_innerLimitingSubdiff_eq, hg.setValuedGraph_innerLimitingSubdiff_eq,
    truncEdistExcess_le_iff]; rintro ⟨z₀, v₀⟩ hsub₀ hz₀v₀
  rw [mem_setValuedGraph_iff] at hsub₀; rw [dist_zero_right, Prod.norm_def] at hz₀v₀
  have hz₀_σ : ‖z₀‖ ≤ σ := ((le_max_left _ _).trans hz₀v₀).trans hρσ
  have hv₀_σ : ‖v₀‖ ≤ σ := ((le_max_right _ _).trans hz₀v₀).trans hρσ
  set p₀ : H := z₀ + v₀; set z₁ : H := proximalOp g 1 p₀
  have hz₀_prox : z₀ = proximalOp f 1 p₀ := by
    rw [eq_proximalOp_iff_mem_subdifferential hf.isProperPotential hf.convex_epigraph
      hf.lowerSemicontinuous zero_lt_one]
    simpa only [p₀, NNReal.coe_one, inv_one, one_smul, add_sub_cancel_left] using hsub₀
  have hz₁v₁_mem : (z₁, p₀ - z₁) ∈ setValuedGraph (TauCeti.subdifferential (innerₗ H) g) := by
    rw [mem_setValuedGraph_iff]; simpa only [z₁, NNReal.coe_one, inv_one, one_smul] using
      smul_sub_proximalOp_mem_subdifferential hg.isProperPotential hg.convex_epigraph
        hg.lowerSemicontinuous zero_lt_one p₀
  have hinf_z₁ : infEDist (z₀, v₀) (setValuedGraph (TauCeti.subdifferential (innerₗ H) g)) ≤
      ENNReal.ofReal ‖z₁ - z₀‖ := (infEDist_le_edist_of_mem hz₁v₁_mem).trans_eq <| by
    have hv_diff : v₀ - (p₀ - z₁) = z₁ - z₀ := by dsimp only [p₀]; abel
    rw [edist_dist, Prod.dist_eq, dist_eq_norm, dist_eq_norm, hv_diff, norm_sub_rev z₀ z₁, max_self]
  obtain ⟨hz₁_R₁, hgz₁_R₁⟩ := proximalOp_one_norm_and_val_le hg hσ_pos
    ((norm_add_le z₀ v₀).trans (by linarith)) (hug_norm.trans hρσ) hug_top
    (hug_val.trans hρσ) hmin_g
  set t : ℝ := η.toReal; have ht_nn : 0 ≤ t := ENNReal.toReal_nonneg
  have hη_ofReal : ENNReal.ofReal t = η := ENNReal.ofReal_toReal hη_fin.ne
  suffices hnorm_le : ‖z₁ - z₀‖ ≤ A * Real.sqrt t from hinf_z₁.trans
    ((ENNReal.ofReal_le_ofReal hnorm_le).trans_eq
      (by rw [ofReal_mul_sqrt_eq_rpow hA_pos.le ht_nn, hη_ofReal]))
  rcases lt_or_ge 1 t with ht_gt | ht_le
  · have hz_sum : ‖z₁ - z₀‖ ≤ A := by
      have h1 : ‖z₁ - z₀‖ ≤ ‖z₁‖ + ‖z₀‖ := norm_sub_le z₁ z₀
      rw [show A = 18 * σ ^ 2 + 18 * σ + 6 from attouchWetsConst_of_nonneg hσ_pos.le]
      dsimp only [z₁, p₀] at h1 ⊢; nlinarith [sq_nonneg σ]
    exact hz_sum.trans (le_mul_of_one_le_right hA_pos.le (Real.one_le_sqrt.2 ht_gt.le))
  · have hη_le_one : η ≤ 1 := by
      rw [← hη_ofReal, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ht_le
    exact norm_sub_proximalOp_le_of_le_one hf hg hσ_pos ht_nn ht_le hz₀_σ hv₀_σ hsub₀ hz₀_prox
      hz₁_R₁ hgz₁_R₁ (f_toReal_abs_le_radius hf hg hσ_pos hz₀_σ hv₀_σ hsub₀
        (huf_norm.trans hρσ) huf_top (huf_val.trans hρσ) hmin_g hη_le_one) hη_ofReal

section UniversalRhoBounds
variable {f g : H → EReal} {ρ : ℝ} (hf : InGamma0 f) (hg : InGamma0 g)
  (hρ : max (max (infDist (0 : H × ℝ) (epigraph f)) (infDist (0 : H × ℝ) (epigraph g)))
    (max (infDist (0 : H × ℝ) (epigraph (TauCeti.fenchelConjugate (innerₗ H) f)))
      (infDist (0 : H × ℝ) (epigraph (TauCeti.fenchelConjugate (innerₗ H) g)))) < ρ)
include hf hg hρ
/-- **Quantitative two-sided Attouch–Wets subdifferential stability**: on any real Hilbert space
`H`, if $f, g \in \Gamma_0(H)$ and $\rho$ strictly exceeds the distances from `0` to `epigraph f`,
`epigraph g`, `epigraph f⋆`, and `epigraph g⋆`, then the `ρ`-truncated Hausdorff distance between
subdifferential graphs is bounded with constants `(attouchWetsConst ρ, attouchWetsRadius ρ)`. -/
theorem truncHausdorffEDist_graph_innerLimitingSubdiff_le :
    truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) ≤ ENNReal.ofReal (attouchWetsConst ρ) *
        truncHausdorffEDist (attouchWetsRadius ρ) (epigraph f) (epigraph g) ^ (1 / 2 : ℝ) := by
  have h12 := (le_max_left _ _).trans_lt hρ; have h34 := (le_max_right _ _).trans_lt hρ
  rw [truncHausdorffEDist_le_iff_truncEdistExcess]
  refine ⟨truncEdistExcess_graph_innerLimitingSubdiff_le hf hg le_rfl
      ((le_max_left _ _).trans_lt h12) ((le_max_right _ _).trans_lt h12)
      ((le_max_right _ _).trans_lt h34), ?_⟩
  rw [truncHausdorffEDist_comm (attouchWetsRadius ρ) (epigraph f) (epigraph g)]
  exact truncEdistExcess_graph_innerLimitingSubdiff_le hg hf le_rfl
    ((le_max_right _ _).trans_lt h12) ((le_max_left _ _).trans_lt h12)
    ((le_max_left _ _).trans_lt h34)

/-- Full two-step quantitative Attouch–Wets chain dominating both the asymmetric `ρ`-truncated
excess and the `ρ`-truncated Hausdorff distance of subdifferential graphs. -/
theorem attouch_wets_subdiff_stability :
    truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) ≤
      truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) ∧
    truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) ≤ ENNReal.ofReal (attouchWetsConst ρ) *
        truncHausdorffEDist (attouchWetsRadius ρ) (epigraph f) (epigraph g) ^ (1 / 2 : ℝ) :=
  ⟨truncEdistExcess_le_truncHausdorffEDist_left ρ _ _,
    truncHausdorffEDist_graph_innerLimitingSubdiff_le hf hg hρ⟩

/-- `Real.sqrt` form of the two-sided quantitative Attouch–Wets subdifferential bound. -/
theorem truncHausdorffEDist_graph_innerLimitingSubdiff_le_ofReal_sqrt {M : ℝ} (hM : 0 ≤ M)
    (hepi : truncHausdorffEDist (attouchWetsRadius ρ) (epigraph f) (epigraph g) ≤
      ENNReal.ofReal M) :
    truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) ≤
      ENNReal.ofReal (attouchWetsConst ρ * Real.sqrt M) :=
  (truncHausdorffEDist_graph_innerLimitingSubdiff_le hf hg hρ).trans
    (mul_rpow_half_le_ofReal_sqrt (attouchWetsConst_nonneg ρ) hM hepi)
end UniversalRhoBounds

section RealValuedBounds
variable {f g : H → ℝ} {ρ : ℝ} (hf : InGamma0 (fun z ↦ (f z : EReal)))
  (hg : InGamma0 (fun z ↦ (g z : EReal)))
  (hρ : max (max (infDist (0 : H × ℝ) (epigraph (fun z ↦ (f z : EReal))))
      (infDist (0 : H × ℝ) (epigraph (fun z ↦ (g z : EReal)))))
    (max (infDist (0 : H × ℝ)
        (epigraph (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)))))
      (infDist (0 : H × ℝ)
        (epigraph (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (g z : EReal)))))) < ρ)
include hf hg hρ
/-- Uniform-supremum corollary of quantitative Attouch–Wets subdifferential stability for
real-valued potentials `f, g : H → ℝ` whose `EReal` lifts belong to $\Gamma_0(H)$. -/
theorem truncHausdorffEDist_graph_innerLimitingSubdiff_coe_le_iSup :
    truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff (fun z ↦ (f z : EReal))))
        (setValuedGraph (innerLimitingSubdiff (fun z ↦ (g z : EReal)))) ≤
      ENNReal.ofReal (attouchWetsConst ρ) *
        (⨆ z ∈ closedBall (0 : H) (attouchWetsRadius ρ), edist (f z) (g z)) ^ (1 / 2 : ℝ) := by
  refine (truncHausdorffEDist_graph_innerLimitingSubdiff_le hf hg hρ).trans
    (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) zero_le)
  rw [epigraph_coe_eq f, epigraph_coe_eq g]; exact truncHausdorffEDist_epigraph_le _ f g

/-- Real-constant uniform-supremum `Real.sqrt` corollary of quantitative Attouch–Wets
subdifferential stability for real-valued potentials `f, g : H → ℝ`. -/
theorem truncHausdorffEDist_graph_innerLimitingSubdiff_coe_le_ofReal_sqrt {M : ℝ}
    (hfg : ∀ z ∈ closedBall (0 : H) (attouchWetsRadius ρ), |f z - g z| ≤ M) :
    truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff (fun z ↦ (f z : EReal))))
        (setValuedGraph (innerLimitingSubdiff (fun z ↦ (g z : EReal)))) ≤
      ENNReal.ofReal (attouchWetsConst ρ * Real.sqrt M) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfg 0 (mem_closedBall_self (attouchWetsRadius_nonneg ρ)))
  refine truncHausdorffEDist_graph_innerLimitingSubdiff_le_ofReal_sqrt hf hg hρ hM ?_
  rw [epigraph_coe_eq f, epigraph_coe_eq g]; exact truncHausdorffEDist_epigraph_le_ofReal hfg
end RealValuedBounds
end TwoSidedAttouchWets

/-! ### Part 4: One-Sided Excess Stability for Fixed Target $g \in \Gamma_0(H)$ -/
section OneSidedFixedTarget
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-sided quantitative Attouch–Wets excess stability for fixed $g \in \Gamma_0(H)$**: given
$g \in \Gamma_0(H)$ and $\rho \in \mathbb{R}$, there exist $\alpha, \bar{\rho} \ge 0$ depending
only on $(\rho, g)$ (quantified before $f$) bounding the `ρ`-truncated subdifferential excess for
all $f \in \Gamma_0(H)$ with origin epigraph distances strictly below `ρ`. -/
theorem exists_truncEdistExcess_graph_innerLimitingSubdiff_le {g : H → EReal} (hg : InGamma0 g)
    (ρ : ℝ) :
    ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ {f : H → EReal}, InGamma0 f →
      max (infDist (0 : H × ℝ) (epigraph f)) (infDist (0 : H × ℝ) (epigraph g)) < ρ →
      truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff f))
          (setValuedGraph (innerLimitingSubdiff g)) ≤
        ENNReal.ofReal α * truncHausdorffEDist ρBar (epigraph f) (epigraph g) ^ (1 / 2 : ℝ) := by
  let σ : ℝ := max ρ (infDist (0 : H × ℝ) (epigraph (TauCeti.fenchelConjugate (innerₗ H) g))) + 1
  exact ⟨attouchWetsConst σ, attouchWetsConst_nonneg σ, attouchWetsRadius σ,
    attouchWetsRadius_nonneg σ, fun hf hρ ↦ truncEdistExcess_graph_innerLimitingSubdiff_le hf hg
      ((le_max_left _ _).trans (by dsimp only [σ]; linarith)) ((le_max_left _ _).trans_lt hρ)
      ((le_max_right _ _).trans_lt hρ) ((le_max_right _ _).trans_lt (by dsimp only [σ]; linarith))⟩

/-- `Real.sqrt` form of the one-sided fixed-target quantitative Attouch–Wets excess estimate. -/
theorem exists_truncEdistExcess_graph_innerLimitingSubdiff_le_ofReal_sqrt {g : H → EReal}
    (hg : InGamma0 g) (ρ : ℝ) :
    ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ {f : H → EReal} {M : ℝ}, InGamma0 f →
      max (infDist (0 : H × ℝ) (epigraph f)) (infDist (0 : H × ℝ) (epigraph g)) < ρ →
      0 ≤ M → truncHausdorffEDist ρBar (epigraph f) (epigraph g) ≤ ENNReal.ofReal M →
      truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff f))
          (setValuedGraph (innerLimitingSubdiff g)) ≤ ENNReal.ofReal (α * Real.sqrt M) := by
  obtain ⟨α, hα, ρBar, hρBar, hbound⟩ := exists_truncEdistExcess_graph_innerLimitingSubdiff_le hg ρ
  exact ⟨α, hα, ρBar, hρBar, fun hf hρ hM hepi ↦
    (hbound hf hρ).trans (mul_rpow_half_le_ofReal_sqrt hα hM hepi)⟩

/-- Uniform-supremum `Real.sqrt` corollary of the one-sided fixed-target Attouch–Wets excess
estimate for real-valued potentials `f, g : H → ℝ` whose `EReal` lifts lie in $\Gamma_0(H)$. -/
theorem exists_truncEdistExcess_graph_innerLimitingSubdiff_coe_le_ofReal_sqrt {g : H → ℝ}
    (hg : InGamma0 (fun z ↦ (g z : EReal))) (ρ : ℝ) :
    ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ {f : H → ℝ} {M : ℝ}, InGamma0 (fun z ↦ (f z : EReal)) →
      max (infDist (0 : H × ℝ) (epigraph (fun z ↦ (f z : EReal))))
        (infDist (0 : H × ℝ) (epigraph (fun z ↦ (g z : EReal)))) < ρ →
      (∀ z ∈ closedBall (0 : H) ρBar, |f z - g z| ≤ M) →
      truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff (fun z ↦ (f z : EReal))))
          (setValuedGraph (innerLimitingSubdiff (fun z ↦ (g z : EReal)))) ≤
        ENNReal.ofReal (α * Real.sqrt M) := by
  obtain ⟨α, hα, ρBar, hρBar, hbound⟩ :=
    exists_truncEdistExcess_graph_innerLimitingSubdiff_le_ofReal_sqrt hg ρ
  refine ⟨α, hα, ρBar, hρBar, fun {f M} hf hρ hfg ↦
    hbound hf hρ ((abs_nonneg _).trans (hfg 0 (mem_closedBall_self hρBar))) ?_⟩
  rw [epigraph_coe_eq f, epigraph_coe_eq g]; exact truncHausdorffEDist_epigraph_le_ofReal hfg

end OneSidedFixedTarget

/-! ### Part 5: One-Dimensional Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma inGamma0_of_eq_affine_real {f : ℝ → EReal} (a b : ℝ)
    (hf : ∀ z, f z = ((a * z + b : ℝ) : EReal)) : InGamma0 f := by
  rw [funext hf, inGamma0_iff, isProperPotential_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, (continuous_coe_real_ereal.comp
    ((continuous_const.mul continuous_id).add continuous_const)).lowerSemicontinuous, ?_⟩
  rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ u v hu hv huv
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff]
    at h₁ h₂ ⊢
  rw [show a * (u * x₁ + v * x₂) + b = u * (a * x₁ + b) + v * (a * x₂ + b) by
    linear_combination b * huv.symm]; nlinarith

private lemma setValuedGraph_innerLimitingSubdiff_of_eq_affine_real {f : ℝ → EReal} (a b : ℝ)
    (hf : ∀ z, f z = ((a * z + b : ℝ) : EReal)) :
    setValuedGraph (innerLimitingSubdiff f) = {p : ℝ × ℝ | p.2 = a} := by
  rw [(inGamma0_of_eq_affine_real a b hf).setValuedGraph_innerLimitingSubdiff_eq, funext hf]
  ext ⟨x, v⟩; rw [mem_setValuedGraph_iff, TauCeti.mem_subdifferential_coe_iff]
  simp only [mem_ofPred_eq, innerₗ_apply_apply, inner, star_trivial, RCLike.re_to_real]
  exact ⟨fun h ↦ by linarith [h (x + 1), h (x - 1)], fun hv x' ↦ by subst hv; linarith⟩

private lemma truncEdistExcess_const_snd_le (ρ a b : ℝ) :
    truncEdistExcess ρ {p : ℝ × ℝ | p.2 = b} {p : ℝ × ℝ | p.2 = a} ≤ ENNReal.ofReal |b - a| := by
  rw [truncEdistExcess_le_iff]; rintro ⟨z, v⟩ (hv : v = b) _; subst hv
  refine (infEDist_le_edist_of_mem (show (z, a) ∈ {p : ℝ × ℝ | p.2 = a} from rfl)).trans_eq ?_
  rw [edist_dist, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]

private lemma truncEdistExcess_const_snd_eq {ρ a b : ℝ} (hb : |b| ≤ ρ) :
    truncEdistExcess ρ {p : ℝ × ℝ | p.2 = b} {p : ℝ × ℝ | p.2 = a} = ENNReal.ofReal |b - a| := by
  refine le_antisymm (truncEdistExcess_const_snd_le ρ a b) ?_
  have h0b_ball : dist ((0 : ℝ), b) (0 : ℝ × ℝ) ≤ ρ := by
    rw [dist_zero_right, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg b)]
    exact hb
  refine (le_infEDist.2 ?_).trans
    (infEDist_le_truncEdistExcess (show ((0 : ℝ), b) ∈ {p : ℝ × ℝ | p.2 = b} from rfl) h0b_ball)
  rintro ⟨z, v⟩ (hv : v = a); subst hv
  rw [edist_dist, Prod.dist_eq, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma infDist_zero_epigraph_eq_zero {f : ℝ → EReal} (hf0 : f 0 ≤ (0 : EReal)) :
    infDist (0 : ℝ × ℝ) (epigraph f) = 0 := infDist_zero_of_mem (mem_epigraph_iff.2 hf0)

/-- **Sharpness counterexample (3a) on $\mathbb{R}$**: with $\rho = 1$, $g(z) = 0$, and
$f_n(z) = -(n + 1)z$, all lie in $\Gamma_0(\mathbb{R})$ with zero epigraphical origin distances and
$\hat{d}_{\bar{\rho}}(\mathrm{epi}\,f_n, \mathrm{epi}\,g) \le \bar{\rho}$ for $\bar{\rho} \ge 0$,
yet $\hat{d}_1(\mathrm{gph}\,\partial f_n, \mathrm{gph}\,\partial g) = n + 1$. -/
theorem attouchWets_sharpness_twoSided_seq :
    InGamma0 (fun _ : ℝ ↦ (0 : EReal)) ∧
      (∀ n : ℕ, InGamma0 (fun z : ℝ ↦ ((-(((n : ℝ) + 1) * z) : ℝ) : EReal))) ∧
      infDist (0 : ℝ × ℝ) (epigraph (fun _ : ℝ ↦ (0 : EReal))) = 0 ∧
      (∀ n : ℕ, infDist (0 : ℝ × ℝ)
        (epigraph (fun z : ℝ ↦ ((-(((n : ℝ) + 1) * z) : ℝ) : EReal))) = 0) ∧
      (∀ (n : ℕ) {ρBar : ℝ}, 0 ≤ ρBar → truncHausdorffEDist ρBar
        (epigraph (fun z : ℝ ↦ ((-(((n : ℝ) + 1) * z) : ℝ) : EReal)))
        (epigraph (fun _ : ℝ ↦ (0 : EReal))) ≤ ENNReal.ofReal ρBar) ∧
      (∀ n : ℕ, truncHausdorffEDist 1 (setValuedGraph
          (innerLimitingSubdiff (fun z : ℝ ↦ ((-(((n : ℝ) + 1) * z) : ℝ) : EReal))))
        (setValuedGraph (innerLimitingSubdiff (fun _ : ℝ ↦ (0 : EReal)))) =
        ENNReal.ofReal ((n : ℝ) + 1)) := by
  have hg_aff : ∀ z : ℝ, (0 : EReal) = ((0 * z + 0 : ℝ) : EReal) := fun _ ↦ by simp
  have hf_aff (n : ℕ) : ∀ z : ℝ,
      ((-(((n : ℝ) + 1) * z) : ℝ) : EReal) = ((-((n : ℝ) + 1) * z + 0 : ℝ) : EReal) :=
    fun _ ↦ EReal.coe_eq_coe_iff.2 (by ring)
  have h0_g : (0 : ℝ × ℝ) ∈ epigraph (fun _ : ℝ ↦ (0 : EReal)) := mem_epigraph_iff.2 le_rfl
  have h0_f (n : ℕ) :
      (0 : ℝ × ℝ) ∈ epigraph (fun z : ℝ ↦ ((-(((n : ℝ) + 1) * z) : ℝ) : EReal)) :=
    mem_epigraph_iff.2 (by simp)
  refine ⟨inGamma0_of_eq_affine_real 0 0 hg_aff,
    fun n ↦ inGamma0_of_eq_affine_real (-((n : ℝ) + 1)) 0 (hf_aff n),
    infDist_zero_of_mem h0_g, fun n ↦ infDist_zero_of_mem (h0_f n),
    fun n {_} _ ↦ truncHausdorffEDist_le_iff.2
      ⟨fun p _ hp ↦ (infEDist_le_edist_of_mem h0_g).trans
        (edist_dist p 0 ▸ ENNReal.ofReal_le_ofReal hp),
       fun p _ hp ↦ (infEDist_le_edist_of_mem (h0_f n)).trans
        (edist_dist p 0 ▸ ENNReal.ofReal_le_ofReal hp)⟩, fun n ↦ ?_⟩
  rw [setValuedGraph_innerLimitingSubdiff_of_eq_affine_real (-((n : ℝ) + 1)) 0 (hf_aff n),
    setValuedGraph_innerLimitingSubdiff_of_eq_affine_real 0 0 hg_aff,
    truncHausdorffEDist_def, truncEdistExcess_const_snd_eq (by norm_num : |(0 : ℝ)| ≤ 1)]
  have hle := truncEdistExcess_const_snd_le 1 0 (-((n : ℝ) + 1))
  rw [sub_zero, abs_neg, abs_of_pos (by positivity)] at hle
  rw [sub_neg_eq_add, zero_add, abs_of_pos (by positivity)]; exact max_eq_right hle

/-- Refutation of $f$-independent constants $(\alpha, \bar{\rho})$ for the two-sided truncated
Hausdorff subdifferential bound on $\mathbb{R}$ without conjugate bounds on $f$. -/
theorem not_exists_truncHausdorffEDist_graph_bound_without_conjugate :
    ¬ ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ f : ℝ → EReal, InGamma0 f →
      max (infDist (0 : ℝ × ℝ) (epigraph f))
        (infDist (0 : ℝ × ℝ) (epigraph (fun _ : ℝ ↦ (0 : EReal)))) < 1 →
      truncHausdorffEDist 1 (setValuedGraph (innerLimitingSubdiff f))
          (setValuedGraph (innerLimitingSubdiff (fun _ : ℝ ↦ (0 : EReal)))) ≤
        ENNReal.ofReal α * truncHausdorffEDist ρBar (epigraph f)
          (epigraph (fun _ : ℝ ↦ (0 : EReal))) ^ (1 / 2 : ℝ) := by
  rintro ⟨α, hα, ρBar, hρBar, hbound⟩
  obtain ⟨_, hf_gam, hg_dist, hf_dist, hepi, hgraph⟩ := attouchWets_sharpness_twoSided_seq
  set n : ℕ := ⌊α * Real.sqrt ρBar⌋₊ + 1
  let fn : ℝ → EReal := fun z ↦ ((-(((n : ℝ) + 1) * z) : ℝ) : EReal)
  have hmax : max (infDist (0 : ℝ × ℝ) (epigraph fn))
      (infDist (0 : ℝ × ℝ) (epigraph (fun _ : ℝ ↦ (0 : EReal)))) < 1 := by
    rw [hf_dist n, hg_dist, max_self]; exact zero_lt_one
  have hineq := (hbound fn (hf_gam n) hmax).trans
    (mul_rpow_half_le_ofReal_sqrt hα hρBar (hepi n hρBar))
  rw [hgraph n] at hineq
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hα (Real.sqrt_nonneg ρBar))).1 hineq
  have hgt : α * Real.sqrt ρBar < (n : ℝ) := by
    dsimp only [n]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  linarith

/-- **Sharp parametric one-sided shift family on $\mathbb{R}$**: for $\bar{\rho} \ge 0$ and
$M \ge \frac{3}{2}\bar{\rho}$, $g(z) = -M$ and $f(z) = -M + \frac{1}{2}z$ lie in
$\Gamma_0(\mathbb{R})$ with zero origin epigraph distances and
$\hat{d}_{\bar{\rho}}(\mathrm{epi}\,f, \mathrm{epi}\,g) = 0$, while
$\mathrm{exs}_1(\mathrm{gph}\,\partial f; \mathrm{gph}\,\partial g) = \frac{1}{2}$. -/
theorem attouchWets_sharpness_oneSided_of_le {ρBar M : ℝ} (hρBar : 0 ≤ ρBar)
    (hM : (3 / 2 : ℝ) * ρBar ≤ M) :
    InGamma0 (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal)) ∧
      InGamma0 (fun _ : ℝ ↦ ((-M : ℝ) : EReal)) ∧
      infDist (0 : ℝ × ℝ) (epigraph (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal))) = 0 ∧
      infDist (0 : ℝ × ℝ) (epigraph (fun _ : ℝ ↦ ((-M : ℝ) : EReal))) = 0 ∧
      truncHausdorffEDist ρBar (epigraph (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal)))
        (epigraph (fun _ : ℝ ↦ ((-M : ℝ) : EReal))) = 0 ∧
      truncEdistExcess 1 (setValuedGraph
          (innerLimitingSubdiff (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal))))
        (setValuedGraph (innerLimitingSubdiff (fun _ : ℝ ↦ ((-M : ℝ) : EReal)))) =
        ENNReal.ofReal (1 / 2) := by
  have hf_aff : ∀ z : ℝ,
      ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal) = (((1 / 2 : ℝ) * z + -M : ℝ) : EReal) :=
    fun _ ↦ EReal.coe_eq_coe_iff.2 (by ring)
  have hg_aff : ∀ z : ℝ, ((-M : ℝ) : EReal) = ((0 * z + -M : ℝ) : EReal) :=
    fun _ ↦ EReal.coe_eq_coe_iff.2 (by ring)
  have hball_f : closedBall (0 : ℝ × ℝ) ρBar ⊆
      epigraph (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal)) := by
    rintro ⟨z, t⟩ hzt
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hzt
    rw [mem_epigraph_iff, EReal.coe_le_coe_iff]
    linarith [(abs_le.1 ((le_max_left _ _).trans hzt)).2,
      (abs_le.1 ((le_max_right _ _).trans hzt)).1]
  have hball_g : closedBall (0 : ℝ × ℝ) ρBar ⊆ epigraph (fun _ : ℝ ↦ ((-M : ℝ) : EReal)) := by
    rintro ⟨z, t⟩ hzt
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hzt
    rw [mem_epigraph_iff, EReal.coe_le_coe_iff]
    linarith [(abs_le.1 ((le_max_right _ _).trans hzt)).1]
  refine ⟨inGamma0_of_eq_affine_real (1 / 2) (-M) hf_aff,
    inGamma0_of_eq_affine_real 0 (-M) hg_aff,
    infDist_zero_epigraph_eq_zero (by rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith),
    infDist_zero_epigraph_eq_zero (by rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith),
    ?_, ?_⟩
  · rw [truncHausdorffEDist_def, truncEdistExcess_of_subset (inter_subset_right.trans hball_g),
      truncEdistExcess_of_subset (inter_subset_right.trans hball_f), max_self]
  · rw [setValuedGraph_innerLimitingSubdiff_of_eq_affine_real (1 / 2) (-M) hf_aff,
      setValuedGraph_innerLimitingSubdiff_of_eq_affine_real 0 (-M) hg_aff,
      truncEdistExcess_const_snd_eq (by norm_num : |(1 / 2 : ℝ)| ≤ 1)]; norm_num

/-- **Sharpness counterexample (3b) on $\mathbb{R}$**: for any $\alpha \in \mathbb{R}$ and
$\bar{\rho} \ge 0$, setting $M = \frac{3}{2}\bar{\rho} + 1$, $g(z) = -M$, and
$f(z) = -M + \frac{1}{2}z$ gives $\hat{d}_{\bar{\rho}}(\mathrm{epi}\,f, \mathrm{epi}\,g) = 0$ and
$\mathrm{exs}_1(\mathrm{gph}\,\partial f; \mathrm{gph}\,\partial g) = \frac{1}{2} > 0$, refuting
the one-sided bound with constants $(\alpha, \bar{\rho})$. -/
theorem attouchWets_sharpness_oneSided (α : ℝ) {ρBar M : ℝ} (hρBar : 0 ≤ ρBar)
    (hM : M = (3 / 2 : ℝ) * ρBar + 1) :
    InGamma0 (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal)) ∧
      InGamma0 (fun _ : ℝ ↦ ((-M : ℝ) : EReal)) ∧
      infDist (0 : ℝ × ℝ) (epigraph (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal))) = 0 ∧
      infDist (0 : ℝ × ℝ) (epigraph (fun _ : ℝ ↦ ((-M : ℝ) : EReal))) = 0 ∧
      truncHausdorffEDist ρBar (epigraph (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal)))
        (epigraph (fun _ : ℝ ↦ ((-M : ℝ) : EReal))) = 0 ∧
      truncEdistExcess 1 (setValuedGraph
          (innerLimitingSubdiff (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal))))
        (setValuedGraph (innerLimitingSubdiff (fun _ : ℝ ↦ ((-M : ℝ) : EReal)))) =
        ENNReal.ofReal (1 / 2) ∧
      ¬ (truncEdistExcess 1 (setValuedGraph
            (innerLimitingSubdiff (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal))))
          (setValuedGraph (innerLimitingSubdiff (fun _ : ℝ ↦ ((-M : ℝ) : EReal)))) ≤
        ENNReal.ofReal α * truncHausdorffEDist ρBar
          (epigraph (fun z : ℝ ↦ ((-M + (1 / 2 : ℝ) * z : ℝ) : EReal)))
          (epigraph (fun _ : ℝ ↦ ((-M : ℝ) : EReal))) ^ (1 / 2 : ℝ)) := by
  obtain ⟨hf, hg, hdf, hdg, hepi, hexs⟩ :=
    attouchWets_sharpness_oneSided_of_le (M := M) hρBar (by linarith)
  refine ⟨hf, hg, hdf, hdg, hepi, hexs, ?_⟩
  rw [hexs, hepi, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero,
    nonpos_iff_eq_zero]
  exact (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / 2)).ne'

/-- Refutation of $g$-independent ($\rho$-only) constants $(\alpha, \bar{\rho})$ for the one-sided
subdifferential excess bound on $\mathbb{R}$ without conjugate epigraph bounds. -/
theorem not_exists_truncEdistExcess_graph_bound_without_conjugate :
    ¬ ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ f g : ℝ → EReal, InGamma0 f → InGamma0 g →
      max (infDist (0 : ℝ × ℝ) (epigraph f)) (infDist (0 : ℝ × ℝ) (epigraph g)) < 1 →
      truncEdistExcess 1 (setValuedGraph (innerLimitingSubdiff f))
          (setValuedGraph (innerLimitingSubdiff g)) ≤
        ENNReal.ofReal α * truncHausdorffEDist ρBar (epigraph f) (epigraph g) ^ (1 / 2 : ℝ) := by
  rintro ⟨α, -, ρBar, hρBar, hbound⟩
  obtain ⟨hf, hg, hdf, hdg, _, _, hnot⟩ := attouchWets_sharpness_oneSided α hρBar rfl
  exact hnot (hbound _ _ hf hg (by rw [hdf, hdg, max_self]; exact zero_lt_one))

end SharpnessCounterexamples

end VariationalAnalysis
