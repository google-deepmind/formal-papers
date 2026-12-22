module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Modulus of Smoothness, Uniform Smoothness, and Lindenstrauss Duality

This module develops Lindenstrauss's modulus of smoothness `NormedSpace.modulusOfSmoothness`,
the class `NormedSpace.IsUniformlySmooth` of uniformly smooth real seminormed spaces, and the
quantitative Legendre–Fenchel duality between `NormedSpace.modulusOfSmoothness` and
`TauCeti.modulusOfConvexity` on continuous duals over `RCLike` scalars without completeness or
reflexivity hypotheses.

## Main declarations

- `NormedSpace.modulusOfSmoothness`: Lindenstrauss's closed-unit-ball modulus of smoothness
  $\rho_E(\tau) = \sup(\{0\} \cup \{(\|x + \tau y\| + \|x - \tau y\|) / 2 - 1 : x, y \in B_E\})$.
- `NormedSpace.IsUniformlySmooth`: uniform smoothness $\lim_{\tau \to 0^+} \rho_E(\tau) / \tau = 0$.
- `NormedSpace.convexOn_modulusOfSmoothness`, `NormedSpace.monotoneOn_modulusOfSmoothness`,
  `NormedSpace.modulusOfSmoothness_eq_sSup`, `NormedSpace.modulusOfSmoothness_eq_sSup_sphere`:
  convexity, monotonicity on $[0, \infty)$, and closed-ball / unit-sphere supremum formulas.
- `LinearIsometry.modulusOfSmoothness_le`, `LinearIsometryEquiv.modulusOfSmoothness_eq`,
  `Submodule.isUniformlySmooth`, `LinearIsometryEquiv.isUniformlySmooth_iff`: monotonicity and
  invariance under linear isometric embeddings and subspaces.
- `NormedSpace.modulusOfSmoothness_strongDual_eq`,
  `NormedSpace.modulusOfSmoothness_eq_sSup_strongDual`,
  `NormedSpace.modulusOfSmoothness_doubleDual_eq`: Lindenstrauss's two duality formulas and bidual
  invariance $\rho_{E^{**}}(\tau) = \rho_E(\tau)$.
- `NormedSpace.isUniformlySmooth_strongDual_iff`,
  `NormedSpace.isUniformlySmooth_iff_uniformConvexSpace_strongDual`,
  `NormedSpace.IsUniformlySmooth.toIsSmoothNorm`,
  `NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth`: qualitative duality with
  `UniformConvexSpace`, smoothness of uniformly smooth normed spaces, and the Milman–Pettis
  reflexivity theorem for uniformly smooth Banach spaces.
- `InnerProductSpace.modulusOfSmoothness_le`,
  `InnerProductSpace.modulusOfSmoothness_eq_of_ortho`,
  `InnerProductSpace.isUniformlySmooth`, `NormedSpace.modulusOfSmoothness_pi_fin_two`,
  `NormedSpace.not_isUniformlySmooth_pi_fin_two`: exact Hilbert-space modulus
  $\sqrt{1 + \tau^2} - 1$ and $\ell^\infty_2$ non-uniform-smoothness witness.
-/

public section

open Filter Function Metric RCLike Real Set

namespace NormedSpace

section Seminormed

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lindenstrauss's closed-unit-ball modulus of smoothness of a real seminormed space `E`,
inserting `0` so that $\rho_E(\tau) = 0$ when the seminorm of `E` vanishes identically:
$\rho_E(\tau) = \sup(\{0\} \cup \{(\|x + \tau y\| + \|x - \tau y\|) / 2 - 1 : x, y \in B_E\})$. -/
noncomputable def modulusOfSmoothness (τ : ℝ) : ℝ :=
  sSup (insert 0 {d | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
    d = (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1})

/-- Defining supremum formula for `NormedSpace.modulusOfSmoothness`. -/
theorem modulusOfSmoothness_def (τ : ℝ) :
    modulusOfSmoothness E τ =
      sSup (insert 0 {d | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        d = (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1}) :=
  (rfl)

private lemma norm_add_smul_le_one_add_abs {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (τ : ℝ) :
    ‖x + τ • y‖ ≤ 1 + |τ| :=
  (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; nlinarith [abs_nonneg τ])

private theorem bddAbove_modulusSet (τ : ℝ) :
    BddAbove (insert (0 : ℝ) {d | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      d = (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1}) := by
  refine ⟨|τ|, ?_⟩
  rintro d (rfl | ⟨x, y, hx, hy, rfl⟩)
  · exact abs_nonneg τ
  · have h1 := norm_add_smul_le_one_add_abs E hx hy τ
    have h2 : ‖x - τ • y‖ ≤ 1 + |τ| := by
      simpa [sub_eq_add_neg, smul_neg] using
        norm_add_smul_le_one_add_abs E hx (norm_neg y ▸ hy : ‖-y‖ ≤ 1) τ
    linarith

/-- Upper-bound characterization of `NormedSpace.modulusOfSmoothness` without unfolding `sSup`. -/
theorem modulusOfSmoothness_le_iff {τ c : ℝ} :
    modulusOfSmoothness E τ ≤ c ↔ 0 ≤ c ∧
      ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1 ≤ c := by
  rw [modulusOfSmoothness, csSup_le_iff (bddAbove_modulusSet E τ) (insert_nonempty _ _)]
  constructor
  · intro h
    exact ⟨h 0 (mem_insert _ _), fun x y hx hy ↦
      h _ (mem_insert_of_mem _ ⟨x, y, hx, hy, rfl⟩)⟩
  · rintro ⟨hc, h⟩ d (rfl | ⟨x, y, hx, hy, rfl⟩)
    · exact hc
    · exact h hx hy

/-- Every pair in the closed unit ball bounds `NormedSpace.modulusOfSmoothness` from below. -/
theorem le_modulusOfSmoothness {τ : ℝ} {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1 ≤ modulusOfSmoothness E τ :=
  ((modulusOfSmoothness_le_iff E).1 le_rfl).2 hx hy

/-- The modulus of smoothness is nonnegative at every scale `τ`. -/
theorem modulusOfSmoothness_nonneg (τ : ℝ) : 0 ≤ modulusOfSmoothness E τ :=
  ((modulusOfSmoothness_le_iff E).1 le_rfl).1

/-- The modulus of smoothness satisfies $\rho_E(\tau) \le |\tau|$ for all $\tau \in \mathbb{R}$. -/
theorem modulusOfSmoothness_le_abs (τ : ℝ) : modulusOfSmoothness E τ ≤ |τ| := by
  rw [modulusOfSmoothness_le_iff]
  refine ⟨abs_nonneg τ, fun x y hx hy ↦ ?_⟩
  have h1 := norm_add_smul_le_one_add_abs E hx hy τ
  have h2 : ‖x - τ • y‖ ≤ 1 + |τ| := by
    simpa [sub_eq_add_neg, smul_neg] using
      norm_add_smul_le_one_add_abs E hx (norm_neg y ▸ hy : ‖-y‖ ≤ 1) τ
  linarith

/-- At zero scale, the modulus of smoothness vanishes. -/
@[simp, grind =]
theorem modulusOfSmoothness_zero : modulusOfSmoothness E 0 = 0 :=
  le_antisymm (by simpa using modulusOfSmoothness_le_abs E 0) (modulusOfSmoothness_nonneg E 0)

/-- The modulus of smoothness is an even function of `τ`. -/
@[simp, grind =]
theorem modulusOfSmoothness_neg (τ : ℝ) :
    modulusOfSmoothness E (-τ) = modulusOfSmoothness E τ := by
  have hle (σ : ℝ) : modulusOfSmoothness E (-σ) ≤ modulusOfSmoothness E σ := by
    rw [modulusOfSmoothness_le_iff]
    refine ⟨modulusOfSmoothness_nonneg E σ, fun x y hx hy ↦ ?_⟩
    have h := le_modulusOfSmoothness E (τ := σ) hx (norm_neg y ▸ hy : ‖-y‖ ≤ 1)
    simpa only [neg_smul, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm] using h
  exact le_antisymm (hle τ) (by simpa using hle (-τ))

/-- Evaluating `modulusOfSmoothness` at `|τ|` leaves its value unchanged. -/
theorem modulusOfSmoothness_abs (τ : ℝ) :
    modulusOfSmoothness E |τ| = modulusOfSmoothness E τ := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
  · rw [abs_of_neg hτ, modulusOfSmoothness_neg]

/-- When the seminorm of `E` vanishes identically, `modulusOfSmoothness` is identically zero. -/
theorem modulusOfSmoothness_eq_zero_of_forall_norm_eq_zero (hE : ∀ x : E, ‖x‖ = 0) (τ : ℝ) :
    modulusOfSmoothness E τ = 0 := by
  refine le_antisymm ?_ (modulusOfSmoothness_nonneg E τ)
  rw [modulusOfSmoothness_le_iff]
  refine ⟨le_rfl, fun x y _ _ ↦ ?_⟩
  rw [hE, hE]
  norm_num

/-- In a subsingleton space, the modulus of smoothness vanishes at every scale. -/
@[simp]
theorem modulusOfSmoothness_eq_zero_of_subsingleton [Subsingleton E] (τ : ℝ) :
    modulusOfSmoothness E τ = 0 :=
  modulusOfSmoothness_eq_zero_of_forall_norm_eq_zero E
    (fun x ↦ by simp [Subsingleton.elim x 0]) τ

private lemma norm_combo_le {x y : E} {σ τ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ‖x + (a * σ + b * τ) • y‖ ≤ a * ‖x + σ • y‖ + b * ‖x + τ • y‖ := by
  have heq : x + (a * σ + b * τ) • y = a • (x + σ • y) + b • (x + τ • y) := by
    calc x + (a * σ + b * τ) • y
        = (a + b) • x + (a * σ) • y + (b * τ) • y := by rw [hab, one_smul, add_smul, add_assoc]
      _ = a • (x + σ • y) + b • (x + τ • y) := by
          rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
  rw [heq]
  exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])

/-- The modulus of smoothness $\tau \mapsto \rho_E(\tau)$ is convex on $\mathbb{R}$. -/
theorem convexOn_modulusOfSmoothness : ConvexOn ℝ univ (modulusOfSmoothness E) := by
  refine ⟨convex_univ, fun σ _ τ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [modulusOfSmoothness_le_iff]
  refine ⟨add_nonneg (mul_nonneg ha (modulusOfSmoothness_nonneg E σ))
      (mul_nonneg hb (modulusOfSmoothness_nonneg E τ)), fun x y hx hy ↦ ?_⟩
  have hn1 := norm_combo_le E (x := x) (y := y) (σ := σ) (τ := τ) ha hb hab
  have hn2 := norm_combo_le E (x := x) (y := -y) (σ := σ) (τ := τ) ha hb hab
  simp only [smul_neg, ← sub_eq_add_neg] at hn2
  have hσ := le_modulusOfSmoothness E (τ := σ) hx hy
  have hτ := le_modulusOfSmoothness E (τ := τ) hx hy
  nlinarith

/-- The modulus of smoothness is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_modulusOfSmoothness : MonotoneOn (modulusOfSmoothness E) (Ici 0) := by
  intro σ hσ τ _ hστ
  rcases eq_or_lt_of_le (le_trans hσ hστ) with hτ0 | hτ_pos
  · have hσ0 : σ = 0 := le_antisymm (hστ.trans hτ0.symm.le) hσ
    rw [hσ0, ← hτ0]
  · set a := 1 - σ / τ
    set b := σ / τ
    have hb0 : 0 ≤ b := div_nonneg hσ hτ_pos.le
    have hb1 : b ≤ 1 := (div_le_one hτ_pos).2 hστ
    have ha0 : 0 ≤ a := sub_nonneg.2 hb1
    have hab : a + b = 1 := sub_add_cancel 1 (σ / τ)
    have hcomb := (convexOn_modulusOfSmoothness E).2 (mem_univ 0) (mem_univ τ) ha0 hb0 hab
    have harg : a • (0 : ℝ) + b • τ = σ := by
      simp only [smul_eq_mul, mul_zero, zero_add, b, div_mul_cancel₀ _ hτ_pos.ne']
    rw [harg, modulusOfSmoothness_zero, smul_zero, zero_add, smul_eq_mul] at hcomb
    exact hcomb.trans (mul_le_of_le_one_left (modulusOfSmoothness_nonneg E τ) hb1)

/-- A real seminormed space is uniformly smooth when
$\lim_{\tau \to 0^+} \rho_E(\tau) / \tau = 0$. -/
class IsUniformlySmooth : Prop where
  /-- The right-hand slope $\rho_E(\tau) / \tau$ tends to zero as $\tau \to 0^+$. -/
  tendsto_modulusOfSmoothness_div :
    Tendsto (fun τ : ℝ ↦ modulusOfSmoothness E τ / τ) (nhdsWithin 0 (Ioi 0)) (nhds 0)

/-- Quantitative $\eta$–$\tau_0$ characterization of `NormedSpace.IsUniformlySmooth`:
for every $\eta > 0$ there exists $\tau_0 > 0$ such that $\rho_E(\tau) \le \eta \tau$ for all
$\tau \in (0, \tau_0)$. -/
theorem isUniformlySmooth_iff :
    IsUniformlySmooth E ↔
      ∀ η : ℝ, 0 < η → ∃ τ₀ : ℝ, 0 < τ₀ ∧
        ∀ τ : ℝ, 0 < τ → τ < τ₀ → modulusOfSmoothness E τ ≤ η * τ := by
  constructor
  · intro ⟨htend⟩ η hη
    obtain ⟨τ₀, hτ₀, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.1 htend (η / 2) (half_pos hη)
    refine ⟨τ₀, hτ₀, fun τ hτ_pos hτ_lt ↦ ?_⟩
    have hlt := hbound hτ_pos (by simpa [Real.dist_eq, abs_of_pos hτ_pos] using hτ_lt)
    have hdiv_nonneg : 0 ≤ modulusOfSmoothness E τ / τ :=
      div_nonneg (modulusOfSmoothness_nonneg E τ) hτ_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg, div_lt_iff₀ hτ_pos] at hlt
    nlinarith
  · intro h
    refine ⟨Metric.tendsto_nhdsWithin_nhds.2 fun ε hε ↦ ?_⟩
    obtain ⟨τ₀, hτ₀, hbound⟩ := h (ε / 2) (half_pos hε)
    refine ⟨τ₀, hτ₀, fun τ hτ_pos hτ_dist ↦ ?_⟩
    have hτ0 : 0 < τ := hτ_pos
    have hτ_lt : τ < τ₀ := by simpa [Real.dist_eq, abs_of_pos hτ0] using hτ_dist
    have hle := hbound τ hτ0 hτ_lt
    have hdiv_nonneg : 0 ≤ modulusOfSmoothness E τ / τ :=
      div_nonneg (modulusOfSmoothness_nonneg E τ) hτ0.le
    have hdiv_le : modulusOfSmoothness E τ / τ ≤ ε / 2 := (div_le_iff₀ hτ0).2 hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg]
    linarith

/-- Every subsingleton real seminormed space is uniformly smooth. -/
instance (priority := 100) instIsUniformlySmoothOfSubsingleton [Subsingleton E] :
    IsUniformlySmooth E := by
  rw [isUniformlySmooth_iff]
  intro η hη
  refine ⟨1, one_pos, fun τ hτ _ ↦ ?_⟩
  rw [modulusOfSmoothness_eq_zero_of_subsingleton]
  exact mul_nonneg hη.le hτ.le

private lemma norm_smul_swap {u v : E} {τ : ℝ} (hτ : τ ≠ 0) :
    ‖v + τ⁻¹ • u‖ = |τ|⁻¹ * ‖u + τ • v‖ := by
  have heq : u + τ • v = τ • (v + τ⁻¹ • u) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_comm]
  rw [heq, norm_smul, Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hτ), one_mul]

section NontrivialTopology

variable [NontrivialTopology E]

private lemma exists_sphere_le_left {x : E} (hx : ‖x‖ ≤ 1) (z : E) :
    ∃ u : E, ‖u‖ = 1 ∧ ‖x + z‖ + ‖x - z‖ ≤ ‖u + z‖ + ‖u - z‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
    refine ⟨u, hu, ?_⟩
    have hxz1 : ‖x + z‖ = ‖z‖ := norm_add_eq_norm_right z hx0.symm
    have hxz2 : ‖x - z‖ = ‖z‖ := norm_sub_eq_norm_right z hx0.symm
    have h2z : 2 * ‖z‖ ≤ ‖u + z‖ + ‖u - z‖ := by
      have h := norm_add_le (u + z) (z - u)
      have heq : u + z + (z - u) = (2 : ℝ) • z := by rw [two_smul]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg zero_le_two, norm_sub_rev] at h
      exact h
    linarith
  · set c := ‖x‖
    set u := c⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hxu : x = c • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    refine ⟨u, hu, ?_⟩
    rw [hxu]
    set t := (1 + c) / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = (1 - c) / 2 := by ring
      rw [this]; linarith
    have hcu : t • u - (1 - t) • u = c • u := by
      rw [← sub_smul]; congr 1; ring
    have htz : t • z + (1 - t) • z = z := by
      rw [← add_smul, add_sub_cancel, one_smul]
    have h1 : c • u + z = t • (u + z) + (1 - t) • (z - u) := by
      calc c • u + z
          = (t • u - (1 - t) • u) + (t • z + (1 - t) • z) := by rw [hcu, htz]
        _ = t • (u + z) + (1 - t) • (z - u) := by rw [smul_add, smul_sub]; abel
    have h2 : c • u - z = t • (u - z) - (1 - t) • (u + z) := by
      calc c • u - z
          = (t • u - (1 - t) • u) - (t • z + (1 - t) • z) := by rw [hcu, htz]
        _ = t • (u - z) - (1 - t) • (u + z) := by rw [smul_sub, smul_add]; abel
    have hn1 : ‖c • u + z‖ ≤ t * ‖u + z‖ + (1 - t) * ‖u - z‖ := by
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul_of_nonneg ht0, norm_smul_of_nonneg ht1, norm_sub_rev]
    have hn2 : ‖c • u - z‖ ≤ t * ‖u - z‖ + (1 - t) * ‖u + z‖ := by
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul_of_nonneg ht0, norm_smul_of_nonneg ht1]
    linarith

/-- When `E` has nontrivial seminorm, the inserted `0` in `modulusOfSmoothness` is redundant:
$\rho_E(\tau) = \sup_{x, y \in B_E} ((\|x + \tau y\| + \|x - \tau y\|) / 2 - 1)$. -/
theorem modulusOfSmoothness_eq_sSup (τ : ℝ) :
    modulusOfSmoothness E τ =
      sSup {d | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        d = (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1} := by
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  have hmem : (0 : ℝ) ∈ {d | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      d = (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1} :=
    ⟨u, 0, hu.le, by simp, by simp [hu]⟩
  rw [modulusOfSmoothness_def, insert_eq_of_mem hmem]

/-- When `E` has nontrivial seminorm, `modulusOfSmoothness` equals the supremum over pairs of unit
vectors on the unit sphere $S_E$. -/
theorem modulusOfSmoothness_eq_sSup_sphere (τ : ℝ) :
    modulusOfSmoothness E τ =
      sSup {d | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
        d = (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1} := by
  set S := {d | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    d = (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1}
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
  have hne : S.Nonempty := ⟨_, u₀, u₀, hu₀, hu₀, rfl⟩
  have hbdd : BddAbove S := by
    refine (bddAbove_modulusSet E τ).mono ?_
    rintro d ⟨x, y, hx, hy, hd⟩
    exact mem_insert_of_mem _ ⟨x, y, hx.le, hy.le, hd⟩
  have hpair : ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (‖x + τ • y‖ + ‖x - τ • y‖) / 2 - 1 ≤ sSup S := by
    intro x y hx hy
    obtain ⟨u, hu, hxu⟩ := exists_sphere_le_left E hx (τ • y)
    by_cases hτ : τ = 0
    · subst hτ
      have hmem : (‖u + (0 : ℝ) • u₀‖ + ‖u - (0 : ℝ) • u₀‖) / 2 - 1 ∈ S :=
        ⟨u, u₀, hu, hu₀, rfl⟩
      have hle := le_csSup hbdd hmem
      simp only [zero_smul, add_zero, sub_zero, hu] at hxu hle ⊢
      linarith
    · obtain ⟨v, hv, hyv⟩ := exists_sphere_le_left E hy (τ⁻¹ • u)
      have heq1 := norm_smul_swap E (u := u) (v := y) hτ
      have heq2 : ‖y - τ⁻¹ • u‖ = |τ|⁻¹ * ‖u - τ • y‖ := by
        simpa [sub_eq_add_neg, neg_smul, smul_neg] using
          norm_smul_swap E (u := u) (v := y) (neg_ne_zero.2 hτ)
      have heq3 := norm_smul_swap E (u := u) (v := v) hτ
      have heq4 : ‖v - τ⁻¹ • u‖ = |τ|⁻¹ * ‖u - τ • v‖ := by
        simpa [sub_eq_add_neg, neg_smul, smul_neg] using
          norm_smul_swap E (u := u) (v := v) (neg_ne_zero.2 hτ)
      rw [heq1, heq2, heq3, heq4, ← mul_add, ← mul_add] at hyv
      have huv : ‖u + τ • y‖ + ‖u - τ • y‖ ≤ ‖u + τ • v‖ + ‖u - τ • v‖ :=
        le_of_mul_le_mul_left hyv (inv_pos.2 (abs_pos.2 hτ))
      have hmem : (‖u + τ • v‖ + ‖u - τ • v‖) / 2 - 1 ∈ S := ⟨u, v, hu, hv, rfl⟩
      have hsup := le_csSup hbdd hmem
      linarith
  apply le_antisymm
  · rw [modulusOfSmoothness_le_iff]
    exact ⟨by simpa [hu₀] using hpair hu₀.le (by simp : ‖(0 : E)‖ ≤ 1), hpair⟩
  · refine csSup_le hne ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact le_modulusOfSmoothness E hx.le hy.le

end NontrivialTopology

end Seminormed

end NormedSpace

namespace LinearIsometry

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real-linear isometric embeddings can only increase the modulus of smoothness of the target:
$\rho_E(\tau) \le \rho_F(\tau)$. -/
theorem modulusOfSmoothness_le (f : E →ₗᵢ[ℝ] F) (τ : ℝ) :
    NormedSpace.modulusOfSmoothness E τ ≤ NormedSpace.modulusOfSmoothness F τ := by
  rw [NormedSpace.modulusOfSmoothness_le_iff]
  refine ⟨NormedSpace.modulusOfSmoothness_nonneg F τ, fun x y hx hy ↦ ?_⟩
  simpa only [← map_smul, ← map_add, ← map_sub, f.norm_map] using
    NormedSpace.le_modulusOfSmoothness F
      (by simpa using hx : ‖f x‖ ≤ 1) (by simpa using hy : ‖f y‖ ≤ 1)

end LinearIsometry

namespace LinearIsometryEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real-linear isometric equivalences preserve `NormedSpace.modulusOfSmoothness`. -/
theorem modulusOfSmoothness_eq (f : E ≃ₗᵢ[ℝ] F) (τ : ℝ) :
    NormedSpace.modulusOfSmoothness E τ = NormedSpace.modulusOfSmoothness F τ :=
  le_antisymm (f.toLinearIsometry.modulusOfSmoothness_le τ)
    (f.symm.toLinearIsometry.modulusOfSmoothness_le τ)

/-- Real-linear isometric equivalences preserve `NormedSpace.IsUniformlySmooth`. -/
theorem isUniformlySmooth_iff (f : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.IsUniformlySmooth E ↔ NormedSpace.IsUniformlySmooth F := by
  simp only [NormedSpace.isUniformlySmooth_iff, f.modulusOfSmoothness_eq]

end LinearIsometryEquiv

namespace Submodule

variable {R E : Type*} [SMul ℝ R] [Ring R] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Module R E] [IsScalarTower ℝ R E] [NormedSpace.IsUniformlySmooth E]

/-- Every submodule of a uniformly smooth real seminormed space is uniformly smooth under the
induced seminorm. -/
instance isUniformlySmooth (s : Submodule R E) : NormedSpace.IsUniformlySmooth s := by
  rw [NormedSpace.isUniformlySmooth_iff]
  intro η hη
  obtain ⟨τ₀, hτ₀, h⟩ := (NormedSpace.isUniformlySmooth_iff E).1 inferInstance η hη
  exact ⟨τ₀, hτ₀, fun τ hτ hτ₀' ↦
    ((s.restrictScalars ℝ).subtypeₗᵢ.modulusOfSmoothness_le τ).trans (h τ hτ hτ₀')⟩

end Submodule

namespace NormedSpace

section Lindenstrauss

private lemma bddAbove_lindenstrauss (F : Type*) [SeminormedAddCommGroup F] (τ : ℝ) :
    BddAbove ((fun ε : ℝ ↦ τ * ε / 2 - TauCeti.modulusOfConvexity F ε) '' Icc 0 2) := by
  refine ⟨|τ|, ?_⟩
  rintro _ ⟨ε, ⟨hε0, hε2⟩, rfl⟩
  have hδ := TauCeti.modulusOfConvexity_nonneg F ε
  have hτ : τ * ε ≤ |τ| * 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self τ) hε0).trans
      (mul_le_mul_of_nonneg_left hε2 (abs_nonneg τ))
  linarith

private lemma isUniformlySmooth_iff_of_duality {F G : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] [NontrivialTopology G]
    (hdual : ∀ τ : ℝ, 0 ≤ τ → modulusOfSmoothness F τ =
      sSup ((fun ε : ℝ ↦ τ * ε / 2 - TauCeti.modulusOfConvexity G ε) '' Icc 0 2)) :
    IsUniformlySmooth F ↔ UniformConvexSpace G := by
  rw [isUniformlySmooth_iff, TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  constructor
  · intro hsmooth ε hε
    by_cases hε2 : ε ≤ 2
    · obtain ⟨τ₀, hτ₀, hbound⟩ := hsmooth (ε / 4) (by linarith)
      set τ := τ₀ / 2
      have hτ_pos : 0 < τ := half_pos hτ₀
      have hle : modulusOfSmoothness F τ ≤ (ε / 4) * τ := hbound τ hτ_pos (half_lt_self hτ₀)
      have hmem : τ * ε / 2 - TauCeti.modulusOfConvexity G ε ∈
          (fun ε' : ℝ ↦ τ * ε' / 2 - TauCeti.modulusOfConvexity G ε') '' Icc 0 2 :=
        ⟨ε, ⟨hε.le, hε2⟩, rfl⟩
      have hsup : τ * ε / 2 - TauCeti.modulusOfConvexity G ε ≤ modulusOfSmoothness F τ := by
        rw [hdual τ hτ_pos.le]
        exact le_csSup (bddAbove_lindenstrauss G τ) hmem
      nlinarith
    · push Not at hε2
      rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt G hε2]
      exact one_pos
  · intro hconv η hη
    by_cases hη1 : 1 ≤ η
    · refine ⟨1, one_pos, fun τ hτ _ ↦ ?_⟩
      have hle := modulusOfSmoothness_le_abs F τ
      rw [abs_of_pos hτ] at hle
      nlinarith
    · push Not at hη1
      have hδ_pos : 0 < TauCeti.modulusOfConvexity G η := hconv η hη
      refine ⟨TauCeti.modulusOfConvexity G η, hδ_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
      rw [hdual τ hτ_pos.le]
      refine csSup_le ⟨0, 0, ⟨le_rfl, zero_le_two⟩, by simp⟩ ?_
      rintro _ ⟨ε, ⟨hε0, hε2⟩, rfl⟩
      rcases le_or_gt ε η with hεη | hηε
      · have hδ_nn := TauCeti.modulusOfConvexity_nonneg G ε
        nlinarith
      · have hmono := TauCeti.monotone_modulusOfConvexity G hηε.le
        nlinarith

section FirstFormula

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Lindenstrauss's first duality formula.** For any nontrivial normed space `E` over `𝕜` and
every $\tau \ge 0$,
$\rho_{E^*}(\tau) =
  \sup_{\varepsilon \in [0, 2]} (\tau \varepsilon / 2 - \delta_E(\varepsilon))$. -/
theorem modulusOfSmoothness_strongDual_eq [Nontrivial E] {τ : ℝ} (hτ : 0 ≤ τ) :
    modulusOfSmoothness (StrongDual 𝕜 E) τ =
      sSup ((fun ε : ℝ ↦ τ * ε / 2 - TauCeti.modulusOfConvexity E ε) '' Icc 0 2) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  set S := (fun ε : ℝ ↦ τ * ε / 2 - TauCeti.modulusOfConvexity E ε) '' Icc 0 2
  have hbdd : BddAbove S := bddAbove_lindenstrauss E τ
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, ⟨le_rfl, zero_le_two⟩, by simp⟩
  have hnonneg : 0 ≤ sSup S := le_csSup hbdd h0_mem
  apply le_antisymm
  · rw [modulusOfSmoothness_le_iff]
    refine ⟨hnonneg, fun f g hf hg ↦ ?_⟩
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨x, hx, hfx⟩ := (f + τ • g).exists_norm_le_one_lt_re_apply (sub_lt_self _ hη)
    obtain ⟨y, hy, hgy⟩ := (f - τ • g).exists_norm_le_one_lt_re_apply (sub_lt_self _ hη)
    have hre : re ((f + τ • g) x) + re ((f - τ • g) y) =
        re (f (x + y)) + τ * re (g (x - y)) := by
      simp only [add_apply, sub_apply, smul_apply, map_add, map_sub, smul_re]
      ring
    have hf1 : re (f (x + y)) ≤ ‖x + y‖ :=
      (re_le_norm _).trans ((f.le_of_opNorm_le hf _).trans_eq (one_mul _))
    have hg1 : re (g (x - y)) ≤ ‖x - y‖ :=
      (re_le_norm _).trans ((g.le_of_opNorm_le hg _).trans_eq (one_mul _))
    have hfg_bound : re (f (x + y)) + τ * re (g (x - y)) ≤ ‖x + y‖ + τ * ‖x - y‖ := by
      nlinarith
    set ε := ‖x - y‖
    have hε_mem : ε ∈ Icc (0 : ℝ) 2 := ⟨norm_nonneg _, (norm_sub_le x y).trans (by linarith)⟩
    have hδ : TauCeti.modulusOfConvexity E ε ≤ 1 - ‖x + y‖ / 2 :=
      TauCeti.modulusOfConvexity_le E hx hy le_rfl
    have hsup : τ * ε / 2 - TauCeti.modulusOfConvexity E ε ≤ sSup S :=
      le_csSup hbdd ⟨ε, hε_mem, rfl⟩
    linarith
  · refine csSup_le ⟨0, h0_mem⟩ ?_
    rintro _ ⟨ε, ⟨_, hε2⟩, rfl⟩
    suffices τ * ε / 2 - modulusOfSmoothness (StrongDual 𝕜 E) τ ≤
        TauCeti.modulusOfConvexity E ε by linarith
    have hpair : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ →
        τ * ε / 2 - modulusOfSmoothness (StrongDual 𝕜 E) τ ≤ 1 - ‖x + y‖ / 2 := by
      intro x y hx hy hxy
      obtain ⟨f, hf, hfx⟩ := exists_dual_vector' 𝕜 (x + y)
      obtain ⟨g, hg, hgy⟩ := exists_dual_vector' 𝕜 (x - y)
      have hrho := le_modulusOfSmoothness (StrongDual 𝕜 E) (τ := τ) hf.le hg.le
      have hfx_re : re (f x) + re (f y) = ‖x + y‖ := by
        simpa [map_add] using congrArg re hfx
      have hgy_re : re (g x) - re (g y) = ‖x - y‖ := by
        simpa [map_sub] using congrArg re hgy
      have halg : re ((f + τ • g) x) + re ((f - τ • g) y) =
          (re (f x) + re (f y)) + τ * (re (g x) - re (g y)) := by
        simp only [add_apply, sub_apply, smul_apply, map_add, map_sub, smul_re]
        ring
      have hsum : ‖x + y‖ + τ * ‖x - y‖ = re ((f + τ • g) x) + re ((f - τ • g) y) := by
        rw [halg, hfx_re, hgy_re]
      have hb1 : re ((f + τ • g) x) ≤ ‖f + τ • g‖ :=
        (re_le_norm _).trans (((f + τ • g).le_opNorm x).trans
          (mul_le_of_le_one_right (norm_nonneg _) hx))
      have hb2 : re ((f - τ • g) y) ≤ ‖f - τ • g‖ :=
        (re_le_norm _).trans (((f - τ • g).le_opNorm y).trans
          (mul_le_of_le_one_right (norm_nonneg _) hy))
      nlinarith
    rw [TauCeti.le_modulusOfConvexity_iff]
    refine ⟨?_, hpair⟩
    obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
    have hu_sep : ε ≤ ‖u - -u‖ := by
      simpa only [sub_neg_eq_add, ← two_smul ℝ u, norm_smul,
        Real.norm_of_nonneg zero_le_two, hu, mul_one] using hε2
    simpa using hpair u (-u) hu.le (by simpa using hu.le) hu_sep

/-- The continuous dual `StrongDual 𝕜 E` is uniformly smooth if and only if `E` is uniformly
convex. -/
theorem isUniformlySmooth_strongDual_iff :
    IsUniformlySmooth (StrongDual 𝕜 E) ↔ UniformConvexSpace E := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · exact ⟨fun _ ↦ (TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos E).2 fun _ _ ↦ by simp,
      fun _ ↦ inferInstance⟩
  · exact isUniformlySmooth_iff_of_duality fun _ hτ ↦
      modulusOfSmoothness_strongDual_eq (𝕜 := 𝕜) (E := E) hτ

end FirstFormula

section SecondFormula

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- **Lindenstrauss's second duality formula.** For any nontrivial normed space `E` over `𝕜` and
every $\tau \ge 0$, where $E^* = \mathrm{StrongDual}\;\mathbb{K}\;E$,
$\rho_E(\tau) =
  \sup_{\varepsilon \in [0, 2]} (\tau \varepsilon / 2 - \delta_{E^*}(\varepsilon))$. -/
theorem modulusOfSmoothness_eq_sSup_strongDual [Nontrivial E] {τ : ℝ} (hτ : 0 ≤ τ) :
    modulusOfSmoothness E τ =
      sSup ((fun ε : ℝ ↦
        τ * ε / 2 - TauCeti.modulusOfConvexity (StrongDual 𝕜 E) ε) '' Icc 0 2) := by
  set S := (fun ε : ℝ ↦ τ * ε / 2 - TauCeti.modulusOfConvexity (StrongDual 𝕜 E) ε) '' Icc 0 2
  have hbdd : BddAbove S := bddAbove_lindenstrauss (StrongDual 𝕜 E) τ
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, ⟨le_rfl, zero_le_two⟩, by simp⟩
  have hnonneg : 0 ≤ sSup S := le_csSup hbdd h0_mem
  apply le_antisymm
  · rw [modulusOfSmoothness_le_iff]
    refine ⟨hnonneg, fun x y hx hy ↦ ?_⟩
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector' 𝕜 (x + τ • y)
    obtain ⟨g, hg, hgy⟩ := exists_dual_vector' 𝕜 (x - τ • y)
    have hfy : f (τ • y) = τ • f y := by
      rw [← algebraMap_smul 𝕜 τ y, map_smul, algebraMap_smul]
    have hgy' : g (τ • y) = τ • g y := by
      rw [← algebraMap_smul 𝕜 τ y, map_smul, algebraMap_smul]
    have hfx_re : re (f x) + τ * re (f y) = ‖x + τ • y‖ := by
      simpa [map_add, hfy, smul_re] using congrArg re hfx
    have hgy_re : re (g x) - τ * re (g y) = ‖x - τ • y‖ := by
      simpa [map_sub, hgy', smul_re] using congrArg re hgy
    have halg : re ((f + g) x) + τ * re ((f - g) y) =
        (re (f x) + τ * re (f y)) + (re (g x) - τ * re (g y)) := by
      simp only [add_apply, sub_apply, map_add, map_sub]
      ring
    have hsum : ‖x + τ • y‖ + ‖x - τ • y‖ = re ((f + g) x) + τ * re ((f - g) y) := by
      rw [halg, hfx_re, hgy_re]
    have hb1 : re ((f + g) x) ≤ ‖f + g‖ :=
      (re_le_norm _).trans (((f + g).le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx))
    have hb2 : re ((f - g) y) ≤ ‖f - g‖ :=
      (re_le_norm _).trans (((f - g).le_opNorm y).trans
        (mul_le_of_le_one_right (norm_nonneg _) hy))
    have hfg_bound : ‖x + τ • y‖ + ‖x - τ • y‖ ≤ ‖f + g‖ + τ * ‖f - g‖ := by nlinarith
    set ε := ‖f - g‖
    have hε_mem : ε ∈ Icc (0 : ℝ) 2 := ⟨norm_nonneg _, (norm_sub_le f g).trans (by linarith)⟩
    have hδ : TauCeti.modulusOfConvexity (StrongDual 𝕜 E) ε ≤ 1 - ‖f + g‖ / 2 :=
      TauCeti.modulusOfConvexity_le (StrongDual 𝕜 E) hf.le hg.le le_rfl
    have hsup : τ * ε / 2 - TauCeti.modulusOfConvexity (StrongDual 𝕜 E) ε ≤ sSup S :=
      le_csSup hbdd ⟨ε, hε_mem, rfl⟩
    linarith
  · refine csSup_le ⟨0, h0_mem⟩ ?_
    rintro _ ⟨ε, ⟨_, hε2⟩, rfl⟩
    suffices τ * ε / 2 - modulusOfSmoothness E τ ≤
        TauCeti.modulusOfConvexity (StrongDual 𝕜 E) ε by linarith
    have hpair : ∀ f g : StrongDual 𝕜 E, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 → ε ≤ ‖f - g‖ →
        τ * ε / 2 - modulusOfSmoothness E τ ≤ 1 - ‖f + g‖ / 2 := by
      intro f g hf hg hfg
      have hbound : ‖f + g‖ + τ * ε ≤ 2 + 2 * modulusOfSmoothness E τ := by
        refine le_of_forall_pos_le_add fun η hη ↦ ?_
        have hη2 : 0 < η / 2 := half_pos hη
        obtain ⟨x, hx, hfx⟩ := (f + g).exists_norm_le_one_lt_re_apply (sub_lt_self _ hη2)
        obtain ⟨y, hy, hgy⟩ := (τ • (f - g)).exists_norm_le_one_lt_re_apply (sub_lt_self _ hη2)
        rw [norm_smul_of_nonneg hτ (f - g)] at hgy
        have hfy : f (τ • y) = τ • f y := by
          rw [← algebraMap_smul 𝕜 τ y, map_smul, algebraMap_smul]
        have hgy' : g (τ • y) = τ • g y := by
          rw [← algebraMap_smul 𝕜 τ y, map_smul, algebraMap_smul]
        have hre : re ((f + g) x) + re ((τ • (f - g)) y) =
            re (f (x + τ • y)) + re (g (x - τ • y)) := by
          simp only [map_add, map_sub, hfy, hgy', add_apply, sub_apply, smul_apply, smul_re]
          ring
        have hb1 : re (f (x + τ • y)) ≤ ‖x + τ • y‖ :=
          (re_le_norm _).trans ((f.le_of_opNorm_le hf _).trans_eq (one_mul _))
        have hb2 : re (g (x - τ • y)) ≤ ‖x - τ • y‖ :=
          (re_le_norm _).trans ((g.le_of_opNorm_le hg _).trans_eq (one_mul _))
        have hrho := le_modulusOfSmoothness E (τ := τ) hx hy
        nlinarith
      linarith
    rw [TauCeti.le_modulusOfConvexity_iff]
    refine ⟨?_, hpair⟩
    obtain ⟨f₀, hf₀⟩ := exists_norm_eq (StrongDual 𝕜 E) zero_le_one
    have hf₀_sep : ε ≤ ‖f₀ - -f₀‖ := by
      simpa only [sub_neg_eq_add, ← two_smul ℝ f₀, norm_smul,
        Real.norm_of_nonneg zero_le_two, hf₀, mul_one] using hε2
    simpa using hpair f₀ (-f₀) hf₀.le (by simpa using hf₀.le) hf₀_sep

/-- **Bidual invariance of the modulus of smoothness.** For every normed space `E` over `𝕜` and
every $\tau \in \mathbb{R}$, $\rho_{E^{**}}(\tau) = \rho_E(\tau)$. -/
theorem modulusOfSmoothness_doubleDual_eq (τ : ℝ) :
    modulusOfSmoothness (StrongDual 𝕜 (StrongDual 𝕜 E)) τ = modulusOfSmoothness E τ := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · simp
  · rw [← modulusOfSmoothness_abs (StrongDual 𝕜 (StrongDual 𝕜 E)) τ,
      ← modulusOfSmoothness_abs E τ,
      modulusOfSmoothness_strongDual_eq (E := StrongDual 𝕜 E) (abs_nonneg τ),
      modulusOfSmoothness_eq_sSup_strongDual (𝕜 := 𝕜) (E := E) (abs_nonneg τ)]

/-- A normed space `E` over `𝕜` is uniformly smooth if and only if its continuous dual
`StrongDual 𝕜 E` is uniformly convex. -/
theorem isUniformlySmooth_iff_uniformConvexSpace_strongDual :
    IsUniformlySmooth E ↔ UniformConvexSpace (StrongDual 𝕜 E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · exact ⟨fun _ ↦
        (TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos (StrongDual 𝕜 E)).2
          fun _ _ ↦ by simp,
      fun _ ↦ inferInstance⟩
  · exact isUniformlySmooth_iff_of_duality fun _ hτ ↦
      modulusOfSmoothness_eq_sSup_strongDual (𝕜 := 𝕜) (E := E) hτ

/-- **Milman–Pettis theorem for uniformly smooth Banach spaces.** Every uniformly smooth Banach
space over `𝕜` is reflexive: its canonical map into the continuous bidual is surjective. -/
theorem surjective_inclusionInDoubleDual_of_isUniformlySmooth
    [CompleteSpace E] [IsUniformlySmooth E] :
    Surjective (inclusionInDoubleDual 𝕜 E) := by
  have : UniformConvexSpace (StrongDual 𝕜 E) :=
    (isUniformlySmooth_iff_uniformConvexSpace_strongDual (𝕜 := 𝕜) (E := E)).1 inferInstance
  exact TauCeti.surjective_inclusionInDoubleDual_of_strongDual
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end SecondFormula

/-- Every uniformly smooth normed space has a smooth norm. -/
instance (priority := 100) IsUniformlySmooth.toIsSmoothNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsUniformlySmooth E] :
    IsSmoothNorm E := by
  have : UniformConvexSpace (StrongDual ℝ E) :=
    (isUniformlySmooth_iff_uniformConvexSpace_strongDual (𝕜 := ℝ) (E := E)).1 inferInstance
  exact isSmoothNorm_of_strictConvexSpace_strongDual ℝ

end Lindenstrauss

end NormedSpace

namespace InnerProductSpace

section General

section RCLikeBound

/-- In any inner product space `H` over `𝕜`, the modulus of smoothness satisfies
$\rho_H(\tau) \le \sqrt{1 + \tau^2} - 1$ for all $\tau \in \mathbb{R}$. -/
theorem modulusOfSmoothness_le (𝕜 : Type*) [RCLike 𝕜] {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] (τ : ℝ) :
    NormedSpace.modulusOfSmoothness H τ ≤ √(1 + τ ^ 2) - 1 := by
  have h1_le : 1 ≤ √(1 + τ ^ 2) := by
    rw [le_sqrt zero_le_one (by positivity)]
    nlinarith [sq_nonneg τ]
  rw [NormedSpace.modulusOfSmoothness_le_iff]
  refine ⟨sub_nonneg.2 h1_le, fun x y hx hy ↦ ?_⟩
  have hpar : ‖x + τ • y‖ ^ 2 + ‖x - τ • y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖τ • y‖ ^ 2) :=
    parallelogram_law_with_norm 𝕜 x (τ • y)
  have hnorm_smul : ‖τ • y‖ ^ 2 = τ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hcs : ((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ 2 ≤ 1 + τ ^ 2 := by
    have hdiff : 0 ≤ (‖x + τ • y‖ - ‖x - τ • y‖) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg τ]
  have hle_sqrt : (‖x + τ • y‖ + ‖x - τ • y‖) / 2 ≤ √(1 + τ ^ 2) :=
    le_sqrt_of_sq_le hcs
  linarith

end RCLikeBound

section RCLikeSmooth

/-- Every inner product space over `𝕜` (endowed with its underlying real seminormed structure) is
uniformly smooth. -/
theorem isUniformlySmooth_of_rclike (𝕜 : Type*) [RCLike 𝕜] {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] :
    NormedSpace.IsUniformlySmooth H := by
  rw [NormedSpace.isUniformlySmooth_iff]
  intro η hη
  refine ⟨2 * η, by positivity, fun τ hτ_pos hτ_lt ↦ ?_⟩
  have hle := modulusOfSmoothness_le 𝕜 (H := H) τ
  have h1_le : 1 ≤ √(1 + τ ^ 2) := by
    rw [le_sqrt zero_le_one (by positivity)]
    nlinarith [sq_nonneg τ]
  have hsq : √(1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := sq_sqrt (by positivity)
  have hprod : (√(1 + τ ^ 2) - 1) * (√(1 + τ ^ 2) + 1) = τ ^ 2 := by nlinarith
  have hbound : √(1 + τ ^ 2) - 1 ≤ τ ^ 2 / 2 := by
    have hmul : (√(1 + τ ^ 2) - 1) * 2 ≤ (√(1 + τ ^ 2) - 1) * (√(1 + τ ^ 2) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hτ2 : τ ^ 2 / 2 ≤ η * τ := by nlinarith
  exact hle.trans (hbound.trans hτ2)

/-- Every real inner product space is uniformly smooth. -/
instance (priority := 100) isUniformlySmooth {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] : NormedSpace.IsUniformlySmooth H :=
  isUniformlySmooth_of_rclike ℝ

end RCLikeSmooth

section RCLikeOrtho

variable {𝕜 H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]

/-- Whenever an inner product space `H` over `𝕜` contains two orthogonal unit vectors `u` and `v`,
its modulus of smoothness is given by the exact formula $\rho_H(\tau) = \sqrt{1 + \tau^2} - 1$. -/
theorem modulusOfSmoothness_eq_of_ortho {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hortho : ⟪u, v⟫_𝕜 = 0) (τ : ℝ) :
    NormedSpace.modulusOfSmoothness H τ = √(1 + τ ^ 2) - 1 := by
  refine le_antisymm (modulusOfSmoothness_le 𝕜 (H := H) τ) ?_
  have hortho_pos : ⟪u, τ • v⟫_𝕜 = 0 := by
    rw [← algebraMap_smul 𝕜 τ v, inner_smul_right, hortho, mul_zero]
  have hortho_neg : ⟪u, -(τ • v)⟫_𝕜 = 0 := by
    rw [inner_neg_right, hortho_pos, neg_zero]
  have hsq1 : ‖u + τ • v‖ ^ 2 = 1 + τ ^ 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (τ • v) hortho_pos, hu,
      norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one, ← sq, sq_abs]
  have hsq2 : ‖u - τ • v‖ ^ 2 = 1 + τ ^ 2 := by
    rw [sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (-(τ • v)) hortho_neg, hu, norm_neg,
      norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one, ← sq, sq_abs]
  have hn1 : ‖u + τ • v‖ = √(1 + τ ^ 2) := by
    rw [← hsq1, sqrt_sq (norm_nonneg _)]
  have hn2 : ‖u - τ • v‖ = √(1 + τ ^ 2) := by
    rw [← hsq2, sqrt_sq (norm_nonneg _)]
  have hlow := NormedSpace.le_modulusOfSmoothness H (τ := τ) hu.le hv.le
  rw [hn1, hn2] at hlow
  linarith

end RCLikeOrtho

end General

end InnerProductSpace

namespace NormedSpace

/-- On the two-dimensional supremum plane $\ell^\infty_2 = (\mathbb{R}^2, \|\cdot\|_\infty)$, the
modulus of smoothness attains its maximal possible value $\rho_{\ell^\infty_2}(\tau) = |\tau|$ for
all $\tau \in \mathbb{R}$. -/
@[simp]
theorem modulusOfSmoothness_pi_fin_two (τ : ℝ) :
    modulusOfSmoothness (Fin 2 → ℝ) τ = |τ| := by
  refine le_antisymm (modulusOfSmoothness_le_abs (Fin 2 → ℝ) τ) ?_
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [x]
  have hy : ‖y‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [y]
  have hadd : 1 + |τ| ≤ ‖x + τ • y‖ := by
    rcases le_or_gt 0 τ with hτ | hτ
    · have h0 := norm_le_pi_norm (x + τ • y) 0
      have hpos : 0 ≤ 1 + τ := by linarith
      have hval : ‖(x + τ • y) 0‖ = 1 + |τ| := by
        simp only [Pi.add_apply, Pi.smul_apply, x, y, Matrix.cons_val_zero, smul_eq_mul, mul_one,
          Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg hτ]
      rwa [hval] at h0
    · have h1 := norm_le_pi_norm (x + τ • y) 1
      have hpos : 0 ≤ 1 - τ := by linarith
      have hval : ‖(x + τ • y) 1‖ = 1 + |τ| := by
        simp only [Pi.add_apply, Pi.smul_apply, x, y, Matrix.cons_val_one, Matrix.cons_val_zero,
          smul_eq_mul, mul_neg, mul_one, ← sub_eq_add_neg, Real.norm_eq_abs, abs_of_nonneg hpos,
          abs_of_neg hτ]
      rwa [hval] at h1
  have hsub : 1 + |τ| ≤ ‖x - τ • y‖ := by
    rcases le_or_gt 0 τ with hτ | hτ
    · have h1 := norm_le_pi_norm (x - τ • y) 1
      have hpos : 0 ≤ 1 + τ := by linarith
      have hval : ‖(x - τ • y) 1‖ = 1 + |τ| := by
        simp only [Pi.sub_apply, Pi.smul_apply, x, y, Matrix.cons_val_one, Matrix.cons_val_zero,
          smul_eq_mul, mul_neg, mul_one, sub_neg_eq_add, Real.norm_eq_abs, abs_of_nonneg hpos,
          abs_of_nonneg hτ]
      rwa [hval] at h1
    · have h0 := norm_le_pi_norm (x - τ • y) 0
      have hpos : 0 ≤ 1 - τ := by linarith
      have hval : ‖(x - τ • y) 0‖ = 1 + |τ| := by
        simp only [Pi.sub_apply, Pi.smul_apply, x, y, Matrix.cons_val_zero, smul_eq_mul, mul_one,
          Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_neg hτ]
        ring
      rwa [hval] at h0
  have hlow := le_modulusOfSmoothness (Fin 2 → ℝ) (τ := τ) hx hy
  linarith

/-- The supremum plane $\ell^\infty_2 = (\mathbb{R}^2, \|\cdot\|_\infty)$ is not uniformly
smooth. -/
theorem not_isUniformlySmooth_pi_fin_two : ¬ IsUniformlySmooth (Fin 2 → ℝ) := by
  rw [isUniformlySmooth_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun τ₀ hτ₀ ↦ ⟨τ₀ / 2, half_pos hτ₀, half_lt_self hτ₀, ?_⟩⟩
  rw [modulusOfSmoothness_pi_fin_two, abs_of_pos (half_pos hτ₀)]
  linarith

end NormedSpace
