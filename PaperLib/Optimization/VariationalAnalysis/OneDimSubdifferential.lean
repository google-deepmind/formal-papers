module

public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.Convex.Deriv
public import TauCeti.Analysis.Convex.DirectionalDerivative
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# One-Dimensional Convex Subdifferentials, Directional Derivatives, and Domain Regularity

Directional derivative ordering and monotonicity, one-dimensional subdifferential interval
characterizations, endpoint ray geometry, effective-domain continuity, and punctured-infimum
invariance for extended-real convex functions $\varphi : \mathbb{R} \to \overline{\mathbb{R}}$,
expressed over `TauCeti.dirDeriv` and `TauCeti.subdifferential` under standard Lean axioms:

- For any convex function $\varphi : E \to \overline{\mathbb{R}}$ finite at $x$, the directional
  derivatives satisfy $-\varphi'(x; -d) \le \varphi'(x; d)$ for every direction $d$ (valid at
  boundary points of $\mathrm{dom}\,\varphi$ as well as interior points).
- In one dimension, $\varphi'(x; 1) \le -\varphi'(x'; -1)$ for $x < x'$ in $\mathrm{dom}\,\varphi$,
  and $\partial \varphi(x) = \{v \in \mathbb{R} :
  -\varphi'(x; -1) \le v \le \varphi'(x; 1)\}$ whenever $\varphi(x) \ne \bot$.
- At interior points of $\mathrm{dom}\,\varphi$, $\partial \varphi(x)$ coincides with the compact
  interval $[\varphi'_{-}(x), \varphi'_{+}(x)]$ of the finite real restriction; at domain
  endpoints, subgradients generate unbounded rays, so nonempty boundedness of $\partial \varphi(x)$
  characterizes $\mathrm{int}(\mathrm{dom}\,\varphi)$.
- Every $\varphi \in \Gamma_0(\mathbb{R})$ is continuous on its entire effective domain (both in
  $\overline{\mathbb{R}}$ and after real projection), and single-point puncturing preserves the
  global infimum whenever $|\mathrm{dom}\,\varphi| \ge 2$.

## Main declarations

- `VariationalAnalysis.neg_dirDeriv_neg_le_dirDeriv`,
  `VariationalAnalysis.dirDeriv_one_le_neg_dirDeriv_neg_one_of_lt`: ordering and one-dimensional
  monotonicity of extended-real directional derivatives `TauCeti.dirDeriv`.
- `VariationalAnalysis.subdifferential_innerₗ_eq_setOf_dirDeriv`,
  `VariationalAnalysis.subdifferential_innerₗ_eq_Icc_of_mem_interior`: full-domain and interior
  interval characterizations of $\partial \varphi(x)$.
- `VariationalAnalysis.Ici_subset_subdifferential_of_rightEndpoint`,
  `VariationalAnalysis.not_bddAbove_subdifferential_of_rightEndpoint`,
  `VariationalAnalysis.Iic_subset_subdifferential_of_leftEndpoint`,
  `VariationalAnalysis.not_bddBelow_subdifferential_of_leftEndpoint`,
  `VariationalAnalysis.mem_interior_effectiveDomain_of_bdd_subdifferential`,
  `VariationalAnalysis.iSup_subdifferential_le_iInf_subdifferential`: endpoint rays, interior
  boundedness criterion, and subgradient monotonicity.
- `VariationalAnalysis.continuousOn_toReal_effectiveDomain`,
  `VariationalAnalysis.continuousOn_effectiveDomain`,
  `VariationalAnalysis.iInf_punctured_eq_iInf`: effective-domain continuity and punctured infima.

## References

* Clément Elvira, Théo Guyard, Cédric Herzet, *A Generic Branch-and-Bound Algorithm for
  $\ell_0$-Penalized Problems with Supplementary Material*, arXiv:2506.03974 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set Topology

namespace VariationalAnalysis

/-! ### Ordering and Monotonicity of Directional Derivatives -/

/-- For a convex function $\varphi : E \to \overline{\mathbb{R}}$ finite at $x$, the directional
derivatives in opposite directions satisfy $-\varphi'(x; -d) \le \varphi'(x; d)$ (including at
boundary points of $\mathrm{dom}\,\varphi$). -/
theorem neg_dirDeriv_neg_le_dirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) {x : E}
    (hx_bot : φ x ≠ ⊥) (hx_top : φ x ≠ ⊤) (d : E) :
    -TauCeti.dirDeriv φ x (-d) ≤ TauCeti.dirDeriv φ x d := by
  rw [TauCeti.le_dirDeriv_iff]
  intro t₂ ht₂
  rw [show (-TauCeti.dirDeriv φ x (-d) ≤ ((t₂⁻¹ : ℝ) : EReal) * (φ (x + t₂ • d) - φ x)) ↔
      -(((t₂⁻¹ : ℝ) : EReal) * (φ (x + t₂ • d) - φ x)) ≤ TauCeti.dirDeriv φ x (-d) by
    conv_lhs => rw [← neg_neg (((t₂⁻¹ : ℝ) : EReal) * (φ (x + t₂ • d) - φ x))]
    exact EReal.neg_le_neg_iff]
  rw [TauCeti.le_dirDeriv_iff]
  intro t₁ ht₁
  rcases eq_or_ne (φ (x + t₁ • (-d))) ⊤ with hy₁ | hy₁
  · rw [hy₁, ← EReal.coe_toReal hx_top hx_bot]
    have htop : (⊤ : EReal) - ((φ x).toReal : EReal) = ⊤ := by simp
    rw [htop, EReal.coe_mul_top_of_pos (inv_pos.2 ht₁)]
    exact le_top
  rcases eq_or_ne (φ (x + t₂ • d)) ⊤ with hy₂ | hy₂
  · rw [hy₂, ← EReal.coe_toReal hx_top hx_bot]
    have htop : (⊤ : EReal) - ((φ x).toReal : EReal) = ⊤ := by simp
    rw [htop, EReal.coe_mul_top_of_pos (inv_pos.2 ht₂)]
    exact bot_le
  have hden : 0 < t₁ + t₂ := by positivity
  have ha : 0 < t₂ / (t₁ + t₂) := div_pos ht₂ hden
  have hb : 0 < t₁ / (t₁ + t₂) := div_pos ht₁ hden
  have hab : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by
    rw [← add_div, div_eq_iff hden.ne']
    ring
  have hcomb : (t₂ / (t₁ + t₂)) • (x + t₁ • (-d)) + (t₁ / (t₁ + t₂)) • (x + t₂ • d) = x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg, add_add_add_comm, ← add_smul, hab,
      one_smul]
    have hcoeff : t₂ / (t₁ + t₂) * t₁ = t₁ / (t₁ + t₂) * t₂ := by ring
    rw [hcoeff, neg_add_cancel, add_zero]
  have hy₁_bot : φ (x + t₁ • (-d)) ≠ ⊥ := fun h ↦
    hx_bot (hcomb ▸ hconv.apply_smul_add_smul_eq_bot_of_convex_epigraph h hy₂ ha hb.le hab)
  have hy₂_bot : φ (x + t₂ • d) ≠ ⊥ := fun h ↦
    hx_bot (by
      have hcomb' : (t₁ / (t₁ + t₂)) • (x + t₂ • d) + (t₂ / (t₁ + t₂)) • (x + t₁ • (-d)) = x := by
        rw [add_comm, hcomb]
      exact hcomb' ▸ hconv.apply_smul_add_smul_eq_bot_of_convex_epigraph h hy₁ hb ha.le
        (by linarith))
  have hle := TauCeti.le_coe_of_convex_epigraph hconv hy₁ hy₂ ha.le hb.le hab
  rw [hcomb, ← EReal.coe_toReal hx_top hx_bot, EReal.coe_le_coe_iff] at hle
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy₁ hy₁_bot,
    ← EReal.coe_toReal hy₂ hy₂_bot, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  have hmul := mul_le_mul_of_nonneg_left hle hden.le
  have hcancel : (t₁ + t₂) *
      (t₂ / (t₁ + t₂) * (φ (x + t₁ • (-d))).toReal +
        t₁ / (t₁ + t₂) * (φ (x + t₂ • d)).toReal) =
      t₂ * (φ (x + t₁ • (-d))).toReal + t₁ * (φ (x + t₂ • d)).toReal := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden.ne', ← mul_assoc, mul_div_cancel₀ _ hden.ne']
  have hprod : 0 ≤ t₁ * ((φ (x + t₂ • d)).toReal - (φ x).toReal) +
      t₂ * ((φ (x + t₁ • (-d))).toReal - (φ x).toReal) := by linarith
  have hdiv := div_nonneg hprod (mul_pos ht₁ ht₂).le
  have halg : (t₁ * ((φ (x + t₂ • d)).toReal - (φ x).toReal) +
      t₂ * ((φ (x + t₁ • (-d))).toReal - (φ x).toReal)) / (t₁ * t₂) =
      t₁⁻¹ * ((φ (x + t₁ • (-d))).toReal - (φ x).toReal) +
      t₂⁻¹ * ((φ (x + t₂ • d)).toReal - (φ x).toReal) := by
    field_simp
    ring
  linarith

/-- Monotonicity between right and left directional derivatives in one dimension: for
$\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ finite at $x < x'$,
$\varphi'(x; 1) \le -\varphi'(x'; -1)$. -/
theorem dirDeriv_one_le_neg_dirDeriv_neg_one_of_lt {φ : ℝ → EReal} {x x' : ℝ}
    (hx_bot : φ x ≠ ⊥) (hx_top : φ x ≠ ⊤) (hx'_bot : φ x' ≠ ⊥) (hx'_top : φ x' ≠ ⊤)
    (hlt : x < x') :
    TauCeti.dirDeriv φ x 1 ≤ -TauCeti.dirDeriv φ x' (-1) := by
  have hpos : 0 < x' - x := sub_pos.2 hlt
  have h1 : TauCeti.dirDeriv φ x 1 ≤ (((x' - x)⁻¹ : ℝ) : EReal) * (φ x' - φ x) := by
    simpa [smul_eq_mul] using TauCeti.dirDeriv_le (f := φ) (x := x) (d := (1 : ℝ)) hpos
  have h2 : TauCeti.dirDeriv φ x' (-1) ≤ (((x' - x)⁻¹ : ℝ) : EReal) * (φ x - φ x') := by
    have hstep := TauCeti.dirDeriv_le (f := φ) (x := x') (d := (-1 : ℝ)) hpos
    have harg : x' + (x' - x) • (-1 : ℝ) = x := by simp
    rwa [harg] at hstep
  have hneg : -((((x' - x)⁻¹ : ℝ) : EReal) * (φ x - φ x')) =
      (((x' - x)⁻¹ : ℝ) : EReal) * (φ x' - φ x) := by
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hx'_top hx'_bot, ← EReal.coe_sub,
      ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring
  exact h1.trans (hneg ▸ EReal.neg_le_neg_iff.2 h2)

/-! ### Full-Domain and Interior Subdifferential Characterizations -/

/-- Full-domain one-dimensional subdifferential characterization: for any
$\varphi : \mathbb{R} \to \overline{\mathbb{R}}$ with $\varphi(x) \ne \bot$,
$\partial \varphi(x) = \{v \in \mathbb{R} : -\varphi'(x; -1) \le v \le \varphi'(x; 1)\}$. -/
theorem subdifferential_innerₗ_eq_setOf_dirDeriv {φ : ℝ → EReal} {x : ℝ} (hx_bot : φ x ≠ ⊥) :
    TauCeti.subdifferential (innerₗ ℝ) φ x =
      {v : ℝ | -TauCeti.dirDeriv φ x (-1) ≤ (v : EReal) ∧
        (v : EReal) ≤ TauCeti.dirDeriv φ x 1} := by
  rcases eq_or_ne (φ x) ⊤ with hx_top | hx_top
  · rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ ℝ) hx_top,
      TauCeti.dirDeriv_eq_bot_of_eq_top hx_top]
    ext v
    simp
  ext v
  rw [TauCeti.mem_subdifferential_iff_forall_le_dirDeriv (innerₗ ℝ), mem_ofPred_eq]
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · have h := hv (-1)
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_neg, mul_one,
        EReal.coe_neg] at h
      conv_rhs => rw [← neg_neg (v : EReal)]
      exact EReal.neg_le_neg_iff.2 h
    · simpa [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] using hv 1
  · rintro ⟨hleft, hright⟩ d
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · have hneg : 0 < -d := neg_pos.2 hd
      have hsmul : d = (-d) • (-1 : ℝ) := by simp
      rw [hsmul, TauCeti.dirDeriv_smul_of_pos hneg]
      have hv : (-v : EReal) ≤ TauCeti.dirDeriv φ x (-1) := by
        rw [← neg_neg (TauCeti.dirDeriv φ x (-1))]
        exact EReal.neg_le_neg_iff.2 hleft
      have hmul := mul_le_mul_of_nonneg_left hv (EReal.coe_nonneg.2 hneg.le)
      rwa [← EReal.coe_neg, ← EReal.coe_mul, show (-d) * (-v) = v * ((-d) • (-1 : ℝ)) by
        simp; ring] at hmul
    · rw [mul_zero, EReal.coe_zero, TauCeti.dirDeriv_zero hx_bot hx_top]
    · have hsmul : d = d • (1 : ℝ) := by simp
      rw [hsmul, TauCeti.dirDeriv_smul_of_pos hd]
      have hmul := mul_le_mul_of_nonneg_left hright (EReal.coe_nonneg.2 hd.le)
      rwa [← EReal.coe_mul, show d * v = v * (d • (1 : ℝ)) by simp; ring] at hmul

/-- At an interior point `x` of the effective domain `{y | φ y ≠ ⊤}` of a convex function
`φ : ℝ → EReal` never taking `⊥`, the subdifferential `∂φ(x)` equals the closed interval between
the left and right derivatives of `y ↦ (φ y).toReal` at `x`. -/
theorem subdifferential_innerₗ_eq_Icc_of_mem_interior {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ x, φ x ≠ ⊥) {x : ℝ}
    (hx : x ∈ interior {y | φ y ≠ ⊤}) :
    TauCeti.subdifferential (innerₗ ℝ) φ x =
      Set.Icc (derivWithin (fun y ↦ (φ y).toReal) (Set.Iio x) x)
        (derivWithin (fun y ↦ (φ y).toReal) (Set.Ioi x) x) := by
  set D : Set ℝ := {y | φ y ≠ ⊤}
  set f : ℝ → ℝ := fun y ↦ (φ y).toReal
  have hf : ConvexOn ℝ D f := TauCeti.convexOn_toReal hconv hbot
  have hxD : x ∈ D := interior_subset hx
  obtain ⟨a, b, hxab, habD⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  ext v
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hbot hxD, mem_Icc]
  constructor
  · intro hv
    have hslope : ∀ y ∈ D, v * (y - x) ≤ f y - f x := fun y hy ↦ by
      have h := hv y hy
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at h
      linarith
    refine ⟨?_, ?_⟩
    · rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior hx]
      refine csSup_le ?_ ?_
      · obtain ⟨z, haz, hzx⟩ := exists_between hxab.1
        exact ⟨slope f x z, ⟨z, ⟨habD ⟨haz, hzx.trans hxab.2⟩, hzx⟩, rfl⟩⟩
      · rintro _ ⟨y, ⟨hyD, hyx : y < x⟩, rfl⟩
        rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 hyx)]
        exact hslope y hyD
    · rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior hx]
      refine le_csInf ?_ ?_
      · obtain ⟨z, hxz, hzb⟩ := exists_between hxab.2
        exact ⟨slope f x z, ⟨z, ⟨habD ⟨hxab.1.trans hxz, hzb⟩, hxz⟩, rfl⟩⟩
      · rintro _ ⟨y, ⟨hyD, hxy : x < y⟩, rfl⟩
        rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)]
        linarith [hslope y hyD]
  · rintro ⟨hle, hge⟩ y hyD
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hs := (hf.slope_le_leftDeriv_of_mem_interior hyD hx hyx).trans hle
      rw [slope_comm, slope_def_field, div_le_iff_of_neg (sub_neg.2 hyx)] at hs
      linarith
    · simp
    · have hs := hge.trans (hf.rightDeriv_le_slope_of_mem_interior hx hyD hxy)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at hs
      linarith

/-! ### Endpoint Rays, Interior Criterion, and Subgradient Monotonicity -/

/-- If `φ : ℝ → EReal` equals `⊤` everywhere strictly to the right of `x`, then any subgradient
`v ∈ ∂φ(x)` generates an upward ray `[v, ∞) ⊆ ∂φ(x)`. -/
theorem Ici_subset_subdifferential_of_rightEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hright : ∀ y, x < y → φ y = ⊤) (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    Set.Ici v ⊆ TauCeti.subdifferential (innerₗ ℝ) φ x := by
  intro w hw
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ ℝ) hv,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hv, fun y ↦ ?_⟩
  rcases lt_or_ge x y with hxy | hyx
  · rw [hright y hxy]
    exact le_top
  · have hle : innerₗ ℝ (y - x) w ≤ innerₗ ℝ (y - x) v := by
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      exact mul_le_mul_of_nonpos_right hw (sub_nonpos.2 hyx)
    exact (add_le_add (le_rfl : φ x ≤ φ x) (EReal.coe_le_coe_iff.2 hle)).trans
      (TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hv y)

/-- If `φ : ℝ → EReal` equals `⊤` everywhere strictly to the right of `x` and has a subgradient
at `x`, then `∂φ(x)` is not bounded above. -/
theorem not_bddAbove_subdifferential_of_rightEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hright : ∀ y, x < y → φ y = ⊤) (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    ¬ BddAbove (TauCeti.subdifferential (innerₗ ℝ) φ x) :=
  fun hbdd ↦ not_bddAbove_Ici v (hbdd.mono
    (Ici_subset_subdifferential_of_rightEndpoint hright hv))

/-- If `φ : ℝ → EReal` equals `⊤` everywhere strictly to the left of `x`, then any subgradient
`v ∈ ∂φ(x)` generates a downward ray `(-∞, v] ⊆ ∂φ(x)`. -/
theorem Iic_subset_subdifferential_of_leftEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hleft : ∀ y, y < x → φ y = ⊤) (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    Set.Iic v ⊆ TauCeti.subdifferential (innerₗ ℝ) φ x := by
  intro w hw
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ ℝ) hv,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hv, fun y ↦ ?_⟩
  rcases lt_or_ge y x with hyx | hxy
  · rw [hleft y hyx]
    exact le_top
  · have hle : innerₗ ℝ (y - x) w ≤ innerₗ ℝ (y - x) v := by
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      exact mul_le_mul_of_nonneg_right hw (sub_nonneg.2 hxy)
    exact (add_le_add (le_rfl : φ x ≤ φ x) (EReal.coe_le_coe_iff.2 hle)).trans
      (TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hv y)

/-- If `φ : ℝ → EReal` equals `⊤` everywhere strictly to the left of `x` and has a subgradient
at `x`, then `∂φ(x)` is not bounded below. -/
theorem not_bddBelow_subdifferential_of_leftEndpoint {φ : ℝ → EReal} {x v : ℝ}
    (hleft : ∀ y, y < x → φ y = ⊤) (hv : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x) :
    ¬ BddBelow (TauCeti.subdifferential (innerₗ ℝ) φ x) :=
  fun hbdd ↦ not_bddBelow_Iic v (hbdd.mono
    (Iic_subset_subdifferential_of_leftEndpoint hleft hv))

/-- If a convex function `φ : ℝ → EReal` has a nonempty bounded subdifferential at `x`, then `x`
lies in the interior of the effective domain `{y | φ y ≠ ⊤}`. -/
theorem mem_interior_effectiveDomain_of_bdd_subdifferential {φ : ℝ → EReal}
    (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) {x : ℝ}
    (hne_sub : (TauCeti.subdifferential (innerₗ ℝ) φ x).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.subdifferential (innerₗ ℝ) φ x)) :
    x ∈ interior {y | φ y ≠ ⊤} := by
  obtain ⟨v, hv⟩ := hne_sub
  obtain ⟨y₁, hy₁x, hy₁⟩ : ∃ y₁, y₁ < x ∧ φ y₁ ≠ ⊤ := by
    by_contra! h
    exact not_bddBelow_subdifferential_of_leftEndpoint h hv hbdd.bddBelow
  obtain ⟨y₂, hxy₂, hy₂⟩ : ∃ y₂, x < y₂ ∧ φ y₂ ≠ ⊤ := by
    by_contra! h
    exact not_bddAbove_subdifferential_of_rightEndpoint h hv hbdd.bddAbove
  have hsub : Ioo y₁ y₂ ⊆ {y | φ y ≠ ⊤} :=
    Ioo_subset_Icc_self.trans ((TauCeti.convex_setOf_ne_top hconv).ordConnected.out hy₁ hy₂)
  exact mem_interior.2 ⟨Ioo y₁ y₂, hsub, isOpen_Ioo, ⟨hy₁x, hxy₂⟩⟩

/-- For `x < x'`, every subgradient of `φ` at `x` is bounded above by every subgradient of `φ`
at `x'`, expressed in `EReal` as `⨆ u ∈ ∂φ(x), u ≤ ⨅ v ∈ ∂φ(x'), v`. -/
theorem iSup_subdifferential_le_iInf_subdifferential {φ : ℝ → EReal} {x x' : ℝ}
    (hxx' : x < x') :
    (⨆ (u : ℝ) (_ : u ∈ TauCeti.subdifferential (innerₗ ℝ) φ x), (u : EReal)) ≤
      ⨅ (v : ℝ) (_ : v ∈ TauCeti.subdifferential (innerₗ ℝ) φ x'), (v : EReal) := by
  refine iSup₂_le fun u hu ↦ le_iInf₂ fun v hv ↦ EReal.coe_le_coe_iff.2 ?_
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ ℝ) hu hv
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hmono
  exact le_of_mul_le_mul_right hmono (sub_pos.2 hxx')

/-! ### Continuity on the Effective Domain and Punctured Infima -/

private lemma subset_Iic_or_Ici_of_mem_diff_interior {D : Set ℝ} (hD : Convex ℝ D) {x : ℝ}
    (hx_int : x ∉ interior D) : D ⊆ Iic x ∨ D ⊆ Ici x := by
  by_contra h
  rw [not_or, not_subset, not_subset] at h
  obtain ⟨⟨y₂, hy₂, hxy₂⟩, ⟨y₁, hy₁, hy₁x⟩⟩ := h
  rw [mem_Iic, not_le] at hxy₂
  rw [mem_Ici, not_le] at hy₁x
  exact hx_int (mem_interior.2
    ⟨Ioo y₁ y₂, Ioo_subset_Icc_self.trans (hD.ordConnected.out hy₁ hy₂), isOpen_Ioo, ⟨hy₁x, hxy₂⟩⟩)

private lemma continuousWithinAt_of_subset_Iic {φ : ℝ → EReal} (hφ : InGamma0 φ)
    {x : ℝ} (hx : φ x ≠ ⊤) (hsub : {y | φ y ≠ ⊤} ⊆ Iic x) :
    ContinuousWithinAt (fun y ↦ (φ y).toReal) {y | φ y ≠ ⊤} x := by
  set D : Set ℝ := {y | φ y ≠ ⊤}
  set f : ℝ → ℝ := fun y ↦ (φ y).toReal
  have hf : ConvexOn ℝ D f := TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hopen : IsOpen {t | (a : EReal) < φ t} :=
      hφ.lowerSemicontinuous.isOpen_preimage (a : EReal)
    have hxU : x ∈ {t | (a : EReal) < φ t} := by
      rw [mem_ofPred_eq, ← EReal.coe_toReal hx (hφ.ne_bot x), EReal.coe_lt_coe_iff]
      exact ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hxU), self_mem_nhdsWithin]
      with t htU htD
    rw [← EReal.coe_toReal htD (hφ.ne_bot t), EReal.coe_lt_coe_iff] at htU
    exact htU
  · by_cases hlt : ∃ y₀ ∈ D, y₀ < x
    · obtain ⟨y₀, hy₀, hy₀x⟩ := hlt
      let g : ℝ → ℝ := fun t ↦ f x + (x - t) / (x - y₀) * (f y₀ - f x)
      have hg_cont : ContinuousAt g x := by fun_prop
      have hgx : g x < b := by simpa [g] using hb
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hg_cont.eventually (Iio_mem_nhds hgx)),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy₀x), self_mem_nhdsWithin]
        with t htb hty₀ htD
      have htx : t ≤ x := hsub htD
      have hy₀t : y₀ < t := hty₀
      have hne : x - y₀ ≠ 0 := sub_ne_zero.2 hy₀x.ne'
      have hu : 0 ≤ (x - t) / (x - y₀) := div_nonneg (sub_nonneg.2 htx) (sub_nonneg.2 hy₀x.le)
      have hv : 0 ≤ (t - y₀) / (x - y₀) := div_nonneg (sub_nonneg.2 hy₀t.le) (sub_nonneg.2 hy₀x.le)
      have huv : (x - t) / (x - y₀) + (t - y₀) / (x - y₀) = 1 := by
        rw [← add_div, div_eq_iff hne]
        ring
      have hcomb : ((x - t) / (x - y₀)) • y₀ + ((t - y₀) / (x - y₀)) • x = t := by
        rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          div_eq_iff hne]
        ring
      have hcv := hf.2 hy₀ hx hu hv huv
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
      have hgt : ((x - t) / (x - y₀)) * f y₀ + ((t - y₀) / (x - y₀)) * f x = g t := by
        simp only [g]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          eq_comm, add_div' _ _ _ hne, div_eq_div_iff hne hne]
        ring
      rw [hgt] at hcv
      exact hcv.trans_lt htb
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htx : t = x := le_antisymm (hsub ht) (not_lt.1 fun h ↦ hlt ⟨t, ht, h⟩)
      simpa [f, htx] using hb

private lemma inGamma0_comp_neg {φ : ℝ → EReal} (hφ : InGamma0 φ) :
    InGamma0 (fun y ↦ φ (-y)) := by
  refine ⟨⟨fun y ↦ hφ.ne_bot (-y), let ⟨x₀, hx₀⟩ := hφ.exists_ne_top; ⟨-x₀, by simpa using hx₀⟩⟩,
    hφ.lowerSemicontinuous.comp continuous_neg, fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hc := hφ.convex_epigraph (x := (-x₁, t₁)) (y := (-x₂, t₂)) h₁ h₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [show -(a * x₁ + b * x₂) = a * -x₁ + b * -x₂ by ring]

/-- For every `φ ∈ Γ₀(ℝ)`, the real restriction `x ↦ (φ x).toReal` is continuous on the entire
effective domain `{x | φ x ≠ ⊤}`, including any finite boundary points. -/
theorem continuousOn_toReal_effectiveDomain {φ : ℝ → EReal} (hφ : InGamma0 φ) :
    ContinuousOn (fun x ↦ (φ x).toReal) {x | φ x ≠ ⊤} := by
  set D : Set ℝ := {x | φ x ≠ ⊤}
  set f : ℝ → ℝ := fun x ↦ (φ x).toReal
  have hf : ConvexOn ℝ D f := TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
  intro x hx
  by_cases hx_int : x ∈ interior D
  · exact (continuousWithinAt_iff_continuousAt (isOpen_interior.mem_nhds hx_int)).1
      (hf.continuousOn_interior x hx_int) |>.continuousWithinAt
  · rcases subset_Iic_or_Ici_of_mem_diff_interior hf.1 hx_int with hsub | hsub
    · exact continuousWithinAt_of_subset_Iic hφ hx hsub
    · have hx' : φ x ≠ ⊤ := hx
      have hcont := continuousWithinAt_of_subset_Iic (inGamma0_comp_neg hφ)
        (x := -x) (by simpa using hx')
        (fun y (hy : φ (-y) ≠ ⊤) ↦ mem_Iic.2 (le_neg.2 (hsub (show -y ∈ D from hy))))
      have hcomp : ContinuousWithinAt ((fun y ↦ (φ (-y)).toReal) ∘ Neg.neg) D x :=
        hcont.comp continuous_neg.continuousWithinAt
          fun y (hy : φ y ≠ ⊤) ↦ show φ (- -y) ≠ ⊤ by simpa using hy
      simpa [Function.comp_def] using hcomp

/-- For every `φ ∈ Γ₀(ℝ)`, `φ : ℝ → EReal` is continuous on its effective domain `{x | φ x ≠ ⊤}`
in the subspace topology. -/
theorem continuousOn_effectiveDomain {φ : ℝ → EReal} (hφ : InGamma0 φ) :
    ContinuousOn φ {x | φ x ≠ ⊤} := by
  have hcont := continuousOn_toReal_effectiveDomain hφ
  intro x hx
  rw [ContinuousWithinAt, tendsto_order]
  have hfx : φ x = ((φ x).toReal : EReal) := (EReal.coe_toReal hx (hφ.ne_bot x)).symm
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · induction a with
    | bot =>
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← EReal.coe_toReal hy (hφ.ne_bot y)]
      exact EReal.bot_lt_coe _
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      have ha' : r < (φ x).toReal := EReal.coe_lt_coe_iff.1 (hfx ▸ ha)
      filter_upwards [(hcont x hx).eventually (Ioi_mem_nhds ha'), self_mem_nhdsWithin]
        with y hy hyD
      rw [← EReal.coe_toReal hyD (hφ.ne_bot y), EReal.coe_lt_coe_iff]
      exact hy
  · induction b with
    | bot => exact absurd hb (not_lt_of_ge bot_le)
    | top =>
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← EReal.coe_toReal hy (hφ.ne_bot y)]
      exact EReal.coe_lt_top _
    | coe r =>
      have hb' : (φ x).toReal < r := EReal.coe_lt_coe_iff.1 (hfx ▸ hb)
      filter_upwards [(hcont x hx).eventually (Iio_mem_nhds hb'), self_mem_nhdsWithin]
        with y hy hyD
      rw [← EReal.coe_toReal hyD (hφ.ne_bot y), EReal.coe_lt_coe_iff]
      exact hy

/-- For a convex function `φ : E → EReal` never taking `⊥` whose effective domain contains at least
two distinct points, puncturing any point `x₀ : E` does not change the global infimum:
`⨅ x ≠ x₀, φ x = ⨅ x, φ x`. -/
theorem iInf_punctured_eq_iInf {E : Type*} [AddCommGroup E] [Module ℝ E] {φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2}) (hbot : ∀ x, φ x ≠ ⊥)
    (hne_two : ∃ a b : E, a ≠ b ∧ φ a ≠ ⊤ ∧ φ b ≠ ⊤) (x₀ : E) :
    (⨅ (x : E) (_ : x ≠ x₀), φ x) = ⨅ x, φ x := by
  refine le_antisymm (le_iInf fun x ↦ ?_) (le_iInf₂ fun x _ ↦ iInf_le φ x)
  by_cases hx_eq : x = x₀
  · rw [hx_eq]
    rcases eq_or_ne (φ x₀) ⊤ with hx₀ | hx₀
    · rw [hx₀]
      exact le_top
    obtain ⟨a, b, hab, ha, hb⟩ := hne_two
    obtain ⟨y, hy_ne, hy_top⟩ : ∃ y : E, y ≠ x₀ ∧ φ y ≠ ⊤ := by
      rcases ne_or_eq a x₀ with h | rfl
      · exact ⟨a, h, ha⟩
      · exact ⟨b, hab.symm, hb⟩
    set r₀ : ℝ := (φ x₀).toReal
    set r₁ : ℝ := (φ y).toReal
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        (⨅ (z : E) (_ : z ≠ x₀), φ z) ≤ ((r₀ + ε : ℝ) : EReal) := by
      intro ε hε
      set d : ℝ := |r₁ - r₀| + 1
      have hd : 0 < d := by positivity
      set t : ℝ := min (1 / 2) (ε / d)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hd)
      have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht_lt.le
      set z : E := (1 - t) • x₀ + t • y
      have hz_ne : z ≠ x₀ := by
        intro hzx
        have hmul : t • (y - x₀) = 0 := by
          rw [smul_sub, sub_eq_zero]
          have h1 : z = x₀ - t • x₀ + t • y := by simp only [z, sub_smul, one_smul]
          rw [h1] at hzx
          calc
            t • y = (x₀ - t • x₀ + t • y) - (x₀ - t • x₀) := by abel
            _ = x₀ - (x₀ - t • x₀) := by rw [hzx]
            _ = t • x₀ := by abel
        rcases smul_eq_zero.1 hmul with ht0 | hyx0
        · exact ht_pos.ne' ht0
        · exact hy_ne (sub_eq_zero.1 hyx0)
      have hconv_z := TauCeti.le_coe_of_convex_epigraph hconv hx₀ hy_top h1t ht_pos.le
        (sub_add_cancel 1 t)
      have hval : (1 - t) * r₀ + t * r₁ ≤ r₀ + ε := by
        have h1 : t * (r₁ - r₀) ≤ t * d :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
            ht_pos.le
        have h2 : t * d ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans_eq
          (div_mul_cancel₀ ε hd.ne')
        linarith
      exact (iInf₂_le z hz_ne).trans (hconv_z.trans (EReal.coe_le_coe_iff.2 hval))
    rw [← EReal.coe_toReal hx₀ (hbot x₀)]
    rcases eq_or_ne (⨅ (z : E) (_ : z ≠ x₀), φ z) ⊥ with hm_bot | hm_bot
    · rw [hm_bot]
      exact bot_le
    rcases eq_or_ne (⨅ (z : E) (_ : z ≠ x₀), φ z) ⊤ with hm_top | hm_top
    · exfalso
      have h1 := hle_eps 1 zero_lt_one
      rw [hm_top, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    · rw [← EReal.coe_toReal hm_top hm_bot, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 ?_
      simpa only [EReal.coe_toReal hm_top hm_bot] using hle_eps ε hε
  · exact iInf₂_le x hx_eq

end VariationalAnalysis
