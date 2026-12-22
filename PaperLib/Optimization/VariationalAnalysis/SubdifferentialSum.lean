/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeRockafellar
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Thibault--Rockafellar Sum Theorem and Metric Slope Identification

Thibault--Rockafellar subdifferential sum rule, $F$-regularity sum theorem, minimal-norm
subgradient attainment via weak-$*$ compactness, and coincidence of the local metric slope with
the minimal dual norm of Clarke--Rockafellar subgradients on real normed spaces, all proved under
standard Lean axioms.

## Main results

- **Sum rules & $F$-regularity preservation**:
  `PaperLib.VariationalAnalysis.clarkeRockafellarSubdiff_add_coe_subset`,
  `PaperLib.VariationalAnalysis.IsFrechetRegularAt.add_coe`,
  `PaperLib.VariationalAnalysis.clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt`,
  `PaperLib.VariationalAnalysis.IsFrechetRegular.add_coe`,
  `PaperLib.VariationalAnalysis.clarkeRockafellarSubdiff_add_coe`.
- **Minimal-norm attainment & slope identification**:
  `PaperLib.VariationalAnalysis.isClosed_preimage_toStrongDual_clarkeRockafellarSubdiff`,
  `PaperLib.VariationalAnalysis.convex_clarkeRockafellarSubdiff`,
  `PaperLib.VariationalAnalysis.exists_isLeast_norm_clarkeRockafellarSubdiff`,
  `PaperLib.VariationalAnalysis.effDomSlope_subset_effDomSubdiff_and_exists_norm_le`,
  `PaperLib.VariationalAnalysis.IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff`,
  `PaperLib.VariationalAnalysis.IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope`,
  `PaperLib.VariationalAnalysis.IsFrechetRegular.effDomSlope_eq_effDomSubdiff`.
- **Concrete `[Nontrivial]` witnesses**:
  `PaperLib.VariationalAnalysis.exists_nontrivial_isFrechetRegular`,
  `PaperLib.VariationalAnalysis.exists_nontrivial_not_isFrechetRegular`.

## References

- R. T. Rockafellar, *Generalized directional derivatives and subgradients of nonconvex
  functions*, Canad. J. Math. **32** (1980), no. 2, 257–280, `doi:10.4153/cjm-1980-020-7`.
- L. Thibault, *On subdifferentials of optimal value functions*, SIAM J. Control Optim. **29**
  (1991), no. 5, 1019–1036, `doi:10.1137/0329056`.
- D. Aussel, J.-N. Corvellec, and M. Lassonde, *Mean value property and subdifferential criteria
  for lower semicontinuous functions*, Trans. Amer. Math. Soc. **347** (1995), no. 10,
  4147–4161, `doi:10.1090/s0002-9947-1995-1307998-0`.
- J.-P. Penot, *Calculus Without Derivatives*, Graduate Texts in Mathematics, vol. 266, Springer,
  New York, 2012, `doi:10.1007/978-1-4614-4538-8`.
* M. Ivanov, M. Konstantinov, N. Zlateva, *Subdifferential determination of a primal lower
  regular function on a Banach space*, arXiv:2502.13466 (2025) (source licensed under CC BY
  4.0).

## Tags

Clarke--Rockafellar subdifferential, Thibault--Rockafellar sum rule, Frechet regularity,
metric slope, Banach--Alaoglu, variational analysis
-/

public section

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise

namespace PaperLib.VariationalAnalysis

/-! ### Thibault--Rockafellar Sum Rule and Sum Theorem -/

section SumRules

private lemma exists_coe_of_ne_bot_of_le_sub {z : EReal} (hz : z ≠ ⊥) {r d : ℝ}
    (hle : z + (d : EReal) ≤ (r : EReal)) : ∃ a : ℝ, (a : EReal) = z := by
  cases z with
  | bot => exact False.elim (hz rfl)
  | coe a => exact ⟨a, rfl⟩
  | top => rw [EReal.top_add_coe] at hle; exact False.elim (EReal.coe_ne_top r (top_le_iff.1 hle))

private lemma clarkeRockafellarDirDeriv_zero_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hzero_ne_bot : clarkeRockafellarDirDeriv f x 0 ≠ ⊥) :
    clarkeRockafellarDirDeriv f x 0 = 0 := by
  have hle0 := clarkeRockafellarDirDeriv_zero_right_le f hbot htop
  have hhom := clarkeRockafellarDirDeriv_smul_right_of_pos f x 0 (by norm_num : (0 : ℝ) < 2)
  rw [smul_zero] at hhom
  cases hz : clarkeRockafellarDirDeriv f x 0 with
  | bot => exact False.elim (hzero_ne_bot hz)
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (0 : ℝ)) (hz ▸ hle0))
  | coe r =>
    rw [hz, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at hhom
    rw [EReal.coe_eq_zero]
    linarith

/-- Thibault--Rockafellar sum rule: if $f$ is proper and lower semicontinuous at
$x \in \mathrm{dom}(f)$ and $h : E \to \mathbb{R}$ is locally Lipschitz at $x$, then
$\partial(f + h)(x) \subseteq \partial f(x) + \partial h(x)$. -/
theorem clarkeRockafellarSubdiff_add_coe_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {h : E → ℝ} {x : E} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuousAt f x) (hx : x ∈ effDom f)
    (hh_lip : IsLocallyLipschitzAt h x) :
    clarkeRockafellarSubdiff (fun z ↦ f z + (h z : EReal)) x ⊆
      clarkeRockafellarSubdiff f x + clarkeRockafellarSubdiff (fun z ↦ (h z : EReal)) x := by
  intro p hp
  have hbot : f x ≠ ⊥ := hf_prop.ne_bot x
  have htop : f x ≠ ⊤ := hx
  obtain ⟨K, hK⟩ := hh_lip
  -- Step 1: Rule out `f°(x; u₀) = ⊥` and verify `f°(x; 0) = 0`.
  by_cases hex_bot : ∃ u₀ : E, clarkeRockafellarDirDeriv f x u₀ = ⊥
  · obtain ⟨u₀, hu₀⟩ := hex_bot
    have hle_sum := clarkeRockafellarDirDeriv_add_coe_le hbot htop ⟨K, hK⟩ u₀
    rw [hu₀, clarkeRockafellarDirDeriv_coe_eq_clarkeDirDeriv ⟨K, hK⟩ u₀,
      ← hK.coe_toReal_clarkeDirDeriv u₀, EReal.bot_add] at hle_sum
    exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 ((hp.2.2 u₀).trans hle_sum)))
  push Not at hex_bot
  have hf_zero : clarkeRockafellarDirDeriv f x 0 = 0 :=
    clarkeRockafellarDirDeriv_zero_eq_zero hbot htop (hex_bot 0)
  -- Step 2: Define the infimal-convolution majorant `θ` and derive pointwise bounds.
  let S : E → Set ℝ := fun w ↦ {r : ℝ | ∃ u : E,
    clarkeRockafellarDirDeriv f x u +
      (((clarkeDirDeriv h x (u - w)).toReal - p (u - w) : ℝ) : EReal) ≤ (r : EReal)}
  let θ : E → ℝ := fun w ↦ sInf (S w)
  have hmem_zero : ∀ w : E, (clarkeDirDeriv h x (-w)).toReal - p (-w) ∈ S w := fun w ↦
    ⟨0, by rw [hf_zero, zero_add, zero_sub]⟩
  have hbdd : ∀ w : E, p w - (clarkeDirDeriv h x w).toReal ∈ lowerBounds (S w) := by
    intro w r ⟨u, hu⟩
    obtain ⟨a, ha⟩ := exists_coe_of_ne_bot_of_le_sub (hex_bot u) hu
    rw [← ha, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
    have hpu : p u ≤ a + (clarkeDirDeriv h x u).toReal := by
      have hsub_le := (hp.2.2 u).trans (clarkeRockafellarDirDeriv_add_coe_le hbot htop ⟨K, hK⟩ u)
      rwa [clarkeRockafellarDirDeriv_coe_eq_clarkeDirDeriv ⟨K, hK⟩ u, ← ha,
        ← hK.coe_toReal_clarkeDirDeriv u, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_le
    have hsub_add : (clarkeDirDeriv h x u).toReal ≤
        (clarkeDirDeriv h x w).toReal + (clarkeDirDeriv h x (u - w)).toReal := by
      simpa [add_sub_cancel] using hK.toReal_clarkeDirDeriv_add_le w (u - w)
    have hp_split : p u = p w + p (u - w) := by rw [← p.map_add, add_sub_cancel]
    linarith
  have hθ_low : ∀ w : E, p w - (clarkeDirDeriv h x w).toReal ≤ θ w :=
    fun w ↦ le_csInf ⟨_, hmem_zero w⟩ (hbdd w)
  have hθ_high : ∀ w : E, θ w ≤ (clarkeDirDeriv h x (-w)).toReal - p (-w) :=
    fun w ↦ csInf_le ⟨_, hbdd w⟩ (hmem_zero w)
  have hθ_le_f : ∀ w : E, (θ w : EReal) ≤ clarkeRockafellarDirDeriv f x w := fun w ↦ by
    rcases eq_or_ne (clarkeRockafellarDirDeriv f x w) ⊤ with hw_top | hw_top
    · rw [hw_top]; exact le_top
    · rw [← EReal.coe_toReal hw_top (hex_bot w), EReal.coe_le_coe_iff]
      exact csInf_le ⟨_, hbdd w⟩ ⟨w, by rw [sub_self, clarkeDirDeriv_zero_right, EReal.toReal_zero,
        p.map_zero, sub_zero, EReal.coe_zero, add_zero, EReal.coe_toReal hw_top (hex_bot w)]⟩
  have hθ_abs : ∀ w : E, |θ w| ≤ (K + ‖p‖) * ‖w‖ := by
    intro w
    have hdir_w := (le_abs_self _).trans (hK.abs_toReal_clarkeDirDeriv_le w)
    have hdir_neg : (clarkeDirDeriv h x (-w)).toReal ≤ K * ‖w‖ := by
      simpa [norm_neg] using (le_abs_self _).trans (hK.abs_toReal_clarkeDirDeriv_le (-w))
    have hp_w := (neg_le_abs _).trans (p.le_opNorm w)
    have hp_neg : -p (-w) ≤ ‖p‖ * ‖w‖ := by
      simpa [norm_neg] using (neg_le_abs _).trans (p.le_opNorm (-w))
    exact abs_le.2 ⟨by linarith [hθ_low w], by linarith [hθ_high w]⟩
  -- Step 3: Prove positive homogeneity, subadditivity, and `θ 0 = 0`.
  have hS_scale : ∀ {c : ℝ}, 0 < c → ∀ {w : E} {r : ℝ}, r ∈ S w → c * r ∈ S (c • w) := by
    intro c hc w r ⟨u, hu⟩
    obtain ⟨a, ha⟩ := exists_coe_of_ne_bot_of_le_sub (hex_bot u) hu
    rw [← ha, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
    refine ⟨c • u, ?_⟩
    have hsmul_f : clarkeRockafellarDirDeriv f x (c • u) = ((c * a : ℝ) : EReal) := by
      rw [clarkeRockafellarDirDeriv_smul_right_of_pos f x u hc, ← ha, ← EReal.coe_mul]
    have hsmul_h : (clarkeDirDeriv h x (c • u - c • w)).toReal =
        c * (clarkeDirDeriv h x (u - w)).toReal := by
      rw [← smul_sub, clarkeDirDeriv_smul_right_of_pos h x (u - w) hc,
        ← hK.coe_toReal_clarkeDirDeriv (u - w), ← EReal.coe_mul]; rfl
    have hp_smul : p (c • u - c • w) = c * p (u - w) := by
      rw [← smul_sub, p.map_smul, smul_eq_mul]
    rw [hsmul_f, hsmul_h, hp_smul, ← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
  have hθ_hom : ∀ (c : ℝ), 0 < c → ∀ w : E, θ (c • w) = c * θ w := by
    intro c hc w
    refine le_antisymm
      (((div_le_iff₀ hc).1 (le_csInf ⟨_, hmem_zero w⟩ fun r hr ↦ (div_le_iff₀ hc).2
        (by rw [mul_comm]; exact csInf_le ⟨_, hbdd (c • w)⟩ (hS_scale hc hr)))).trans_eq
        (mul_comm _ _))
      (le_csInf ⟨_, hmem_zero (c • w)⟩ fun r hr ↦ (le_inv_mul_iff₀ hc).1 ?_)
    have hi := hS_scale (inv_pos.2 hc) hr; rw [inv_smul_smul₀ hc.ne'] at hi
    exact csInf_le ⟨_, hbdd w⟩ hi
  have hθ_add : ∀ w₁ w₂ : E, θ (w₁ + w₂) ≤ θ w₁ + θ w₂ := by
    intro w₁ w₂
    have hsum_mem : ∀ r₁ ∈ S w₁, ∀ r₂ ∈ S w₂, θ (w₁ + w₂) ≤ r₁ + r₂ := by
      rintro r₁ ⟨u₁, hu₁⟩ r₂ ⟨u₂, hu₂⟩
      refine csInf_le ⟨_, hbdd (w₁ + w₂)⟩ ⟨u₁ + u₂, ?_⟩
      obtain ⟨a₁, ha₁⟩ := exists_coe_of_ne_bot_of_le_sub (hex_bot u₁) hu₁
      obtain ⟨a₂, ha₂⟩ := exists_coe_of_ne_bot_of_le_sub (hex_bot u₂) hu₂
      rw [← ha₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu₁
      rw [← ha₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu₂
      have hf_add := (clarkeRockafellarDirDeriv_add_le hf_lsc hbot htop hex_bot u₁ u₂).trans_eq
        (by rw [← ha₁, ← ha₂, ← EReal.coe_add])
      have hh_add : (clarkeDirDeriv h x ((u₁ + u₂) - (w₁ + w₂))).toReal ≤
          (clarkeDirDeriv h x (u₁ - w₁)).toReal + (clarkeDirDeriv h x (u₂ - w₂)).toReal := by
        rw [show (u₁ + u₂) - (w₁ + w₂) = (u₁ - w₁) + (u₂ - w₂) by abel]
        exact hK.toReal_clarkeDirDeriv_add_le (u₁ - w₁) (u₂ - w₂)
      have hp_add : p ((u₁ + u₂) - (w₁ + w₂)) = p (u₁ - w₁) + p (u₂ - w₂) := by
        rw [show (u₁ + u₂) - (w₁ + w₂) = (u₁ - w₁) + (u₂ - w₂) by abel, p.map_add]
      refine (add_le_add hf_add le_rfl).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    have hbound_r₂ : ∀ r₁ ∈ S w₁, θ (w₁ + w₂) - r₁ ≤ θ w₂ := fun r₁ hr₁ ↦
      le_csInf ⟨_, hmem_zero w₂⟩ fun r₂ hr₂ ↦ sub_le_iff_le_add'.2 (hsum_mem r₁ hr₁ r₂ hr₂)
    exact sub_le_iff_le_add.1 (le_csInf ⟨_, hmem_zero w₁⟩ fun r₁ hr₁ ↦
      sub_le_iff_le_add.2 (by linarith [hbound_r₂ r₁ hr₁]))
  have hθ_zero : θ 0 = 0 := by have h := hθ_hom 2 (by norm_num) 0; rw [smul_zero] at h; linarith
  -- Step 4: Extend `0` from `⊥` via Hahn--Banach and bound `‖q‖ ≤ K + ‖p‖`.
  obtain ⟨q₀, _, hq₀⟩ := exists_extension_of_le_sublinear
    (LinearMap.toPMap (0 : E →ₗ[ℝ] ℝ) ⊥) θ hθ_hom hθ_add fun z ↦ by
      have hz : (z : E) = 0 := (Submodule.mem_bot ℝ).1 z.property
      change (0 : ℝ) ≤ θ (z : E); rw [hz, hθ_zero]
  let q : E →L[ℝ] ℝ := q₀.mkContinuous (K + ‖p‖) fun w ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hneg_q : -q₀ w ≤ θ (-w) := by simpa using hq₀ (-w)
    have hneg_θ : θ (-w) ≤ (K + ‖p‖) * ‖w‖ := by
      simpa [norm_neg] using (le_abs_self _).trans (hθ_abs (-w))
    exact ⟨by linarith, (hq₀ w).trans ((le_abs_self _).trans (hθ_abs w))⟩
  -- Step 5: Split `p = q + (p - q)` with `q ∈ ∂f(x)` and `p - q ∈ ∂h(x)`.
  refine ⟨q, ⟨hbot, htop, fun w ↦ (EReal.coe_le_coe_iff.2 (hq₀ w)).trans (hθ_le_f w)⟩,
    p - q, ?_, add_sub_cancel q p⟩
  rw [clarkeRockafellarSubdiff_coe_eq_clarkeSubdiff ⟨K, hK⟩, mem_clarkeSubdiff_iff]
  intro w
  rw [← hK.coe_toReal_clarkeDirDeriv w, EReal.coe_le_coe_iff]
  have hneg_q : -q₀ w ≤ θ (-w) := by simpa using hq₀ (-w)
  have hneg_θ : θ (-w) ≤ (clarkeDirDeriv h x w).toReal - p w := by simpa using hθ_high (-w)
  change p w - q₀ w ≤ (clarkeDirDeriv h x w).toReal
  linarith

/-- Pointwise Sum Theorem: if $f$ is proper and lower semicontinuous at $x$, $h : E \to \mathbb{R}$
is locally Lipschitz at $x$, and both $f$ and $h$ are $F$-regular at $x$, then $f + h$ is
$F$-regular at $x$. -/
theorem IsFrechetRegularAt.add_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {h : E → ℝ} {x : E} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuousAt f x) (hh_lip : IsLocallyLipschitzAt h x)
    (hf_reg : IsFrechetRegularAt f x)
    (hh_reg : IsFrechetRegularAt (fun z ↦ (h z : EReal)) x) :
    IsFrechetRegularAt (fun z ↦ f z + (h z : EReal)) x := by
  by_cases hx : x ∈ effDom f
  · refine IsFrechetRegularAt.of_clarkeRockafellarSubdiff_subset ?_
    refine (clarkeRockafellarSubdiff_add_coe_subset hf_prop hf_lsc hx hh_lip).trans ?_
    rw [← isFrechetRegularAt_iff.1 hf_reg, ← isFrechetRegularAt_iff.1 hh_reg]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact add_mem_frechetSubdiff hf_prop.ne_bot (fun _ ↦ EReal.coe_ne_bot _) hp hq
  · have htop : f x = ⊤ := not_not.1 hx
    have hsum_top : (fun z ↦ f z + (h z : EReal)) x = ⊤ := htop ▸ EReal.top_add_coe (h x)
    rw [isFrechetRegularAt_iff,
      frechetSubdiff_of_eq_top (f := fun z ↦ f z + (h z : EReal)) hsum_top,
      clarkeRockafellarSubdiff_of_eq_top (f := fun z ↦ f z + (h z : EReal)) hsum_top]

/-- Pointwise subdifferential sum equality under $F$-regularity:
$\partial(f + h)(x) = \partial f(x) + \partial h(x)$. -/
theorem clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {h : E → ℝ} {x : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuousAt f x)
    (hh_lip : IsLocallyLipschitzAt h x) (hf_reg : IsFrechetRegularAt f x)
    (hh_reg : IsFrechetRegularAt (fun z ↦ (h z : EReal)) x) :
    clarkeRockafellarSubdiff (fun z ↦ f z + (h z : EReal)) x =
      clarkeRockafellarSubdiff f x + clarkeRockafellarSubdiff (fun z ↦ (h z : EReal)) x := by
  by_cases hx : x ∈ effDom f
  · refine Subset.antisymm (clarkeRockafellarSubdiff_add_coe_subset hf_prop hf_lsc hx hh_lip) ?_
    rw [← isFrechetRegularAt_iff.1 hf_reg, ← isFrechetRegularAt_iff.1 hh_reg]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact frechetSubdiff_subset_clarkeRockafellarSubdiff _ x
      (add_mem_frechetSubdiff hf_prop.ne_bot (fun _ ↦ EReal.coe_ne_bot _) hp hq)
  · have htop : f x = ⊤ := not_not.1 hx
    have hsum_top : (fun z ↦ f z + (h z : EReal)) x = ⊤ := htop ▸ EReal.top_add_coe (h x)
    rw [clarkeRockafellarSubdiff_of_eq_top (f := fun z ↦ f z + (h z : EReal)) hsum_top,
      clarkeRockafellarSubdiff_of_eq_top htop, Set.empty_add]

/-- Global Sum Theorem: if $f$ is proper and lower semicontinuous, $h : E \to \mathbb{R}$ is
locally Lipschitz, and both $f$ and $h$ are globally $F$-regular, then $f + h$ is globally
$F$-regular. -/
theorem IsFrechetRegular.add_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {h : E → ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hh_lip : LocallyLipschitz h)
    (hf_reg : IsFrechetRegular f)
    (hh_reg : IsFrechetRegular (fun z ↦ (h z : EReal))) :
    IsFrechetRegular (fun z ↦ f z + (h z : EReal)) :=
  fun x ↦ IsFrechetRegularAt.add_coe hf_prop (hf_lsc.lowerSemicontinuousAt x)
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hh_lip x) (hf_reg x) (hh_reg x)

/-- Global subdifferential sum equality under $F$-regularity:
$\partial(f + h)(x) = \partial f(x) + \partial h(x)$ for all $x \in E$. -/
theorem clarkeRockafellarSubdiff_add_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {h : E → ℝ} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hh_lip : LocallyLipschitz h)
    (hf_reg : IsFrechetRegular f)
    (hh_reg : IsFrechetRegular (fun z ↦ (h z : EReal))) (x : E) :
    clarkeRockafellarSubdiff (fun z ↦ f z + (h z : EReal)) x =
      clarkeRockafellarSubdiff f x + clarkeRockafellarSubdiff (fun z ↦ (h z : EReal)) x :=
  clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt hf_prop
    (hf_lsc.lowerSemicontinuousAt x)
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hh_lip x) (hf_reg x) (hh_reg x)

end SumRules

/-! ### Minimal-Norm Subgradient Attainment and Slope Identification -/

section SlopeIdentification

/-- The Clarke--Rockafellar subdifferential $\partial f(x)$ is weak-$*$ closed in $E^*$. -/
theorem isClosed_preimage_toStrongDual_clarkeRockafellarSubdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (x : E) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeRockafellarSubdiff f x) := by
  by_cases hbot : f x = ⊥
  · rw [clarkeRockafellarSubdiff_of_eq_bot hbot, preimage_empty]; exact isClosed_empty
  by_cases htop : f x = ⊤
  · rw [clarkeRockafellarSubdiff_of_eq_top htop, preimage_empty]; exact isClosed_empty
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' clarkeRockafellarSubdiff f x =
      ⋂ h : E, {w : WeakDual ℝ E | ((w h : ℝ) : EReal) ≤ clarkeRockafellarDirDeriv f x h} := by
    ext w; simp only [mem_preimage, mem_clarkeRockafellarSubdiff_iff, mem_iInter]
    exact ⟨fun ⟨_, _, h⟩ i ↦ h i, fun h ↦ ⟨hbot, htop, h⟩⟩
  rw [heq]
  exact isClosed_iInter fun h ↦
    isClosed_le (continuous_coe_real_ereal.comp (WeakDual.continuous_eval continuous_id h))
      continuous_const

/-- The Clarke--Rockafellar subdifferential $\partial f(x)$ is convex in $E^*$. -/
theorem convex_clarkeRockafellarSubdiff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x : E) :
    Convex ℝ (clarkeRockafellarSubdiff f x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨hp₁.1, hp₁.2.1, fun h ↦ ?_⟩
  have h₁ := hp₁.2.2 h; have h₂ := hp₂.2.2 h
  cases hz : clarkeRockafellarDirDeriv f x h with
  | bot => rw [hz] at h₁; exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 h₁))
  | top => exact le_top
  | coe r =>
    rw [hz, EReal.coe_le_coe_iff] at h₁ h₂; rw [EReal.coe_le_coe_iff]
    change a * p₁ h + b * p₂ h ≤ r
    have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Whenever $\partial f(x) \neq \emptyset$, $\partial f(x)$ attains its minimum dual norm
$\min\{\|p\| : p \in \partial f(x)\}$. -/
theorem exists_isLeast_norm_clarkeRockafellarSubdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hne : (clarkeRockafellarSubdiff f x).Nonempty) :
    ∃ p₀ ∈ clarkeRockafellarSubdiff f x, ∀ p ∈ clarkeRockafellarSubdiff f x, ‖p₀‖ ≤ ‖p‖ := by
  -- Step 1: Form the infimum `r` of subgradient norms and weak-* closed ball intersections `B R`.
  obtain ⟨q, hq⟩ := hne
  let Φ := WeakDual.toStrongDual (𝕜 := ℝ) (E := E)
  let norms : Set ℝ := (fun p : E →L[ℝ] ℝ ↦ ‖p‖) '' clarkeRockafellarSubdiff f x
  have hnorms_ne : norms.Nonempty := ⟨‖q‖, q, hq, rfl⟩
  have hnorms_bdd : BddBelow norms := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact norm_nonneg p⟩
  set r : ℝ := sInf norms
  let B : ℝ → Set (WeakDual ℝ E) := fun R ↦
    (Φ ⁻¹' clarkeRockafellarSubdiff f x) ∩ (Φ ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R)
  have hB_closed : ∀ R, IsClosed (B R) := fun R ↦
    (isClosed_preimage_toStrongDual_clarkeRockafellarSubdiff f x).inter
      (WeakDual.isClosed_closedBall 0 R)
  have hK_compact : IsCompact (B ‖q‖) :=
    (WeakDual.isCompact_closedBall 0 ‖q‖).inter_left
      (isClosed_preimage_toStrongDual_clarkeRockafellarSubdiff f x)
  -- Step 2: Intersect nested nonempty weak-* compact sets `F n` shrinking onto radius `r`.
  let F : ℕ → Set (WeakDual ℝ E) := fun n ↦ B ‖q‖ ∩ B (r + 1 / ((n : ℝ) + 1))
  have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n w ⟨hwK, hwS, hwB⟩ ↦
    ⟨hwK, hwS, Metric.closedBall_subset_closedBall (α := StrongDual ℝ E) (by gcongr; norm_num) hwB⟩
  have hmemB : ∀ (p' : E →L[ℝ] ℝ) (R : ℝ),
      p' ∈ clarkeRockafellarSubdiff f x → ‖p'‖ ≤ R → Φ.symm p' ∈ B R := by
    intro p' R hp' hR
    refine ⟨?_, ?_⟩
    · change Φ (Φ.symm p') ∈ clarkeRockafellarSubdiff f x
      rw [Φ.apply_symm_apply]
      exact hp'
    · change Φ (Φ.symm p') ∈ Metric.closedBall (0 : StrongDual ℝ E) R
      rw [Φ.apply_symm_apply, Metric.mem_closedBall, dist_zero_right]
      exact hR
  have hF_ne : ∀ n, (F n).Nonempty := by
    intro n
    obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := exists_lt_of_csInf_lt hnorms_ne
      (lt_add_of_pos_right r (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    rcases le_total ‖p‖ ‖q‖ with hpq | hqp
    · exact ⟨Φ.symm p, ⟨hmemB p ‖q‖ hp hpq, hmemB p (r + 1 / ((n : ℝ) + 1)) hp hp_lt.le⟩⟩
    · exact ⟨Φ.symm q, ⟨hmemB q ‖q‖ hq le_rfl,
        hmemB q (r + 1 / ((n : ℝ) + 1)) hq (hqp.trans hp_lt.le)⟩⟩
  -- Step 3: Extract `w₀ ∈ ⋂ n, F n` via Cantor/Banach--Alaoglu compactness and bound `‖Φ w₀‖ ≤ r`.
  obtain ⟨w₀, hw₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti hF_ne (hK_compact.inter_right (hB_closed _))
    (fun n ↦ (hB_closed _).inter (hB_closed _))
  rw [mem_iInter] at hw₀
  refine ⟨Φ w₀, (hw₀ 0).2.1, fun p hp ↦ le_trans ?_ (csInf_le hnorms_bdd ⟨p, hp, rfl⟩)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hwn : Φ w₀ ∈ Metric.closedBall (0 : StrongDual ℝ E) (r + 1 / ((n : ℝ) + 1)) := (hw₀ n).2.2
  rw [Metric.mem_closedBall, dist_zero_right] at hwn; linarith

private lemma exists_mem_clarkeRockafellarSubdiff_norm_le_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuousAt f x)
    (hx : x ∈ effDomSlope f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ clarkeRockafellarSubdiff f x, ‖p‖ ≤ (localSlope f x).toReal + ε := by
  have hx_dom : x ∈ effDom f := effDomSlope_subset_effDom f hx
  have hbot : f x ≠ ⊥ := hf_prop.ne_bot x
  have htop : f x ≠ ⊤ := hx_dom
  -- Step 1: Perturb `f` by `z ↦ s * ‖z - x‖` with `s = |∇f|(x) + ε` to obtain a local minimum.
  set s : ℝ := (localSlope f x).toReal + ε
  have hs_pos : 0 < s := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
  have hslope_lt : localSlope f x < ENNReal.ofReal s := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hx]
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).2 (by linarith)
  rw [localSlope_of_ne_top hx_dom] at hslope_lt
  obtain ⟨U, hU, hU_lt⟩ := (eventually_lt_of_limsup_lt hslope_lt).exists_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
  let h : E → ℝ := fun z ↦ s * ‖z - x‖
  have hmin : IsLocalMin (fun z ↦ f z + (h z : EReal)) x := by
    refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · simp [h]
    · change f x + (h x : EReal) ≤ f y + (h y : EReal)
      rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
      · rw [hy_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      have hy_bot : f y ≠ ⊥ := hf_prop.ne_bot y
      have hdiv_lt := hU_lt y (hball ⟨hy, hyx⟩)
      have hsub_lt : (f x - f y).toENNReal < ENNReal.ofReal s * edist x y :=
        (ENNReal.div_lt_iff (.inl (edist_pos.2 hyx.symm).ne') (.inl (edist_ne_top x y))).1 hdiv_lt
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_sub,
        EReal.real_coe_toENNReal, edist_dist, dist_comm, dist_eq_norm,
        ← ENNReal.ofReal_mul hs_pos.le] at hsub_lt
      have hreal_lt := (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos hs_pos (norm_pos_iff.2 (sub_ne_zero.2 hyx)))).1 hsub_lt
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [h]; simp only [sub_self, norm_zero, mul_zero, add_zero]; linarith
  -- Step 2: Apply Fermat's rule to `f + h` and split `0 = p + q` via the sum rule.
  have hsum_bot : f x + (h x : EReal) ≠ ⊥ := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]; exact EReal.coe_ne_bot _
  have hsum_top : f x + (h x : EReal) ≠ ⊤ := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]; exact EReal.coe_ne_top _
  have h0_mem : (0 : E →L[ℝ] ℝ) ∈ clarkeRockafellarSubdiff (fun z ↦ f z + (h z : EReal)) x :=
    frechetSubdiff_subset_clarkeRockafellarSubdiff _ x
      (zero_mem_frechetSubdiff_of_isLocalMin hsum_bot hsum_top hmin)
  have hh_lip_with : IsLocallyLipschitzWithAt s h x := by
    refine ⟨hs_pos.le, univ, univ_mem, fun y _ z _ ↦ ?_⟩
    dsimp only [h]; rw [← mul_sub, abs_mul, abs_of_pos hs_pos]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le (y - x) (z - x)).trans_eq
      (by rw [sub_sub_sub_cancel_right])) hs_pos.le
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    clarkeRockafellarSubdiff_add_coe_subset hf_prop hf_lsc hx_dom ⟨s, hh_lip_with⟩ h0_mem
  rw [clarkeRockafellarSubdiff_coe_eq_clarkeSubdiff ⟨s, hh_lip_with⟩] at hq
  refine ⟨p, hp, ?_⟩
  rw [eq_neg_of_add_eq_zero_left hpq, norm_neg]
  exact hh_lip_with.norm_le_of_mem_clarkeSubdiff hq

/-- Every point of finite local slope lies in $\mathrm{dom}\,\partial f$ and admits a
Clarke--Rockafellar subgradient of dual norm at most $|\nabla f|(x)$. -/
theorem effDomSlope_subset_effDomSubdiff_and_exists_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {x : E} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuousAt f x) (hx : x ∈ effDomSlope f) :
    x ∈ effDomSubdiff f ∧ ∃ p₀ ∈ clarkeRockafellarSubdiff f x, ‖p₀‖ ≤ (localSlope f x).toReal := by
  obtain ⟨p₁, hp₁, _⟩ :=
    exists_mem_clarkeRockafellarSubdiff_norm_le_add hf_prop hf_lsc hx zero_lt_one
  obtain ⟨p₀, hp₀, hmin⟩ := exists_isLeast_norm_clarkeRockafellarSubdiff ⟨p₁, hp₁⟩
  refine ⟨⟨p₀, hp₀⟩, p₀, hp₀, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨p, hp, hle⟩ := exists_mem_clarkeRockafellarSubdiff_norm_le_add hf_prop hf_lsc hx hε
  exact (hmin p hp).trans hle

private lemma mem_effDomSlope_and_localSlope_le_norm_of_mem_frechetSubdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E} {p : E →L[ℝ] ℝ}
    (hp : p ∈ frechetSubdiff f x) :
    x ∈ effDomSlope f ∧ (localSlope f x).toReal ≤ ‖p‖ := by
  rcases mem_frechetSubdiff_iff.1 hp with ⟨hbot, htop, hfrechet⟩
  have hbound : ∀ ε > (0 : ℝ), localSlope f x ≤ ENNReal.ofReal (‖p‖ + ε) := by
    intro ε hε; rw [localSlope_of_ne_top htop]; refine limsup_le_of_le (h := ?_)
    filter_upwards [nhdsWithin_le_nhds (hfrechet ε hε)] with y hy
    rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
    · simp [hy_top]
    · have hy_bot : f y ≠ ⊥ := fun hbot_y ↦ by
        rw [hbot_y] at hy; exact EReal.coe_ne_bot _ (le_bot_iff.1 hy)
      have hy_real : (f x).toReal + p (y - x) - ε * ‖y - x‖ ≤ (f y).toReal := by
        have hy' := hy; conv_rhs at hy' => rw [← EReal.coe_toReal hy_top hy_bot]
        exact EReal.coe_le_coe_iff.1 hy'
      have hp_neg : -p (y - x) ≤ ‖p‖ * ‖y - x‖ := (neg_le_abs _).trans (p.le_opNorm (y - x))
      have hdiff : (f x).toReal - (f y).toReal ≤ (‖p‖ + ε) * dist x y := by
        rw [dist_comm, dist_eq_norm]; linarith
      refine ENNReal.div_le_of_le_mul ?_
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_sub,
        EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hdiff
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one),
    le_of_forall_pos_le_add fun ε hε ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound ε hε)⟩

/-- At an $F$-regular point $x$, $x \in \mathrm{dom}|\nabla f|$ if and only if
$x \in \mathrm{dom}\,\partial f$. -/
theorem IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuousAt f x)
    (hf_reg : IsFrechetRegularAt f x) : x ∈ effDomSlope f ↔ x ∈ effDomSubdiff f := by
  refine ⟨fun hx ↦ (effDomSlope_subset_effDomSubdiff_and_exists_norm_le hf_prop hf_lsc hx).1,
    fun ⟨p, hp⟩ ↦ ?_⟩
  rw [← isFrechetRegularAt_iff.1 hf_reg] at hp
  exact (mem_effDomSlope_and_localSlope_le_norm_of_mem_frechetSubdiff hp).1

/-- At an $F$-regular point $x \in \mathrm{dom}|\nabla f|$, the local metric slope
$|\nabla f|(x)$ equals the minimum dual norm $\min\{\|p\| : p \in \partial f(x)\}$. -/
theorem IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuousAt f x)
    (hf_reg : IsFrechetRegularAt f x) (hx : x ∈ effDomSlope f) :
    ∃ p₀ ∈ clarkeRockafellarSubdiff f x,
      (localSlope f x).toReal = ‖p₀‖ ∧ ∀ p ∈ clarkeRockafellarSubdiff f x, ‖p₀‖ ≤ ‖p‖ := by
  obtain ⟨_, p₁, hp₁, hp₁_le⟩ :=
    effDomSlope_subset_effDomSubdiff_and_exists_norm_le hf_prop hf_lsc hx
  obtain ⟨p₀, hp₀, hmin⟩ := exists_isLeast_norm_clarkeRockafellarSubdiff ⟨p₁, hp₁⟩
  have hle_norm : (localSlope f x).toReal ≤ ‖p₀‖ :=
    (mem_effDomSlope_and_localSlope_le_norm_of_mem_frechetSubdiff
      (isFrechetRegularAt_iff.1 hf_reg ▸ hp₀)).2
  exact ⟨p₀, hp₀, le_antisymm hle_norm ((hmin p₁ hp₁).trans hp₁_le), hmin⟩

/-- For a globally $F$-regular proper lower semicontinuous functional,
$\mathrm{dom}|\nabla f| = \mathrm{dom}\,\partial f$. -/
theorem IsFrechetRegular.effDomSlope_eq_effDomSubdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f) (hf_reg : IsFrechetRegular f) :
    effDomSlope f = effDomSubdiff f := by
  ext x
  exact IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hf_prop
    (hf_lsc.lowerSemicontinuousAt x) (hf_reg x)

end SlopeIdentification

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- On any nontrivial real normed space, $x \mapsto \|x\|$ provides a non-constant, proper,
lower semicontinuous, globally $F$-regular functional. -/
theorem exists_nontrivial_isFrechetRegular (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        IsFrechetRegular f := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  refine ⟨fun x : E ↦ (‖x‖ : EReal), 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    IsFrechetRegular.of_convexOn convexOn_univ_norm continuous_norm⟩
  dsimp only at h
  rw [norm_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
  exact hb (norm_eq_zero.1 h.symm)

/-- On any nontrivial real normed space, $x \mapsto -\|x\|$ provides a non-constant, proper,
lower semicontinuous functional that fails $F$-regularity at $0$. -/
theorem exists_nontrivial_not_isFrechetRegular (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        ¬ IsFrechetRegular f := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  let f : E → EReal := fun x ↦ ((-‖x‖ : ℝ) : EReal)
  refine ⟨f, 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm.neg).lowerSemicontinuous, fun hreg ↦ ?_⟩
  · dsimp only [f] at h
    rw [norm_zero, neg_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
    exact hb (norm_eq_zero.1 (neg_eq_zero.1 h.symm))
  · have hh_lip : IsLocallyLipschitzAt (fun x : E ↦ -‖x‖) 0 :=
      (isLocallyLipschitzWithAt_norm 0).neg.isLocallyLipschitzAt
    have h0_mem : (0 : E →L[ℝ] ℝ) ∈ clarkeRockafellarSubdiff f 0 := by
      rw [clarkeRockafellarSubdiff_coe_eq_clarkeSubdiff hh_lip, mem_clarkeSubdiff_iff]
      intro v
      rw [clarkeDirDeriv_neg_fun, clarkeDirDeriv_norm_zero (-v), norm_neg, zero_apply,
        EReal.coe_zero, EReal.coe_nonneg]
      exact norm_nonneg v
    rw [← isFrechetRegularAt_iff.1 (hreg 0)] at h0_mem
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.1 ((mem_frechetSubdiff_coe_iff.1 h0_mem) (1 / 2) (by norm_num))
    let y : E := (δ / (2 * ‖b‖)) • b
    have hy_norm : ‖y‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [(norm_pos_iff.2 hb).ne']
    have h_ineq := hball (by rw [Metric.mem_ball, dist_zero_right, hy_norm]; exact half_lt_self hδ)
    simp only [norm_zero, neg_zero, zero_apply, zero_add, sub_zero, one_div] at h_ineq
    change 0 - 2⁻¹ * ‖y‖ ≤ -‖y‖ at h_ineq
    have hy_pos : 0 < ‖y‖ := hy_norm ▸ half_pos hδ
    linarith [h_ineq, hy_pos]

end Witnesses

end PaperLib.VariationalAnalysis
