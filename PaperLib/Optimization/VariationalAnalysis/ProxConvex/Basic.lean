/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.StrongQuasiconvexProjection
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Strong Quasiconvexity, Coercivity Hierarchies, and Prox-Convexity

Foundational definitions and structural theorems for extended-real $\gamma$-strong
quasiconvexity, the $2$-supercoercive / norm-coercive / $2$-weakly coercive asymptotic growth
hierarchy, constrained Moreau–Yosida resolvents `proxSetOn`, prox-convex functionals, and
separable $\ell^2$-product preservation of prox-convexity.

## Main definitions

- `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn`: extended-real $\gamma$-strong
  quasiconvexity on a subset `S`.
- `PaperLib.VariationalAnalysis.IsTwoSupercoerciveOn`,
  `PaperLib.VariationalAnalysis.IsTwoSupercoercive`: $2$-supercoercivity on `K` and globally.
- `PaperLib.VariationalAnalysis.IsTwoWeaklyCoerciveOn`,
  `PaperLib.VariationalAnalysis.IsTwoWeaklyCoercive`: $2$-weak coercivity on `K` and globally.
- `PaperLib.VariationalAnalysis.proxSetOn`: constrained Moreau–Yosida resolvent set
  `Prox_{β h}(K, z)`.
- `PaperLib.VariationalAnalysis.IsProxConvexAtOn`,
  `PaperLib.VariationalAnalysis.IsProxConvexOn`: prox-convexity inequality and prox-convex
  functionals.

## Main results

- `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn.mono`,
  `PaperLib.VariationalAnalysis.isStronglyQuasiconvexERealOn_coe_iff`,
  `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn.to_isStronglyQuasiconvex`,
  `PaperLib.VariationalAnalysis.StrongConvexOn.isStronglyQuasiconvexERealOn`,
  `PaperLib.VariationalAnalysis.isStronglyQuasiconvexERealOn_of_isStronglyConvexWith`.
- `PaperLib.VariationalAnalysis.isTwoSupercoerciveOn_iff_exists_radius`,
  `PaperLib.VariationalAnalysis.isTwoWeaklyCoerciveOn_iff_forall_radius`,
  `PaperLib.VariationalAnalysis.isTwoSupercoerciveOn_iff_liminf_pos`,
  `PaperLib.VariationalAnalysis.isTwoWeaklyCoerciveOn_iff_liminf_nonneg`,
  `PaperLib.VariationalAnalysis.IsTwoSupercoerciveOn.isNormCoerciveOn`,
  `PaperLib.VariationalAnalysis.isTwoWeaklyCoerciveOn_of_isNormCoerciveOn`,
  `PaperLib.VariationalAnalysis.abs_isNormCoercive_and_not_isTwoSupercoercive`,
  `PaperLib.VariationalAnalysis.id_isTwoWeaklyCoercive_and_not_isNormCoercive`,
  `PaperLib.VariationalAnalysis.exists_nontrivial_coercivity_strict_hierarchy`.
- `PaperLib.VariationalAnalysis.mem_proxSetOn_iff_isMinOn`,
  `PaperLib.VariationalAnalysis.mem_of_mem_proxSetOn`,
  `PaperLib.VariationalAnalysis.apply_ne_top_of_mem_proxSetOn`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.sub_le`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.toReal_sub_le`,
  `PaperLib.VariationalAnalysis.mem_proxSetOn_piLp_iff`,
  `PaperLib.VariationalAnalysis.IsProxConvexAtOn.piLp_sum`,
  `PaperLib.VariationalAnalysis.IsProxConvexOn.piLp_sum`.

## References

- Felipe Lara, *On Strongly Quasiconvex Functions: Existence Results and Proximal Point
  Algorithms*, J. Optim. Theory Appl. 192 (2022), 891–911, doi:10.1007/s10957-021-01996-8.
- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1998, doi:10.1007/978-3-642-02431-3.
- Constantin Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002,
  doi:10.1142/5021.
* José de Brito, Felipe Lara, Tran Van Thang, *Splitting Proximal Point Algorithms for the Sum
  of Prox-Convex Functions*, arXiv:2601.06970 (2026) (source licensed under CC0 1.0).
-/

public section

open Bornology Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.VariationalAnalysis

/-! ### Extended-real strong quasiconvexity -/

section StronglyQuasiconvexEReal

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extended-real functional `h : E → EReal` is `γ`-strongly quasiconvex (`γ ≥ 0`) on `S`
if its restricted effective domain `{x ∈ S | h x ≠ ⊤}` is convex and for all `x, y ∈ S` with
`h x ≠ ⊤` and `h y ≠ ⊤` and all `t ∈ [0, 1]`,
`h (t • y + (1 - t) • x) ≤ max (h y) (h x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)`.
-/
def IsStronglyQuasiconvexERealOn (γ : ℝ) (h : E → EReal) (S : Set E) : Prop :=
  0 ≤ γ ∧ Convex ℝ {x ∈ S | h x ≠ ⊤} ∧
    ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → h x ≠ ⊤ → h y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      h (t • y + (1 - t) • x) ≤
        max (h y) (h x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn`. -/
theorem isStronglyQuasiconvexERealOn_def (γ : ℝ) (h : E → EReal) (S : Set E) :
    IsStronglyQuasiconvexERealOn γ h S =
      (0 ≤ γ ∧ Convex ℝ {x ∈ S | h x ≠ ⊤} ∧
        ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → h x ≠ ⊤ → h y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          h (t • y + (1 - t) • x) ≤
            max (h y) (h x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal)) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn`. -/
@[grind =]
theorem isStronglyQuasiconvexERealOn_iff {γ : ℝ} {h : E → EReal} {S : Set E} :
    IsStronglyQuasiconvexERealOn γ h S ↔
      0 ≤ γ ∧ Convex ℝ {x ∈ S | h x ≠ ⊤} ∧
        ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → h x ≠ ⊤ → h y ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          h (t • y + (1 - t) • x) ≤
            max (h y) (h x) - ((t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Antitonicity of `IsStronglyQuasiconvexERealOn` with respect to the modulus `0 ≤ γ₁ ≤ γ₂`. -/
theorem IsStronglyQuasiconvexERealOn.mono {γ₁ γ₂ : ℝ} {h : E → EReal} {S : Set E}
    (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) (hh : IsStronglyQuasiconvexERealOn γ₂ h S) :
    IsStronglyQuasiconvexERealOn γ₁ h S := by
  refine ⟨hγ₁, hh.2.1, fun x y hx hy hxt hyt t ht0 ht1 ↦ ?_⟩
  have hbound := hh.2.2 hx hy hxt hyt ht0 ht1
  have hquad : t * (1 - t) * (γ₁ / 2) * ‖x - y‖ ^ 2 ≤ t * (1 - t) * (γ₂ / 2) * ‖x - y‖ ^ 2 := by
    have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    have h2 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
    gcongr
  exact hbound.trans (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr hquad))

/-- Real-valued specialization of `IsStronglyQuasiconvexERealOn` on a set `S`. -/
theorem isStronglyQuasiconvexERealOn_coe_iff {γ : ℝ} {g : E → ℝ} {S : Set E} :
    IsStronglyQuasiconvexERealOn γ (fun x ↦ (g x : EReal)) S ↔
      0 ≤ γ ∧ Convex ℝ S ∧
        ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          g (t • y + (1 - t) • x) ≤
            max (g y) (g x) - t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 := by
  have hdom : {x : E | x ∈ S ∧ True} = S := by ext x; simp
  rw [isStronglyQuasiconvexERealOn_iff]
  simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, forall_true_left]
  rw [hdom]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₄_congr fun x y _ _ ↦ forall₃_congr fun t _ _ ↦ ?_
  rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_sub, EReal.coe_le_coe_iff]

end StronglyQuasiconvexEReal

section StronglyQuasiconvexERealNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `γ`-strongly quasiconvex real-valued function on `Set.univ` with positive modulus
`γ > 0` on a normed space satisfies `Convex.IsStronglyQuasiconvex`. -/
theorem IsStronglyQuasiconvexERealOn.to_isStronglyQuasiconvex {γ : ℝ} {g : E → ℝ}
    (hγ : 0 < γ) (hg : IsStronglyQuasiconvexERealOn γ (fun x ↦ (g x : EReal)) univ) :
    Convex.IsStronglyQuasiconvex g := by
  rw [Convex.isStronglyQuasiconvex_iff]
  intro x y hxy t ht0 ht1
  have hineq := (isStronglyQuasiconvexERealOn_coe_iff.mp hg).2.2 (mem_univ y) (mem_univ x)
    ht0.le ht1.le
  rw [norm_sub_rev y x] at hineq
  have hterm : 0 < t * (1 - t) * (γ / 2) * ‖x - y‖ ^ 2 := by
    have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  linarith

/-- Every `StrongConvexOn` real-valued function with nonnegative modulus `γ ≥ 0` is `γ`-strongly
quasiconvex in the extended-real sense. -/
theorem StrongConvexOn.isStronglyQuasiconvexERealOn {γ : ℝ} {g : E → ℝ} {S : Set E}
    (hγ : 0 ≤ γ) (hg : StrongConvexOn S γ g) :
    IsStronglyQuasiconvexERealOn γ (fun x ↦ (g x : EReal)) S := by
  refine isStronglyQuasiconvexERealOn_coe_iff.mpr ⟨hγ, hg.1, fun x y hx hy t ht0 ht1 ↦ ?_⟩
  have hsc := hg.2 hy hx ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hsc
  rw [norm_sub_rev y x] at hsc
  have hlin : t * g y + (1 - t) * g x ≤ max (g y) (g x) := by
    rcases le_total (g y) (g x) with hyx | hxy
    · calc t * g y + (1 - t) * g x
          ≤ t * g x + (1 - t) * g x := by gcongr
        _ = g x := by ring
        _ = max (g y) (g x) := (max_eq_right hyx).symm
    · calc t * g y + (1 - t) * g x
          ≤ t * g y + (1 - t) * g y := by gcongr
        _ = g y := by ring
        _ = max (g y) (g x) := (max_eq_left hxy).symm
  linarith

end StronglyQuasiconvexERealNormed

section StrongConvexityToQuasiconvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every extended-real `γ`-strongly convex functional `h + δ_S` (`γ ≥ 0`, with `h ≠ ⊥`)
induces `γ`-strong quasiconvexity of `h` on `S`. -/
theorem isStronglyQuasiconvexERealOn_of_isStronglyConvexWith {γ : ℝ} {h : H → EReal} {S : Set H}
    (hγ : 0 ≤ γ) (hbot : ∀ x, h x ≠ ⊥)
    (hsc : IsStronglyConvexWith γ (fun x ↦ h x + charIndicator S x)) :
    IsStronglyQuasiconvexERealOn γ h S := by
  set φ : H → EReal := fun x ↦ h x + charIndicator S x
  have hφ_bot : ∀ x, φ x ≠ ⊥ := fun x ↦ by
    by_cases hx : x ∈ S
    · simpa [φ, hx] using hbot x
    · simp only [φ, charIndicator_of_notMem hx]
      rw [EReal.add_top_of_ne_bot (hbot x)]
      exact top_ne_bot
  have hdom : {x : H | φ x ≠ ⊤} = {x ∈ S | h x ≠ ⊤} := by
    ext x
    by_cases hx : x ∈ S
    · simp [φ, hx]
    · simp [φ, hx, EReal.add_top_of_ne_bot (hbot x)]
  have hstrong : StrongConvexOn {x ∈ S | h x ≠ ⊤} γ (fun x ↦ (h x).toReal) := by
    have hs := (isStronglyConvexWith_iff_strongConvexOn hφ_bot).mp hsc
    rw [hdom] at hs
    refine ⟨hs.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb := hs.2 hx hy ha hb hab
    have hmem : a • x + b • y ∈ {x ∈ S | h x ≠ ⊤} := hs.1 hx hy ha hb hab
    simpa only [φ, charIndicator_of_mem hx.1, add_zero, charIndicator_of_mem hy.1,
      charIndicator_of_mem hmem.1] using hcomb
  refine ⟨hγ, hstrong.1, fun x y hx hy hxt hyt t ht0 ht1 ↦ ?_⟩
  have hm := StrongConvexOn.isStronglyQuasiconvexERealOn hγ hstrong
  have hineq := (isStronglyQuasiconvexERealOn_coe_iff.mp hm).2.2 ⟨hx, hxt⟩ ⟨hy, hyt⟩ ht0 ht1
  have hmid : t • y + (1 - t) • x ∈ {z ∈ S | h z ≠ ⊤} :=
    hstrong.1 ⟨hy, hyt⟩ ⟨hx, hxt⟩ ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  rw [← EReal.coe_toReal hmid.2 (hbot _), ← EReal.coe_toReal hyt (hbot _),
    ← EReal.coe_toReal hxt (hbot _), ← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  exact hineq

end StrongConvexityToQuasiconvex

/-! ### Two-supercoercivity, norm coercivity, and two-weak coercivity -/

section CoercivityHierarchy

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma eventually_cobounded_iff_exists_norm_gt {P : E → Prop} :
    (∀ᶠ x in cobounded E, P x) ↔ ∃ R : ℝ, ∀ x : E, R < ‖x‖ → P x := by
  simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using
    (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff

/-- An extended-real functional `h : E → EReal` is *`2`-supercoercive on `K`* if there exists
`c > 0` such that `((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ h x` for all `x ∈ K` outside a norm-bounded set.
-/
def IsTwoSupercoerciveOn (h : E → EReal) (K : Set E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in cobounded E, x ∈ K → ((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ h x

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsTwoSupercoerciveOn`. -/
theorem isTwoSupercoerciveOn_def (h : E → EReal) (K : Set E) :
    IsTwoSupercoerciveOn h K =
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ x in cobounded E, x ∈ K → ((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ h x) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsTwoSupercoerciveOn`. -/
@[grind =]
theorem isTwoSupercoerciveOn_iff {h : E → EReal} {K : Set E} :
    IsTwoSupercoerciveOn h K ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in cobounded E, x ∈ K → ((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ h x := by
  rfl

/-- Global `2`-supercoercivity of an extended-real functional `h : E → EReal`. -/
def IsTwoSupercoercive (h : E → EReal) : Prop :=
  IsTwoSupercoerciveOn h Set.univ

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsTwoSupercoercive`. -/
theorem isTwoSupercoercive_def (h : E → EReal) :
    IsTwoSupercoercive h = IsTwoSupercoerciveOn h Set.univ := by
  rfl

/-- Global `2`-supercoercivity agrees with `2`-supercoercivity on `Set.univ`. -/
@[grind =]
theorem isTwoSupercoercive_iff {h : E → EReal} :
    IsTwoSupercoercive h ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in cobounded E, ((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ h x := by
  simp [IsTwoSupercoercive, isTwoSupercoerciveOn_iff]

/-- An extended-real functional `h : E → EReal` is *`2`-weakly coercive on `K`* if for every
`ε > 0`, `((-(ε * ‖x‖ ^ 2) : ℝ) : EReal) ≤ h x` for all `x ∈ K` outside a norm-bounded set. -/
def IsTwoWeaklyCoerciveOn (h : E → EReal) (K : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in cobounded E, x ∈ K → ((-(ε * ‖x‖ ^ 2) : ℝ) : EReal) ≤ h x

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsTwoWeaklyCoerciveOn`. -/
theorem isTwoWeaklyCoerciveOn_def (h : E → EReal) (K : Set E) :
    IsTwoWeaklyCoerciveOn h K =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in cobounded E, x ∈ K → ((-(ε * ‖x‖ ^ 2) : ℝ) : EReal) ≤ h x) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsTwoWeaklyCoerciveOn`. -/
@[grind =]
theorem isTwoWeaklyCoerciveOn_iff {h : E → EReal} {K : Set E} :
    IsTwoWeaklyCoerciveOn h K ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in cobounded E, x ∈ K → ((-(ε * ‖x‖ ^ 2) : ℝ) : EReal) ≤ h x := by
  rfl

/-- Global `2`-weak coercivity of an extended-real functional `h : E → EReal`. -/
def IsTwoWeaklyCoercive (h : E → EReal) : Prop :=
  IsTwoWeaklyCoerciveOn h Set.univ

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsTwoWeaklyCoercive`. -/
theorem isTwoWeaklyCoercive_def (h : E → EReal) :
    IsTwoWeaklyCoercive h = IsTwoWeaklyCoerciveOn h Set.univ := by
  rfl

/-- Global `2`-weak coercivity agrees with `2`-weak coercivity on `Set.univ`. -/
@[grind =]
theorem isTwoWeaklyCoercive_iff {h : E → EReal} :
    IsTwoWeaklyCoercive h ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in cobounded E, ((-(ε * ‖x‖ ^ 2) : ℝ) : EReal) ≤ h x := by
  simp [IsTwoWeaklyCoercive, isTwoWeaklyCoerciveOn_iff]

/-- Radius characterization of `2`-supercoercivity on `K`. -/
theorem isTwoSupercoerciveOn_iff_exists_radius {h : E → EReal} {K : Set E} :
    IsTwoSupercoerciveOn h K ↔
      ∃ c > (0 : ℝ), ∃ R : ℝ, ∀ x ∈ K, R < ‖x‖ → ((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ h x := by
  simp only [isTwoSupercoerciveOn_iff, eventually_cobounded_iff_exists_norm_gt, gt_iff_lt]
  constructor
  · rintro ⟨c, hc, R, hR⟩
    exact ⟨c, hc, R, fun x hxK hxR ↦ hR x hxR hxK⟩
  · rintro ⟨c, hc, R, hR⟩
    exact ⟨c, hc, R, fun x hxR hxK ↦ hR x hxK hxR⟩

/-- Radius characterization of `2`-weak coercivity on `K`. -/
theorem isTwoWeaklyCoerciveOn_iff_forall_radius {h : E → EReal} {K : Set E} :
    IsTwoWeaklyCoerciveOn h K ↔
      ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ x ∈ K, R < ‖x‖ → ((-(ε * ‖x‖ ^ 2) : ℝ) : EReal) ≤ h x := by
  simp only [isTwoWeaklyCoerciveOn_iff, eventually_cobounded_iff_exists_norm_gt, gt_iff_lt]
  constructor
  · intro hh ε hε
    obtain ⟨R, hR⟩ := hh ε hε
    exact ⟨R, fun x hxK hxR ↦ hR x hxR hxK⟩
  · intro hh ε hε
    obtain ⟨R, hR⟩ := hh ε hε
    exact ⟨R, fun x hxR hxK ↦ hR x hxK hxR⟩

/-- Pointwise dominance preserves `2`-supercoercivity on `K`. -/
theorem IsTwoSupercoerciveOn.mono {h₁ h₂ : E → EReal} {K : Set E}
    (hh₁ : IsTwoSupercoerciveOn h₁ K) (hle : ∀ x ∈ K, h₁ x ≤ h₂ x) :
    IsTwoSupercoerciveOn h₂ K := by
  obtain ⟨c, hc, hev⟩ := hh₁
  refine ⟨c, hc, hev.mono fun x hx hxK ↦ (hx hxK).trans (hle x hxK)⟩

/-- Pointwise dominance preserves `2`-weak coercivity on `K`. -/
theorem IsTwoWeaklyCoerciveOn.mono {h₁ h₂ : E → EReal} {K : Set E}
    (hh₁ : IsTwoWeaklyCoerciveOn h₁ K) (hle : ∀ x ∈ K, h₁ x ≤ h₂ x) :
    IsTwoWeaklyCoerciveOn h₂ K := fun ε hε ↦
  (hh₁ ε hε).mono fun x hx hxK ↦ (hx hxK).trans (hle x hxK)

private lemma eventually_norm_pos_cobounded : ∀ᶠ x : E in cobounded E, 0 < ‖x‖ := by
  simpa only [dist_zero_right] using
    (Metric.tendsto_dist_right_cobounded_atTop (0 : E)).eventually_gt_atTop 0

private lemma coe_le_div_norm_sq_iff {a : ℝ} {y : EReal} {x : E} (hx : 0 < ‖x‖) :
    (a : EReal) ≤ y / ((‖x‖ ^ 2 : ℝ) : EReal) ↔ ((a * ‖x‖ ^ 2 : ℝ) : EReal) ≤ y := by
  rw [EReal.le_div_iff_mul_le (EReal.coe_pos.mpr (sq_pos_of_pos hx)) (EReal.coe_ne_top _),
    ← EReal.coe_mul]

/-- Equivalence between `2`-supercoercivity on `K` and strict positivity of the `liminf`
quadratically normalized quotient along `Bornology.cobounded E ⊓ 𝓟 K`. -/
theorem isTwoSupercoerciveOn_iff_liminf_pos {h : E → EReal} {K : Set E} :
    IsTwoSupercoerciveOn h K ↔
      0 < liminf (fun x ↦ h x / ((‖x‖ ^ 2 : ℝ) : EReal)) (cobounded E ⊓ 𝓟 K) := by
  refine ⟨fun ⟨c, hc, hev⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · refine lt_of_lt_of_le (EReal.coe_pos.mpr hc) (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
    have hevK : ∀ᶠ x in cobounded E ⊓ 𝓟 K, ((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ h x :=
      eventually_inf_principal.mpr hev
    filter_upwards [hevK, eventually_norm_pos_cobounded.filter_mono inf_le_left] with x hx hxnorm
    exact (coe_le_div_norm_sq_iff hxnorm).mpr hx
  · obtain ⟨c, hc0, hcL⟩ :
        ∃ c : ℝ, 0 < c ∧
          (c : EReal) < liminf (fun x ↦ h x / ((‖x‖ ^ 2 : ℝ) : EReal)) (cobounded E ⊓ 𝓟 K) := by
      cases hL : liminf (fun x ↦ h x / ((‖x‖ ^ 2 : ℝ) : EReal)) (cobounded E ⊓ 𝓟 K) with
      | bot => rw [hL] at hpos; exact absurd hpos (not_lt_of_ge bot_le)
      | coe r =>
        rw [hL, EReal.coe_pos] at hpos
        refine ⟨r / 2, half_pos hpos, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    refine ⟨c, hc0, ?_⟩
    have hev := Filter.eventually_lt_of_lt_liminf hcL (by isBoundedDefault)
    rw [eventually_inf_principal] at hev
    filter_upwards [hev, eventually_norm_pos_cobounded] with x hx hxnorm hxK
    exact (coe_le_div_norm_sq_iff hxnorm).mp (hx hxK).le

/-- Equivalence between `2`-weak coercivity on `K` and nonnegativity of the `liminf`
quadratically normalized quotient along `Bornology.cobounded E ⊓ 𝓟 K`. -/
theorem isTwoWeaklyCoerciveOn_iff_liminf_nonneg {h : E → EReal} {K : Set E} :
    IsTwoWeaklyCoerciveOn h K ↔
      0 ≤ liminf (fun x ↦ h x / ((‖x‖ ^ 2 : ℝ) : EReal)) (cobounded E ⊓ 𝓟 K) := by
  rw [Filter.le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)]
  refine ⟨fun hh y hy ↦ ?_, fun hh ε hε ↦ ?_⟩
  · obtain ⟨ε, hε, hyε⟩ : ∃ ε : ℝ, 0 < ε ∧ y < ((-ε : ℝ) : EReal) := by
      cases y with
      | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
      | coe r =>
        rw [EReal.coe_neg'] at hy
        exact ⟨(-r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact absurd hy (not_lt_of_ge le_top)
    rw [eventually_inf_principal]
    filter_upwards [hh ε hε, eventually_norm_pos_cobounded] with x hx hxnorm hxK
    have hle : ((-ε : ℝ) : EReal) ≤ h x / ((‖x‖ ^ 2 : ℝ) : EReal) :=
      (coe_le_div_norm_sq_iff hxnorm).mpr (by simpa only [neg_mul] using hx hxK)
    exact hyε.trans_le hle
  · have hlt : ((-ε : ℝ) : EReal) < 0 := EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hε)
    have hev := hh ((-ε : ℝ) : EReal) hlt
    rw [eventually_inf_principal] at hev
    filter_upwards [hev, eventually_norm_pos_cobounded] with x hx hxnorm hxK
    have hle := (coe_le_div_norm_sq_iff hxnorm).mp (hx hxK).le
    simpa only [neg_mul] using hle

/-- Every `2`-supercoercive functional on `K` is norm-coercive on `K`. -/
theorem IsTwoSupercoerciveOn.isNormCoerciveOn {h : E → EReal} {K : Set E}
    (hh : IsTwoSupercoerciveOn h K) : TauCeti.IsNormCoerciveOn h K := by
  rw [TauCeti.isNormCoerciveOn_iff]
  obtain ⟨c, hc, R, hR⟩ := isTwoSupercoerciveOn_iff_exists_radius.mp hh
  intro t
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max R (Real.sqrt (max t 0 / c)), fun x ⟨hxK, hxt⟩ ↦ ?_⟩
  rcases le_or_gt ‖x‖ R with hxR | hxR
  · exact hxR.trans (le_max_left _ _)
  · have hcx : ((c * ‖x‖ ^ 2 : ℝ) : EReal) ≤ (t : EReal) := (hR x hxK hxR).trans hxt
    have hsq : c * ‖x‖ ^ 2 ≤ t := EReal.coe_le_coe_iff.mp hcx
    have hle : ‖x‖ ^ 2 ≤ max t 0 / c := (le_div_iff₀ hc).mpr (by
      linarith [le_max_left t 0, mul_comm c (‖x‖ ^ 2)])
    exact (Real.le_sqrt_of_sq_le hle).trans (le_max_right _ _)

/-- Every globally `2`-supercoercive functional is globally norm-coercive. -/
theorem IsTwoSupercoercive.isNormCoercive {h : E → EReal} (hh : IsTwoSupercoercive h) :
    TauCeti.IsNormCoercive h :=
  TauCeti.isNormCoerciveOn_univ.mp hh.isNormCoerciveOn

/-- Every norm-coercive functional on `K` is `2`-weakly coercive on `K`. -/
theorem isTwoWeaklyCoerciveOn_of_isNormCoerciveOn {h : E → EReal} {K : Set E}
    (hh : TauCeti.IsNormCoerciveOn h K) : IsTwoWeaklyCoerciveOn h K := by
  rw [TauCeti.isNormCoerciveOn_iff] at hh
  refine isTwoWeaklyCoerciveOn_iff_forall_radius.mpr fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hh 0)
  refine ⟨R, fun x hxK hxR ↦ ?_⟩
  have hpos : (0 : EReal) < h x := by
    by_contra hle
    exact absurd (hR x ⟨hxK, not_lt.mp hle⟩) (not_le_of_gt hxR)
  have hneg : ((-(ε * ‖x‖ ^ 2) : ℝ) : EReal) ≤ 0 := by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖x‖]
  exact hneg.trans hpos.le

/-- Every globally norm-coercive functional is globally `2`-weakly coercive. -/
theorem isTwoWeaklyCoercive_of_isNormCoercive {h : E → EReal} (hh : TauCeti.IsNormCoercive h) :
    IsTwoWeaklyCoercive h :=
  isTwoWeaklyCoerciveOn_of_isNormCoerciveOn (TauCeti.isNormCoerciveOn_univ.mpr hh)

/-- Concrete witness on `ℝ`: `x ↦ |x|` is norm-coercive without being `2`-supercoercive. -/
theorem abs_isNormCoercive_and_not_isTwoSupercoercive :
    TauCeti.IsNormCoercive (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ∧
      ¬ IsTwoSupercoercive (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
  refine ⟨TauCeti.isNormCoercive_of_rpow_norm_le (p := 1) (β := 0) zero_lt_one le_rfl
    fun x ↦ by simp, fun hsc ↦ ?_⟩
  obtain ⟨c, hc, R, hR⟩ := isTwoSupercoerciveOn_iff_exists_radius.mp hsc
  set x : ℝ := max (R + 1) (2 / c)
  have hxR : R < ‖x‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) (le_max_right _ _))]
    linarith [le_max_left (R + 1) (2 / c)]
  have hbound : c * x ^ 2 ≤ x := by
    have hxnonneg : 0 ≤ x := le_trans (by positivity) (le_max_right _ _)
    have := hR x (mem_univ x) hxR
    rw [Real.norm_eq_abs, abs_of_nonneg hxnonneg, EReal.coe_le_coe_iff] at this
    exact this
  have h2 : 2 / c ≤ x := le_max_right _ _
  have hcx : 2 ≤ c * x := mul_comm x c ▸ (div_le_iff₀ hc).mp h2
  have hx_pos : 0 < x := by positivity
  nlinarith

/-- Concrete witness on `ℝ`: `x ↦ x` is `2`-weakly coercive without being norm-coercive. -/
theorem id_isTwoWeaklyCoercive_and_not_isNormCoercive :
    IsTwoWeaklyCoercive (fun x : ℝ ↦ (x : EReal)) ∧
      ¬ TauCeti.IsNormCoercive (fun x : ℝ ↦ (x : EReal)) := by
  refine ⟨isTwoWeaklyCoerciveOn_iff_forall_radius.mpr fun ε hε ↦ ⟨1 / ε, fun x _ hxR ↦ ?_⟩, ?_⟩
  · rw [Real.norm_eq_abs] at hxR
    have hmul : 1 < ε * |x| := (div_lt_iff₀' hε).mp hxR
    rw [EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs]
    rcases le_or_gt 0 x with hx0 | hx0
    · nlinarith [mul_nonneg hε.le (sq_nonneg x)]
    · have habs : |x| = -x := abs_of_neg hx0
      nlinarith [mul_le_mul_of_nonneg_right hmul.le (by positivity : 0 ≤ |x|), sq_abs x]
  · intro hnc
    rw [TauCeti.isNormCoercive_iff] at hnc
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hnc 0)
    set x : ℝ := -max 1 (C + 1)
    have hx0 : ((x : ℝ) : EReal) ≤ (0 : ℝ) := EReal.coe_le_coe_iff.mpr (by
      dsimp [x]; linarith [le_max_left (1 : ℝ) (C + 1)])
    have hnorm := hC x hx0
    rw [Real.norm_eq_abs] at hnorm
    have h1 : C + 1 ≤ |x| := by
      dsimp [x]; rw [abs_neg, abs_of_nonneg (by positivity)]; exact le_max_right _ _
    linarith

/-- On any nontrivial real normed space `E`, `(‖·‖ : E → EReal)` is norm-coercive without being
`2`-supercoercive, while `0` is `2`-weakly coercive without being norm-coercive. -/
theorem exists_nontrivial_coercivity_strict_hierarchy (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    (TauCeti.IsNormCoercive (fun x : F ↦ (‖x‖ : EReal)) ∧
      ¬ IsTwoSupercoercive (fun x : F ↦ (‖x‖ : EReal))) ∧
      (IsTwoWeaklyCoercive (fun _ : F ↦ (0 : EReal)) ∧
        ¬ TauCeti.IsNormCoercive (fun _ : F ↦ (0 : EReal))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨⟨TauCeti.isNormCoercive_of_rpow_norm_le (p := 1) (β := 0) zero_lt_one le_rfl
    fun x ↦ by simp, fun hsc ↦ ?_⟩, ⟨?_, fun hnc ↦ ?_⟩⟩
  · obtain ⟨c, hc, R, hR⟩ := isTwoSupercoerciveOn_iff_exists_radius.mp hsc
    set t : ℝ := max ((R + 1) / ‖v‖) (max (1 / ‖v‖) (2 / (c * ‖v‖)))
    have ht_nonneg : 0 ≤ t := le_trans (by positivity) (le_max_right _ _)
    set x : F := t • v
    have hx_norm : ‖x‖ = t * ‖v‖ := by simp [x, norm_smul, Real.norm_of_nonneg ht_nonneg]
    have hxR : R < ‖x‖ := by
      rw [hx_norm]
      have : (R + 1) / ‖v‖ ≤ t := le_max_left _ _
      linarith [(div_le_iff₀ hv_pos).mp this]
    have hx1 : 1 ≤ ‖x‖ := by
      rw [hx_norm]
      have : 1 / ‖v‖ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
      exact (div_le_iff₀ hv_pos).mp this
    have hcx : 2 ≤ c * ‖x‖ := by
      rw [hx_norm]
      have h2 : 2 / (c * ‖v‖) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      have := (div_le_iff₀ (mul_pos hc hv_pos)).mp h2
      linarith
    have hle := EReal.coe_le_coe_iff.mp (hR x (mem_univ x) hxR)
    nlinarith
  · refine isTwoWeaklyCoerciveOn_iff_forall_radius.mpr fun ε hε ↦ ⟨0, fun x _ _ ↦ ?_⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖x‖]
  · rw [TauCeti.isNormCoercive_iff] at hnc
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hnc 0)
    set t : ℝ := max 0 ((C + 1) / ‖v‖)
    have hnorm := hC (t • v) (show (0 : EReal) ≤ ((0 : ℝ) : EReal) from le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)] at hnorm
    have := (div_le_iff₀ hv_pos).mp (le_max_right 0 ((C + 1) / ‖v‖))
    linarith

end CoercivityHierarchy

/-! ### Constrained resolvent sets and prox-convex functionals -/

section ProxConvexDef

/-- The constrained Moreau–Yosida resolvent set
`Prox_{β h}(K, z) := J_β (h + δ_K)(z) = argmin_{y ∈ K} {h y + ‖y - z‖² / (2 * β)}`. -/
noncomputable def proxSetOn {H : Type*} [PseudoEMetricSpace H]
    (h : H → EReal) (K : Set H) (β : ℝ≥0) (z : H) : Set H :=
  TauCeti.moreauYosidaResolvent (fun y ↦ h y + charIndicator K y) β z

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.proxSetOn`. -/
theorem proxSetOn_def {H : Type*} [PseudoEMetricSpace H]
    (h : H → EReal) (K : Set H) (β : ℝ≥0) (z : H) :
    proxSetOn h K β z = TauCeti.moreauYosidaResolvent (fun y ↦ h y + charIndicator K y) β z := by
  rfl

/-- Membership characterization for `PaperLib.VariationalAnalysis.proxSetOn`. -/
@[simp, grind =]
theorem mem_proxSetOn_iff {H : Type*} [PseudoEMetricSpace H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} {z xbar : H} :
    xbar ∈ proxSetOn h K β z ↔
      xbar ∈ TauCeti.moreauYosidaResolvent (fun y ↦ h y + charIndicator K y) β z := by
  rfl

/-- Minimality characterization of `PaperLib.VariationalAnalysis.proxSetOn` over a pseudometric
space when `β > 0`. -/
theorem mem_proxSetOn_iff_isMinOn {H : Type*} [PseudoMetricSpace H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} (hβ : 0 < β) {z xbar : H} :
    xbar ∈ proxSetOn h K β z ↔
      IsMinOn (fun y ↦ h y + charIndicator K y + ((dist z y ^ 2 / (2 * β) : ℝ) : EReal))
        univ xbar := by
  simp only [proxSetOn_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ]

/-- When `h` is proper (`∀ y, h y ≠ ⊥`), `β > 0`, and `K ∩ dom h` is nonempty, every element of
`proxSetOn h K β z` belongs to `K`. -/
theorem mem_of_mem_proxSetOn {H : Type*} [PseudoMetricSpace H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} (hβ : 0 < β) {z xbar : H}
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    (hxbar : xbar ∈ proxSetOn h K β z) : xbar ∈ K := by
  by_contra hnot
  obtain ⟨y₀, hy₀K, hy₀t⟩ := hdom
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hβ hxbar y₀
  have hxbar_top : h xbar + charIndicator K xbar = ⊤ := by
    rw [charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot xbar)]
  rw [hxbar_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), charIndicator_of_mem hy₀K,
    add_zero, top_le_iff] at hmin
  exact EReal.add_ne_top hy₀t (EReal.coe_ne_top _) hmin

/-- When `K ∩ dom h` is nonempty (`β > 0`), any element `xbar ∈ proxSetOn h K β z` satisfies
`h xbar ≠ ⊤`. -/
theorem apply_ne_top_of_mem_proxSetOn {H : Type*} [PseudoMetricSpace H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} {z xbar : H} (hβ : 0 < β)
    (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤) (hxbar : xbar ∈ proxSetOn h K β z) : h xbar ≠ ⊤ := by
  obtain ⟨y₀, hy₀K, hy₀t⟩ := hdom
  intro htop
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hβ hxbar y₀
  have h1 : h xbar + charIndicator K xbar = ⊤ := by
    rw [htop]
    by_cases hxK : xbar ∈ K
    · simp [charIndicator_of_mem hxK]
    · simp [charIndicator_of_notMem hxK]
  rw [h1, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), charIndicator_of_mem hy₀K,
    add_zero, top_le_iff] at hmin
  exact EReal.add_ne_top hy₀t (EReal.coe_ne_top _) hmin

/-- Minimality inequality in real penalty form for `xbar ∈ proxSetOn h K β z`. -/
theorem apply_add_le_apply_add_of_mem_proxSetOn {H : Type*} [PseudoMetricSpace H]
    {h : H → EReal} {K : Set H} {β : ℝ≥0} {z xbar : H} (hβ : 0 < β)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    (hxbar : xbar ∈ proxSetOn h K β z) {y : H} (hy : y ∈ K) :
    h xbar + ((dist z xbar ^ 2 / (2 * β) : ℝ) : EReal) ≤
      h y + ((dist z y ^ 2 / (2 * β) : ℝ) : EReal) := by
  have hxK := mem_of_mem_proxSetOn hβ hbot hdom hxbar
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hβ hxbar y
  simpa only [charIndicator_of_mem hxK, charIndicator_of_mem hy, add_zero] using hmin

section InnerProxConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An extended-real functional `h : H → EReal` satisfies the *prox-convexity inequality with
modulus `α > 0` at step size `β > 0` on `K` across anchor set `S`* if for every `z ∈ S`,
`proxSetOn h K β z` is nonempty and every `xbar ∈ proxSetOn h K β z` obeys
`h xbar ≤ h x + ((α / β * ⟪xbar - z, x - xbar⟫_ℝ : ℝ) : EReal)` for all `x ∈ K`. -/
def IsProxConvexAtOn (α : ℝ) (β : ℝ≥0) (h : H → EReal) (K S : Set H) : Prop :=
  0 < α ∧ 0 < β ∧
    ∀ ⦃z : H⦄, z ∈ S → (proxSetOn h K β z).Nonempty ∧
      ∀ ⦃xbar : H⦄, xbar ∈ proxSetOn h K β z → ∀ ⦃x : H⦄, x ∈ K →
        h xbar ≤ h x + (((α / β) * ⟪xbar - z, x - xbar⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsProxConvexAtOn`. -/
theorem isProxConvexAtOn_def (α : ℝ) (β : ℝ≥0) (h : H → EReal) (K S : Set H) :
    IsProxConvexAtOn α β h K S =
      (0 < α ∧ 0 < β ∧
        ∀ ⦃z : H⦄, z ∈ S → (proxSetOn h K β z).Nonempty ∧
          ∀ ⦃xbar : H⦄, xbar ∈ proxSetOn h K β z → ∀ ⦃x : H⦄, x ∈ K →
            h xbar ≤ h x + (((α / β) * ⟪xbar - z, x - xbar⟫_ℝ : ℝ) : EReal)) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsProxConvexAtOn`. -/
@[grind =]
theorem isProxConvexAtOn_iff {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H} :
    IsProxConvexAtOn α β h K S ↔
      0 < α ∧ 0 < β ∧
        ∀ ⦃z : H⦄, z ∈ S → (proxSetOn h K β z).Nonempty ∧
          ∀ ⦃xbar : H⦄, xbar ∈ proxSetOn h K β z → ∀ ⦃x : H⦄, x ∈ K →
            h xbar ≤ h x + (((α / β) * ⟪xbar - z, x - xbar⟫_ℝ : ℝ) : EReal) := by
  rfl

/-- An extended-real functional `h : H → EReal` is *prox-convex on `K` at step size `β`* if `K`
is closed, `h` is proper with `K ∩ dom h` nonempty, and `IsProxConvexAtOn α β h K K` holds for some
modulus `α > 0`. -/
def IsProxConvexOn (β : ℝ≥0) (h : H → EReal) (K : Set H) : Prop :=
  IsClosed K ∧ (∀ y, h y ≠ ⊥) ∧ (∃ y₀ ∈ K, h y₀ ≠ ⊤) ∧ ∃ α > 0, IsProxConvexAtOn α β h K K

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsProxConvexOn`. -/
theorem isProxConvexOn_def (β : ℝ≥0) (h : H → EReal) (K : Set H) :
    IsProxConvexOn β h K =
      (IsClosed K ∧ (∀ y, h y ≠ ⊥) ∧ (∃ y₀ ∈ K, h y₀ ≠ ⊤) ∧
        ∃ α > 0, IsProxConvexAtOn α β h K K) := by
  rfl

/-- Logical characterization of `PaperLib.VariationalAnalysis.IsProxConvexOn`. -/
@[grind =]
theorem isProxConvexOn_iff {β : ℝ≥0} {h : H → EReal} {K : Set H} :
    IsProxConvexOn β h K ↔
      IsClosed K ∧ (∀ y, h y ≠ ⊥) ∧ (∃ y₀ ∈ K, h y₀ ≠ ⊤) ∧ ∃ α > 0, IsProxConvexAtOn α β h K K := by
  rfl

/-- Restricting the anchor set preserves `IsProxConvexAtOn`. -/
theorem IsProxConvexAtOn.mono_evalSet {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S₁ S₂ : Set H}
    (hh : IsProxConvexAtOn α β h K S₂) (hS : S₁ ⊆ S₂) : IsProxConvexAtOn α β h K S₁ :=
  ⟨hh.1, hh.2.1, fun _ hz ↦ hh.2.2 (hS hz)⟩

/-- Positivity of the modulus `α > 0` in `IsProxConvexAtOn`. -/
theorem IsProxConvexAtOn.alpha_pos {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) : 0 < α :=
  hh.1

/-- Positivity of the proximal parameter `β > 0` in `IsProxConvexAtOn`. -/
theorem IsProxConvexAtOn.beta_pos {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) : 0 < β :=
  hh.2.1

/-- Subtracted extended-real prox-convexity inequality. -/
theorem IsProxConvexAtOn.sub_le {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z xbar x : H} (hz : z ∈ S) (hxbar : xbar ∈ proxSetOn h K β z) (hx : x ∈ K) :
    h xbar - h x ≤ (((α / β) * ⟪xbar - z, x - xbar⟫_ℝ : ℝ) : EReal) := by
  have hxbar_top := apply_ne_top_of_mem_proxSetOn hh.2.1 hdom hxbar
  have hineq := (hh.2.2 hz).2 hxbar hx
  rcases eq_or_ne (h x) ⊤ with hxt | hxt
  · simp [hxt]
  · rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxt (hbot x)] at hineq ⊢
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- Real-valued form of the prox-convexity inequality whenever `h x ≠ ⊤`. -/
theorem IsProxConvexAtOn.toReal_sub_le {α : ℝ} {β : ℝ≥0} {h : H → EReal} {K S : Set H}
    (hh : IsProxConvexAtOn α β h K S) (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ y₀ ∈ K, h y₀ ≠ ⊤)
    {z xbar x : H} (hz : z ∈ S) (hxbar : xbar ∈ proxSetOn h K β z) (hx : x ∈ K)
    (hxt : h x ≠ ⊤) :
    (h xbar).toReal - (h x).toReal ≤ (α / β) * ⟪xbar - z, x - xbar⟫_ℝ := by
  have hxbar_top := apply_ne_top_of_mem_proxSetOn hh.2.1 hdom hxbar
  have hsub := hh.sub_le hbot hdom hz hxbar hx
  rw [← EReal.coe_toReal hxbar_top (hbot xbar), ← EReal.coe_toReal hxt (hbot x), ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hsub
  exact hsub

end InnerProxConvex

end ProxConvexDef

/-! ### Separable sums of prox-convex functionals on `PiLp 2` -/

section SeparableProduct

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_cons_self a s),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)⟩

private lemma sum_ereal_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊤) : (∑ i ∈ s, f i) ≠ ⊤ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_top (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma sum_ereal_add_coe {ι : Type*} (s : Finset ι) (f : ι → EReal) (g : ι → ℝ) :
    (∑ i ∈ s, (f i + (g i : EReal))) = (∑ i ∈ s, f i) + ((∑ i ∈ s, g i : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [Finset.sum_cons, ih, EReal.coe_add]
    ac_rfl

private lemma sum_ereal_le_sum_ereal {ι : Type*} (s : Finset ι) {f g : ι → EReal}
    (hle : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [Finset.sum_cons]
    exact add_le_add (hle a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hle i (Finset.mem_cons_of_mem hi))

private lemma sum_ereal_add_le_add {ι : Type*} {s : Finset ι}
    {f g : ι → EReal} {c : ι → ℝ} (hle : ∀ i ∈ s, f i ≤ g i + (c i : EReal)) :
    (∑ i ∈ s, f i) ≤ (∑ i ∈ s, g i) + ((∑ i ∈ s, c i : ℝ) : EReal) := by
  rw [← sum_ereal_add_coe]
  exact sum_ereal_le_sum_ereal s hle

/-- Coordinatewise characterization of `proxSetOn` for a separable sum on `PiLp 2 E`. -/
theorem mem_proxSetOn_piLp_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    {h : ∀ i, E i → EReal} {C : ∀ i, Set (E i)}
    (hbot : ∀ i y, h i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ C i, h i y₀ ≠ ⊤)
    {β : ℝ≥0} (hβ : 0 < β) {z xbar : PiLp 2 E} :
    xbar ∈ proxSetOn (fun x ↦ ∑ i, h i (x i)) (WithLp.ofLp ⁻¹' Set.univ.pi C) β z ↔
      ∀ i, xbar i ∈ proxSetOn (h i) (C i) β (z i) := by
  classical
  set K : Set (PiLp 2 E) := WithLp.ofLp ⁻¹' Set.univ.pi C
  have hKbot : ∀ x : PiLp 2 E, (∑ i, h i (x i)) ≠ ⊥ := fun x ↦
    sum_ereal_ne_bot Finset.univ _ fun i _ ↦ hbot i (x i)
  obtain ⟨y₀, hy₀⟩ := Classical.axiomOfChoice hdom
  set y0 : PiLp 2 E := WithLp.toLp 2 (fun i ↦ y₀ i)
  have hy0K : y0 ∈ K := fun i _ ↦ (hy₀ i).1
  have hy0_top : (∑ i : ι, h i (y0 i)) ≠ ⊤ :=
    sum_ereal_ne_top Finset.univ _ fun i _ ↦ (hy₀ i).2
  have hKdom : ∃ y ∈ K, (∑ i, h i (y i)) ≠ ⊤ := ⟨y0, hy0K, hy0_top⟩
  have hdist : ∀ y : PiLp 2 E,
      dist z y ^ 2 / (2 * (β : ℝ)) = ∑ i : ι, dist (z i) (y i) ^ 2 / (2 * β) := fun y ↦ by
    simp only [dist_eq_norm, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    rw [Finset.sum_div]
  constructor
  · intro hxbar i
    have hxbarK : xbar ∈ K := mem_of_mem_proxSetOn hβ hKbot hKdom hxbar
    have hxbar_top : (∑ j : ι, h j (xbar j)) ≠ ⊤ :=
      apply_ne_top_of_mem_proxSetOn (K := K) hβ hKdom hxbar
    have hi_top : h i (xbar i) ≠ ⊤ := fun htop ↦ by
      have hrest : (∑ j ∈ Finset.univ.erase i, h j (xbar j)) ≠ ⊥ :=
        sum_ereal_ne_bot _ _ fun j _ ↦ hbot j (xbar j)
      have hsum := Finset.add_sum_erase Finset.univ (fun j ↦ h j (xbar j)) (Finset.mem_univ i)
      rw [htop, EReal.top_add_of_ne_bot hrest] at hsum
      exact hxbar_top hsum.symm
    have hxiK : xbar i ∈ C i := hxbarK i (mem_univ i)
    rw [mem_proxSetOn_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro w
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ]
    by_cases hwC : w ∈ C i
    · rw [charIndicator_of_mem hxiK, charIndicator_of_mem hwC, add_zero, add_zero]
      by_cases hwt : h i w = ⊤
      · rw [hwt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      · set y : PiLp 2 E := WithLp.toLp 2 (Function.update xbar.ofLp i w)
        have hyK : y ∈ K := fun j _ ↦ by
          by_cases hji : j = i
          · subst hji; simpa [y] using hwC
          · simpa [y, Function.update_of_ne hji] using hxbarK j (mem_univ j)
        have hmin := apply_add_le_apply_add_of_mem_proxSetOn hβ hKbot hKdom hxbar hyK
        rw [hdist xbar, hdist y, ← sum_ereal_add_coe, ← sum_ereal_add_coe] at hmin
        have hsplit (u : PiLp 2 E) :
            ∑ j : ι, (h j (u j) + ((dist (z j) (u j) ^ 2 / (2 * β) : ℝ) : EReal)) =
              (h i (u i) + ((dist (z i) (u i) ^ 2 / (2 * β) : ℝ) : EReal)) +
                ∑ j ∈ Finset.univ.erase i,
                  (h j (u j) + ((dist (z j) (u j) ^ 2 / (2 * β) : ℝ) : EReal)) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
        rw [hsplit xbar, hsplit y] at hmin
        have hrest_eq :
            ∑ j ∈ Finset.univ.erase i,
              (h j (y j) + ((dist (z j) (y j) ^ 2 / (2 * β) : ℝ) : EReal)) =
            ∑ j ∈ Finset.univ.erase i,
              (h j (xbar j) + ((dist (z j) (xbar j) ^ 2 / (2 * β) : ℝ) : EReal)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [y, Function.update_of_ne hji]
        have hrest_bot :
            (∑ j ∈ Finset.univ.erase i,
              (h j (xbar j) + ((dist (z j) (xbar j) ^ 2 / (2 * β) : ℝ) : EReal))) ≠ ⊥ :=
          sum_ereal_ne_bot _ _ fun j _ ↦
            EReal.add_ne_bot_iff.mpr ⟨hbot j (xbar j), EReal.coe_ne_bot _⟩
        have hrest_top :
            (∑ j ∈ Finset.univ.erase i,
              (h j (xbar j) + ((dist (z j) (xbar j) ^ 2 / (2 * β) : ℝ) : EReal))) ≠ ⊤ := by
          intro htop
          have hsum_top :
              (∑ j : ι, (h j (xbar j) + ((dist (z j) (xbar j) ^ 2 / (2 * β) : ℝ) : EReal))) =
                ⊤ := by
            rw [hsplit xbar, htop, EReal.add_top_of_ne_bot]
            exact EReal.add_ne_bot_iff.mpr ⟨hbot i (xbar i), EReal.coe_ne_bot _⟩
          rw [sum_ereal_add_coe] at hsum_top
          exact absurd hsum_top (EReal.add_ne_top hxbar_top (EReal.coe_ne_top _))
        rw [hrest_eq] at hmin
        have hyi : y.ofLp i = w := by simp [y]
        rw [hyi] at hmin
        have hxbar_d_bot :
            (h i (xbar i) + ((dist (z i) (xbar i) ^ 2 / (2 * β) : ℝ) : EReal)) ≠ ⊥ :=
          EReal.add_ne_bot_iff.mpr ⟨hbot i (xbar i), EReal.coe_ne_bot _⟩
        have hw_d_bot : (h i w + ((dist (z i) w ^ 2 / (2 * β) : ℝ) : EReal)) ≠ ⊥ :=
          EReal.add_ne_bot_iff.mpr ⟨hbot i w, EReal.coe_ne_bot _⟩
        have hxbar_d_top :
            (h i (xbar i) + ((dist (z i) (xbar i) ^ 2 / (2 * β) : ℝ) : EReal)) ≠ ⊤ :=
          EReal.add_ne_top hi_top (EReal.coe_ne_top _)
        have hw_d_top : (h i w + ((dist (z i) w ^ 2 / (2 * β) : ℝ) : EReal)) ≠ ⊤ :=
          EReal.add_ne_top hwt (EReal.coe_ne_top _)
        rw [← EReal.coe_toReal hxbar_d_top hxbar_d_bot, ← EReal.coe_toReal hw_d_top hw_d_bot,
          ← EReal.coe_toReal hrest_top hrest_bot, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hmin
        rw [← EReal.coe_toReal hxbar_d_top hxbar_d_bot, ← EReal.coe_toReal hw_d_top hw_d_bot,
          EReal.coe_le_coe_iff]
        linarith
    · rw [charIndicator_of_notMem hwC, EReal.add_top_of_ne_bot (hbot i w),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · intro hcoord
    rw [mem_proxSetOn_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro y
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hβ]
    have hxbarK : xbar ∈ K := fun i _ ↦ mem_of_mem_proxSetOn hβ (hbot i) (hdom i) (hcoord i)
    by_cases hyK : y ∈ K
    · rw [charIndicator_of_mem hxbarK, charIndicator_of_mem hyK, add_zero, add_zero,
        hdist xbar, hdist y, ← sum_ereal_add_coe, ← sum_ereal_add_coe]
      refine sum_ereal_le_sum_ereal Finset.univ fun i _ ↦ ?_
      exact apply_add_le_apply_add_of_mem_proxSetOn hβ (hbot i) (hdom i) (hcoord i)
        (hyK i (mem_univ i))
    · have hy_top : (∑ i, h i (y i)) + charIndicator K y = ⊤ := by
        rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (hKbot y)]
      rw [hy_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- **Separable product theorem for prox-convexity**: on an `ℓ²` product `PiLp 2 E`, if every
component `h i` satisfies `IsProxConvexAtOn α β (h i) (C i) (S i)` with a **common** modulus
`α > 0` (at parameter `β > 0`), then `x ↦ ∑ i, h i (x i)` satisfies `IsProxConvexAtOn α β`
on `∏ i, C i` across `∏ i, S i`. -/
theorem IsProxConvexAtOn.piLp_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {α : ℝ} {β : ℝ≥0} {h : ∀ i, E i → EReal} {C S : ∀ i, Set (E i)}
    (hα : 0 < α) (hβ : 0 < β) (hbot : ∀ i y, h i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ C i, h i y₀ ≠ ⊤)
    (hh : ∀ i, IsProxConvexAtOn α β (h i) (C i) (S i)) :
    IsProxConvexAtOn α β (fun x : PiLp 2 E ↦ ∑ i, h i (x i))
      (WithLp.ofLp ⁻¹' Set.univ.pi C) (WithLp.ofLp ⁻¹' Set.univ.pi S) := by
  classical
  refine ⟨hα, hβ, fun z hz ↦ ?_⟩
  have hcomp_ne : ∀ i : ι, ∃ p : E i, p ∈ proxSetOn (h i) (C i) β (z i) :=
    fun i ↦ ((hh i).2.2 (hz i (mem_univ i))).1
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice hcomp_ne
  have hne : (proxSetOn (fun x : PiLp 2 E ↦ ∑ i, h i (x i))
      (WithLp.ofLp ⁻¹' Set.univ.pi C) β z).Nonempty := by
    refine ⟨WithLp.toLp 2 p, (mem_proxSetOn_piLp_iff hbot hdom hβ).mpr fun i ↦ hp i⟩
  refine ⟨hne, fun xbar hxbar x hx ↦ ?_⟩
  have hcoord := (mem_proxSetOn_piLp_iff hbot hdom hβ).mp hxbar
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine sum_ereal_add_le_add fun i _ ↦ ?_
  simpa only [PiLp.sub_apply] using ((hh i).2.2 (hz i (mem_univ i))).2 (hcoord i)
    (hx i (mem_univ i))

/-- Separable product theorem for `IsProxConvexOn` on closed sets `C i` with a common modulus
`α > 0`. -/
theorem IsProxConvexOn.piLp_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {α : ℝ} {β : ℝ≥0} {h : ∀ i, E i → EReal} {C : ∀ i, Set (E i)}
    (hα : 0 < α) (hβ : 0 < β) (hclosed : ∀ i, IsClosed (C i))
    (hbot : ∀ i y, h i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ C i, h i y₀ ≠ ⊤)
    (hh : ∀ i, IsProxConvexAtOn α β (h i) (C i) (C i)) :
    IsProxConvexOn β (fun x : PiLp 2 E ↦ ∑ i, h i (x i)) (WithLp.ofLp ⁻¹' Set.univ.pi C) := by
  obtain ⟨y₀, hy₀⟩ := Classical.axiomOfChoice hdom
  have hpi_closed : IsClosed (WithLp.ofLp ⁻¹' Set.univ.pi C : Set (PiLp 2 E)) :=
    (isClosed_set_pi fun i _ ↦ hclosed i).preimage (PiLp.continuous_ofLp 2 E)
  have hpi_bot : ∀ y : PiLp 2 E, (∑ i, h i (y i)) ≠ ⊥ := fun y ↦
    sum_ereal_ne_bot Finset.univ _ fun i _ ↦ hbot i (y i)
  have hpi_dom : ∃ y₀ : PiLp 2 E, y₀ ∈ (WithLp.ofLp ⁻¹' Set.univ.pi C) ∧
      (∑ i, h i (y₀ i)) ≠ ⊤ :=
    ⟨WithLp.toLp 2 y₀, fun i _ ↦ (hy₀ i).1, sum_ereal_ne_top Finset.univ _ fun i _ ↦ (hy₀ i).2⟩
  exact ⟨hpi_closed, hpi_bot, hpi_dom, α, hα, IsProxConvexAtOn.piLp_sum hα hβ hbot hdom hh⟩

end SeparableProduct

end PaperLib.VariationalAnalysis
