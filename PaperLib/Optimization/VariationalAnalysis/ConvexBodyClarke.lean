/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv

/-!
# Domain-Restricted Clarke Generalized Gradients on Convex Bodies

Domain-restricted Clarke generalized directional derivatives and generalized gradients on subsets
$S \subseteq E$ of real seminormed spaces (Yong and Zhou, *Stochastic Controls: Hamiltonian Systems
and HJB Equations*, Chapter 3, Section 2.2), proved under standard Lean axioms:

1. **Domain-restricted Clarke primitives**: `VariationalAnalysis.clarkeOnFilter`,
   `VariationalAnalysis.clarkeDirDerivOn`, and `VariationalAnalysis.clarkeSubdiffOn`, restricting
   difference quotients $(f(y + h v) - f(y)) / h$ to admissible pairs $(y, h)$ with $y \in S$,
   $h > 0$, and $y + h v \in S$.
2. **Interior agreement, convex-body nondegeneracy, and reflection symmetry**: exact agreement with
   unconstrained `VariationalAnalysis.clarkeDirDeriv` and `VariationalAnalysis.clarkeSubdiff` when
   $S \in \mathcal{N}(x)$ (in particular for $S = \mathrm{univ}$), filter nontriviality at all
   points (including boundary points) of any convex body (`Convex ℝ S` and `(interior S).Nonempty`),
   closedness and convexity of `clarkeSubdiffOn`, and negation symmetry
   `clarkeSubdiffOn S (-f) x = -clarkeSubdiffOn S f x`.
3. **Partial Fréchet–Clarke product inclusion**: for convex or concave functionals on $X \times U$
   with continuous partial Fréchet derivative in $x$ and convex body $U$, pairing $\varphi_x(x_0,
   u_0)$ with any $r \in \partial_U(\varphi(x_0, \cdot))(u_0)$ produces an element of
   $\partial_{X \times U}\varphi(x_0, u_0)$.

## Main declarations

* `VariationalAnalysis.clarkeOnFilter`, `VariationalAnalysis.clarkeDirDerivOn`,
  `VariationalAnalysis.clarkeSubdiffOn`.
* `VariationalAnalysis.clarkeOnFilter_of_mem_nhds`, `VariationalAnalysis.clarkeDirDerivOn_univ`,
  `VariationalAnalysis.clarkeSubdiffOn_univ`, `VariationalAnalysis.clarkeSubdiffOn_of_mem_nhds`.
* `VariationalAnalysis.neBot_clarkeOnFilter_of_convex_interior`,
  `VariationalAnalysis.clarkeDirDerivOn_zero_right`,
  `VariationalAnalysis.clarkeDirDerivOn_neg_left`,
  `VariationalAnalysis.isClosed_clarkeSubdiffOn`, `VariationalAnalysis.convex_clarkeSubdiffOn`,
  `VariationalAnalysis.clarkeSubdiffOn_neg`.
* `VariationalAnalysis.coprod_mem_clarkeSubdiffOn_of_convexOn`,
  `VariationalAnalysis.coprod_mem_clarkeSubdiffOn_of_concaveOn`.
* `VariationalAnalysis.clarkeDirDerivOn_continuousLinearMap`,
  `VariationalAnalysis.clarkeSubdiffOn_continuousLinearMap`,
  `VariationalAnalysis.clarkeSubdiffOn_id_Icc_one`.

## References

* Ye Feng, Jianfeng Lu, *State-space models through the lens of ensemble control*,
  arXiv:2603.13587 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace VariationalAnalysis

private lemma limsup_comp_le_of_tendsto_ereal {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private noncomputable def add_const_ereal_orderIso (c : ℝ) : EReal ≃o EReal where
  toFun z := (c : EReal) + z
  invFun z := ((-c : ℝ) : EReal) + z
  left_inv := by
    intro z
    dsimp only
    cases z using EReal.rec with
    | bot => rw [EReal.add_bot, EReal.add_bot]
    | top => rw [EReal.coe_add_top, EReal.coe_add_top]
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_add]
      exact congrArg (fun t : ℝ ↦ (t : EReal)) (by ring)
  right_inv := by
    intro z
    dsimp only
    cases z using EReal.rec with
    | bot => rw [EReal.add_bot, EReal.add_bot]
    | top => rw [EReal.coe_add_top, EReal.coe_add_top]
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_add]
      exact congrArg (fun t : ℝ ↦ (t : EReal)) (by ring)
  map_rel_iff' := by
    intro a b
    change (c : EReal) + a ≤ (c : EReal) + b ↔ a ≤ b
    constructor
    · intro h
      have h' : ((-c : ℝ) : EReal) + ((c : EReal) + a) ≤
          ((-c : ℝ) : EReal) + ((c : EReal) + b) := add_le_add_right h _
      have cancel_fn : ∀ w : EReal, ((-c : ℝ) : EReal) + ((c : EReal) + w) = w := fun w ↦ by
        cases w using EReal.rec with
        | bot => rw [EReal.add_bot, EReal.add_bot]
        | top => rw [EReal.coe_add_top, EReal.coe_add_top]
        | coe r =>
          rw [← EReal.coe_add, ← EReal.coe_add]
          exact congrArg (fun t : ℝ ↦ (t : EReal)) (by ring)
      rwa [cancel_fn a, cancel_fn b] at h'
    · exact fun h ↦ add_le_add_right h _

private lemma limsup_const_add_ereal {α : Type*} {l : Filter α} (c : ℝ) (g : α → EReal) :
    Filter.limsup (fun a ↦ (c : EReal) + g a) l = (c : EReal) + Filter.limsup g l :=
  ((add_const_ereal_orderIso c).limsup_apply (f := l) (u := g)).symm

section DomainRestrictedClarke

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The domain-restricted Clarke difference-quotient filter at `x` in direction `v` on `S ⊆ E`,
concentrated on pairs `(y, h)` near `(x, 0)` with `y ∈ S`, `0 < h`, and `y + h • v ∈ S`. -/
def clarkeOnFilter (S : Set E) (x v : E) : Filter (E × ℝ) :=
  𝓝[{p : E × ℝ | p.1 ∈ S ∧ 0 < p.2 ∧ p.1 + p.2 • v ∈ S}] (x, 0)

/-- Definitional formula for `VariationalAnalysis.clarkeOnFilter`. -/
theorem clarkeOnFilter_def (S : Set E) (x v : E) :
    clarkeOnFilter S x v =
      𝓝[{p : E × ℝ | p.1 ∈ S ∧ 0 < p.2 ∧ p.1 + p.2 • v ∈ S}] (x, 0) := by
  rfl

/-- The domain-restricted Clarke generalized directional derivative of `f : E → ℝ` on `S ⊆ E` at
`x` in direction `v`, valued in `EReal`. -/
noncomputable def clarkeDirDerivOn (S : Set E) (f : E → ℝ) (x v : E) : EReal :=
  Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
    (clarkeOnFilter S x v)

/-- Definitional formula for `VariationalAnalysis.clarkeDirDerivOn`. -/
theorem clarkeDirDerivOn_def (S : Set E) (f : E → ℝ) (x v : E) :
    clarkeDirDerivOn S f x v =
      Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
        (clarkeOnFilter S x v) := by
  rfl

/-- The domain-restricted Clarke generalized gradient of `f : E → ℝ` on `S ⊆ E` at `x`. -/
def clarkeSubdiffOn (S : Set E) (f : E → ℝ) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | ∀ v : E, (ξ v : EReal) ≤ clarkeDirDerivOn S f x v}

/-- Definitional formula for `VariationalAnalysis.clarkeSubdiffOn`. -/
theorem clarkeSubdiffOn_def (S : Set E) (f : E → ℝ) (x : E) :
    clarkeSubdiffOn S f x = {ξ | ∀ v : E, (ξ v : EReal) ≤ clarkeDirDerivOn S f x v} := by
  rfl

/-- Membership characterization for `VariationalAnalysis.clarkeSubdiffOn`. -/
theorem mem_clarkeSubdiffOn_iff {S : Set E} {f : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ clarkeSubdiffOn S f x ↔ ∀ v : E, (ξ v : EReal) ≤ clarkeDirDerivOn S f x v := by
  rfl

/-- Whenever `S ∈ 𝓝 x`, `clarkeOnFilter S x v` agrees with `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
theorem clarkeOnFilter_of_mem_nhds {S : Set E} {x : E} (hS : S ∈ 𝓝 x) (v : E) :
    clarkeOnFilter S x v = 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
  have hprod : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) = 𝓝[Set.univ ×ˢ Ioi (0 : ℝ)] (x, 0) := by
    rw [← nhdsWithin_univ (a := x), nhdsWithin_prod_eq]
  rw [clarkeOnFilter_def, hprod]
  refine le_antisymm ?_ ?_
  · exact nhdsWithin_mono _ fun p hp ↦ ⟨trivial, hp.2.1⟩
  · change 𝓝[Set.univ ×ˢ Ioi (0 : ℝ)] (x, 0) ≤
        𝓝 (x, 0) ⊓ 𝓟 {p : E × ℝ | p.1 ∈ S ∧ 0 < p.2 ∧ p.1 + p.2 • v ∈ S}
    rw [le_inf_iff]
    refine ⟨nhdsWithin_le_nhds, le_principal_iff.mpr ?_⟩
    have hcont : Continuous fun p : E × ℝ ↦ p.1 + p.2 • v :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h1 : (fun p : E × ℝ ↦ p.1) ⁻¹' S ∈ 𝓝 (x, (0 : ℝ)) := continuous_fst.continuousAt hS
    have h2 : (fun p : E × ℝ ↦ p.1 + p.2 • v) ⁻¹' S ∈ 𝓝 (x, (0 : ℝ)) := by
      apply hcont.continuousAt
      simpa using hS
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with p hp1
      hp2 hp3
    exact ⟨hp1, hp3.2, hp2⟩

/-- On `Set.univ`, `clarkeOnFilter` equals `𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
@[simp]
theorem clarkeOnFilter_univ (x v : E) :
    clarkeOnFilter Set.univ x v = 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) :=
  clarkeOnFilter_of_mem_nhds Filter.univ_mem v

/-- Whenever `S ∈ 𝓝 x`, `clarkeDirDerivOn S f x v` agrees with `clarkeDirDeriv f x v`. -/
theorem clarkeDirDerivOn_of_mem_nhds {S : Set E} {x : E} (hS : S ∈ 𝓝 x) (f : E → ℝ) (v : E) :
    clarkeDirDerivOn S f x v = clarkeDirDeriv f x v := by
  rw [clarkeDirDerivOn_def, clarkeOnFilter_of_mem_nhds hS v, clarkeDirDeriv_def]

/-- On `Set.univ`, `clarkeDirDerivOn` agrees with `clarkeDirDeriv`. -/
@[simp]
theorem clarkeDirDerivOn_univ (f : E → ℝ) (x v : E) :
    clarkeDirDerivOn Set.univ f x v = clarkeDirDeriv f x v :=
  clarkeDirDerivOn_of_mem_nhds Filter.univ_mem f v

/-- Whenever `S ∈ 𝓝 x`, `clarkeSubdiffOn S f x` agrees with `clarkeSubdiff f x`. -/
theorem clarkeSubdiffOn_of_mem_nhds {S : Set E} {x : E} (hS : S ∈ 𝓝 x) (f : E → ℝ) :
    clarkeSubdiffOn S f x = clarkeSubdiff f x := by
  ext ξ
  simp only [mem_clarkeSubdiffOn_iff, mem_clarkeSubdiff_iff, clarkeDirDerivOn_of_mem_nhds hS]

/-- On `Set.univ`, `clarkeSubdiffOn` agrees with `clarkeSubdiff`. -/
@[simp]
theorem clarkeSubdiffOn_univ (f : E → ℝ) (x : E) :
    clarkeSubdiffOn Set.univ f x = clarkeSubdiff f x :=
  clarkeSubdiffOn_of_mem_nhds Filter.univ_mem f

/-- On any convex body (`Convex ℝ S` and `(interior S).Nonempty`), `clarkeOnFilter S x v` is
nontrivial at every `x ∈ S` (including boundary points) and in every direction `v : E`. -/
theorem neBot_clarkeOnFilter_of_convex_interior {S : Set E} (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty) {x : E} (hx : x ∈ S) (v : E) :
    (clarkeOnFilter S x v).NeBot := by
  rw [clarkeOnFilter_def, ← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x₀ - x‖ + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let h : ℝ := min (ε / 2) (t * r / (2 * (‖v‖ + 1)))
  have hh_pos : 0 < h := lt_min (by positivity) (div_pos (mul_pos ht_pos hr_pos) (by positivity))
  let y : E := (1 - t) • x + t • x₀
  have hy_mem : y ∈ S := hconv hx (interior_subset hx₀) (by linarith) ht_pos.le (by ring)
  have hy_step : y + h • v ∈ S := by
    have hball_mem : x₀ + (t⁻¹ * h) • v ∈ S := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr ht_pos) hh_pos)]
      have hh_le : h ≤ t * r / (2 * (‖v‖ + 1)) := min_le_right _ _
      have h1 : t⁻¹ * h * ‖v‖ ≤ t⁻¹ * (t * r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by
        gcongr
        linarith
      have h2 : t⁻¹ * (t * r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) = r / 2 := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hv_ne : ‖v‖ + 1 ≠ 0 := by positivity
        field_simp
      linarith
    have heq : y + h • v = (1 - t) • x + t • (x₀ + (t⁻¹ * h) • v) := by
      dsimp only [y]
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ ht_pos.ne', add_assoc]
    rw [heq]
    exact hconv hx hball_mem (by linarith) ht_pos.le (by ring)
  refine ⟨(y, h), ⟨hy_mem, hh_pos, hy_step⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · rw [dist_eq_norm]
    dsimp only
    have hyx : x - y = t • (x - x₀) := by
      dsimp only [y]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, norm_sub_rev]
    have ht_le : t ≤ ε / (2 * (‖x₀ - x‖ + 1)) := min_le_right _ _
    have h1 : t * ‖x₀ - x‖ ≤ (ε / (2 * (‖x₀ - x‖ + 1))) * (‖x₀ - x‖ + 1) := by
      gcongr
      linarith
    have h2 : (ε / (2 * (‖x₀ - x‖ + 1))) * (‖x₀ - x‖ + 1) = ε / 2 := by
      have hne : ‖x₀ - x‖ + 1 ≠ 0 := by positivity
      field_simp
    linarith
  · rw [Real.dist_eq]
    dsimp only
    rw [zero_sub, abs_neg, abs_of_pos hh_pos]
    exact (min_le_left _ _).trans_lt (by linarith)

/-- At any point of a convex body `S`, the domain-restricted Clarke directional derivative in
direction `0` vanishes. -/
theorem clarkeDirDerivOn_zero_right {S : Set E} (hconv : Convex ℝ S)
    (hint : (interior S).Nonempty) (f : E → ℝ) {x : E} (hx : x ∈ S) :
    clarkeDirDerivOn S f x 0 = 0 := by
  have hne : (clarkeOnFilter S x 0).NeBot := neBot_clarkeOnFilter_of_convex_interior hconv hint hx 0
  rw [clarkeDirDerivOn_def]
  have heq : (fun p : E × ℝ ↦ (((f (p.1 + p.2 • (0 : E)) - f p.1) / p.2 : ℝ) : EReal)) =
      fun _ ↦ (0 : EReal) := by
    ext p; simp
  rw [heq]
  exact Filter.limsup_const (0 : EReal)

private lemma tendsto_clarkeOn_shear (S : Set E) (x v : E) :
    Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2))
      (clarkeOnFilter S x v) (clarkeOnFilter S x (-v)) := by
  rw [clarkeOnFilter_def, clarkeOnFilter_def, tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2) :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_snd
    have hlim : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2)) (𝓝 (x, (0 : ℝ))) (𝓝 (x, 0)) := by
      simpa using hcont.tendsto (x, 0)
    exact hlim.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    refine ⟨hp.2.2, hp.2.1, ?_⟩
    simpa [smul_neg, add_neg_cancel_right] using hp.1

private lemma map_clarkeOn_shear (S : Set E) (x v : E) :
    Filter.map (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2)) (clarkeOnFilter S x v) =
      clarkeOnFilter S x (-v) := by
  refine le_antisymm (tendsto_clarkeOn_shear S x v) ?_
  calc clarkeOnFilter S x (-v)
      = Filter.map id (clarkeOnFilter S x (-v)) := Filter.map_id.symm
    _ = Filter.map (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2))
          (Filter.map (fun p : E × ℝ ↦ (p.1 + p.2 • (-v), p.2)) (clarkeOnFilter S x (-v))) := by
        rw [Filter.map_map]
        congr 1
        ext p <;> simp [smul_neg]
    _ ≤ Filter.map (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2)) (clarkeOnFilter S x v) := by
        have htr := tendsto_clarkeOn_shear S x (-v)
        rw [neg_neg] at htr
        exact Filter.map_mono htr

/-- Reflection symmetry of `clarkeDirDerivOn`: `(-f)⁰_S(x; v) = f⁰_S(x; -v)`. -/
theorem clarkeDirDerivOn_neg_left (S : Set E) (f : E → ℝ) (x v : E) :
    clarkeDirDerivOn S (-f) x v = clarkeDirDerivOn S f x (-v) := by
  rw [clarkeDirDerivOn_def, clarkeDirDerivOn_def]
  have hfun : (fun p : E × ℝ ↦ ((((-f) (p.1 + p.2 • v) - (-f) p.1) / p.2 : ℝ) : EReal)) =
      (fun q : E × ℝ ↦ (((f (q.1 + q.2 • (-v)) - f q.1) / q.2 : ℝ) : EReal)) ∘
        (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2)) := by
    ext p
    dsimp only [Function.comp_apply, Pi.neg_apply]
    congr 1
    rw [show p.1 + p.2 • v + p.2 • (-v) = p.1 by rw [smul_neg, add_neg_cancel_right]]
    ring
  change Filter.limsSup (Filter.map _ (clarkeOnFilter S x v)) =
    Filter.limsSup (Filter.map _ (clarkeOnFilter S x (-v)))
  rw [hfun, ← Filter.map_map, map_clarkeOn_shear]

/-- Pointwise-negation form of `clarkeDirDerivOn_neg_left`. -/
theorem clarkeDirDerivOn_neg_fun (S : Set E) (f : E → ℝ) (x v : E) :
    clarkeDirDerivOn S (fun y ↦ -f y) x v = clarkeDirDerivOn S f x (-v) :=
  clarkeDirDerivOn_neg_left S f x v

/-- At every point `x : E`, `clarkeSubdiffOn S f x` is norm-closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_clarkeSubdiffOn (S : Set E) (f : E → ℝ) (x : E) :
    IsClosed (clarkeSubdiffOn S f x) := by
  have heq : clarkeSubdiffOn S f x =
      ⋂ v : E, {ξ : E →L[ℝ] ℝ | (ξ v : EReal) ≤ clarkeDirDerivOn S f x v} := by
    ext ξ; simp [mem_clarkeSubdiffOn_iff]
  rw [heq]
  refine isClosed_iInter fun v ↦ ?_
  cases hc : clarkeDirDerivOn S f x v using EReal.rec with
  | bot =>
    have hemp : {ξ : E →L[ℝ] ℝ | (ξ v : EReal) ≤ (⊥ : EReal)} = ∅ := by
      ext ξ; simp
    rw [hemp]
    exact isClosed_empty
  | top =>
    have huniv : {ξ : E →L[ℝ] ℝ | (ξ v : EReal) ≤ (⊤ : EReal)} = Set.univ := by
      ext ξ; simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    have hpre : {ξ : E →L[ℝ] ℝ | (ξ v : EReal) ≤ (r : EReal)} =
        (ContinuousLinearMap.apply ℝ ℝ v) ⁻¹' Iic r := by
      ext ξ; simp
    rw [hpre]
    exact isClosed_Iic.preimage (ContinuousLinearMap.apply ℝ ℝ v).continuous

/-- At every point `x : E`, `clarkeSubdiffOn S f x` is convex in `E →L[ℝ] ℝ`. -/
theorem convex_clarkeSubdiffOn (S : Set E) (f : E → ℝ) (x : E) :
    Convex ℝ (clarkeSubdiffOn S f x) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab v
  simp only [add_apply, smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [hξ₂ v]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp [hξ₁ v]
  cases hc : clarkeDirDerivOn S f x v using EReal.rec with
  | bot =>
    exfalso
    have hbot := hξ₁ v
    rw [hc] at hbot
    exact EReal.coe_ne_bot (ξ₁ v) (le_bot_iff.mp hbot)
  | top => exact le_top
  | coe r =>
    have h1 : ξ₁ v ≤ r := EReal.coe_le_coe_iff.mp (by simpa [hc] using hξ₁ v)
    have h2 : ξ₂ v ≤ r := EReal.coe_le_coe_iff.mp (by simpa [hc] using hξ₂ v)
    refine EReal.coe_le_coe_iff.mpr ?_
    have ha1 := mul_le_mul_of_nonneg_left h1 ha
    have hb2 := mul_le_mul_of_nonneg_left h2 hb
    calc a * ξ₁ v + b * ξ₂ v
        ≤ a * r + b * r := add_le_add ha1 hb2
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]

/-- Exact negation symmetry of `clarkeSubdiffOn`: `∂_S(-f)(x) = -∂_S f(x)`. -/
theorem clarkeSubdiffOn_neg (S : Set E) (f : E → ℝ) (x : E) :
    clarkeSubdiffOn S (-f) x = -clarkeSubdiffOn S f x := by
  ext ξ
  simp only [mem_clarkeSubdiffOn_iff, Set.mem_neg, clarkeDirDerivOn_neg_left]
  constructor
  · intro h v
    simpa [neg_apply] using h (-v)
  · intro h v
    simpa [neg_apply] using h (-v)

end DomainRestrictedClarke

section PartialProductInclusion

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma convex_slice_subgradient {φ : X → ℝ} {φ' : X →L[ℝ] ℝ} {x₀ : X}
    (hconv : ConvexOn ℝ Set.univ φ) (hderiv : HasFDerivAt φ φ' x₀) (w : X) :
    φ' w ≤ φ (x₀ + w) - φ x₀ := by
  have h1d : ConvexOn ℝ Set.univ (fun t : ℝ ↦ φ (x₀ + t • w)) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have harg : x₀ + (a • s + b • t) • w = a • (x₀ + s • w) + b • (x₀ + t • w) := by
      calc x₀ + (a • s + b • t) • w
          = (a + b) • x₀ + (a • (s • w) + b • (t • w)) := by
            rw [hab, one_smul, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul]
        _ = a • (x₀ + s • w) + b • (x₀ + t • w) := by
            rw [add_smul, smul_add, smul_add]
            abel
    dsimp only
    rw [harg]
    exact hconv.2 trivial trivial ha hb hab
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • w)) (φ' w) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have hd0 : HasFDerivAt φ φ' (x₀ + (0 : ℝ) • w) := by simpa using hderiv
    exact hd0.comp_hasDerivAt 0 hlin
  have hmono := h1d.slope_mono (x := (0 : ℝ)) trivial
  have hsub_compl : Ioi (0 : ℝ) ⊆ ({(0 : ℝ)} : Set ℝ)ᶜ := fun _ ht h0 ↦ ht.ne' h0
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hsub_compl)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ ↦ φ (x₀ + s • w)) 0 t ≤ slope (fun s : ℝ ↦ φ (x₀ + s • w)) 0 1 := by
    have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≤ 1 :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1] with t ht0 ht1
    exact hmono ⟨trivial, ht0.ne'⟩ ⟨trivial, zero_lt_one.ne'⟩ ht1
  have hle : φ' w ≤ slope (fun s : ℝ ↦ φ (x₀ + s • w)) 0 1 := le_of_tendsto hlim hev
  simpa [slope_def_field] using hle

/-- **Partial Fréchet–Clarke product inclusion (convex case).** If `φ : X × F → ℝ` is convex on
`Set.univ ×ˢ U` for a convex body `U ⊆ F`, differentiable in `x` with partial derivative `φ_x`
continuous on `Set.univ ×ˢ U`, then for every `(x₀, u₀) ∈ Set.univ ×ˢ U` and every
`r ∈ clarkeSubdiffOn U (fun u ↦ φ (x₀, u)) u₀`, `(φ_x (x₀, u₀)).coprod r` belongs to
`clarkeSubdiffOn (Set.univ ×ˢ U) φ (x₀, u₀)`. -/
theorem coprod_mem_clarkeSubdiffOn_of_convexOn {U : Set F} (hU_conv : Convex ℝ U)
    (hU_int : (interior U).Nonempty) {φ : X × F → ℝ} {φ_x : X × F → X →L[ℝ] ℝ}
    (hφ_conv : ConvexOn ℝ (Set.univ ×ˢ U) φ)
    (hφ_deriv : ∀ x : X, ∀ u ∈ U, HasFDerivAt (fun y ↦ φ (y, u)) (φ_x (x, u)) x)
    (hφ_cont : ContinuousOn φ_x (Set.univ ×ˢ U))
    {x₀ : X} {u₀ : F} (hu₀ : u₀ ∈ U) {r : F →L[ℝ] ℝ}
    (hr : r ∈ clarkeSubdiffOn U (fun u ↦ φ (x₀, u)) u₀) :
    (φ_x (x₀, u₀)).coprod r ∈ clarkeSubdiffOn (Set.univ ×ˢ U) φ (x₀, u₀) := by
  rintro ⟨ξ, v⟩
  rw [ContinuousLinearMap.coprod_apply]
  have hne : (clarkeOnFilter U u₀ v).NeBot :=
    neBot_clarkeOnFilter_of_convex_interior hU_conv hU_int hu₀ v
  let ι : F × ℝ → (X × F) × ℝ := fun q ↦ ((x₀, q.1), q.2)
  have hι_tend : Tendsto ι (clarkeOnFilter U u₀ v)
      (clarkeOnFilter (Set.univ ×ˢ U) (x₀, u₀) (ξ, v)) := by
    rw [clarkeOnFilter_def, clarkeOnFilter_def, tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous ι := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
      exact (hcont.tendsto (u₀, 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨⟨trivial, hq.1⟩, hq.2.1, ⟨trivial, hq.2.2⟩⟩
  have hcomp_le :
      Filter.limsup (fun q : F × ℝ ↦
        (((φ (x₀ + q.2 • ξ, q.1 + q.2 • v) - φ (x₀, q.1)) / q.2 : ℝ) : EReal))
        (clarkeOnFilter U u₀ v) ≤
      clarkeDirDerivOn (Set.univ ×ˢ U) φ (x₀, u₀) (ξ, v) := by
    simpa [clarkeDirDerivOn_def, ι] using limsup_comp_le_of_tendsto_ereal hι_tend
      (fun p : (X × F) × ℝ ↦ (((φ (p.1 + p.2 • (ξ, v)) - φ p.1) / p.2 : ℝ) : EReal))
  suffices h_eps : ∀ ε > (0 : ℝ),
      ((φ_x (x₀, u₀) ξ + r v - ε : ℝ) : EReal) ≤
        clarkeDirDerivOn (Set.univ ×ˢ U) φ (x₀, u₀) (ξ, v) by
    by_contra hlt
    push Not at hlt
    cases hval : clarkeDirDerivOn (Set.univ ×ˢ U) φ (x₀, u₀) (ξ, v) using EReal.rec with
    | top => rw [hval] at hlt; exact not_top_lt hlt
    | bot =>
      have h0 := h_eps 1 zero_lt_one
      rw [hval] at h0
      exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
    | coe c =>
      rw [hval, EReal.coe_lt_coe_iff] at hlt
      let ε₀ : ℝ := (φ_x (x₀, u₀) ξ + r v - c) / 2
      have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
      have hc_le := h_eps ε₀ hε₀
      rw [hval, EReal.coe_le_coe_iff] at hc_le
      dsimp only [ε₀] at hc_le
      linarith
  intro ε hε
  have hstep_tend : Tendsto (fun q : F × ℝ ↦ (x₀, q.1 + q.2 • v)) (clarkeOnFilter U u₀ v)
      (𝓝[Set.univ ×ˢ U] (x₀, u₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous fun q : F × ℝ ↦ (x₀, q.1 + q.2 • v) :=
        continuous_const.prodMk (continuous_fst.add (continuous_snd.smul continuous_const))
      have hlim := hcont.tendsto (u₀, (0 : ℝ))
      simp only [zero_smul, add_zero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨trivial, hq.2.2⟩
  have hcont_eval : Tendsto (fun q : F × ℝ ↦ φ_x (x₀, q.1 + q.2 • v) ξ)
      (clarkeOnFilter U u₀ v) (𝓝 (φ_x (x₀, u₀) ξ)) := by
    have h1 := (hφ_cont (x₀, u₀) ⟨trivial, hu₀⟩).tendsto.comp hstep_tend
    exact ((ContinuousLinearMap.apply ℝ ℝ ξ).continuous.tendsto _).comp h1
  have hev : ∀ᶠ q : F × ℝ in clarkeOnFilter U u₀ v,
      (((φ_x (x₀, u₀) ξ - ε : ℝ) : EReal) +
        (((φ (x₀, q.1 + q.2 • v) - φ (x₀, q.1)) / q.2 : ℝ) : EReal)) ≤
      (((φ (x₀ + q.2 • ξ, q.1 + q.2 • v) - φ (x₀, q.1)) / q.2 : ℝ) : EReal) := by
    have hnhds : ∀ᶠ q : F × ℝ in clarkeOnFilter U u₀ v,
        φ_x (x₀, u₀) ξ - ε < φ_x (x₀, q.1 + q.2 • v) ξ :=
      hcont_eval.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hnhds] with q hq hlt
    have hslice_conv : ConvexOn ℝ Set.univ (fun y ↦ φ (y, q.1 + q.2 • v)) :=
      ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
        have hmem1 : (x₁, q.1 + q.2 • v) ∈ Set.univ ×ˢ U := ⟨trivial, hq.2.2⟩
        have hmem2 : (x₂, q.1 + q.2 • v) ∈ Set.univ ×ˢ U := ⟨trivial, hq.2.2⟩
        have hcomb : (a • x₁ + b • x₂, q.1 + q.2 • v) =
            a • (x₁, q.1 + q.2 • v) + b • (x₂, q.1 + q.2 • v) := by
          ext
          · simp
          · calc q.1 + q.2 • v
                = (a + b) • (q.1 + q.2 • v) := by rw [hab, one_smul]
              _ = (a • (x₁, q.1 + q.2 • v) + b • (x₂, q.1 + q.2 • v)).2 := by
                    simp only [Prod.smul_snd, Prod.snd_add, add_smul, smul_add]
                    abel
        dsimp only
        rw [hcomb]
        exact hφ_conv.2 hmem1 hmem2 ha hb hab⟩
    have hsub := convex_slice_subgradient hslice_conv
      (hφ_deriv x₀ (q.1 + q.2 • v) hq.2.2) (q.2 • ξ)
    rw [map_smul, smul_eq_mul] at hsub
    have hdiv : φ_x (x₀, q.1 + q.2 • v) ξ ≤
        (φ (x₀ + q.2 • ξ, q.1 + q.2 • v) - φ (x₀, q.1 + q.2 • v)) / q.2 :=
      (le_div_iff₀' hq.2.1).mpr hsub
    rw [← EReal.coe_add]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hsplit : (φ (x₀ + q.2 • ξ, q.1 + q.2 • v) - φ (x₀, q.1)) / q.2 =
        (φ (x₀ + q.2 • ξ, q.1 + q.2 • v) - φ (x₀, q.1 + q.2 • v)) / q.2 +
          (φ (x₀, q.1 + q.2 • v) - φ (x₀, q.1)) / q.2 := by ring
    linarith
  have hlimsup_le :
      ((φ_x (x₀, u₀) ξ - ε : ℝ) : EReal) + clarkeDirDerivOn U (fun u ↦ φ (x₀, u)) u₀ v ≤
        Filter.limsup (fun q : F × ℝ ↦
          (((φ (x₀ + q.2 • ξ, q.1 + q.2 • v) - φ (x₀, q.1)) / q.2 : ℝ) : EReal))
          (clarkeOnFilter U u₀ v) := by
    rw [clarkeDirDerivOn_def, ← limsup_const_add_ereal]
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun b hb ↦ (hev.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  have hr_le : ((φ_x (x₀, u₀) ξ + r v - ε : ℝ) : EReal) ≤
      ((φ_x (x₀, u₀) ξ - ε : ℝ) : EReal) + clarkeDirDerivOn U (fun u ↦ φ (x₀, u)) u₀ v := by
    rw [show φ_x (x₀, u₀) ξ + r v - ε = (φ_x (x₀, u₀) ξ - ε) + r v by ring, EReal.coe_add]
    gcongr
    exact hr v
  exact (hr_le.trans hlimsup_le).trans hcomp_le

/-- **Partial Fréchet–Clarke product inclusion (concave case).** Concave counterpart of
`coprod_mem_clarkeSubdiffOn_of_convexOn` deduced via `clarkeSubdiffOn_neg`. -/
theorem coprod_mem_clarkeSubdiffOn_of_concaveOn {U : Set F} (hU_conv : Convex ℝ U)
    (hU_int : (interior U).Nonempty) {φ : X × F → ℝ} {φ_x : X × F → X →L[ℝ] ℝ}
    (hφ_conc : ConcaveOn ℝ (Set.univ ×ˢ U) φ)
    (hφ_deriv : ∀ x : X, ∀ u ∈ U, HasFDerivAt (fun y ↦ φ (y, u)) (φ_x (x, u)) x)
    (hφ_cont : ContinuousOn φ_x (Set.univ ×ˢ U))
    {x₀ : X} {u₀ : F} (hu₀ : u₀ ∈ U) {r : F →L[ℝ] ℝ}
    (hr : r ∈ clarkeSubdiffOn U (fun u ↦ φ (x₀, u)) u₀) :
    (φ_x (x₀, u₀)).coprod r ∈ clarkeSubdiffOn (Set.univ ×ˢ U) φ (x₀, u₀) := by
  have hr_neg : -r ∈ clarkeSubdiffOn U (fun u ↦ (-φ) (x₀, u)) u₀ := by
    change -r ∈ clarkeSubdiffOn U (-(fun u ↦ φ (x₀, u))) u₀
    rw [clarkeSubdiffOn_neg]
    exact Set.neg_mem_neg.mpr hr
  have hmem := coprod_mem_clarkeSubdiffOn_of_convexOn hU_conv hU_int hφ_conc.neg
    (fun x u hu ↦ (hφ_deriv x u hu).neg) hφ_cont.neg hu₀ hr_neg
  rw [clarkeSubdiffOn_neg] at hmem
  have hcoprod : (-(φ_x (x₀, u₀))).coprod (-r) = -((φ_x (x₀, u₀)).coprod r) :=
    ContinuousLinearMap.ext fun ⟨ξ, v⟩ ↦ by simp; ring
  rw [Pi.neg_apply, hcoprod] at hmem
  exact Set.neg_mem_neg.mp hmem

end PartialProductInclusion

section BoundaryWitness

/-- At the upper boundary point `1` of the convex body `[0, 1] ⊆ ℝ`, the domain-restricted Clarke
generalized gradient of the identity function equals `{ContinuousLinearMap.id ℝ ℝ}`. -/
theorem clarkeSubdiffOn_id_Icc_one :
    clarkeSubdiffOn (Icc (0 : ℝ) 1) (fun t : ℝ ↦ t) 1 = {ContinuousLinearMap.id ℝ ℝ} := by
  have hconv : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hint : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  have hdir : ∀ v : ℝ, clarkeDirDerivOn (Icc (0 : ℝ) 1) (fun t : ℝ ↦ t) 1 v = (v : EReal) := by
    intro v
    have hne : (clarkeOnFilter (Icc (0 : ℝ) 1) (1 : ℝ) v).NeBot :=
      neBot_clarkeOnFilter_of_convex_interior hconv hint (right_mem_Icc.mpr zero_le_one) v
    rw [clarkeDirDerivOn_def]
    have hev : (fun p : ℝ × ℝ ↦ (((p.1 + p.2 • v - p.1) / p.2 : ℝ) : EReal)) =ᶠ[
        clarkeOnFilter (Icc (0 : ℝ) 1) 1 v] fun _ ↦ (v : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      simp [smul_eq_mul, mul_div_cancel_left₀ v hp.2.1.ne']
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  ext ξ
  simp only [mem_clarkeSubdiffOn_iff, Set.mem_singleton_iff, hdir, EReal.coe_le_coe_iff]
  constructor
  · intro h
    ext
    have h1 := h 1
    have h2 := h (-1)
    simp only [map_neg] at h2
    simp only [ContinuousLinearMap.id_apply]
    linarith
  · rintro rfl v
    simp

end BoundaryWitness

end VariationalAnalysis
