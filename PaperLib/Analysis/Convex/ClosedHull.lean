/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Convex Hulls, Lower Semicontinuous Hulls, and Closed Convex Hulls

This module develops the three fundamental epigraphical hull operations for extended-real-valued
functions `f : E → EReal`, together with Rockafellar's convex-combination characterization,
radial continuity up to boundary points, and dense agreement extension for closed convex functions
in finite-dimensional real normed spaces:

1. **Convex hull (`ConvexAnalysis.convexHullFun`)**: the pointwise supremum of all extended-real
  functions
   `g ≤ f` with convex real epigraph `{p : E × ℝ | g p.1 ≤ p.2}`. It has convex real epigraph,
   is monotone and idempotent, equals `⊤` outside the convex hull of `{y | f y ≠ ⊤}`, and, when
   `f` never takes `⊥`, agrees with the infimum over finite positive convex combinations
   `∑ i, (w i : EReal) * f (z i)` representing `y`
   (`ConvexAnalysis.convexHullFun_eq_iInf_convexComb`).
2. **Lower semicontinuous hull (`ConvexAnalysis.lscHull`)**: defined by `x ↦ liminf f (𝓝 x)` on any
   topological space. It is the largest lower semicontinuous minorant of `f`, its real epigraph
   is the closure of the real epigraph of `f` (`ConvexAnalysis.epigraph_lscHull_eq_closure`), and in
   a
   topological vector space it preserves convexity of the real epigraph
   (`ConvexAnalysis.convex_epigraph_lscHull`).
3. **Closed convex hull (`ConvexAnalysis.clconvFun`)**: defined as `lscHull (convexHullFun f)`. In a
   topological vector space it is the largest lower semicontinuous minorant of `f` with convex real
   epigraph, and any lower semicontinuous minorant (in particular any continuous real-valued
   minorant) of `convexHullFun f` lies below `clconvFun f`.
4. **Radial continuity and dense agreement extension**: in a topological vector space, a lower
   semicontinuous function `f : E → EReal` with convex real epigraph and never taking `⊥` is
   radially continuous along segments from any point where `f` is finite
   (`ConvexAnalysis.tendsto_lineMap_of_convex_lsc`). In a finite-dimensional real normed space, if
   `F` has
   convex closure, then `intrinsicInterior ℝ (closure F) = intrinsicInterior ℝ (convexHull ℝ F)`
   (`ConvexAnalysis.intrinsicInterior_closure_eq_intrinsicInterior_convexHull`), and two closed
   convex
   functions never taking `⊥` that agree and are finite on `F` agree on all of `closure F`
   (`ConvexAnalysis.eqOn_of_eqOn_dense_convex`).
5. **Non-vacuity and sharpness witnesses on `ℝ`**: concrete witnesses exhibiting strict separation
   `convexHullFun f < f` and `clconvFun f < convexHullFun f`, boundary determination of `clconvFun`
   on `[0, 1]` via `eqOn_of_eqOn_dense_convex`, and sharpness of the lower semicontinuity
   hypothesis in `eqOn_of_eqOn_dense_convex`.

## Main declarations

* `ConvexAnalysis.convexHullFun`, `ConvexAnalysis.convexHullFun_def`,
  `ConvexAnalysis.convexHullFun_le`,
  `ConvexAnalysis.le_convexHullFun`, `ConvexAnalysis.convex_epigraph_convexHullFun`,
  `ConvexAnalysis.convexHullFun_eq_self_of_convex`, `ConvexAnalysis.convexHullFun_convexHullFun`,
  `ConvexAnalysis.convexHullFun_mono`, `ConvexAnalysis.convexHullFun_eq_top_iff`,
  `ConvexAnalysis.convexHullFun_eq_iInf_convexComb`,
  `ConvexAnalysis.le_convexHullFun_of_forall_convexComb`,
  `ConvexAnalysis.le_convexHullFun_of_forall_finiteDiscrete`.
* `ConvexAnalysis.lscHull`, `ConvexAnalysis.lscHull_def`,
  `ConvexAnalysis.lowerSemicontinuous_lscHull`,
  `ConvexAnalysis.lscHull_le`, `ConvexAnalysis.le_lscHull`, `ConvexAnalysis.lscHull_eq_iSup`,
  `ConvexAnalysis.lscHull_eq_self_of_lowerSemicontinuous`, `ConvexAnalysis.lscHull_lscHull`,
  `ConvexAnalysis.lscHull_mono`, `ConvexAnalysis.epigraph_lscHull_eq_closure`,
  `ConvexAnalysis.convex_epigraph_lscHull`.
* `ConvexAnalysis.clconvFun`, `ConvexAnalysis.clconvFun_def`,
  `ConvexAnalysis.lowerSemicontinuous_clconvFun`,
  `ConvexAnalysis.convex_epigraph_clconvFun`, `ConvexAnalysis.clconvFun_le_convexHullFun`,
  `ConvexAnalysis.clconvFun_le`, `ConvexAnalysis.le_clconvFun`, `ConvexAnalysis.clconvFun_mono`,
  `ConvexAnalysis.clconvFun_eq_self`, `ConvexAnalysis.clconvFun_clconvFun`,
  `ConvexAnalysis.clconvFun_eq_iSup`,
  `ConvexAnalysis.le_clconvFun_of_le_convexHullFun_of_lowerSemicontinuous`,
  `ConvexAnalysis.coe_le_clconvFun_of_le_convexHullFun_of_continuous`.
* `ConvexAnalysis.tendsto_lineMap_of_convex_lsc`,
  `ConvexAnalysis.intrinsicInterior_closure_eq_intrinsicInterior_convexHull`,
  `ConvexAnalysis.intrinsicInterior_closure_subset_convexHull`,
  `ConvexAnalysis.eqOn_of_eqOn_dense_convex`.
* `ConvexAnalysis.clconvFun_openUnitSquare_eq_on_Icc`,
  `ConvexAnalysis.eqOn_of_eqOn_dense_convex_sharp_lsc`.

## References

* Dmitry Kramkov, Mihai Sîrbu, *Backward martingale transport and Fitzpatrick functions in
  pseudo-Euclidean spaces*, arXiv:2209.04664 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set TauCeti Topology

namespace ConvexAnalysis

/-! ### 1. The Convex Hull of an Extended-Real Function -/

section ConvexHullFun

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The convex hull of an extended-real-valued function `f : E → EReal`, defined as the pointwise
supremum of all extended-real minorants of `f` whose real epigraph is convex. -/
@[expose] def convexHullFun (f : E → EReal) (x : E) : EReal :=
  ⨆ (g : E → EReal) (_ : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (_ : g ≤ f), g x

/-- Definitional unfolding of `ConvexAnalysis.convexHullFun`. -/
theorem convexHullFun_def (f : E → EReal) (x : E) :
    convexHullFun f x =
      ⨆ (g : E → EReal) (_ : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (_ : g ≤ f), g x :=
  rfl

/-- The convex hull of `f` lies pointwise below `f`. -/
theorem convexHullFun_le (f : E → EReal) : convexHullFun f ≤ f := fun x ↦
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hgf ↦ hgf x

/-- Every minorant of `f` with convex real epigraph lies pointwise below `convexHullFun f`. -/
theorem le_convexHullFun {f g : E → EReal}
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgf : g ≤ f) :
    g ≤ convexHullFun f := fun _ ↦
  le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hgf le_rfl))

/-- The real epigraph of `convexHullFun f` is convex. -/
theorem convex_epigraph_convexHullFun (f : E → EReal) :
    Convex ℝ {p : E × ℝ | convexHullFun f p.1 ≤ p.2} := by
  have heq : {p : E × ℝ | convexHullFun f p.1 ≤ p.2} =
      ⋂ (g : E → EReal) (_ : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (_ : g ≤ f),
        {p : E × ℝ | g p.1 ≤ p.2} := by
    ext p
    simp [convexHullFun_def]
  rw [heq]
  exact convex_iInter fun _ ↦ convex_iInter fun hg ↦ convex_iInter fun _ ↦ hg

/-- A function with convex real epigraph equals its own convex hull. -/
theorem convexHullFun_eq_self_of_convex {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) : convexHullFun f = f :=
  le_antisymm (convexHullFun_le f) (le_convexHullFun hf le_rfl)

/-- Taking the convex hull is idempotent. -/
@[simp, grind =]
theorem convexHullFun_convexHullFun (f : E → EReal) :
    convexHullFun (convexHullFun f) = convexHullFun f :=
  convexHullFun_eq_self_of_convex (convex_epigraph_convexHullFun f)

/-- Taking the convex hull is monotone in the function. -/
theorem convexHullFun_mono {f₁ f₂ : E → EReal} (h : f₁ ≤ f₂) :
    convexHullFun f₁ ≤ convexHullFun f₂ :=
  le_convexHullFun (convex_epigraph_convexHullFun f₁) ((convexHullFun_le f₁).trans h)

/-- `convexHullFun f x` equals `⊤` if and only if `x` lies outside the convex hull of the
effective domain `{y | f y ≠ ⊤}` of `f`. -/
theorem convexHullFun_eq_top_iff (f : E → EReal) (x : E) :
    convexHullFun f x = ⊤ ↔ x ∉ convexHull ℝ {y | f y ≠ ⊤} := by
  classical
  constructor
  · intro htop hx
    have hsub : {y | f y ≠ ⊤} ⊆ {y | convexHullFun f y ≠ ⊤} := fun y hy ↦
      ne_top_of_le_ne_top hy (convexHullFun_le f y)
    have hdom : convexHull ℝ {y | f y ≠ ⊤} ⊆ {y | convexHullFun f y ≠ ⊤} :=
      convexHull_min hsub (convex_setOf_ne_top (convex_epigraph_convexHullFun f))
    exact hdom hx htop
  · intro hx
    let g : E → EReal := fun y ↦ if y ∈ convexHull ℝ {z | f z ≠ ⊤} then ⊥ else ⊤
    have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := by
      have hepi : {p : E × ℝ | g p.1 ≤ p.2} = convexHull ℝ {z | f z ≠ ⊤} ×ˢ univ := by
        ext ⟨y, r⟩
        by_cases hy : y ∈ convexHull ℝ {z | f z ≠ ⊤} <;> simp [g, hy]
      rw [hepi]
      exact (convex_convexHull ℝ _).prod convex_univ
    have hgf : g ≤ f := fun y ↦ by
      by_cases hy : y ∈ convexHull ℝ {z | f z ≠ ⊤}
      · simp [g, hy]
      · have hfy : f y = ⊤ := by
          by_contra hne
          exact hy (subset_convexHull ℝ _ hne)
        simp [g, hy, hfy]
    have htop : (⊤ : EReal) ≤ convexHullFun f x := by
      have h := le_convexHullFun hg_conv hgf x
      simpa [g, hx] using h
    exact top_le_iff.1 htop

/-! #### Rockafellar's convex-combination formula -/

/-- A positive real multiple of an extended real that is not `⊥` is not `⊥`. -/
private lemma coe_mul_ne_bot_of_pos {w : ℝ} {a : EReal} (hw : 0 < w) (ha : a ≠ ⊥) :
    (w : EReal) * a ≠ ⊥ := by
  induction a with
  | bot => exact absurd rfl ha
  | top =>
    rw [EReal.coe_mul_top_of_pos hw]
    exact top_ne_bot
  | coe r =>
    rw [← EReal.coe_mul]
    exact EReal.coe_ne_bot _

/-- A finite sum of extended reals none of which is `⊥` is not `⊥`. -/
private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.2
      ⟨ha i (Finset.mem_insert_self i s), ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)⟩

/-- A finite sum of extended reals none of which is `⊥` equals `⊤` as soon as one summand is `⊤`. -/
private lemma finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (hbot : ∀ i ∈ s, a i ≠ ⊥) {i : ι} (hi : i ∈ s) (htop : a i = ⊤) :
    ∑ j ∈ s, a j = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s a hi, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ne_bot (s.erase i) fun j hj ↦ hbot j (Finset.mem_of_mem_erase hj))

/-- Weighted convex combinations of `f` evaluated at finite tuples representing `y`. -/
private def convexCombInf (f : E → EReal) (y : E) : EReal :=
  ⨅ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (z : Fin n → E) (_ : ∀ i, 0 < w i)
    (_ : ∑ i, w i = 1) (_ : ∑ i, w i • z i = y), ∑ i, (w i : EReal) * f (z i)

/-- Every convex-combination infimum term is an upper bound for every convex minorant of `f`. -/
private lemma convexHullFun_le_convexCombInf {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (y : E) :
    convexHullFun f y ≤ convexCombInf f y := by
  refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hgf ↦ ?_
  refine le_iInf fun n ↦ le_iInf fun _hn ↦ le_iInf fun w ↦ le_iInf fun z ↦
    le_iInf fun hw ↦ le_iInf fun hsum ↦ le_iInf fun hbar ↦ ?_
  by_cases htop : ∃ i, f (z i) = ⊤
  · obtain ⟨i, hi⟩ := htop
    have hsum_top : ∑ j, (w j : EReal) * f (z j) = ⊤ :=
      finset_sum_eq_top_of_mem Finset.univ
        (fun j _ ↦ coe_mul_ne_bot_of_pos (hw j) (hbot (z j)))
        (Finset.mem_univ i) (by rw [hi, EReal.coe_mul_top_of_pos (hw i)])
    rw [hsum_top]
    exact le_top
  · push Not at htop
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ((z i, (f (z i)).toReal) : E × ℝ) ∈ {p : E × ℝ | g p.1 ≤ p.2} := fun i _ ↦ by
      change g (z i) ≤ ((f (z i)).toReal : EReal)
      rw [EReal.coe_toReal (htop i) (hbot (z i))]
      exact hgf (z i)
    have hcomb := hg.sum_mem (fun i _ ↦ (hw i).le) hsum hmem
    have hfst : (∑ i : Fin n, w i • (z i, (f (z i)).toReal)).1 = y := by
      simpa [Prod.fst_sum] using hbar
    have hsnd : (∑ i : Fin n, w i • (z i, (f (z i)).toReal)).2 =
        ∑ i : Fin n, w i * (f (z i)).toReal := by
      simp [Prod.snd_sum, smul_eq_mul]
    have hg_le : g y ≤ ((∑ i : Fin n, w i * (f (z i)).toReal : ℝ) : EReal) := by
      have h' : g (∑ i : Fin n, w i • (z i, (f (z i)).toReal)).1 ≤
          ((∑ i : Fin n, w i • (z i, (f (z i)).toReal)).2 : EReal) := hcomb
      rwa [hfst, hsnd] at h'
    refine hg_le.trans_eq ?_
    rw [EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EReal.coe_mul, EReal.coe_toReal (htop i) (hbot (z i))]

/-- `convexCombInf f` lies pointwise below `f`. -/
private lemma convexCombInf_le (f : E → EReal) : convexCombInf f ≤ f := fun y ↦ by
  refine iInf_le_of_le 1 (iInf_le_of_le one_pos
    (iInf_le_of_le (fun _ : Fin 1 ↦ (1 : ℝ)) (iInf_le_of_le (fun _ : Fin 1 ↦ y)
      (iInf_le_of_le (fun _ ↦ one_pos) (iInf_le_of_le (by simp) (iInf_le_of_le (by simp) ?_))))))
  simp

/-- Any extended real bounded above by `r + ε` for every `ε > 0` is at most `r`. -/
private lemma ereal_le_coe_of_forall_pos_add {a : EReal} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((r + ε : ℝ) : EReal)) : a ≤ (r : EReal) := by
  induction a with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 one_pos
    exact absurd (top_le_iff.1 h1) (EReal.coe_ne_top _)
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (h ε hε)

/-- The real epigraph of `convexCombInf f` is convex whenever `f` never takes `⊥`. -/
private lemma convex_epigraph_convexCombInf {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | convexCombInf f p.1 ≤ p.2} := by
  rintro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
  change convexCombInf f (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy₂
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa using hy₁
  refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
  have h1_lt : convexCombInf f y₁ < ((r₁ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hy₁ (EReal.coe_lt_coe_iff.2 (by linarith))
  have h2_lt : convexCombInf f y₂ < ((r₂ + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hy₂ (EReal.coe_lt_coe_iff.2 (by linarith))
  simp only [convexCombInf, iInf_lt_iff] at h1_lt h2_lt
  obtain ⟨n₁, hn₁, w₁, z₁, hw₁, hsum₁, hbar₁, hval₁⟩ := h1_lt
  obtain ⟨n₂, hn₂, w₂, z₂, hw₂, hsum₂, hbar₂, hval₂⟩ := h2_lt
  have hf₁ : ∀ i, f (z₁ i) ≠ ⊤ := fun i htop ↦ by
    have h := finset_sum_eq_top_of_mem Finset.univ
      (fun j _ ↦ coe_mul_ne_bot_of_pos (hw₁ j) (hbot (z₁ j)))
      (Finset.mem_univ i) (by rw [htop, EReal.coe_mul_top_of_pos (hw₁ i)])
    rw [h] at hval₁
    exact not_top_lt hval₁
  have hf₂ : ∀ j, f (z₂ j) ≠ ⊤ := fun j htop ↦ by
    have h := finset_sum_eq_top_of_mem Finset.univ
      (fun k _ ↦ coe_mul_ne_bot_of_pos (hw₂ k) (hbot (z₂ k)))
      (Finset.mem_univ j) (by rw [htop, EReal.coe_mul_top_of_pos (hw₂ j)])
    rw [h] at hval₂
    exact not_top_lt hval₂
  let w : Fin (n₁ + n₂) → ℝ := Fin.addCases (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
  let z : Fin (n₁ + n₂) → E := Fin.addCases z₁ z₂
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    Fin.addCases (fun i ↦ by simpa [w] using mul_pos ha_pos (hw₁ i))
      (fun j ↦ by simpa [w] using mul_pos hb_pos (hw₂ j)) k
  have hw_sum : ∑ k, w k = 1 := by
    rw [Fin.sum_univ_add]
    simp only [w, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hsum₁, hsum₂,
      mul_one, hab]
  have hw_bar : ∑ k, w k • z k = a • y₁ + b • y₂ := by
    rw [Fin.sum_univ_add]
    simp only [w, z, Fin.addCases_left, Fin.addCases_right, mul_smul, ← Finset.smul_sum,
      hbar₁, hbar₂]
  have hle_comb : convexCombInf f (a • y₁ + b • y₂) ≤ ∑ k, (w k : EReal) * f (z k) :=
    iInf_le_of_le (n₁ + n₂) (iInf_le_of_le (Nat.add_pos_left hn₁ n₂)
      (iInf_le_of_le w (iInf_le_of_le z (iInf_le_of_le hw_pos
        (iInf_le_of_le hw_sum (iInf_le_of_le hw_bar le_rfl))))))
  refine hle_comb.trans ?_
  have hsplit : ∑ k, (w k : EReal) * f (z k) =
      ((a * ∑ i, w₁ i * (f (z₁ i)).toReal + b * ∑ j, w₂ j * (f (z₂ j)).toReal : ℝ) : EReal) := by
    rw [Fin.sum_univ_add, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
      EReal.coe_finsetSum, EReal.coe_finsetSum]
    simp only [w, z, Fin.addCases_left, Fin.addCases_right, EReal.coe_mul,
      EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha) (EReal.coe_ne_top _),
      EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hb) (EReal.coe_ne_top _),
      mul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EReal.coe_toReal (hf₁ i) (hbot (z₁ i))]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EReal.coe_toReal (hf₂ j) (hbot (z₂ j))]
  have h1_real : ∑ i, w₁ i * (f (z₁ i)).toReal < r₁ + ε := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_finsetSum]
    convert hval₁ using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EReal.coe_mul, EReal.coe_toReal (hf₁ i) (hbot (z₁ i))]
  have h2_real : ∑ j, w₂ j * (f (z₂ j)).toReal < r₂ + ε := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_finsetSum]
    convert hval₂ using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EReal.coe_mul, EReal.coe_toReal (hf₂ j) (hbot (z₂ j))]
  rw [hsplit, EReal.coe_le_coe_iff]
  nlinarith

/-- **Convex-combination formula for the convex hull** (Rockafellar, Theorem 5.6): if
`f : E → EReal` never takes the value `⊥`, then `convexHullFun f y` equals the infimum of
`∑ i, (w i : EReal) * f (z i)` over all positive finite convex combinations representing `y`. -/
theorem convexHullFun_eq_iInf_convexComb {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (y : E) :
    convexHullFun f y =
      ⨅ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (z : Fin n → E) (_ : ∀ i, 0 < w i)
        (_ : ∑ i, w i = 1) (_ : ∑ i, w i • z i = y), ∑ i, (w i : EReal) * f (z i) :=
  le_antisymm (convexHullFun_le_convexCombInf hbot y)
    (le_convexHullFun (convex_epigraph_convexCombInf hbot) (convexCombInf_le f) y)

/-- If `a : EReal` bounds `∑ i, (w i : EReal) * f (z i)` from below for every finite positive
convex combination representing `y`, and `f` never takes `⊥`, then `a ≤ convexHullFun f y`. -/
theorem le_convexHullFun_of_forall_convexComb {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    {y : E} {a : EReal}
    (h : ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (z : Fin n → E),
      (∀ i, 0 < w i) → ∑ i, w i = 1 → ∑ i, w i • z i = y →
      a ≤ ∑ i, (w i : EReal) * f (z i)) :
    a ≤ convexHullFun f y := by
  rw [convexHullFun_eq_iInf_convexComb hbot]
  exact le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun w ↦ le_iInf fun z ↦
    le_iInf fun hw ↦ le_iInf fun hsum ↦ le_iInf fun hbar ↦ h n hn w z hw hsum hbar

/-- If a real-valued function `b : E → ℝ` satisfies
`(b (∑ i, w i • z i) : EReal) ≤ ∑ i, (w i : EReal) * f (z i)` for all positive finite convex
combinations, then `(b x : EReal) ≤ convexHullFun f x` for every `x : E`. Note that the
hypothesis for `n = 1` automatically ensures `∀ x, f x ≠ ⊥`. -/
theorem le_convexHullFun_of_forall_finiteDiscrete {f : E → EReal} {b : E → ℝ}
    (h : ∀ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (z : Fin n → E),
      (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (b (∑ i, w i • z i) : EReal) ≤ ∑ i, (w i : EReal) * f (z i)) :
    ∀ x, (b x : EReal) ≤ convexHullFun f x := by
  have hbot : ∀ x, f x ≠ ⊥ := fun x hfx ↦ by
    have h1 := h 1 one_pos (fun _ ↦ 1) (fun _ ↦ x) (fun _ ↦ one_pos) (by simp)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul,
      EReal.coe_one, one_mul, hfx, le_bot_iff] at h1
    exact EReal.coe_ne_bot (b x) h1
  intro x
  refine le_convexHullFun_of_forall_convexComb hbot fun n hn w z hw hsum hbar ↦ ?_
  rw [← hbar]
  exact h n hn w z hw hsum

end ConvexHullFun

/-! ### 2. The Lower Semicontinuous Hull -/

section LscHull

variable {E : Type*} [TopologicalSpace E]

/-- The lower semicontinuous hull (epigraph closure) of an extended-real-valued function
`f : E → EReal`, defined pointwise by `x ↦ liminf f (𝓝 x)`. -/
@[expose] def lscHull (f : E → EReal) (x : E) : EReal :=
  liminf f (𝓝 x)

/-- Definitional unfolding of `ConvexAnalysis.lscHull`. -/
theorem lscHull_def (f : E → EReal) (x : E) : lscHull f x = liminf f (𝓝 x) :=
  rfl

/-- `lscHull f` is lower semicontinuous. -/
theorem lowerSemicontinuous_lscHull (f : E → EReal) : LowerSemicontinuous (lscHull f) := by
  have heq : lscHull f = fun x ↦ ⨆ s ∈ 𝓝 x, ⨅ y ∈ s, f y := by
    ext x
    rw [lscHull_def, liminf_eq_iSup_iInf]
  rw [heq]
  exact lowerSemicontinuous_iSup_nhds fun s ↦ ⨅ y ∈ s, f y

/-- The lower semicontinuous hull lies pointwise below `f`. -/
theorem lscHull_le (f : E → EReal) : lscHull f ≤ f := fun x ↦ by
  rw [lscHull_def, liminf_eq_iSup_iInf]
  exact iSup₂_le fun s hs ↦ iInf₂_le x (mem_of_mem_nhds hs)

/-- Every lower semicontinuous minorant of `f` lies pointwise below `lscHull f`. -/
theorem le_lscHull {f g : E → EReal} (hg : LowerSemicontinuous g) (hgf : g ≤ f) :
    g ≤ lscHull f := fun x ↦
  (hg.le_liminf x).trans (liminf_le_liminf (Eventually.of_forall hgf))

/-- `lscHull f` equals the pointwise supremum of all lower semicontinuous minorants of `f`. -/
theorem lscHull_eq_iSup (f : E → EReal) (x : E) :
    lscHull f x = ⨆ (g : E → EReal) (_ : LowerSemicontinuous g) (_ : g ≤ f), g x :=
  le_antisymm
    (le_iSup_of_le (lscHull f)
      (le_iSup_of_le (lowerSemicontinuous_lscHull f) (le_iSup_of_le (lscHull_le f) le_rfl)))
    (iSup_le fun _ ↦ iSup_le fun hg ↦ iSup_le fun hgf ↦ le_lscHull hg hgf x)

/-- A lower semicontinuous function equals its own lower semicontinuous hull. -/
theorem lscHull_eq_self_of_lowerSemicontinuous {f : E → EReal} (hf : LowerSemicontinuous f) :
    lscHull f = f :=
  le_antisymm (lscHull_le f) (le_lscHull hf le_rfl)

/-- Taking the lower semicontinuous hull is idempotent. -/
@[simp, grind =]
theorem lscHull_lscHull (f : E → EReal) : lscHull (lscHull f) = lscHull f :=
  lscHull_eq_self_of_lowerSemicontinuous (lowerSemicontinuous_lscHull f)

/-- Taking the lower semicontinuous hull is monotone in the function. -/
theorem lscHull_mono {f₁ f₂ : E → EReal} (h : f₁ ≤ f₂) : lscHull f₁ ≤ lscHull f₂ :=
  le_lscHull (lowerSemicontinuous_lscHull f₁) ((lscHull_le f₁).trans h)

/-- The real epigraph of `lscHull f` is the topological closure of the real epigraph of `f`. -/
theorem epigraph_lscHull_eq_closure (f : E → EReal) :
    {p : E × ℝ | lscHull f p.1 ≤ p.2} = closure {p : E × ℝ | f p.1 ≤ p.2} := by
  refine subset_antisymm ?_ ?_
  · rintro ⟨x, r⟩ hxr
    rw [mem_closure_iff_nhds]
    intro W hW
    rw [nhds_prod_eq] at hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hW
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    let t : ℝ := r + δ / 2
    have htV : t ∈ V := hδV (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [t, abs_of_pos (half_pos hδ), half_lt_self hδ])
    have hlt : lscHull f x < (t : EReal) :=
      lt_of_le_of_lt hxr (EReal.coe_lt_coe_iff.2 (by dsimp [t]; linarith))
    have hinf_lt : (⨅ y ∈ U, f y) < (t : EReal) := by
      refine lt_of_le_of_lt ?_ hlt
      rw [lscHull_def, liminf_eq_iSup_iInf]
      exact le_iSup₂_of_le U hU le_rfl
    obtain ⟨y, hyU, hfy⟩ := by
      simpa only [iInf_lt_iff] using hinf_lt
    exact ⟨(y, t), hUV ⟨hyU, htV⟩, hfy.le⟩
  · have hclosed : IsClosed {p : E × ℝ | lscHull f p.1 ≤ p.2} :=
      (lowerSemicontinuous_lscHull f).isClosed_epigraph.preimage
        (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    exact closure_minimal (fun p hp ↦ (lscHull_le f p.1).trans hp) hclosed

end LscHull

section LscHullTVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- In a real topological vector space, taking the lower semicontinuous hull preserves convexity
of the real epigraph. -/
theorem convex_epigraph_lscHull {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {p : E × ℝ | lscHull f p.1 ≤ p.2} := by
  rw [epigraph_lscHull_eq_closure]
  intro x hx y hy a b ha hb hab
  let ψ : (E × ℝ) → (E × ℝ) → (E × ℝ) := fun p q ↦ a • p + b • q
  have hcont : Continuous (Function.uncurry ψ) := by
    refine Continuous.add ?_ ?_
    · exact Continuous.prodMk ((continuous_fst.comp continuous_fst).const_smul a)
        ((continuous_snd.comp continuous_fst).const_smul a)
    · exact Continuous.prodMk ((continuous_fst.comp continuous_snd).const_smul b)
        ((continuous_snd.comp continuous_snd).const_smul b)
  exact map_mem_closure₂ (f := ψ) hcont hx hy fun _ hp _ hq ↦ hf hp hq ha hb hab

end LscHullTVS

/-! ### 3. The Closed Convex Hull -/

section ClconvFun

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The closed convex hull of an extended-real-valued function `f : E → EReal`, defined as
`lscHull (convexHullFun f)`. -/
@[expose] def clconvFun (f : E → EReal) (x : E) : EReal :=
  lscHull (convexHullFun f) x

/-- Definitional unfolding of `ConvexAnalysis.clconvFun`. -/
theorem clconvFun_def (f : E → EReal) (x : E) :
    clconvFun f x = lscHull (convexHullFun f) x :=
  rfl

/-- `clconvFun f` is lower semicontinuous. -/
theorem lowerSemicontinuous_clconvFun (f : E → EReal) : LowerSemicontinuous (clconvFun f) :=
  lowerSemicontinuous_lscHull (convexHullFun f)

/-- In a real topological vector space, the real epigraph of `clconvFun f` is convex. -/
theorem convex_epigraph_clconvFun [ContinuousAdd E] [ContinuousSMul ℝ E] (f : E → EReal) :
    Convex ℝ {p : E × ℝ | clconvFun f p.1 ≤ p.2} :=
  convex_epigraph_lscHull (convex_epigraph_convexHullFun f)

/-- `clconvFun f` lies pointwise below `convexHullFun f`. -/
theorem clconvFun_le_convexHullFun (f : E → EReal) : clconvFun f ≤ convexHullFun f :=
  lscHull_le (convexHullFun f)

/-- `clconvFun f` lies pointwise below `f`. -/
theorem clconvFun_le (f : E → EReal) : clconvFun f ≤ f :=
  (clconvFun_le_convexHullFun f).trans (convexHullFun_le f)

/-- Every lower semicontinuous minorant of `f` with convex real epigraph lies pointwise below
`clconvFun f`. -/
theorem le_clconvFun {f g : E → EReal}
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hgf : g ≤ f) : g ≤ clconvFun f :=
  le_lscHull hg_lsc (le_convexHullFun hg_conv hgf)

/-- Taking the closed convex hull is monotone in the function. -/
theorem clconvFun_mono {f₁ f₂ : E → EReal} (h : f₁ ≤ f₂) : clconvFun f₁ ≤ clconvFun f₂ :=
  lscHull_mono (convexHullFun_mono h)

/-- A lower semicontinuous function with convex real epigraph equals its own closed convex hull. -/
theorem clconvFun_eq_self {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f) :
    clconvFun f = f :=
  le_antisymm (clconvFun_le f) (le_clconvFun hf_conv hf_lsc le_rfl)

/-- In a real topological vector space, taking the closed convex hull is idempotent. -/
@[simp, grind =]
theorem clconvFun_clconvFun [ContinuousAdd E] [ContinuousSMul ℝ E] (f : E → EReal) :
    clconvFun (clconvFun f) = clconvFun f :=
  clconvFun_eq_self (convex_epigraph_clconvFun f) (lowerSemicontinuous_clconvFun f)

/-- In a real topological vector space, `clconvFun f` is the pointwise supremum of all lower
semicontinuous minorants of `f` with convex real epigraph. -/
theorem clconvFun_eq_iSup [ContinuousAdd E] [ContinuousSMul ℝ E] (f : E → EReal) (x : E) :
    clconvFun f x =
      ⨆ (g : E → EReal) (_ : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (_ : LowerSemicontinuous g)
        (_ : g ≤ f), g x :=
  le_antisymm
    (le_iSup_of_le (clconvFun f)
      (le_iSup_of_le (convex_epigraph_clconvFun f)
        (le_iSup_of_le (lowerSemicontinuous_clconvFun f) (le_iSup_of_le (clconvFun_le f) le_rfl))))
    (iSup_le fun _ ↦ iSup_le fun hg_conv ↦ iSup_le fun hg_lsc ↦ iSup_le fun hgf ↦
      le_clconvFun hg_conv hg_lsc hgf x)

/-- Any lower semicontinuous function lying below `convexHullFun f` also lies below
`clconvFun f`. -/
theorem le_clconvFun_of_le_convexHullFun_of_lowerSemicontinuous {f g : E → EReal}
    (hg_lsc : LowerSemicontinuous g) (hg : g ≤ convexHullFun f) :
    g ≤ clconvFun f :=
  le_lscHull hg_lsc hg

/-- Any continuous real-valued function `b : E → ℝ` lying below `convexHullFun f` also lies below
`clconvFun f`. -/
theorem coe_le_clconvFun_of_le_convexHullFun_of_continuous {f : E → EReal} {b : E → ℝ}
    (hb_cont : Continuous b) (hb : ∀ x, (b x : EReal) ≤ convexHullFun f x) :
    ∀ x, (b x : EReal) ≤ clconvFun f x :=
  le_clconvFun_of_le_convexHullFun_of_lowerSemicontinuous
    (continuous_coe_real_ereal.comp hb_cont).lowerSemicontinuous hb

end ClconvFun

/-! ### 4. Radial Continuity and Dense Agreement Extension -/

section RadialLimit

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- **Radial continuity of a closed convex function** (Rockafellar, Theorem 7.5): if
`f : E → EReal` has convex real epigraph, is lower semicontinuous, never takes `⊥`, and is finite
at `y₀`, then `f ((1 - t) • y + t • y₀)` converges to `f y` in `EReal` as `t → 0⁺`, for every
`y : E` (including when `f y = ⊤`). -/
theorem tendsto_lineMap_of_convex_lsc {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hf_bot : ∀ x, f x ≠ ⊥) {y₀ y : E} (hy₀ : f y₀ ≠ ⊤) :
    Tendsto (fun t : ℝ ↦ f ((1 - t) • y + t • y₀)) (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
  have hγ : Tendsto (fun t : ℝ ↦ (1 - t) • y + t • y₀) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hcont : Continuous fun t : ℝ ↦ (1 - t) • y + t • y₀ := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [tendsto_order]
  refine ⟨fun a ha ↦ hγ.eventually (hf_lsc y a ha), fun b hb ↦ ?_⟩
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_ne_top
  · rw [hy_top] at hb
    exact (not_top_lt hb).elim
  · let φ : ℝ → EReal := fun t ↦ (((1 - t) * (f y).toReal + t * (f y₀).toReal : ℝ) : EReal)
    have hφ_cont : Continuous φ :=
      continuous_coe_real_ereal.comp (by fun_prop)
    have hφ0 : φ 0 = f y := by
      simp [φ, EReal.coe_toReal hy_ne_top (hf_bot y)]
    have hφ_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < b := by
      have htend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (f y)) :=
        hφ0 ▸ (hφ_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact htend.eventually (Iio_mem_nhds hb)
    filter_upwards [hφ_lt, Ioo_mem_nhdsGT one_pos] with t ht_lt ht_Ioo
    have hle : f ((1 - t) • y + t • y₀) ≤ φ t :=
      le_coe_of_convex_epigraph hf_conv hy_ne_top hy₀ (sub_nonneg.2 ht_Ioo.2.le)
        ht_Ioo.1.le (sub_add_cancel 1 t)
    exact lt_of_le_of_lt hle ht_lt

end RadialLimit

section DenseAgreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, if `closure F` is convex, then the intrinsic
interior of `closure F` coincides with the intrinsic interior of `convexHull ℝ F`. -/
theorem intrinsicInterior_closure_eq_intrinsicInterior_convexHull {F : Set E}
    (hC_conv : Convex ℝ (closure F)) :
    intrinsicInterior ℝ (closure F) = intrinsicInterior ℝ (convexHull ℝ F) := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp
  set S : Set E := convexHull ℝ F
  have hS_conv : Convex ℝ S := convex_convexHull ℝ F
  have hS_ne : S.Nonempty := hF_ne.mono (subset_convexHull ℝ F)
  have hS_sub : S ⊆ closure F := convexHull_min subset_closure hC_conv
  have hcl : closure S = closure F :=
    subset_antisymm (closure_minimal hS_sub isClosed_closure)
      (closure_mono (subset_convexHull ℝ F))
  have hspan : affineSpan ℝ (closure F) = affineSpan ℝ S := by
    refine le_antisymm ?_ (affineSpan_mono ℝ hS_sub)
    exact affineSpan_le.2 (hcl ▸ closure_minimal (subset_affineSpan ℝ S)
      (affineSpan ℝ S).isClosed_of_finiteDimensional)
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let A := affineSpan ℝ S
  let V := A.direction
  let x₀A : A := ⟨x₀, subset_affineSpan ℝ S hx₀⟩
  let : Nonempty A := ⟨x₀A⟩
  let e : V ≃ₜ A := Homeomorph.vaddConst x₀A
  let φ : V → E := fun v ↦ (e v : E)
  have hφ_emb : Topology.IsClosedEmbedding φ :=
    (A.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal).comp e.isClosedEmbedding
  have hφ_range : range φ = (A : Set E) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact (e v).property
    · intro hz
      exact ⟨e.symm ⟨z, hz⟩, by simp [φ]⟩
  have hcl_pre : closure (φ ⁻¹' S) = φ ⁻¹' closure F := by
    have himg : φ '' (φ ⁻¹' S) = S := by
      rw [image_preimage_eq_iff, hφ_range]
      exact subset_affineSpan ℝ S
    have hcl_img : φ '' closure (φ ⁻¹' S) = closure F := by
      rw [← hφ_emb.closure_image_eq, himg, hcl]
    ext v
    constructor
    · intro hv
      exact hcl_img ▸ mem_image_of_mem φ hv
    · intro hv
      rw [← hcl_img] at hv
      obtain ⟨w, hw, hweq⟩ := hv
      exact hφ_emb.injective hweq ▸ hw
  have hU_conv : Convex ℝ (φ ⁻¹' S) := by
    have heq : φ ⁻¹' S = {v : V | x₀ + (v : E) ∈ S} := by
      ext v
      have hval : φ v = x₀ + (v : E) := by
        change ((v +ᵥ x₀A : A) : E) = x₀ + (v : E)
        rw [AffineSubspace.coe_vadd, vadd_eq_add, add_comm]
      simp [hval]
    rw [heq]
    exact convex_setOf_add_mem hS_conv
  have hU_int_ne : (interior (φ ⁻¹' S)).Nonempty := by
    have hri_ne : (intrinsicInterior ℝ S).Nonempty :=
      (intrinsicInterior_nonempty hS_conv).2 ⟨x₀, hx₀⟩
    obtain ⟨z, hz⟩ := hri_ne
    obtain ⟨zA, hzA, rfl⟩ := mem_intrinsicInterior.1 hz
    refine ⟨e.symm zA, ?_⟩
    have hpre : φ ⁻¹' S = e ⁻¹' ((↑) ⁻¹' S : Set A) := rfl
    rw [hpre]
    exact preimage_interior_subset_interior_preimage e.continuous (by simpa using hzA)
  have hint_eq : interior (φ ⁻¹' closure F) = interior (φ ⁻¹' S) := by
    rw [← hcl_pre]
    exact hU_conv.interior_closure_eq_interior_of_nonempty_interior hU_int_ne
  refine subset_antisymm ?_ (intrinsicInterior_mono_of_affineSpan_eq hS_sub hspan.symm)
  rintro x ⟨y, hy, rfl⟩
  have hy_mem : (y : E) ∈ A := by
    change (y : E) ∈ affineSpan ℝ S
    rw [← hspan]
    exact y.property
  let yS : A := ⟨(y : E), hy_mem⟩
  have hyS : yS ∈ interior ((↑) ⁻¹' closure F : Set A) := by
    have hmem_nhds : ((↑) ⁻¹' closure F : Set A) ∈ 𝓝 yS := by
      have hsub : ((↑) ⁻¹' closure F : Set (affineSpan ℝ (closure F))) ∈ 𝓝 y :=
        mem_interior_iff_mem_nhds.1 hy
      rw [mem_nhds_subtype] at hsub ⊢
      obtain ⟨t, ht, htsub⟩ := hsub
      refine ⟨t, ht, fun z hz ↦ ?_⟩
      have hz' : (z : E) ∈ affineSpan ℝ (closure F) := by
        rw [hspan]
        exact z.property
      exact htsub (a := ⟨z.val, hz'⟩) hz
    exact mem_interior_iff_mem_nhds.2 hmem_nhds
  have hy_in_int : e.symm yS ∈ interior (φ ⁻¹' S) := by
    rw [← hint_eq]
    have hpre : φ ⁻¹' closure F = e ⁻¹' ((↑) ⁻¹' closure F : Set A) := rfl
    rw [hpre]
    exact preimage_interior_subset_interior_preimage e.continuous (by simpa using hyS)
  have hy_int_S : yS ∈ interior ((↑) ⁻¹' S : Set A) := by
    have hpre : φ ⁻¹' S = e ⁻¹' ((↑) ⁻¹' S : Set A) := rfl
    rw [hpre] at hy_in_int
    have hopen : IsOpen (e '' interior (e ⁻¹' ((↑) ⁻¹' S : Set A))) :=
      e.isOpenMap _ isOpen_interior
    have hsub' : e '' interior (e ⁻¹' ((↑) ⁻¹' S : Set A)) ⊆ ((↑) ⁻¹' S : Set A) := by
      rintro z ⟨u, hu, rfl⟩
      have hu' : u ∈ e ⁻¹' ((↑) ⁻¹' S : Set A) := interior_subset hu
      exact hu'
    exact interior_maximal hsub' hopen ⟨e.symm yS, hy_in_int, e.apply_symm_apply yS⟩
  exact mem_intrinsicInterior.2 ⟨yS, hy_int_S, rfl⟩

/-- In a finite-dimensional real normed space, if `closure F` is convex, then
`intrinsicInterior ℝ (closure F) ⊆ convexHull ℝ F`. -/
theorem intrinsicInterior_closure_subset_convexHull {F : Set E}
    (hC_conv : Convex ℝ (closure F)) :
    intrinsicInterior ℝ (closure F) ⊆ convexHull ℝ F :=
  (intrinsicInterior_closure_eq_intrinsicInterior_convexHull hC_conv).le.trans
    intrinsicInterior_subset

/-- If `F : Set E` sits in a finite-dimensional real normed space, then
`F ∩ intrinsicInterior ℝ (closure F)` is dense in `intrinsicInterior ℝ (closure F)`. -/
private lemma intrinsicInterior_closure_subset_closure_inter (F : Set E) :
    intrinsicInterior ℝ (closure F) ⊆ closure (F ∩ intrinsicInterior ℝ (closure F)) := by
  rintro x ⟨y, hy, rfl⟩
  let A := affineSpan ℝ (closure F)
  have hFA : F ⊆ (A : Set E) := subset_closure.trans (subset_affineSpan ℝ (closure F))
  have hclA : closure ((↑) ⁻¹' F : Set A) = ((↑) ⁻¹' closure F : Set A) := by
    have hemb : Topology.IsClosedEmbedding ((↑) : A → E) :=
      A.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    have himg : ((↑) : A → E) '' ((↑) ⁻¹' F : Set A) = F := by
      rw [image_preimage_eq_iff, Subtype.range_coe]
      exact hFA
    have hcl_img : ((↑) : A → E) '' closure ((↑) ⁻¹' F : Set A) = closure F := by
      rw [← hemb.closure_image_eq, himg]
    ext z
    constructor
    · intro hz
      exact hcl_img ▸ mem_image_of_mem _ hz
    · intro hz
      rw [← hcl_img] at hz
      obtain ⟨w, hw, hweq⟩ := hz
      exact Subtype.ext hweq ▸ hw
  have hy_cl : y ∈ closure (interior ((↑) ⁻¹' closure F : Set A) ∩ ((↑) ⁻¹' F : Set A)) := by
    have hy_in : y ∈ interior ((↑) ⁻¹' closure F : Set A) ∩ closure ((↑) ⁻¹' F : Set A) :=
      ⟨hy, hclA.symm ▸ interior_subset hy⟩
    exact isOpen_interior.inter_closure hy_in
  have hsub : ((↑) : A → E) '' (interior ((↑) ⁻¹' closure F : Set A) ∩ ((↑) ⁻¹' F : Set A)) ⊆
      F ∩ intrinsicInterior ℝ (closure F) := by
    rintro _ ⟨z, ⟨hz_int, hz_F⟩, rfl⟩
    exact ⟨hz_F, ⟨z, hz_int, rfl⟩⟩
  exact closure_mono hsub
    (image_closure_subset_closure_image continuous_subtypeVal (mem_image_of_mem _ hy_cl))

/-- **Dense agreement extension for closed convex functions**: in a finite-dimensional real normed
space, if two lower semicontinuous functions `f, g : E → EReal` with convex real epigraphs never
take `⊥` and agree and are finite on a set `F` whose closure is convex, then `f` and `g` agree on
all of `closure F`. -/
theorem eqOn_of_eqOn_dense_convex
    {f g : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg_lsc : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_bot : ∀ x, g x ≠ ⊥)
    {F : Set E}
    (hC_conv : Convex ℝ (closure F))
    (hF_eq : ∀ y ∈ F, f y = g y ∧ f y ≠ ⊤) :
    ∀ y ∈ closure F, f y = g y := by
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp
  set C : Set E := closure F
  set S : Set E := convexHull ℝ F
  have hC_ne : C.Nonempty := hF_ne.mono subset_closure
  have hf_dom : S ⊆ {x | f x ≠ ⊤} :=
    convexHull_min (fun y hy ↦ (hF_eq y hy).2) (convex_setOf_ne_top hf_conv)
  have hg_dom : S ⊆ {x | g x ≠ ⊤} :=
    convexHull_min (fun y hy ↦ by
      change g y ≠ ⊤
      rw [← (hF_eq y hy).1]
      exact (hF_eq y hy).2) (convex_setOf_ne_top hg_conv)
  have hf_convOn : ConvexOn ℝ S fun x ↦ (f x).toReal :=
    (convexOn_toReal hf_conv hf_bot).subset hf_dom (convex_convexHull ℝ F)
  have hg_convOn : ConvexOn ℝ S fun x ↦ (g x).toReal :=
    (convexOn_toReal hg_conv hg_bot).subset hg_dom (convex_convexHull ℝ F)
  have hri_eq : intrinsicInterior ℝ C = intrinsicInterior ℝ S :=
    intrinsicInterior_closure_eq_intrinsicInterior_convexHull hC_conv
  have hf_cont : ContinuousOn (fun x ↦ (f x).toReal) (intrinsicInterior ℝ C) :=
    hri_eq ▸ hf_convOn.continuousOn_intrinsicInterior
  have hg_cont : ContinuousOn (fun x ↦ (g x).toReal) (intrinsicInterior ℝ C) :=
    hri_eq ▸ hg_convOn.continuousOn_intrinsicInterior
  have hri_sub_S : intrinsicInterior ℝ C ⊆ S :=
    hri_eq.le.trans intrinsicInterior_subset
  have h_eq_ri : ∀ x ∈ intrinsicInterior ℝ C, f x = g x := fun x hx ↦ by
    have hx_cl : x ∈ closure (F ∩ intrinsicInterior ℝ C) :=
      intrinsicInterior_closure_subset_closure_inter F hx
    have : (𝓝[F ∩ intrinsicInterior ℝ C] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hx_cl
    have htf : Tendsto (fun z ↦ (f z).toReal) (𝓝[F ∩ intrinsicInterior ℝ C] x)
        (𝓝 (f x).toReal) :=
      (hf_cont x hx).mono_left (nhdsWithin_mono x inter_subset_right)
    have htg : Tendsto (fun z ↦ (g z).toReal) (𝓝[F ∩ intrinsicInterior ℝ C] x)
        (𝓝 (g x).toReal) :=
      (hg_cont x hx).mono_left (nhdsWithin_mono x inter_subset_right)
    have htf' : Tendsto (fun z ↦ (g z).toReal) (𝓝[F ∩ intrinsicInterior ℝ C] x)
        (𝓝 (f x).toReal) :=
      htf.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ congrArg EReal.toReal (hF_eq z hz.1).1)
    have hreal : (f x).toReal = (g x).toReal := tendsto_nhds_unique htf' htg
    rw [← EReal.coe_toReal (hf_dom (hri_sub_S hx)) (hf_bot x),
      ← EReal.coe_toReal (hg_dom (hri_sub_S hx)) (hg_bot x), hreal]
  obtain ⟨y₀, hy₀⟩ := hC_ne.intrinsicInterior hC_conv
  have hf_y₀ : f y₀ ≠ ⊤ := hf_dom (hri_sub_S hy₀)
  have hg_y₀ : g y₀ ≠ ⊤ := hg_dom (hri_sub_S hy₀)
  intro y hy
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • y + t • y₀ ∈ intrinsicInterior ℝ C := fun t ht ↦ by
    have hmem : (1 - t) • y + t • y₀ ∈ openSegment ℝ y₀ y :=
      ⟨t, 1 - t, ht.1, sub_pos.2 ht.2, add_sub_cancel t 1, add_comm _ _⟩
    exact hC_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hy₀ (subset_intrinsicClosure hy) hmem
  have htf := tendsto_lineMap_of_convex_lsc hf_conv hf_lsc hf_bot (y := y) hf_y₀
  have htg := tendsto_lineMap_of_convex_lsc hg_conv hg_lsc hg_bot (y := y) hg_y₀
  have htf' : Tendsto (fun t : ℝ ↦ g ((1 - t) • y + t • y₀)) (𝓝[>] (0 : ℝ)) (𝓝 (f y)) :=
    htf.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun t ht ↦ h_eq_ri _ (hseg t ht))
  exact tendsto_nhds_unique htf' htg

end DenseAgreement

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity and strict separation witness for `convexHullFun`: on `ℝ`, the two-point dip
function taking `0` at `0` and `2` and `1` elsewhere has convex hull `0` at `1`, strictly below
its value `1`. -/
private theorem convexHullFun_lt_self_witness :
    let f : ℝ → EReal := fun x ↦ if x = 0 ∨ x = 2 then (0 : EReal) else (1 : EReal)
    convexHullFun f 1 = 0 ∧ convexHullFun f 1 < f 1 := by
  intro f
  have hbot : ∀ x, f x ≠ ⊥ := fun x ↦ by
    dsimp [f]
    by_cases hx : x = 0 ∨ x = 2
    · rw [ite_eq_left hx]
      exact EReal.coe_ne_bot 0
    · rw [ite_eq_right hx]
      exact EReal.coe_ne_bot 1
  have hge : (0 : EReal) ≤ convexHullFun f 1 := by
    have hle : (fun _ : ℝ ↦ (0 : EReal)) ≤ f := fun x ↦ by
      dsimp [f]
      by_cases hx : x = 0 ∨ x = 2
      · rw [ite_eq_left hx]
      · rw [ite_eq_right hx]
        exact EReal.coe_le_coe_iff.2 zero_le_one
    have hconv : Convex ℝ {p : ℝ × ℝ | (0 : EReal) ≤ p.2} := by
      have hepi : {p : ℝ × ℝ | (0 : EReal) ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
        ext ⟨x, r⟩
        simp
      rw [hepi]
      exact convex_univ.prod (convex_Ici 0)
    exact le_convexHullFun hconv hle 1
  have hle : convexHullFun f 1 ≤ 0 := by
    rw [convexHullFun_eq_iInf_convexComb hbot]
    refine iInf_le_of_le 2 (iInf_le_of_le (by norm_num)
      (iInf_le_of_le (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (iInf_le_of_le ![0, 2]
          (iInf_le_of_le (fun _ ↦ by norm_num)
            (iInf_le_of_le (by norm_num)
              (iInf_le_of_le (by simp [Fin.sum_univ_two]) ?_))))))
    simp [f]
  have heq : convexHullFun f 1 = 0 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [heq]
  have hf1 : f 1 = 1 := by
    dsimp [f]
    rw [ite_eq_right (by norm_num)]
  rw [hf1]
  exact EReal.coe_lt_coe_iff.2 zero_lt_one

/-- Strict separation witness between `clconvFun` and `convexHullFun`: on `ℝ`, the convex indicator
of the open half-line `(0, ∞)` equals its own convex hull, so `convexHullFun f 0 = ⊤`, whereas its
closed convex hull satisfies `clconvFun f 0 = 0 < ⊤`. -/
private theorem clconvFun_lt_convexHullFun_witness :
    let f : ℝ → EReal := fun x ↦ if 0 < x then (0 : EReal) else ⊤
    Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧
      convexHullFun f 0 = ⊤ ∧ clconvFun f 0 = 0 ∧ clconvFun f 0 < convexHullFun f 0 := by
  intro f
  have hconv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
    have hepi : {p : ℝ × ℝ | f p.1 ≤ p.2} = Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
      ext ⟨x, r⟩
      by_cases hx : 0 < x <;> simp [f, hx, EReal.coe_nonneg]
    rw [hepi]
    exact (convex_Ioi 0).prod (convex_Ici 0)
  have hch : convexHullFun f = f := convexHullFun_eq_self_of_convex hconv
  have hch0 : convexHullFun f 0 = ⊤ := by simp [hch, f]
  have hcl_ge : (0 : EReal) ≤ clconvFun f 0 := by
    have hconst : (fun _ : ℝ ↦ (0 : EReal)) ≤ f := fun x ↦ by
      by_cases hx : 0 < x <;> simp [f, hx]
    have h0_conv : Convex ℝ {p : ℝ × ℝ | (0 : EReal) ≤ p.2} := by
      have hepi : {p : ℝ × ℝ | (0 : EReal) ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
        ext ⟨x, r⟩
        simp [EReal.coe_nonneg]
      rw [hepi]
      exact convex_univ.prod (convex_Ici 0)
    exact le_clconvFun h0_conv lowerSemicontinuous_const hconst 0
  have hcl_le : clconvFun f 0 ≤ 0 := by
    rw [clconvFun_def, hch, lscHull_def, liminf_eq_iSup_iInf]
    refine iSup₂_le fun s hs ↦ ?_
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hs
    have hmem : δ / 2 ∈ s := hδs (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    refine iInf₂_le_of_le (δ / 2) hmem ?_
    have hpos : 0 < δ / 2 := half_pos hδ
    simp [f, hpos]
  have hcl0 : clconvFun f 0 = 0 := le_antisymm hcl_le hcl_ge
  exact ⟨hconv, hch0, hcl0, by rw [hcl0, hch0]; exact EReal.coe_lt_top 0⟩

/-- Non-vacuity witness for `eqOn_of_eqOn_dense_convex` and boundary computation of `clconvFun`:
for `h(x) = x ^ 2` on `(0, 1)` and `⊤` elsewhere, `clconvFun h` agrees with `x ↦ (x ^ 2 : EReal)`
on all of `[0, 1]`, including the boundary points `0` and `1`. -/
theorem clconvFun_openUnitSquare_eq_on_Icc :
    let h : ℝ → EReal := fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then ((x ^ 2 : ℝ) : EReal) else ⊤
    ∀ y ∈ Icc (0 : ℝ) 1, clconvFun h y = ((y ^ 2 : ℝ) : EReal) := by
  intro h
  let g : ℝ → EReal := fun x ↦ if x ∈ Icc (0 : ℝ) 1 then ((x ^ 2 : ℝ) : EReal) else ⊤
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
    have hepi : {p : ℝ × ℝ | g p.1 ≤ p.2} =
        {p : ℝ × ℝ | (if p.1 ∈ Icc (0 : ℝ) 1 then ((p.1 ^ 2 : ℝ) : EReal) else ⊤) ≤ p.2} := rfl
    rw [hepi]
    exact convexOn_iff_convex_epigraph_ite.1
      ((convexOn_pow (𝕜 := ℝ) 2).subset Icc_subset_Ici_self (convex_Icc 0 1))
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | bot =>
      have : g ⁻¹' Iic ⊥ = ∅ := by
        ext x
        change g x ≤ ⊥ ↔ False
        dsimp [g]
        by_cases hx : x ∈ Icc (0 : ℝ) 1
        · rw [ite_eq_left hx]
          simp only [iff_false, not_le, bot_lt_iff_ne_bot]
          exact EReal.coe_ne_bot _
        · rw [ite_eq_right (fun h ↦ (hx h).elim)]
          simp
      rw [this]
      exact isClosed_empty
    | top =>
      simp
    | coe r =>
      have : g ⁻¹' Iic (r : EReal) = Icc (0 : ℝ) 1 ∩ {x : ℝ | x ^ 2 ≤ r} := by
        ext x
        change g x ≤ (r : EReal) ↔ x ∈ Icc (0 : ℝ) 1 ∧ x ^ 2 ≤ r
        dsimp [g]
        by_cases hx : x ∈ Icc (0 : ℝ) 1
        · rw [ite_eq_left hx]
          rw [EReal.coe_le_coe_iff]
          simp [hx]
        · rw [ite_eq_right (fun h ↦ (hx h).elim)]
          simp [hx]
      rw [this]
      exact isClosed_Icc.inter (isClosed_le (continuous_pow 2) continuous_const)
  have hg_bot : ∀ x, g x ≠ ⊥ := fun x ↦ by
    dsimp [g]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [ite_eq_left hx]
      exact EReal.coe_ne_bot _
    · rw [ite_eq_right (fun h ↦ (hx h).elim)]
      exact top_ne_bot
  have hg_le_h : g ≤ h := fun x ↦ by
    dsimp [g, h]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [ite_eq_left (Ioo_subset_Icc_self hx), ite_eq_left hx]
    · rw [ite_eq_right (fun hmem ↦ (hx hmem).elim)]
      exact le_top
  have hg_le_cl : g ≤ clconvFun h := le_clconvFun hg_conv hg_lsc hg_le_h
  have hcl_bot : ∀ x, clconvFun h x ≠ ⊥ := fun x hbot ↦
    hg_bot x (le_bot_iff.1 ((hg_le_cl x).trans_eq hbot))
  have hF_eq : ∀ y ∈ Ioo (0 : ℝ) 1, clconvFun h y = g y ∧ clconvFun h y ≠ ⊤ := fun y hy ↦ by
    have hhy : h y = g y := by
      dsimp [h, g]
      rw [ite_eq_left hy, ite_eq_left (Ioo_subset_Icc_self hy)]
    have heq : clconvFun h y = g y :=
      le_antisymm ((clconvFun_le h y).trans_eq hhy) (hg_le_cl y)
    refine ⟨heq, ?_⟩
    rw [heq]
    dsimp [g]
    rw [ite_eq_left (Ioo_subset_Icc_self hy)]
    exact EReal.coe_ne_top _
  have hcl_F : closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
  have heq_Icc : ∀ y ∈ closure (Ioo (0 : ℝ) 1), clconvFun h y = g y :=
    eqOn_of_eqOn_dense_convex (convex_epigraph_clconvFun h) hg_conv
      (lowerSemicontinuous_clconvFun h) hg_lsc hcl_bot hg_bot
      (hcl_F ▸ convex_Icc 0 1) hF_eq
  intro y hy
  have hy_eq : clconvFun h y = g y := heq_Icc y (hcl_F.symm ▸ hy)
  rw [hy_eq]
  dsimp [g]
  rw [ite_eq_left hy]

/-- Sharpness witness for `eqOn_of_eqOn_dense_convex`: dropping lower semicontinuity makes the
extension fail on `closure (Ioo 0 1) = Icc 0 1`, since the convex indicators of `[0, 1]` and
`(0, 1)` satisfy every other hypothesis yet differ at `0`. -/
theorem eqOn_of_eqOn_dense_convex_sharp_lsc :
    let F : Set ℝ := Ioo (0 : ℝ) 1
    let f : ℝ → EReal := fun x ↦ if x ∈ Icc (0 : ℝ) 1 then (0 : EReal) else ⊤
    let g : ℝ → EReal := fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then (0 : EReal) else ⊤
    Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧
      Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧
      LowerSemicontinuous f ∧
      (∀ x, f x ≠ ⊥) ∧
      (∀ x, g x ≠ ⊥) ∧
      Convex ℝ (closure F) ∧
      (∀ y ∈ F, f y = g y ∧ f y ≠ ⊤) ∧
      ¬ LowerSemicontinuous g ∧
      (0 : ℝ) ∈ closure F ∧
      f 0 ≠ g 0 := by
  intro F f g
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} := by
    have hepi : {p : ℝ × ℝ | f p.1 ≤ p.2} = Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) := by
      ext ⟨x, r⟩
      change f x ≤ (r : EReal) ↔ x ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ r
      dsimp [f]
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [ite_eq_left hx]
        simp [hx, EReal.coe_nonneg]
      · rw [ite_eq_right (fun h ↦ (hx h).elim)]
        simp [hx]
    rw [hepi]
    exact (convex_Icc 0 1).prod (convex_Ici 0)
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
    have hepi : {p : ℝ × ℝ | g p.1 ≤ p.2} = Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) := by
      ext ⟨x, r⟩
      change g x ≤ (r : EReal) ↔ x ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ r
      dsimp [g]
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [ite_eq_left hx]
        simp [hx, EReal.coe_nonneg]
      · rw [ite_eq_right (fun h ↦ (hx h).elim)]
        simp [hx]
    rw [hepi]
    exact (convex_Ioo 0 1).prod (convex_Ici 0)
  have hf_lsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | bot =>
      have : f ⁻¹' Iic ⊥ = ∅ := by
        ext x
        change f x ≤ ⊥ ↔ False
        dsimp [f]
        by_cases hx : x ∈ Icc (0 : ℝ) 1
        · rw [ite_eq_left hx]
          simp
        · rw [ite_eq_right (fun h ↦ (hx h).elim)]
          simp
      rw [this]
      exact isClosed_empty
    | top => simp
    | coe r =>
      by_cases hr : 0 ≤ r
      · have : f ⁻¹' Iic (r : EReal) = Icc (0 : ℝ) 1 := by
          ext x
          change f x ≤ (r : EReal) ↔ x ∈ Icc (0 : ℝ) 1
          dsimp [f]
          by_cases hx : x ∈ Icc (0 : ℝ) 1
          · rw [ite_eq_left hx]
            simp [hx, hr]
          · rw [ite_eq_right (fun h ↦ (hx h).elim)]
            simp [hx]
        rw [this]
        exact isClosed_Icc
      · have : f ⁻¹' Iic (r : EReal) = ∅ := by
          ext x
          change f x ≤ (r : EReal) ↔ False
          dsimp [f]
          by_cases hx : x ∈ Icc (0 : ℝ) 1
          · rw [ite_eq_left hx]
            simp [hr]
          · rw [ite_eq_right (fun h ↦ (hx h).elim)]
            simp
        rw [this]
        exact isClosed_empty
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ by
    dsimp [f]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [ite_eq_left hx]
      exact EReal.coe_ne_bot 0
    · rw [ite_eq_right (fun h ↦ (hx h).elim)]
      exact top_ne_bot
  have hg_bot : ∀ x, g x ≠ ⊥ := fun x ↦ by
    dsimp [g]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [ite_eq_left hx]
      exact EReal.coe_ne_bot 0
    · rw [ite_eq_right (fun h ↦ (hx h).elim)]
      exact top_ne_bot
  have hcl_F : closure F = Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
  have hC_conv : Convex ℝ (closure F) := hcl_F ▸ convex_Icc 0 1
  have hF_eq : ∀ y ∈ F, f y = g y ∧ f y ≠ ⊤ := fun y hy ↦ by
    dsimp [f, g]
    rw [ite_eq_left (Ioo_subset_Icc_self hy), ite_eq_left hy]
    exact ⟨rfl, EReal.coe_ne_top 0⟩
  have h0_mem : (0 : ℝ) ∈ closure F := by
    rw [hcl_F]
    exact ⟨le_rfl, zero_le_one⟩
  have hne : f 0 ≠ g 0 := by
    have hf0 : f 0 = 0 := by
      dsimp [f]
      rw [ite_eq_left ⟨le_rfl, zero_le_one⟩]
    have hg0 : g 0 = ⊤ := by
      dsimp [g]
      rw [ite_eq_right (fun h ↦ lt_irrefl 0 h.1)]
    rw [hf0, hg0]
    exact EReal.coe_ne_top 0
  have hg_not_lsc : ¬ LowerSemicontinuous g := fun hg_lsc ↦
    hne (eqOn_of_eqOn_dense_convex hf_conv hg_conv hf_lsc hg_lsc hf_bot hg_bot hC_conv hF_eq 0
      h0_mem)
  exact ⟨hf_conv, hg_conv, hf_lsc, hf_bot, hg_bot, hC_conv, hF_eq, hg_not_lsc, h0_mem, hne⟩

end Witnesses

end ConvexAnalysis
