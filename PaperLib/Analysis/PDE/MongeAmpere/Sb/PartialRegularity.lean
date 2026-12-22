/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartPullback
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Local `C^{k,α}` regularity algebra, partial-derivative assembly, and global patching

Reusable higher-regularity infrastructure for bootstrapping `C^{2,α}` solutions of linear elliptic
PDEs and Monge–Ampère equations to `C^{3,α}` and `C^{4,α}` on bounded convex open sets:

1. **`LocalCkHolder`**: predicate packaging `ContDiffOn ℝ k f W`, uniform derivative bounds `≤ B`
   through order `k`, and `HolderOnWith K α (iteratedFDeriv ℝ k f) W`.
2. **Order shifting & partial-derivative assembly**:
   - `LocalCkHolder.fderiv` and `LocalCkHolder.of_fderiv`: move between `f` at order `k + 1` and
     `fderiv ℝ f` at order `k` on an open set.
   - `LocalCkHolder.of_partials`: assemble `LocalCkHolder (k + 1)` from `LocalCkHolder k` of all
     coordinate partial derivatives `x ↦ fderiv ℝ f x (e_j)`.
3. **Closed algebra for all orders `k : ℕ`** on bounded convex open sets:
   - `LocalCkHolder.bilin` / `LocalCkHolder.mul`: bilinear products (`*`, `•`, CLM apply/comp) with
     explicit polynomial bounds `bilinBound` independent of the functions.
   - `LocalCkHolder.inv`: scalar reciprocals when `|f x| ≥ c > 0` with explicit bounds `invBound`.
   - `LocalCkHolder.comp`: composition `f ∘ Φ` with explicit bounds `compBound`.
4. **Global patching** (`exists_domainCkHolder_of_local_cover`): patches local `LocalCkHolder k α`
   bounds on a finite open cover of `closure Ω` into a global `DomainCkHolderSpace k α` element
   with an explicit norm bound linear in `(B, K)`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure)
open Filter Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ## Section 1: `LocalCkHolder` predicate and linear combinators -/

section Basic

/-- Local `C^{k,α}` regularity of `f : E → F` on `W ⊆ E` with uniform derivative bound `B` through
order `k` and `α`-Hölder constant `K` for `iteratedFDeriv ℝ k f` on `W`. -/
structure LocalCkHolder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α B K : ℝ≥0) (f : E → F) (W : Set E) : Prop where
  /-- `k`-fold continuous differentiability on `W`. -/
  contDiffOn : ContDiffOn ℝ k f W
  /-- Uniform bound `≤ B` on `‖iteratedFDeriv ℝ r f x‖` for all `r ≤ k` and `x ∈ W`. -/
  norm_le : ∀ r ≤ k, ∀ x ∈ W, ‖iteratedFDeriv ℝ r f x‖ ≤ B
  /-- `α`-Hölder bound `≤ K` for `iteratedFDeriv ℝ k f` on `W`. -/
  holder : HolderOnWith K α (iteratedFDeriv ℝ k f) W

@[simp]
theorem localCkHolder_empty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α B K : ℝ≥0) (f : E → F) :
    LocalCkHolder k α B K f ∅ :=
  ⟨contDiffOn_empty, fun _ _ _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩

namespace LocalCkHolder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem mono {k : ℕ} {α B B' K K' : ℝ≥0} {f : E → F} {W W' : Set E}
    (hf : LocalCkHolder k α B K f W) (hW : W' ⊆ W) (hB : B ≤ B') (hK : K ≤ K') :
    LocalCkHolder k α B' K' f W' where
  contDiffOn := hf.contDiffOn.mono hW
  norm_le := fun r hr x hx ↦ (hf.norm_le r hr x (hW hx)).trans (by exact_mod_cast hB)
  holder := (hf.holder.mono hW).mono_const hK

theorem congr {k : ℕ} {α B K : ℝ≥0} {f g : E → F} {W : Set E} (hW : IsOpen W)
    (hf : LocalCkHolder k α B K f W) (hfg : EqOn g f W) :
    LocalCkHolder k α B K g W := by
  have heq : ∀ r x, x ∈ W → iteratedFDeriv ℝ r g x = iteratedFDeriv ℝ r f x := fun r x hx ↦ by
    have hev : g =ᶠ[𝓝 x] f := Filter.eventually_of_mem (hW.mem_nhds hx) hfg
    exact (hev.iteratedFDeriv ℝ r).eq_of_nhds
  exact
    { contDiffOn := hf.contDiffOn.congr hfg
      norm_le := fun r hr x hx ↦ by rw [heq r x hx]; exact hf.norm_le r hr x hx
      holder := holderOnWith_congr hf.holder fun x hx ↦ heq k x hx }

theorem const (k : ℕ) (α : ℝ≥0) (c : F) (W : Set E) :
    LocalCkHolder k α ‖c‖₊ 0 (fun _ ↦ c) W where
  contDiffOn := contDiffOn_const
  norm_le := fun r _ x _ ↦ by
    cases r with
    | zero => simp
    | succ r' => simp [iteratedFDeriv_succ_const]
  holder := HolderOnWith.of_dist_le fun x _ y _ ↦ by
    cases k with
    | zero =>
      have h0 : iteratedFDeriv ℝ 0 (fun _ : E ↦ c) x = iteratedFDeriv ℝ 0 (fun _ : E ↦ c) y := by
        ext m
        simp
      simp [h0]
    | succ k' => simp [iteratedFDeriv_succ_const]

theorem of_domainCkHolder {k : ℕ} {α : ℝ≥0} {U : Opens E} (u : DomainCkHolderSpace k α U F) :
    LocalCkHolder k α ‖u‖₊ ‖u‖₊ u.toAmbientFun (U : Set E) where
  contDiffOn := u.contDiffOn
  norm_le := fun _ hr _ hx ↦ u.norm_iteratedFDeriv_apply_le hr hx
  holder := u.holderOnWith_iteratedFDeriv

theorem add {k : ℕ} {α B₁ K₁ B₂ K₂ : ℝ≥0} {f g : E → F} {W : Set E} (hW : IsOpen W)
    (hf : LocalCkHolder k α B₁ K₁ f W) (hg : LocalCkHolder k α B₂ K₂ g W) :
    LocalCkHolder k α (B₁ + B₂) (K₁ + K₂) (fun x ↦ f x + g x) W := by
  have hiter : ∀ r ≤ k, ∀ x ∈ W,
      iteratedFDeriv ℝ r (fun y ↦ f y + g y) x =
        iteratedFDeriv ℝ r f x + iteratedFDeriv ℝ r g x := fun r hr x hx ↦ by
    have hfr : ContDiffAt ℝ r f x :=
      (hf.contDiffOn.of_le (by exact_mod_cast hr)).contDiffAt (hW.mem_nhds hx)
    have hgr : ContDiffAt ℝ r g x :=
      (hg.contDiffOn.of_le (by exact_mod_cast hr)).contDiffAt (hW.mem_nhds hx)
    exact iteratedFDeriv_add_apply hfr hgr
  refine ⟨hf.contDiffOn.add hg.contDiffOn, fun r hr x hx ↦ ?_,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [hiter r hr x hx]
    push_cast
    exact (norm_add_le _ _).trans (add_le_add (hf.norm_le r hr x hx) (hg.norm_le r hr x hx))
  · rw [dist_eq_norm, hiter k le_rfl x hx, hiter k le_rfl y hy]
    have hsplit : (iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x) -
        (iteratedFDeriv ℝ k f y + iteratedFDeriv ℝ k g y) =
        (iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y) +
        (iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y) := by abel
    rw [hsplit]
    have h1 := hf.holder.dist_le hx hy
    have h2 := hg.holder.dist_le hx hy
    rw [dist_eq_norm] at h1 h2
    push_cast
    calc ‖(iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y) +
            (iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y)‖
        ≤ ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ +
            ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ := norm_add_le _ _
      _ ≤ (K₁ : ℝ) * dist x y ^ (α : ℝ) + (K₂ : ℝ) * dist x y ^ (α : ℝ) := add_le_add h1 h2
      _ = ((K₁ : ℝ) + (K₂ : ℝ)) * dist x y ^ (α : ℝ) := by ring

theorem neg {k : ℕ} {α B K : ℝ≥0} {f : E → F} {W : Set E} (hf : LocalCkHolder k α B K f W) :
    LocalCkHolder k α B K (fun x ↦ -f x) W where
  contDiffOn := hf.contDiffOn.neg
  norm_le := fun r hr x hx ↦ by
    change ‖iteratedFDeriv ℝ r (-f) x‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hf.norm_le r hr x hx
  holder := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    change dist (iteratedFDeriv ℝ k (-f) x) (iteratedFDeriv ℝ k (-f) y) ≤ _
    rw [iteratedFDeriv_neg_apply, iteratedFDeriv_neg_apply, dist_neg_neg]
    exact hf.holder.dist_le hx hy

theorem sub {k : ℕ} {α B₁ K₁ B₂ K₂ : ℝ≥0} {f g : E → F} {W : Set E} (hW : IsOpen W)
    (hf : LocalCkHolder k α B₁ K₁ f W) (hg : LocalCkHolder k α B₂ K₂ g W) :
    LocalCkHolder k α (B₁ + B₂) (K₁ + K₂) (fun x ↦ f x - g x) W := by
  simpa only [sub_eq_add_neg] using hf.add hW hg.neg

theorem const_smul {k : ℕ} {α B K : ℝ≥0} {f : E → F} {W : Set E} (hW : IsOpen W) (c : ℝ)
    (hf : LocalCkHolder k α B K f W) :
    LocalCkHolder k α (‖c‖₊ * B) (‖c‖₊ * K) (fun x ↦ c • f x) W := by
  have hiter : ∀ r ≤ k, ∀ x ∈ W,
      iteratedFDeriv ℝ r (fun y ↦ c • f y) x = c • iteratedFDeriv ℝ r f x := fun r hr x hx ↦
    iteratedFDeriv_const_smul_apply'
      ((hf.contDiffOn.of_le (by exact_mod_cast hr)).contDiffAt (hW.mem_nhds hx))
  refine ⟨contDiffOn_const.smul hf.contDiffOn, fun r hr x hx ↦ ?_,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [hiter r hr x hx, norm_smul]
    push_cast
    exact mul_le_mul_of_nonneg_left (hf.norm_le r hr x hx) (norm_nonneg c)
  · rw [dist_eq_norm, hiter k le_rfl x hx, hiter k le_rfl y hy, ← smul_sub, norm_smul]
    have h1 := hf.holder.dist_le hx hy
    rw [dist_eq_norm] at h1
    push_cast
    calc ‖c‖ * ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖
        ≤ ‖c‖ * ((K : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
      _ = ‖c‖ * (K : ℝ) * dist x y ^ (α : ℝ) := by ring

theorem sum {ι : Type*} (s : Finset ι) {k : ℕ} {α : ℝ≥0}
    {B K : ι → ℝ≥0} {f : ι → E → F} {W : Set E} (hW : IsOpen W)
    (hf : ∀ i ∈ s, LocalCkHolder k α (B i) (K i) (f i) W) :
    LocalCkHolder k α (∑ i ∈ s, B i) (∑ i ∈ s, K i) (fun x ↦ ∑ i ∈ s, f i x) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, nnNorm_zero] using LocalCkHolder.const k α (0 : F) W
  | insert a t ha ih =>
    have hhead := hf a (Finset.mem_insert_self a t)
    have htail := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := hhead.add hW htail
    simpa only [Finset.sum_insert ha] using hadd

theorem comp_clm {k : ℕ} {α B K : ℝ≥0} {f : E → F} {W : Set E} (hW : IsOpen W)
    (L : F →L[ℝ] G) (hf : LocalCkHolder k α B K f W) :
    LocalCkHolder k α (‖L‖₊ * B) (‖L‖₊ * K) (fun x ↦ L (f x)) W := by
  have hiter : ∀ r ≤ k, ∀ x ∈ W,
      iteratedFDeriv ℝ r (fun y ↦ L (f y)) x =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ r f x) := fun r hr x hx ↦
    L.iteratedFDeriv_comp_left
      ((hf.contDiffOn.of_le (by exact_mod_cast hr)).contDiffAt (hW.mem_nhds hx)) le_rfl
  refine ⟨L.contDiff.comp_contDiffOn hf.contDiffOn, fun r hr x hx ↦ ?_,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [hiter r hr x hx]
    push_cast
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hf.norm_le r hr x hx) (norm_nonneg L))
  · rw [dist_eq_norm, hiter k le_rfl x hx, hiter k le_rfl y hy]
    have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f x) -
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y) =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y) := by
      ext v
      simp
    rw [hsub]
    have h1 := hf.holder.dist_le hx hy
    rw [dist_eq_norm] at h1
    push_cast
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ :=
          L.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖L‖ * ((K : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg L)
      _ = ‖L‖ * (K : ℝ) * dist x y ^ (α : ℝ) := by ring

/-! ## Section 2: Order shifting and partial-derivative assembly -/

/-- Drop one derivative order: `LocalCkHolder (k + 1)` on open `W` gives `LocalCkHolder k` for
`fderiv ℝ f` with the exact same `(B, K)`. -/
theorem toFDeriv {k : ℕ} {α B K : ℝ≥0} {f : E → F} {W : Set E} (hW : IsOpen W)
    (hf : LocalCkHolder (k + 1) α B K f W) :
    LocalCkHolder k α B K (fderiv ℝ f) W where
  contDiffOn := hf.contDiffOn.fderiv_of_isOpen (m := k) hW (by exact_mod_cast le_rfl)
  norm_le := fun r hr x hx ↦ by
    rw [norm_iteratedFDeriv_fderiv]
    exact hf.norm_le (r + 1) (Nat.succ_le_succ hr) x hx
  holder := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hdist : dist (iteratedFDeriv ℝ k (fderiv ℝ f) x)
        (iteratedFDeriv ℝ k (fderiv ℝ f) y) =
        dist (iteratedFDeriv ℝ (k + 1) f x) (iteratedFDeriv ℝ (k + 1) f y) := by
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.dist_map _ _).symm
    rw [hdist]
    exact hf.holder.dist_le hx hy

/-- Raise one derivative order: `DifferentiableOn ℝ f W`, `‖f x‖ ≤ B₀`, and
`LocalCkHolder k α B K (fderiv ℝ f) W` on open `W` yield `LocalCkHolder (k + 1) α (max B₀ B) K`. -/
theorem of_fderiv {k : ℕ} {α B₀ B K : ℝ≥0} {f : E → F} {W : Set E} (hW : IsOpen W)
    (hdiff : DifferentiableOn ℝ f W) (hB₀ : ∀ x ∈ W, ‖f x‖ ≤ B₀)
    (hf' : LocalCkHolder k α B K (fderiv ℝ f) W) :
    LocalCkHolder (k + 1) α (max B₀ B) K f W where
  contDiffOn := (contDiffOn_succ_iff_fderiv_of_isOpen hW).2
    ⟨hdiff, fun h ↦ by simp at h, hf'.contDiffOn⟩
  norm_le := fun r hr x hx ↦ by
    cases r with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (hB₀ x hx).trans (by exact_mod_cast le_max_left B₀ B)
    | succ r' =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact (hf'.norm_le r' (Nat.le_of_succ_le_succ hr) x hx).trans
        (by exact_mod_cast le_max_right B₀ B)
  holder := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hdist : dist (iteratedFDeriv ℝ (k + 1) f x) (iteratedFDeriv ℝ (k + 1) f y) =
        dist (iteratedFDeriv ℝ k (fderiv ℝ f) x)
          (iteratedFDeriv ℝ k (fderiv ℝ f) y) := by
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.dist_map _ _
    rw [hdist]
    exact hf'.holder.dist_le hx hy

/-- Directional derivative along a fixed vector `v` preserves `LocalCkHolder` with factor `‖v‖₊`. -/
theorem directionalDeriv {k : ℕ} {α B K : ℝ≥0} {f : E → F} {W : Set E} (hW : IsOpen W)
    (hf : LocalCkHolder (k + 1) α B K f W) (v : E) :
    LocalCkHolder k α (‖v‖₊ * B) (‖v‖₊ * K) (fun x ↦ fderiv ℝ f x v) W := by
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hev : ‖ev‖₊ ≤ ‖v‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun A ↦ by
      rw [mul_comm]
      exact A.le_opNorm v
  exact ((hf.toFDeriv hW).comp_clm hW ev).mono Subset.rfl
    (mul_le_mul_of_nonneg_right hev zero_le) (mul_le_mul_of_nonneg_right hev zero_le)

/-- **Partial-derivative assembly**: on an open set `W ⊆ ℝ^{m+1}`, if `f` is differentiable with
`‖f x‖ ≤ B₀` and every coordinate partial derivative `x ↦ fderiv ℝ f x (e_j)` satisfies
`LocalCkHolder k α B K _ W`, then `f` satisfies `LocalCkHolder (k + 1)` with explicit bounds. -/
theorem of_partials {m k : ℕ} {α B₀ B K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → F} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hW : IsOpen W) (hdiff : DifferentiableOn ℝ f W) (hB₀ : ∀ x ∈ W, ‖f x‖ ≤ B₀)
    (hpart : ∀ j : Fin (m + 1),
      LocalCkHolder k α B K (fun x ↦ _root_.fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) W) :
    LocalCkHolder (k + 1) α (max B₀ (((m + 1 : ℕ) : ℝ≥0) * B))
      (((m + 1 : ℕ) : ℝ≥0) * K) f W := by
  let Euc := EuclideanSpace ℝ (Fin (m + 1))
  let L : Fin (m + 1) → F →L[ℝ] (Euc →L[ℝ] F) := fun j ↦
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ Euc F (EuclideanSpace.proj j)
  have hL_norm : ∀ j : Fin (m + 1), ‖L j‖₊ ≤ 1 := fun j ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
    rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      norm_smul, Real.norm_eq_abs, mul_comm]
    have hw : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg v)
  have hsum : LocalCkHolder k α (∑ _j : Fin (m + 1), B) (∑ _j : Fin (m + 1), K)
      (fun x ↦ ∑ j : Fin (m + 1),
        L j (_root_.fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)))) W := by
    refine LocalCkHolder.sum Finset.univ hW fun j _ ↦ ?_
    exact ((hpart j).comp_clm hW (L j)).mono Subset.rfl
      (by simpa using mul_le_mul_of_nonneg_right (hL_norm j) zero_le)
      (by simpa using mul_le_mul_of_nonneg_right (hL_norm j) zero_le)
  have hsum_eq : EqOn (_root_.fderiv ℝ f)
      (fun x ↦ ∑ j : Fin (m + 1),
        L j (_root_.fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)))) W := by
    intro x _
    ext w
    have hw : w = ∑ j : Fin (m + 1), w j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_lhs => rw [hw]
    simp [L, map_sum, map_smul, ContinuousLinearMap.smulRightL_apply_apply]
  have hf' : LocalCkHolder k α (((m + 1 : ℕ) : ℝ≥0) * B) (((m + 1 : ℕ) : ℝ≥0) * K)
      (_root_.fderiv ℝ f) W := by
    have h1 := hsum.congr hW hsum_eq
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1
  exact LocalCkHolder.of_fderiv hW hdiff hB₀ hf'

/-- On a bounded convex open set `W`, `LocalCkHolder (k + 1) α B K` implies `LocalCkHolder k α`
with Hölder constant `B * (diam W) ^ (1 - α)` (independent of `K`). -/
theorem of_succ {k : ℕ} {α B K : ℝ≥0} {f : E → F} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    (hf : LocalCkHolder (k + 1) α B K f W) :
    LocalCkHolder k α B (B * (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)) f W := by
  have hlip : LipschitzOnWith B (iteratedFDeriv ℝ k f) W := by
    refine hW_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun x ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F)
        (iteratedFDeriv ℝ (k + 1) f x)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hdiff := ((hf.contDiffOn.differentiableOn_iteratedFDerivWithin (m := k)
        (by exact_mod_cast Nat.lt_succ_self k) hW_open.uniqueDiffOn x hx).differentiableAt
        (hW_open.mem_nhds hx)).hasFDerivAt
      have heq : iteratedFDerivWithin ℝ k f W =ᶠ[𝓝 x] iteratedFDeriv ℝ k f :=
        Filter.eventually_of_mem (hW_open.mem_nhds hx) fun y hy ↦
          iteratedFDerivWithin_of_isOpen k hW_open hy
      have h1 := hdiff.congr_of_eventuallyEq heq.symm
      rw [heq.fderiv_eq, fderiv_iteratedFDeriv, Function.comp_apply] at h1
      exact h1.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm,
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).norm_map]
      exact hf.norm_le (k + 1) le_rfl x hx
  exact
    { contDiffOn := hf.contDiffOn.of_le (by exact_mod_cast Nat.le_succ k)
      norm_le := fun r hr x hx ↦ hf.norm_le r (hr.trans (Nat.le_succ k)) x hx
      holder := holderOnWith_of_lipschitzOnWith_bounded hW_bdd hα1 hlip }

/-- Any `C^{k+1}` map on an open set `W` containing `closedBall x₀ r` satisfies `LocalCkHolder k α`
on `ball x₀ r` for all `α ≤ 1`. -/
theorem exists_of_contDiffOn_closedBall {m k : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hW : IsOpen W) {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ}
    (hsub : closedBall x₀ r ⊆ W) {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → F} (hf : ContDiffOn ℝ (k + 1) f W) :
    ∃ (B K : ℝ≥0), LocalCkHolder k α B K f (ball x₀ r) := by
  have hcpt : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  have hcont_i : ∀ i : Fin (k + 2),
      ContinuousOn (iteratedFDeriv ℝ i f) (closedBall x₀ r) := fun i ↦ by
    have h1 := (hf.continuousOn_iteratedFDerivWithin (m := i)
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt) hW.uniqueDiffOn).mono hsub
    refine h1.congr fun x hx ↦ ?_
    exact (iteratedFDerivWithin_of_isOpen i hW (hsub hx)).symm
  have hbdd_i : ∀ i : Fin (k + 2), ∃ C : ℝ, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C := fun i ↦ hcpt.exists_bound_of_continuousOn (hcont_i i)
  choose Ci hCi using hbdd_i
  let B : ℝ≥0 := Finset.univ.sup fun i : Fin (k + 2) ↦ (Ci i).toNNReal
  have hB : ∀ r' ≤ k + 1, ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ r' f x‖ ≤ B :=
    fun r' hr' x hx ↦ by
      let idx : Fin (k + 2) := ⟨r', Nat.lt_succ_of_le hr'⟩
      have h1 : ‖iteratedFDeriv ℝ r' f x‖ ≤ (Ci idx).toNNReal :=
        (hCi idx x hx).trans (Real.le_coe_toNNReal _)
      have h2 : (Ci idx).toNNReal ≤ B :=
        Finset.le_sup (f := fun i : Fin (k + 2) ↦ (Ci i).toNNReal) (Finset.mem_univ idx)
      exact h1.trans (by exact_mod_cast h2)
  have hlip : LipschitzOnWith B (iteratedFDeriv ℝ k f) (ball x₀ r) := by
    refine (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun x ↦ (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin (m + 1))) F) (iteratedFDeriv ℝ (k + 1) f x))
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hxW : x ∈ W := hsub (ball_subset_closedBall hx)
      have hdiff := ((hf.differentiableOn_iteratedFDerivWithin (m := k)
        (by exact_mod_cast Nat.lt_succ_self k) hW.uniqueDiffOn x hxW).differentiableAt
        (hW.mem_nhds hxW)).hasFDerivAt
      have heq : iteratedFDerivWithin ℝ k f W =ᶠ[𝓝 x] iteratedFDeriv ℝ k f :=
        Filter.eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦
          iteratedFDerivWithin_of_isOpen k hW hy
      have h1 := hdiff.congr_of_eventuallyEq heq.symm
      rw [heq.fderiv_eq, fderiv_iteratedFDeriv, Function.comp_apply] at h1
      exact h1.hasFDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm,
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin (m + 1))) F).norm_map]
      exact hB (k + 1) le_rfl x (ball_subset_closedBall hx)
  refine ⟨B, B * (Metric.diam (ball x₀ r)).toNNReal ^ ((1 : ℝ) - α),
    ⟨(hf.of_le (by exact_mod_cast Nat.le_succ k)).mono (ball_subset_closedBall.trans hsub),
      fun r' hr' x hx ↦ hB r' (hr'.trans (Nat.le_succ k)) x (ball_subset_closedBall hx),
      holderOnWith_of_lipschitzOnWith_bounded isBounded_ball hα1 hlip⟩⟩

end LocalCkHolder

end Basic

/-! ## Section 3: Closed `C^{k,α}` algebra (bilinear products, reciprocals, compositions) -/

section Algebra

/-- Recursive `(B, K)` bound for a `C^{k,α}` bilinear combination `x ↦ L (f x) (g x)` on a bounded
convex open set with diameter factor `D = (diam W) ^ (1 - α)`. -/
def bilinBound (D C : ℝ≥0) : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ≥0 × ℝ≥0
  | 0, B₁, K₁, B₂, K₂ => (C * B₁ * B₂, C * (B₁ * K₂ + K₁ * B₂))
  | k + 1, B₁, K₁, B₂, K₂ =>
    let p₁ := bilinBound D C k B₁ (B₁ * D) B₂ K₂
    let p₂ := bilinBound D C k B₂ (B₂ * D) B₁ K₁
    (max (C * B₁ * B₂) (p₁.1 + p₂.1), p₁.2 + p₂.2)

/-- Recursive `(B, K)` bound for scalar reciprocal `x ↦ (f x)⁻¹` when `|f x| ≥ c > 0`. -/
def invBound (D c : ℝ≥0) : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0 × ℝ≥0
  | 0, _B, K => (c⁻¹, c⁻¹ * c⁻¹ * K)
  | k + 1, B, K =>
    let q := invBound D c k B (B * D)
    let sq := bilinBound D 1 k q.1 q.2 q.1 q.2
    let dr := bilinBound D 1 k sq.1 sq.2 B K
    (max c⁻¹ dr.1, dr.2)

/-- Recursive `(B, K)` bound for composition `f ∘ Φ` where `Φ` is `L_Φ`-Lipschitz and `DΦ` is in
`LocalCkHolder k α B_Φ K_Φ`. -/
def compBound (D : ℝ≥0) (α : ℝ≥0) (L_Φ B_Φ : ℝ≥0) : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0 × ℝ≥0
  | 0, B, K => (B, K * L_Φ ^ (α : ℝ))
  | k + 1, B, K =>
    let inner := compBound D α L_Φ B_Φ k B K
    let prod := bilinBound D 1 k inner.1 inner.2 B_Φ (B_Φ * D)
    (max B prod.1, prod.2)

@[simp]
theorem bilinBound_zero (D C B₁ K₁ B₂ K₂ : ℝ≥0) :
    bilinBound D C 0 B₁ K₁ B₂ K₂ = (C * B₁ * B₂, C * (B₁ * K₂ + K₁ * B₂)) := by
  rw [bilinBound]

@[simp]
theorem invBound_zero (D c B K : ℝ≥0) :
    invBound D c 0 B K = (c⁻¹, c⁻¹ * c⁻¹ * K) := by
  rw [invBound]

@[simp]
theorem compBound_zero (D α L_Φ B_Φ B K : ℝ≥0) :
    compBound D α L_Φ B_Φ 0 B K = (B, K * L_Φ ^ (α : ℝ)) := by
  rw [compBound]

/-- **Bilinear product closure for all orders `k : ℕ`**: on a bounded convex open set `W`, if
`f` and `g` satisfy `LocalCkHolder k α`, then `x ↦ L (f x) (g x)` satisfies `LocalCkHolder k α`
with explicit uniform polynomial bounds `bilinBound` depending only on `(diam W, ‖L‖₊, k, B, K)`. -/
theorem LocalCkHolder.bilin.{u} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    {F₁ F₂ F₃ : Type u} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (L : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {C B₁ K₁ B₂ K₂ : ℝ≥0} (hC : ‖L‖₊ ≤ C)
    {f : E → F₁} {g : E → F₂}
    (hf : LocalCkHolder k α B₁ K₁ f W) (hg : LocalCkHolder k α B₂ K₂ g W) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (bilinBound D C k B₁ K₁ B₂ K₂).1 (bilinBound D C k B₁ K₁ B₂ K₂).2
      (fun x ↦ L (f x) (g x)) W := by
  induction k generalizing F₁ F₂ F₃ B₁ K₁ B₂ K₂ with
  | zero =>
    have hC' : ‖L‖ ≤ (C : ℝ) := by exact_mod_cast hC
    refine ⟨(L.contDiff.comp_contDiffOn hf.contDiffOn).clm_apply hg.contDiffOn,
      fun r hr x hx ↦ ?_, ?_⟩
    · have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      rw [norm_iteratedFDeriv_zero]
      have h1 := L.le_opNorm₂ (f x) (g x)
      have hf0 : ‖f x‖ ≤ B₁ := by
        simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 le_rfl x hx
      have hg0 : ‖g x‖ ≤ B₂ := by
        simpa only [norm_iteratedFDeriv_zero] using hg.norm_le 0 le_rfl x hx
      dsimp only [bilinBound]
      push_cast
      calc ‖L (f x) (g x)‖
          ≤ ‖L‖ * ‖f x‖ * ‖g x‖ := h1
        _ ≤ (C : ℝ) * (B₁ : ℝ) * (B₂ : ℝ) := by gcongr
    · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have hdist : dist (iteratedFDeriv ℝ 0 (fun z ↦ L (f z) (g z)) x)
          (iteratedFDeriv ℝ 0 (fun z ↦ L (f z) (g z)) y) =
          dist (L (f x) (g x)) (L (f y) (g y)) := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : iteratedFDeriv ℝ 0 (fun z ↦ L (f z) (g z)) x -
            iteratedFDeriv ℝ 0 (fun z ↦ L (f z) (g z)) y =
            (continuousMultilinearCurryFin0 ℝ E F₃).symm (L (f x) (g x) - L (f y) (g y)) := by
          ext v; simp
        rw [h1, LinearIsometryEquiv.norm_map]
      rw [hdist, dist_eq_norm]
      have hsplit : L (f x) (g x) - L (f y) (g y) =
          L (f x) (g x - g y) + L (f x - f y) (g y) := by
        rw [map_sub, map_sub, _root_.sub_apply]; abel
      rw [hsplit]
      have hf0 : ‖f x‖ ≤ B₁ := by
        simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 le_rfl x hx
      have hg0 : ‖g y‖ ≤ B₂ := by
        simpa only [norm_iteratedFDeriv_zero] using hg.norm_le 0 le_rfl y hy
      have hdf : ‖f x - f y‖ ≤ (K₁ : ℝ) * dist x y ^ (α : ℝ) := by
        have h := hf.holder.dist_le hx hy
        have heq : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y) = ‖f x - f y‖ := by
          rw [dist_eq_norm]
          have h1 : iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y =
              (continuousMultilinearCurryFin0 ℝ E F₁).symm (f x - f y) := by ext v; simp
          rw [h1, LinearIsometryEquiv.norm_map]
        rwa [heq] at h
      have hdg : ‖g x - g y‖ ≤ (K₂ : ℝ) * dist x y ^ (α : ℝ) := by
        have h := hg.holder.dist_le hx hy
        have heq : dist (iteratedFDeriv ℝ 0 g x) (iteratedFDeriv ℝ 0 g y) = ‖g x - g y‖ := by
          rw [dist_eq_norm]
          have h1 : iteratedFDeriv ℝ 0 g x - iteratedFDeriv ℝ 0 g y =
              (continuousMultilinearCurryFin0 ℝ E F₂).symm (g x - g y) := by ext v; simp
          rw [h1, LinearIsometryEquiv.norm_map]
        rwa [heq] at h
      dsimp only [bilinBound]
      push_cast
      calc ‖L (f x) (g x - g y) + L (f x - f y) (g y)‖
          ≤ ‖L (f x) (g x - g y)‖ + ‖L (f x - f y) (g y)‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖f x‖ * ‖g x - g y‖ + ‖L‖ * ‖f x - f y‖ * ‖g y‖ :=
            add_le_add (L.le_opNorm₂ _ _) (L.le_opNorm₂ _ _)
        _ ≤ (C : ℝ) * (B₁ : ℝ) * ((K₂ : ℝ) * dist x y ^ (α : ℝ)) +
            (C : ℝ) * ((K₁ : ℝ) * dist x y ^ (α : ℝ)) * (B₂ : ℝ) := by gcongr
        _ = (C : ℝ) * ((B₁ : ℝ) * (K₂ : ℝ) + (K₁ : ℝ) * (B₂ : ℝ)) * dist x y ^ (α : ℝ) := by ring
  | succ k ih =>
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    have hC' : ‖L‖ ≤ (C : ℝ) := by exact_mod_cast hC
    -- Bilinear maps `L₁ u A = (L u).comp A` and `L₂ v A = (L.flip v).comp A`, both with norm `≤ C`.
    let comp₁ : (F₂ →L[ℝ] F₃) →L[ℝ] (E →L[ℝ] F₂) →L[ℝ] (E →L[ℝ] F₃) :=
      ContinuousLinearMap.compL ℝ E F₂ F₃
    let comp₂ : (F₁ →L[ℝ] F₃) →L[ℝ] (E →L[ℝ] F₁) →L[ℝ] (E →L[ℝ] F₃) :=
      ContinuousLinearMap.compL ℝ E F₁ F₃
    let L₁ : F₁ →L[ℝ] (E →L[ℝ] F₂) →L[ℝ] (E →L[ℝ] F₃) := comp₁.comp L
    let L₂ : F₂ →L[ℝ] (E →L[ℝ] F₁) →L[ℝ] (E →L[ℝ] F₃) := comp₂.comp L.flip
    have hL₁_le : ‖L₁‖₊ ≤ C := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hcomp : ‖comp₁‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ E F₂ F₃
      calc ‖comp₁‖ * ‖L‖ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)
        _ = ‖L‖ := one_mul _
        _ ≤ C := hC'
    have hL₂_le : ‖L₂‖₊ ≤ C := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hcomp : ‖comp₂‖ ≤ 1 := ContinuousLinearMap.norm_compL_le ℝ E F₁ F₃
      have hflip : ‖L.flip‖ = ‖L‖ := L.opNorm_flip
      calc ‖comp₂‖ * ‖L.flip‖ ≤ 1 * ‖L‖ := by
            rw [hflip]; exact mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)
        _ = ‖L‖ := one_mul _
        _ ≤ C := hC'
    have hf_k := hf.of_succ hW_open hW_conv hW_bdd hα1
    have hg_k := hg.of_succ hW_open hW_conv hW_bdd hα1
    have ht₁ := ih L₁ hL₁_le hf_k (hg.toFDeriv hW_open)
    have ht₂ := ih L₂ hL₂_le hg_k (hf.toFDeriv hW_open)
    have hsum := ht₁.add hW_open ht₂
    have hfderiv_eq : EqOn (fderiv ℝ (fun x ↦ L (f x) (g x)))
        (fun x ↦ L₁ (f x) (fderiv ℝ g x) + L₂ (g x) (fderiv ℝ f x)) W := fun x hx ↦ by
      have hfd := ((hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
        one_ne_zero x hx).differentiableAt (hW_open.mem_nhds hx) |>.hasFDerivAt
      have hgd := ((hg.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
        one_ne_zero x hx).differentiableAt (hW_open.mem_nhds hx) |>.hasFDerivAt
      have hclm : HasFDerivAt (fun y ↦ L (f y) (g y))
          (L (f x) ∘L fderiv ℝ g x + (L ∘L fderiv ℝ f x).flip (g x)) x :=
        (L.hasFDerivAt.comp x hfd).clm_apply hgd
      rw [hclm.fderiv]
      ext v
      simp [L₁, L₂, comp₁, comp₂]
    have hdiff : DifferentiableOn ℝ (fun x ↦ L (f x) (g x)) W :=
      ((L.contDiff.comp_contDiffOn
        (hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k))).clm_apply
        (hg.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k))).differentiableOn one_ne_zero
    have hB₀ : ∀ x ∈ W, ‖L (f x) (g x)‖ ≤ (C * B₁ * B₂ : ℝ≥0) := fun x hx ↦ by
      have hf0 : ‖f x‖ ≤ B₁ := by
        simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 (Nat.zero_le _) x hx
      have hg0 : ‖g x‖ ≤ B₂ := by
        simpa only [norm_iteratedFDeriv_zero] using hg.norm_le 0 (Nat.zero_le _) x hx
      push_cast
      exact (L.le_opNorm₂ (f x) (g x)).trans (by gcongr)
    exact LocalCkHolder.of_fderiv hW_open hdiff hB₀ (hsum.congr hW_open hfderiv_eq)

/-- Scalar multiplication product `f * g` closure in `LocalCkHolder k α`. -/
theorem LocalCkHolder.mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α B₁ K₁ B₂ K₂ : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    {f g : E → ℝ} (hf : LocalCkHolder k α B₁ K₁ f W) (hg : LocalCkHolder k α B₂ K₂ g W) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (bilinBound D 1 k B₁ K₁ B₂ K₂).1 (bilinBound D 1 k B₁ K₁ B₂ K₂).2
      (fun x ↦ f x * g x) W := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hL : ‖L‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by
        simp [L, norm_mul]
  simpa only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    LocalCkHolder.bilin hW_open hW_conv hW_bdd hα1 L hL hf hg

/-- **Scalar reciprocal closure for all orders `k : ℕ`**: if `|f x| ≥ c > 0` on a bounded convex
open set `W` and `f` satisfies `LocalCkHolder k α B K`, then `x ↦ (f x)⁻¹` satisfies
`LocalCkHolder k α` with explicit uniform bounds `invBound`. -/
theorem LocalCkHolder.inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α c B K : ℝ≥0} {W : Set E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    (hc : 0 < c) {f : E → ℝ} (hf : LocalCkHolder k α B K f W)
    (hlow : ∀ x ∈ W, (c : ℝ) ≤ |f x|) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (invBound D c k B K).1 (invBound D c k B K).2 (fun x ↦ (f x)⁻¹) W := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.2 hc
  have hne : ∀ x ∈ W, f x ≠ 0 := fun x hx h0 ↦ by
    have := hlow x hx; rw [h0, abs_zero] at this; linarith
  induction k generalizing B K with
  | zero =>
    refine ⟨hf.contDiffOn.inv hne, fun r hr x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_inv]
      dsimp only [invBound]
      push_cast
      exact inv_anti₀ hc_pos (hlow x hx)
    · have hdist : dist (iteratedFDeriv ℝ 0 (fun z ↦ (f z)⁻¹) x)
          (iteratedFDeriv ℝ 0 (fun z ↦ (f z)⁻¹) y) = |(f x)⁻¹ - (f y)⁻¹| := by
        rw [dist_eq_norm]
        have h1 : iteratedFDeriv ℝ 0 (fun z ↦ (f z)⁻¹) x -
            iteratedFDeriv ℝ 0 (fun z ↦ (f z)⁻¹) y =
            (continuousMultilinearCurryFin0 ℝ E ℝ).symm ((f x)⁻¹ - (f y)⁻¹) := by ext v; simp
        rw [h1, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      rw [hdist]
      have hsub : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) := by
        field_simp [hne x hx, hne y hy]
      rw [hsub, abs_div, abs_mul, abs_sub_comm]
      have hdf : |f x - f y| ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
        have h := hf.holder.dist_le hx hy
        have heq : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y) = |f x - f y| := by
          rw [dist_eq_norm]
          have h1 : iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y =
              (continuousMultilinearCurryFin0 ℝ E ℝ).symm (f x - f y) := by ext v; simp
          rw [h1, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        rwa [heq] at h
      have hden : (c : ℝ) * (c : ℝ) ≤ |f x| * |f y| :=
        mul_le_mul (hlow x hx) (hlow y hy) hc_pos.le (abs_nonneg _)
      dsimp only [invBound]
      push_cast
      calc |f x - f y| / (|f x| * |f y|)
          ≤ ((K : ℝ) * dist x y ^ (α : ℝ)) / ((c : ℝ) * (c : ℝ)) :=
            div_le_div₀ (by positivity) hdf (by positivity) hden
        _ = (c : ℝ)⁻¹ * (c : ℝ)⁻¹ * (K : ℝ) * dist x y ^ (α : ℝ) := by ring
  | succ k ih =>
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    have hf_k := hf.of_succ hW_open hW_conv hW_bdd hα1
    have hinv_k := ih hf_k
    have hsq := hinv_k.mul hW_open hW_conv hW_bdd hα1 hinv_k
    let Lsm : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    have hLsm : ‖Lsm‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun A ↦ by
          simp [Lsm, norm_smul]
    have hprod := LocalCkHolder.bilin hW_open hW_conv hW_bdd hα1 Lsm hLsm hsq (hf.toFDeriv hW_open)
    have hneg := hprod.neg
    have hfderiv_eq : EqOn (fderiv ℝ (fun x ↦ (f x)⁻¹))
        (fun x ↦ -(Lsm ((f x)⁻¹ * (f x)⁻¹) (fderiv ℝ f x))) W := fun x hx ↦ by
      have hfd := ((hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
        one_ne_zero x hx).differentiableAt (hW_open.mem_nhds hx) |>.hasFDerivAt
      have hinvd : HasFDerivAt (fun y ↦ (f y)⁻¹) (-(f x ^ 2)⁻¹ • fderiv ℝ f x) x :=
        (hasDerivAt_inv (hne x hx)).comp_hasFDerivAt x hfd
      rw [hinvd.fderiv]
      ext v
      simp [Lsm, sq]
    have hdiff : DifferentiableOn ℝ (fun x ↦ (f x)⁻¹) W :=
      ((hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).inv hne).differentiableOn
        one_ne_zero
    have hB₀ : ∀ x ∈ W, ‖(f x)⁻¹‖ ≤ (c⁻¹ : ℝ≥0) := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hc_pos (hlow x hx)
    exact LocalCkHolder.of_fderiv hW_open hdiff hB₀ (hneg.congr hW_open hfderiv_eq)

/-- **Composition closure for all orders `k : ℕ`**: on bounded convex open sets `W, W'`, if
`Φ : W → W'` is `L_Φ`-Lipschitz with `DΦ` satisfying `LocalCkHolder k α B_Φ K_Φ` on `W`, and
`f` satisfies `LocalCkHolder k α B K` on `W'`, then `f ∘ Φ` satisfies `LocalCkHolder k α` on `W`
with explicit uniform bounds `compBound`. -/
theorem LocalCkHolder.comp.{u} {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {k : ℕ} {α L_Φ B_Φ K_Φ B K : ℝ≥0} {W : Set E₁} {W' : Set E₂}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W)
    (hW'_open : IsOpen W') (hα1 : α ≤ 1)
    {Φ : E₁ → E₂} (hmaps : MapsTo Φ W W') (hΦ_lip : LipschitzOnWith L_Φ Φ W)
    (hΦ_cd : ContDiffOn ℝ k Φ W)
    (hDΦ : LocalCkHolder k α B_Φ K_Φ (fderiv ℝ Φ) W)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} (hf : LocalCkHolder k α B K f W') :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    LocalCkHolder k α (compBound D α L_Φ B_Φ k B K).1
      (compBound D α L_Φ B_Φ k B K).2 (f ∘ Φ) W := by
  induction k generalizing F B_Φ K_Φ with
  | zero =>
    refine ⟨hf.contDiffOn.comp hΦ_cd hmaps, fun r hr x hx ↦ ?_,
      HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      rw [norm_iteratedFDeriv_zero, Function.comp_apply]
      dsimp only [compBound]
      simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 le_rfl (Φ x) (hmaps hx)
    · have hdist : dist (iteratedFDeriv ℝ 0 (f ∘ Φ) x) (iteratedFDeriv ℝ 0 (f ∘ Φ) y) =
          dist (iteratedFDeriv ℝ 0 f (Φ x)) (iteratedFDeriv ℝ 0 f (Φ y)) := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : iteratedFDeriv ℝ 0 (f ∘ Φ) x - iteratedFDeriv ℝ 0 (f ∘ Φ) y =
            (continuousMultilinearCurryFin0 ℝ E₁ F).symm (f (Φ x) - f (Φ y)) := by ext v; simp
        have h2 : iteratedFDeriv ℝ 0 f (Φ x) - iteratedFDeriv ℝ 0 f (Φ y) =
            (continuousMultilinearCurryFin0 ℝ E₂ F).symm (f (Φ x) - f (Φ y)) := by ext v; simp
        rw [h1, h2, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      rw [hdist]
      have hcomp := hf.holder.comp hΦ_lip.holderOnWith hmaps
      simpa [Function.comp_def, NNReal.coe_one, mul_one, compBound] using hcomp.dist_le hx hy
  | succ k ih =>
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    have hDΦ_k := hDΦ.of_succ hW_open hW_conv hW_bdd hα1
    have hinner := ih (hΦ_cd.of_le (by exact_mod_cast Nat.le_succ k)) hDΦ_k (hf.toFDeriv hW'_open)
    let compL : (E₂ →L[ℝ] F) →L[ℝ] (E₁ →L[ℝ] E₂) →L[ℝ] (E₁ →L[ℝ] F) :=
      ContinuousLinearMap.compL ℝ E₁ E₂ F
    have hcompL : ‖compL‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.norm_compL_le ℝ E₁ E₂ F
    have hprod := LocalCkHolder.bilin hW_open hW_conv hW_bdd hα1 compL hcompL hinner hDΦ_k
    have hfderiv_eq : EqOn (fderiv ℝ (f ∘ Φ))
        (fun x ↦ compL ((fderiv ℝ f ∘ Φ) x) (fderiv ℝ Φ x)) W := fun x hx ↦ by
      have hfd := ((hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
        one_ne_zero (Φ x) (hmaps hx)).differentiableAt (hW'_open.mem_nhds (hmaps hx)) |>.hasFDerivAt
      have hΦd := ((hΦ_cd.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn
        one_ne_zero x hx).differentiableAt (hW_open.mem_nhds hx) |>.hasFDerivAt
      exact (hfd.comp x hΦd).fderiv
    have hdiff : DifferentiableOn ℝ (f ∘ Φ) W :=
      ((hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).comp
        (hΦ_cd.of_le (by exact_mod_cast Nat.succ_pos k)) hmaps).differentiableOn one_ne_zero
    have hB₀ : ∀ x ∈ W, ‖(f ∘ Φ) x‖ ≤ B := fun x hx ↦ by
      simpa only [Function.comp_apply, norm_iteratedFDeriv_zero] using
        hf.norm_le 0 (Nat.zero_le _) (Φ x) (hmaps hx)
    exact LocalCkHolder.of_fderiv hW_open hdiff hB₀ (hprod.congr hW_open hfderiv_eq)

end Algebra

/-! ## Section 4: Global patching into `DomainCkHolderSpace k α` -/

section Patching

/-- **Global patching from a finite open cover**: given a finite open-ball cover of `closure Ω`
with Lebesgue number `δ > 0`, if `u : ℝ^{m+1} → ℝ` satisfies `LocalCkHolder k α B K` on every
`ball (centers i) (radii i) ∩ Ω`, then `u` defines an element `v : DomainCkHolderSpace k α`
agreeing with `u` on `Ω` with explicit norm bound linear in `(B, K)`. -/
theorem exists_domainCkHolder_of_local_cover {m k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} (s : Finset ι) (centers : ι → EuclideanSpace ℝ (Fin (m + 1))) (radii : ι → ℝ)
    (hcov : closure Ω ⊆ ⋃ i ∈ s, ball (centers i) (radii i)) :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ {B K : ℝ≥0} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        (∀ i ∈ s, LocalCkHolder k α B K u (ball (centers i) (radii i) ∩ Ω)) →
        ∃ v : DomainCkHolderSpace k α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ Ω), v ⟨x, subset_closure hx⟩ = u x) ∧
          ‖v‖ ≤ C_cov * ((B : ℝ) + (K : ℝ)) := by
  have hcov' : closure Ω ⊆ ⋃ i : s, ball (centers i.val) (radii i.val) := fun x hx ↦ by
    obtain ⟨i, his, hxi⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨i, his⟩, hxi⟩
  obtain ⟨δ, hδ_pos, hδ_leb⟩ := lebesgue_number_lemma_of_metric
    hΩ.isBounded.isCompact_closure (fun _ : s ↦ isOpen_ball) hcov'
  let δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hδnn_pos : 0 < δnn := NNReal.coe_pos.1 hδ_pos
  let C_cov : ℝ := ((k + 1 : ℕ) : ℝ) + 2 * δ ^ (-(α : ℝ)) + 1
  refine ⟨C_cov, by positivity, fun {B K u} hloc ↦ ?_⟩
  have hcd : ContDiffOn ℝ k u Ω := by
    intro x hx
    obtain ⟨i, his, hxi⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
    have hopen : IsOpen (ball (centers i) (radii i) ∩ Ω) := isOpen_ball.inter hΩ.isOpen
    exact ((hloc i his).contDiffOn.contDiffAt (hopen.mem_nhds ⟨hxi, hx⟩)).contDiffWithinAt
  have hbdd : ∀ r ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ r u x‖ ≤ (B : ℝ) := fun r hr x hx ↦ by
    obtain ⟨i, his, hxi⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
    exact (hloc i his).norm_le r hr x ⟨hxi, hx⟩
  have hhol : HolderOnWith (K + 2 * B * δnn ^ (-(α : ℝ))) α (iteratedFDeriv ℝ k u) Ω := by
    refine HolderOnWith.of_dist_lt_of_dist_le hδnn_pos (fun x hx y hy hxy ↦ ?_)
      fun x hx y hy ↦ ?_
    · obtain ⟨⟨i, his⟩, hball_sub⟩ := hδ_leb x (subset_closure hx)
      have hx_in : x ∈ ball (centers i) (radii i) ∩ Ω :=
        ⟨hball_sub (mem_ball_self hδ_pos), hx⟩
      have hy_in : y ∈ ball (centers i) (radii i) ∩ Ω :=
        ⟨hball_sub (mem_ball'.2 hxy), hy⟩
      exact (hloc i his).holder.dist_le hx_in hy_in
    · have h1 := hbdd k le_rfl x hx
      have h2 := hbdd k le_rfl y hy
      have h3 := dist_le_norm_add_norm (iteratedFDeriv ℝ k u x) (iteratedFDeriv ℝ k u y)
      push_cast
      linarith
  let v : DomainCkHolderSpace k α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.ofContDiffOn hΩ.convex u hcd
      (fun r hr ↦ ⟨(B : ℝ), hbdd r hr⟩) hα hhol
  have hv_apply : ∀ x (hx : x ∈ Ω), v ⟨x, subset_closure hx⟩ = u x := fun x hx ↦
    DomainCkHolderSpace.ofContDiffOn_apply_of_mem hΩ.convex u hcd _ hα hhol hx
  have hv_iter : ∀ (j : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ Ω),
      v.iteratedFDeriv j ⟨x, subset_closure hx⟩ = iteratedFDeriv ℝ j u x := fun j x hx ↦ by
    have hev : v.toAmbientFun =ᶠ[𝓝 x] u := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [v.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
        hv_apply y hy]
    rw [← v.iteratedFDeriv_toAmbientFun_eq j hx]
    exact (hev.iteratedFDeriv ℝ j).eq_of_nhds
  have hdense_cl : ∀ {t : Set (closure Ω)}, IsClosed t →
      (∀ z : closure Ω, z.val ∈ Ω → z ∈ t) → ∀ z : closure Ω, z ∈ t := fun hcl hsub z ↦
    ((dense_open_in_closure Ω).closure_eq ▸
      closure_minimal (s := {w : closure Ω | w.val ∈ Ω}) hsub hcl) (mem_univ z)
  have hnorm_j : ∀ j : Fin (k + 1), ‖v.iteratedFDeriv j‖ ≤ (B : ℝ) := fun j ↦ by
    refine (BoundedContinuousFunction.norm_le (NNReal.coe_nonneg B)).2 fun z ↦ ?_
    have hcl : IsClosed {w : closure Ω | ‖v.iteratedFDeriv j w‖ ≤ (B : ℝ)} :=
      isClosed_le (v.iteratedFDeriv j).continuous.norm continuous_const
    refine hdense_cl hcl (fun w hw ↦ ?_) z
    have hw' : w = ⟨w.val, subset_closure hw⟩ := rfl
    change ‖v.iteratedFDeriv j w‖ ≤ (B : ℝ)
    rw [hw', hv_iter j w.val hw]
    exact hbdd j (Nat.le_of_lt_succ j.isLt) w.val hw
  let H_tot : ℝ≥0 := K + 2 * B * δnn ^ (-(α : ℝ))
  have hhol_v : HolderWith H_tot α (v.iteratedFDerivHolder : closure Ω → _) := by
    refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    have hv_last : ∀ w : closure Ω,
        (v.iteratedFDerivHolder : closure Ω → _) w = v.iteratedFDeriv (Fin.last k) w := fun w ↦ by
      rw [← v.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    rw [hv_last x, hv_last y]
    have hstep1 : ∀ a : closure Ω, a.val ∈ Ω → ∀ b : closure Ω,
        dist (v.iteratedFDeriv (Fin.last k) a) (v.iteratedFDeriv (Fin.last k) b) ≤
          (H_tot : ℝ) * dist a b ^ (α : ℝ) := fun a ha b ↦ by
      have hcl : IsClosed {w : closure Ω |
          dist (v.iteratedFDeriv (Fin.last k) a) (v.iteratedFDeriv (Fin.last k) w) ≤
            (H_tot : ℝ) * dist a w ^ (α : ℝ)} :=
        isClosed_le (continuous_const.dist (v.iteratedFDeriv (Fin.last k)).continuous)
          (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
            fun _ ↦ Or.inr (NNReal.coe_nonneg α)))
      refine hdense_cl hcl (fun w hw ↦ ?_) b
      have ha' : a = ⟨a.val, subset_closure ha⟩ := rfl
      have hw' : w = ⟨w.val, subset_closure hw⟩ := rfl
      change dist (v.iteratedFDeriv (Fin.last k) a) (v.iteratedFDeriv (Fin.last k) w) ≤ _
      rw [ha', hw', hv_iter (Fin.last k) a.val ha, hv_iter (Fin.last k) w.val hw]
      simpa only [Fin.val_last, Subtype.dist_eq] using hhol.dist_le ha hw
    have hcl2 : IsClosed {w : closure Ω |
        dist (v.iteratedFDeriv (Fin.last k) w) (v.iteratedFDeriv (Fin.last k) y) ≤
          (H_tot : ℝ) * dist w y ^ (α : ℝ)} :=
      isClosed_le ((v.iteratedFDeriv (Fin.last k)).continuous.dist continuous_const)
        (continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
          fun _ ↦ Or.inr (NNReal.coe_nonneg α)))
    exact hdense_cl hcl2 (fun w hw ↦ hstep1 w hw y) x
  have hnn : (nnHolderNorm α (v.iteratedFDerivHolder : _) : ℝ) ≤ (H_tot : ℝ) := by
    exact_mod_cast hhol_v.nnholderNorm_le
  refine ⟨v, hv_apply, ?_⟩
  rw [v.norm_eq]
  have hsum_le : ∑ j : Fin (k + 1), ‖v.iteratedFDeriv j‖ ≤ ((k + 1 : ℕ) : ℝ) * (B : ℝ) := by
    calc ∑ j : Fin (k + 1), ‖v.iteratedFDeriv j‖
        ≤ ∑ _j : Fin (k + 1), (B : ℝ) := Finset.sum_le_sum fun j _ ↦ hnorm_j j
      _ = ((k + 1 : ℕ) : ℝ) * (B : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]
  have hH_eq : (H_tot : ℝ) = (K : ℝ) + 2 * (B : ℝ) * δ ^ (-(α : ℝ)) := by
    dsimp only [H_tot, δnn]
    push_cast
    rfl
  rw [hH_eq] at hnn
  have hδpow_nn : 0 ≤ δ ^ (-(α : ℝ)) := Real.rpow_nonneg hδ_pos.le _
  dsimp only [C_cov]
  nlinarith [NNReal.coe_nonneg B, NNReal.coe_nonneg K]

end Patching

end TauCeti.PDE

end
