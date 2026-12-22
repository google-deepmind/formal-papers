/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation Profiles, Cut Numbers, and Cheeger Constants

This module develops the foundational definitions and API for coarse asymptotic comparison of
functions, vertex cut sets and cut numbers of finite graphs, separation profiles of arbitrary
simple graphs, exterior vertex boundaries, and vertex Cheeger constants, together with Hume's
linear cut-number lower bound in terms of the Cheeger constant and concrete witnesses.

## Main declarations

- **Asymptotic comparison**: `PaperLib.SimpleGraph.AsympLE`, `PaperLib.SimpleGraph.AsympEquiv`,
  `PaperLib.SimpleGraph.AsympLE.refl`, `PaperLib.SimpleGraph.AsympLE.trans`,
  `PaperLib.SimpleGraph.AsympEquiv.refl`, `PaperLib.SimpleGraph.AsympEquiv.symm`,
  `PaperLib.SimpleGraph.AsympEquiv.trans`, `PaperLib.SimpleGraph.AsympLE.of_le_eventually`,
  `PaperLib.SimpleGraph.AsympLE.mono_left`, `PaperLib.SimpleGraph.AsympLE.mono_right`,
  `PaperLib.SimpleGraph.AsympLE.const_mul_left`, `PaperLib.SimpleGraph.AsympLE.const_mul_right`,
  `PaperLib.SimpleGraph.asympEquiv_log_add_one_log_add_two`.
- **Cut sets and cut numbers**: `PaperLib.SimpleGraph.IsCutSet`, `PaperLib.SimpleGraph.cutNumber`,
  `PaperLib.SimpleGraph.isCutSet_univ`, `PaperLib.SimpleGraph.exists_isCutSet_card_eq_cutNumber`,
  `PaperLib.SimpleGraph.cutNumber_le_of_isCutSet`, `PaperLib.SimpleGraph.cutNumber_le_card`,
  `PaperLib.SimpleGraph.le_cutNumber_iff`, `PaperLib.SimpleGraph.cutNumber_eq_of_iso`,
  `PaperLib.SimpleGraph.cutNumber_le_of_le`, `PaperLib.SimpleGraph.cutNumber_bot`,
  `PaperLib.SimpleGraph.cutNumber_completeGraph`.
- **Disjoint unions and separation profiles**: `PaperLib.SimpleGraph.sigma`,
  `PaperLib.SimpleGraph.separationProfile`, `PaperLib.SimpleGraph.separationProfile_of_lt_one`,
  `PaperLib.SimpleGraph.separationProfile_nonneg`, `PaperLib.SimpleGraph.separationProfile_le_self`,
  `PaperLib.SimpleGraph.separationProfile_mono`,
  `PaperLib.SimpleGraph.cutNumber_le_separationProfile`,
  `PaperLib.SimpleGraph.exists_subgraph_cutNumber_eq_separationProfile`,
  `PaperLib.SimpleGraph.separationProfile_le_of_subgraph_embed`,
  `PaperLib.SimpleGraph.separationProfile_le_of_injective_hom`,
  `PaperLib.SimpleGraph.separationProfile_le_of_le`,
  `PaperLib.SimpleGraph.separationProfile_eq_of_iso`,
  `PaperLib.SimpleGraph.separationProfile_sigma_ge`,
  `PaperLib.SimpleGraph.separationProfile_sigma_eq_iSup`.
- **Vertex boundaries and vertex Cheeger constants**: `PaperLib.SimpleGraph.vertexBoundary`,
  `PaperLib.SimpleGraph.vertexCheegerConstant`, `PaperLib.SimpleGraph.vertexCheegerConstant_nonneg`,
  `PaperLib.SimpleGraph.vertexCheegerConstant_mul_le_card_vertexBoundary`,
  `PaperLib.SimpleGraph.le_vertexCheegerConstant_of_forall`,
  `PaperLib.SimpleGraph.exists_finset_vertexCheegerConstant_eq`,
  `PaperLib.SimpleGraph.vertexCheegerConstant_eq_of_iso`,
  `PaperLib.SimpleGraph.cutNumber_ge_of_vertexCheegerConstant`.
- **Witnesses**: `PaperLib.SimpleGraph.cutNumber_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.vertexCheegerConstant_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.cutNumber_bot_fin_four`,
  `PaperLib.SimpleGraph.vertexCheegerConstant_bot_fin_four`,
  `PaperLib.SimpleGraph.separationProfile_bot_nat_eq`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_bot_nat`,
  `PaperLib.SimpleGraph.asympEquiv_separationProfile_top_nat`.

## References

* Vishesh Jain, Huy Tuan Pham, Thuy-Duong Vuong, *Dimension reduction for maximum matchings and
  the Fastest Mixing Markov Chain*, arXiv:2203.03858 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Asymptotic Comparison and Equivalence -/

section Asymptotic

/-- Coarse asymptotic dominance `f ≲ g`: there exists `C > 0` such that
`f x ≤ C * g (C * x) + C` for all `x ≥ 0`. -/
def AsympLE (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → f x ≤ C * g (C * x) + C

/-- Coarse asymptotic equivalence `f ≃ g`: `AsympLE f g ∧ AsympLE g f`. -/
def AsympEquiv (f g : ℝ → ℝ) : Prop :=
  AsympLE f g ∧ AsympLE g f

/-- Definitional expansion of `PaperLib.SimpleGraph.AsympLE`. -/
theorem asympLE_def (f g : ℝ → ℝ) :
    AsympLE f g ↔ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → f x ≤ C * g (C * x) + C :=
  Iff.rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.AsympEquiv`. -/
theorem asympEquiv_def (f g : ℝ → ℝ) :
    AsympEquiv f g ↔ AsympLE f g ∧ AsympLE g f :=
  Iff.rfl

/-- Reflexivity of `PaperLib.SimpleGraph.AsympLE`. -/
theorem AsympLE.refl (f : ℝ → ℝ) : AsympLE f f :=
  ⟨1, zero_lt_one, fun x _ ↦ by simp only [one_mul]; linarith⟩

/-- Reflexivity of `PaperLib.SimpleGraph.AsympEquiv`. -/
theorem AsympEquiv.refl (f : ℝ → ℝ) : AsympEquiv f f :=
  ⟨AsympLE.refl f, AsympLE.refl f⟩

/-- Symmetry of `PaperLib.SimpleGraph.AsympEquiv`. -/
theorem AsympEquiv.symm {f g : ℝ → ℝ} (h : AsympEquiv f g) : AsympEquiv g f :=
  ⟨h.2, h.1⟩

/-- Pointwise left monotonicity for `PaperLib.SimpleGraph.AsympLE`. -/
theorem AsympLE.mono_left {f₁ f₂ g : ℝ → ℝ} (hle : ∀ x : ℝ, 0 ≤ x → f₁ x ≤ f₂ x)
    (h : AsympLE f₂ g) : AsympLE f₁ g := by
  obtain ⟨C, hC, hfg⟩ := h
  exact ⟨C, hC, fun x hx ↦ (hle x hx).trans (hfg x hx)⟩

/-- Pointwise right monotonicity for `PaperLib.SimpleGraph.AsympLE`. -/
theorem AsympLE.mono_right {f g₁ g₂ : ℝ → ℝ} (h : AsympLE f g₁)
    (hle : ∀ x : ℝ, 0 ≤ x → g₁ x ≤ g₂ x) : AsympLE f g₂ := by
  obtain ⟨C, hC, hfg⟩ := h
  refine ⟨C, hC, fun x hx ↦ (hfg x hx).trans ?_⟩
  have hCx : 0 ≤ C * x := mul_nonneg hC.le hx
  linarith [mul_le_mul_of_nonneg_left (hle (C * x) hCx) hC.le]

/-- Transitivity of `PaperLib.SimpleGraph.AsympLE` when the target function `h` is nonnegative and
monotone on `[0, ∞)`. -/
theorem AsympLE.trans {f g h : ℝ → ℝ} (hfg : AsympLE f g) (hgh : AsympLE g h)
    (hh_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x) (hh_mono : MonotoneOn h (Set.Ici 0)) :
    AsympLE f h := by
  obtain ⟨C₁, hC₁, h₁⟩ := hfg
  obtain ⟨C₂, hC₂, h₂⟩ := hgh
  refine ⟨C₁ * C₂ + C₁, by positivity, fun x hx ↦ ?_⟩
  have hC₁x : 0 ≤ C₁ * x := mul_nonneg hC₁.le hx
  have hC₁₂x_nn : 0 ≤ C₁ * C₂ * x := mul_nonneg (mul_nonneg hC₁.le hC₂.le) hx
  have hCx_nn : 0 ≤ (C₁ * C₂ + C₁) * x := mul_nonneg (by positivity) hx
  have hCx_le : C₁ * C₂ * x ≤ (C₁ * C₂ + C₁) * x := by
    nlinarith [mul_nonneg hC₁.le hx]
  have h_mono : h (C₁ * C₂ * x) ≤ h ((C₁ * C₂ + C₁) * x) :=
    hh_mono hC₁₂x_nn hCx_nn hCx_le
  have h_nn : 0 ≤ h ((C₁ * C₂ + C₁) * x) := hh_nonneg _ hCx_nn
  calc f x ≤ C₁ * g (C₁ * x) + C₁ := h₁ x hx
    _ ≤ C₁ * (C₂ * h (C₂ * (C₁ * x)) + C₂) + C₁ := by
        linarith [mul_le_mul_of_nonneg_left (h₂ (C₁ * x) hC₁x) hC₁.le]
    _ = (C₁ * C₂) * h (C₁ * C₂ * x) + (C₁ * C₂ + C₁) := by
        rw [mul_comm C₂ (C₁ * x), mul_assoc, mul_comm x C₂, ← mul_assoc]
        ring
    _ ≤ (C₁ * C₂) * h ((C₁ * C₂ + C₁) * x) + (C₁ * C₂ + C₁) := by
        linarith [mul_le_mul_of_nonneg_left h_mono (mul_nonneg hC₁.le hC₂.le)]
    _ ≤ (C₁ * C₂ + C₁) * h ((C₁ * C₂ + C₁) * x) + (C₁ * C₂ + C₁) := by
        linarith [mul_le_mul_of_nonneg_right (by linarith : C₁ * C₂ ≤ C₁ * C₂ + C₁) h_nn]

/-- Sharpness of the nonnegativity/monotonicity guard on `AsympLE.trans`: unconditional
transitivity fails on constant negative functions. -/
theorem not_asympLE_trans_unconditional :
    ∃ f g h : ℝ → ℝ, AsympLE f g ∧ AsympLE g h ∧ ¬ AsympLE f h := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ -1, ?_, ?_, ?_⟩
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by norm_num⟩
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by norm_num⟩
  · rintro ⟨C, _, hle⟩
    have h0 := hle 0 le_rfl
    linarith

/-- Transitivity of `PaperLib.SimpleGraph.AsympEquiv` when `f` and `h` are nonnegative and
monotone on `[0, ∞)`. -/
theorem AsympEquiv.trans {f g h : ℝ → ℝ} (hfg : AsympEquiv f g) (hgh : AsympEquiv g h)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hh_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x) (hh_mono : MonotoneOn h (Set.Ici 0)) :
    AsympEquiv f h :=
  ⟨hfg.1.trans hgh.1 hh_nonneg hh_mono, hgh.2.trans hfg.2 hf_nonneg hf_mono⟩

/-- Upgrading an asymmetric linear-plus-constant bound `f x ≤ C * g (C * x) + D` on `[0, ∞)` to
`SimpleGraph.AsympLE f g` when `g` is nonnegative and monotone on `[0, ∞)`. -/
theorem AsympLE.of_le_add {f g : ℝ → ℝ} {C D : ℝ} (hC : 0 < C)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hle : ∀ x : ℝ, 0 ≤ x → f x ≤ C * g (C * x) + D) : AsympLE f g := by
  refine ⟨max C D, lt_of_lt_of_le hC (le_max_left _ _), fun x hx ↦ ?_⟩
  have hCx_nn : 0 ≤ C * x := mul_nonneg hC.le hx
  have hMx_nn : 0 ≤ max C D * x := mul_nonneg (lt_of_lt_of_le hC (le_max_left _ _)).le hx
  have h_mono : g (C * x) ≤ g (max C D * x) :=
    hg_mono hCx_nn hMx_nn (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  have h_nn : 0 ≤ g (max C D * x) := hg_nonneg _ hMx_nn
  calc f x ≤ C * g (C * x) + D := hle x hx
    _ ≤ C * g (max C D * x) + D := by
        linarith [mul_le_mul_of_nonneg_left h_mono hC.le]
    _ ≤ max C D * g (max C D * x) + max C D := by
        linarith [mul_le_mul_of_nonneg_right (le_max_left C D) h_nn, le_max_right C D]

/-- Upgrading an eventual asymptotic bound (with boundedness on `[0, x₀]`) to `AsympLE f g` when
`g` is nonnegative and monotone on `[0, ∞)`. -/
theorem AsympLE.of_le_eventually {f g : ℝ → ℝ} {x₀ C M : ℝ} (hC : 0 < C)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hbdd : ∀ x : ℝ, 0 ≤ x → x ≤ x₀ → f x ≤ M)
    (hevent : ∀ x : ℝ, x₀ ≤ x → f x ≤ C * g (C * x) + C) : AsympLE f g := by
  refine ⟨max C M, lt_of_lt_of_le hC (le_max_left _ _), fun x hx ↦ ?_⟩
  have hMx_nn : 0 ≤ max C M * x := mul_nonneg (lt_of_lt_of_le hC (le_max_left _ _)).le hx
  have h_nn : 0 ≤ g (max C M * x) := hg_nonneg _ hMx_nn
  by_cases hx₀ : x ≤ x₀
  · have hM_le : M ≤ max C M := le_max_right C M
    have hmul_nn : 0 ≤ max C M * g (max C M * x) :=
      mul_nonneg (lt_of_lt_of_le hC (le_max_left _ _)).le h_nn
    linarith [hbdd x hx hx₀]
  · have hx_ge : x₀ ≤ x := (not_le.mp hx₀).le
    have hCx_nn : 0 ≤ C * x := mul_nonneg hC.le hx
    have h_mono : g (C * x) ≤ g (max C M * x) :=
      hg_mono hCx_nn hMx_nn (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    calc f x ≤ C * g (C * x) + C := hevent x hx_ge
      _ ≤ C * g (max C M * x) + C := by
          linarith [mul_le_mul_of_nonneg_left h_mono hC.le]
      _ ≤ max C M * g (max C M * x) + max C M := by
          linarith [mul_le_mul_of_nonneg_right (le_max_left C M) h_nn, le_max_left C M]

/-- Left nonnegative constant scaling for `PaperLib.SimpleGraph.AsympLE`. -/
theorem AsympLE.const_mul_left {f g : ℝ → ℝ} (h : AsympLE f g) {c : ℝ} (hc : 0 ≤ c)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    AsympLE (fun x ↦ c * f x) g := by
  obtain ⟨C, hC, hfg⟩ := h
  refine ⟨max C (c * C), lt_of_lt_of_le hC (le_max_left _ _), fun x hx ↦ ?_⟩
  have hCx_nn : 0 ≤ C * x := mul_nonneg hC.le hx
  have hMx_nn : 0 ≤ max C (c * C) * x := mul_nonneg (lt_of_lt_of_le hC (le_max_left _ _)).le hx
  have h_mono : g (C * x) ≤ g (max C (c * C) * x) :=
    hg_mono hCx_nn hMx_nn (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  have h_nn : 0 ≤ g (max C (c * C) * x) := hg_nonneg _ hMx_nn
  calc c * f x ≤ c * (C * g (C * x) + C) := mul_le_mul_of_nonneg_left (hfg x hx) hc
    _ = (c * C) * g (C * x) + c * C := by ring
    _ ≤ (c * C) * g (max C (c * C) * x) + c * C := by
        linarith [mul_le_mul_of_nonneg_left h_mono (mul_nonneg hc hC.le)]
    _ ≤ max C (c * C) * g (max C (c * C) * x) + max C (c * C) := by
        linarith [mul_le_mul_of_nonneg_right (le_max_right C (c * C)) h_nn,
          le_max_right C (c * C)]

/-- Right positive constant scaling for `PaperLib.SimpleGraph.AsympLE`. -/
theorem AsympLE.const_mul_right {f g : ℝ → ℝ} (h : AsympLE f g) {c : ℝ} (hc : 0 < c)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    AsympLE f (fun x ↦ c * g x) := by
  obtain ⟨C, hC, hfg⟩ := h
  let C' : ℝ := max C (C / c)
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', hC', fun x hx ↦ ?_⟩
  have hCx_nn : 0 ≤ C * x := mul_nonneg hC.le hx
  have hC'x_nn : 0 ≤ C' * x := mul_nonneg hC'.le hx
  have h_mono : g (C * x) ≤ g (C' * x) :=
    hg_mono hCx_nn hC'x_nn (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  have h_nn : 0 ≤ g (C' * x) := hg_nonneg _ hC'x_nn
  have hC_le_mul : C ≤ C' * c := by
    have hdiv : C / c ≤ C' := le_max_right _ _
    calc C = (C / c) * c := by field_simp
      _ ≤ C' * c := mul_le_mul_of_nonneg_right hdiv hc.le
  calc f x ≤ C * g (C * x) + C := hfg x hx
    _ ≤ C * g (C' * x) + C := by linarith [mul_le_mul_of_nonneg_left h_mono hC.le]
    _ ≤ (C' * c) * g (C' * x) + C' := by
        linarith [mul_le_mul_of_nonneg_right hC_le_mul h_nn, le_max_left C (C / c)]
    _ = C' * (c * g (C' * x)) + C' := by ring

/-- Positive constant scaling preserves asymptotic equivalence on nonnegative monotone functions. -/
theorem AsympEquiv.const_mul {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    AsympEquiv (fun x ↦ c * f x) f :=
  ⟨(AsympLE.refl f).const_mul_left hc.le hf_nonneg hf_mono,
    (AsympLE.refl f).const_mul_right hc hf_nonneg hf_mono⟩

/-- The logarithmic shift `x ↦ Real.log (1 + x)` is asymptotically equivalent to
`x ↦ Real.log (2 + x)`. -/
theorem asympEquiv_log_add_one_log_add_two :
    AsympEquiv (fun x ↦ Real.log (1 + x)) (fun x ↦ Real.log (2 + x)) := by
  constructor
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hlog : Real.log (1 + x) ≤ Real.log (2 + 1 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    simp only [one_mul] at hlog ⊢
    linarith
  · refine ⟨2, by norm_num, fun x hx ↦ ?_⟩
    have h1 : 2 + x ≤ 2 * (1 + 2 * x) := by linarith
    have hlog_le : Real.log (2 + x) ≤ Real.log (2 * (1 + 2 * x)) :=
      Real.log_le_log (by linarith) h1
    have hlog_mul : Real.log (2 * (1 + 2 * x)) = Real.log 2 + Real.log (1 + 2 * x) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog2 : Real.log 2 ≤ 1 := by
      have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) hexp
        _ = 1 := Real.log_exp 1
    have hlog_nn : 0 ≤ Real.log (1 + 2 * x) := Real.log_nonneg (by linarith)
    dsimp only
    linarith

end Asymptotic

/-! ### 2. Cut Sets and Cut Numbers -/

section CutNumber

/-- A finite vertex subset `S : Finset V` is a cut set of a finite graph `Γ` if every connected
component of `Γ - S` has at most half of the vertices of `Γ`. -/
def IsCutSet {V : Type*} [Fintype V] (Γ : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ c : (Γ.induce {v : V | v ∉ S}).ConnectedComponent, 2 * Nat.card c.supp ≤ Fintype.card V

/-- Characterization of `PaperLib.SimpleGraph.IsCutSet`. -/
theorem isCutSet_iff {V : Type*} [Fintype V] (Γ : SimpleGraph V) (S : Finset V) :
    IsCutSet Γ S ↔
      ∀ c : (Γ.induce {v : V | v ∉ S}).ConnectedComponent, 2 * Nat.card c.supp ≤ Fintype.card V :=
  Iff.rfl

/-- The full vertex set `Finset.univ` is always a cut set. -/
theorem isCutSet_univ {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    IsCutSet Γ Finset.univ := by
  intro c
  obtain ⟨⟨v, hv⟩, _⟩ := c.exists_rep
  exact absurd (Finset.mem_univ v) hv

/-- The cut number `cutNumber Γ` is the minimum cardinality of a cut set of `Γ`. -/
noncomputable def cutNumber {V : Type*} [Fintype V] (Γ : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsCutSet Γ S}

/-- Definitional characterization of `PaperLib.SimpleGraph.cutNumber`. -/
theorem cutNumber_def {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    cutNumber Γ = sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsCutSet Γ S} := by
  rfl

/-- Independence of `PaperLib.SimpleGraph.cutNumber` from the choice of `Fintype` instance on
`V`. -/
theorem cutNumber_congr_fintype {V : Type*} (h₁ h₂ : Fintype V) (Γ : SimpleGraph V) :
    @cutNumber V h₁ Γ = @cutNumber V h₂ Γ := by
  obtain rfl : h₁ = h₂ := Subsingleton.elim h₁ h₂
  rfl

/-- Attainment of `PaperLib.SimpleGraph.cutNumber`: there exists a cut set of cardinality
`cutNumber Γ`. -/
theorem exists_isCutSet_card_eq_cutNumber {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    ∃ S : Finset V, S.card = cutNumber Γ ∧ IsCutSet Γ S := by
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsCutSet Γ S}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, isCutSet_univ Γ⟩
  exact Nat.sInf_mem hne

/-- Every cut set `S` gives an upper bound `cutNumber Γ ≤ S.card`. -/
theorem cutNumber_le_of_isCutSet {V : Type*} [Fintype V] {Γ : SimpleGraph V} {S : Finset V}
    (hS : IsCutSet Γ S) : cutNumber Γ ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Universal upper bound `cutNumber Γ ≤ Fintype.card V`. -/
theorem cutNumber_le_card {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    cutNumber Γ ≤ Fintype.card V :=
  (cutNumber_le_of_isCutSet (isCutSet_univ Γ)).trans_eq Finset.card_univ

/-- Lower bound characterization `k ≤ cutNumber Γ`. -/
theorem le_cutNumber_iff {V : Type*} [Fintype V] {Γ : SimpleGraph V} {k : ℕ} :
    k ≤ cutNumber Γ ↔ ∀ S : Finset V, IsCutSet Γ S → k ≤ S.card := by
  constructor
  · intro hk S hS
    exact hk.trans (cutNumber_le_of_isCutSet hS)
  · intro h
    obtain ⟨S, hcard, hS⟩ := exists_isCutSet_card_eq_cutNumber Γ
    rw [← hcard]
    exact h S hS

/-- Graph isomorphisms map cut sets to cut sets. -/
theorem Iso.isCutSet_image {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) {S : Finset V}
    (hS : IsCutSet Γ₁ S) : IsCutSet Γ₂ (S.image e) := by
  have hbij : Set.BijOn e {v : V | v ∉ S} {w : W | w ∉ S.image e} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro v hv hw
      rw [Finset.mem_image] at hw
      obtain ⟨v', hv', heq⟩ := hw
      exact hv (e.injective heq ▸ hv')
    · intro w hw
      refine ⟨e.symm w, fun hv' ↦ hw ?_, e.apply_symm_apply w⟩
      exact Finset.mem_image.mpr ⟨e.symm w, hv', e.apply_symm_apply w⟩
  let e' : Γ₁.induce {v : V | v ∉ S} ≃g Γ₂.induce {w : W | w ∉ S.image e} := e.induce hbij
  intro c₂
  let c₁ := e'.connectedComponentEquiv.symm c₂
  have hcard_supp : Nat.card c₂.supp = Nat.card c₁.supp := by
    have hsymm : e'.connectedComponentEquiv c₁ = c₂ :=
      e'.connectedComponentEquiv.apply_symm_apply c₂
    calc Nat.card c₂.supp = Nat.card (e'.connectedComponentEquiv c₁).supp := by rw [hsymm]
      _ = Nat.card c₁.supp := (Nat.card_congr (ConnectedComponent.isoEquivSupp e' c₁)).symm
  rw [hcard_supp, ← Fintype.card_congr e.toEquiv]
  exact hS c₁

/-- Invariance of `PaperLib.SimpleGraph.cutNumber` under graph isomorphism. -/
theorem cutNumber_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    cutNumber Γ₁ = cutNumber Γ₂ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S₂, hcard₂, hS₂⟩ := exists_isCutSet_card_eq_cutNumber Γ₂
    have hS₁ : IsCutSet Γ₁ (S₂.image e.symm) := Iso.isCutSet_image e.symm hS₂
    calc cutNumber Γ₁ ≤ (S₂.image e.symm).card := cutNumber_le_of_isCutSet hS₁
      _ = S₂.card := Finset.card_image_of_injective _ e.symm.injective
      _ = cutNumber Γ₂ := hcard₂
  · obtain ⟨S₁, hcard₁, hS₁⟩ := exists_isCutSet_card_eq_cutNumber Γ₁
    have hS₂ : IsCutSet Γ₂ (S₁.image e) := Iso.isCutSet_image e hS₁
    calc cutNumber Γ₂ ≤ (S₁.image e).card := cutNumber_le_of_isCutSet hS₂
      _ = S₁.card := Finset.card_image_of_injective _ e.injective
      _ = cutNumber Γ₁ := hcard₁

/-- Monotonicity of `PaperLib.SimpleGraph.cutNumber` under subgraph inclusion on the same vertex
type. -/
theorem cutNumber_le_of_le {V : Type*} [Fintype V] {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) :
    cutNumber Γ₁ ≤ cutNumber Γ₂ := by
  obtain ⟨S, hcard, hS⟩ := exists_isCutSet_card_eq_cutNumber Γ₂
  rw [← hcard]
  refine cutNumber_le_of_isCutSet fun c₁ ↦ ?_
  obtain ⟨v, hv⟩ := c₁.exists_rep
  have hle_ind : Γ₁.induce {v : V | v ∉ S} ≤ Γ₂.induce {v : V | v ∉ S} :=
    fun _ _ hadj ↦ h hadj
  let c₂ : (Γ₂.induce {v : V | v ∉ S}).ConnectedComponent :=
    (Γ₂.induce {v : V | v ∉ S}).connectedComponentMk v
  have hsub : c₁.supp ⊆ c₂.supp := by
    have hv₁ : v ∈ c₁.supp := hv
    rw [ConnectedComponent.mem_supp_iff] at hv₁
    rw [← hv₁]
    exact ConnectedComponent.connectedComponentMk_supp_subset_supp hle_ind c₂ rfl
  have hcard_le : Nat.card c₁.supp ≤ Nat.card c₂.supp :=
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  exact (Nat.mul_le_mul_left 2 hcard_le).trans (hS c₂)

/-- Cut number of the edgeless graph when `IsEmpty V`. -/
theorem cutNumber_bot_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] :
    cutNumber (⊥ : SimpleGraph V) = 0 := by
  have hle : cutNumber (⊥ : SimpleGraph V) ≤ Fintype.card V := cutNumber_le_card _
  simpa [Fintype.card_eq_zero] using hle

/-- Cut number of the edgeless graph on a 1-element type is `1`. -/
theorem cutNumber_bot_of_card_eq_one {V : Type*} [Fintype V] (hV : Fintype.card V = 1) :
    cutNumber (⊥ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (cutNumber_le_card _).trans_eq hV
  · rw [le_cutNumber_iff]
    intro S hS
    by_contra hlt
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let c := ((⊥ : SimpleGraph V).induce {x : V | x ∉ (∅ : Finset V)}).connectedComponentMk
      ⟨v, Finset.notMem_empty v⟩
    have hc := hS c
    have h1 : 1 ≤ Nat.card c.supp :=
      Nat.card_pos_iff.mpr ⟨c.nonempty_supp.to_subtype, inferInstance⟩
    omega

/-- Cut number of the edgeless graph when `2 ≤ Fintype.card V` is `0`. -/
theorem cutNumber_bot_of_two_le {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    cutNumber (⊥ : SimpleGraph V) = 0 := by
  rw [← Nat.le_zero, ← Finset.card_empty (α := V)]
  refine cutNumber_le_of_isCutSet fun c ↦ ?_
  obtain ⟨v, hv⟩ := c.exists_rep
  have hsub : c.supp ⊆ {v} := by
    intro w hw
    have hreach : ((⊥ : SimpleGraph V).induce {x : V | x ∉ (∅ : Finset V)}).Reachable v w :=
      c.reachable_of_mem_supp hv hw
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  have hcard_le : Nat.card c.supp ≤ 1 := by
    have h1 : Nat.card ({v} : Set {x : V | x ∉ (∅ : Finset V)}) = 1 := by simp
    rw [← h1]
    exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  omega

/-- Exact formula for the cut number of the edgeless graph `⊥`. -/
theorem cutNumber_bot {V : Type*} [Fintype V] :
    cutNumber (⊥ : SimpleGraph V) = if Fintype.card V = 1 then 1 else 0 := by
  split_ifs with h1
  · exact cutNumber_bot_of_card_eq_one h1
  · by_cases h0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      exact cutNumber_bot_of_isEmpty
    · exact cutNumber_bot_of_two_le (by omega)

/-- Exact formula for the cut number of the complete graph `⊤`: `(Fintype.card V + 1) / 2`. -/
theorem cutNumber_completeGraph {V : Type*} [Fintype V] :
    cutNumber (⊤ : SimpleGraph V) = (Fintype.card V + 1) / 2 := by
  classical
  have hle_n : (Fintype.card V + 1) / 2 ≤ Fintype.card V := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hle_n
    rw [← hS_card]
    refine cutNumber_le_of_isCutSet fun c ↦ ?_
    have hcard_c : Nat.card c.supp ≤ Fintype.card {v : V | v ∉ S} := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.card_le_card_of_injective (Subtype.val : c.supp → {v : V | v ∉ S})
          Subtype.val_injective)
    have hcard_compl : Fintype.card {v : V | v ∉ S} = Fintype.card V - S.card := by
      have e : {v : V | v ∉ S} ≃ (Sᶜ : Finset V) :=
        ⟨fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mpr hv⟩,
          fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mp hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl]
    omega
  · rw [le_cutNumber_iff]
    intro S hS
    by_cases hfull : S.card = Fintype.card V
    · omega
    · have hS_lt : S.card < Fintype.card V := lt_of_le_of_ne (Finset.card_le_univ S) hfull
      have hcard_compl : Fintype.card {v : V | v ∉ S} = Fintype.card V - S.card := by
        have e : {v : V | v ∉ S} ≃ (Sᶜ : Finset V) :=
          ⟨fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mpr hv⟩,
            fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mp hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl]
      have hne_compl : Nonempty {v : V | v ∉ S} :=
        Fintype.card_pos_iff.mp (by rw [hcard_compl]; omega)
      obtain ⟨v₀⟩ := hne_compl
      have hind_top : (⊤ : SimpleGraph V).induce {v : V | v ∉ S} = ⊤ := by
        ext ⟨a, _⟩ ⟨b, _⟩
        simp
      let c : ((⊤ : SimpleGraph V).induce {v : V | v ∉ S}).ConnectedComponent :=
        ((⊤ : SimpleGraph V).induce {v : V | v ∉ S}).connectedComponentMk v₀
      have hsupp_univ : c.supp = Set.univ := by
        ext x
        rw [ConnectedComponent.mem_supp_iff]
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        refine ConnectedComponent.sound ?_
        rw [hind_top]
        exact reachable_top
      have hcard_c : Nat.card c.supp = Fintype.card V - S.card := by
        rw [hsupp_univ, Nat.card_univ, Nat.card_eq_fintype_card, hcard_compl]
      have hc := hS c
      rw [hcard_c] at hc
      omega

end CutNumber

/-! ### 3. Disjoint Unions and Separation Profiles -/

section SeparationProfile

/-- Indexed disjoint union `SimpleGraph.sigma G` of a family of simple graphs `G i` on
`Σ i, V i`, with no edges between distinct summands. -/
def sigma {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun ⟨i, u⟩ ⟨_, hadj⟩ ↦ (G i).irrefl hadj⟩

/-- Adjacency characterization in `PaperLib.SimpleGraph.sigma`. -/
@[simp]
theorem sigma_adj {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    {i : ι} (u v : V i) :
    (sigma G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v :=
  ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨rfl, h⟩⟩

/-- Adjacency in `PaperLib.SimpleGraph.sigma` implies equality of component indices. -/
theorem sigma_adj_fst_eq {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : Σ i, V i} (h : (sigma G).Adj x y) : x.1 = y.1 :=
  h.1

/-- Canonical graph homomorphism embedding `G i` into `SimpleGraph.sigma G`. -/
def sigmaHom {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) (i : ι) :
    G i →g sigma G where
  toFun v := ⟨i, v⟩
  map_rel' h := ⟨rfl, h⟩

/-- The canonical homomorphism `PaperLib.SimpleGraph.sigmaHom` is injective. -/
theorem sigmaHom_injective {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) (i : ι) :
    Function.Injective (sigmaHom G i) := by
  intro a b h
  cases h
  rfl

/-- The separation profile `separationProfile X r` of a graph `X`: `0` for `r < 1`, and
otherwise the supremum of `cutNumber H.coe` over finite subgraphs `H` of `X` of order `≤ r`. -/
noncomputable def separationProfile {V : Type*} (X : SimpleGraph V) (r : ℝ) : ℝ :=
  if r < 1 then 0
  else sSup {x : ℝ | ∃ (H : X.Subgraph) (_ : Fintype H.verts),
    (Fintype.card H.verts : ℝ) ≤ r ∧ x = (cutNumber H.coe : ℝ)}

/-- For `r < 1`, `separationProfile X r = 0`. -/
theorem separationProfile_of_lt_one {V : Type*} (X : SimpleGraph V) {r : ℝ} (hr : r < 1) :
    separationProfile X r = 0 := by
  simp [separationProfile, hr]

/-- For `1 ≤ r`, `separationProfile X r` is the `sSup` of cut numbers of finite subgraphs of
order at most `r`. -/
theorem separationProfile_of_one_le {V : Type*} (X : SimpleGraph V) {r : ℝ} (hr : 1 ≤ r) :
    separationProfile X r = sSup {x : ℝ | ∃ (H : X.Subgraph) (_ : Fintype H.verts),
      (Fintype.card H.verts : ℝ) ≤ r ∧ x = (cutNumber H.coe : ℝ)} := by
  simp [separationProfile, not_lt.mpr hr]

private lemma separationProfile_set_nonempty {V : Type*} (X : SimpleGraph V) {r : ℝ}
    (hr : 1 ≤ r) :
    {x : ℝ | ∃ (H : X.Subgraph) (_ : Fintype H.verts),
      (Fintype.card H.verts : ℝ) ≤ r ∧ x = (cutNumber H.coe : ℝ)}.Nonempty := by
  have hempty : Fintype (⊥ : X.Subgraph).verts := by
    change Fintype (∅ : Set V)
    infer_instance
  have hEmpty : IsEmpty (⊥ : X.Subgraph).verts := ⟨fun ⟨_, hv⟩ ↦ hv⟩
  refine ⟨0, ⊥, hempty, ?_, ?_⟩
  · have h0 : Fintype.card (⊥ : X.Subgraph).verts = 0 := Fintype.card_eq_zero_iff.mpr hEmpty
    rw [h0, Nat.cast_zero]
    linarith
  · have hc : cutNumber (⊥ : X.Subgraph).coe = 0 := by
      have hle := @cutNumber_le_card _ hempty (⊥ : X.Subgraph).coe
      have h0 : Fintype.card (⊥ : X.Subgraph).verts = 0 := Fintype.card_eq_zero_iff.mpr hEmpty
      omega
    rw [hc, Nat.cast_zero]

private lemma separationProfile_set_bddAbove {V : Type*} (X : SimpleGraph V) (r : ℝ) :
    BddAbove {x : ℝ | ∃ (H : X.Subgraph) (_ : Fintype H.verts),
      (Fintype.card H.verts : ℝ) ≤ r ∧ x = (cutNumber H.coe : ℝ)} := by
  refine ⟨r, ?_⟩
  rintro x ⟨H, hF, hcard, rfl⟩
  have hle : (cutNumber H.coe : ℝ) ≤ (Fintype.card H.verts : ℝ) := by
    exact_mod_cast cutNumber_le_card H.coe
  exact hle.trans hcard

/-- Nonnegativity of `PaperLib.SimpleGraph.separationProfile`. -/
theorem separationProfile_nonneg {V : Type*} (X : SimpleGraph V) (r : ℝ) :
    0 ≤ separationProfile X r := by
  by_cases hr : r < 1
  · simp [separationProfile_of_lt_one X hr]
  · have hr1 : 1 ≤ r := not_lt.mp hr
    rw [separationProfile_of_one_le X hr1]
    refine le_csSup_of_le (separationProfile_set_bddAbove X r) ?_ le_rfl
    have hempty : Fintype (⊥ : X.Subgraph).verts := by
      change Fintype (∅ : Set V)
      infer_instance
    have hEmpty : IsEmpty (⊥ : X.Subgraph).verts := ⟨fun ⟨_, hv⟩ ↦ hv⟩
    refine ⟨⊥, hempty, ?_, ?_⟩
    · have h0 : Fintype.card (⊥ : X.Subgraph).verts = 0 := Fintype.card_eq_zero_iff.mpr hEmpty
      rw [h0, Nat.cast_zero]
      linarith
    · have hc : cutNumber (⊥ : X.Subgraph).coe = 0 := by
        have hle := @cutNumber_le_card _ hempty (⊥ : X.Subgraph).coe
        have h0 : Fintype.card (⊥ : X.Subgraph).verts = 0 := Fintype.card_eq_zero_iff.mpr hEmpty
        omega
      rw [hc, Nat.cast_zero]

/-- Upper bound `separationProfile X r ≤ r` for `0 ≤ r`. -/
theorem separationProfile_le_self {V : Type*} (X : SimpleGraph V) {r : ℝ} (hr : 0 ≤ r) :
    separationProfile X r ≤ r := by
  by_cases hlt : r < 1
  · simp [separationProfile_of_lt_one X hlt, hr]
  · rw [separationProfile_of_one_le X (not_lt.mp hlt)]
    exact csSup_le (separationProfile_set_nonempty X (not_lt.mp hlt))
      fun x hx ↦ by
        obtain ⟨H, hF, hcard, rfl⟩ := hx
        have hle : (cutNumber H.coe : ℝ) ≤ (Fintype.card H.verts : ℝ) := by
          exact_mod_cast cutNumber_le_card H.coe
        exact hle.trans hcard

/-- Monotonicity of `PaperLib.SimpleGraph.separationProfile` in the radius parameter `r`. -/
theorem separationProfile_mono {V : Type*} (X : SimpleGraph V) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    separationProfile X r₁ ≤ separationProfile X r₂ := by
  by_cases h1 : r₁ < 1
  · rw [separationProfile_of_lt_one X h1]
    exact separationProfile_nonneg X r₂
  · have h2 : 1 ≤ r₂ := (not_lt.mp h1).trans h
    rw [separationProfile_of_one_le X (not_lt.mp h1), separationProfile_of_one_le X h2]
    refine csSup_le (separationProfile_set_nonempty X (not_lt.mp h1)) ?_
    rintro x ⟨H, hF, hcard, rfl⟩
    exact le_csSup (separationProfile_set_bddAbove X r₂) ⟨H, hF, hcard.trans h, rfl⟩

/-- Monotonicity of `separationProfile X` as a `Monotone` predicate. -/
theorem monotone_separationProfile {V : Type*} (X : SimpleGraph V) :
    Monotone (separationProfile X) :=
  fun _ _ h ↦ separationProfile_mono X h

/-- Any finite graph `X` of order `≤ r` satisfies `(cutNumber X : ℝ) ≤ separationProfile X r`. -/
theorem cutNumber_le_separationProfile {V : Type*} [Fintype V] (X : SimpleGraph V) {r : ℝ}
    (hr : (Fintype.card V : ℝ) ≤ r) : (cutNumber X : ℝ) ≤ separationProfile X r := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have hc : cutNumber X = 0 := by
      have hle := cutNumber_le_card X
      omega
    rw [hc, Nat.cast_zero]
    exact separationProfile_nonneg X r
  · have hr1 : 1 ≤ r := by
      have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hV
      exact h1.trans hr
    rw [separationProfile_of_one_le X hr1]
    have hF : Fintype (⊤ : X.Subgraph).verts := by
      change Fintype (Set.univ : Set V)
      infer_instance
    refine le_csSup (separationProfile_set_bddAbove X r) ⟨⊤, hF, ?_, ?_⟩
    · have hcard : Fintype.card (⊤ : X.Subgraph).verts = Fintype.card V := by
        simp
      simpa [hcard] using hr
    · have hiso : (⊤ : X.Subgraph).coe ≃g X := Subgraph.topIso
      exact congrArg (Nat.cast : ℕ → ℝ) (cutNumber_eq_of_iso hiso).symm

/-- Attainment of `separationProfile X r` for `1 ≤ r` by a finite subgraph `H` of `X` with
`Fintype.card H.verts ≤ r`. -/
theorem exists_subgraph_cutNumber_eq_separationProfile {V : Type*} (X : SimpleGraph V) {r : ℝ}
    (hr : 1 ≤ r) :
    ∃ (H : X.Subgraph) (_ : Fintype H.verts),
      (Fintype.card H.verts : ℝ) ≤ r ∧ (cutNumber H.coe : ℝ) = separationProfile X r := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (H : X.Subgraph) (_ : Fintype H.verts),
    (Fintype.card H.verts : ℝ) ≤ r ∧ cutNumber H.coe = k
  let S_nat : Finset ℕ := (Finset.range (Nat.floor r + 1)).filter P
  have h0_mem : 0 ∈ S_nat := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos _, ?_⟩
    have hempty : Fintype (⊥ : X.Subgraph).verts := by
      change Fintype (∅ : Set V)
      infer_instance
    have hEmpty : IsEmpty (⊥ : X.Subgraph).verts := ⟨fun ⟨_, hv⟩ ↦ hv⟩
    refine ⟨⊥, hempty, ?_, ?_⟩
    · have h0 : Fintype.card (⊥ : X.Subgraph).verts = 0 := Fintype.card_eq_zero_iff.mpr hEmpty
      rw [h0, Nat.cast_zero]
      linarith
    · exact @cutNumber_bot_of_isEmpty _ hempty hEmpty
  have hne : S_nat.Nonempty := ⟨0, h0_mem⟩
  let m : ℕ := S_nat.max' hne
  have hm_mem : m ∈ S_nat := Finset.max'_mem S_nat hne
  obtain ⟨H, hF, hcard, hcut⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨H, hF, hcard, ?_⟩
  rw [hcut, separationProfile_of_one_le X hr]
  refine le_antisymm ?_ ?_
  · exact le_csSup (separationProfile_set_bddAbove X r) ⟨H, hF, hcard, by rw [hcut]⟩
  · refine csSup_le (separationProfile_set_nonempty X hr) ?_
    rintro x ⟨H', hF', hcard', rfl⟩
    have hk_le_floor : cutNumber H'.coe ≤ Nat.floor r := by
      have h1 : (cutNumber H'.coe : ℝ) ≤ r :=
        (by exact_mod_cast cutNumber_le_card H'.coe :
          (cutNumber H'.coe : ℝ) ≤ (Fintype.card H'.verts : ℝ)).trans hcard'
      exact Nat.le_floor h1
    have hk_mem : cutNumber H'.coe ∈ S_nat :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_floor),
        ⟨H', hF', hcard', rfl⟩⟩
    exact_mod_cast Finset.le_max' S_nat _ hk_mem

/-- If `Γ` embeds into `X` via an injective graph homomorphism `f : Γ →g X` and
`Fintype.card VΓ ≤ r`, then `(cutNumber Γ : ℝ) ≤ separationProfile X r`. -/
theorem separationProfile_le_of_subgraph_embed {VΓ VX : Type*} [Fintype VΓ]
    {Γ : SimpleGraph VΓ} {X : SimpleGraph VX} (f : Γ →g X) (hf : Function.Injective f)
    {r : ℝ} (hr : (Fintype.card VΓ : ℝ) ≤ r) :
    (cutNumber Γ : ℝ) ≤ separationProfile X r := by
  by_cases hV : Fintype.card VΓ = 0
  · have : IsEmpty VΓ := Fintype.card_eq_zero_iff.mp hV
    have hc : cutNumber Γ = 0 := by
      have hle := cutNumber_le_card Γ
      omega
    rw [hc, Nat.cast_zero]
    exact separationProfile_nonneg X r
  · have hr1 : 1 ≤ r := by
      have h1 : (1 : ℝ) ≤ (Fintype.card VΓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hV
      exact h1.trans hr
    let cp : Copy Γ X := f.toCopy hf
    let H : X.Subgraph := cp.toSubgraph
    let hiso : Γ ≃g H.coe := cp.isoToSubgraph
    have hF : Fintype H.verts := Fintype.ofEquiv VΓ hiso.toEquiv
    rw [separationProfile_of_one_le X hr1]
    refine le_csSup (separationProfile_set_bddAbove X r) ⟨H, hF, ?_, ?_⟩
    · have hcard : Fintype.card H.verts = Fintype.card VΓ :=
        (Fintype.card_congr hiso.toEquiv).symm
      simpa [hcard] using hr
    · exact congrArg (Nat.cast : ℕ → ℝ) (cutNumber_eq_of_iso hiso)

/-- Injective graph homomorphisms preserve ordering of separation profiles. -/
theorem separationProfile_le_of_injective_hom {V₁ V₂ : Type*}
    {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂} (f : X₁ →g X₂) (hf : Function.Injective f)
    (r : ℝ) : separationProfile X₁ r ≤ separationProfile X₂ r := by
  by_cases hr : r < 1
  · simp [separationProfile_of_lt_one, hr]
  · have hr1 : 1 ≤ r := not_lt.mp hr
    obtain ⟨H, hF, hcard, hcut⟩ := exists_subgraph_cutNumber_eq_separationProfile X₁ hr1
    rw [← hcut]
    let g : H.coe →g X₂ := f.comp H.hom
    have hg : Function.Injective g := hf.comp Subgraph.hom_injective
    exact separationProfile_le_of_subgraph_embed g hg hcard

/-- Monotonicity of `PaperLib.SimpleGraph.separationProfile` under graph inclusion on the same
vertex type. -/
theorem separationProfile_le_of_le {V : Type*} {X₁ X₂ : SimpleGraph V} (h : X₁ ≤ X₂) (r : ℝ) :
    separationProfile X₁ r ≤ separationProfile X₂ r :=
  separationProfile_le_of_injective_hom (Hom.ofLE h) Function.injective_id r

/-- Invariance of `PaperLib.SimpleGraph.separationProfile` under graph isomorphism. -/
theorem separationProfile_eq_of_iso {V₁ V₂ : Type*}
    {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂} (e : X₁ ≃g X₂) (r : ℝ) :
    separationProfile X₁ r = separationProfile X₂ r :=
  le_antisymm
    (separationProfile_le_of_injective_hom e.toHom e.injective r)
    (separationProfile_le_of_injective_hom e.symm.toHom e.symm.injective r)

/-- Each summand's separation profile is bounded above by the separation profile of the disjoint
union `SimpleGraph.sigma G`. -/
theorem separationProfile_sigma_ge {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (i : ι) (r : ℝ) :
    separationProfile (G i) r ≤ separationProfile (sigma G) r :=
  separationProfile_le_of_injective_hom (sigmaHom G i) (sigmaHom_injective G i) r

private lemma cutNumber_subgraph_sigma_le {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (H : (sigma G).Subgraph) [Fintype H.verts] {r : ℝ}
    (hcard : (Fintype.card H.verts : ℝ) ≤ r) (hr : 1 ≤ r) :
    (cutNumber H.coe : ℝ) ≤ ⨆ i, separationProfile (G i) r := by
  classical
  have hBdd : BddAbove (Set.range fun i ↦ separationProfile (G i) r) := by
    refine ⟨r, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact separationProfile_le_self (G i) (by linarith)
  by_cases h_small : ∀ c : H.coe.ConnectedComponent,
      2 * Nat.card c.supp ≤ Fintype.card H.verts
  · have hcut0 : cutNumber H.coe = 0 := by
      rw [← Nat.le_zero, ← Finset.card_empty (α := H.verts)]
      refine cutNumber_le_of_isCutSet fun c ↦ ?_
      obtain ⟨v₀, hv₀⟩ := c.exists_rep
      let c₀ : H.coe.ConnectedComponent := H.coe.connectedComponentMk v₀.val
      have hsub : Subtype.val '' c.supp ⊆ c₀.supp := by
        rintro x ⟨⟨x', hx'⟩, hx_mem, rfl⟩
        rw [ConnectedComponent.mem_supp_iff]
        have hreach := c.reachable_of_mem_supp hv₀ hx_mem
        have hreach' : H.coe.Reachable v₀.val x' := hreach.map (Embedding.induce _).toHom
        exact ConnectedComponent.sound hreach'.symm
      have hle : Nat.card c.supp ≤ Nat.card c₀.supp := by
        let g : c.supp → c₀.supp := fun x ↦ ⟨x.val.val, hsub ⟨x.val, x.property, rfl⟩⟩
        have hg : Function.Injective g := fun a b hab ↦
          Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val) hab))
        exact Nat.card_le_card_of_injective g hg
      have h_c₀ := h_small c₀
      omega
    rw [hcut0, Nat.cast_zero]
    by_cases hι : IsEmpty ι
    · simp
    · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
      exact (separationProfile_nonneg (G i₀) r).trans (le_ciSup hBdd i₀)
  · push Not at h_small
    obtain ⟨c, hc_big⟩ := h_small
    obtain ⟨⟨v₀, hv₀⟩, hv₀_mem⟩ := c.exists_rep
    let i₀ : ι := v₀.1
    have h_same_idx : ∀ x ∈ c.supp, x.val.1 = i₀ := by
      intro x hx
      have hreach : H.coe.Reachable ⟨v₀, hv₀⟩ x := c.reachable_of_mem_supp hv₀_mem hx
      obtain ⟨w⟩ := hreach
      have hwalk : ∀ {a b : H.verts}, H.coe.Walk a b → a.val.1 = b.val.1 := by
        intro a b p
        induction p with
        | nil => rfl
        | cons hadj _ ih =>
          have hsig : (sigma G).Adj _ _ := H.adj_sub hadj
          exact hsig.1.trans ih
      exact (hwalk w).symm
    let f_emb : c.toSimpleGraph →g G i₀ := {
      toFun x := (h_same_idx x.val x.property) ▸ x.val.val.2
      map_rel' {a b} hadj := by
        obtain ⟨hfst, hG⟩ := H.adj_sub hadj
        have ha := h_same_idx a.val a.property
        have hb := h_same_idx b.val b.property
        rcases a with ⟨⟨⟨ia, va⟩, haH⟩, hac⟩
        rcases b with ⟨⟨⟨ib, vb⟩, hbH⟩, hbc⟩
        dsimp only at ha hb hfst hG
        subst ha
        subst hb
        exact hG
    }
    have hf_inj : Function.Injective f_emb := by
      intro a b hab
      have ha := h_same_idx a.val a.property
      have hb := h_same_idx b.val b.property
      rcases a with ⟨⟨⟨ia, va⟩, haH⟩, hac⟩
      rcases b with ⟨⟨⟨ib, vb⟩, hbH⟩, hbc⟩
      dsimp only at ha hb
      subst ha
      subst hb
      dsimp [f_emb] at hab
      subst hab
      rfl
    have hcard_c_le_H : Fintype.card c.supp ≤ Fintype.card H.verts := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.card_le_card_of_injective (Subtype.val : c.supp → H.verts) Subtype.val_injective)
    have hcard_c_le_r : (Fintype.card c.supp : ℝ) ≤ r :=
      (Nat.cast_le.mpr hcard_c_le_H).trans hcard
    have hc_le_sep : (cutNumber c.toSimpleGraph : ℝ) ≤ separationProfile (G i₀) r :=
      separationProfile_le_of_subgraph_embed f_emb hf_inj hcard_c_le_r
    obtain ⟨Sc, hSc_card, hSc_cut⟩ := exists_isCutSet_card_eq_cutNumber c.toSimpleGraph
    let S : Finset H.verts := Sc.image Subtype.val
    have hS_card : S.card ≤ cutNumber c.toSimpleGraph := by
      rw [← hSc_card]
      exact Finset.card_image_le
    have hS_cut : IsCutSet H.coe S := by
      intro d
      by_cases hd_meet : ∃ x ∈ d.supp, x.val ∈ c.supp
      · obtain ⟨x₀, hx₀_d, hx₀_c⟩ := hd_meet
        have hd_sub_c : ∀ y ∈ d.supp, y.val ∈ c.supp := by
          intro y hy_d
          have hreach : H.coe.Reachable x₀.val y.val :=
            (d.reachable_of_mem_supp hx₀_d hy_d).map (Embedding.induce _).toHom
          exact (c.mem_supp_iff _).mpr
            ((ConnectedComponent.sound hreach).symm.trans ((c.mem_supp_iff _).mp hx₀_c))
        have hnotmem_Sc : ∀ y (hy_d : y ∈ d.supp),
            (⟨y.val, hd_sub_c y hy_d⟩ : c.supp) ∉ Sc := by
          intro y hy_d hy_Sc
          have hy_S : y.val ∈ S := Finset.mem_image.mpr ⟨_, hy_Sc, rfl⟩
          exact y.property hy_S
        have hwalk_map : ∀ {u v : {v : H.verts | v ∉ S}}
            (w : (H.coe.induce {v : H.verts | v ∉ S}).Walk u v)
            (hu : u.val ∈ c.supp),
            ∃ (hv : v.val ∈ c.supp),
              (c.toSimpleGraph.induce {z : c.supp | z ∉ Sc}).Reachable
                ⟨⟨u.val, hu⟩, fun h ↦ u.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
                ⟨⟨v.val, hv⟩, fun h ↦ v.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ := by
          intro u v w
          induction w with
          | nil =>
            intro hu
            exact ⟨hu, Reachable.refl _⟩
          | @cons a b e hadj _ ih =>
            intro ha
            have hreach_ba : H.coe.Reachable b.val a.val :=
              (@Adj.reachable _ H.coe _ _ hadj).symm
            have hb : b.val ∈ c.supp := by
              rw [ConnectedComponent.mem_supp_iff] at ha ⊢
              exact (ConnectedComponent.sound hreach_ba).trans ha
            obtain ⟨he, hreach⟩ := ih hb
            have hadj_c : (c.toSimpleGraph.induce {z : c.supp | z ∉ Sc}).Adj
                ⟨⟨a.val, ha⟩, fun h ↦ a.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
                ⟨⟨b.val, hb⟩, fun h ↦ b.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩ := hadj
            exact ⟨he, Reachable.trans (Adj.reachable hadj_c) hreach⟩
        let z₀ : {z : c.supp | z ∉ Sc} :=
          ⟨⟨x₀.val, hx₀_c⟩, fun h ↦ x₀.property (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
        let d_c := (c.toSimpleGraph.induce {z : c.supp | z ∉ Sc}).connectedComponentMk z₀
        let f_d : d.supp → d_c.supp := fun y ↦
          ⟨⟨⟨y.val.val, hd_sub_c y.val y.property⟩, hnotmem_Sc y.val y.property⟩, by
            rw [ConnectedComponent.mem_supp_iff]
            apply ConnectedComponent.sound
            obtain ⟨w⟩ := d.reachable_of_mem_supp hx₀_d y.property
            obtain ⟨_, hreach⟩ := hwalk_map w hx₀_c
            exact hreach.symm⟩
        have hf_d_inj : Function.Injective f_d := by
          intro a b hab
          exact Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.val.val.val) hab))
        have hd_le_dc : Nat.card d.supp ≤ Nat.card d_c.supp :=
          Nat.card_le_card_of_injective f_d hf_d_inj
        have hdc_bound : 2 * Nat.card d_c.supp ≤ Nat.card c.supp := by
          have hc_eq : Fintype.card c = Nat.card c.supp := (Nat.card_eq_fintype_card).symm
          exact hc_eq ▸ hSc_cut d_c
        have hc_supp_le : Nat.card c.supp ≤ Fintype.card H.verts := by
          simpa only [Nat.card_eq_fintype_card] using hcard_c_le_H
        omega
      · let C_fin : Finset H.verts := Finset.univ.filter (· ∈ c.supp)
        let D_fin : Finset H.verts :=
          Finset.univ.filter (fun v ↦ ∃ hv : v ∉ S, (⟨v, hv⟩ : {v : H.verts | v ∉ S}) ∈ d.supp)
        have hdisj : Disjoint C_fin D_fin := by
          rw [Finset.disjoint_left]
          intro v hvC hvD
          rw [Finset.mem_filter] at hvC hvD
          obtain ⟨hvS, hvd⟩ := hvD.2
          exact hd_meet ⟨⟨v, hvS⟩, hvd, hvC.2⟩
        have hsum_le : C_fin.card + D_fin.card ≤ Fintype.card H.verts := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_univ _
        have hC_card : C_fin.card = Nat.card c.supp := by
          let eC : C_fin ≃ c.supp := {
            toFun x := ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
            invFun y := ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩
            left_inv _ := rfl
            right_inv _ := rfl
          }
          rw [← Fintype.card_coe C_fin, Fintype.card_congr eC, Nat.card_eq_fintype_card]
        have hD_card : D_fin.card = Nat.card d.supp := by
          let eD : D_fin ≃ d.supp := {
            toFun x := ⟨⟨x.val, (Finset.mem_filter.mp x.property).2.choose⟩,
              (Finset.mem_filter.mp x.property).2.choose_spec⟩
            invFun y := ⟨y.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.val.property,
              y.property⟩⟩
            left_inv _ := rfl
            right_inv _ := rfl
          }
          rw [← Fintype.card_coe D_fin, Fintype.card_congr eD, Nat.card_eq_fintype_card]
        omega
    have hH_le : cutNumber H.coe ≤ S.card := cutNumber_le_of_isCutSet hS_cut
    calc (cutNumber H.coe : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hH_le
      _ ≤ (cutNumber c.toSimpleGraph : ℝ) := by exact_mod_cast hS_card
      _ ≤ separationProfile (G i₀) r := hc_le_sep
      _ ≤ ⨆ i, separationProfile (G i) r := le_ciSup hBdd i₀

/-- Separation profile of a nonempty disjoint union `SimpleGraph.sigma G` equals the pointwise
supremum of the summand separation profiles. -/
theorem separationProfile_sigma_eq_iSup {ι : Type*} [Nonempty ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (r : ℝ) :
    separationProfile (sigma G) r = ⨆ i, separationProfile (G i) r := by
  have hBdd : BddAbove (Set.range fun i ↦ separationProfile (G i) r) := by
    refine ⟨max r 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hr : r < 1
    · simp [separationProfile_of_lt_one (G i) hr]
    · have hr1 : 1 ≤ r := not_lt.mp hr
      exact (separationProfile_le_self (G i) (by linarith)).trans (le_max_left r 0)
  refine le_antisymm ?_ (ciSup_le fun i ↦ separationProfile_sigma_ge G i r)
  by_cases hr : r < 1
  · rw [separationProfile_of_lt_one (sigma G) hr]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (separationProfile_nonneg (G i₀) r).trans (le_ciSup hBdd i₀)
  · have hr1 : 1 ≤ r := not_lt.mp hr
    obtain ⟨H, hF, hcard, hcut⟩ := exists_subgraph_cutNumber_eq_separationProfile (sigma G) hr1
    rw [← hcut]
    exact cutNumber_subgraph_sigma_le G H hcard hr1

end SeparationProfile

/-! ### 4. Exterior Vertex Boundaries and Cheeger Constants -/

section Cheeger

/-- Exterior vertex boundary `vertexBoundary Γ A`: the set of vertices outside `A` adjacent in `Γ`
to at least one vertex of `A`. -/
noncomputable def vertexBoundary {V : Type*} [Fintype V] (Γ : SimpleGraph V) (A : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∉ A ∧ ∃ u ∈ A, Γ.Adj u v

/-- Membership characterization for `PaperLib.SimpleGraph.vertexBoundary`. -/
theorem mem_vertexBoundary_iff {V : Type*} [Fintype V] {Γ : SimpleGraph V} {A : Finset V}
    {v : V} : v ∈ vertexBoundary Γ A ↔ v ∉ A ∧ ∃ u ∈ A, Γ.Adj u v := by
  simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `A` and `vertexBoundary Γ A` are disjoint. -/
theorem disjoint_vertexBoundary {V : Type*} [Fintype V] (Γ : SimpleGraph V) (A : Finset V) :
    Disjoint A (vertexBoundary Γ A) := by
  rw [Finset.disjoint_left]
  intro v hv hbv
  exact ((mem_vertexBoundary_iff).mp hbv).1 hv

/-- Vertex boundary of the empty set is empty. -/
@[simp]
theorem vertexBoundary_empty {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    vertexBoundary Γ ∅ = ∅ := by
  ext v
  simp [mem_vertexBoundary_iff]

/-- Vertex boundary in the edgeless graph `⊥` is empty. -/
@[simp]
theorem vertexBoundary_bot {V : Type*} [Fintype V] (A : Finset V) :
    vertexBoundary (⊥ : SimpleGraph V) A = ∅ := by
  ext v
  simp [mem_vertexBoundary_iff]

/-- Graph isomorphisms commute with `PaperLib.SimpleGraph.vertexBoundary`. -/
theorem Iso.vertexBoundary_image {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) (A : Finset V) :
    vertexBoundary Γ₂ (A.image e) = (vertexBoundary Γ₁ A).image e := by
  ext w
  simp only [mem_vertexBoundary_iff, Finset.mem_image]
  constructor
  · rintro ⟨hw, u, ⟨u', hu', rfl⟩, hadj⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩, u', hu', ?_⟩,
      e.apply_symm_apply w⟩
    rw [← e.map_rel_iff]
    simpa using hadj
  · rintro ⟨v, ⟨hvA, u, huA, hadj⟩, rfl⟩
    refine ⟨?_, e u, ⟨u, huA, rfl⟩, e.map_rel_iff.mpr hadj⟩
    rintro ⟨v', hv', heq⟩
    exact hvA (e.injective heq ▸ hv')

/-- Vertex Cheeger constant `vertexCheegerConstant Γ`: `0` when `Fintype.card V ≤ 1`, and
otherwise the infimum of `|(vertexBoundary Γ A)| / |A|` over nonempty `A : Finset V` with
`2 * A.card ≤ Fintype.card V`. -/
noncomputable def vertexCheegerConstant {V : Type*} [Fintype V] (Γ : SimpleGraph V) : ℝ :=
  if Fintype.card V ≤ 1 then 0
  else sInf {x : ℝ | ∃ A : Finset V, A.Nonempty ∧ 2 * A.card ≤ Fintype.card V ∧
    x = ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ)}

/-- For graphs with at most `1` vertex, `vertexCheegerConstant Γ = 0`. -/
theorem vertexCheegerConstant_of_card_le_one {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hV : Fintype.card V ≤ 1) : vertexCheegerConstant Γ = 0 := by
  simp [vertexCheegerConstant, hV]

/-- For graphs with `2 ≤ Fintype.card V`, `vertexCheegerConstant Γ` is the infimum of
vertex-boundary expansion ratios over nonempty subsets of size at most `Fintype.card V / 2`. -/
theorem vertexCheegerConstant_of_two_le {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    vertexCheegerConstant Γ = sInf {x : ℝ | ∃ A : Finset V, A.Nonempty ∧
      2 * A.card ≤ Fintype.card V ∧ x = ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ)} := by
  simp [vertexCheegerConstant, not_le.mpr (lt_of_lt_of_le Nat.one_lt_two hV)]

private lemma vertexCheegerConstant_set_nonempty {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    {x : ℝ | ∃ A : Finset V, A.Nonempty ∧ 2 * A.card ≤ Fintype.card V ∧
      x = ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ)}.Nonempty := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine ⟨((vertexBoundary Γ {v₀}).card : ℝ) / (({v₀} : Finset V).card : ℝ),
    {v₀}, Finset.singleton_nonempty v₀, ?_, rfl⟩
  simpa using hV

private lemma vertexCheegerConstant_set_bddBelow {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    BddBelow {x : ℝ | ∃ A : Finset V, A.Nonempty ∧ 2 * A.card ≤ Fintype.card V ∧
      x = ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro x ⟨A, _, _, rfl⟩
  positivity

/-- Nonnegativity of `PaperLib.SimpleGraph.vertexCheegerConstant`. -/
theorem vertexCheegerConstant_nonneg {V : Type*} [Fintype V] (Γ : SimpleGraph V) :
    0 ≤ vertexCheegerConstant Γ := by
  by_cases hV : Fintype.card V ≤ 1
  · simp [vertexCheegerConstant_of_card_le_one Γ hV]
  · have h2 : 2 ≤ Fintype.card V := by omega
    rw [vertexCheegerConstant_of_two_le Γ h2]
    refine le_csInf (vertexCheegerConstant_set_nonempty Γ h2) ?_
    rintro x ⟨A, _, _, rfl⟩
    positivity

/-- Upper bound on `vertexCheegerConstant Γ` from any valid test set `A`. -/
theorem vertexCheegerConstant_le_div {V : Type*} [Fintype V] {Γ : SimpleGraph V} {A : Finset V}
    (hA : A.Nonempty) (hcard : 2 * A.card ≤ Fintype.card V) :
    vertexCheegerConstant Γ ≤ ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ) := by
  have h2 : 2 ≤ Fintype.card V := by
    have hpos : 1 ≤ A.card := hA.card_pos
    omega
  rw [vertexCheegerConstant_of_two_le Γ h2]
  exact csInf_le (vertexCheegerConstant_set_bddBelow Γ) ⟨A, hA, hcard, rfl⟩

/-- Expansion inequality: for every nonempty `A` with `2 * A.card ≤ Fintype.card V`,
`vertexCheegerConstant Γ * A.card ≤ (vertexBoundary Γ A).card`. -/
theorem vertexCheegerConstant_mul_le_card_vertexBoundary {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {A : Finset V} (hA : A.Nonempty) (hcard : 2 * A.card ≤ Fintype.card V) :
    vertexCheegerConstant Γ * (A.card : ℝ) ≤ ((vertexBoundary Γ A).card : ℝ) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  exact (le_div_iff₀ hpos).mp (vertexCheegerConstant_le_div hA hcard)

/-- Lower bound characterization for `PaperLib.SimpleGraph.vertexCheegerConstant`. -/
theorem le_vertexCheegerConstant_of_forall {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) {δ : ℝ}
    (hδ : ∀ A : Finset V, A.Nonempty → 2 * A.card ≤ Fintype.card V →
      δ ≤ ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ)) :
    δ ≤ vertexCheegerConstant Γ := by
  rw [vertexCheegerConstant_of_two_le Γ hV]
  refine le_csInf (vertexCheegerConstant_set_nonempty Γ hV) ?_
  rintro x ⟨A, hA, hcard, rfl⟩
  exact hδ A hA hcard

/-- Attainment of `PaperLib.SimpleGraph.vertexCheegerConstant` when `2 ≤ Fintype.card V`. -/
theorem exists_finset_vertexCheegerConstant_eq {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    ∃ A : Finset V, A.Nonempty ∧ 2 * A.card ≤ Fintype.card V ∧
      ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ) = vertexCheegerConstant Γ := by
  classical
  let cands : Finset (Finset V) :=
    Finset.univ.filter fun A ↦ A.Nonempty ∧ 2 * A.card ≤ Fintype.card V
  have hcands_ne : cands.Nonempty := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty v₀, ?_⟩⟩
    simpa using hV
  obtain ⟨A, hA_mem, hA_min⟩ :=
    cands.exists_min_image (fun A ↦ ((vertexBoundary Γ A).card : ℝ) / (A.card : ℝ)) hcands_ne
  obtain ⟨hA_ne, hA_card⟩ := (Finset.mem_filter.mp hA_mem).2
  refine ⟨A, hA_ne, hA_card, le_antisymm ?_ (vertexCheegerConstant_le_div hA_ne hA_card)⟩
  refine le_vertexCheegerConstant_of_forall hV fun B hB_ne hB_card ↦ ?_
  exact hA_min B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_ne, hB_card⟩)

/-- Invariance of `PaperLib.SimpleGraph.vertexCheegerConstant` under graph isomorphism. -/
theorem vertexCheegerConstant_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    vertexCheegerConstant Γ₁ = vertexCheegerConstant Γ₂ := by
  classical
  have hcard_eq : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  by_cases hV : Fintype.card V ≤ 1
  · have hW : Fintype.card W ≤ 1 := hcard_eq ▸ hV
    rw [vertexCheegerConstant_of_card_le_one Γ₁ hV, vertexCheegerConstant_of_card_le_one Γ₂ hW]
  · have hV2 : 2 ≤ Fintype.card V := by omega
    have hW2 : 2 ≤ Fintype.card W := by omega
    refine le_antisymm ?_ ?_
    · refine le_vertexCheegerConstant_of_forall hW2 fun B hB_ne hB_card ↦ ?_
      let A : Finset V := B.image e.symm
      have hA_ne : A.Nonempty := hB_ne.image e.symm
      have hA_card : 2 * A.card ≤ Fintype.card V := by
        rw [Finset.card_image_of_injective B e.symm.injective, hcard_eq]
        exact hB_card
      have hbound : vertexBoundary Γ₂ B = (vertexBoundary Γ₁ A).image e := by
        have hB_eq : B = A.image e := by
          ext w
          simp [A, e.apply_symm_apply]
        conv_lhs => rw [hB_eq]
        exact Iso.vertexBoundary_image e A
      have hbd_card : (vertexBoundary Γ₂ B).card = (vertexBoundary Γ₁ A).card := by
        rw [hbound, Finset.card_image_of_injective _ e.injective]
      have hA_card_eq : A.card = B.card := Finset.card_image_of_injective B e.symm.injective
      rw [hbd_card, ← hA_card_eq]
      exact vertexCheegerConstant_le_div hA_ne hA_card
    · refine le_vertexCheegerConstant_of_forall hV2 fun A hA_ne hA_card ↦ ?_
      let B : Finset W := A.image e
      have hB_ne : B.Nonempty := hA_ne.image e
      have hB_card : 2 * B.card ≤ Fintype.card W := by
        rw [Finset.card_image_of_injective A e.injective, ← hcard_eq]
        exact hA_card
      have hbd_card : (vertexBoundary Γ₁ A).card = (vertexBoundary Γ₂ B).card := by
        rw [show B = A.image e from rfl, Iso.vertexBoundary_image e A,
          Finset.card_image_of_injective _ e.injective]
      have hB_card_eq : B.card = A.card := Finset.card_image_of_injective A e.injective
      rw [hbd_card, ← hB_card_eq]
      exact vertexCheegerConstant_le_div hB_ne hB_card

/-- Hume's Cheeger-to-cut lower bound: if `2 ≤ Fintype.card V`, `0 < δ`, and
`δ ≤ vertexCheegerConstant Γ`, then `min (1 / 3 : ℝ) (δ / 4) * Fintype.card V ≤ cutNumber Γ`. -/
theorem cutNumber_ge_of_vertexCheegerConstant {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) {δ : ℝ} (hδ : 0 < δ) (hch : δ ≤ vertexCheegerConstant Γ) :
    min (1 / 3 : ℝ) (δ / 4) * (Fintype.card V : ℝ) ≤ (cutNumber Γ : ℝ) := by
  classical
  obtain ⟨S, hS_card, hS_cut⟩ := exists_isCutSet_card_eq_cutNumber Γ
  rw [← hS_card]
  set n : ℕ := Fintype.card V
  by_cases hS3 : n ≤ 3 * S.card
  · have h_real : (n : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hS3
    have h_min : min (1 / 3 : ℝ) (δ / 4) ≤ 1 / 3 := min_le_left _ _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc min (1 / 3 : ℝ) (δ / 4) * (n : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h_min hn_nn
      _ ≤ (S.card : ℝ) := by linarith
  · have hS3_lt : 3 * S.card < n := lt_of_not_ge hS3
    let G_S := Γ.induce {v : V | v ∉ S}
    let compSet : G_S.ConnectedComponent → Finset V := fun c ↦
      Finset.univ.filter fun v ↦ ∃ hv : v ∉ S, G_S.connectedComponentMk ⟨v, hv⟩ = c
    have hcomp_disj : ∀ c₁ c₂ : G_S.ConnectedComponent, c₁ ≠ c₂ →
        Disjoint (compSet c₁) (compSet c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Finset.mem_filter] at hv₁ hv₂
      obtain ⟨hv₁', h1⟩ := hv₁.2
      obtain ⟨hv₂', h2⟩ := hv₂.2
      exact hne (h1.symm.trans h2)
    have hcomp_card : ∀ c : G_S.ConnectedComponent, (compSet c).card = Nat.card c.supp := by
      intro c
      let eC : compSet c ≃ c.supp := {
        toFun x := ⟨⟨x.val, (Finset.mem_filter.mp x.property).2.choose⟩,
          (c.mem_supp_iff _).mpr (Finset.mem_filter.mp x.property).2.choose_spec⟩
        invFun y := ⟨y.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.val.property,
          (c.mem_supp_iff _).mp y.property⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl
      }
      rw [← Fintype.card_coe (compSet c), Fintype.card_congr eC, Nat.card_eq_fintype_card]
    have hcomp_small : ∀ c : G_S.ConnectedComponent, 2 * (compSet c).card ≤ n := by
      intro c
      rw [hcomp_card c]
      exact hS_cut c
    have hcomp_ne : ∀ c : G_S.ConnectedComponent, (compSet c).Nonempty := by
      intro c
      obtain ⟨⟨v, hv⟩, hvc⟩ := c.exists_rep
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, (c.mem_supp_iff _).mp hvc⟩⟩
    let C_all : Finset G_S.ConnectedComponent :=
      Sᶜ.attach.image fun ⟨v, hv⟩ ↦ G_S.connectedComponentMk ⟨v, Finset.mem_compl.mp hv⟩
    have h_univ_union : C_all.biUnion compSet = Sᶜ := by
      ext v
      rw [Finset.mem_compl]
      constructor
      · intro hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨_, _, hv_c⟩ := hv
        rw [Finset.mem_filter] at hv_c
        exact hv_c.2.choose
      · intro hvS
        rw [Finset.mem_biUnion]
        refine ⟨G_S.connectedComponentMk ⟨v, hvS⟩, ?_, ?_⟩
        · rw [Finset.mem_image]
          exact ⟨⟨v, Finset.mem_compl.mpr hvS⟩, Finset.mem_attach _ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, rfl⟩
    have h_bd_sub : ∀ T : Finset G_S.ConnectedComponent,
        vertexBoundary Γ (T.biUnion compSet) ⊆ S := by
      intro T v hv
      rw [mem_vertexBoundary_iff] at hv
      obtain ⟨hv_notA, u, huA, hadj⟩ := hv
      by_contra hvS
      rw [Finset.mem_biUnion] at huA
      obtain ⟨c, hcT, hu_c⟩ := huA
      rw [Finset.mem_filter] at hu_c
      obtain ⟨_, huS, hc_eq⟩ := hu_c
      have hadj_ind : G_S.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
      have hmk_eq : G_S.connectedComponentMk ⟨v, hvS⟩ = c :=
        (ConnectedComponent.connectedComponentMk_eq_of_adj hadj_ind).symm.trans hc_eq
      have hv_in_c : v ∈ compSet c := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, hmk_eq⟩
      exact hv_notA (Finset.mem_biUnion.mpr ⟨c, hcT, hv_in_c⟩)
    have hexists_A : ∃ A : Finset V,
        A.Nonempty ∧ 2 * A.card ≤ n ∧ n ≤ 4 * A.card ∧ vertexBoundary Γ A ⊆ S := by
      by_cases h_big_comp : ∃ c : G_S.ConnectedComponent, n ≤ 4 * (compSet c).card
      · obtain ⟨c, hc4⟩ := h_big_comp
        refine ⟨compSet c, hcomp_ne c, hcomp_small c, hc4, ?_⟩
        simpa using h_bd_sub {c}
      · push Not at h_big_comp
        let P : Finset G_S.ConnectedComponent → Prop := fun T ↦
          2 * (T.biUnion compSet).card ≤ n
        let cands : Finset (Finset G_S.ConnectedComponent) := C_all.powerset.filter P
        have hcands_ne : cands.Nonempty := by
          refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
          simp [P]
        obtain ⟨T, hT_mem, hT_max⟩ := cands.exists_max_image Finset.card hcands_ne
        have hT_sub : T ⊆ C_all := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
        have hT_P : 2 * (T.biUnion compSet).card ≤ n := (Finset.mem_filter.mp hT_mem).2
        have hT_ne_all : T ≠ C_all := by
          intro hTu
          have hcard_all : (T.biUnion compSet).card = n - S.card := by
            rw [hTu, h_univ_union, Finset.card_compl]
          rw [hcard_all] at hT_P
          omega
        obtain ⟨c, hc_all, hc_notT⟩ : ∃ c ∈ C_all, c ∉ T := by
          by_contra hall
          push Not at hall
          exact hT_ne_all (Finset.Subset.antisymm hT_sub hall)
        have h_ins_notP : ¬ P (insert c T) := by
          intro h_ins
          have h_ins_sub : insert c T ⊆ C_all := Finset.insert_subset_iff.mpr ⟨hc_all, hT_sub⟩
          have hcard_le := hT_max (insert c T)
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h_ins_sub, h_ins⟩)
          rw [Finset.card_insert_of_notMem hc_notT] at hcard_le
          omega
        have hdisj_cT : Disjoint (compSet c) (T.biUnion compSet) := by
          rw [Finset.disjoint_biUnion_right]
          intro c' hc'
          exact hcomp_disj c c' (fun heq ↦ hc_notT (heq ▸ hc'))
        have h_ins_card : ((insert c T).biUnion compSet).card =
            (compSet c).card + (T.biUnion compSet).card := by
          rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_cT]
        have h_ins_gt : n < 2 * ((compSet c).card + (T.biUnion compSet).card) := by
          have := h_ins_notP
          simp only [P] at this
          omega
        have hc_lt4 := h_big_comp c
        have hA4 : n ≤ 4 * (T.biUnion compSet).card := by omega
        have hAne : (T.biUnion compSet).Nonempty := by
          rw [← Finset.card_pos]
          omega
        exact ⟨T.biUnion compSet, hAne, hT_P, hA4, h_bd_sub T⟩
    obtain ⟨A, hA_ne, hA_half, hA_quarter, hbd_sub⟩ := hexists_A
    have h_min : min (1 / 3 : ℝ) (δ / 4) ≤ δ / 4 := min_le_right _ _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hA_quarter_real : (n : ℝ) ≤ 4 * (A.card : ℝ) := by exact_mod_cast hA_quarter
    have hbd_le_S : ((vertexBoundary Γ A).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hbd_sub
    have hcheeg_A := vertexCheegerConstant_mul_le_card_vertexBoundary (Γ := Γ) hA_ne hA_half
    have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    calc min (1 / 3 : ℝ) (δ / 4) * (n : ℝ) ≤ (δ / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h_min hn_nn
      _ ≤ (δ / 4) * (4 * (A.card : ℝ)) := by gcongr
      _ = δ * (A.card : ℝ) := by ring
      _ ≤ vertexCheegerConstant Γ * (A.card : ℝ) := mul_le_mul_of_nonneg_right hch hA_nn
      _ ≤ ((vertexBoundary Γ A).card : ℝ) := hcheeg_A
      _ ≤ (S.card : ℝ) := hbd_le_S

end Cheeger

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Cut number of the complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`) is `2`. -/
theorem cutNumber_completeGraph_fin_four :
    cutNumber (⊤ : SimpleGraph (Fin 4)) = 2 := by
  simpa using (cutNumber_completeGraph (V := Fin 4))

/-- Vertex Cheeger constant of `K₄` (`⊤ : SimpleGraph (Fin 4)`) is `1`. -/
theorem vertexCheegerConstant_completeGraph_fin_four :
    vertexCheegerConstant (⊤ : SimpleGraph (Fin 4)) = 1 := by
  refine le_antisymm ?_ ?_
  · let A : Finset (Fin 4) := {0, 1}
    have hA_ne : A.Nonempty := ⟨0, by simp [A]⟩
    have hA_card : 2 * A.card ≤ Fintype.card (Fin 4) := by decide
    have h_bd_eq : vertexBoundary (⊤ : SimpleGraph (Fin 4)) A = {2, 3} := by
      ext v
      rw [mem_vertexBoundary_iff]
      fin_cases v <;> simp [A]
    have h_bd : (vertexBoundary (⊤ : SimpleGraph (Fin 4)) A).card = 2 := by
      rw [h_bd_eq]
      decide
    have hA_c : A.card = 2 := by decide
    have hle := vertexCheegerConstant_le_div (Γ := (⊤ : SimpleGraph (Fin 4))) hA_ne hA_card
    rw [h_bd, hA_c] at hle
    norm_num at hle
    exact hle
  · refine le_vertexCheegerConstant_of_forall (V := Fin 4) (by decide) fun A hA_ne hA_card ↦ ?_
    have hA_pos : 0 < (A.card : ℝ) := by exact_mod_cast hA_ne.card_pos
    rw [le_div_iff₀ hA_pos, one_mul]
    have hsub : Aᶜ ⊆ vertexBoundary (⊤ : SimpleGraph (Fin 4)) A := by
      intro v hv
      rw [Finset.mem_compl] at hv
      rw [mem_vertexBoundary_iff]
      obtain ⟨u, hu⟩ := hA_ne
      refine ⟨hv, u, hu, ?_⟩
      intro heq
      subst heq
      exact hv hu
    have hcard_compl : (Aᶜ).card = 4 - A.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hcard_le : A.card ≤ (vertexBoundary (⊤ : SimpleGraph (Fin 4)) A).card := by
      have h1 : A.card ≤ 4 - A.card := by
        rw [Fintype.card_fin] at hA_card
        omega
      exact h1.trans (hcard_compl ▸ Finset.card_le_card hsub)
    exact_mod_cast hcard_le

/-- Cut number of the edgeless graph on `Fin 4` is `0`. -/
theorem cutNumber_bot_fin_four :
    cutNumber (⊥ : SimpleGraph (Fin 4)) = 0 := by
  simpa using (cutNumber_bot (V := Fin 4))

/-- Vertex Cheeger constant of the edgeless graph on `Fin 4` is `0`. -/
theorem vertexCheegerConstant_bot_fin_four :
    vertexCheegerConstant (⊥ : SimpleGraph (Fin 4)) = 0 := by
  refine le_antisymm ?_ (vertexCheegerConstant_nonneg _)
  let A : Finset (Fin 4) := {0}
  have hle := vertexCheegerConstant_le_div (Γ := (⊥ : SimpleGraph (Fin 4)))
    (Finset.singleton_nonempty 0) (by decide)
  simpa using hle

/-- Exact separation profile of the infinite edgeless graph `⊥ : SimpleGraph ℕ`. -/
theorem separationProfile_bot_nat_eq (r : ℝ) :
    separationProfile (⊥ : SimpleGraph ℕ) r = if r < 1 then 0 else 1 := by
  split_ifs with hr
  · exact separationProfile_of_lt_one _ hr
  · have hr1 : 1 ≤ r := not_lt.mp hr
    refine le_antisymm ?_ ?_
    · rw [separationProfile_of_one_le _ hr1]
      refine csSup_le (separationProfile_set_nonempty _ hr1) ?_
      rintro x ⟨H, hF, _, rfl⟩
      have hH_bot : H.coe = ⊥ := by
        ext u v
        constructor
        · intro hadj
          exact False.elim (H.adj_sub hadj)
        · intro hadj
          exact False.elim hadj
      rw [hH_bot, cutNumber_bot]
      split_ifs <;> norm_num
    · let f : (⊥ : SimpleGraph (Fin 1)) →g (⊥ : SimpleGraph ℕ) :=
        { toFun := fun _ ↦ 0, map_rel' := fun h ↦ False.elim h }
      have hf : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
      have hcard : (Fintype.card (Fin 1) : ℝ) ≤ r := by simpa using hr1
      have hle := separationProfile_le_of_subgraph_embed f hf hcard
      rw [cutNumber_bot] at hle
      simpa using hle

/-- The separation profile of `⊥ : SimpleGraph ℕ` is asymptotically equivalent to `1`. -/
theorem asympEquiv_separationProfile_bot_nat :
    AsympEquiv (separationProfile (⊥ : SimpleGraph ℕ)) (fun _ ↦ 1) := by
  constructor
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [separationProfile_bot_nat_eq]
    split_ifs <;> norm_num
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hnn := separationProfile_nonneg (⊥ : SimpleGraph ℕ) (1 * x)
    linarith

/-- The separation profile of the infinite complete graph `⊤ : SimpleGraph ℕ` is asymptotically
equivalent to the identity function `x ↦ x`. -/
theorem asympEquiv_separationProfile_top_nat :
    AsympEquiv (separationProfile (⊤ : SimpleGraph ℕ)) (fun x ↦ x) := by
  constructor
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hle := separationProfile_le_self (⊤ : SimpleGraph ℕ) hx
    simp only [one_mul]
    linarith
  · refine ⟨3, by norm_num, fun x hx ↦ ?_⟩
    by_cases hx1 : x < 1
    · have hnn := separationProfile_nonneg (⊤ : SimpleGraph ℕ) (3 * x)
      linarith
    · have hx_ge : 1 ≤ x := not_lt.mp hx1
      let n : ℕ := Nat.floor (3 * x)
      have hn_le : (n : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
      have hlt_n1 : 3 * x < (n : ℝ) + 1 := Nat.lt_floor_add_one (3 * x)
      let f : (⊤ : SimpleGraph (Fin n)) →g (⊤ : SimpleGraph ℕ) :=
        { toFun := fun k ↦ k.val
          map_rel' := fun {a b} h ↦ Fin.val_ne_of_ne h }
      have hf : Function.Injective f := Fin.val_injective
      have hcard : (Fintype.card (Fin n) : ℝ) ≤ 3 * x := by simpa using hn_le
      have hle := separationProfile_le_of_subgraph_embed f hf hcard
      rw [cutNumber_completeGraph, Fintype.card_fin] at hle
      have h_nat : n ≤ 2 * ((n + 1) / 2) := by omega
      have h_real : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h_nat
      linarith

end Witnesses

end PaperLib.SimpleGraph
