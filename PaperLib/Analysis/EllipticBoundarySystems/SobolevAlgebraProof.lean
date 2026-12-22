/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Proof of Supercritical Sobolev Module Multiplication and Moser Superposition

Internal proof module for `TauCeti.PDE.sobolev_algebra_module_moser_superposition`.
Combines the Sobolev/Morrey embeddings, linear-isometry transport, and multilinear Hölder
exponent allocation from `SobolevEmbeddingTools` with smooth-density approximation to establish:

1. Bounded module multiplication `H^m(Ω) × H^k(Ω) → H^k(Ω)` (`k ≤ m`) on bounded Lipschitz
   domains in the supercritical regime `d < 2m`.
2. $C^{m+1}$ Moser nonlinear superposition with linear ball growth and local Lipschitz bounds
   via Faà di Bruno and per-slot telescoping.
3. Transport to `EuclideanSpace ℝ (Fin d)` via `euclideanSplitEquiv` and `wkpCompLIE`.
-/

noncomputable section

namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Part 1 — Module Multiplication on Bounded Lipschitz Domains -/

section ModuleMultiplication

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma wkp_value_sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℕ} (a b : Wkp volume Ω p s) :
    Wkp.value s (a - b) = Wkp.value s a - Wkp.value s b := by
  simpa only [Wkp.valueL_apply] using
    map_sub (Wkp.valueL (mu := volume) (Omega := Ω) (p := p) s) a b

private lemma value_restrictL_ofTestFunctionₗ_ae {Ω : Opens (WithLp 2 (ℝ × E))} (k : ℕ)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (Wkp.value k (Wkp.restrictL (le_top : Ω ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ)) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] (φ : WithLp 2 (ℝ × E) → ℝ) := by
  have h1 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) k
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ)
  have htop := testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens _)) 2 φ
  have htop' : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
      (testFunctionLp (mu := volume) (Omega := (⊤ : Opens _)) 2 φ :
        WithLp 2 (ℝ × E) → ℝ) x = φ x :=
    ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤) htop
  filter_upwards [h1, htop'] with x hx1 hx2
  rw [hx1, Wkp.value_ofTestFunctionₗ]
  exact hx2

private lemma exists_smooth_seq_wkp {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (k : ℕ) (u : Wkp volume Ω 2 k) :
    ∃ (φ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)),
      Tendsto (fun r ↦ Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k (φ r))) atTop (𝓝 u) := by
  have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (p := 2) (by simp) hΩ hb k
  have hmem : ∀ r : ℕ, ∃ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      dist (Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ)) u < (1 : ℝ) / ((r : ℝ) + 1) := by
    intro r
    have hr : (0 : ℝ) < (1 : ℝ) / ((r : ℝ) + 1) := by positivity
    obtain ⟨φ, hφ⟩ := hdense.exists_mem_open Metric.isOpen_ball ⟨u, Metric.mem_ball_self hr⟩
    exact ⟨φ, hφ⟩
  choose φ hφ using hmem
  refine ⟨φ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun r hr ↦ (hφ r).trans (lt_of_le_of_lt ?_ hN)⟩
  gcongr

private lemma smooth_module_mul_bound {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {m k : ℕ} (hm : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * m) (hkm : k ≤ m) :
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (u : Wkp volume Ω 2 m) (v : Wkp volume Ω 2 k)
        (f g : WithLp 2 (ℝ × E) → ℝ),
        ContDiff ℝ (∞ : ℕ∞ω) f → ContDiff ℝ (∞ : ℕ∞ω) g →
        (Wkp.value m u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f →
        (Wkp.value k v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] g →
        ∃ w : Wkp volume Ω 2 k,
          (Wkp.value k w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ f x * g x) ∧
          ‖w‖ ≤ C_mod * ‖u‖ * ‖v‖ := by
  set X := WithLp 2 (ℝ × E)
  set n := finrank ℝ X
  have hn_pos : 0 < n := by
    have : Nontrivial X :=
      ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), fun h ↦ by
        have := congrArg (fun z : X ↦ z.fst) h
        simp at this⟩⟩
    exact Module.finrank_pos
  have hterm_C : ∀ i : Fin (k + 1), ∃ C_i : ℝ≥0,
      ∀ (u : Wkp volume Ω 2 m) (v : Wkp volume Ω 2 k) (f g : X → ℝ),
        ContDiff ℝ (∞ : ℕ∞ω) f → ContDiff ℝ (∞ : ℕ∞ω) g →
        (Wkp.value m u : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f →
        (Wkp.value k v : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] g →
        eLpNorm (iteratedFDeriv ℝ i.val (fun x ↦ f x * g x)) 2 (volume.restrict (Ω : Set X)) ≤
          C_i * ‖u‖ₑ * ‖v‖ₑ := by
    intro i
    have hik : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have hj_C : ∀ j : Fin (i.val + 1), ∃ C_j : ℝ≥0,
        ∀ (u : Wkp volume Ω 2 m) (v : Wkp volume Ω 2 k) (f g : X → ℝ),
          ContDiff ℝ (∞ : ℕ∞ω) f → ContDiff ℝ (∞ : ℕ∞ω) g →
          (Wkp.value m u : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] f →
          (Wkp.value k v : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] g →
          eLpNorm (fun x ↦ (i.val.choose j.val : ℝ) * ‖iteratedFDeriv ℝ j.val f x‖ *
              ‖iteratedFDeriv ℝ (i.val - j.val) g x‖) 2 (volume.restrict (Ω : Set X)) ≤
            C_j * ‖u‖ₑ * ‖v‖ₑ := by
      intro j
      have hji : j.val ≤ i.val := Nat.lt_succ_iff.mp j.isLt
      obtain ⟨q₁, q₂, hq₁, hq₂, htr, ha₁, ha₂⟩ :=
        exists_holder_exponents_two hn_pos hm hkm hik hji
      obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_iteratedFDeriv_le_of_admissible hΩ hb
        (by omega : j.val ≤ m) (one_le_two.trans hq₁) ha₁
      obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_iteratedFDeriv_le_of_admissible hΩ hb
        (by omega : i.val - j.val ≤ k) (one_le_two.trans hq₂) ha₂
      refine ⟨(i.val.choose j.val : ℝ≥0) * C₁ * C₂, fun u v f g hf hg huf hvg ↦ ?_⟩
      have hfm : AEStronglyMeasurable (iteratedFDeriv ℝ j.val f) (volume.restrict (Ω : Set X)) :=
        (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      have hgm : AEStronglyMeasurable (iteratedFDeriv ℝ (i.val - j.val) g)
          (volume.restrict (Ω : Set X)) :=
        (hg.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      let _ : ENNReal.HolderTriple q₁ q₂ 2 := htr
      have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := q₁) (q := q₂) (r := 2)
        (fun a b : ℝ ↦ (i.val.choose j.val : ℝ) * a * b) (i.val.choose j.val : ℝ≥0)
        ((continuous_const.mul continuous_fst).mul continuous_snd)
        hfm.norm hgm.norm (.of_forall fun x ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_norm, Nat.abs_cast]
          rfl)
      have h1 := hC₁ u f (hf.of_le (by simp)) huf
      have h2 := hC₂ v g (hg.of_le (by simp)) hvg
      calc eLpNorm (fun x ↦ (i.val.choose j.val : ℝ) * ‖iteratedFDeriv ℝ j.val f x‖ *
              ‖iteratedFDeriv ℝ (i.val - j.val) g x‖) 2 (volume.restrict (Ω : Set X))
          ≤ (i.val.choose j.val : ℝ≥0) *
              eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ j.val f x‖) q₁ (volume.restrict (Ω : Set X)) *
              eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ (i.val - j.val) g x‖) q₂
                (volume.restrict (Ω : Set X)) := hhold
        _ = (i.val.choose j.val : ℝ≥0) *
              eLpNorm (iteratedFDeriv ℝ j.val f) q₁ (volume.restrict (Ω : Set X)) *
              eLpNorm (iteratedFDeriv ℝ (i.val - j.val) g) q₂ (volume.restrict (Ω : Set X)) := by
            rw [eLpNorm_norm _ hfm, eLpNorm_norm _ hgm]
        _ ≤ (i.val.choose j.val : ℝ≥0) * (C₁ * ‖u‖ₑ) * (C₂ * ‖v‖ₑ) := by gcongr
        _ = (((i.val.choose j.val : ℝ≥0) * C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ * ‖v‖ₑ := by
            push_cast; ring
    choose Cj hCj using hj_C
    refine ⟨∑ j : Fin (i.val + 1), Cj j, fun u v f g hf hg huf hvg ↦ ?_⟩
    have hfg_cd : ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ f x * g x) := hf.mul hg
    calc eLpNorm (iteratedFDeriv ℝ i.val (fun x ↦ f x * g x)) 2 (volume.restrict (Ω : Set X))
        ≤ eLpNorm (fun x ↦ ∑ j ∈ Finset.range (i.val + 1),
            (i.val.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
              ‖iteratedFDeriv ℝ (i.val - j) g x‖) 2 (volume.restrict (Ω : Set X)) :=
          eLpNorm_mono_real (hfg_cd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
            fun x ↦ norm_iteratedFDeriv_mul_le hf hg x (by simp)
      _ = eLpNorm (fun x ↦ ∑ j : Fin (i.val + 1),
            (i.val.choose j.val : ℝ) * ‖iteratedFDeriv ℝ j.val f x‖ *
              ‖iteratedFDeriv ℝ (i.val - j.val) g x‖) 2 (volume.restrict (Ω : Set X)) := by
          congr 1; funext x; exact (Fin.sum_univ_eq_sum_range _ _).symm
      _ ≤ ∑ j : Fin (i.val + 1),
            eLpNorm (fun x ↦ (i.val.choose j.val : ℝ) * ‖iteratedFDeriv ℝ j.val f x‖ *
              ‖iteratedFDeriv ℝ (i.val - j.val) g x‖) 2 (volume.restrict (Ω : Set X)) := by
          have heq : (fun x ↦ ∑ j : Fin (i.val + 1),
              (i.val.choose j.val : ℝ) * ‖iteratedFDeriv ℝ j.val f x‖ *
                ‖iteratedFDeriv ℝ (i.val - j.val) g x‖) =
              ∑ j : Fin (i.val + 1), fun x ↦
                (i.val.choose j.val : ℝ) * ‖iteratedFDeriv ℝ j.val f x‖ *
                  ‖iteratedFDeriv ℝ (i.val - j.val) g x‖ := by
            funext x; simp
          rw [heq]
          exact eLpNorm_sum_le one_le_two
      _ ≤ ∑ j : Fin (i.val + 1), (Cj j : ℝ≥0∞) * ‖u‖ₑ * ‖v‖ₑ :=
          Finset.sum_le_sum fun j _ ↦ hCj j u v f g hf hg huf hvg
      _ = ((∑ j : Fin (i.val + 1), Cj j : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ * ‖v‖ₑ := by
          push_cast
          simp only [← Finset.sum_mul]
  choose Ci hCi using hterm_C
  let C_mod : ℝ := max 1 (∑ i : Fin (k + 1), (Ci i : ℝ))
  refine ⟨C_mod, by positivity, fun u v f g hf hg huf hvg ↦ ?_⟩
  have hfg_cd : ContDiff ℝ (k : ℕ) (fun x ↦ f x * g x) := (hf.mul hg).of_le (by simp)
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) k isOpen_univ hfg_cd.contDiffOn hb.isCompact_closure
    subset_closure (subset_univ _)
  refine ⟨w, hw, ?_⟩
  have hwnorm := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k w hfg_cd.contDiffOn hw
  rw [← Fin.sum_univ_eq_sum_range] at hwnorm
  calc ‖w‖ ≤ ∑ i : Fin (k + 1),
          lpNorm (iteratedFDeriv ℝ i.val (fun x ↦ f x * g x)) 2 (volume.restrict (Ω : Set X)) :=
        hwnorm
    _ ≤ ∑ i : Fin (k + 1), (Ci i : ℝ) * ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have he := hCi i u v f g hf hg huf hvg
        have hfin : (Ci i : ℝ≥0∞) * ‖u‖ₑ * ‖v‖ₑ ≠ ⊤ := by finiteness
        have htr := ENNReal.toReal_mono hfin he
        simpa only [lpNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using htr
    _ = (∑ i : Fin (k + 1), (Ci i : ℝ)) * ‖u‖ * ‖v‖ := by
        simp only [← Finset.sum_mul]
    _ ≤ C_mod * ‖u‖ * ‖v‖ := by
        gcongr
        exact le_max_right _ _

private lemma module_mul_on_lipschitz {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {m k : ℕ} (hm : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * m) (hkm : k ≤ m) :
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (u : Wkp volume Ω 2 m) (v : Wkp volume Ω 2 k),
        ∃ w : Wkp volume Ω 2 k,
          (Wkp.value k w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ Wkp.value m u x * Wkp.value k v x) ∧
          ‖w‖ ≤ C_mod * ‖u‖ * ‖v‖ := by
  set X := WithLp 2 (ℝ × E)
  obtain ⟨C_mod, hC_mod, hsmooth⟩ := smooth_module_mul_bound hΩ hb hm hkm
  obtain ⟨C₀, hC₀, hmorrey, -⟩ := exists_morrey_bounds hΩ hb hm
  refine ⟨C_mod, hC_mod, fun u v ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_smooth_seq_wkp hΩ hb m u
  obtain ⟨ψ, hψ⟩ := exists_smooth_seq_wkp hΩ hb k v
  let u_seq : ℕ → Wkp volume Ω 2 m := fun r ↦
    Wkp.restrictL (le_top : Ω ≤ ⊤) m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m (φ r))
  let v_seq : ℕ → Wkp volume Ω 2 k := fun r ↦
    Wkp.restrictL (le_top : Ω ≤ ⊤) k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k (ψ r))
  have hu_ae : ∀ r, (Wkp.value m (u_seq r) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
      (φ r : X → ℝ) := fun r ↦ value_restrictL_ofTestFunctionₗ_ae m (φ r)
  have hv_ae : ∀ r, (Wkp.value k (v_seq r) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
      (ψ r : X → ℝ) := fun r ↦ value_restrictL_ofTestFunctionₗ_ae k (ψ r)
  have hw_ex : ∀ r, ∃ w : Wkp volume Ω 2 k,
      (Wkp.value k w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] (fun x ↦ φ r x * ψ r x) ∧
      ‖w‖ ≤ C_mod * ‖u_seq r‖ * ‖v_seq r‖ :=
    fun r ↦ hsmooth (u_seq r) (v_seq r) (φ r) (ψ r) (φ r).contDiff (ψ r).contDiff
      (hu_ae r) (hv_ae r)
  choose w_seq hw_ae hw_norm using hw_ex
  have hw_sub : ∀ r s, ‖w_seq r - w_seq s‖ ≤
      C_mod * ‖u_seq r - u_seq s‖ * ‖v_seq r‖ + C_mod * ‖u_seq s‖ * ‖v_seq r - v_seq s‖ := by
    intro r s
    have hdu : (Wkp.value m (u_seq r - u_seq s) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        (fun x ↦ φ r x - φ s x) := by
      rw [wkp_value_sub]
      filter_upwards [hu_ae r, hu_ae s,
        Lp.coeFn_sub (Wkp.value m (u_seq r)) (Wkp.value m (u_seq s))] with x h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
    have hdv : (Wkp.value k (v_seq r - v_seq s) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        (fun x ↦ ψ r x - ψ s x) := by
      rw [wkp_value_sub]
      filter_upwards [hv_ae r, hv_ae s,
        Lp.coeFn_sub (Wkp.value k (v_seq r)) (Wkp.value k (v_seq s))] with x h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
    obtain ⟨w₁, hw₁_ae, hw₁_n⟩ := hsmooth (u_seq r - u_seq s) (v_seq r)
      (fun x ↦ φ r x - φ s x) (ψ r) ((φ r).contDiff.sub (φ s).contDiff) (ψ r).contDiff
      hdu (hv_ae r)
    obtain ⟨w₂, hw₂_ae, hw₂_n⟩ := hsmooth (u_seq s) (v_seq r - v_seq s)
      (φ s) (fun x ↦ ψ r x - ψ s x) (φ s).contDiff ((ψ r).contDiff.sub (ψ s).contDiff)
      (hu_ae s) hdv
    have heq : w_seq r - w_seq s = w₁ + w₂ := by
      apply Wkp.ext k
      apply Lp.ext
      rw [wkp_value_sub, Wkp.value_add]
      filter_upwards [hw_ae r, hw_ae s, hw₁_ae, hw₂_ae,
        Lp.coeFn_sub (Wkp.value k (w_seq r)) (Wkp.value k (w_seq s)),
        Lp.coeFn_add (Wkp.value k w₁) (Wkp.value k w₂)] with x hr hs h1 h2 hsub hadd
      rw [hsub, Pi.sub_apply, hr, hs, hadd, Pi.add_apply, h1, h2]
      ring
    rw [heq]
    exact (norm_add_le w₁ w₂).trans (add_le_add hw₁_n hw₂_n)
  have hB_u : ∃ Bu : ℝ, 0 < Bu ∧ ∀ r, ‖u_seq r‖ ≤ Bu := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hφ.cauchySeq.isBounded_range
    exact ⟨max 1 B, by positivity, fun r ↦ (hB _ ⟨r, rfl⟩).trans (le_max_right _ _)⟩
  have hB_v : ∃ Bv : ℝ, 0 < Bv ∧ ∀ r, ‖v_seq r‖ ≤ Bv := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hψ.cauchySeq.isBounded_range
    exact ⟨max 1 B, by positivity, fun r ↦ (hB _ ⟨r, rfl⟩).trans (le_max_right _ _)⟩
  obtain ⟨Bu, hBu, hBu_le⟩ := hB_u
  obtain ⟨Bv, hBv, hBv_le⟩ := hB_v
  have hcauchy : CauchySeq w_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ :=
      Metric.cauchySeq_iff.mp hφ.cauchySeq (ε / (2 * C_mod * Bv)) (by positivity)
    obtain ⟨N₂, hN₂⟩ :=
      Metric.cauchySeq_iff.mp hψ.cauchySeq (ε / (2 * C_mod * Bu)) (by positivity)
    refine ⟨max N₁ N₂, fun r hr s hs ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖u_seq r - u_seq s‖ < ε / (2 * C_mod * Bv) := by
      simpa [dist_eq_norm] using hN₁ r (le_of_max_le_left hr) s (le_of_max_le_left hs)
    have h2 : ‖v_seq r - v_seq s‖ < ε / (2 * C_mod * Bu) := by
      simpa [dist_eq_norm] using hN₂ r (le_of_max_le_right hr) s (le_of_max_le_right hs)
    calc ‖w_seq r - w_seq s‖
        ≤ C_mod * ‖u_seq r - u_seq s‖ * ‖v_seq r‖ + C_mod * ‖u_seq s‖ * ‖v_seq r - v_seq s‖ :=
          hw_sub r s
      _ ≤ C_mod * ‖u_seq r - u_seq s‖ * Bv + C_mod * Bu * ‖v_seq r - v_seq s‖ := by
          gcongr
          · exact hBv_le r
          · exact hBu_le s
      _ < C_mod * (ε / (2 * C_mod * Bv)) * Bv + C_mod * Bu * (ε / (2 * C_mod * Bu)) := by
          have h1' : C_mod * ‖u_seq r - u_seq s‖ * Bv <
              C_mod * (ε / (2 * C_mod * Bv)) * Bv :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hC_mod) hBv
          have h2' : C_mod * Bu * ‖v_seq r - v_seq s‖ <
              C_mod * Bu * (ε / (2 * C_mod * Bu)) :=
            mul_lt_mul_of_pos_left h2 (by positivity)
          linarith
      _ = ε := by field_simp; ring
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, ?_, ?_⟩
  · -- Identify `Wkp.value k w =ᵐ Wkp.value m u * Wkp.value k v` via `L^2` limit = 0.
    let target : X → ℝ := fun x ↦ Wkp.value m u x * Wkp.value k v x
    have he_le : ∀ r : ℕ, eLpNorm (fun x ↦ Wkp.value k w x - target x) 2
        (volume.restrict (Ω : Set X)) ≤
        ‖w - w_seq r‖ₑ +
        ENNReal.ofReal C₀ * ‖u_seq r - u‖ₑ * ‖v_seq r‖ₑ +
        ENNReal.ofReal C₀ * ‖u‖ₑ * ‖v_seq r - v‖ₑ := by
      intro r
      have hdecomp : (fun x ↦ Wkp.value k w x - target x) =ᵐ[volume.restrict (Ω : Set X)]
          (fun x ↦ (Wkp.value k (w - w_seq r) x) +
            ((Wkp.value m (u_seq r - u) x) * Wkp.value k (v_seq r) x +
              Wkp.value m u x * (Wkp.value k (v_seq r - v) x))) := by
        filter_upwards [hw_ae r, hu_ae r, hv_ae r,
          Lp.coeFn_sub (Wkp.value k w) (Wkp.value k (w_seq r)),
          Lp.coeFn_sub (Wkp.value m (u_seq r)) (Wkp.value m u),
          Lp.coeFn_sub (Wkp.value k (v_seq r)) (Wkp.value k v)] with x hwr hur hvr hdw hdu hdv
        rw [wkp_value_sub, wkp_value_sub, wkp_value_sub, hdw, hdu, hdv,
          Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hwr, ← hur, ← hvr]
        dsimp [target]
        ring
      rw [eLpNorm_congr_ae hdecomp]
      have h2m : AEStronglyMeasurable
          (fun x ↦ Wkp.value m (u_seq r - u) x * Wkp.value k (v_seq r) x)
          (volume.restrict (Ω : Set X)) :=
        (Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)
      have h3m : AEStronglyMeasurable
          (fun x ↦ Wkp.value m u x * Wkp.value k (v_seq r - v) x)
          (volume.restrict (Ω : Set X)) :=
        (Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)
      have htri : eLpNorm (fun x ↦ Wkp.value k (w - w_seq r) x +
            (Wkp.value m (u_seq r - u) x * Wkp.value k (v_seq r) x +
              Wkp.value m u x * Wkp.value k (v_seq r - v) x)) 2
            (volume.restrict (Ω : Set X)) ≤
          eLpNorm (Wkp.value k (w - w_seq r)) 2 (volume.restrict (Ω : Set X)) +
            (eLpNorm (fun x ↦ Wkp.value m (u_seq r - u) x * Wkp.value k (v_seq r) x) 2
              (volume.restrict (Ω : Set X)) +
            eLpNorm (fun x ↦ Wkp.value m u x * Wkp.value k (v_seq r - v) x) 2
              (volume.restrict (Ω : Set X))) := by
        refine (eLpNorm_add_le (f := Wkp.value k (w - w_seq r))
          (g := (fun x ↦ Wkp.value m (u_seq r - u) x * Wkp.value k (v_seq r) x) +
            (fun x ↦ Wkp.value m u x * Wkp.value k (v_seq r - v) x)) one_le_two).trans ?_
        exact add_le_add le_rfl (eLpNorm_add_le
          (f := fun x ↦ Wkp.value m (u_seq r - u) x * Wkp.value k (v_seq r) x)
          (g := fun x ↦ Wkp.value m u x * Wkp.value k (v_seq r - v) x) one_le_two)
      have ht1 : eLpNorm (Wkp.value k (w - w_seq r)) 2 (volume.restrict (Ω : Set X)) ≤
          ‖w - w_seq r‖ₑ := by
        rw [← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (Wkp.norm_value_le k (w - w_seq r))
      have hmorrey_mul : ∀ (a : Wkp volume Ω 2 m) (b : Wkp volume Ω 2 k),
          AEStronglyMeasurable (fun x ↦ Wkp.value m a x * Wkp.value k b x)
            (volume.restrict (Ω : Set X)) →
          eLpNorm (fun x ↦ Wkp.value m a x * Wkp.value k b x) 2 (volume.restrict (Ω : Set X)) ≤
            ENNReal.ofReal C₀ * ‖a‖ₑ * ‖b‖ₑ := fun a b hmeas ↦ by
        have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set X),
            ‖Wkp.value m a x * Wkp.value k b x‖ ≤ (C₀ * ‖a‖) * ‖Wkp.value k b x‖ := by
          filter_upwards [hmorrey a] with x hx
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        calc eLpNorm (fun x ↦ Wkp.value m a x * Wkp.value k b x) 2 (volume.restrict (Ω : Set X))
            ≤ eLpNorm ((C₀ * ‖a‖) • (Wkp.value k b : X → ℝ)) 2 (volume.restrict (Ω : Set X)) :=
              eLpNorm_mono_ae hmeas (by
                filter_upwards [hpt] with x hx
                simpa [norm_smul, Real.norm_of_nonneg (mul_nonneg hC₀.le (norm_nonneg _))] using hx)
          _ = ‖C₀ * ‖a‖‖ₑ * eLpNorm (Wkp.value k b) 2 (volume.restrict (Ω : Set X)) :=
              eLpNorm_const_smul (C₀ * ‖a‖) (Wkp.value k b : X → ℝ) 2 (volume.restrict (Ω : Set X))
          _ ≤ ENNReal.ofReal C₀ * ‖a‖ₑ * ‖b‖ₑ := by
              rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hC₀.le (norm_nonneg _)),
                ENNReal.ofReal_mul hC₀.le, ofReal_norm, ← MeasureTheory.Lp.eNorm_def]
              gcongr
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (Wkp.norm_value_le k b)
      have ht2 := hmorrey_mul (u_seq r - u) (v_seq r) h2m
      have ht3 := hmorrey_mul u (v_seq r - v) h3m
      calc eLpNorm _ 2 (volume.restrict (Ω : Set X))
          ≤ ‖w - w_seq r‖ₑ +
              (ENNReal.ofReal C₀ * ‖u_seq r - u‖ₑ * ‖v_seq r‖ₑ +
                ENNReal.ofReal C₀ * ‖u‖ₑ * ‖v_seq r - v‖ₑ) :=
            htri.trans (add_le_add ht1 (add_le_add ht2 ht3))
        _ = ‖w - w_seq r‖ₑ + ENNReal.ofReal C₀ * ‖u_seq r - u‖ₑ * ‖v_seq r‖ₑ +
              ENNReal.ofReal C₀ * ‖u‖ₑ * ‖v_seq r - v‖ₑ := (add_assoc _ _ _).symm
    have htend0 : Tendsto (fun r ↦
        ‖w - w_seq r‖ₑ + ENNReal.ofReal C₀ * ‖u_seq r - u‖ₑ * ‖v_seq r‖ₑ +
          ENNReal.ofReal C₀ * ‖u‖ₑ * ‖v_seq r - v‖ₑ) atTop (𝓝 0) := by
      have hw0 : Tendsto (fun r ↦ ‖w - w_seq r‖ₑ) atTop (𝓝 0) := by
        simpa [sub_self] using ((tendsto_const_nhds (x := w)).sub hw_lim).eNorm
      have hu0 : Tendsto (fun r ↦ ‖u_seq r - u‖ₑ) atTop (𝓝 0) := by
        simpa [sub_self] using (hφ.sub (tendsto_const_nhds (x := u))).eNorm
      have hv_n : Tendsto (fun r ↦ ‖v_seq r‖ₑ) atTop (𝓝 ‖v‖ₑ) := hψ.eNorm
      have hv0 : Tendsto (fun r ↦ ‖v_seq r - v‖ₑ) atTop (𝓝 0) := by
        simpa [sub_self] using (hψ.sub (tendsto_const_nhds (x := v))).eNorm
      have ht2 : Tendsto (fun r ↦ ENNReal.ofReal C₀ * ‖u_seq r - u‖ₑ * ‖v_seq r‖ₑ)
          atTop (𝓝 0) := by
        have hmul1 : Tendsto (fun r ↦ ENNReal.ofReal C₀ * ‖u_seq r - u‖ₑ)
            atTop (𝓝 (ENNReal.ofReal C₀ * 0)) :=
          ENNReal.Tendsto.const_mul hu0 (Or.inr ENNReal.ofReal_ne_top)
        rw [mul_zero] at hmul1
        have hmul2 := ENNReal.Tendsto.mul hmul1 (Or.inr eNorm_ne_top) hv_n
          (Or.inr ENNReal.zero_ne_top)
        simpa only [zero_mul] using hmul2
      have ht3 : Tendsto (fun r ↦ ENNReal.ofReal C₀ * ‖u‖ₑ * ‖v_seq r - v‖ₑ)
          atTop (𝓝 0) := by
        have h : Tendsto (fun r ↦ (ENNReal.ofReal C₀ * ‖u‖ₑ) * ‖v_seq r - v‖ₑ)
            atTop (𝓝 ((ENNReal.ofReal C₀ * ‖u‖ₑ) * 0)) :=
          ENNReal.Tendsto.const_mul hv0
            (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top))
        simpa only [mul_zero] using h
      simpa using (hw0.add ht2).add ht3
    have he_zero : eLpNorm (fun x ↦ Wkp.value k w x - target x) 2
        (volume.restrict (Ω : Set X)) = 0 :=
      le_antisymm (ge_of_tendsto htend0 (.of_forall he_le)) bot_le
    have hzero := (eLpNorm_eq_zero_iff (by norm_num)).mp he_zero
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  · exact le_of_tendsto_of_tendsto hw_lim.norm
      ((tendsto_const_nhds.mul hφ.norm).mul hψ.norm) (.of_forall hw_norm)

end ModuleMultiplication

/-! ### Section 2: Part 2 — Moser Superposition & Local Lipschitz on Bounded Lipschitz Domains -/

section MoserSuperposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma smooth_moser_partition_bound {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {m : ℕ} (hm : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * m)
    (N : ℕ) {R M C₀ : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hC₀ : 0 < C₀)
    {i : ℕ} (hi_pos : 0 < i) (him : i ≤ m) (c : OrderedFinpartition i) :
    ∃ L_c : ℝ≥0,
      ∀ (u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m))
        (f g : WithLp 2 (ℝ × E) → Fin N → ℝ),
        ‖u‖ ≤ R + 1 → ‖v‖ ≤ R + 1 → ContDiff ℝ (∞ : ℕ∞ω) f → ContDiff ℝ (∞ : ℕ∞ω) g →
        (∀ a : Fin N, (Wkp.value m (u a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ f x a) →
        (∀ a : Fin N, (Wkp.value m (v a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ g x a) →
        eLpNorm (fun x ↦
            (M * C₀ * ‖u - v‖) * ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖ +
            ∑ b : Fin c.length, M * ∏ a : Fin c.length,
              if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
              else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
                ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
          2 (volume.restrict (Ω : Set _)) ≤ L_c * ‖u - v‖ₑ := by
  set X := WithLp 2 (ℝ × E)
  have hn_pos : 0 < finrank ℝ X := by
    have : Nontrivial X :=
      ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), fun h ↦ by
        have := congrArg (fun z : X ↦ z.fst) h
        simp at this⟩⟩
    exact Module.finrank_pos
  obtain ⟨q, hq2, hqsum, hqadm⟩ :=
    exists_holder_exponents_partition hn_pos hm hi_pos him c
  have hCa_ex : ∀ a : Fin c.length, ∃ C_a : ℝ≥0,
      ∀ (w : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m)) (h : X → Fin N → ℝ),
        ContDiff ℝ (m : ℕ) h →
        (∀ idx : Fin N, (Wkp.value m (w idx) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
          fun x ↦ h x idx) →
        eLpNorm (iteratedFDeriv ℝ (c.partSize a) h) (q a) (volume.restrict (Ω : Set X)) ≤
          C_a * ‖w‖ₑ := fun a ↦
    exists_eLpNorm_iteratedFDeriv_vec_le_of_admissible hΩ hb N
      ((c.partSize_le a).trans him) (one_le_two.trans (hq2 a)) (hqadm a)
  choose Ca hCa using hCa_ex
  let R1 : ℝ≥0 := (R + 1).toNNReal
  have hR1 : (R1 : ℝ) = R + 1 := Real.coe_toNNReal (R + 1) (by linarith)
  have hR1_enorm : ∀ w : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m),
      ‖w‖ ≤ R + 1 → ‖w‖ₑ ≤ (R1 : ℝ≥0∞) := by
    intro w hw
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, hR1]
    exact ENNReal.ofReal_le_ofReal hw
  let Mnn : ℝ≥0 := M.toNNReal
  let C0nn : ℝ≥0 := C₀.toNNReal
  have hMnn : (Mnn : ℝ) = M := Real.coe_toNNReal M hM.le
  have hC0nn : (C0nn : ℝ) = C₀ := Real.coe_toNNReal C₀ hC₀.le
  let L_first : ℝ≥0 := Mnn * C0nn * ∏ a : Fin c.length, (Ca a * R1)
  let L_slot : Fin c.length → ℝ≥0 := fun b ↦
    Mnn * ∏ a : Fin c.length, if a = b then Ca a else Ca a * (2 * R1)
  refine ⟨L_first + ∑ b : Fin c.length, L_slot b,
    fun u v f g hu hv hf hg huf hvg ↦ ?_⟩
  have hdu : ∀ idx : Fin N,
      (Wkp.value m ((u - v) idx) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ (f - g) x idx := by
    intro idx
    change (Wkp.value m (u idx - v idx) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ f x idx - g x idx
    rw [wkp_value_sub]
    filter_upwards [huf idx, hvg idx,
      Lp.coeFn_sub (Wkp.value m (u idx)) (Wkp.value m (v idx))] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  have hmeas_Dg : ∀ a : Fin c.length,
      AEStronglyMeasurable (iteratedFDeriv ℝ (c.partSize a) g)
        (volume.restrict (Ω : Set X)) := fun a ↦
    (hg.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have hmeas_Df : ∀ a : Fin c.length,
      AEStronglyMeasurable (iteratedFDeriv ℝ (c.partSize a) f)
        (volume.restrict (Ω : Set X)) := fun a ↦
    (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have hmeas_Dfg : ∀ a : Fin c.length,
      AEStronglyMeasurable (iteratedFDeriv ℝ (c.partSize a) (f - g))
        (volume.restrict (Ω : Set X)) := fun a ↦
    ((hf.sub hg).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have h1_bound : eLpNorm
      (fun x ↦ (M * C₀ * ‖u - v‖) *
        ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
      2 (volume.restrict (Ω : Set X)) ≤ (L_first : ℝ≥0∞) * ‖u - v‖ₑ := by
    change eLpNorm ((M * C₀ * ‖u - v‖) •
        fun x ↦ ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
      2 (volume.restrict (Ω : Set X)) ≤ _
    rw [eLpNorm_const_smul]
    have hcoef : ‖M * C₀ * ‖u - v‖‖ₑ = (Mnn : ℝ≥0∞) * (C0nn : ℝ≥0∞) * ‖u - v‖ₑ := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM.le,
        ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, hMnn, hC0nn]
    rw [hcoef]
    have hprod := eLpNorm_finsetProd_le Finset.univ
      (fun a x ↦ ‖iteratedFDeriv ℝ (c.partSize a) g x‖) q two_pos hqsum
      (fun a _ ↦ (hmeas_Dg a).norm)
    have hprod_le : ∏ a : Fin c.length,
        eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ (c.partSize a) g x‖) (q a)
          (volume.restrict (Ω : Set X)) ≤
        ∏ a : Fin c.length, ((Ca a : ℝ≥0∞) * (R1 : ℝ≥0∞)) := by
      refine Finset.prod_le_prod fun a _ ↦ ?_
      rw [eLpNorm_norm _ (hmeas_Dg a)]
      exact (hCa a v g (hg.of_le (by simp)) hvg).trans (by gcongr; exact hR1_enorm v hv)
    calc (Mnn : ℝ≥0∞) * (C0nn : ℝ≥0∞) * ‖u - v‖ₑ *
          eLpNorm (fun x ↦ ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖) 2
            (volume.restrict (Ω : Set X))
        ≤ (Mnn : ℝ≥0∞) * (C0nn : ℝ≥0∞) * ‖u - v‖ₑ *
            ∏ a : Fin c.length, ((Ca a : ℝ≥0∞) * (R1 : ℝ≥0∞)) := by
          gcongr
          exact hprod.trans hprod_le
      _ = (L_first : ℝ≥0∞) * ‖u - v‖ₑ := by
          simp only [L_first]
          push_cast
          ring
  have h2_bound : ∀ b : Fin c.length, eLpNorm
      (fun x ↦ M * ∏ a : Fin c.length,
        if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
        else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
          ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
      2 (volume.restrict (Ω : Set X)) ≤ (L_slot b : ℝ≥0∞) * ‖u - v‖ₑ := by
    intro b
    change eLpNorm (M • fun x ↦ ∏ a : Fin c.length,
        if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
        else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
          ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
      2 (volume.restrict (Ω : Set X)) ≤ _
    rw [eLpNorm_const_smul]
    have hMcoef : ‖M‖ₑ = (Mnn : ℝ≥0∞) := by
      rw [← ofReal_norm, Real.norm_of_nonneg hM.le, ← ENNReal.ofReal_coe_nnreal, hMnn]
    rw [hMcoef]
    have hprod := eLpNorm_finsetProd_le Finset.univ
      (fun a x ↦ if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
        else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
          ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
      q two_pos hqsum (fun a _ ↦ by
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte]; exact (hmeas_Dfg a).norm
        · simp only [hab, ↓reduceIte]; exact (hmeas_Df a).norm.add (hmeas_Dg a).norm)
    have hfactor : ∀ a : Fin c.length,
        eLpNorm (fun x ↦ if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
          else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
            ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
          (q a) (volume.restrict (Ω : Set X)) ≤
        (if a = b then (Ca a : ℝ≥0∞) * ‖u - v‖ₑ
          else (Ca a : ℝ≥0∞) * (2 * (R1 : ℝ≥0∞))) := by
      intro a
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [eLpNorm_norm _ (hmeas_Dfg a)]
        exact hCa a (u - v) (f - g) ((hf.sub hg).of_le (by simp)) hdu
      · simp only [hab, ↓reduceIte]
        calc eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
                ‖iteratedFDeriv ℝ (c.partSize a) g x‖) (q a) (volume.restrict (Ω : Set X))
            ≤ eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ (c.partSize a) f x‖) (q a)
                (volume.restrict (Ω : Set X)) +
              eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ (c.partSize a) g x‖) (q a)
                (volume.restrict (Ω : Set X)) :=
              eLpNorm_add_le
                (f := fun x ↦ ‖iteratedFDeriv ℝ (c.partSize a) f x‖)
                (g := fun x ↦ ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
                (one_le_two.trans (hq2 a))
          _ = eLpNorm (iteratedFDeriv ℝ (c.partSize a) f) (q a)
                (volume.restrict (Ω : Set X)) +
              eLpNorm (iteratedFDeriv ℝ (c.partSize a) g) (q a)
                (volume.restrict (Ω : Set X)) := by
              rw [eLpNorm_norm _ (hmeas_Df a), eLpNorm_norm _ (hmeas_Dg a)]
          _ ≤ (Ca a : ℝ≥0∞) * ‖u‖ₑ + (Ca a : ℝ≥0∞) * ‖v‖ₑ :=
              add_le_add (hCa a u f (hf.of_le (by simp)) huf)
                (hCa a v g (hg.of_le (by simp)) hvg)
          _ ≤ (Ca a : ℝ≥0∞) * (R1 : ℝ≥0∞) + (Ca a : ℝ≥0∞) * (R1 : ℝ≥0∞) := by
              gcongr
              · exact hR1_enorm u hu
              · exact hR1_enorm v hv
          _ = (Ca a : ℝ≥0∞) * (2 * (R1 : ℝ≥0∞)) := by ring
    have hprod_eq : (∏ a : Fin c.length,
        if a = b then (Ca a : ℝ≥0∞) * ‖u - v‖ₑ else (Ca a : ℝ≥0∞) * (2 * (R1 : ℝ≥0∞))) =
        (∏ a : Fin c.length,
          if a = b then (Ca a : ℝ≥0∞) else (Ca a : ℝ≥0∞) * (2 * (R1 : ℝ≥0∞))) *
          ‖u - v‖ₑ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
      simp only [↓reduceIte]
      have herase : ∏ a ∈ Finset.univ.erase b,
          (if a = b then (Ca a : ℝ≥0∞) * ‖u - v‖ₑ
            else (Ca a : ℝ≥0∞) * (2 * (R1 : ℝ≥0∞))) =
          ∏ a ∈ Finset.univ.erase b,
          (if a = b then (Ca a : ℝ≥0∞) else (Ca a : ℝ≥0∞) * (2 * (R1 : ℝ≥0∞))) := by
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        simp [Finset.ne_of_mem_erase ha]
      rw [herase]
      ring
    calc (Mnn : ℝ≥0∞) * eLpNorm _ 2 (volume.restrict (Ω : Set X))
        ≤ (Mnn : ℝ≥0∞) * ∏ a : Fin c.length,
            (if a = b then (Ca a : ℝ≥0∞) * ‖u - v‖ₑ
              else (Ca a : ℝ≥0∞) * (2 * (R1 : ℝ≥0∞))) := by
          gcongr
          exact hprod.trans (Finset.prod_le_prod fun a _ ↦ hfactor a)
      _ = (L_slot b : ℝ≥0∞) * ‖u - v‖ₑ := by
          rw [hprod_eq]
          simp only [L_slot]
          push_cast
          simp only [apply_ite ENNReal.ofNNReal]
          push_cast
          ring
  have htri : eLpNorm (fun x ↦
        (M * C₀ * ‖u - v‖) * ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖ +
        ∑ b : Fin c.length, M * ∏ a : Fin c.length,
          if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
          else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
            ‖iteratedFDeriv ℝ (c.partSize a) g x‖) 2 (volume.restrict (Ω : Set X)) ≤
      eLpNorm (fun x ↦ (M * C₀ * ‖u - v‖) *
          ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖) 2
        (volume.restrict (Ω : Set X)) +
      eLpNorm (fun x ↦ ∑ b : Fin c.length, M * ∏ a : Fin c.length,
          if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
          else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
            ‖iteratedFDeriv ℝ (c.partSize a) g x‖) 2
        (volume.restrict (Ω : Set X)) :=
    eLpNorm_add_le
      (f := fun x ↦ (M * C₀ * ‖u - v‖) *
        ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
      (g := fun x ↦ ∑ b : Fin c.length, M * ∏ a : Fin c.length,
        if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
        else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
          ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
      one_le_two
  have hsum_le : eLpNorm (fun x ↦ ∑ b : Fin c.length, M * ∏ a : Fin c.length,
          if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
          else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
            ‖iteratedFDeriv ℝ (c.partSize a) g x‖) 2 (volume.restrict (Ω : Set X)) ≤
      ∑ b : Fin c.length, eLpNorm (fun x ↦ M * ∏ a : Fin c.length,
          if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
          else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
            ‖iteratedFDeriv ℝ (c.partSize a) g x‖) 2 (volume.restrict (Ω : Set X)) := by
    have heq : (fun x ↦ ∑ b : Fin c.length, M * ∏ a : Fin c.length,
        if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
        else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
          ‖iteratedFDeriv ℝ (c.partSize a) g x‖) =
        ∑ b : Fin c.length, fun x ↦ M * ∏ a : Fin c.length,
          if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
          else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
            ‖iteratedFDeriv ℝ (c.partSize a) g x‖ := by
      funext x; simp
    rw [heq]
    exact eLpNorm_sum_le one_le_two
  calc eLpNorm _ 2 (volume.restrict (Ω : Set X))
      ≤ (L_first : ℝ≥0∞) * ‖u - v‖ₑ +
          ∑ b : Fin c.length, (L_slot b : ℝ≥0∞) * ‖u - v‖ₑ :=
        htri.trans (add_le_add h1_bound
          (hsum_le.trans (Finset.sum_le_sum fun b _ ↦ h2_bound b)))
    _ = ((L_first + ∑ b : Fin c.length, L_slot b : ℝ≥0) : ℝ≥0∞) * ‖u - v‖ₑ := by
        push_cast
        rw [← Finset.sum_mul, ← add_mul]

private lemma smooth_moser_order_bound {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {m : ℕ} (hm : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * m)
    (N : ℕ) (F : (Fin N → ℝ) → ℝ) (hF : ContDiff ℝ (m + 1 : ℕ) F)
    {R M C₀ : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hC₀ : 0 < C₀)
    (hmorrey_pt : ∀ (u : Wkp volume Ω 2 m) (f : WithLp 2 (ℝ × E) → ℝ), Continuous f →
      (Wkp.value m u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f →
      ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), |f x| ≤ C₀ * ‖u‖)
    (hM_le : ∀ r ≤ m + 1, ∀ y ∈ Metric.closedBall (0 : Fin N → ℝ) (C₀ * (R + 1)),
      ‖iteratedFDeriv ℝ r F y‖ ≤ M)
    (hM_lip : ∀ r ≤ m, ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℝ) (C₀ * (R + 1)),
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℝ) (C₀ * (R + 1)),
      ‖iteratedFDeriv ℝ r F y₁ - iteratedFDeriv ℝ r F y₂‖ ≤ M * ‖y₁ - y₂‖)
    {i : ℕ} (him : i ≤ m) :
    ∃ L_i : ℝ≥0,
      ∀ (u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m))
        (f g : WithLp 2 (ℝ × E) → Fin N → ℝ),
        ‖u‖ ≤ R + 1 → ‖v‖ ≤ R + 1 → ContDiff ℝ (∞ : ℕ∞ω) f → ContDiff ℝ (∞ : ℕ∞ω) g →
        (∀ a : Fin N, (Wkp.value m (u a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ f x a) →
        (∀ a : Fin N, (Wkp.value m (v a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ g x a) →
        eLpNorm (iteratedFDeriv ℝ i (F ∘ f - F ∘ g)) 2 (volume.restrict (Ω : Set _)) ≤
          L_i * ‖u - v‖ₑ := by
  set X := WithLp 2 (ℝ × E)
  let B : ℝ := C₀ * (R + 1)
  have hB : 0 ≤ B := by positivity
  let K : Set (Fin N → ℝ) := Metric.closedBall 0 B
  have hproj_cont : ∀ (h : X → Fin N → ℝ), ContDiff ℝ (∞ : ℕ∞ω) h → ∀ a : Fin N,
      Continuous (fun y ↦ h y a) := fun h hh a ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).contDiff.comp hh).continuous
  have hmemK : ∀ (u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m)) (f : X → Fin N → ℝ),
      ‖u‖ ≤ R + 1 → ContDiff ℝ (∞ : ℕ∞ω) f →
      (∀ a : Fin N, (Wkp.value m (u a) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ f x a) →
      ∀ x ∈ (Ω : Set X), f x ∈ K := by
    intro u f hu hf huf x hxΩ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    intro a
    have hfa := hmorrey_pt (u a) (fun y ↦ f y a) (hproj_cont f hf a) (huf a) x hxΩ
    rw [Real.norm_eq_abs]
    exact hfa.trans (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le u a).trans hu) hC₀.le)
  have hdiff_pt : ∀ (u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m)) (f g : X → Fin N → ℝ),
      ContDiff ℝ (∞ : ℕ∞ω) f → ContDiff ℝ (∞ : ℕ∞ω) g →
      (∀ a : Fin N, (Wkp.value m (u a) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ f x a) →
      (∀ a : Fin N, (Wkp.value m (v a) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ g x a) →
      ∀ x ∈ (Ω : Set X), ‖f x - g x‖ ≤ C₀ * ‖u - v‖ := by
    intro u v f g hf hg huf hvg x hxΩ
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC₀.le (norm_nonneg _))]
    intro a
    have hdu : (Wkp.value m ((u - v) a) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        fun y ↦ f y a - g y a := by
      change (Wkp.value m (u a - v a) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        fun y ↦ f y a - g y a
      rw [wkp_value_sub]
      filter_upwards [huf a, hvg a,
        Lp.coeFn_sub (Wkp.value m (u a)) (Wkp.value m (v a))] with y h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
    have hpt := hmorrey_pt ((u - v) a) (fun y ↦ f y a - g y a)
      ((hproj_cont f hf a).sub (hproj_cont g hg a)) hdu x hxΩ
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      hpt.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) a) hC₀.le)
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hμfin : volume.restrict (Ω : Set X) Set.univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact hb.measure_lt_top.ne
    have hpow_fin : (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hμfin).ne
    let L0 : ℝ≥0∞ := (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
      ENNReal.ofReal (M * C₀)
    have hL0_fin : L0 ≠ ⊤ := ENNReal.mul_ne_top hpow_fin ENNReal.ofReal_ne_top
    refine ⟨L0.toNNReal, fun u v f g hu hv hf hg huf hvg ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hL0_fin]
    have hcd : ContDiff ℝ (m : ℕ) (F ∘ f - F ∘ g) :=
      ((hF.of_le (by exact_mod_cast Nat.le_succ m)).comp (hf.of_le (by simp))).sub
        ((hF.of_le (by exact_mod_cast Nat.le_succ m)).comp (hg.of_le (by simp)))
    have hae : ∀ᵐ x ∂volume.restrict (Ω : Set X),
        ‖iteratedFDeriv ℝ 0 (F ∘ f - F ∘ g) x‖ ≤ (M * C₀) * ‖u - v‖ := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      rw [norm_iteratedFDeriv_zero, Pi.sub_apply, Function.comp_apply, Function.comp_apply]
      have h0 : ‖F (f x) - F (g x)‖ =
          ‖iteratedFDeriv ℝ 0 F (f x) - iteratedFDeriv ℝ 0 F (g x)‖ := by
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
          ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      rw [h0]
      calc ‖iteratedFDeriv ℝ 0 F (f x) - iteratedFDeriv ℝ 0 F (g x)‖
          ≤ M * ‖f x - g x‖ :=
            hM_lip 0 (Nat.zero_le m) (f x) (hmemK u f hu hf huf x hxΩ)
              (g x) (hmemK v g hv hg hvg x hxΩ)
        _ ≤ M * (C₀ * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (hdiff_pt u v f g hf hg huf hvg x hxΩ) hM.le
        _ = M * C₀ * ‖u - v‖ := (mul_assoc _ _ _).symm
    calc eLpNorm (iteratedFDeriv ℝ 0 (F ∘ f - F ∘ g)) 2 (volume.restrict (Ω : Set X))
        ≤ (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
            ENNReal.ofReal (M * C₀ * ‖u - v‖) :=
          eLpNorm_le_of_ae_bound
            (hcd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable hae
      _ = L0 * ‖u - v‖ₑ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hM.le hC₀.le), ← mul_assoc, ofReal_norm]
  · choose Lc hLc using fun c : OrderedFinpartition i ↦
      smooth_moser_partition_bound hΩ hb hm N hR hM hC₀ hi_pos him c
    refine ⟨∑ c : OrderedFinpartition i, Lc c, fun u v f g hu hv hf hg huf hvg ↦ ?_⟩
    have hcd : ContDiff ℝ (m : ℕ) (F ∘ f - F ∘ g) :=
      ((hF.of_le (by exact_mod_cast Nat.le_succ m)).comp (hf.of_le (by simp))).sub
        ((hF.of_le (by exact_mod_cast Nat.le_succ m)).comp (hg.of_le (by simp)))
    have hmeas_lhs : AEStronglyMeasurable (iteratedFDeriv ℝ i (F ∘ f - F ∘ g))
        (volume.restrict (Ω : Set X)) :=
      (hcd.continuous_iteratedFDeriv (by exact_mod_cast him)).aestronglyMeasurable
    have hpt_ae : ∀ᵐ x ∂volume.restrict (Ω : Set X),
        ‖iteratedFDeriv ℝ i (F ∘ f - F ∘ g) x‖ ≤
        ∑ c : OrderedFinpartition i,
          ((M * C₀ * ‖u - v‖) * ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖ +
            ∑ b : Fin c.length, M * ∏ a : Fin c.length,
              if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
              else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
                ‖iteratedFDeriv ℝ (c.partSize a) g x‖) := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
      have hF_i : ContDiffAt ℝ (i : ℕ) F (f x) :=
        (hF.of_le (by exact_mod_cast (by omega : i ≤ m + 1))).contDiffAt
      have hFg_i : ContDiffAt ℝ (i : ℕ) F (g x) :=
        (hF.of_le (by exact_mod_cast (by omega : i ≤ m + 1))).contDiffAt
      have hf_i : ContDiffAt ℝ (i : ℕ) f x := (hf.of_le (by simp)).contDiffAt
      have hg_i : ContDiffAt ℝ (i : ℕ) g x := (hg.of_le (by simp)).contDiffAt
      have hsub_i : iteratedFDeriv ℝ i (F ∘ f - F ∘ g) x =
          iteratedFDeriv ℝ i (F ∘ f) x - iteratedFDeriv ℝ i (F ∘ g) x :=
        iteratedFDeriv_sub_apply (hF_i.comp x hf_i) (hFg_i.comp x hg_i)
      have hcomp_f : iteratedFDeriv ℝ i (F ∘ f) x =
          (ftaylorSeries ℝ F (f x)).taylorComp (ftaylorSeries ℝ f x) i :=
        iteratedFDeriv_comp hF_i hf_i le_rfl
      have hcomp_g : iteratedFDeriv ℝ i (F ∘ g) x =
          (ftaylorSeries ℝ F (g x)).taylorComp (ftaylorSeries ℝ g x) i :=
        iteratedFDeriv_comp hFg_i hg_i le_rfl
      rw [hsub_i, hcomp_f, hcomp_g]
      simp only [FormalMultilinearSeries.taylorComp,
        FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      have htel := norm_compAlongOrderedFinpartition_sub_le_per_slot c
        (iteratedFDeriv ℝ c.length F (f x)) (iteratedFDeriv ℝ c.length F (g x))
        (fun a ↦ iteratedFDeriv ℝ (c.partSize a) f x)
        (fun a ↦ iteratedFDeriv ℝ (c.partSize a) g x)
      have hclen : c.length ≤ m := c.length_le.trans him
      have hF_lip_x : ‖iteratedFDeriv ℝ c.length F (f x) - iteratedFDeriv ℝ c.length F (g x)‖ ≤
          M * C₀ * ‖u - v‖ := by
        calc ‖iteratedFDeriv ℝ c.length F (f x) - iteratedFDeriv ℝ c.length F (g x)‖
            ≤ M * ‖f x - g x‖ :=
              hM_lip c.length hclen (f x) (hmemK u f hu hf huf x hxΩ)
                (g x) (hmemK v g hv hg hvg x hxΩ)
          _ ≤ M * (C₀ * ‖u - v‖) :=
              mul_le_mul_of_nonneg_left (hdiff_pt u v f g hf hg huf hvg x hxΩ) hM.le
          _ = M * C₀ * ‖u - v‖ := (mul_assoc _ _ _).symm
      have hF_bd_x : ‖iteratedFDeriv ℝ c.length F (f x)‖ ≤ M :=
        hM_le c.length (by omega) (f x) (hmemK u f hu hf huf x hxΩ)
      have hsub_deriv : ∀ a : Fin c.length,
          iteratedFDeriv ℝ (c.partSize a) f x - iteratedFDeriv ℝ (c.partSize a) g x =
            iteratedFDeriv ℝ (c.partSize a) (f - g) x := fun a ↦
        (iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt
          (hg.of_le (by simp)).contDiffAt).symm
      refine htel.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right hF_lip_x
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      · refine Finset.sum_le_sum fun b _ ↦ ?_
        simp_rw [hsub_deriv]
        exact mul_le_mul_of_nonneg_right hF_bd_x
          (Finset.prod_nonneg fun a _ ↦ by split_ifs <;> positivity)
    calc eLpNorm (iteratedFDeriv ℝ i (F ∘ f - F ∘ g)) 2 (volume.restrict (Ω : Set X))
        ≤ eLpNorm (fun x ↦ ∑ c : OrderedFinpartition i,
            ((M * C₀ * ‖u - v‖) * ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖ +
              ∑ b : Fin c.length, M * ∏ a : Fin c.length,
                if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
                else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
                  ‖iteratedFDeriv ℝ (c.partSize a) g x‖))
            2 (volume.restrict (Ω : Set X)) :=
          eLpNorm_mono_ae_real hmeas_lhs hpt_ae
      _ ≤ ∑ c : OrderedFinpartition i,
            eLpNorm (fun x ↦
              (M * C₀ * ‖u - v‖) * ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖ +
              ∑ b : Fin c.length, M * ∏ a : Fin c.length,
                if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
                else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
                  ‖iteratedFDeriv ℝ (c.partSize a) g x‖)
              2 (volume.restrict (Ω : Set X)) := by
          have heq : (fun x ↦ ∑ c : OrderedFinpartition i,
              ((M * C₀ * ‖u - v‖) * ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖ +
                ∑ b : Fin c.length, M * ∏ a : Fin c.length,
                  if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
                  else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
                    ‖iteratedFDeriv ℝ (c.partSize a) g x‖)) =
              ∑ c : OrderedFinpartition i, fun x ↦
                ((M * C₀ * ‖u - v‖) * ∏ a : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize a) g x‖ +
                  ∑ b : Fin c.length, M * ∏ a : Fin c.length,
                    if a = b then ‖iteratedFDeriv ℝ (c.partSize a) (f - g) x‖
                    else ‖iteratedFDeriv ℝ (c.partSize a) f x‖ +
                      ‖iteratedFDeriv ℝ (c.partSize a) g x‖) := by
            funext x; simp
          rw [heq]
          exact eLpNorm_sum_le one_le_two
      _ ≤ ∑ c : OrderedFinpartition i, (Lc c : ℝ≥0∞) * ‖u - v‖ₑ :=
          Finset.sum_le_sum fun c _ ↦ hLc c u v f g hu hv hf hg huf hvg
      _ = ((∑ c : OrderedFinpartition i, Lc c : ℝ≥0) : ℝ≥0∞) * ‖u - v‖ₑ := by
          push_cast
          rw [← Finset.sum_mul]

private lemma smooth_moser_lipschitz_bound {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {m : ℕ} (hm : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * m)
    (N : ℕ) (F : (Fin N → ℝ) → ℝ) (hF : ContDiff ℝ (m + 1 : ℕ) F)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L_R : ℝ, 0 < L_R ∧
      ∀ (u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m))
        (f g : WithLp 2 (ℝ × E) → Fin N → ℝ),
        ‖u‖ ≤ R + 1 → ‖v‖ ≤ R + 1 →
        ContDiff ℝ (∞ : ℕ∞ω) f → ContDiff ℝ (∞ : ℕ∞ω) g →
        (∀ a : Fin N, (Wkp.value m (u a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ f x a) →
        (∀ a : Fin N, (Wkp.value m (v a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ g x a) →
        ∀ wu wv : Wkp volume Ω 2 m,
          (Wkp.value m wu : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] (F ∘ f) →
          (Wkp.value m wv : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] (F ∘ g) →
          ‖wu - wv‖ ≤ L_R * ‖u - v‖ := by
  set X := WithLp 2 (ℝ × E)
  obtain ⟨C₀, hC₀, -, hmorrey_pt⟩ := exists_morrey_bounds hΩ hb hm
  obtain ⟨M, hM, hM_le, hM_lip⟩ := exists_contDiff_bounds_on_closedBall hF (C₀ * (R + 1))
  choose Li hLi using fun i : Fin (m + 1) ↦
    smooth_moser_order_bound hΩ hb hm N F hF hR hM hC₀ hmorrey_pt hM_le hM_lip
      (Nat.lt_succ_iff.mp i.isLt)
  let L_R : ℝ := max 1 (∑ i : Fin (m + 1), (Li i : ℝ))
  refine ⟨L_R, by positivity, fun u v f g hu hv hf hg huf hvg wu wv hwu hwv ↦ ?_⟩
  have hcd : ContDiff ℝ (m : ℕ) (F ∘ f - F ∘ g) :=
    ((hF.of_le (by exact_mod_cast Nat.le_succ m)).comp (hf.of_le (by simp))).sub
      ((hF.of_le (by exact_mod_cast Nat.le_succ m)).comp (hg.of_le (by simp)))
  have hw_sub_ae : (Wkp.value m (wu - wv) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
      (F ∘ f - F ∘ g) := by
    rw [wkp_value_sub]
    filter_upwards [hwu, hwv, Lp.coeFn_sub (Wkp.value m wu) (Wkp.value m wv)] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
    rfl
  have hnorm := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m (wu - wv)
    hcd.contDiffOn hw_sub_ae
  rw [← Fin.sum_univ_eq_sum_range] at hnorm
  calc ‖wu - wv‖ ≤ ∑ i : Fin (m + 1),
          lpNorm (iteratedFDeriv ℝ i.val (F ∘ f - F ∘ g)) 2 (volume.restrict (Ω : Set X)) :=
        hnorm
    _ ≤ ∑ i : Fin (m + 1), (Li i : ℝ) * ‖u - v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have he := hLi i u v f g hu hv hf hg huf hvg
        have hfin : (Li i : ℝ≥0∞) * ‖u - v‖ₑ ≠ ⊤ := by finiteness
        have htr := ENNReal.toReal_mono hfin he
        simpa only [lpNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using htr
    _ = (∑ i : Fin (m + 1), (Li i : ℝ)) * ‖u - v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ L_R * ‖u - v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma exists_smooth_seq_vec_ball {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {m N : ℕ} {R : ℝ} (u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m)) (hu : ‖u‖ ≤ R) :
    ∃ (u_seq : ℕ → PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m))
      (f_seq : ℕ → WithLp 2 (ℝ × E) → Fin N → ℝ),
      Tendsto u_seq atTop (𝓝 u) ∧
      (∀ r, ‖u_seq r‖ ≤ R + 1) ∧
      (∀ r, ContDiff ℝ (∞ : ℕ∞ω) (f_seq r)) ∧
      (∀ r (a : Fin N),
        (Wkp.value m (u_seq r a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ f_seq r x a) := by
  have hcoord : ∀ a : Fin N, ∃ φ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      Tendsto (fun r ↦ Wkp.restrictL (le_top : Ω ≤ ⊤) m
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m (φ r))) atTop (𝓝 (u a)) :=
    fun a ↦ exists_smooth_seq_wkp hΩ hb m (u a)
  choose φ hφ using hcoord
  let raw_u : ℕ → PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m) := fun r ↦
    WithLp.toLp 2 fun a ↦
      Wkp.restrictL (le_top : Ω ≤ ⊤) m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m (φ a r))
  have hraw_lim : Tendsto raw_u atTop (𝓝 u) := by
    have hpi : Tendsto (fun r a ↦
        Wkp.restrictL (le_top : Ω ≤ ⊤) m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m (φ a r)))
        atTop (𝓝 (WithLp.ofLp u)) := tendsto_pi_nhds.mpr hφ
    exact ((PiLp.continuous_toLp 2
      (fun _ : Fin N ↦ Wkp volume Ω 2 m)).tendsto (WithLp.ofLp u)).comp hpi
  have hev : ∀ᶠ r in atTop, ‖raw_u r‖ < R + 1 :=
    (hraw_lim.norm).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨fun r ↦ raw_u (r + N₀), fun r x a ↦ φ a (r + N₀) x,
    hraw_lim.comp (tendsto_add_atTop_nat N₀),
    fun r ↦ (hN₀ (r + N₀) (Nat.le_add_left N₀ r)).le,
    fun r ↦ contDiff_pi.mpr fun a ↦ (φ a (r + N₀)).contDiff,
    fun r a ↦ value_restrictL_ofTestFunctionₗ_ae m (φ a (r + N₀))⟩

private lemma moser_superposition_on_lipschitz {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {m : ℕ} (hm : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * m)
    (N : ℕ) (F : (Fin N → ℝ) → ℝ) (hF : ContDiff ℝ (m + 1 : ℕ) F) (hF0 : F 0 = 0)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C_R L_R : ℝ, 0 < C_R ∧ 0 < L_R ∧
      (∀ u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R →
        ∃ w : Wkp volume Ω 2 m,
          (Wkp.value m w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun a ↦ Wkp.value m (u a) x)) ∧
          ‖w‖ ≤ C_R * ‖u‖) ∧
      (∀ u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R → ‖v‖ ≤ R →
        ∀ wu wv : Wkp volume Ω 2 m,
          (Wkp.value m wu : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun a ↦ Wkp.value m (u a) x)) →
          (Wkp.value m wv : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
            (fun x ↦ F (fun a ↦ Wkp.value m (v a) x)) →
          ‖wu - wv‖ ≤ L_R * ‖u - v‖) := by
  set X := WithLp 2 (ℝ × E)
  obtain ⟨L_R, hL_R, hsmooth⟩ := smooth_moser_lipschitz_bound hΩ hb hm N F hF hR
  obtain ⟨C₀, hC₀, hmorrey_ae, hmorrey_pt⟩ := exists_morrey_bounds hΩ hb hm
  let B : ℝ := C₀ * (R + 1)
  have hB : 0 ≤ B := by positivity
  obtain ⟨M, hM, -, hM_lip⟩ := exists_contDiff_bounds_on_closedBall hF B
  have hexists_approx : ∀ (u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m)), ‖u‖ ≤ R →
      ∃ (u_seq : ℕ → PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m))
        (w_seq : ℕ → Wkp volume Ω 2 m) (w : Wkp volume Ω 2 m),
        Tendsto u_seq atTop (𝓝 u) ∧
        Tendsto w_seq atTop (𝓝 w) ∧
        (∀ r, ‖u_seq r‖ ≤ R + 1) ∧
        (∀ r, ∃ f : X → Fin N → ℝ, ContDiff ℝ (∞ : ℕ∞ω) f ∧
          (∀ a, (Wkp.value m (u_seq r a) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] fun x ↦ f x a) ∧
          (Wkp.value m (w_seq r) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] (F ∘ f)) ∧
        (Wkp.value m w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
          (fun x ↦ F (fun a ↦ Wkp.value m (u a) x)) ∧
        ‖w‖ ≤ L_R * ‖u‖ := by
    intro u hu
    obtain ⟨u_seq, f_seq, hu_lim, hu_ball, hf_cd, huf_ae⟩ :=
      exists_smooth_seq_vec_ball hΩ hb u hu
    have hw_ex : ∀ r, ∃ w : Wkp volume Ω 2 m,
        (Wkp.value m w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] (F ∘ f_seq r) := by
      intro r
      have hcd : ContDiff ℝ (m : ℕ) (F ∘ f_seq r) :=
        (hF.of_le (by exact_mod_cast Nat.le_succ m)).comp ((hf_cd r).of_le (by simp))
      exact Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
        (p := 2) m isOpen_univ hcd.contDiffOn hb.isCompact_closure subset_closure (subset_univ _)
    choose w_seq hw_ae using hw_ex
    have hcauchy : CauchySeq w_seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq (ε / L_R) (div_pos hε hL_R)
      refine ⟨N₁, fun r hr s hs ↦ ?_⟩
      rw [dist_eq_norm]
      have hlip := hsmooth (u_seq r) (u_seq s) (f_seq r) (f_seq s) (hu_ball r) (hu_ball s)
        (hf_cd r) (hf_cd s) (huf_ae r) (huf_ae s) (w_seq r) (w_seq s) (hw_ae r) (hw_ae s)
      have hdist : ‖u_seq r - u_seq s‖ < ε / L_R := by
        simpa [dist_eq_norm] using hN₁ r hr s hs
      calc ‖w_seq r - w_seq s‖ ≤ L_R * ‖u_seq r - u_seq s‖ := hlip
        _ < L_R * (ε / L_R) := mul_lt_mul_of_pos_left hdist hL_R
        _ = ε := mul_div_cancel₀ ε hL_R.ne'
    obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hnorm_w : ‖w‖ ≤ L_R * ‖u‖ := by
      have hv0 : Wkp.value m (0 : Wkp volume Ω 2 m) = 0 := by
        simpa only [Wkp.valueL_apply] using
          map_zero (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m)
      have h0_ae : ∀ a : Fin N,
          (Wkp.value m ((0 : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m)) a) : X → ℝ) =ᵐ[
            volume.restrict (Ω : Set X)] fun _ ↦ (0 : ℝ) := fun a ↦ by
        change (Wkp.value m (0 : Wkp volume Ω 2 m) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] 0
        rw [hv0]
        exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set X))
      have hF0_ae : (Wkp.value m (0 : Wkp volume Ω 2 m) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
          (F ∘ fun _ : X ↦ (0 : Fin N → ℝ)) := by
        rw [hv0]
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set X))] with x hx
        change ((0 : Lp ℝ 2 (volume.restrict (Ω : Set X))) : X → ℝ) x = F 0
        rw [hx, Pi.zero_apply, hF0]
      have hbd : ∀ r, ‖w_seq r‖ ≤ L_R * ‖u_seq r‖ := fun r ↦ by
        have h := hsmooth (u_seq r) 0 (f_seq r) (fun _ ↦ 0) (hu_ball r) (by simp; linarith)
          (hf_cd r) contDiff_const (huf_ae r) h0_ae (w_seq r) 0 (hw_ae r) hF0_ae
        simpa only [sub_zero] using h
      exact le_of_tendsto_of_tendsto hw_lim.norm (tendsto_const_nhds.mul hu_lim.norm)
        (.of_forall hbd)
    have hw_ident : (Wkp.value m w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ F (fun a ↦ Wkp.value m (u a) x) := by
      let target : X → ℝ := fun x ↦ F (fun a ↦ Wkp.value m (u a) x)
      have hmeas_target : AEStronglyMeasurable target (volume.restrict (Ω : Set X)) :=
        hF.continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_iff_aemeasurable.mpr
            (aemeasurable_pi_iff.mpr fun a ↦ (Lp.aestronglyMeasurable _).aemeasurable))
      have hu_in_K : ∀ᵐ x ∂volume.restrict (Ω : Set X),
          (fun a ↦ Wkp.value m (u a) x) ∈ Metric.closedBall (0 : Fin N → ℝ) B := by
        filter_upwards [ae_all_iff.mpr fun a ↦ hmorrey_ae (u a)] with x hx
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
        intro a
        exact (hx a).trans (mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le u a).trans (by linarith)) hC₀.le)
      have hμfin : volume.restrict (Ω : Set X) Set.univ ≠ ⊤ := by
        rw [Measure.restrict_apply_univ]
        exact hb.measure_lt_top.ne
      have hpow_fin : (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hμfin).ne
      have he_le : ∀ r : ℕ, eLpNorm (fun x ↦ Wkp.value m w x - target x) 2
          (volume.restrict (Ω : Set X)) ≤
          ‖w - w_seq r‖ₑ +
          (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
            ENNReal.ofReal (M * C₀) * ‖u_seq r - u‖ₑ := by
        intro r
        have h2m : AEStronglyMeasurable (fun x ↦ F (f_seq r x) - target x)
            (volume.restrict (Ω : Set X)) :=
          (hF.continuous.comp (hf_cd r).continuous).aestronglyMeasurable.sub hmeas_target
        have hdecomp : (fun x ↦ Wkp.value m w x - target x) =ᵐ[volume.restrict (Ω : Set X)]
            fun x ↦ Wkp.value m (w - w_seq r) x + (F (f_seq r x) - target x) := by
          filter_upwards [hw_ae r, Lp.coeFn_sub (Wkp.value m w) (Wkp.value m (w_seq r))]
            with x hwr hdw
          rw [wkp_value_sub, hdw, Pi.sub_apply, hwr]
          simp
        rw [eLpNorm_congr_ae hdecomp]
        have htri := eLpNorm_add_le (f := Wkp.value m (w - w_seq r))
          (g := fun x ↦ F (f_seq r x) - target x) (μ := volume.restrict (Ω : Set X)) one_le_two
        have ht1 : eLpNorm (Wkp.value m (w - w_seq r)) 2 (volume.restrict (Ω : Set X)) ≤
            ‖w - w_seq r‖ₑ := by
          rw [← MeasureTheory.Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (Wkp.norm_value_le m (w - w_seq r))
        have hdiff_ae : ∀ᵐ x ∂volume.restrict (Ω : Set X),
            ‖F (f_seq r x) - target x‖ ≤ M * C₀ * ‖u_seq r - u‖ := by
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hu_in_K,
            ae_all_iff.mpr fun a ↦ huf_ae r a,
            ae_all_iff.mpr fun a ↦ hmorrey_ae ((u_seq r - u) a),
            ae_all_iff.mpr fun a ↦ Lp.coeFn_sub (Wkp.value m (u_seq r a)) (Wkp.value m (u a))]
            with x hxΩ huK hufx hdiff_m hsub_lp
          have hfrK : f_seq r x ∈ Metric.closedBall (0 : Fin N → ℝ) B := by
            rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
            intro a
            have hcont_a : Continuous (fun y ↦ f_seq r y a) :=
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).contDiff.comp
                (hf_cd r)).continuous
            have hpt := hmorrey_pt (u_seq r a) (fun y ↦ f_seq r y a) hcont_a (huf_ae r a) x hxΩ
            rw [Real.norm_eq_abs]
            exact hpt.trans (mul_le_mul_of_nonneg_left
              ((PiLp.norm_apply_le (u_seq r) a).trans (hu_ball r)) hC₀.le)
          have h0 : ‖F (f_seq r x) - target x‖ =
              ‖iteratedFDeriv ℝ 0 F (f_seq r x) -
                iteratedFDeriv ℝ 0 F (fun a ↦ Wkp.value m (u a) x)‖ := by
            rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
              ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
          have hfx_diff : ‖f_seq r x - fun a ↦ Wkp.value m (u a) x‖ ≤ C₀ * ‖u_seq r - u‖ := by
            rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC₀.le (norm_nonneg _))]
            intro a
            have ha_eq : f_seq r x a - Wkp.value m (u a) x =
                Wkp.value m ((u_seq r - u) a) x := by
              change f_seq r x a - Wkp.value m (u a) x = Wkp.value m (u_seq r a - u a) x
              rw [wkp_value_sub, hsub_lp a, Pi.sub_apply, hufx a]
            rw [Pi.sub_apply, ha_eq]
            exact (hdiff_m a).trans
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u_seq r - u) a) hC₀.le)
          rw [h0]
          calc ‖iteratedFDeriv ℝ 0 F (f_seq r x) -
                  iteratedFDeriv ℝ 0 F (fun a ↦ Wkp.value m (u a) x)‖
              ≤ M * ‖f_seq r x - fun a ↦ Wkp.value m (u a) x‖ :=
                hM_lip 0 (Nat.zero_le m) _ hfrK _ huK
            _ ≤ M * (C₀ * ‖u_seq r - u‖) := mul_le_mul_of_nonneg_left hfx_diff hM.le
            _ = M * C₀ * ‖u_seq r - u‖ := (mul_assoc _ _ _).symm
        have ht2 : eLpNorm (fun x ↦ F (f_seq r x) - target x) 2 (volume.restrict (Ω : Set X)) ≤
            (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
              ENNReal.ofReal (M * C₀) * ‖u_seq r - u‖ₑ := by
          calc eLpNorm (fun x ↦ F (f_seq r x) - target x) 2 (volume.restrict (Ω : Set X))
              ≤ (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
                  ENNReal.ofReal (M * C₀ * ‖u_seq r - u‖) :=
                eLpNorm_le_of_ae_bound h2m hdiff_ae
            _ = (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
                  ENNReal.ofReal (M * C₀) * ‖u_seq r - u‖ₑ := by
                rw [ENNReal.ofReal_mul (mul_nonneg hM.le hC₀.le), ← mul_assoc, ofReal_norm]
        exact htri.trans (add_le_add ht1 ht2)
      have htend0 : Tendsto (fun r ↦
          ‖w - w_seq r‖ₑ +
            (volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
              ENNReal.ofReal (M * C₀) * ‖u_seq r - u‖ₑ) atTop (𝓝 0) := by
        have hw0 : Tendsto (fun r ↦ ‖w - w_seq r‖ₑ) atTop (𝓝 0) := by
          simpa [sub_self] using ((tendsto_const_nhds (x := w)).sub hw_lim).eNorm
        have hu0 : Tendsto (fun r ↦ ‖u_seq r - u‖ₑ) atTop (𝓝 0) := by
          simpa [sub_self] using (hu_lim.sub (tendsto_const_nhds (x := u))).eNorm
        have ht2 : Tendsto (fun r ↦
            ((volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
              ENNReal.ofReal (M * C₀)) * ‖u_seq r - u‖ₑ)
            atTop (𝓝 (((volume.restrict (Ω : Set X) Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
              ENNReal.ofReal (M * C₀)) * 0)) :=
          ENNReal.Tendsto.const_mul hu0 (Or.inr (ENNReal.mul_ne_top hpow_fin ENNReal.ofReal_ne_top))
        simpa only [mul_zero, add_zero] using hw0.add ht2
      have he_zero : eLpNorm (fun x ↦ Wkp.value m w x - target x) 2
          (volume.restrict (Ω : Set X)) = 0 :=
        le_antisymm (ge_of_tendsto htend0 (.of_forall he_le)) bot_le
      filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).mp he_zero] with x hx
      exact sub_eq_zero.mp hx
    exact ⟨u_seq, w_seq, w, hu_lim, hw_lim, hu_ball,
      fun r ↦ ⟨f_seq r, hf_cd r, huf_ae r, hw_ae r⟩, hw_ident, hnorm_w⟩
  refine ⟨L_R, L_R, hL_R, hL_R, ?_, ?_⟩
  · intro u hu
    obtain ⟨_, _, w, -, -, -, -, hw_ae, hw_norm⟩ := hexists_approx u hu
    exact ⟨w, hw_ae, hw_norm⟩
  · intro u v hu hv wu wv hwu hwv
    obtain ⟨u_seq, wu_seq, wu', hu_lim, hwu_lim, hu_ball, hfu, hwu'_ae, -⟩ := hexists_approx u hu
    obtain ⟨v_seq, wv_seq, wv', hv_lim, hwv_lim, hv_ball, hfv, hwv'_ae, -⟩ := hexists_approx v hv
    have heq_u : wu = wu' := Wkp.ext m (Lp.ext (hwu.trans hwu'_ae.symm))
    have heq_v : wv = wv' := Wkp.ext m (Lp.ext (hwv.trans hwv'_ae.symm))
    rw [heq_u, heq_v]
    have hstep : ∀ r, ‖wu_seq r - wv_seq r‖ ≤ L_R * ‖u_seq r - v_seq r‖ := by
      intro r
      obtain ⟨f, hf, huf, hwf⟩ := hfu r
      obtain ⟨g, hg, hvg, hwg⟩ := hfv r
      exact hsmooth (u_seq r) (v_seq r) f g (hu_ball r) (hv_ball r) hf hg huf hvg
        (wu_seq r) (wv_seq r) hwf hwg
    exact le_of_tendsto_of_tendsto (hwu_lim.sub hwv_lim).norm
      (tendsto_const_nhds.mul (hu_lim.sub hv_lim).norm) (.of_forall hstep)

end MoserSuperposition

/-! ### Section 3: Transport to `EuclideanSpace ℝ (Fin d)` -/

public section

/-- Complete proof of `TauCeti.PDE.sobolev_algebra_module_moser_superposition` via linear-isometry
transport to `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))` and supercritical Sobolev/Morrey
embeddings. -/
theorem sobolev_algebra_module_moser_superposition_proof
    {d m : ℕ} (hd : 0 < d) (hm : d < 2 * m)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (∀ k : ℕ, k ≤ m →
      ∃ C_mod : ℝ, 0 < C_mod ∧
        ∀ (u : Wkp volume Ω 2 m) (v : Wkp volume Ω 2 k),
          ∃ w : Wkp volume Ω 2 k,
            (Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
              (fun x ↦ Wkp.value m u x * Wkp.value k v x) ∧
            ‖w‖ ≤ C_mod * ‖u‖ * ‖v‖) ∧
    (∀ (N : ℕ) (F : (Fin N → ℝ) → ℝ),
      ContDiff ℝ (m + 1 : ℕ) F → F 0 = 0 →
      ∀ R : ℝ, 0 ≤ R →
        ∃ C_R L_R : ℝ, 0 < C_R ∧ 0 < L_R ∧
          (∀ u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R →
            ∃ w : Wkp volume Ω 2 m,
              (Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
                (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) ∧
              ‖w‖ ≤ C_R * ‖u‖) ∧
          (∀ u v : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m), ‖u‖ ≤ R → ‖v‖ ≤ R →
            ∀ wu wv : Wkp volume Ω 2 m,
              (Wkp.value m wu : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
                (fun x ↦ F (fun i ↦ Wkp.value m (u i) x)) →
              (Wkp.value m wv : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
                (fun x ↦ F (fun i ↦ Wkp.value m (v i) x)) →
              ‖wu - wv‖ ≤ L_R * ‖u - v‖)) := by
  let e := euclideanSplitEquiv hd
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  obtain ⟨L, hΩ'0, hb'0⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hΩ' : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).IsLipschitzDomainWith L :=
    hΩ'0
  have hb' : IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := hb'0
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set _) :=
    (Set.preimage_image_eq _ e.injective).symm
  have hΩ'Ω : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [hΩΩ']
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _)) :=
    measurePreserving_restrict_of_lie e hΩΩ'
  have hmp_symm : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Ω : Set _)) := measurePreserving_restrict_of_lie e.symm hΩ'Ω
  have hfin : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) < 2 * m := by
    have hrank : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
      rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    omega
  let Φ : (k : ℕ) → Wkp volume Ω' 2 k ≃ₗᵢ[ℝ] Wkp volume Ω 2 k := wkpCompLIE e hΩΩ'
  constructor
  · -- Part 1: Module multiplication.
    intro k hkm
    obtain ⟨C_mod, hC_mod, hmul⟩ := module_mul_on_lipschitz hΩ' hb' hfin hkm
    refine ⟨C_mod, hC_mod, fun u v ↦ ?_⟩
    obtain ⟨w', hw'_ae, hw'_norm⟩ := hmul ((Φ m).symm u) ((Φ k).symm v)
    refine ⟨Φ k w', ?_, ?_⟩
    · filter_upwards [value_wkpCompLIE_ae e hΩΩ' k w',
        hmp.quasiMeasurePreserving.ae_eq_comp hw'_ae,
        hmp.quasiMeasurePreserving.ae_eq_comp (value_wkpCompLIE_symm_ae e hΩΩ' m u),
        hmp.quasiMeasurePreserving.ae_eq_comp (value_wkpCompLIE_symm_ae e hΩΩ' k v)]
        with x h1 h2 h3 h4
      simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at h2 h3 h4
      rw [h1, h2, h3, h4]
    · simpa only [LinearIsometryEquiv.norm_map] using hw'_norm
  · -- Part 2: Moser superposition and local Lipschitz continuity.
    intro N F hF hF0 R hR
    obtain ⟨C_R, L_R, hC_R, hL_R, hcomp, hlip⟩ :=
      moser_superposition_on_lipschitz hΩ' hb' hfin N F hF hF0 R hR
    let toΩ' : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m) →
        PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω' 2 m) :=
      fun u ↦ WithLp.toLp 2 fun i ↦ (Φ m).symm (u i)
    have hnorm_toΩ' : ∀ u, ‖toΩ' u‖ = ‖u‖ := fun u ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [toΩ']
    have hsub_toΩ' : ∀ u v, toΩ' u - toΩ' v = toΩ' (u - v) := fun u v ↦ by
      ext i
      simp [toΩ']
    refine ⟨C_R, L_R, hC_R, hL_R, ?_, ?_⟩
    · intro u hu
      obtain ⟨w', hw'_ae, hw'_norm⟩ := hcomp (toΩ' u) (by rwa [hnorm_toΩ'])
      refine ⟨Φ m w', ?_, ?_⟩
      · filter_upwards [value_wkpCompLIE_ae e hΩΩ' m w',
          hmp.quasiMeasurePreserving.ae_eq_comp hw'_ae,
          ae_all_iff.mpr fun i ↦
            hmp.quasiMeasurePreserving.ae_eq_comp (value_wkpCompLIE_symm_ae e hΩΩ' m (u i))]
          with x h1 h2 h3
        simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at h2 h3
        rw [h1, h2]
        congr 1
        funext i
        exact h3 i
      · simpa only [LinearIsometryEquiv.norm_map, hnorm_toΩ'] using hw'_norm
    · intro u v hu hv wu wv hwu hwv
      have hwu' : (Wkp.value m ((Φ m).symm wu) : _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
          fun y ↦ F (fun i ↦ Wkp.value m (toΩ' u i) y) := by
        filter_upwards [value_wkpCompLIE_symm_ae e hΩΩ' m wu,
          hmp_symm.quasiMeasurePreserving.ae_eq_comp hwu,
          ae_all_iff.mpr fun i ↦ value_wkpCompLIE_symm_ae e hΩΩ' m (u i)]
          with y h1 h2 h3
        simp only [Function.comp_apply] at h2
        rw [h1, h2]
        congr 1
        funext i
        exact (h3 i).symm
      have hwv' : (Wkp.value m ((Φ m).symm wv) : _ → ℝ) =ᵐ[volume.restrict (Ω' : Set _)]
          fun y ↦ F (fun i ↦ Wkp.value m (toΩ' v i) y) := by
        filter_upwards [value_wkpCompLIE_symm_ae e hΩΩ' m wv,
          hmp_symm.quasiMeasurePreserving.ae_eq_comp hwv,
          ae_all_iff.mpr fun i ↦ value_wkpCompLIE_symm_ae e hΩΩ' m (v i)]
          with y h1 h2 h3
        simp only [Function.comp_apply] at h2
        rw [h1, h2]
        congr 1
        funext i
        exact (h3 i).symm
      have h := hlip (toΩ' u) (toΩ' v) (by rwa [hnorm_toΩ']) (by rwa [hnorm_toΩ'])
        ((Φ m).symm wu) ((Φ m).symm wv) hwu' hwv'
      rw [← map_sub, LinearIsometryEquiv.norm_map, hsub_toΩ', hnorm_toΩ'] at h
      exact h

end

end TauCeti.PDE

end
