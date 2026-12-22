/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Convex.LocallyUniformCompactness
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Epi-Convergence, Wijsman Continuity of Conjugation, and Support-Function Duality

This module develops reusable infrastructure for proper closed convex functions, sequential
epi-convergence, Wijsman's continuity theorem for Legendre–Fenchel conjugation, bounded-domain /
global-Lipschitz conjugate duality, and support-function representations of compact-domain convex
functions on finite-dimensional real inner product spaces:

1. **Proper closed convex functions (`Convex.IsProperClosedConvex`)**: convex real epigraph,
   lower semicontinuity, never `⊥`, finite somewhere; Fenchel–Moreau biconjugation `f⋆⋆ = f` and
   conjugate stability (`IsProperClosedConvex.fenchelConjugate`).
2. **Sequential epi-convergence (`Convex.EpiTendsto`)**: liminf lower bound and recovery
   sequences on topological spaces; Rockafellar–Wets equivalence with locally uniform convergence
   for finite convex functions (`epiTendsto_coe_iff_tendstoLocallyUniformly`); Wijsman's theorem
   `u_k →ᵉ v ↔ u_k⋆ →ᵉ v⋆` (`epiTendsto_iff_epiTendsto_fenchelConjugate`).
3. **Bounded-domain / Lipschitz and support-function duality**: bounded-domain / global-Lipschitz
   conjugate duality (`lipschitzWith_fenchelConjugate_of_norm_le`,
   `norm_le_of_fenchelConjugate_ne_top`), downward support function `supportFuncNegOne`,
   compact-domain support-function representation, and automatic upper boundedness from interior
   Lipschitz continuity.
4. **Witnesses**: scaled quadratics `(1 + 1/(k+1)) * ‖x‖² / 2 →ᵉ ‖x‖² / 2` and indicator-ball
   collapse to `{0}`.

## Main declarations

* `Convex.IsProperClosedConvex`, `Convex.isProperClosedConvex_def`,
  `Convex.isProperClosedConvex_iff`, `Convex.IsProperClosedConvex.convex_epigraph`,
  `Convex.IsProperClosedConvex.lowerSemicontinuous`, `Convex.IsProperClosedConvex.ne_bot`,
  `Convex.IsProperClosedConvex.exists_ne_top`,
  `Convex.IsProperClosedConvex.fenchelConjugate_fenchelConjugate`,
  `Convex.IsProperClosedConvex.fenchelConjugate`.
* `Convex.EpiTendsto`, `Convex.epiTendsto_def`, `Convex.epiTendsto_iff`,
  `Convex.EpiTendsto.le_liminf`, `Convex.EpiTendsto.exists_tendsto`,
  `Convex.epiTendsto_const`, `Convex.epiTendsto_of_tendstoLocallyUniformly`,
  `Convex.epiTendsto_coe_iff_tendstoLocallyUniformly`,
  `Convex.epiTendsto_iff_epiTendsto_fenchelConjugate`.
* `Convex.fenchelConjugate_ne_top_of_norm_le`, `Convex.fenchelConjugate_ne_bot_of_proper`,
  `Convex.lipschitzWith_fenchelConjugate_of_norm_le`,
  `Convex.norm_le_of_fenchelConjugate_ne_top`, `Convex.supportFuncNegOne`,
  `Convex.supportFuncNegOne_def`, `Convex.convexOn_supportFuncNegOne`,
  `Convex.lipschitzWith_supportFuncNegOne`,
  `Convex.exists_convexBody_fenchelConjugate_eq_supportFuncNegOne`,
  `Convex.isProperClosedConvex_fenchelConjugate_supportFuncNegOne`,
  `Convex.dom_fenchelConjugate_supportFuncNegOne`,
  `Convex.bddAbove_toReal_fenchelConjugate_supportFuncNegOne`,
  `Convex.bddAbove_toReal_of_isCompact_dom_of_lipschitzOnWith_interior`.
* `Convex.epiTendsto_scaled_half_norm_sq`, `Convex.epiTendsto_ball_quadratic_to_indicator_zero`.

## References

* Fernanda M. Baêta, Monika Ludwig, *On the Semicontinuity of Functionals on Function Spaces*,
  arXiv:2509.17426 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Convex

open Filter Metric Set TauCeti
open scoped Topology NNReal RealInnerProductSpace

/-! ### 1. Proper closed convex functions -/

section ProperClosedConvex

variable {E : Type*}

/-- An extended-real function `f : E → EReal` is proper, closed, and convex if its real epigraph
`{(x, t) | f x ≤ t}` is convex, `f` is lower semicontinuous, `f` never takes `⊥`, and `f` is
not identically `⊤`. -/
def IsProperClosedConvex [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
    (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

/-- Definitional unfolding of `IsProperClosedConvex`. -/
theorem isProperClosedConvex_def [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    (f : E → EReal) :
    IsProperClosedConvex f =
      (Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
        (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤) :=
  (rfl)

/-- Characterization of `IsProperClosedConvex`. -/
@[simp, grind =]
theorem isProperClosedConvex_iff [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {f : E → EReal} :
    IsProperClosedConvex f ↔
      Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
        (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ :=
  Iff.rfl

section Projections

variable [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] {f : E → EReal}

/-- The real epigraph of a proper closed convex function is convex. -/
theorem IsProperClosedConvex.convex_epigraph (hf : IsProperClosedConvex f) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := hf.1

/-- A proper closed convex function is lower semicontinuous. -/
theorem IsProperClosedConvex.lowerSemicontinuous (hf : IsProperClosedConvex f) :
    LowerSemicontinuous f := hf.2.1

/-- A proper closed convex function never takes the value `⊥`. -/
theorem IsProperClosedConvex.ne_bot (hf : IsProperClosedConvex f) (x : E) : f x ≠ ⊥ := hf.2.2.1 x

/-- A proper closed convex function is finite at some point. -/
theorem IsProperClosedConvex.exists_ne_top (hf : IsProperClosedConvex f) : ∃ x, f x ≠ ⊤ := hf.2.2.2

end Projections

section ConjugateProper

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}

/-- **Fenchel–Moreau biconjugation** for proper closed convex functions on a real Hilbert space. -/
theorem IsProperClosedConvex.fenchelConjugate_fenchelConjugate (hf : IsProperClosedConvex f) :
    fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) f) = f :=
  fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph hf.lowerSemicontinuous
    hf.ne_bot

/-- **Conjugation preserves properness, closedness, and convexity.** On a complete real inner
product space, if `f : E → EReal` is proper, closed, and convex, then its Legendre–Fenchel
conjugate `f⋆` is also proper, closed, and convex. -/
theorem IsProperClosedConvex.fenchelConjugate (hf : IsProperClosedConvex f) :
    IsProperClosedConvex (fenchelConjugate (innerₗ E) f) := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  refine ⟨convex_epigraph_fenchelConjugate (innerₗ E) f,
    lowerSemicontinuous_fenchelConjugate_innerₗ f,
    fun y ↦ fenchelConjugate_ne_bot (innerₗ E) hx₀ y, ?_⟩
  have hlt : (((f x₀).toReal - 1 : ℝ) : EReal) < f x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hf.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ := exists_affine_le_of_lt hf.convex_epigraph hf.lowerSemicontinuous
    hf.ne_bot hlt
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, ne_top_of_le_ne_top (EReal.coe_ne_top (-c))
    (fenchelConjugate_le (innerₗ E) fun x ↦ ?_)⟩
  rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add, innerₗ_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  exact hle x

end ConjugateProper

end ProperClosedConvex

/-! ### 2. Epi-convergence and locally uniform equivalence -/

section EpiConvergence

/-- Sequential epi-convergence `u_k →ᵉ v` on a topological space `X`:
1. for every `x : X` and every sequence `xseq → x`, `v x ≤ liminf_k u_k(xseq k)`;
2. for every `x : X`, there exists a recovery sequence `xseq → x` with `u_k(xseq k) → v x`. -/
def EpiTendsto {X : Type*} [TopologicalSpace X] (u : ℕ → X → EReal) (v : X → EReal) : Prop :=
  (∀ (x : X) (xseq : ℕ → X), Tendsto xseq atTop (𝓝 x) →
    v x ≤ liminf (fun k ↦ u k (xseq k)) atTop) ∧
  (∀ x : X, ∃ xseq : ℕ → X, Tendsto xseq atTop (𝓝 x) ∧
    Tendsto (fun k ↦ u k (xseq k)) atTop (𝓝 (v x)))

/-- Definitional unfolding of `EpiTendsto`. -/
theorem epiTendsto_def {X : Type*} [TopologicalSpace X] (u : ℕ → X → EReal) (v : X → EReal) :
    EpiTendsto u v =
      ((∀ (x : X) (xseq : ℕ → X), Tendsto xseq atTop (𝓝 x) →
          v x ≤ liminf (fun k ↦ u k (xseq k)) atTop) ∧
        (∀ x : X, ∃ xseq : ℕ → X, Tendsto xseq atTop (𝓝 x) ∧
          Tendsto (fun k ↦ u k (xseq k)) atTop (𝓝 (v x)))) := (rfl)

/-- Characterization of `EpiTendsto`. -/
@[simp, grind =]
theorem epiTendsto_iff {X : Type*} [TopologicalSpace X] {u : ℕ → X → EReal} {v : X → EReal} :
    EpiTendsto u v ↔
      (∀ (x : X) (xseq : ℕ → X), Tendsto xseq atTop (𝓝 x) →
        v x ≤ liminf (fun k ↦ u k (xseq k)) atTop) ∧
      (∀ x : X, ∃ xseq : ℕ → X, Tendsto xseq atTop (𝓝 x) ∧
        Tendsto (fun k ↦ u k (xseq k)) atTop (𝓝 (v x))) := Iff.rfl

/-- The liminf inequality for an epi-convergent sequence. -/
theorem EpiTendsto.le_liminf {X : Type*} [TopologicalSpace X] {u : ℕ → X → EReal} {v : X → EReal}
    (h : EpiTendsto u v) {x : X} {xseq : ℕ → X} (hx : Tendsto xseq atTop (𝓝 x)) :
    v x ≤ liminf (fun k ↦ u k (xseq k)) atTop := h.1 x xseq hx

/-- Existence of a recovery sequence at any point for an epi-convergent sequence. -/
theorem EpiTendsto.exists_tendsto {X : Type*} [TopologicalSpace X] {u : ℕ → X → EReal}
    {v : X → EReal} (h : EpiTendsto u v) (x : X) :
    ∃ xseq : ℕ → X, Tendsto xseq atTop (𝓝 x) ∧
      Tendsto (fun k ↦ u k (xseq k)) atTop (𝓝 (v x)) := h.2 x

/-- A constant sequence of lower semicontinuous functions epi-converges to itself. -/
theorem epiTendsto_const {X : Type*} [TopologicalSpace X] {v : X → EReal}
    (hv : LowerSemicontinuous v) : EpiTendsto (fun _ ↦ v) v := by
  refine ⟨fun x xseq hx ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, tendsto_const_nhds⟩⟩
  rw [le_liminf_iff]
  intro a ha
  exact hx.eventually (hv.lowerSemicontinuousAt x a ha)

/-- Locally uniform convergence of real-valued functions to a continuous limit implies
epi-convergence of the coerced `EReal`-valued functions. -/
theorem epiTendsto_of_tendstoLocallyUniformly {X : Type*} [TopologicalSpace X]
    {u : ℕ → X → ℝ} {v : X → ℝ} (hloc : TendstoLocallyUniformly u v atTop) (hv : Continuous v) :
    EpiTendsto (fun k x ↦ (u k x : EReal)) (fun x ↦ (v x : EReal)) := by
  refine ⟨fun x xseq hx ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
  · have hlim : Tendsto (fun k ↦ u k (xseq k)) atTop (𝓝 (v x)) :=
      hloc.tendsto_comp hv.continuousAt hx
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim).liminf_eq.ge
  · exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hloc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))

/-- From `kseq : ℕ → ℕ` with `n ≤ kseq n` and `zseq → z₀`, build a full sequence `wseq → z₀`
matching `zseq` along a strictly increasing sub-index `kseq (φ j)`. -/
private lemma exists_seq_tendsto_of_subseq {X : Type*} [TopologicalSpace X] {kseq : ℕ → ℕ}
    (hk : ∀ n, n ≤ kseq n) {zseq : ℕ → X} {z₀ : X} (hz : Tendsto zseq atTop (𝓝 z₀)) :
    ∃ (φ : ℕ → ℕ) (wseq : ℕ → X), StrictMono φ ∧ StrictMono (fun j ↦ kseq (φ j)) ∧
      Tendsto wseq atTop (𝓝 z₀) ∧ ∀ j, wseq (kseq (φ j)) = zseq (φ j) := by
  classical
  have hstep : ∀ a : ℕ, ∃ b : ℕ, a < b ∧ kseq a < kseq b := fun a ↦
    ⟨max a (kseq a) + 1, by omega, by have := hk (max a (kseq a) + 1); omega⟩
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ ((hstep (φ j)).choose_spec).1
  have hkφ_mono : StrictMono (fun j ↦ kseq (φ j)) :=
    strictMono_nat_of_lt_succ fun j ↦ ((hstep (φ j)).choose_spec).2
  let wseq : ℕ → X := fun k ↦ if h : ∃ j, kseq (φ j) = k then zseq (φ h.choose) else z₀
  have hw_eq : ∀ j, wseq (kseq (φ j)) = zseq (φ j) := fun j ↦ by
    have hex : ∃ i, kseq (φ i) = kseq (φ j) := ⟨j, rfl⟩
    rw [show wseq (kseq (φ j)) = zseq (φ hex.choose) from dite_eq_left hex,
      hkφ_mono.injective hex.choose_spec]
  have hw_lim : Tendsto wseq atTop (𝓝 z₀) := by
    rw [_root_.tendsto_nhds]
    intro U hU hz₀U
    obtain ⟨J, hJ⟩ := eventually_atTop.1
      ((hz.comp hφ_mono.tendsto_atTop).eventually (hU.mem_nhds hz₀U))
    refine eventually_atTop.2 ⟨kseq (φ J), fun k hk' ↦ ?_⟩
    by_cases hex : ∃ j, kseq (φ j) = k
    · rw [show wseq k = zseq (φ hex.choose) from dite_eq_left hex]
      refine hJ hex.choose (by
        by_contra hlt; push Not at hlt
        have hlt' : kseq (φ hex.choose) < kseq (φ J) := hkφ_mono hlt
        have heq : kseq (φ hex.choose) = k := hex.choose_spec; omega)
    · rw [show wseq k = z₀ from dite_eq_right hex]; exact hz₀U
  exact ⟨φ, wseq, hφ_mono, hkφ_mono, hw_lim, hw_eq⟩

private lemma tendsto_finset_sum' {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Local uniform upper bound for an epi-convergent sequence of finite convex functions on a
finite-dimensional real normed space. -/
private lemma epiTendsto_coe_locally_bddAbove_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ k, ConvexOn ℝ univ (u k))
    (hepi : EpiTendsto (fun k x ↦ (u k x : EReal)) (fun x ↦ (v x : EReal))) (x : E) :
    ∃ δ > 0, ∃ M : ℝ, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ closedBall x δ, u k z ≤ M := by
  classical
  let b := Module.finBasis ℝ E
  set n : ℕ := Module.finrank ℝ E
  let sgn : Bool → ℝ := fun t ↦ if t then 1 else -1
  obtain ⟨s0, -, hslim0⟩ := hepi.exists_tendsto x
  have hslim0' : Tendsto (fun k ↦ u k (s0 k)) atTop (𝓝 (v x)) := EReal.tendsto_coe.1 hslim0
  by_cases hn0 : n = 0
  · have : Subsingleton E := Module.finrank_zero_iff.1 hn0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hslim0'.eventually (gt_mem_nhds (lt_add_one (v x))))
    exact ⟨1, zero_lt_one, v x + 1, N, fun k hk z _ ↦
      (Subsingleton.elim z (s0 k)).symm ▸ (hN k hk).le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  have hrec : ∀ (i : Fin n) (t : Bool), ∃ s : ℕ → E,
      Tendsto s atTop (𝓝 (x + sgn t • b i)) ∧
      Tendsto (fun k ↦ u k (s k)) atTop (𝓝 (v (x + sgn t • b i))) := fun i t ↦ by
    obtain ⟨s, hs, hlim⟩ := hepi.exists_tendsto (x + sgn t • b i)
    exact ⟨s, hs, EReal.tendsto_coe.1 hlim⟩
  choose s hs hslim using hrec
  let e : E ≃L[ℝ] (Fin n → ℝ) := b.equivFun.toContinuousLinearEquiv
  set C_e : ℝ := ‖(e : E →L[ℝ] (Fin n → ℝ))‖ + 1
  have hCe_pos : 0 < C_e := by positivity
  let m : ℕ → E := fun k ↦ ((1 : ℝ) / (2 * (n : ℝ))) • ∑ i : Fin n, (s i true k + s i false k)
  let d : Fin n → ℕ → E := fun i k ↦ (1 / 2 : ℝ) • (s i true k - s i false k)
  have hm_lim : Tendsto m atTop (𝓝 x) := by
    have hsum : Tendsto (fun k ↦ ∑ i : Fin n, (s i true k + s i false k)) atTop
        (𝓝 (∑ _i : Fin n, (2 : ℝ) • x)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ by
        have h1 := (hs i true).add (hs i false)
        have h2 : (x + sgn true • b i) + (x + sgn false • b i) = (2 : ℝ) • x := by
          simp [sgn]; module
        rwa [h2] at h1
    have hconst : ((1 : ℝ) / (2 * (n : ℝ))) • (∑ _i : Fin n, (2 : ℝ) • x) = x := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, smul_smul, show (1 : ℝ) / (2 * (n : ℝ)) * (n : ℝ) * 2 = 1 by
          field_simp [hn_pos.ne'], one_smul]
    simpa only [hconst] using hsum.const_smul ((1 : ℝ) / (2 * (n : ℝ)))
  have hd_lim : ∀ i : Fin n, Tendsto (d i) atTop (𝓝 (b i)) := fun i ↦ by
    have h1 := ((hs i true).sub (hs i false)).const_smul (1 / 2 : ℝ)
    have h2 : (1 / 2 : ℝ) • ((x + sgn true • b i) - (x + sgn false • b i)) = b i := by
      simp [sgn]; module
    rwa [h2] at h1
  let A : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun k ↦
    ∑ i : Fin n, ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) i) (e (d i k))
  have hA_lim : Tendsto A atTop (𝓝 (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := by
    have h1 : (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = ∑ i : Fin n,
        ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℝ) i) (e (b i)) := by
      ext c j
      simp only [one_apply_eq_self, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have heb : ∀ i : Fin n, e (b i) j = if i = j then 1 else 0 := fun i ↦ by
        change b.equivFun (b i) j = _; rw [b.equivFun_self]
      simp [heb]
    rw [h1]
    exact tendsto_finset_sum' Finset.univ fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Fin n → ℝ) (Fin n → ℝ)
        (ContinuousLinearMap.proj (R := ℝ) i)).continuous.continuousAt.tendsto.comp
        (e.continuous.continuousAt.tendsto.comp (hd_lim i))
  have hinv_lim : Tendsto (fun k ↦ Ring.inverse (A k)) atTop
      (𝓝 (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := by
    have hc := (NormedRing.inverse_continuousAt (1 : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ)).tendsto
    rw [Units.val_one, Ring.inverse_one ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))] at hc
    exact hc.comp hA_lim
  have hunit_ev : ∀ᶠ k in atTop, IsUnit (A k) :=
    hA_lim.eventually (Units.isOpen.mem_nhds isUnit_one)
  set K_inv : ℝ := ‖(1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ + 1
  have hinv_norm_ev : ∀ᶠ k in atTop, ‖Ring.inverse (A k)‖ ≤ K_inv :=
    (hinv_lim.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hk ↦ hk.le
  have hKinv_pos : 0 < K_inv := by positivity
  set δ : ℝ := 1 / (4 * (n : ℝ) * K_inv * C_e)
  have hδ : 0 < δ := by positivity
  have hm_ev : ∀ᶠ k in atTop, ‖x - m k‖ ≤ δ := by
    have hlim := ((tendsto_const_nhds (x := x)).sub hm_lim).norm
    rw [sub_self, norm_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds hδ)).mono fun _ hk ↦ hk.le
  let vals : Fin n × Bool → ℝ := fun p ↦ v (x + sgn p.2 • b p.1)
  have hne_idx : (Finset.univ : Finset (Fin n × Bool)).Nonempty :=
    ⟨(⟨0, Nat.pos_of_ne_zero hn0⟩, true), Finset.mem_univ _⟩
  set M : ℝ := (Finset.univ.sup' hne_idx vals) + 1
  have hu_ev : ∀ᶠ k in atTop, ∀ (i : Fin n) (t : Bool), u k (s i t k) ≤ M := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro t
    exact ((hslim i t).eventually (gt_mem_nhds (by
      have := Finset.le_sup' vals (Finset.mem_univ (i, t)); linarith))).mono fun _ hk ↦ hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hunit_ev.and (hinv_norm_ev.and (hm_ev.and hu_ev)))
  refine ⟨δ, hδ, M, N, fun k hk z hz ↦ ?_⟩
  obtain ⟨hunit, hinv_n, hxm, huM⟩ := hN k hk
  set c : Fin n → ℝ := Ring.inverse (A k) (e (z - m k))
  have hAc : A k c = e (z - m k) := by
    obtain ⟨u_a, hu_a⟩ := hunit
    have hmul : A k * Ring.inverse (A k) = 1 := by
      rw [← hu_a, Ring.inverse_unit, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    change (A k * Ring.inverse (A k)) (e (z - m k)) = e (z - m k); rw [hmul]; rfl
  have hsum_d : ∑ i : Fin n, c i • d i k = z - m k := e.injective <| by
    rw [map_sum]; simp_rw [map_smul]; rw [← hAc]
    simp only [A, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  have hc_abs : ∀ i : Fin n, |c i| ≤ 1 / (2 * (n : ℝ)) := fun i ↦ by
    have hzx : ‖z - x‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hzm : ‖z - m k‖ ≤ 2 * δ := by
      have htri := norm_add_le (z - x) (x - m k); rw [sub_add_sub_cancel] at htri; linarith
    have hc_norm : ‖c‖ ≤ 1 / (2 * (n : ℝ)) := by
      calc ‖c‖ ≤ ‖Ring.inverse (A k)‖ * ‖e (z - m k)‖ := (Ring.inverse (A k)).le_opNorm _
        _ ≤ K_inv * (C_e * ‖z - m k‖) := mul_le_mul hinv_n
            (((e : E →L[ℝ] (Fin n → ℝ)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (by simp [C_e]) (norm_nonneg _)))
            (norm_nonneg _) hKinv_pos.le
        _ ≤ K_inv * (C_e * (2 * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzm hCe_pos.le) hKinv_pos.le
        _ = 1 / (2 * (n : ℝ)) := by
            simp only [δ]; field_simp [hn_pos.ne', hKinv_pos.ne', hCe_pos.ne']; ring
    exact (norm_le_pi_norm c i).trans hc_norm
  let w : Fin n × Bool → ℝ := fun p ↦
    if p.2 then 1 / (2 * (n : ℝ)) + c p.1 / 2 else 1 / (2 * (n : ℝ)) - c p.1 / 2
  have hw_nn : ∀ p ∈ (Finset.univ : Finset (Fin n × Bool)), 0 ≤ w p := fun ⟨i, t⟩ _ ↦ by
    have hci := abs_le.1 (hc_abs i)
    cases t <;> simp only [w, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  have hw_sum : ∑ p : Fin n × Bool, w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    simp_rw [show ∀ i : Fin n,
      (1 / (2 * (n : ℝ)) + c i / 2) + (1 / (2 * (n : ℝ)) - c i / 2) = 1 / (n : ℝ) from
      fun _ ↦ by field_simp [hn_pos.ne']; ring]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hz_eq : ∑ p : Fin n × Bool, w p • s p.1 p.2 k = z := by
    rw [Fintype.sum_prod_type]
    simp only [w, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    simp_rw [show ∀ i : Fin n,
      (1 / (2 * (n : ℝ)) + c i / 2) • s i true k + (1 / (2 * (n : ℝ)) - c i / 2) • s i false k =
        (1 / (2 * (n : ℝ))) • (s i true k + s i false k) + c i • d i k from
      fun _ ↦ by simp only [d]; module]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum]
    change m k + ∑ i : Fin n, c i • d i k = z; rw [hsum_d]; abel
  have hconv := (hu k).map_sum_le hw_nn hw_sum (fun p _ ↦ mem_univ (s p.1 p.2 k))
  rw [hz_eq] at hconv
  refine hconv.trans ((Finset.sum_le_sum (g := fun p ↦ w p * M) fun p hp ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hw_sum, one_mul]))
  rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (huM p.1 p.2) (hw_nn p hp)

/-- Uniform lower bound on compact sets for an epi-convergent sequence of real-valued functions. -/
private lemma epiTendsto_coe_bddBelow_on_isCompact {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E → ℝ} {v : E → ℝ}
    (hepi : EpiTendsto (fun k x ↦ (u k x : EReal)) (fun x ↦ (v x : EReal)))
    {S : Set E} (hS : IsCompact S) :
    ∃ m : ℝ, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ S, m ≤ u k z := by
  by_contra hnot; push Not at hnot
  choose kseq hk_ge zseq hz_mem hbad_val using fun n : ℕ ↦ hnot (-(n : ℝ)) n
  obtain ⟨z₀, -, ψ, hψ_mono, hψ_lim⟩ := hS.tendsto_subseq hz_mem
  have hkψ : ∀ j, j ≤ kseq (ψ j) := fun j ↦ (hψ_mono.id_le j).trans (hk_ge (ψ j))
  obtain ⟨φ, wseq, hφ_mono, hk_mono, hw_lim, hw_eq⟩ := exists_seq_tendsto_of_subseq hkψ hψ_lim
  have hfreq : ∃ᶠ k in atTop, (u k (wseq k) : EReal) ≤ ((v z₀ - 1 : ℝ) : EReal) :=
    frequently_atTop.2 fun a ↦ by
      obtain ⟨i, hi_a, hi_v⟩ :=
        ((hk_mono.tendsto_atTop.eventually (eventually_ge_atTop a)).and
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (hψ_mono.comp hφ_mono).tendsto_atTop
            |>.eventually (eventually_ge_atTop (1 - v z₀)))).exists
      refine ⟨kseq (ψ (φ i)), hi_a, ?_⟩
      rw [hw_eq i, EReal.coe_le_coe_iff]
      change 1 - v z₀ ≤ (ψ (φ i) : ℝ) at hi_v
      change u (kseq (ψ (φ i))) (zseq (ψ (φ i))) ≤ v z₀ - 1
      linarith [hbad_val (ψ (φ i))]
  have hcontra := EReal.coe_le_coe_iff.1 ((hepi.le_liminf hw_lim).trans
    (liminf_le_of_frequently_le hfreq))
  linarith

/-- **Equivalence of epi-convergence and locally uniform convergence for finite convex functions.**
On a finite-dimensional real normed space `E`, for finite-valued convex functions `u k : E → ℝ`
and `v : E → ℝ`, epi-convergence `(u k · : EReal) →ᵉ (v · : EReal)` is equivalent to locally
uniform convergence `u k → v`. -/
theorem epiTendsto_coe_iff_tendstoLocallyUniformly {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : ℕ → E → ℝ} {v : E → ℝ}
    (hu : ∀ k, ConvexOn ℝ univ (u k)) (hv : ConvexOn ℝ univ v) :
    EpiTendsto (fun k x ↦ (u k x : EReal)) (fun x ↦ (v x : EReal)) ↔
      TendstoLocallyUniformly u v atTop := by
  refine ⟨fun hepi ↦ ?_,
    fun hloc ↦ epiTendsto_of_tendstoLocallyUniformly hloc hv.continuous_of_univ⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : E)
  set R : ℝ := max R₀ 1
  have hR : 0 < R := by positivity
  have hKR : K ⊆ ball (0 : E) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  choose δ hδ M N hMN using fun x ↦ epiTendsto_coe_locally_bddAbove_of_convexOn hu hepi x
  obtain ⟨t, -, ht_sub⟩ := (isCompact_closedBall (0 : E) (2 * R)).elim_nhds_subcover
    (fun x ↦ ball x (δ x)) (fun x _ ↦ ball_mem_nhds x (hδ x))
  have ht_ne : t.Nonempty := by
    by_contra hempty
    have hmem := ht_sub (mem_closedBall_self (x := (0 : E)) (by positivity))
    rw [Finset.not_nonempty_iff_eq_empty.1 hempty] at hmem
    simp at hmem
  set M_up : ℝ := t.sup' ht_ne M
  set N_up : ℕ := t.sup N
  have hupper : ∀ k ≥ N_up, ∀ z ∈ closedBall (0 : E) (2 * R), u k z ≤ M_up := by
    intro k hk z hz
    obtain ⟨x, hx_t, hzx⟩ := mem_iUnion₂.1 (ht_sub hz)
    exact (hMN x k ((Finset.le_sup hx_t).trans hk) z (ball_subset_closedBall hzx)).trans
      (Finset.le_sup' M hx_t)
  obtain ⟨m_lo, N_lo, hlower⟩ :=
    epiTendsto_coe_bddBelow_on_isCompact hepi (isCompact_closedBall (0 : E) (2 * R))
  set C : ℝ := max |M_up| |m_lo|
  set N₀ : ℕ := max N_up N_lo
  have hC_bound : ∀ k ≥ N₀, ∀ z ∈ ball (0 : E) (2 * R), |u k z| ≤ C := fun k hk z hz ↦ by
    have hzcl : z ∈ closedBall (0 : E) (2 * R) := ball_subset_closedBall hz
    have h1 := hupper k ((le_max_left _ _).trans hk) z hzcl
    have h2 := hlower k ((le_max_right _ _).trans hk) z hzcl
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le m_lo, le_max_right |M_up| |m_lo|],
      by linarith [le_abs_self M_up, le_max_left |M_up| |m_lo|]⟩
  have hlip : ∀ k ≥ N₀, LipschitzOnWith (Real.toNNReal (2 * C / R)) (u k) (ball (0 : E) R) :=
    fun k hk ↦
      ((hu k).subset (subset_univ _) (convex_ball 0 (2 * R))).lipschitzOnWith_ball_of_abs_le
        hR (hC_bound k hk)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hnot
  have hbad : ∀ n : ℕ, ∃ k ≥ n, ∃ z ∈ K, ε ≤ dist (v z) (u k z) := fun n ↦ by
    by_contra hall; push Not at hall
    exact hnot (eventually_atTop.2 ⟨n, fun k hk z hz ↦ hall k hk z hz⟩)
  choose kseq hk_ge zseq hz_mem hbad_dist using hbad
  obtain ⟨z₀, hz₀K, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hz_mem
  have hkψ : ∀ j, j ≤ kseq (ψ j) := fun j ↦ (hψ_mono.id_le j).trans (hk_ge (ψ j))
  obtain ⟨φ, -, hφ_mono, hk_mono, -, -⟩ := exists_seq_tendsto_of_subseq hkψ hψ_lim
  obtain ⟨rseq, hr_lim, hr_val⟩ := hepi.exists_tendsto z₀
  have hr_val' : Tendsto (fun k ↦ u k (rseq k)) atTop (𝓝 (v z₀)) := EReal.tendsto_coe.1 hr_val
  set L : ℝ := 2 * C / R
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg M_up) (le_max_left _ _)
  have hL_eq : ((Real.toNNReal (2 * C / R) : ℝ≥0) : ℝ) = L := Real.coe_toNNReal _ (by positivity)
  have hsub_tendsto : Tendsto (fun j ↦ u (kseq (ψ (φ j))) (zseq (ψ (φ j)))) atTop (𝓝 (v z₀)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hr_sub : Tendsto (fun j ↦ rseq (kseq (ψ (φ j)))) atTop (𝓝 z₀) :=
      hr_lim.comp hk_mono.tendsto_atTop
    have hz_sub : Tendsto (fun j ↦ zseq (ψ (φ j))) atTop (𝓝 z₀) :=
      hψ_lim.comp hφ_mono.tendsto_atTop
    have hval_sub : Tendsto (fun j ↦ u (kseq (ψ (φ j))) (rseq (kseq (ψ (φ j))))) atTop (𝓝 (v z₀)) :=
      hr_val'.comp hk_mono.tendsto_atTop
    have hdist_zr : Tendsto (fun j ↦ dist (zseq (ψ (φ j))) (rseq (kseq (ψ (φ j))))) atTop
        (𝓝 0) := by
      simpa only [dist_self] using hz_sub.dist hr_sub
    have hL1 : 0 < L + 1 := by positivity
    obtain ⟨J, hJ⟩ := eventually_atTop.1
      ((hk_mono.tendsto_atTop.eventually (eventually_ge_atTop N₀)).and
        ((hr_sub.eventually (isOpen_ball.mem_nhds (hKR hz₀K))).and
          ((hval_sub.eventually (Metric.ball_mem_nhds _ (half_pos hδ))).and
            (hdist_zr.eventually (gt_mem_nhds (div_pos hδ (by positivity : 0 < 2 * (L + 1))))))))
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨hkN₀, hrB, hvd, hdd⟩ := hJ j hj
    have hlip_j := (hlip (kseq (ψ (φ j))) hkN₀).dist_le_mul _ (hKR (hz_mem (ψ (φ j)))) _ hrB
    rw [hL_eq] at hlip_j
    have h1 : dist (u (kseq (ψ (φ j))) (zseq (ψ (φ j))))
        (u (kseq (ψ (φ j))) (rseq (kseq (ψ (φ j))))) < δ / 2 := by
      calc _ ≤ L * dist (zseq (ψ (φ j))) (rseq (kseq (ψ (φ j)))) := hlip_j
        _ ≤ (L + 1) * dist (zseq (ψ (φ j))) (rseq (kseq (ψ (φ j)))) :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L + 1) * (δ / (2 * (L + 1))) := mul_lt_mul_of_pos_left hdd hL1
        _ = δ / 2 := by field_simp [hL1.ne']
    have hvd' : dist (u (kseq (ψ (φ j))) (rseq (kseq (ψ (φ j))))) (v z₀) < δ / 2 := hvd
    exact (dist_triangle _ (u (kseq (ψ (φ j))) (rseq (kseq (ψ (φ j))))) _).trans_lt (by linarith)
  have hv_sub : Tendsto (fun j ↦ v (zseq (ψ (φ j)))) atTop (𝓝 (v z₀)) :=
    hv.continuous_of_univ.continuousAt.tendsto.comp (hψ_lim.comp hφ_mono.tendsto_atTop)
  have hdist_lim : Tendsto (fun j ↦ dist (v (zseq (ψ (φ j))))
      (u (kseq (ψ (φ j))) (zseq (ψ (φ j))))) atTop (𝓝 0) := by
    simpa only [dist_self] using hv_sub.dist hsub_tendsto
  have hle0 : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun j ↦ hbad_dist (ψ (φ j)))
  linarith

end EpiConvergence

/-! ### 3. Wijsman's continuity theorem for Legendre–Fenchel conjugation -/

section Wijsman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Part 1 of Wijsman's theorem: epi-convergence of proper closed convex functions gives the
liminf inequality for their Legendre–Fenchel conjugates. -/
private lemma wijsman_liminf {u : ℕ → E → EReal} {v : E → EReal}
    (hepi : EpiTendsto u v) (y : E) (yseq : ℕ → E)
    (hy : Tendsto yseq atTop (𝓝 y)) :
    fenchelConjugate (innerₗ E) v y ≤
      liminf (fun k ↦ fenchelConjugate (innerₗ E) (u k) (yseq k)) atTop := by
  rw [le_liminf_iff]
  intro a ha
  rw [fenchelConjugate_apply] at ha
  obtain ⟨x, hx_lt⟩ := lt_iSup_iff.1 ha
  obtain ⟨xseq, hx_lim, hux_lim⟩ := hepi.exists_tendsto x
  have hinner : Tendsto (fun k ↦ (innerₗ E (xseq k) (yseq k) : EReal)) atTop
      (𝓝 (innerₗ E x y : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp
      (by simpa only [innerₗ_apply_apply] using hx_lim.inner hy)
  have hneg : Tendsto (fun k ↦ -u k (xseq k)) atTop (𝓝 (-v x)) :=
    continuous_neg.continuousAt.tendsto.comp hux_lim
  have hadd := EReal.continuousAt_add (p := ((innerₗ E x y : EReal), -v x))
    (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  have hlim_sub : Tendsto (fun k ↦ ((innerₗ E (xseq k) (yseq k) : EReal) - u k (xseq k)))
      atTop (𝓝 ((innerₗ E x y : EReal) - v x)) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      hadd.tendsto.comp (hinner.prodMk_nhds hneg)
  filter_upwards [hlim_sub.eventually (lt_mem_nhds hx_lt)] with k hk
  exact hk.trans_le (sub_le_fenchelConjugate (innerₗ E) (u k) (xseq k) (yseq k))

omit [FiniteDimensional ℝ E] in
/-- Helper for Wijsman's separation step: the open cone `{(x, t) | t < ⟪x, y⟫ - δ ‖x‖ - (r + δ)}`
is open and convex. -/
private lemma isOpen_and_convex_wijsmanCone (y : E) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsOpen {p : E × ℝ | p.2 < ⟪p.1, y⟫ - δ * ‖p.1‖ - (r + δ)} ∧
      Convex ℝ {p : E × ℝ | p.2 < ⟪p.1, y⟫ - δ * ‖p.1‖ - (r + δ)} := by
  have hcont : Continuous (fun p : E × ℝ ↦ ⟪p.1, y⟫ - δ * ‖p.1‖ - (r + δ)) := by
    fun_prop
  refine ⟨isOpen_lt continuous_snd hcont, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hnorm : ‖a • p₁.1 + b • p₂.1‖ ≤ a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
    calc ‖a • p₁.1 + b • p₂.1‖ ≤ ‖a • p₁.1‖ + ‖b • p₂.1‖ := norm_add_le _ _
      _ = a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hcomb : a * p₁.2 + b * p₂.2 <
      a * (⟪p₁.1, y⟫ - δ * ‖p₁.1‖ - (r + δ)) + b * (⟪p₂.1, y⟫ - δ * ‖p₂.1‖ - (r + δ)) := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hp₂]
    · rcases hb.eq_or_lt with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simp [hp₁]
      · exact add_lt_add (mul_lt_mul_of_pos_left hp₁ ha') (mul_lt_mul_of_pos_left hp₂ hb')
  have h1 : a * (r + δ) + b * (r + δ) = r + δ := by rw [← add_mul, hab, one_mul]
  have h2 : δ * ‖a • p₁.1 + b • p₂.1‖ ≤ a * (δ * ‖p₁.1‖) + b * (δ * ‖p₂.1‖) := by
    have := mul_le_mul_of_nonneg_left hnorm hδ.le; linarith
  linarith

omit [FiniteDimensional ℝ E] in
/-- Limit of the interpolated upper-bound expression in the unbounded Wijsman case. -/
private lemma wijsman_rhs_tendsto {lam : ℕ → ℝ} {zm x0m : ℕ → E} {zbar x₀ y : E} {r₀ R₁ δ r : ℝ}
    (hlam : Tendsto lam atTop (𝓝 0)) (hzm : Tendsto zm atTop (𝓝 zbar))
    (hx0 : Tendsto x0m atTop (𝓝 x₀)) :
    Tendsto (fun m ↦ (1 - lam m) * (r₀ + 1) + ⟪zm m - (1 - lam m) • x0m m, y⟫ -
      δ * (R₁ - lam m * (‖x₀‖ + 1)) - lam m * (r + δ)) atTop
      (𝓝 ((r₀ + 1) + ⟪zbar - x₀, y⟫ - δ * R₁)) := by
  have h1 : Tendsto (fun m ↦ (1 - lam m) * (r₀ + 1)) atTop (𝓝 (r₀ + 1)) := by
    simpa only [sub_zero, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hlam).mul (tendsto_const_nhds (x := r₀ + 1)))
  have h2 : Tendsto (fun m ↦ ⟪zm m - (1 - lam m) • x0m m, y⟫) atTop (𝓝 ⟪zbar - x₀, y⟫) := by
    have hvec := hzm.sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hlam).smul hx0)
    rw [sub_zero, one_smul] at hvec
    exact hvec.inner tendsto_const_nhds
  have h3 : Tendsto (fun m ↦ δ * (R₁ - lam m * (‖x₀‖ + 1))) atTop (𝓝 (δ * R₁)) := by
    simpa only [zero_mul, sub_zero] using (tendsto_const_nhds (x := δ)).mul
      ((tendsto_const_nhds (x := R₁)).sub (hlam.mul (tendsto_const_nhds (x := ‖x₀‖ + 1))))
  have h4 : Tendsto (fun m ↦ lam m * (r + δ)) atTop (𝓝 0) := by
    have h := hlam.mul (tendsto_const_nhds (x := r + δ)); rwa [zero_mul] at h
  simpa only [sub_zero] using ((h1.add h2).sub h3).sub h4

/-- Unbounded-sequence contradiction for `wijsman_eventually_disjoint_cone`. -/
private lemma wijsman_unbounded_false {u : ℕ → E → EReal} {v : E → EReal}
    (hu : ∀ k, IsProperClosedConvex (u k)) (hv : IsProperClosedConvex v) (hepi : EpiTendsto u v)
    {y : E} {r δ : ℝ} (hvr : fenchelConjugate (innerₗ E) v y = (r : EReal)) (hδ : 0 < δ)
    {kseq : ℕ → ℕ} (hk_mono : StrictMono kseq) {pseq : ℕ → E × ℝ}
    (hpS : ∀ j, (pseq j).2 < ⟪(pseq j).1, y⟫ - δ * ‖(pseq j).1‖ - (r + δ))
    (hpE : ∀ j, u (kseq j) (pseq j).1 ≤ (pseq j).2)
    (hbdd : ∀ B : ℝ, ∃ j, B < ‖(pseq j).1‖) : False := by
  obtain ⟨x₀, hx₀_top⟩ := hv.exists_ne_top
  set r₀ : ℝ := (v x₀).toReal
  have hvr₀ : v x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀_top (hv.ne_bot x₀)).symm
  obtain ⟨x₀seq, hx₀_lim, hux₀_lim⟩ := hepi.exists_tendsto x₀
  have hbig : ∀ n : ℕ, ∃ j ≥ n, (n : ℝ) + ‖x₀‖ + 2 < ‖(pseq j).1‖ := fun n ↦ by
    by_contra hall; push Not at hall
    set B_init : ℝ := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n)⟩
      fun j ↦ ‖(pseq j).1‖
    obtain ⟨j, hj⟩ := hbdd (max B_init ((n : ℝ) + ‖x₀‖ + 2))
    by_cases hjn : j < n
    · have hle : ‖(pseq j).1‖ ≤ B_init :=
        Finset.le_sup' (f := fun i ↦ ‖(pseq i).1‖) (Finset.mem_range.2 (by omega))
      linarith [le_max_left B_init ((n : ℝ) + ‖x₀‖ + 2)]
    · linarith [hall j (by omega), le_max_right B_init ((n : ℝ) + ‖x₀‖ + 2)]
  choose jseq hj_ge hj_norm using hbig
  have hstep_α : ∀ m : ℕ, ∃ m' > m, jseq m < jseq m' := fun m ↦
    ⟨max m (jseq m) + 1, by omega, by have := hj_ge (max m (jseq m) + 1); omega⟩
  let α : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep_α prev).choose
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun m ↦ (hstep_α (α m)).choose_spec.1
  have hjα_mono : StrictMono (fun m ↦ jseq (α m)) :=
    strictMono_nat_of_lt_succ fun m ↦ (hstep_α (α m)).choose_spec.2
  let km : ℕ → ℕ := fun m ↦ kseq (jseq (α m))
  have hkm_mono : StrictMono km := hk_mono.comp hjα_mono
  let xm : ℕ → E := fun m ↦ (pseq (jseq (α m))).1
  let tm : ℕ → ℝ := fun m ↦ (pseq (jseq (α m))).2
  have hx₀m_lim : Tendsto (fun m ↦ x₀seq (km m)) atTop (𝓝 x₀) :=
    hx₀_lim.comp hkm_mono.tendsto_atTop
  have hux₀m_lim : Tendsto (fun m ↦ u (km m) (x₀seq (km m))) atTop (𝓝 (r₀ : EReal)) := by
    rw [← hvr₀]; exact hux₀_lim.comp hkm_mono.tendsto_atTop
  set R₁ : ℝ := (|r₀ - (⟪x₀, y⟫ - r)| + 1) / δ + 1
  have hR₁ : 0 < R₁ := by positivity
  have h1 : ∀ᶠ m in atTop, ‖x₀seq (km m) - x₀‖ < 1 := by
    have hlim := (hx₀m_lim.sub (tendsto_const_nhds (x := x₀))).norm
    rw [sub_self, norm_zero] at hlim
    exact hlim.eventually (gt_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ m in atTop, u (km m) (x₀seq (km m)) ≤ ((r₀ + 1 : ℝ) : EReal) :=
    (hux₀m_lim.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_one r₀)))).mono
      fun _ hm ↦ hm.le
  have h3 : ∀ᶠ m in atTop, R₁ + ‖x₀‖ + 1 < ‖xm m‖ := by
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp hα_mono.tendsto_atTop).eventually
      (eventually_gt_atTop R₁)] with m hm
    have hm' : R₁ < Nat.cast (R := ℝ) (α m) := hm
    have hnorm : Nat.cast (R := ℝ) (α m) + ‖x₀‖ + 2 < ‖xm m‖ := hj_norm (α m)
    linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  have hM₀_dist : ∀ m ≥ M₀, R₁ < ‖xm m - x₀seq (km m)‖ ∧ ‖x₀seq (km m)‖ ≤ ‖x₀‖ + 1 :=
    fun m hm ↦ by
      obtain ⟨hm1, -, hm3⟩ := hM₀ m hm
      have hx₀_le : ‖x₀seq (km m)‖ ≤ ‖x₀‖ + 1 := by
        have := norm_add_le x₀ (x₀seq (km m) - x₀); rw [add_sub_cancel] at this; linarith
      have htri := norm_add_le (xm m - x₀seq (km m)) (x₀seq (km m))
      rw [sub_add_cancel] at htri; exact ⟨by linarith, hx₀_le⟩
  let lam : ℕ → ℝ := fun m ↦ R₁ / ‖xm (m + M₀) - x₀seq (km (m + M₀))‖
  let zm : ℕ → E := fun m ↦ (1 - lam m) • x₀seq (km (m + M₀)) + lam m • xm (m + M₀)
  have hzm_ball : ∀ m, zm m ∈ closedBall x₀ (R₁ + 1) := fun m ↦ by
    have hm_ge := Nat.le_add_left M₀ m
    obtain ⟨hR1m, -⟩ := hM₀_dist (m + M₀) hm_ge
    obtain ⟨hm1, -, -⟩ := hM₀ (m + M₀) hm_ge
    have hdpos : 0 < ‖xm (m + M₀) - x₀seq (km (m + M₀))‖ := hR₁.trans hR1m
    have hnorm_diff : ‖zm m - x₀seq (km (m + M₀))‖ = R₁ := by
      rw [show zm m - x₀seq (km (m + M₀)) = lam m • (xm (m + M₀) - x₀seq (km (m + M₀))) by
        simp only [zm]; module, norm_smul, Real.norm_of_nonneg (div_pos hR₁ hdpos).le,
        div_mul_cancel₀ R₁ hdpos.ne']
    rw [mem_closedBall, dist_eq_norm]
    have htri := norm_add_le (zm m - x₀seq (km (m + M₀))) (x₀seq (km (m + M₀)) - x₀)
    rw [sub_add_sub_cancel] at htri; linarith
  obtain ⟨zbar, -, φ, hφ_mono, hzm_lim⟩ :=
    (isCompact_closedBall x₀ (R₁ + 1)).tendsto_subseq hzm_ball
  have hlam_lim : Tendsto (fun m ↦ lam (φ m)) atTop (𝓝 0) := by
    have hden : Tendsto (fun m ↦ ‖xm (φ m + M₀) - x₀seq (km (φ m + M₀))‖) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
          (hα_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat M₀).comp
            hφ_mono.tendsto_atTop))).eventually (eventually_gt_atTop (b + ‖x₀‖ + 1)))
      refine ⟨M₁, fun m hm ↦ ?_⟩
      obtain ⟨-, hx₀_le⟩ := hM₀_dist (φ m + M₀) (Nat.le_add_left M₀ (φ m))
      have htri := norm_add_le (xm (φ m + M₀) - x₀seq (km (φ m + M₀))) (x₀seq (km (φ m + M₀)))
      rw [sub_add_cancel] at htri
      have hnorm := hj_norm (α (φ m + M₀)); have h1' := hM₁ m hm
      change b + ‖x₀‖ + 1 < Nat.cast (R := ℝ) (α (φ m + M₀)) at h1'
      change Nat.cast (R := ℝ) (α (φ m + M₀)) + ‖x₀‖ + 2 < ‖xm (φ m + M₀)‖ at hnorm
      have hstep1 : (b + ‖x₀‖ + 1) + ‖x₀‖ + 2 < ‖xm (φ m + M₀)‖ :=
        (add_lt_add_left (add_lt_add_left h1' ‖x₀‖) 2).trans hnorm
      change b ≤ ‖xm (φ m + M₀) - x₀seq (km (φ m + M₀))‖
      have hnn : 0 ≤ ‖x₀‖ := norm_nonneg x₀
      linarith only [hx₀_le, htri, hstep1, hnn]
    have hmul := (tendsto_const_nhds (x := R₁)).mul (tendsto_inv_atTop_zero.comp hden)
    rw [mul_zero] at hmul
    simpa only [lam, div_eq_mul_inv, Function.comp_def] using hmul
  have hkm_ge : ∀ m, m ≤ km (φ m + M₀) := fun m ↦
    ((hφ_mono.id_le m).trans (Nat.le_add_right (φ m) M₀)).trans (hkm_mono.id_le _)
  obtain ⟨ψ, wseq, hψ_mono, hkψ_mono, hw_lim, hw_eq⟩ :=
    exists_seq_tendsto_of_subseq hkm_ge hzm_lim
  let rhs : ℕ → ℝ := fun m ↦
    (1 - lam (φ (ψ m))) * (r₀ + 1) +
      ⟪zm (φ (ψ m)) - (1 - lam (φ (ψ m))) • x₀seq (km (φ (ψ m) + M₀)), y⟫ -
      δ * (R₁ - lam (φ (ψ m)) * (‖x₀‖ + 1)) - lam (φ (ψ m)) * (r + δ)
  have hrhs_le : ∀ m, u (km (φ (ψ m) + M₀)) (zm (φ (ψ m))) ≤ (rhs m : EReal) := fun m ↦ by
    set idx := φ (ψ m) + M₀
    have hge := Nat.le_add_left M₀ (φ (ψ m))
    obtain ⟨hR1m, hx₀_le⟩ := hM₀_dist idx hge
    obtain ⟨-, hux0, -⟩ := hM₀ idx hge
    have hdpos : 0 < ‖xm idx - x₀seq (km idx)‖ := hR₁.trans hR1m
    have hlam_pos : 0 ≤ lam (φ (ψ m)) := (div_pos hR₁ hdpos).le
    have hlam_lt : lam (φ (ψ m)) < 1 := (div_lt_one hdpos).2 hR1m
    have h1m_nn : 0 ≤ 1 - lam (φ (ψ m)) := by linarith
    have hconv : u (km idx) (zm (φ (ψ m))) ≤
        (((1 - lam (φ (ψ m))) * (r₀ + 1) + lam (φ (ψ m)) * tm idx : ℝ) : EReal) := by
      have hc := (hu (km idx)).convex_epigraph (x := (x₀seq (km idx), r₀ + 1))
        (y := (xm idx, tm idx)) hux0 (hpE (jseq (α idx))) h1m_nn hlam_pos (by ring)
      simpa only [mem_ofPred_eq, zm, idx, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add] using hc
    refine hconv.trans (EReal.coe_le_coe_iff.2 ?_)
    have htm_lt : tm idx < ⟪xm idx, y⟫ - δ * ‖xm idx‖ - (r + δ) := hpS (jseq (α idx))
    have hinner_eq : lam (φ (ψ m)) * ⟪xm idx, y⟫ =
        ⟪zm (φ (ψ m)) - (1 - lam (φ (ψ m))) • x₀seq (km idx), y⟫ := by
      rw [← real_inner_smul_left]; congr 1; simp only [zm, idx]; abel
    have hlam_norm : R₁ - lam (φ (ψ m)) * (‖x₀‖ + 1) ≤ lam (φ (ψ m)) * ‖xm idx‖ := by
      have h1' : lam (φ (ψ m)) * ‖xm idx - x₀seq (km idx)‖ = R₁ := div_mul_cancel₀ R₁ hdpos.ne'
      have htri := norm_sub_le (xm idx) (x₀seq (km idx))
      have h2' := mul_le_mul_of_nonneg_left
        (show ‖xm idx - x₀seq (km idx)‖ ≤ ‖xm idx‖ + (‖x₀‖ + 1) by linarith) hlam_pos
      linarith
    simp only [rhs]; nlinarith [mul_le_mul_of_nonneg_left htm_lt.le hlam_pos]
  have hrhs_lim := wijsman_rhs_tendsto (y := y) (r₀ := r₀) (R₁ := R₁) (δ := δ) (r := r)
    (hlam_lim.comp hψ_mono.tendsto_atTop) (hzm_lim.comp hψ_mono.tendsto_atTop)
    (hx₀m_lim.comp ((tendsto_add_atTop_nat M₀).comp (hφ_mono.comp hψ_mono).tendsto_atTop))
  set L : ℝ := (r₀ + 1) + ⟪zbar - x₀, y⟫ - δ * R₁
  have hfreq : ∃ᶠ k in atTop, u k (wseq k) ≤ ((L + δ / 2 : ℝ) : EReal) :=
    frequently_atTop.2 fun a ↦ by
      obtain ⟨m, hma, hmL⟩ := ((hkψ_mono.tendsto_atTop.eventually (eventually_ge_atTop a)).and
        (hrhs_lim.eventually (gt_mem_nhds (by linarith : L < L + δ / 2)))).exists
      refine ⟨km (φ (ψ m) + M₀), hma, ?_⟩
      rw [hw_eq m]; exact (hrhs_le m).trans (EReal.coe_le_coe_iff.2 hmL.le)
  have hv_le : v zbar ≤ ((L + δ / 2 : ℝ) : EReal) :=
    (hepi.le_liminf hw_lim).trans (liminf_le_of_frequently_le hfreq)
  have hfy : (innerₗ E zbar y : EReal) - v zbar ≤ (r : EReal) := by
    rw [← hvr]; exact sub_le_fenchelConjugate (innerₗ E) v zbar y
  rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, innerₗ_apply_apply] at hfy
  have hcontra := EReal.coe_le_coe_iff.1 (hfy.trans hv_le)
  have hδR1 : δ * R₁ = |r₀ - (⟪x₀, y⟫ - r)| + 1 + δ := by simp only [R₁]; field_simp [hδ.ne']
  have hinner_diff : ⟪zbar - x₀, y⟫ = ⟪zbar, y⟫ - ⟪x₀, y⟫ := inner_sub_left zbar x₀ y
  linarith [le_abs_self (r₀ - (⟪x₀, y⟫ - r))]

/-- Helper for Wijsman's theorem: when `v⋆ y = r` is finite and `u k →ᵉ v`, the open cone
`S = {(x, t) | t < ⟪x, y⟫ - δ ‖x‖ - (r + δ)}` is eventually disjoint from `epi(u k)`. -/
private lemma wijsman_eventually_disjoint_cone {u : ℕ → E → EReal} {v : E → EReal}
    (hu : ∀ k, IsProperClosedConvex (u k)) (hv : IsProperClosedConvex v) (hepi : EpiTendsto u v)
    {y : E} {r δ : ℝ} (hvr : fenchelConjugate (innerₗ E) v y = (r : EReal)) (hδ : 0 < δ) :
    ∀ᶠ k in atTop,
      Disjoint {p : E × ℝ | p.2 < ⟪p.1, y⟫ - δ * ‖p.1‖ - (r + δ)} {p : E × ℝ | u k p.1 ≤ p.2} := by
  let S : Set (E × ℝ) := {p : E × ℝ | p.2 < ⟪p.1, y⟫ - δ * ‖p.1‖ - (r + δ)}
  by_contra hnot; rw [Filter.not_eventually] at hnot
  have hex_k : ∀ n : ℕ, ∃ k ≥ n, ∃ p : E × ℝ, p ∈ S ∧ u k p.1 ≤ p.2 := fun n ↦ by
    obtain ⟨k, hkn, hk⟩ := frequently_atTop.1 hnot n
    obtain ⟨p, hpS, hpE⟩ := Set.not_disjoint_iff.1 hk
    exact ⟨k, hkn, p, hpS, hpE⟩
  have hstep_k : ∀ m : ℕ, ∃ k > m, ∃ p : E × ℝ, p ∈ S ∧ u k p.1 ≤ p.2 := fun m ↦ by
    obtain ⟨k, hkm, hrest⟩ := hex_k (m + 1); exact ⟨k, by omega, hrest⟩
  let kseq : ℕ → ℕ := Nat.rec (hex_k 0).choose fun _ prev ↦ (hstep_k prev).choose
  have hk_mono : StrictMono kseq :=
    strictMono_nat_of_lt_succ fun j ↦ (hstep_k (kseq j)).choose_spec.1
  have hp_ex : ∀ j, ∃ p : E × ℝ, p ∈ S ∧ u (kseq j) p.1 ≤ p.2 := fun j ↦ by
    cases j with
    | zero => exact (hex_k 0).choose_spec.2
    | succ j => exact (hstep_k (kseq j)).choose_spec.2
  choose pseq hpS hpE using hp_ex
  by_cases hbdd : ∃ B : ℝ, ∀ j, ‖(pseq j).1‖ ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    obtain ⟨xbar, -, φ, hφ_mono, hx_lim⟩ := (isCompact_closedBall (0 : E) B).tendsto_subseq
      (fun j ↦ mem_closedBall_zero_iff.2 (hB j))
    have hkφ : ∀ j, j ≤ kseq (φ j) := fun j ↦ (hφ_mono.id_le j).trans (hk_mono.id_le (φ j))
    obtain ⟨ψ, wseq, hψ_mono, hkψ_mono, hw_lim, hw_eq⟩ := exists_seq_tendsto_of_subseq hkφ hx_lim
    have hrhs_lim : Tendsto (fun j ↦ ⟪(pseq (φ (ψ j))).1, y⟫ - δ * ‖(pseq (φ (ψ j))).1‖ - (r + δ))
        atTop (𝓝 (⟪xbar, y⟫ - δ * ‖xbar‖ - (r + δ))) :=
      (((hx_lim.comp hψ_mono.tendsto_atTop).inner tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (hx_lim.comp hψ_mono.tendsto_atTop).norm)).sub tendsto_const_nhds
    set L : ℝ := ⟪xbar, y⟫ - δ * ‖xbar‖ - (r + δ)
    have hfreq : ∃ᶠ k in atTop, u k (wseq k) ≤ ((L + δ / 2 : ℝ) : EReal) :=
      frequently_atTop.2 fun a ↦ by
        obtain ⟨j, hja, hjL⟩ := ((hkψ_mono.tendsto_atTop.eventually (eventually_ge_atTop a)).and
          (hrhs_lim.eventually (gt_mem_nhds (by linarith : L < L + δ / 2)))).exists
        refine ⟨kseq (φ (ψ j)), hja, ?_⟩
        rw [hw_eq j]
        exact (hpE (φ (ψ j))).trans (EReal.coe_le_coe_iff.2 ((hpS (φ (ψ j))).trans hjL).le)
    have hv_le : v xbar ≤ ((L + δ / 2 : ℝ) : EReal) :=
      (hepi.le_liminf hw_lim).trans (liminf_le_of_frequently_le hfreq)
    have hfy : (innerₗ E xbar y : EReal) - v xbar ≤ (r : EReal) := by
      rw [← hvr]; exact sub_le_fenchelConjugate (innerₗ E) v xbar y
    rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, innerₗ_apply_apply] at hfy
    have hcontra := EReal.coe_le_coe_iff.1 (hfy.trans hv_le)
    have hnn : 0 ≤ δ * ‖xbar‖ := by positivity
    linarith
  · push Not at hbdd
    exact wijsman_unbounded_false hu hv hepi hvr hδ hk_mono hpS hpE hbdd

/-- Separation extraction for Wijsman's theorem: if `S = {(x, t) | t < ⟪x, y⟫ - δ ‖x‖ - (r + δ)}`
is disjoint from `epi(f)` for a proper closed convex `f`, then there exists `y'` with
`‖y' - y‖ ≤ δ` and `f⋆ y' ≤ r + δ`. -/
private lemma wijsman_separate_cone {f : E → EReal} (hf : IsProperClosedConvex f)
    {y : E} {r δ : ℝ} (hδ : 0 < δ)
    (hdisj : Disjoint {p : E × ℝ | p.2 < ⟪p.1, y⟫ - δ * ‖p.1‖ - (r + δ)}
      {p : E × ℝ | f p.1 ≤ p.2}) :
    ∃ y' : E, ‖y' - y‖ ≤ δ ∧ fenchelConjugate (innerₗ E) f y' ≤ ((r + δ : ℝ) : EReal) := by
  let S : Set (E × ℝ) := {p : E × ℝ | p.2 < ⟪p.1, y⟫ - δ * ‖p.1‖ - (r + δ)}
  obtain ⟨hS_open, hS_conv⟩ := isOpen_and_convex_wijsmanCone y r hδ
  obtain ⟨φ, c, hφS, hφE⟩ := geometric_hahn_banach_open hS_conv hS_open hf.convex_epigraph hdisj
  let ℓ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set a : ℝ := φ (0, 1)
  have hφ_split : ∀ (x : E) (t : ℝ), φ (x, t) = ℓ x + t * a := fun x t ↦ by
    have hxt : ((x, t) : E × ℝ) = (x, 0) + t • ((0 : E), (1 : ℝ)) := by simp
    rw [hxt, map_add, map_smul, smul_eq_mul]; rfl
  have ha_pos : 0 < a := by
    have ha_nn : 0 ≤ a := by
      by_contra ha_neg; push Not at ha_neg
      set t : ℝ := min (-(r + δ) - 1) ((c + 1) / a)
      have htS : ((0 : E), t) ∈ S := by
        simp only [S, mem_ofPred_eq, inner_zero_left, norm_zero, mul_zero, sub_zero]
        linarith [min_le_left (-(r + δ) - 1) ((c + 1) / a)]
      have hlt := hφS ((0 : E), t) htS
      rw [hφ_split, map_zero, zero_add] at hlt
      have hta : c + 1 ≤ t * a := by
        have h2 := mul_le_mul_of_nonpos_right (min_le_right (-(r + δ) - 1) ((c + 1) / a)) ha_neg.le
        rwa [div_mul_cancel₀ _ ha_neg.ne] at h2
      linarith
    rcases ha_nn.eq_or_lt with ha0 | ha_pos
    · have hℓ_lt : ∀ x : E, ℓ x < c := fun x ↦ by
        have hxS : (x, ⟪x, y⟫ - δ * ‖x‖ - (r + δ) - 1) ∈ S := by
          simp only [S, mem_ofPred_eq]; linarith
        have hlt := hφS _ hxS; rwa [hφ_split, ← ha0, mul_zero, add_zero] at hlt
      have hℓ0 : ℓ = 0 := by
        ext x; by_contra hne
        have hne' : ℓ x ≠ 0 := hne
        have hlt := hℓ_lt (((|c| + 1) / (ℓ x)) • x)
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne'] at hlt
        linarith [le_abs_self c]
      obtain ⟨x₁, hx₁⟩ := hf.exists_ne_top
      have hE := hφE (x₁, (f x₁).toReal) (EReal.le_coe_toReal hx₁)
      rw [hφ_split, hℓ0, zero_apply, ← ha0, mul_zero, add_zero] at hE
      have h0 := hℓ_lt 0; rw [hℓ0, zero_apply] at h0; linarith
    · exact ha_pos
  set y' : E := (InnerProductSpace.toDual ℝ E).symm ((-a⁻¹) • ℓ)
  have hy'_inner : ∀ x : E, ⟪x, y'⟫ = -a⁻¹ * ℓ x := fun x ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; simp [smul_eq_mul]
  have hS_bound : ∀ x : E, ⟪x, y - y'⟫ - δ * ‖x‖ ≤ c / a + (r + δ) := fun x ↦ by
    have hle_c : ℓ x + (⟪x, y⟫ - δ * ‖x‖ - (r + δ)) * a ≤ c :=
      le_of_forall_pos_le_add fun ε hε ↦ by
        have hlt := hφS (x, ⟪x, y⟫ - δ * ‖x‖ - (r + δ) - ε / a)
          (by simp only [mem_ofPred_eq]; linarith [div_pos hε ha_pos])
        rw [hφ_split] at hlt
        have hmul : (ε / a) * a = ε := div_mul_cancel₀ ε ha_pos.ne'
        linarith
    rw [inner_sub_right, hy'_inner]
    have hdiv : ℓ x / a + (⟪x, y⟫ - δ * ‖x‖ - (r + δ)) ≤ c / a :=
      le_of_mul_le_mul_left (by
        have h1 : a * (ℓ x / a + (⟪x, y⟫ - δ * ‖x‖ - (r + δ))) =
            ℓ x + (⟪x, y⟫ - δ * ‖x‖ - (r + δ)) * a := by field_simp [ha_pos.ne']
        have h2 : a * (c / a) = c := mul_div_cancel₀ c ha_pos.ne'
        linarith) ha_pos
    have hneg : -a⁻¹ * ℓ x = -(ℓ x / a) := by ring
    linarith
  have hnorm_le : ‖y' - y‖ ≤ δ := by
    rw [norm_sub_rev]; by_contra hgt; push Not at hgt
    have hpos : 0 < ‖y - y'‖ := lt_trans hδ hgt
    set t : ℝ := (|c / a + (r + δ)| + 1) / (‖y - y'‖ * (‖y - y'‖ - δ))
    have ht_pos : 0 < t := div_pos (by positivity) (mul_pos hpos (sub_pos.2 hgt))
    have hb := hS_bound (t • (y - y'))
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hb
    have hcalc : t * ‖y - y'‖ ^ 2 - δ * (t * ‖y - y'‖) = |c / a + (r + δ)| + 1 := by
      rw [show t * ‖y - y'‖ ^ 2 - δ * (t * ‖y - y'‖) = t * (‖y - y'‖ * (‖y - y'‖ - δ)) by ring]
      exact div_mul_cancel₀ _ (mul_pos hpos (sub_pos.2 hgt)).ne'
    linarith [le_abs_self (c / a + (r + δ))]
  have hca : -c / a ≤ r + δ := by
    have h0 := hS_bound 0
    simp only [inner_zero_left, norm_zero, mul_zero, sub_zero] at h0; rw [neg_div]; linarith
  refine ⟨y', hnorm_le, fenchelConjugate_le (innerₗ E) fun x ↦ ?_⟩
  rcases eq_or_ne (f x) ⊤ with htop | hne_top
  · rw [htop, EReal.sub_top]; exact bot_le
  have hE := hφE (x, (f x).toReal) (EReal.le_coe_toReal hne_top); rw [hφ_split] at hE
  rw [← EReal.coe_toReal hne_top (hf.ne_bot x), innerₗ_apply_apply, ← EReal.coe_sub,
    EReal.coe_le_coe_iff, hy'_inner]
  have h1 : -a⁻¹ * ℓ x - (f x).toReal ≤ -c / a :=
    le_of_mul_le_mul_left (by
      have h2 : a * (-a⁻¹ * ℓ x - (f x).toReal) = -(ℓ x + (f x).toReal * a) := by
        field_simp [ha_pos.ne']; ring
      have h3 : a * (-c / a) = -c := by field_simp [ha_pos.ne']
      linarith) ha_pos
  linarith

/-- One direction of Wijsman's theorem: epi-convergence of proper closed convex functions implies
epi-convergence of their Legendre–Fenchel conjugates. -/
private lemma epiTendsto_fenchelConjugate_of_epiTendsto {u : ℕ → E → EReal} {v : E → EReal}
    (hu : ∀ k, IsProperClosedConvex (u k)) (hv : IsProperClosedConvex v) (hepi : EpiTendsto u v) :
    EpiTendsto (fun k ↦ fenchelConjugate (innerₗ E) (u k)) (fenchelConjugate (innerₗ E) v) := by
  classical
  refine ⟨wijsman_liminf hepi, fun y ↦ ?_⟩
  rcases eq_or_ne (fenchelConjugate (innerₗ E) v y) ⊤ with hvtop | hvne_top
  · refine ⟨fun _ ↦ y, tendsto_const_nhds, ?_⟩
    refine tendsto_of_le_liminf_of_limsup_le
      (wijsman_liminf hepi y (fun _ ↦ y) tendsto_const_nhds) ?_
    rw [hvtop]; exact le_top
  set r : ℝ := (fenchelConjugate (innerₗ E) v y).toReal
  have hvr : fenchelConjugate (innerₗ E) v y = (r : EReal) :=
    (EReal.coe_toReal hvne_top (hv.fenchelConjugate.ne_bot y)).symm
  have hN_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∃ yk : E, ‖yk - y‖ ≤ 1 / ((m : ℝ) + 1) ∧
      fenchelConjugate (innerₗ E) (u k) yk ≤ ((r + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := fun m ↦ by
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    refine eventually_atTop.1 ((wijsman_eventually_disjoint_cone hu hv hepi hvr hδ).mono
      fun k hk ↦ wijsman_separate_cone (hu k) hδ hk)
  choose N hN using hN_ex
  let N' : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  have hN'_mono : StrictMono N' := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le : ∀ m, N m ≤ N' m := fun m ↦ by cases m <;> simp [N']
  let mOf : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun m acc ↦ if N' (m + 1) ≤ k then m + 1 else acc) k
  have hmOf_le : ∀ k, N' 0 ≤ k → N' (mOf k) ≤ k := fun k hk ↦ by
    suffices h : ∀ j, N' (Nat.rec 0 (fun m acc ↦ if N' (m + 1) ≤ k then m + 1 else acc) j) ≤ k
      from h k
    intro j; induction j with
    | zero => exact hk
    | succ m ih => dsimp only; split_ifs with h; exacts [h, ih]
  have hmOf_ge : ∀ m k, N' m ≤ k → m ≤ mOf k := fun m k hmk ↦ by
    suffices h : ∀ j, m ≤ j →
        m ≤ Nat.rec 0 (fun i acc ↦ if N' (i + 1) ≤ k then i + 1 else acc) j from
      h k ((hN'_mono.id_le m).trans hmk)
    intro j hmj; induction j with
    | zero => omega
    | succ i ih =>
      dsimp only; split_ifs with h
      · omega
      · exact ih (by
          rcases Nat.eq_or_lt_of_le hmj with rfl | hlt
          · exact absurd hmk h
          · omega)
  let yseq : ℕ → E := fun k ↦
    @dite E (N' 0 ≤ k) (Nat.decLe (N' 0) k)
      (fun h ↦ (hN (mOf k) k ((hN_le (mOf k)).trans (hmOf_le k h))).choose) (fun _ ↦ y)
  have hy_spec : ∀ k, N' 0 ≤ k → ‖yseq k - y‖ ≤ 1 / (Nat.cast (R := ℝ) (mOf k) + 1) ∧
      fenchelConjugate (innerₗ E) (u k) (yseq k) ≤
        ((r + 1 / (Nat.cast (R := ℝ) (mOf k) + 1) : ℝ) : EReal) :=
    fun k hk ↦ by
      rw [show yseq k = (hN (mOf k) k ((hN_le (mOf k)).trans (hmOf_le k hk))).choose from
        dite_eq_left hk]
      exact (hN (mOf k) k ((hN_le (mOf k)).trans (hmOf_le k hk))).choose_spec
  have hinv_m_lim : Tendsto (fun k ↦ (1 : ℝ) / (Nat.cast (R := ℝ) (mOf k) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_atTop_atTop.2 fun m ↦ ⟨N' m, fun k hk ↦ hmOf_ge m k hk⟩)
  have hy_lim : Tendsto yseq atTop (𝓝 y) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv_m_lim)
    filter_upwards [eventually_ge_atTop (N' 0)] with k hk
    exact (hy_spec k hk).1
  refine ⟨yseq, hy_lim, tendsto_of_le_liminf_of_limsup_le (wijsman_liminf hepi y yseq hy_lim) ?_⟩
  rw [hvr, limsup_le_iff]
  intro b hb
  induction b with
  | bot => exact absurd hb not_lt_bot
  | coe c =>
    have hr_lt : r < c := EReal.coe_lt_coe_iff.1 hb
    filter_upwards [(eventually_ge_atTop (N' 0)).and
      (hinv_m_lim.eventually (gt_mem_nhds (sub_pos.2 hr_lt)))] with k ⟨hk0, hinv⟩
    exact (hy_spec k hk0).2.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  | top =>
    filter_upwards [eventually_ge_atTop (N' 0)] with k hk0
    exact (hy_spec k hk0).2.trans_lt (EReal.coe_lt_top _)

/-- **Wijsman's continuity theorem.** On a finite-dimensional real inner product space `E`, a
sequence of proper closed convex functions `u k : E → EReal` epi-converges to a proper closed
convex function `v : E → EReal` if and only if the sequence of Legendre–Fenchel conjugates `u_k⋆`
epi-converges to `v⋆`. -/
theorem epiTendsto_iff_epiTendsto_fenchelConjugate {u : ℕ → E → EReal} {v : E → EReal}
    (hu : ∀ k, IsProperClosedConvex (u k)) (hv : IsProperClosedConvex v) :
    EpiTendsto u v ↔
      EpiTendsto (fun k ↦ fenchelConjugate (innerₗ E) (u k)) (fenchelConjugate (innerₗ E) v) := by
  refine ⟨epiTendsto_fenchelConjugate_of_epiTendsto hu hv, fun hstar ↦ ?_⟩
  have hbi := epiTendsto_fenchelConjugate_of_epiTendsto (fun k ↦ (hu k).fenchelConjugate)
    hv.fenchelConjugate hstar
  simpa only [fun k ↦ (hu k).fenchelConjugate_fenchelConjugate,
    hv.fenchelConjugate_fenchelConjugate] using hbi

end Wijsman

/-! ### 4. Bounded-domain / Lipschitz and support-function conjugate duality -/

section BoundedDomainLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `u : E → EReal` is proper, closed, and convex on a complete real inner product space, then
its Legendre–Fenchel conjugate never takes the value `⊥`. -/
theorem fenchelConjugate_ne_bot_of_proper [CompleteSpace E] {u : E → EReal}
    (hu : IsProperClosedConvex u) (y : E) :
    fenchelConjugate (innerₗ E) u y ≠ ⊥ :=
  hu.fenchelConjugate.ne_bot y

/-- If `u : E → EReal` is proper, closed, and convex on a complete real inner product space and
its effective domain lies in `closedBall 0 R`, then its Legendre–Fenchel conjugate is everywhere
finite (never `⊤`). -/
theorem fenchelConjugate_ne_top_of_norm_le [CompleteSpace E] {u : E → EReal}
    (hu : IsProperClosedConvex u) {R : ℝ} (hdom : ∀ x, u x ≠ ⊤ → ‖x‖ ≤ R) (y : E) :
    fenchelConjugate (innerₗ E) u y ≠ ⊤ := by
  obtain ⟨y₀, hy₀_top⟩ := hu.fenchelConjugate.exists_ne_top
  set c₀ : ℝ := (fenchelConjugate (innerₗ E) u y₀).toReal
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (c₀ + R * ‖y - y₀‖))
    (fenchelConjugate_le (innerₗ E) fun x ↦ ?_)
  rcases eq_or_ne (u x) ⊤ with htop | hx_top
  · rw [htop, EReal.sub_top]; exact bot_le
  have hfy : ⟪x, y₀⟫ ≤ (u x).toReal + c₀ := by
    simpa only [innerₗ_apply_apply] using
      le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx_top hy₀_top
  have hcs : ⟪x, y - y₀⟫ ≤ R * ‖y - y₀‖ :=
    (real_inner_le_norm x (y - y₀)).trans
      (mul_le_mul_of_nonneg_right (hdom x hx_top) (norm_nonneg _))
  rw [← EReal.coe_toReal hx_top (hu.ne_bot x), innerₗ_apply_apply, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  rw [inner_sub_right] at hcs
  linarith

/-- **Bounded-domain / Lipschitz duality (bounded domain implies Lipschitz conjugate).**
If `u : E → EReal` is proper, closed, and convex on a complete real inner product space and
`∀ x, u x ≠ ⊤ → ‖x‖ ≤ R` (`0 ≤ R`), then `y ↦ (u⋆ y).toReal` is `R.toNNReal`-Lipschitz on `E`. -/
theorem lipschitzWith_fenchelConjugate_of_norm_le [CompleteSpace E] {u : E → EReal}
    (hu : IsProperClosedConvex u) {R : ℝ} (hR : 0 ≤ R) (hdom : ∀ x, u x ≠ ⊤ → ‖x‖ ≤ R) :
    LipschitzWith R.toNNReal (fun y ↦ (fenchelConjugate (innerₗ E) u y).toReal) := by
  have htop := fenchelConjugate_ne_top_of_norm_le hu hdom
  have hbot := fenchelConjugate_ne_bot_of_proper hu
  have hone : ∀ y₁ y₂ : E, (fenchelConjugate (innerₗ E) u y₁).toReal -
      (fenchelConjugate (innerₗ E) u y₂).toReal ≤ R * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have hle : fenchelConjugate (innerₗ E) u y₁ ≤
        (((fenchelConjugate (innerₗ E) u y₂).toReal + R * ‖y₁ - y₂‖ : ℝ) : EReal) :=
      fenchelConjugate_le (innerₗ E) fun x ↦ by
        rcases eq_or_ne (u x) ⊤ with hx_top | hx_top
        · rw [hx_top, EReal.sub_top]; exact bot_le
        have hfy : ⟪x, y₂⟫ ≤ (u x).toReal + (fenchelConjugate (innerₗ E) u y₂).toReal := by
          simpa only [innerₗ_apply_apply] using
            le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx_top (htop y₂)
        have hcs : ⟪x, y₁ - y₂⟫ ≤ R * ‖y₁ - y₂‖ :=
          (real_inner_le_norm x (y₁ - y₂)).trans
            (mul_le_mul_of_nonneg_right (hdom x hx_top) (norm_nonneg _))
        rw [← EReal.coe_toReal hx_top (hu.ne_bot x), innerₗ_apply_apply, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        rw [inner_sub_right] at hcs; linarith
    rw [← EReal.coe_toReal (htop y₁) (hbot y₁), EReal.coe_le_coe_iff] at hle; linarith
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal R hR, Real.dist_eq, dist_eq_norm, abs_le]
  have hrev := hone y₂ y₁; rw [norm_sub_rev] at hrev
  exact ⟨by linarith, hone y₁ y₂⟩

/-- **Bounded-domain / Lipschitz duality (Lipschitz function implies bounded conjugate domain).**
If `v : E → ℝ` is convex and `L`-Lipschitz on a real inner product space `E`, then every point `x`
in the effective domain of `(v · : EReal)⋆` satisfies `‖x‖ ≤ L`. -/
theorem norm_le_of_fenchelConjugate_ne_top {v : E → ℝ} {L : ℝ≥0}
    (hv : ConvexOn ℝ univ v) (hlip : LipschitzWith L v) {x : E}
    (hx : fenchelConjugate (innerₗ E) (fun y ↦ (v y : EReal)) x ≠ ⊤) : ‖x‖ ≤ L := by
  have _ := hv
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set M : ℝ := (fenchelConjugate (innerₗ E) (fun y ↦ (v y : EReal)) x).toReal
  by_contra hgt; push Not at hgt
  set t : ℝ := (|M + v 0| + 1) / (‖x‖ * (‖x‖ - L))
  have ht_pos : 0 < t := div_pos (by positivity) (mul_pos hx_pos (sub_pos.2 hgt))
  have hfy : ⟪t • x, x⟫ ≤ v (t • x) + M := by
    simpa only [innerₗ_apply_apply, EReal.toReal_coe] using
      le_toReal_add_toReal_fenchelConjugate (innerₗ E) (f := fun y ↦ (v y : EReal))
        (x := t • x) (EReal.coe_ne_top _) hx
  have hlip_t : v (t • x) - v 0 ≤ L * (t * ‖x‖) := by
    have hd := hlip.dist_le_mul (t • x) 0
    rw [Real.dist_eq, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hd
    linarith [(abs_le.1 hd).2]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hfy
  have hcalc : t * ‖x‖ ^ 2 - (L : ℝ) * (t * ‖x‖) = |M + v 0| + 1 := by
    rw [show t * ‖x‖ ^ 2 - (L : ℝ) * (t * ‖x‖) = t * (‖x‖ * (‖x‖ - L)) by ring]
    exact div_mul_cancel₀ _ (mul_pos hx_pos (sub_pos.2 hgt)).ne'
  linarith [le_abs_self (M + v 0)]

end BoundedDomainLipschitz

/-! ### 5. Support-function representation of compact-domain convex functions -/

section SupportFuncNegOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The downward-tilted support function `h_K(y, -1) = sup_{(x, t) ∈ K} (⟪y, x⟫ - t)` of a convex
body `K : ConvexBody (E × ℝ)`. -/
def supportFuncNegOne (K : ConvexBody (E × ℝ)) (y : E) : ℝ :=
  sSup ((fun p : E × ℝ ↦ ⟪y, p.1⟫ - p.2) '' (K : Set (E × ℝ)))

/-- Definitional unfolding of `supportFuncNegOne`. -/
theorem supportFuncNegOne_def (K : ConvexBody (E × ℝ)) (y : E) :
    supportFuncNegOne K y = sSup ((fun p : E × ℝ ↦ ⟪y, p.1⟫ - p.2) '' (K : Set (E × ℝ))) := (rfl)

private lemma sub_le_supportFuncNegOne (K : ConvexBody (E × ℝ)) (y : E) {p : E × ℝ} (hp : p ∈ K) :
    ⟪y, p.1⟫ - p.2 ≤ supportFuncNegOne K y :=
  le_csSup (K.isCompact.image ((continuous_const.inner continuous_fst).sub continuous_snd)).bddAbove
    ⟨p, hp, rfl⟩

private lemma supportFuncNegOne_le_iff (K : ConvexBody (E × ℝ)) (y : E) {c : ℝ} :
    supportFuncNegOne K y ≤ c ↔ ∀ p ∈ (K : Set (E × ℝ)), ⟪y, p.1⟫ - p.2 ≤ c :=
  ⟨fun hc _ hp ↦ (sub_le_supportFuncNegOne K y hp).trans hc,
   fun hc ↦ csSup_le (K.nonempty.image _) fun _ ⟨_, hp, h⟩ ↦ h ▸ hc _ hp⟩

/-- The downward-tilted support function `supportFuncNegOne K` is convex on `E`. -/
theorem convexOn_supportFuncNegOne (K : ConvexBody (E × ℝ)) :
    ConvexOn ℝ univ (supportFuncNegOne K) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ (supportFuncNegOne_le_iff K _).2 fun p hp ↦ ?_⟩
  have h1 := sub_le_supportFuncNegOne K y₁ hp
  have h2 := sub_le_supportFuncNegOne K y₂ hp
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [smul_eq_mul]
  have hp2 : a * p.2 + b * p.2 = p.2 := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- The downward-tilted support function `supportFuncNegOne K` is globally Lipschitz on `E`, with
Lipschitz constant `R.toNNReal` for any `R ≥ 0` bounding `‖p.1‖` on `K`. -/
theorem lipschitzWith_supportFuncNegOne (K : ConvexBody (E × ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hK : ∀ p ∈ (K : Set (E × ℝ)), ‖p.1‖ ≤ R) :
    LipschitzWith R.toNNReal (supportFuncNegOne K) := by
  have hone : ∀ y₁ y₂ : E, supportFuncNegOne K y₁ - supportFuncNegOne K y₂ ≤ R * ‖y₁ - y₂‖ :=
    fun y₁ y₂ ↦ by
      rw [sub_le_iff_le_add', supportFuncNegOne_le_iff]
      intro p hp
      have h2 := sub_le_supportFuncNegOne K y₂ hp
      have hcs : ⟪y₁ - y₂, p.1⟫ ≤ R * ‖y₁ - y₂‖ :=
        (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hK p hp) (norm_nonneg _)).trans_eq (mul_comm _ _))
      rw [inner_sub_left] at hcs; linarith
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal R hR, Real.dist_eq, dist_eq_norm, abs_le]
  have hrev := hone y₂ y₁; rw [norm_sub_rev] at hrev
  exact ⟨by linarith, hone y₁ y₂⟩

/-- **Forward support-function representation.** If `u : E → EReal` is proper, closed, and convex
with compact effective domain and `toReal ∘ u` is bounded above on `{x | u x ≠ ⊤}`, then there
exists a convex body `K : ConvexBody (E × ℝ)` (namely the truncated epigraph of `u`) such that
`u⋆ y = (supportFuncNegOne K y : EReal)` for every `y : E`. -/
theorem exists_convexBody_fenchelConjugate_eq_supportFuncNegOne [CompleteSpace E] {u : E → EReal}
    (hu : IsProperClosedConvex u) (hdom_cpt : IsCompact {x | u x ≠ ⊤})
    (hbdd : BddAbove ((fun x ↦ (u x).toReal) '' {x | u x ≠ ⊤})) :
    ∃ K : ConvexBody (E × ℝ), ∀ y : E,
      fenchelConjugate (innerₗ E) u y = (supportFuncNegOne K y : EReal) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_le : ∀ x, u x ≠ ⊤ → (u x).toReal ≤ M := fun x hx ↦ hM ⟨x, hx, rfl⟩
  obtain ⟨y₀, hy₀_top⟩ := hu.fenchelConjugate.exists_ne_top
  obtain ⟨R, hR⟩ := hdom_cpt.isBounded.subset_closedBall (0 : E)
  set m : ℝ := -(max R 0 * ‖y₀‖ + |(fenchelConjugate (innerₗ E) u y₀).toReal|)
  have hm_le : ∀ x, u x ≠ ⊤ → m ≤ (u x).toReal := fun x hx ↦ by
    have hfy : ⟪x, y₀⟫ ≤ (u x).toReal + (fenchelConjugate (innerₗ E) u y₀).toReal := by
      simpa only [innerₗ_apply_apply] using
        le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx hy₀_top
    have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 0)
    have hcs : -⟪x, y₀⟫ ≤ max R 0 * ‖y₀‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-x) y₀).trans (by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_right hxR (norm_nonneg y₀))
    simp only [m]; linarith [le_abs_self (fenchelConjugate (innerₗ E) u y₀).toReal]
  set S : Set (E × ℝ) := {p : E × ℝ | u p.1 ≤ p.2 ∧ p.2 ≤ M}
  have hS_conv : Convex ℝ S :=
    hu.convex_epigraph.inter (convex_halfSpace_le (LinearMap.snd ℝ E ℝ).isLinear M)
  have hS_closed : IsClosed S :=
    (hu.lowerSemicontinuous.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))).inter
      (isClosed_le continuous_snd continuous_const)
  have hS_sub : S ⊆ {x | u x ≠ ⊤} ×ˢ Icc m M := fun p ⟨hp1, hp2⟩ ↦ by
    have htop : u p.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp1
    have hle : (u p.1).toReal ≤ p.2 := by
      rwa [← EReal.coe_toReal htop (hu.ne_bot p.1), EReal.coe_le_coe_iff] at hp1
    exact ⟨htop, (hm_le p.1 htop).trans hle, hp2⟩
  obtain ⟨x₀, hx₀⟩ := hu.exists_ne_top
  let K : ConvexBody (E × ℝ) :=
    ⟨S, hS_conv, (hdom_cpt.prod isCompact_Icc).of_isClosed_subset hS_closed hS_sub,
     ⟨(x₀, (u x₀).toReal), EReal.le_coe_toReal hx₀, hM_le x₀ hx₀⟩⟩
  refine ⟨K, fun y ↦ le_antisymm ?_ ?_⟩
  · refine fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rcases eq_or_ne (u x) ⊤ with htop | hx_top
    · rw [htop, EReal.sub_top]; exact bot_le
    rw [← EReal.coe_toReal hx_top (hu.ne_bot x), innerₗ_apply_apply, ← EReal.coe_sub,
      EReal.coe_le_coe_iff, real_inner_comm]
    exact sub_le_supportFuncNegOne K y (p := (x, (u x).toReal))
      ⟨EReal.le_coe_toReal hx_top, hM_le x hx_top⟩
  · have htop : fenchelConjugate (innerₗ E) u y ≠ ⊤ :=
      fenchelConjugate_ne_top_of_norm_le hu
        (fun x hx ↦ (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 0)) y
    rw [← EReal.coe_toReal htop (hu.fenchelConjugate.ne_bot y), EReal.coe_le_coe_iff,
      supportFuncNegOne_le_iff]
    rintro p ⟨hp1, _⟩
    have hx_top : u p.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp1
    have hle : (u p.1).toReal ≤ p.2 := by
      rwa [← EReal.coe_toReal hx_top (hu.ne_bot p.1), EReal.coe_le_coe_iff] at hp1
    have hfy : ⟪p.1, y⟫ ≤ (u p.1).toReal + (fenchelConjugate (innerₗ E) u y).toReal := by
      simpa only [innerₗ_apply_apply] using
        le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx_top htop
    rw [real_inner_comm]; linarith

/-- The Legendre–Fenchel conjugate of `y ↦ (supportFuncNegOne K y : EReal)` is proper, closed,
and convex. -/
theorem isProperClosedConvex_fenchelConjugate_supportFuncNegOne [CompleteSpace E]
    (K : ConvexBody (E × ℝ)) :
    IsProperClosedConvex
      (fenchelConjugate (innerₗ E) (fun y ↦ (supportFuncNegOne K y : EReal))) := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E × ℝ)
  have hK_norm : ∀ p ∈ (K : Set (E × ℝ)), ‖p.1‖ ≤ max R 0 := fun p hp ↦
    (norm_fst_le p).trans ((mem_closedBall_zero_iff.1 (hR hp)).trans (le_max_left R 0))
  have hconv : Convex ℝ {p : E × ℝ | (supportFuncNegOne K p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ite_true] using
      convexOn_iff_convex_epigraph_ite.1 (convexOn_supportFuncNegOne K)
  have hlsc : LowerSemicontinuous (fun y ↦ (supportFuncNegOne K y : EReal)) :=
    (continuous_coe_real_ereal.comp
      (lipschitzWith_supportFuncNegOne K (le_max_right R 0) hK_norm).continuous).lowerSemicontinuous
  have hprop : IsProperClosedConvex (fun y ↦ (supportFuncNegOne K y : EReal)) :=
    ⟨hconv, hlsc, fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  exact hprop.fenchelConjugate

/-- **Effective domain of the conjugate of `supportFuncNegOne K`.**
For any convex body `K : ConvexBody (E × ℝ)` on a real Hilbert space, the effective domain of
`(supportFuncNegOne K · : EReal)⋆` equals `Prod.fst '' (K : Set (E × ℝ))` (hence is compact). -/
theorem dom_fenchelConjugate_supportFuncNegOne [CompleteSpace E] (K : ConvexBody (E × ℝ)) :
    {x : E | fenchelConjugate (innerₗ E) (fun y ↦ (supportFuncNegOne K y : EReal)) x ≠ ⊤} =
      Prod.fst '' (K : Set (E × ℝ)) := by
  ext x; simp only [mem_ofPred_eq, mem_image]
  constructor
  · intro hx_top; by_contra hx_not
    obtain ⟨ℓ, c, hℓK, hℓx⟩ := geometric_hahn_banach_closed_point
      (K.convex.linear_image (LinearMap.fst ℝ E ℝ))
      (K.isCompact.image continuous_fst).isClosed hx_not
    set w : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hw : ∀ z, ⟪w, z⟫ = ℓ z := fun _ ↦ InnerProductSpace.toDual_symm_apply
    obtain ⟨M, hM⟩ := (K.isCompact.image continuous_snd.neg).bddAbove
    set U : ℝ := (fenchelConjugate (innerₗ E) (fun y ↦ (supportFuncNegOne K y : EReal)) x).toReal
    have hgap : 0 < ℓ x - c := sub_pos.2 hℓx
    set t : ℝ := (|U + M| + 1) / (ℓ x - c)
    have ht_pos : 0 < t := div_pos (by positivity) hgap
    have hsup_le : supportFuncNegOne K (t • w) ≤ t * c + M :=
      (supportFuncNegOne_le_iff K _).2 fun p hp ↦ by
        rw [real_inner_smul_left, hw p.1]
        have hp1 : ℓ p.1 < c := hℓK p.1 ⟨p, hp, rfl⟩
        have hp2 : -p.2 ≤ M := hM ⟨p, hp, rfl⟩
        nlinarith
    have hfy : ⟪t • w, x⟫ ≤ supportFuncNegOne K (t • w) + U := by
      simpa only [innerₗ_apply_apply, EReal.toReal_coe] using
        le_toReal_add_toReal_fenchelConjugate (innerₗ E)
          (f := fun y ↦ (supportFuncNegOne K y : EReal)) (x := t • w) (EReal.coe_ne_top _) hx_top
    rw [real_inner_smul_left, hw x] at hfy
    have hcalc : t * (ℓ x - c) = |U + M| + 1 := div_mul_cancel₀ _ hgap.ne'
    linarith [le_abs_self (U + M)]
  · rintro ⟨p, hpK, rfl⟩
    refine ne_top_of_le_ne_top (EReal.coe_ne_top p.2) (fenchelConjugate_le (innerₗ E) fun y ↦ ?_)
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [sub_le_supportFuncNegOne K y hpK]

/-- **Upper boundedness of the conjugate of `supportFuncNegOne K` on its effective domain.** -/
theorem bddAbove_toReal_fenchelConjugate_supportFuncNegOne [CompleteSpace E]
    (K : ConvexBody (E × ℝ)) :
    BddAbove ((fun x ↦
      (fenchelConjugate (innerₗ E) (fun y ↦ (supportFuncNegOne K y : EReal)) x).toReal) ''
      {x : E | fenchelConjugate (innerₗ E) (fun y ↦ (supportFuncNegOne K y : EReal)) x ≠ ⊤}) := by
  obtain ⟨M, hM⟩ := (K.isCompact.image continuous_snd).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx_top, rfl⟩
  obtain ⟨p, hpK, rfl⟩ : x ∈ Prod.fst '' (K : Set (E × ℝ)) := by
    rwa [← dom_fenchelConjugate_supportFuncNegOne K]
  have hle : fenchelConjugate (innerₗ E) (fun y ↦ (supportFuncNegOne K y : EReal)) p.1 ≤
      (p.2 : EReal) := fenchelConjugate_le (innerₗ E) fun y ↦ by
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [sub_le_supportFuncNegOne K y hpK]
  have hbot := (isProperClosedConvex_fenchelConjugate_supportFuncNegOne K).ne_bot p.1
  rw [← EReal.coe_toReal hx_top hbot, EReal.coe_le_coe_iff] at hle
  exact hle.trans (hM ⟨p, hpK, rfl⟩)

/-- **Automatic upper boundedness from interior Lipschitz continuity.**
If `u : E → EReal` is proper, closed, and convex with compact effective domain `D = {x | u x ≠ ⊤}`
having nonempty interior, and `toReal ∘ u` is `L`-Lipschitz on `interior D`, then `toReal ∘ u` is
bounded above on all of `D`. -/
theorem bddAbove_toReal_of_isCompact_dom_of_lipschitzOnWith_interior {u : E → EReal}
    (hu : IsProperClosedConvex u) (hdom_cpt : IsCompact {x | u x ≠ ⊤})
    (hint_ne : (interior {x | u x ≠ ⊤}).Nonempty) {L : ℝ≥0}
    (hlip : LipschitzOnWith L (fun x ↦ (u x).toReal) (interior {x | u x ≠ ⊤})) :
    BddAbove ((fun x ↦ (u x).toReal) '' {x | u x ≠ ⊤}) := by
  set D : Set E := {x | u x ≠ ⊤}
  obtain ⟨x₀, hx₀_int⟩ := hint_ne
  obtain ⟨R, hR⟩ := hdom_cpt.isBounded.subset_closedBall x₀
  refine ⟨(u x₀).toReal + (L : ℝ) * max R 0, ?_⟩
  rintro _ ⟨x, hxD, rfl⟩
  have hx_cl : x ∈ closure (interior D) := by
    rw [(convex_setOf_ne_top hu.convex_epigraph).closure_interior_eq_closure_of_nonempty_interior
      ⟨x₀, hx₀_int⟩]
    exact subset_closure hxD
  obtain ⟨zseq, hz_int, hz_lim⟩ := mem_closure_iff_seq_limit.1 hx_cl
  have hbound_n : ∀ n,
      u (zseq n) ≤ (((u x₀).toReal + (L : ℝ) * dist (zseq n) x₀ : ℝ) : EReal) := fun n ↦ by
    rw [← EReal.coe_toReal (interior_subset (hz_int n)) (hu.ne_bot (zseq n)), EReal.coe_le_coe_iff]
    have hd := hlip.dist_le_mul (zseq n) (hz_int n) x₀ hx₀_int
    rw [Real.dist_eq] at hd; linarith [(abs_le.1 hd).2]
  have hux_le : (u x).toReal ≤ (u x₀).toReal + (L : ℝ) * dist x x₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_contra hlt; push Not at hlt
    have hlt_ereal : (((u x₀).toReal + (L : ℝ) * dist x x₀ + ε : ℝ) : EReal) < u x := by
      rw [← EReal.coe_toReal hxD (hu.ne_bot x), EReal.coe_lt_coe_iff]; linarith
    have hev1 := hz_lim.eventually (hu.lowerSemicontinuous.lowerSemicontinuousAt x _ hlt_ereal)
    have hlim_real : Tendsto (fun n ↦ (u x₀).toReal + (L : ℝ) * dist (zseq n) x₀) atTop
        (𝓝 ((u x₀).toReal + (L : ℝ) * dist x x₀)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hz_lim.dist tendsto_const_nhds))
    have hev2 := hlim_real.eventually (gt_mem_nhds (by linarith :
      (u x₀).toReal + (L : ℝ) * dist x x₀ < (u x₀).toReal + (L : ℝ) * dist x x₀ + ε))
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    linarith [EReal.coe_lt_coe_iff.1 (hn1.trans_le (hbound_n n))]
  have hxR : dist x x₀ ≤ max R 0 := (mem_closedBall.1 (hR hxD)).trans (le_max_left R 0)
  nlinarith [NNReal.coe_nonneg L]

end SupportFuncNegOne

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E]

/-- **Positive epi-convergence witness.** On any real normed additive group `E`, the scaled
quadratics `u_k(x) = (1 + 1/(k+1)) * ‖x‖^2 / 2` epi-converge to `‖x‖^2 / 2`. -/
theorem epiTendsto_scaled_half_norm_sq :
    EpiTendsto
      (fun (k : ℕ) (x : E) ↦ (((1 + 1 / ((k : ℝ) + 1)) * ‖x‖ ^ 2 / 2 : ℝ) : EReal))
      (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  refine epiTendsto_of_tendstoLocallyUniformly ?_ (by fun_prop)
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  set R : ℝ := ‖x‖ + 1
  have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) * (R ^ 2 / 2)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.mul (tendsto_const_nhds (x := R ^ 2 / 2))
    rwa [zero_mul] at h
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk z hz
  have hz_norm : ‖z‖ ≤ R := by
    have hzx : ‖z - x‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hz
    have htri := norm_add_le x (z - x); rw [add_sub_cancel] at htri; linarith
  have hdiff : ((1 + 1 / ((k : ℝ) + 1)) * ‖z‖ ^ 2 / 2) - ‖z‖ ^ 2 / 2 =
      (1 / ((k : ℝ) + 1)) * (‖z‖ ^ 2 / 2) := by ring
  rw [Real.dist_eq, abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
  have hsq : ‖z‖ ^ 2 / 2 ≤ R ^ 2 / 2 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2; linarith
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_lt hk

/-- **Indicator-ball collapse witness.** On any real normed additive group `E`, the functions
`u_k(x) = (k + 1) * ‖x‖^2` for `‖x‖ ≤ 1` and `⊤` for `‖x‖ > 1` epi-converge to the indicator
function of `{0}` (`0` at `0` and `⊤` elsewhere). -/
theorem epiTendsto_ball_quadratic_to_indicator_zero :
    EpiTendsto
      (fun (k : ℕ) (x : E) ↦
        if ‖x‖ ≤ 1 then ((((k : ℝ) + 1) * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤)
      (fun x : E ↦ @ite EReal (x = 0) (Classical.propDecidable (x = 0)) 0 ⊤) := by
  classical
  have hliminf_ne : ∀ (x : E) (xseq : ℕ → E), x ≠ 0 → Tendsto xseq atTop (𝓝 x) →
      ⊤ ≤ liminf (fun k : ℕ ↦ if ‖xseq k‖ ≤ 1 then
        ((((k : ℝ) + 1) * ‖xseq k‖ ^ 2 : ℝ) : EReal) else ⊤) atTop := by
    intro x xseq hx0 hx
    rw [le_liminf_iff]
    intro a ha
    have hnorm_ev : ∀ᶠ k in atTop, ‖x‖ / 2 ≤ ‖xseq k‖ :=
      (hx.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hx0)))).mono fun _ hk ↦ hk.le
    induction a with
    | bot =>
      refine Eventually.of_forall fun k ↦ ?_
      split_ifs; exacts [EReal.bot_lt_coe _, bot_lt_top]
    | coe r =>
      have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (‖x‖ / 2) ^ 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (pow_pos (half_pos (norm_pos_iff.2 hx0)) 2)
      filter_upwards [hnorm_ev, hlim.eventually (eventually_gt_atTop r)] with k hnk hbk
      split_ifs
      · rw [EReal.coe_lt_coe_iff]
        have hsq : (‖x‖ / 2) ^ 2 ≤ ‖xseq k‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnk 2
        nlinarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
      · exact EReal.coe_lt_top r
    | top => exact absurd ha (lt_irrefl _)
  refine ⟨fun x xseq hx ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx0 : x = 0
    · subst hx0
      change (if (0 : E) = 0 then (0 : EReal) else ⊤) ≤
        liminf (fun k : ℕ ↦ if ‖xseq k‖ ≤ 1 then ((((k : ℝ) + 1) * ‖xseq k‖ ^ 2 : ℝ) : EReal)
          else ⊤) atTop
      rw [ite_eq_left rfl, le_liminf_iff]
      refine fun a ha ↦ Eventually.of_forall fun k ↦ lt_of_lt_of_le ha ?_
      split_ifs; exacts [EReal.coe_nonneg.2 (by positivity), le_top]
    · change (if x = 0 then (0 : EReal) else ⊤) ≤ _
      rw [ite_eq_right hx0]
      exact hliminf_ne x xseq hx0 hx
  · by_cases hx0 : x = 0
    · subst hx0; exact ⟨fun _ ↦ 0, tendsto_const_nhds, by simp⟩
    · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
      change Tendsto _ atTop (𝓝 (if x = 0 then (0 : EReal) else ⊤))
      rw [ite_eq_right hx0]
      exact tendsto_of_le_liminf_of_limsup_le
        (hliminf_ne x (fun _ ↦ x) hx0 tendsto_const_nhds) le_top

end Witnesses

end Convex

end
