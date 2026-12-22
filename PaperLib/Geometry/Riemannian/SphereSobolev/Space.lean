/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization

/-!
# Manifold Sobolev Space `W^{1,p}(M)` on Compact Boundaryless Riemannian Manifolds

This module develops the reusable Sobolev space `W^{1,p}(M)` (`1 < p`) API built on
`TauCeti.Manifold.HasWeakMGradientLp I p u g` for compact `C^1` Riemannian manifolds `M` (in
particular compact smooth boundaryless manifolds modeled on `𝓡 n` such as the round sphere
`Metric.sphere (0 : E) 1`):

1. **Vector-space closure and graph closedness**: global Borel orthonormal frame trivialization,
   closure of `HasWeakMGradientLp I p` under zero, negation, a.e. congruence, addition,
   subtraction, finite sums, and `L^p × L^p` limits (`hasWeakMGradientLp_of_tendsto`).
2. **Product rule, chart pullback, and a.e. uniqueness**: Leibniz rule with `C^1` multipliers
   (`HasWeakMGradientLp.mul_contMDiff`), coordinate gradient representation `chartGradientRep`,
   pullback to Euclidean `TauCeti.W1p` on compactly contained chart domains
   (`HasWeakMGradientLp.exists_w1p_pullback`), and a.e. uniqueness of weak gradients
   (`HasWeakMGradientLp.ae_eq_gradient`).
3. **Lattice truncation and Stampacchia lemma**: vanishing of weak gradients a.e. on zero level
   sets (`HasWeakMGradientLp.ae_eq_zero_of_eq_zero`), closure under positive part, negative part,
   and absolute value (`HasWeakMGradientLp.posPart`, `HasWeakMGradientLp.negPart`,
   `HasWeakMGradientLp.abs`), and exact a.e. norm and energy splitting.

## Main declarations

* `TauCeti.Manifold.hasWeakMGradientLp_zero`, `TauCeti.Manifold.hasWeakMGradientLp_neg`,
  `TauCeti.Manifold.hasWeakMGradientLp_congr_ae`, `TauCeti.Manifold.hasWeakMGradientLp_add`,
  `TauCeti.Manifold.hasWeakMGradientLp_sub`, `TauCeti.Manifold.hasWeakMGradientLp_sum`,
  `TauCeti.Manifold.hasWeakMGradientLp_of_tendsto`
* `TauCeti.Manifold.HasWeakMGradientLp.mul_contMDiff`, `TauCeti.Manifold.chartGradientRep`,
  `TauCeti.Manifold.HasWeakMGradientLp.exists_w1p_pullback`,
  `TauCeti.Manifold.HasWeakMGradientLp.ae_eq_gradient`
* `TauCeti.Manifold.HasWeakMGradientLp.ae_eq_zero_of_eq_zero`,
  `TauCeti.Manifold.HasWeakMGradientLp.posPart`, `TauCeti.Manifold.HasWeakMGradientLp.negPart`,
  `TauCeti.Manifold.HasWeakMGradientLp.abs`,
  `TauCeti.Manifold.HasWeakMGradientLp.ae_norm_abs_gradient_eq`,
  `TauCeti.Manifold.HasWeakMGradientLp.ae_norm_posPart_add_negPart_rpow`
-/

public section

noncomputable section

open Bornology Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

/-! ### Analytic helpers -/

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases max_choice a b with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hm hp.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow (by positivity) (ha.trans (le_max_left a b))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Every sequence of nonnegative integrable functions whose integrals converge to `0` has a
subsequence converging to `0` almost everywhere. -/
lemma exists_subseq_tendsto_ae_zero_of_tendsto_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} (hnn : ∀ k x, 0 ≤ f k x) (hint : ∀ k, Integrable (f k) μ)
    (htend : Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ x ∂μ, Tendsto (fun j ↦ f (ψ j) x) atTop (𝓝 0) := by
  have hex (j : ℕ) : ∃ N : ℕ, ∀ k ≥ N, ∫ x, f k x ∂μ < (1 / 2 : ℝ) ^ j := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((1 / 2 : ℝ) ^ j) (by positivity)
    exact ⟨N, fun k hk ↦ by
      have hNk := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hnn k))] at hNk⟩
  choose N hN using hex
  let ψ : ℕ → ℕ := Nat.rec (N 0) (fun j prev ↦ max (prev + 1) (N (j + 1)))
  have hterm (j : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (f (ψ j) x)) μ :=
    (hint (ψ j)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsum_lt_top : ∫⁻ x, ∑' j, ENNReal.ofReal (f (ψ j) x) ∂μ < ⊤ := by
    rw [lintegral_tsum hterm]
    calc ∑' j, ∫⁻ x, ENNReal.ofReal (f (ψ j) x) ∂μ
        ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := CompleteLattice.summable.tsum_le_tsum
          (fun j ↦ (ofReal_integral_eq_lintegral_ofReal (hint (ψ j))
            (Eventually.of_forall (hnn (ψ j)))).symm ▸ ENNReal.ofReal_le_ofReal (by
              cases j with
              | zero => exact (hN 0 (N 0) le_rfl).le
              | succ j => exact (hN (j + 1) _ (le_max_right _ _)).le)) CompleteLattice.summable
      _ = ∑' j : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ j := by
          congr 1; ext j; exact ENNReal.ofReal_pow (by positivity) j
      _ = (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := by rw [ENNReal.inv_lt_top]; exact tsub_pos_of_lt (by norm_num)
  refine ⟨ψ, strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ j)) (le_max_left _ _), ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hterm) hsum_lt_top.ne] with x hx
  exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)).congr fun j ↦ by
      simp [Function.comp_apply, ENNReal.toReal_ofReal (hnn (ψ j) x)]

/-- If `a k ≥ 0` and `(a k) ^ p → 0` for `0 < p`, then `a k → 0`. -/
lemma tendsto_zero_of_rpow_tendsto_zero {p : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (h : Tendsto (fun k ↦ (a k) ^ p) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have h2 := (continuousAt_id.rpow_const (p := 1 / p) (Or.inr (by positivity))).tendsto.comp h
  change Tendsto ((fun t : ℝ ↦ t ^ (1 / p)) ∘ fun k ↦ a k ^ p) atTop (𝓝 ((0 : ℝ) ^ (1 / p))) at h2
  rw [Real.zero_rpow (by positivity)] at h2
  exact h2.congr fun k ↦ by
    simp only [Function.comp_apply, one_div]; exact Real.rpow_rpow_inv (ha k) hp.ne'

/-- For `0 < p`, the `p`-th power of the `L^p` norm equals the Bochner integral of `‖f ·‖ ^ p`. -/
lemma lp_norm_rpow_eq_integral {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) (f : Lp F (ENNReal.ofReal p) μ) :
    ‖f‖ ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hr := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top f
  rw [ENNReal.toReal_ofReal hp.le] at hr; exact hr.symm

/-! ### 1. General Borel frame, closed Sobolev subspace, algebra, and graph closedness -/

section GeneralAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Negation preserves `HasWeakMGradientLp` for any model space and any real exponent `p`. -/
theorem hasWeakMGradientLp_neg {p : ℝ} {u : M → ℝ} {g : (x : M) → TangentSpace I x}
    (h : HasWeakMGradientLp I p u g) : HasWeakMGradientLp I p (-u) (-g) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- The zero function has zero weak `W^{1,p}` gradient on any compact Riemannian manifold
(`0 < p`). -/
theorem hasWeakMGradientLp_zero [CompactSpace M] {p : ℝ} (hp : 0 < p) :
    HasWeakMGradientLp I p (0 : M → ℝ) (0 : (x : M) → TangentSpace I x) :=
  hasWeakMGradientLp_const (I := I) (M := M) hp 0
end GeneralAlgebra

section CompactSobolevSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Submodule of `C^1` real-valued functions on a compact Riemannian manifold. -/
def c1Sub : Submodule ℝ (M → ℝ) where
  carrier := {u : M → ℝ | ContMDiff I 𝓘(ℝ) 1 u}
  zero_mem' := contMDiff_const
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := (contMDiff_const (c := c)).mul hu

omit [FiniteDimensional ℝ E] [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Membership in `c1Sub` is equivalent to `ContMDiff I 𝓘(ℝ) 1`. -/
lemma mem_c1Sub_iff {u : M → ℝ} : u ∈ c1Sub (I := I) (M := M) ↔ ContMDiff I 𝓘(ℝ) 1 u := by rfl

private lemma exists_w1pFrame :
    ∃ Φ : (x : M) → TangentSpace I x ≃ₗᵢ[ℝ] E,
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 u →
        AEStronglyMeasurable (fun x ↦ Φ x (mgradient I u x)) (TauCeti.riemannianVolume I M) := by
  classical
  let cB := stdOrthonormalBasis ℝ E
  let tr (x : M) := (trivializationAt E (TangentSpace I) x).orthonormal cB
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (tr x).baseSet)
    (fun x ↦ (tr x).open_baseSet) fun x _ ↦ mem_iUnion.mpr ⟨x, by
      simpa only [tr, Trivialization.orthonormal_baseSet] using
        FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x⟩
  let pts : Fin s.card → M := fun i ↦ (s.equivFin.symm i).val
  have hcover (b : M) : ∃ i : ℕ, ∃ hi : i < s.card, b ∈ (tr (pts ⟨i, hi⟩)).baseSet := by
    rcases mem_iUnion₂.mp (hs (mem_univ b)) with ⟨x, hxs, hbx⟩
    exact ⟨(s.equivFin ⟨x, hxs⟩).val, (s.equivFin ⟨x, hxs⟩).isLt, by simpa [pts] using hbx⟩
  let idx (b : M) : Fin s.card := ⟨Nat.find (hcover b), (Nat.find_spec (hcover b)).1⟩
  have hidx_mem (b : M) : b ∈ (tr (pts (idx b))).baseSet := (Nat.find_spec (hcover b)).2
  let Φ (b : M) : TangentSpace I b ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := (tr (pts (idx b))).linearEquivAt ℝ b (hidx_mem b)
      norm_map' v := by
        change ‖(tr (pts (idx b))).linearEquivAt ℝ b (hidx_mem b) v‖ = ‖v‖
        rw [Trivialization.linearEquivAt_apply]
        have hb' : b ∈ (trivializationAt E (TangentSpace I) (pts (idx b))).baseSet := by
          simpa only [tr, Trivialization.orthonormal_baseSet] using hidx_mem b
        change ‖((trivializationAt E (TangentSpace I) (pts (idx b))).orthonormal cB ⟨b, v⟩).2‖ = ‖v‖
        rw [Trivialization.orthonormal_apply _ cB hb' v]; simp }
  refine ⟨Φ, fun {u} hu ↦ ?_⟩
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hgrad_cont : Continuous (fun x : M ↦ (⟨x, mgradient I u x⟩ : TangentBundle I M)) :=
    (contMDiff_mgradient (I := I) (n := 0) (by simpa using hu)).continuous
  let piece (i : Fin s.card) : Set M :=
    (tr (pts i)).baseSet \ ⋃ (j : Fin s.card) (_ : j.val < i.val), (tr (pts j)).baseSet
  have hpiece_meas (i : Fin s.card) : MeasurableSet (piece i) :=
    (tr (pts i)).open_baseSet.measurableSet.diff <| MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ (tr (pts j)).open_baseSet.measurableSet
  have hmem_piece_iff (b : M) (i : Fin s.card) : b ∈ piece i ↔ idx b = i :=
    ⟨fun ⟨hbi, hnot⟩ ↦ Fin.ext <| (Nat.find_eq_iff (hcover b)).mpr ⟨⟨i.isLt, hbi⟩,
      fun k hki ⟨hklt, hbk⟩ ↦ hnot (mem_iUnion₂.mpr ⟨⟨k, hklt⟩, hki, hbk⟩)⟩,
      fun h ↦ h ▸ ⟨hidx_mem b, fun hm ↦ by
        rcases mem_iUnion₂.mp hm with ⟨j, hjlt, hbj⟩
        exact Nat.find_min (hcover b) hjlt ⟨j.isLt, hbj⟩⟩⟩
  let locFun (i : Fin s.card) (b : M) : E := ((tr (pts i)) ⟨b, mgradient I u b⟩).2
  have hsum_eq : (fun x ↦ Φ x (mgradient I u x)) =
      fun x ↦ ∑ i : Fin s.card, (piece i).indicator (locFun i) x := funext fun x ↦ by
    rw [Finset.sum_eq_single (idx x)]
    · rw [Set.indicator_of_mem ((hmem_piece_iff x (idx x)).mpr rfl)]
      change (tr (pts (idx x))).linearEquivAt ℝ x (hidx_mem x) (mgradient I u x) = locFun (idx x) x
      rw [Trivialization.linearEquivAt_apply]
    · exact fun i _ hne ↦ Set.indicator_of_notMem (fun hi ↦ hne ((hmem_piece_iff x i).mp hi).symm) _
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hsum_eq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (aestronglyMeasurable_indicator_iff (hpiece_meas i)).mpr <|
      ((continuous_snd.comp_continuousOn <| (tr (pts i)).continuousOn_toFun.comp
        hgrad_cont.continuousOn fun b hb ↦ by rw [(tr (pts i)).source_eq]; exact hb).mono
        sdiff_subset).aestronglyMeasurable (hpiece_meas i)

/-- Global Borel orthonormal trivialization of the tangent bundle of a compact `C^1` Riemannian
manifold. -/
def w1pFrame : (x : M) → TangentSpace I x ≃ₗᵢ[ℝ] E :=
  (exists_w1pFrame (I := I) (M := M)).choose

private lemma aestronglyMeasurable_w1pFrame_mgradient {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) :
    AEStronglyMeasurable (fun x ↦ w1pFrame (I := I) (M := M) x (mgradient I u x))
      (TauCeti.riemannianVolume I M) :=
  (exists_w1pFrame (I := I) (M := M)).choose_spec hu

/-- Ambient `L^p` 1-jet space `L^p(M, ℝ ×₂ E)` for the closed Sobolev subspace `w1pSub`. -/
abbrev W1pAmbientJet (p : ℝ) :=
  Lp (TauCeti.Sobolev1Jet E) (ENNReal.ofReal p) (TauCeti.riemannianVolume I M)

/-- Continuous linear value projection from `W1pAmbientJet p` to `L^p(M, ℝ)`. -/
def w1pValL {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    W1pAmbientJet (I := I) (M := M) p →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) :=
  (WithLp.fstL 2 ℝ ℝ E).compLpL (ENNReal.ofReal p) (TauCeti.riemannianVolume I M)

/-- Continuous linear framed-gradient projection from `W1pAmbientJet p` to `L^p(M, E)`. -/
def w1pGradL {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    W1pAmbientJet (I := I) (M := M) p →L[ℝ]
      Lp E (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) :=
  (WithLp.sndL 2 ℝ ℝ E).compLpL (ENNReal.ofReal p) (TauCeti.riemannianVolume I M)

/-- Almost-everywhere evaluation of the value projection `w1pValL`. -/
lemma w1pValL_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (w : W1pAmbientJet (I := I) (M := M) p) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), w1pValL (I := I) (M := M) w x = (w x).fst :=
  ((WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL w).mono fun _ hx ↦ by
    simpa only [w1pValL, WithLp.fstL_apply] using hx

/-- Almost-everywhere evaluation of the gradient projection `w1pGradL`. -/
lemma w1pGradL_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (w : W1pAmbientJet (I := I) (M := M) p) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), w1pGradL (I := I) (M := M) w x = (w x).snd :=
  ((WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL w).mono fun _ hx ↦ by
    simpa only [w1pGradL, WithLp.sndL_apply] using hx

/-- The jet norm is bounded by the sum of the value and framed-gradient `L^p` norms. -/
lemma norm_le_norm_w1pValL_add_norm_w1pGradL {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : W1pAmbientJet (I := I) (M := M) p) :
    ‖w‖ ≤ ‖w1pValL (I := I) (M := M) w‖ + ‖w1pGradL (I := I) (M := M) w‖ := by
  simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one <| by
    filter_upwards [w1pValL_ae w, w1pGradL_ae w] with x hv hg
    rw [one_mul, one_mul, hv, hg]
    nlinarith [WithLp.prod_norm_sq_eq_of_L2 (w x), norm_nonneg (w x),
      norm_nonneg (w x).fst, norm_nonneg (w x).snd]

private lemma memLp_w1pAssemble {p : ℝ} {u : M → ℝ} {G : M → E}
    (hu : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume I M))
    (hG : MemLp G (ENNReal.ofReal p) (TauCeti.riemannianVolume I M)) :
    MemLp (fun x ↦ (WithLp.toLp 2 (u x, G x) : TauCeti.Sobolev1Jet E))
      (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) :=
  MemLp.of_fst_of_snd_prodLp ⟨by simpa using hu, by simpa using hG⟩

private lemma ofC1W1pJet_memLp {p : ℝ} (u : c1Sub (I := I) (M := M)) :
    MemLp (fun x ↦ (WithLp.toLp 2 (u.val x, w1pFrame (I := I) (M := M) x (mgradient I u.val x)) :
        TauCeti.Sobolev1Jet E))
      (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) :=
  memLp_w1pAssemble
    (u.property.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u.val))
    (((continuous_norm_mgradient u.property).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).of_le
          (aestronglyMeasurable_w1pFrame_mgradient u.property)
      (Eventually.of_forall fun _ ↦ by
        rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]))

/-- Canonical linear embedding of `C^1(M)` into the `L^p` 1-jet space `W1pAmbientJet`. -/
def ofC1W1pJet {p : ℝ} :
    c1Sub (I := I) (M := M) →ₗ[ℝ] W1pAmbientJet (I := I) (M := M) p where
  toFun u := (ofC1W1pJet_memLp (p := p) u).toLp _
  map_add' u v := Lp.ext <| by
    filter_upwards [(ofC1W1pJet_memLp (p := p) (u + v)).coeFn_toLp,
      (ofC1W1pJet_memLp (p := p) u).coeFn_toLp, (ofC1W1pJet_memLp (p := p) v).coeFn_toLp,
      Lp.coeFn_add ((ofC1W1pJet_memLp (p := p) u).toLp _)
        ((ofC1W1pJet_memLp (p := p) v).toLp _)] with x h1 h2 h3 hadd
    rw [hadd, Pi.add_apply, h1, h2, h3]
    refine (WithLp.ext_iff _).2 (Prod.ext (by simp) ?_)
    change w1pFrame x (mgradient I (u.val + v.val) x) = _
    rw [mgradient_add (u.property.mdifferentiable one_ne_zero)
        (v.property.mdifferentiable one_ne_zero),
      Pi.add_apply, map_add]; rfl
  map_smul' c u := Lp.ext <| by
    filter_upwards [(ofC1W1pJet_memLp (p := p) (c • u)).coeFn_toLp,
      (ofC1W1pJet_memLp (p := p) u).coeFn_toLp,
      Lp.coeFn_smul c ((ofC1W1pJet_memLp (p := p) u).toLp _)] with x h1 h2 hs
    rw [RingHom.id_apply, hs, Pi.smul_apply, h1, h2]
    refine (WithLp.ext_iff _).2 (Prod.ext (by simp) ?_)
    change w1pFrame x (mgradient I (c • u.val) x) = _
    rw [mgradient_smul, Pi.smul_apply, map_smul]; rfl

/-- Value projection of a `C^1` jet agrees almost everywhere with the function itself. -/
lemma w1pValL_ofC1_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : c1Sub (I := I) (M := M)) :
    w1pValL (I := I) (M := M) (ofC1W1pJet (I := I) (M := M) (p := p) u)
      =ᵐ[TauCeti.riemannianVolume I M] u.val := by
  filter_upwards [w1pValL_ae (ofC1W1pJet (p := p) u),
    (ofC1W1pJet_memLp (I := I) (M := M) (p := p) u).coeFn_toLp] with _ h1 h2
  rw [h1]; exact congrArg WithLp.fst h2

/-- Gradient projection of a `C^1` jet agrees almost everywhere with its framed manifold
gradient. -/
lemma w1pGradL_ofC1_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : c1Sub (I := I) (M := M)) :
    w1pGradL (I := I) (M := M) (ofC1W1pJet (I := I) (M := M) (p := p) u)
      =ᵐ[TauCeti.riemannianVolume I M]
      fun x ↦ w1pFrame (I := I) (M := M) x (mgradient I u.val x) := by
  filter_upwards [w1pGradL_ae (ofC1W1pJet (p := p) u),
    (ofC1W1pJet_memLp (I := I) (M := M) (p := p) u).coeFn_toLp] with _ h1 h2
  rw [h1]; exact congrArg WithLp.snd h2

/-- Closed Sobolev subspace `W^{1,p}(M)` inside `W1pAmbientJet p`, defined as the closure of the
image of `C^1(M)`. -/
def w1pSub (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Submodule ℝ (W1pAmbientJet (I := I) (M := M) p) :=
  (LinearMap.range (ofC1W1pJet (I := I) (M := M) (p := p))).topologicalClosure

/-- The closed Sobolev subspace `w1pSub p` is closed in `W1pAmbientJet p`. -/
lemma isClosed_w1pSub (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    IsClosed (w1pSub (I := I) (M := M) p : Set (W1pAmbientJet (I := I) (M := M) p)) :=
  (LinearMap.range (ofC1W1pJet (I := I) (M := M) (p := p))).isClosed_topologicalClosure

/-- Linear embedding of `C^1(M)` into the closed Sobolev subspace `w1pSub p`. -/
def ofC1ToW1p {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    c1Sub (I := I) (M := M) →ₗ[ℝ] w1pSub (I := I) (M := M) p where
  toFun u :=
    ⟨ofC1W1pJet (p := p) u, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)⟩
  map_add' u v := Subtype.ext (map_add (ofC1W1pJet (p := p)) u v)
  map_smul' c u := Subtype.ext (map_smul (ofC1W1pJet (p := p)) c u)

/-- The underlying jet of `ofC1ToW1p u` is `ofC1W1pJet u`. -/
@[simp]
lemma coe_ofC1ToW1p {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : c1Sub (I := I) (M := M)) :
    (ofC1ToW1p (I := I) (M := M) (p := p) u : W1pAmbientJet (I := I) (M := M) p) =
      ofC1W1pJet (I := I) (M := M) (p := p) u := by rfl

/-- The image of `C^1(M)` is dense in `w1pSub p`. -/
lemma denseRange_ofC1ToW1p {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange (ofC1ToW1p (I := I) (M := M) (p := p)) := fun ⟨_, hw⟩ ↦ by
  rw [Metric.mem_closure_range_iff]
  intro ε hε; obtain ⟨_, ⟨u, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hw ε hε; exact ⟨u, hy⟩

private lemma tendsto_w1pJet_of_integral_sub {p : ℝ} (hp0 : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {wSeq : ℕ → W1pAmbientJet (I := I) (M := M) p} {w : W1pAmbientJet (I := I) (M := M) p}
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace I x}
    {u : M → ℝ} {g : (x : M) → TangentSpace I x}
    (hvSeq : ∀ k, w1pValL (I := I) (M := M) (wSeq k) =ᵐ[TauCeti.riemannianVolume I M] uSeq k)
    (hgSeq : ∀ k, w1pGradL (I := I) (M := M) (wSeq k) =ᵐ[TauCeti.riemannianVolume I M]
      fun x ↦ w1pFrame (I := I) (M := M) x (gSeq k x))
    (hv : w1pValL (I := I) (M := M) w =ᵐ[TauCeti.riemannianVolume I M] u)
    (hg : w1pGradL (I := I) (M := M) w =ᵐ[TauCeti.riemannianVolume I M]
      fun x ↦ w1pFrame (I := I) (M := M) x (g x))
    (hcu : Tendsto (fun k ↦ ∫ x, |uSeq k x - u x| ^ p ∂TauCeti.riemannianVolume I M) atTop (𝓝 0))
    (hcg : Tendsto (fun k ↦ ∫ x, ‖gSeq k x - g x‖ ^ p ∂TauCeti.riemannianVolume I M)
      atTop (𝓝 0)) :
    Tendsto wSeq atTop (𝓝 w) := by
  have h1 : Tendsto (fun k ↦ ‖w1pValL (I := I) (M := M) (wSeq k - w)‖) atTop (𝓝 0) :=
    tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) <| hcu.congr fun k ↦ by
      rw [lp_norm_rpow_eq_integral hp0, map_sub]
      exact integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (w1pValL (wSeq k)) (w1pValL w), hvSeq k, hv] with _ hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
  have h2 : Tendsto (fun k ↦ ‖w1pGradL (I := I) (M := M) (wSeq k - w)‖) atTop (𝓝 0) :=
    tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) <| hcg.congr fun k ↦ by
      rw [lp_norm_rpow_eq_integral hp0, map_sub]
      exact integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (w1pGradL (wSeq k)) (w1pGradL w), hgSeq k, hg] with _ hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, ← map_sub, LinearIsometryEquiv.norm_map]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_le_norm_w1pValL_add_norm_w1pGradL (wSeq k - w))
    (by simpa only [add_zero] using h1.add h2)

private lemma aestronglyMeasurable_w1pFrame_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (hg : HasWeakMGradientLp I p u g) :
    AEStronglyMeasurable (fun x ↦ w1pFrame (I := I) (M := M) x (g x))
      (TauCeti.riemannianVolume I M) := by
  obtain ⟨_, _, uSeq, huSeq, _, hint_g, _, hconv_g⟩ := (hasWeakMGradientLp_iff ..).mp hg
  obtain ⟨ψ, _, hae⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_g hconv_g
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun j ↦ aestronglyMeasurable_w1pFrame_mgradient (huSeq (ψ j))) <| hae.mono fun _ hx ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_zero_of_rpow_tendsto_zero
      (zero_lt_one.trans hp) (fun _ ↦ norm_nonneg _) (by
        simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hx)

/-- Every `(u, g)` satisfying `HasWeakMGradientLp I p u g` (`1 < p`) is represented by an element
of the closed Sobolev subspace `w1pSub p`. -/
lemma exists_mem_w1pSub_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {u : M → ℝ} {g : (x : M) → TangentSpace I x}
    (hg : HasWeakMGradientLp I p u g) :
    ∃ w : w1pSub (I := I) (M := M) p,
      w1pValL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M] u ∧
      w1pGradL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M]
        fun x ↦ w1pFrame (I := I) (M := M) x (g x) := by
  set dV := TauCeti.riemannianVolume I M
  obtain ⟨hu_lp, hgnorm_lp, uSeq, huSeq, _, _, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff ..).mp hg
  have hmem := memLp_w1pAssemble hu_lp <| hgnorm_lp.of_le
    (aestronglyMeasurable_w1pFrame_of_hasWeakMGradientLp hp hg) (Eventually.of_forall fun _ ↦ by
      rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)])
  let w0 : W1pAmbientJet (I := I) (M := M) p := hmem.toLp _
  have hw0_val : w1pValL (I := I) (M := M) w0 =ᵐ[dV] u := by
    filter_upwards [w1pValL_ae w0, hmem.coeFn_toLp] with _ h1 h2; rw [h1, h2]; rfl
  have hw0_grad : w1pGradL (I := I) (M := M) w0 =ᵐ[dV]
      fun x ↦ w1pFrame (I := I) (M := M) x (g x) := by
    filter_upwards [w1pGradL_ae w0, hmem.coeFn_toLp] with _ h1 h2; rw [h1, h2]; rfl
  exact ⟨⟨w0, (LinearMap.range (ofC1W1pJet (p := p))).isClosed_topologicalClosure.mem_of_tendsto
    (tendsto_w1pJet_of_integral_sub (zero_lt_one.trans hp)
      (wSeq := fun k ↦ ofC1W1pJet (p := p) ⟨uSeq k, huSeq k⟩)
      (fun k ↦ w1pValL_ofC1_ae ⟨uSeq k, huSeq k⟩) (fun k ↦ w1pGradL_ofC1_ae ⟨uSeq k, huSeq k⟩)
      hw0_val hw0_grad hconv_u hconv_g)
    (Eventually.of_forall fun _ ↦
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _))⟩, hw0_val, hw0_grad⟩

private lemma integrable_rpow_of_ae_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {p : ℝ} (hp0 : 0 < p) {L : Lp F (ENNReal.ofReal p) μ} {f : α → F}
    (hf : (fun x ↦ L x) =ᵐ[μ] f) :
    Integrable (fun x ↦ ‖f x‖ ^ p) μ ∧ ∫ x, ‖f x‖ ^ p ∂μ = ‖L‖ ^ p := by
  have hae : (fun x ↦ ‖L x‖ ^ p) =ᵐ[μ] fun x ↦ ‖f x‖ ^ p :=
    hf.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hint : Integrable (fun x ↦ ‖L x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp L).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  exact ⟨hint.congr hae, (integral_congr_ae hae).symm.trans (lp_norm_rpow_eq_integral hp0 L).symm⟩

/-- Conversely, every element of `w1pSub p` (`1 < p`) represents a weak `W^{1,p}` gradient pair
`(u, g)`. -/
lemma hasWeakMGradientLp_of_mem_w1pSub {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (w : w1pSub (I := I) (M := M) p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x}
    (hu : w1pValL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M] u)
    (hg : w1pGradL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M]
      fun x ↦ w1pFrame (I := I) (M := M) x (g x)) :
    HasWeakMGradientLp I p u g := by
  set dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hex (k : ℕ) : ∃ v : c1Sub (I := I) (M := M),
      dist (ofC1W1pJet (p := p) v) w.val < 1 / ((k : ℝ) + 1) := by
    obtain ⟨_, ⟨v, rfl⟩, hy⟩ :=
        Metric.mem_closure_iff.mp w.property (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨v, by rwa [dist_comm]⟩
  choose vSeq hvSeq using hex
  have hsub0 : Tendsto (fun k ↦ ofC1W1pJet (I := I) (M := M) (p := p) (vSeq k) - w.val)
      atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact (hvSeq k).trans_le (((one_div_le_one_div (by positivity) (by positivity)).mpr
      (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)
  have hdiff_u (k : ℕ) := integrable_rpow_of_ae_eq hp0
    (L := w1pValL (I := I) (M := M) (ofC1W1pJet (p := p) (vSeq k) - w.val))
    (f := fun x ↦ (vSeq k).val x - u x) <| by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (w1pValL (ofC1W1pJet (p := p) (vSeq k))) (w1pValL w.val),
        w1pValL_ofC1_ae (p := p) (vSeq k), hu] with _ hs h1 h2; rw [hs, Pi.sub_apply, h1, h2]
  have hdiff_g (k : ℕ) := integrable_rpow_of_ae_eq hp0
    (L := w1pGradL (I := I) (M := M) (ofC1W1pJet (p := p) (vSeq k) - w.val))
    (f := fun x ↦ w1pFrame (I := I) (M := M) x (mgradient I (vSeq k).val x - g x)) <| by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (w1pGradL (ofC1W1pJet (p := p) (vSeq k))) (w1pGradL w.val),
        w1pGradL_ofC1_ae (p := p) (vSeq k), hg] with _ hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, ← map_sub]
  have hconv_u : Tendsto (fun k ↦ ∫ x, |(vSeq k).val x - u x| ^ p ∂dV) atTop (𝓝 0) := by
    have h1 := ((w1pValL (I := I) (M := M)).continuous.tendsto 0).comp hsub0; rw [map_zero] at h1
    have h2 : Tendsto (fun k ↦ ‖w1pValL (I := I) (M := M)
        (ofC1W1pJet (p := p) (vSeq k) - w.val)‖ ^ p) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hp0.ne'] using
        ((continuous_norm.tendsto 0).comp h1).rpow_const (Or.inr hp0.le)
    exact h2.congr fun k ↦ by simpa only [Real.norm_eq_abs] using (hdiff_u k).2.symm
  have hconv_g : Tendsto (fun k ↦ ∫ x, ‖mgradient I (vSeq k).val x - g x‖ ^ p ∂dV) atTop (𝓝 0) := by
    have h1 := ((w1pGradL (I := I) (M := M)).continuous.tendsto 0).comp hsub0; rw [map_zero] at h1
    have h2 : Tendsto (fun k ↦ ‖w1pGradL (I := I) (M := M)
        (ofC1W1pJet (p := p) (vSeq k) - w.val)‖ ^ p) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hp0.ne'] using
        ((continuous_norm.tendsto 0).comp h1).rpow_const (Or.inr hp0.le)
    exact h2.congr fun k ↦ by simpa only [LinearIsometryEquiv.norm_map] using (hdiff_g k).2.symm
  exact (hasWeakMGradientLp_iff ..).mpr ⟨(Lp.memLp _).ae_eq hu,
    (Lp.memLp _).norm.ae_eq (hg.mono fun _ hx ↦ by rw [hx, LinearIsometryEquiv.norm_map]),
    fun k ↦ (vSeq k).val, fun k ↦ (vSeq k).property,
    fun k ↦ by simpa only [Real.norm_eq_abs] using (hdiff_u k).1,
    fun k ↦ by simpa only [LinearIsometryEquiv.norm_map] using (hdiff_g k).1, hconv_u, hconv_g⟩

/-- Congruence of `HasWeakMGradientLp` under almost-everywhere equality on compact Riemannian
manifolds (`1 < p`). -/
theorem hasWeakMGradientLp_congr_ae {p : ℝ} (hp : 1 < p)
    {u u' : M → ℝ} {g g' : (x : M) → TangentSpace I x}
    (h : HasWeakMGradientLp I p u g) (hu : u =ᵐ[TauCeti.riemannianVolume I M] u')
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume I M), g x = g' x) : HasWeakMGradientLp I p u' g' := by
  let _ := fact_one_le_ofReal hp
  obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp h
  exact hasWeakMGradientLp_of_mem_w1pSub hp w (hwv.trans hu)
    (by filter_upwards [hwg, hg] with _ h1 h2; rw [h1, h2])

/-- Additivity of `HasWeakMGradientLp` on compact Riemannian manifolds (`1 < p`). -/
theorem hasWeakMGradientLp_add {p : ℝ} (hp : 1 < p)
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace I x}
    (h₁ : HasWeakMGradientLp I p u₁ g₁) (h₂ : HasWeakMGradientLp I p u₂ g₂) :
    HasWeakMGradientLp I p (u₁ + u₂) (g₁ + g₂) := by
  let _ := fact_one_le_ofReal hp
  obtain ⟨w₁, hv₁, hg₁⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp h₁
  obtain ⟨w₂, hv₂, hg₂⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp h₂
  refine hasWeakMGradientLp_of_mem_w1pSub hp (w₁ + w₂) ?_ ?_
  · rw [Submodule.coe_add, map_add]
    filter_upwards [Lp.coeFn_add (w1pValL w₁.val) (w1pValL w₂.val), hv₁, hv₂] with _ ha h1 h2
    rw [ha, Pi.add_apply, Pi.add_apply, h1, h2]
  · rw [Submodule.coe_add, map_add]
    filter_upwards [Lp.coeFn_add (w1pGradL w₁.val) (w1pGradL w₂.val), hg₁, hg₂] with _ ha h1 h2
    rw [ha, Pi.add_apply, Pi.add_apply, h1, h2, map_add]

/-- Subtraction preserves `HasWeakMGradientLp` on compact Riemannian manifolds (`1 < p`). -/
theorem hasWeakMGradientLp_sub {p : ℝ} (hp : 1 < p)
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace I x}
    (h₁ : HasWeakMGradientLp I p u₁ g₁) (h₂ : HasWeakMGradientLp I p u₂ g₂) :
    HasWeakMGradientLp I p (u₁ - u₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using hasWeakMGradientLp_add hp h₁ (hasWeakMGradientLp_neg h₂)

/-- Finite sums preserve `HasWeakMGradientLp` on compact Riemannian manifolds (`1 < p`). -/
theorem hasWeakMGradientLp_sum {ι : Type*} {p : ℝ} (hp : 1 < p) (s : Finset ι)
    {u : ι → M → ℝ} {g : ι → (x : M) → TangentSpace I x}
    (h : ∀ i ∈ s, HasWeakMGradientLp I p (u i) (g i)) :
    HasWeakMGradientLp I p (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert hasWeakMGradientLp_zero (I := I) (M := M) (zero_lt_one.trans hp) using 1 <;>
      · ext x; simp
  | @insert a s has ih =>
    have hsum := hasWeakMGradientLp_add hp (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    convert hsum using 1 <;> · ext x; exact Finset.sum_insert has

/-- **Graph closedness of `HasWeakMGradientLp`**: if `(uSeq k, gSeq k)` satisfy
`HasWeakMGradientLp I p` (`1 < p`) and converge to `(u, g)` in `L^p(M) × L^p(M)`, then `(u, g)`
satisfies `HasWeakMGradientLp I p u g`. -/
theorem hasWeakMGradientLp_of_tendsto {p : ℝ} (hp : 1 < p)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace I x}
    {u : M → ℝ} {g : (x : M) → TangentSpace I x}
    (hW : ∀ k, HasWeakMGradientLp I p (uSeq k) (gSeq k))
    (hint_u : ∀ k, Integrable (fun x ↦ |uSeq k x - u x| ^ p) (TauCeti.riemannianVolume I M))
    (hint_g : ∀ k, Integrable (fun x ↦ ‖gSeq k x - g x‖ ^ p) (TauCeti.riemannianVolume I M))
    (hconv_u : Tendsto (fun k ↦ ∫ x, |uSeq k x - u x| ^ p ∂(TauCeti.riemannianVolume I M))
      atTop (𝓝 0))
    (hconv_g : Tendsto (fun k ↦ ∫ x, ‖gSeq k x - g x‖ ^ p ∂(TauCeti.riemannianVolume I M))
      atTop (𝓝 0)) :
    HasWeakMGradientLp I p u g := by
  let _ := fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨hu0_lp, hg0_lp, _⟩ := (hasWeakMGradientLp_iff ..).mp (hW 0)
  obtain ⟨ψu, _, hae_u⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint_u hconv_u
  have hu_meas : AEStronglyMeasurable u dV := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j ↦ ((hasWeakMGradientLp_iff ..).mp (hW (ψu j))).1.aestronglyMeasurable) <|
    hae_u.mono fun _ hx ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) (by simpa [Real.norm_eq_abs])
  obtain ⟨ψg, _, hae_g⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_g hconv_g
  have hG_meas : AEStronglyMeasurable (fun x ↦ w1pFrame (I := I) (M := M) x (g x)) dV :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j ↦ aestronglyMeasurable_w1pFrame_of_hasWeakMGradientLp hp (hW (ψg j))) <|
      hae_g.mono fun _ hx ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) (by
          simpa only [← map_sub, LinearIsometryEquiv.norm_map] using hx)
  have hu_lp : MemLp u (ENNReal.ofReal p) dV :=
    (hu0_lp.sub ((integrable_norm_rpow_iff (hu0_lp.aestronglyMeasurable.sub hu_meas) hpE0
        ENNReal.ofReal_ne_top).mp <| by
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
        hint_u 0)).ae_eq (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
  have hG_lp : MemLp (fun x ↦ w1pFrame (I := I) (M := M) x (g x)) (ENNReal.ofReal p) dV := by
    have hG0 : MemLp (fun x ↦ w1pFrame (I := I) (M := M) x (gSeq 0 x)) (ENNReal.ofReal p) dV :=
      hg0_lp.of_le (aestronglyMeasurable_w1pFrame_of_hasWeakMGradientLp hp (hW 0))
        (Eventually.of_forall fun _ ↦ by
          rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)])
    exact (hG0.sub ((integrable_norm_rpow_iff (hG0.aestronglyMeasurable.sub hG_meas) hpE0
        ENNReal.ofReal_ne_top).mp <| by
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hp0.le, ← map_sub,
        LinearIsometryEquiv.norm_map] using hint_g 0)).ae_eq
      (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
  have hmem := memLp_w1pAssemble hu_lp hG_lp
  let w0 : W1pAmbientJet (I := I) (M := M) p := hmem.toLp _
  have hw0_val : w1pValL (I := I) (M := M) w0 =ᵐ[dV] u := by
    filter_upwards [w1pValL_ae w0, hmem.coeFn_toLp] with _ h1 h2; rw [h1, h2]; rfl
  have hw0_grad : w1pGradL (I := I) (M := M) w0 =ᵐ[dV]
      fun x ↦ w1pFrame (I := I) (M := M) x (g x) := by
    filter_upwards [w1pGradL_ae w0, hmem.coeFn_toLp] with _ h1 h2; rw [h1, h2]; rfl
  choose wSeq hwv hwg using fun k ↦
    exists_mem_w1pSub_of_hasWeakMGradientLp (I := I) (M := M) hp (hW k)
  exact hasWeakMGradientLp_of_mem_w1pSub hp ⟨w0,
    (LinearMap.range (ofC1W1pJet (p := p))).isClosed_topologicalClosure.mem_of_tendsto
      (tendsto_w1pJet_of_integral_sub hp0 (wSeq := fun k ↦ (wSeq k).val)
        hwv hwg hw0_val hw0_grad hconv_u hconv_g)
      (Eventually.of_forall fun k ↦ (wSeq k).property)⟩ hw0_val hw0_grad

/-! ### 2. Product rule with `C^1` functions, chart pullback, and a.e. uniqueness -/

/-- Product rule for `HasWeakMGradientLp` with a `C^1` multiplier on a compact Riemannian manifold
(`1 < p`). -/
theorem HasWeakMGradientLp.mul_contMDiff {p : ℝ} (hp : 1 < p)
    {u φ : M → ℝ} {g : (x : M) → TangentSpace I x}
    (h : HasWeakMGradientLp I p u g) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    HasWeakMGradientLp I p (fun x ↦ φ x * u x)
      (fun x ↦ φ x • g x + u x • mgradient I φ x) := by
  set dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hu_lp, _, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff ..).mp h
  obtain ⟨Cφ₀, hCφ₀⟩ := hφ.continuous.bounded_above_of_compact_support
    (HasCompactSupport.of_compactSpace φ)
  obtain ⟨Cdφ₀, hCdφ₀⟩ := (continuous_norm_mgradient hφ).bounded_above_of_compact_support
    (HasCompactSupport.of_compactSpace _)
  set Cφ : ℝ := max Cφ₀ 0; set Cdφ : ℝ := max Cdφ₀ 0
  have hCφ (x : M) : |φ x| ≤ Cφ := by
    simpa only [Real.norm_eq_abs] using (hCφ₀ x).trans (le_max_left _ _)
  have hCdφ (x : M) : ‖mgradient I φ x‖ ≤ Cdφ := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hCdφ₀ x).trans (le_max_left _ _)
  let vSeq (k : ℕ) : M → ℝ := φ * uSeq k
  have hv_c1 (k : ℕ) : ContMDiff I 𝓘(ℝ) 1 (vSeq k) := hφ.mul (huSeq k)
  have hbd_u (k : ℕ) (x : M) : |vSeq k x - φ x * u x| ^ p ≤ Cφ ^ p * |uSeq k x - u x| ^ p :=
    (Real.rpow_le_rpow (abs_nonneg _) (by
      rw [show vSeq k x - φ x * u x = φ x * (uSeq k x - u x) from by
        change φ x * uSeq k x - _ = _; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCφ x) (abs_nonneg _)) hp0.le).trans_eq
      (Real.mul_rpow (le_max_right _ _) (abs_nonneg _))
  have hbd_g (k : ℕ) (x : M) :
      ‖mgradient I (vSeq k) x - (φ x • g x + u x • mgradient I φ x)‖ ^ p ≤ (2 : ℝ) ^ p *
        (Cφ ^ p * ‖mgradient I (uSeq k) x - g x‖ ^ p + Cdφ ^ p * |uSeq k x - u x| ^ p) := by
    have hpt : ‖mgradient I (vSeq k) x - (φ x • g x + u x • mgradient I φ x)‖ ≤
        Cφ * ‖mgradient I (uSeq k) x - g x‖ + Cdφ * |uSeq k x - u x| := by
      have hm := congrFun (mgradient_mul (hφ.mdifferentiable one_ne_zero)
        ((huSeq k).mdifferentiable one_ne_zero)) x
      change mgradient I (vSeq k) x =
        φ x • mgradient I (uSeq k) x + uSeq k x • mgradient I φ x at hm
      rw [hm, show φ x • mgradient I (uSeq k) x + uSeq k x • mgradient I φ x -
          (φ x • g x + u x • mgradient I φ x) =
          φ x • (mgradient I (uSeq k) x - g x) + (uSeq k x - u x) • mgradient I φ x by module]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hCφ x) (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCdφ x) (abs_nonneg _)
    exact (Real.rpow_le_rpow (norm_nonneg _) hpt hp0.le).trans
      ((add_rpow_le_two_rpow_mul hp0 (mul_nonneg (le_max_right _ _) (norm_nonneg _))
        (mul_nonneg (le_max_right _ _) (abs_nonneg _))).trans_eq (by
        rw [Real.mul_rpow (le_max_right _ _) (norm_nonneg _),
          Real.mul_rpow (le_max_right _ _) (abs_nonneg _)]))
  have hint_vu (k : ℕ) : Integrable (fun x ↦ |vSeq k x - φ x * u x| ^ p) dV := by
    have hmeas : AEStronglyMeasurable (fun x ↦ |vSeq k x - φ x * u x| ^ p) dV := by
      have hsub := (hv_c1 k).continuous.aestronglyMeasurable.sub
        (hφ.continuous.aestronglyMeasurable.mul hu_lp.aestronglyMeasurable)
      simpa only [Pi.sub_apply, Pi.mul_apply, Real.norm_eq_abs] using
        (hsub.norm.aemeasurable.pow_const p).aestronglyMeasurable
    exact ((hint_u k).const_mul (Cφ ^ p)).mono' hmeas (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hbd_u k x)
  have hint_vg (k : ℕ) : Integrable (fun x ↦
      ‖mgradient I (vSeq k) x - (φ x • g x + u x • mgradient I φ x)‖ ^ p) dV := by
    have hmeas_vec : AEStronglyMeasurable (fun x ↦ w1pFrame (I := I) (M := M) x
        (mgradient I (vSeq k) x - (φ x • g x + u x • mgradient I φ x))) dV := by
      rw [show (fun x ↦ w1pFrame (I := I) (M := M) x
          (mgradient I (vSeq k) x - (φ x • g x + u x • mgradient I φ x))) =
          fun x ↦ w1pFrame (I := I) (M := M) x (mgradient I (vSeq k) x) -
            (φ x • w1pFrame (I := I) (M := M) x (g x) +
              u x • w1pFrame (I := I) (M := M) x (mgradient I φ x)) from by
        ext x; simp [map_sub, map_add, map_smul]]
      exact (aestronglyMeasurable_w1pFrame_mgradient (hv_c1 k)).sub
        ((hφ.continuous.aestronglyMeasurable.smul
            (aestronglyMeasurable_w1pFrame_of_hasWeakMGradientLp hp h)).add
          (hu_lp.aestronglyMeasurable.smul (aestronglyMeasurable_w1pFrame_mgradient hφ)))
    have hmeas : AEStronglyMeasurable
        (fun x ↦ ‖mgradient I (vSeq k) x - (φ x • g x + u x • mgradient I φ x)‖ ^ p) dV := by
      simpa only [LinearIsometryEquiv.norm_map] using
        (hmeas_vec.norm.aemeasurable.pow_const p).aestronglyMeasurable
    exact ((((hint_g k).const_mul (Cφ ^ p)).add ((hint_u k).const_mul (Cdφ ^ p))).const_mul _).mono'
      hmeas (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hbd_g k x)
  refine hasWeakMGradientLp_of_tendsto hp (fun k ↦ hasWeakMGradientLp_of_contMDiff hp0 (hv_c1 k))
    hint_vu hint_vg
    (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (fun k ↦ (integral_mono (hint_vu k) ((hint_u k).const_mul _) (hbd_u k)).trans_eq
        (integral_const_mul _ _))
      (by simpa only [mul_zero] using hconv_u.const_mul (Cφ ^ p))) ?_
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (fun k ↦ ?_) (by simpa only [mul_zero, add_zero] using
      ((hconv_g.const_mul (Cφ ^ p)).add (hconv_u.const_mul (Cdφ ^ p))).const_mul ((2 : ℝ) ^ p))
  refine (integral_mono (hint_vg k) ((((hint_g k).const_mul (Cφ ^ p)).add
      ((hint_u k).const_mul (Cdφ ^ p))).const_mul ((2 : ℝ) ^ p)) (hbd_g k)).trans_eq ?_
  rw [integral_const_mul]; congr 1
  exact (integral_add ((hint_g k).const_mul _) ((hint_u k).const_mul _)).trans
    (by rw [integral_const_mul, integral_const_mul])

end CompactSobolevSpace

section ChartGradientRepDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Coordinate gradient representation of a tangent vector `v ∈ T_{(extChartAt I α).symm y} M`
in the extended chart `extChartAt I α`: the unique vector `ξ ∈ E` satisfying
`⟪ξ, w⟫ = ⟪v, d((extChartAt I α).symm)_y w⟫` for all `w ∈ E`. -/
def chartGradientRep (α : M) (y : E) (v : TangentSpace I ((extChartAt I α).symm y)) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((innerSL ℝ v).comp (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm y))

/-- Definitional inner-product characterization of `chartGradientRep`. -/
theorem inner_chartGradientRep (α : M) (y : E) (v : TangentSpace I ((extChartAt I α).symm y))
    (w : E) :
    inner ℝ (chartGradientRep (I := I) α y v) w =
      inner ℝ v (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm y w) := by simp [chartGradientRep]; rfl

/-- `chartGradientRep α y` is additive/subtractive in the tangent vector `v`. -/
theorem chartGradientRep_sub (α : M) (y : E) (v₁ v₂ : TangentSpace I ((extChartAt I α).symm y)) :
    chartGradientRep (I := I) α y (v₁ - v₂) =
      chartGradientRep (I := I) α y v₁ - chartGradientRep (I := I) α y v₂ := by
  apply ext_inner_right ℝ; intro w
  simp only [inner_sub_left, inner_chartGradientRep]

/-- `chartGradientRep α y` maps `0` to `0`. -/
@[simp]
theorem chartGradientRep_zero (α : M) (y : E) :
    chartGradientRep (I := I) α y (0 : TangentSpace I ((extChartAt I α).symm y)) = 0 := by
  apply ext_inner_right ℝ; intro w; simp only [inner_chartGradientRep, inner_zero_left]
end ChartGradientRepDef

section ChartGradientRepProps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- For a `C^1` function `u`, `chartGradientRep α y (mgradient I u ((extChartAt I α).symm y))`
equals the Euclidean gradient `∇ (u ∘ (extChartAt I α).symm) y` at every
`y ∈ (extChartAt I α).target`. -/
theorem chartGradientRep_mgradient_eq_gradient (α : M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) {y : E} (hy : y ∈ (extChartAt I α).target) :
    chartGradientRep (I := I) α y (mgradient I u ((extChartAt I α).symm y)) =
      ∇ (u ∘ (extChartAt I α).symm) y := by
  apply ext_inner_right ℝ; intro w
  rw [inner_chartGradientRep, inner_mgradient, inner_gradient_left]
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm y :=
    ((contMDiffOn_extChartAt_symm α).contMDiffAt
      ((isOpen_extChartAt_target α).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hcomp := DFunLike.congr_fun
    (mvfderiv_comp y ((hu _).mdifferentiableAt one_ne_zero) hsymm) w
  exact (ContinuousLinearMap.comp_apply _ _ w).symm.trans
    (hcomp.symm.trans (TauCeti.mvfderiv_eq_fderiv_apply (u ∘ (extChartAt I α).symm) y w))

/-- For every `y ∈ (extChartAt I α).target`, `chartGradientRep α y` is injective. -/
theorem chartGradientRep_injective (α : M) {y : E} (hy : y ∈ (extChartAt I α).target) :
    Function.Injective (chartGradientRep (I := I) α y) := by
  intro v₁ v₂ h; apply ext_inner_right ℝ; intro z
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm y :=
    ((contMDiffOn_extChartAt_symm α).contMDiffAt
      ((isOpen_extChartAt_target α).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hsrc := (isOpen_extChartAt_source α).mem_nhds ((extChartAt I α).map_target hy)
  have hfwd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) ((extChartAt I α).symm y) :=
    ((contMDiffOn_extChartAt (I := I) (x := α)).contMDiffAt
      (extChartAt_source (I := I) (x := α) ▸ hsrc)).mdifferentiableAt one_ne_zero
  have hid : (extChartAt I α).symm ∘ extChartAt I α =ᶠ[𝓝 ((extChartAt I α).symm y)] id :=
    Filter.mem_of_superset hsrc fun _ hx ↦ (extChartAt I α).left_inv hx
  have hright : (extChartAt I α) ((extChartAt I α).symm y) = y := (extChartAt I α).right_inv hy
  have hcomp := mfderiv_comp ((extChartAt I α).symm y) (hright ▸ hsymm) hfwd
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I α) ((extChartAt I α).symm y) z
  have hdz : mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm y w = z := by
    have := (DFunLike.congr_fun hcomp z).symm
    change mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm
      ((extChartAt I α) ((extChartAt I α).symm y)) w = z at this
    rwa [hright] at this
  rw [← hdz, ← inner_chartGradientRep, ← inner_chartGradientRep, h]
end ChartGradientRepProps

section BoundarylessSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma exists_chart_uniform_bounds (α : M) {K : Set E} (hK : IsCompact K)
    (hK_sub : K ⊆ (extChartAt I α).target) :
    ∃ C_grad ≥ 0, ∃ m_ρ > 0,
      (∀ y ∈ K, ∀ v : TangentSpace I ((extChartAt I α).symm y),
        ‖chartGradientRep (I := I) α y v‖ ≤ C_grad * ‖v‖) ∧
      (∀ y ∈ K, m_ρ ≤ TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) := by
  let φ := extChartAt I α; let b := stdOrthonormalBasis ℝ E
  have hbound_i (i : Fin (finrank ℝ E)) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K, ‖mfderiv 𝓘(ℝ, E) I φ.symm y (b i)‖ ≤ C := by
    have hcont : ContinuousOn (fun y ↦ ‖mfderiv 𝓘(ℝ, E) I φ.symm y (b i)‖) K :=
      ((contMDiffOn_extChartAt_symm α).continuousOn_norm_mfderiv le_rfl
        (isOpen_extChartAt_target α) (b i)).mono hK_sub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    · obtain ⟨_, _, hy₀⟩ := hK.exists_isMaxOn hKne hcont
      exact ⟨_, norm_nonneg _, fun _ hy ↦ hy₀ hy⟩
  choose Ci hCi0 hCi using hbound_i
  let C_grad : ℝ := ∑ i, Ci i
  have hCgrad0 : 0 ≤ C_grad := Finset.sum_nonneg fun i _ ↦ hCi0 i
  have hgrad_bd : ∀ y ∈ K, ∀ v : TangentSpace I (φ.symm y),
      ‖chartGradientRep (I := I) α y v‖ ≤ C_grad * ‖v‖ := fun y hy v ↦ by
    rw [chartGradientRep, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCgrad0 (norm_nonneg v)) fun w ↦ ?_
    change |inner ℝ v (mfderiv 𝓘(ℝ, E) I φ.symm y w)| ≤ _
    let L : E →L[ℝ] TangentSpace I (φ.symm y) := mfderiv 𝓘(ℝ, E) I φ.symm y
    have hLw : L w = ∑ i, inner ℝ (b i) w • L (b i) := by
      conv_lhs => rw [← b.sum_repr' w]
      rw [map_sum]; simp_rw [map_smul]
    calc |inner ℝ v (L w)| ≤ ‖v‖ * ‖L w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * ∑ i, ‖inner ℝ (b i) w • L (b i)‖ := by
          rw [hLw]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖v‖ * ∑ i, ‖w‖ * Ci i := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (norm_nonneg _)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (by simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) w)
            (hCi i y hy) (norm_nonneg _) (norm_nonneg _)
      _ = C_grad * ‖v‖ * ‖w‖ := by rw [← Finset.mul_sum]; ring
  have hρ_cont : ContinuousOn (fun y ↦ TauCeti.chartVolumeDensity (I := I) α (φ.symm y)) K := by
    have : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    refine (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.comp
      ((continuousOn_extChartAt_symm α).mono hK_sub) fun y hy ↦ ?_
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
      φ.map_target (hK_sub hy)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨C_grad, hCgrad0, 1, one_pos, hgrad_bd, fun _ h ↦ h.elim⟩
  · obtain ⟨y₀, hy₀K, hy₀⟩ := hK.exists_isMinOn hKne hρ_cont
    refine ⟨C_grad, hCgrad0, _, TauCeti.chartVolumeDensity_pos α ?_, hgrad_bd, fun _ hy ↦ hy₀ hy⟩
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
      φ.map_target (hK_sub hy₀K)

private def openChartInv (α : M) (Ω : Opens E) : E → M := by
  classical exact (Ω : Set E).piecewise (extChartAt I α).symm fun _ ↦ α

omit [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E] [I.Boundaryless] in
private lemma openChartInv_of_mem {α : M} {Ω : Opens E} {y : E} (hy : y ∈ (Ω : Set E)) :
    openChartInv (I := I) α Ω y = (extChartAt I α).symm y := by
  classical exact piecewise_eq_of_mem _ _ _ hy

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma measurable_openChartInv [MeasurableSpace E] [BorelSpace E] (α : M) (Ω : Opens E)
    (hΩt : (Ω : Set E) ⊆ (extChartAt I α).target) : Measurable (openChartInv (I := I) α Ω) := by
  classical
  exact ContinuousOn.measurable_piecewise ((continuousOn_extChartAt_symm α).mono hΩt)
    continuousOn_const Ω.isOpen.measurableSet

omit [I.Boundaryless] in
private lemma map_restrict_openChartInv_le [mE : MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (α : M) (Ω : Opens E)
    (hΩt : (Ω : Set E) ⊆ (extChartAt I α).target) {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ (Ω : Set E), m ≤ TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) :
    ∃ Kρ : ℝ≥0∞, Kρ ≠ ⊤ ∧
      (μ.restrict (Ω : Set E)).map (openChartInv (I := I) α Ω) ≤
        Kρ • TauCeti.riemannianVolume I M := by
  have hmE : mE = extChartAtMeasurableSpaceE :=
    BorelSpace.measurable_eq.trans (extChartAtBorelSpaceE.measurable_eq.symm)
  subst hmE
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  obtain ⟨κ, hκeq⟩ : ∃ κ : ℝ≥0, μ = κ • (Module.finBasis ℝ E).addHaar :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨(κ : ℝ≥0∞) * ENNReal.ofReal m⁻¹,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, Measure.le_iff.2 fun s hs ↦ ?_⟩
  have hf := measurable_openChartInv (I := I) α Ω hΩt
  rw [Measure.map_apply hf hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hf hs), hκeq, Measure.restrict_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  rw [setLIntegral_congr_fun Ω.isOpen.measurableSet
    (f := (openChartInv (I := I) α Ω ⁻¹' s).indicator 1)
    (g := fun y ↦ s.indicator 1 ((extChartAt I α).symm y)) fun y hy ↦ by
      dsimp only
      by_cases h : (extChartAt I α).symm y ∈ s
      · rw [Set.indicator_of_mem (by simpa only [mem_preimage, openChartInv_of_mem hy] using h),
          Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (by simpa only [mem_preimage, openChartInv_of_mem hy] using h),
          Set.indicator_of_notMem h]]
  exact TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral (I := I) (M := M) α
    Ω.isOpen hΩt hm hρ (s.indicator 1)

/-- Continuous linear pullback of `w1pSub p` (`1 < p`) onto Euclidean `TauCeti.W1p μ Ω p` on an
open set `Ω` with compact closure inside `(extChartAt I α).target`. -/
lemma exists_chartPullback_clm [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (α : M) (Ω : Opens E) (hΩ_cpt : IsCompact (closure (Ω : Set E)))
    (hΩ_sub : closure (Ω : Set E) ⊆ (extChartAt I α).target) :
    ∃ T : w1pSub (I := I) (M := M) p →L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal p),
      (∀ u : c1Sub (I := I) (M := M),
        TauCeti.W1p.value (T (ofC1ToW1p (I := I) (M := M) (p := p) u))
          =ᵐ[μ.restrict (Ω : Set E)] (fun y ↦ u.val ((extChartAt I α).symm y)) ∧
        TauCeti.W1p.gradient (T (ofC1ToW1p (I := I) (M := M) (p := p) u))
          =ᵐ[μ.restrict (Ω : Set E)]
            (fun y ↦ chartGradientRep (I := I) α y
              (mgradient I u.val ((extChartAt I α).symm y)))) ∧
      (∀ (u : M → ℝ) (g : (x : M) → TangentSpace I x) (w : w1pSub (I := I) (M := M) p),
        w1pValL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M] u →
        w1pGradL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M]
          (fun x ↦ w1pFrame (I := I) (M := M) x (g x)) →
        TauCeti.W1p.value (T w) =ᵐ[μ.restrict (Ω : Set E)]
          (fun y ↦ u ((extChartAt I α).symm y)) ∧
        TauCeti.W1p.gradient (T w) =ᵐ[μ.restrict (Ω : Set E)]
          (fun y ↦ chartGradientRep (I := I) α y (g ((extChartAt I α).symm y)))) := by
  let dV := TauCeti.riemannianVolume I M; let φ := extChartAt I α; let pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hΩ_t : (Ω : Set E) ⊆ φ.target := subset_closure.trans hΩ_sub
  obtain ⟨C_grad, hCgrad0, m_ρ, hmρ, hgrad_bd, hρ_low⟩ :=
    exists_chart_uniform_bounds (I := I) α hΩ_cpt hΩ_sub
  obtain ⟨Kρ, hKρ_ne_top, hmap_le⟩ := map_restrict_openChartInv_le (I := I) (μ := μ) α Ω hΩ_t hmρ
    (fun y hy ↦ hρ_low y (subset_closure hy))
  have hf_meas := measurable_openChartInv (I := I) α Ω hΩ_t
  have hqmp := QuasiMeasurePreserving.of_map_le_smul hf_meas.aemeasurable hmap_le
  let P : Lp ℝ pE dV →L[ℝ] Lp ℝ pE (μ.restrict (Ω : Set E)) :=
    Lp.compOfMapLeSmul ℝ hf_meas.aemeasurable hKρ_ne_top hmap_le
  have hP_ae {f : Lp ℝ pE dV} {F : M → ℝ} (hF : f =ᵐ[dV] F) :
      P f =ᵐ[μ.restrict (Ω : Set E)] fun y ↦ F (φ.symm y) := by
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hf_meas.aemeasurable hKρ_ne_top hmap_le f,
      hqmp.ae_eq_comp hF, ae_restrict_mem Ω.isOpen.measurableSet] with y h1 h2 hy
    simp only [Function.comp_apply, openChartInv_of_mem hy] at h1 h2; exact h1.trans h2
  have hpull_c1 (u : c1Sub (I := I) (M := M)) :
      ∃ U : TauCeti.W1p μ Ω pE,
        TauCeti.W1p.value U =ᵐ[μ.restrict (Ω : Set E)] (fun y ↦ u.val (φ.symm y)) ∧
        TauCeti.W1p.gradient U =ᵐ[μ.restrict (Ω : Set E)]
          (fun y ↦ chartGradientRep (I := I) α y (mgradient I u.val (φ.symm y))) ∧
        ‖U‖ ≤ ‖P‖ * (1 + C_grad) * ‖ofC1W1pJet (I := I) (M := M) (p := p) u‖ := by
    obtain ⟨U, hUv, hUg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := μ) (Omega := Ω) (p := pE) (isOpen_extChartAt_target α)
      ((u.property.comp_contMDiffOn (contMDiffOn_extChartAt_symm α)).contDiffOn)
      hΩ_cpt subset_closure hΩ_sub
    have hUg' : TauCeti.W1p.gradient U =ᵐ[μ.restrict (Ω : Set E)]
        fun y ↦ chartGradientRep (I := I) α y (mgradient I u.val (φ.symm y)) := by
      filter_upwards [hUg, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
      rw [hy, chartGradientRep_mgradient_eq_gradient α u.property (hΩ_t hyΩ)]
    refine ⟨U, hUv, hUg', ?_⟩
    let j := ofC1W1pJet (I := I) (M := M) (p := p) u
    have hval_eq : TauCeti.W1p.value U = P (w1pValL (I := I) (M := M) j) :=
      Lp.ext (hUv.trans (hP_ae (w1pValL_ofC1_ae (p := p) u)).symm)
    have hN_mem : MemLp (fun x ↦ ‖mgradient I u.val x‖) pE dV :=
      (continuous_norm_mgradient u.property).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let N : Lp ℝ pE dV := hN_mem.toLp (p := pE) _
    have hN_norm : ‖N‖ ≤ ‖w1pGradL (I := I) (M := M) j‖ := Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [hN_mem.coeFn_toLp, w1pGradL_ofC1_ae (p := p) u] with x h1 h2
      rw [h1, h2, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]
    have hgrad_le : ‖TauCeti.W1p.gradient U‖ ≤ ‖P (C_grad • N)‖ := Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [hUg', hP_ae ((Lp.coeFn_smul C_grad N).trans
          (hN_mem.coeFn_toLp.mono fun _ hx ↦ by rw [Pi.smul_apply, hx, smul_eq_mul])),
        ae_restrict_mem Ω.isOpen.measurableSet] with y h1 h2 hy
      rw [h1, h2, Real.norm_of_nonneg (mul_nonneg hCgrad0 (norm_nonneg _))]
      exact hgrad_bd y (subset_closure hy) _
    calc ‖U‖ ≤ ‖TauCeti.W1p.value U‖ + ‖TauCeti.W1p.gradient U‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient U
      _ ≤ ‖P‖ * ‖w1pValL (I := I) (M := M) j‖ + ‖P‖ * (C_grad * ‖N‖) := by
          rw [hval_eq]
          refine add_le_add (P.le_opNorm _) (hgrad_le.trans ((P.le_opNorm _).trans_eq ?_))
          rw [norm_smul, Real.norm_of_nonneg hCgrad0]
      _ ≤ ‖P‖ * ‖j‖ + ‖P‖ * (C_grad * ‖j‖) := by
          gcongr
          · exact Lp.norm_le_norm_of_ae_le <| (w1pValL_ae j).mono fun _ hx ↦
              hx ▸ WithLp.norm_fst_le ℝ _
          · exact hN_norm.trans <| Lp.norm_le_norm_of_ae_le <| (w1pGradL_ae j).mono fun _ hx ↦
              hx ▸ WithLp.norm_snd_le ℝ _
      _ = ‖P‖ * (1 + C_grad) * ‖j‖ := by ring
  choose T₀ hT₀v hT₀g hT₀norm using hpull_c1
  let T₀ₗ : c1Sub (I := I) (M := M) →ₗ[ℝ] TauCeti.W1p μ Ω pE :=
    { toFun := T₀
      map_add' u v := TauCeti.W1p.ext_value <| Lp.ext <| by
        rw [map_add]
        filter_upwards [hT₀v (u + v), Lp.coeFn_add (TauCeti.W1p.value (T₀ u))
          (TauCeti.W1p.value (T₀ v)), hT₀v u, hT₀v v] with _ h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; rfl
      map_smul' a u := TauCeti.W1p.ext_value <| Lp.ext <| by
        rw [RingHom.id_apply, map_smul]
        filter_upwards [hT₀v (a • u), Lp.coeFn_smul a (TauCeti.W1p.value (T₀ u)), hT₀v u]
          with _ h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; rfl }
  let T : w1pSub (I := I) (M := M) p →L[ℝ] TauCeti.W1p μ Ω pE :=
    T₀ₗ.extendOfNorm (ofC1ToW1p (I := I) (M := M) (p := p))
  have hT_eq (u : c1Sub (I := I) (M := M)) :
      T (ofC1ToW1p (I := I) (M := M) (p := p) u) = T₀ u :=
    LinearMap.extendOfNorm_eq (denseRange_ofC1ToW1p (I := I) (M := M) (p := p))
      ⟨‖P‖ * (1 + C_grad), hT₀norm⟩ u
  have hT_val : (TauCeti.W1p.value (mu := μ) (Omega := Ω) (p := pE)).comp T =
      P.comp (w1pValL.comp (w1pSub (I := I) (M := M) p).subtypeL) :=
    ContinuousLinearMap.ext fun w ↦
      (denseRange_ofC1ToW1p (I := I) (M := M) (p := p)).induction_on w
        (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
        fun u ↦ Lp.ext <| by
          simp only [ContinuousLinearMap.comp_apply,
            Submodule.coe_subtypeL, Submodule.coe_subtype, hT_eq, coe_ofC1ToW1p]
          exact (hT₀v u).trans (hP_ae (w1pValL_ofC1_ae (p := p) u)).symm
  refine ⟨T, fun u ↦ by rw [hT_eq u]; exact ⟨hT₀v u, hT₀g u⟩, fun u g w hwv hwg ↦ ?_⟩
  refine ⟨by
    have h1 := congrArg (fun L ↦ L w) hT_val
    simp only [ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype] at h1
    rw [h1]; exact hP_ae hwv, ?_⟩
  obtain ⟨_, _, uSeq, huSeq, _, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff ..).mp (hasWeakMGradientLp_of_mem_w1pSub hp w hwv hwg)
  let cSeq (k : ℕ) : c1Sub (I := I) (M := M) := ⟨uSeq k, huSeq k⟩
  have hconv_w : Tendsto (fun k ↦ ofC1ToW1p (I := I) (M := M) (p := p) (cSeq k)) atTop (𝓝 w) :=
    tendsto_subtype_rng.mpr <| tendsto_w1pJet_of_integral_sub hp0
      (wSeq := fun k ↦ ofC1W1pJet (p := p) (cSeq k))
      (fun k ↦ w1pValL_ofC1_ae (p := p) (cSeq k)) (fun k ↦ w1pGradL_ofC1_ae (p := p) (cSeq k))
      hwv hwg hconv_u hconv_g
  have hTg_conv : Tendsto (fun k ↦ TauCeti.W1p.gradient (T₀ (cSeq k)))
      atTop (𝓝 (TauCeti.W1p.gradient (T w))) := by
    have h1 := ((TauCeti.W1p.gradient (mu := μ) (Omega := Ω) (p := pE)).continuous.tendsto
      (T w)).comp ((T.continuous.tendsto w).comp hconv_w)
    exact h1.congr fun k ↦ by simp only [Function.comp_apply, hT_eq]
  obtain ⟨ψ₁, hψ₁, hae_M⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_g hconv_g
  obtain ⟨ψ₂, hψ₂, hae_Ω⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hTg_conv.comp hψ₁.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_M_Ω : ∀ᵐ y ∂μ.restrict (Ω : Set E),
      Tendsto (fun j ↦ ‖mgradient I (uSeq (ψ₁ (ψ₂ j))) (φ.symm y) - g (φ.symm y)‖ ^ p)
        atTop (𝓝 0) := by
    filter_upwards [hqmp.ae hae_M, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    change Tendsto (fun j ↦ ‖mgradient I (uSeq (ψ₁ j)) (openChartInv (I := I) α Ω y) -
      g (openChartInv (I := I) α Ω y)‖ ^ p) atTop (𝓝 0) at hy
    rw [openChartInv_of_mem hyΩ] at hy; exact hy.comp hψ₂.tendsto_atTop
  filter_upwards [hae_Ω, hae_M_Ω, ae_all_iff.mpr fun j ↦ hT₀g (cSeq (ψ₁ (ψ₂ j))),
    ae_restrict_mem Ω.isOpen.measurableSet] with y hyΩ hyM hgall hyΩ_mem
  have hm := tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) hyM
  have hbd (j : ℕ) :
      ‖chartGradientRep (I := I) α y (mgradient I (uSeq (ψ₁ (ψ₂ j))) (φ.symm y)) -
        chartGradientRep (I := I) α y (g (φ.symm y))‖ ≤
        C_grad * ‖mgradient I (uSeq (ψ₁ (ψ₂ j))) (φ.symm y) - g (φ.symm y)‖ := by
    rw [← chartGradientRep_sub]; exact hgrad_bd y (subset_closure hyΩ_mem) _
  exact tendsto_nhds_unique (hyΩ.congr hgall)
    (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) hbd
      (by simpa only [mul_zero] using hm.const_mul C_grad))

/-- **Chart pullback to Euclidean `W^{1,p}`**: if `HasWeakMGradientLp I p u g` (`1 < p`) on a
compact boundaryless Riemannian manifold and `Ω` is an open subset of `E` with compact closure
contained in `(extChartAt I α).target`, then `u ∘ (extChartAt I α).symm` defines an element of
`TauCeti.W1p volume Ω (ENNReal.ofReal p)` whose weak gradient is
`chartGradientRep α · (g ∘ (extChartAt I α).symm)`. -/
theorem HasWeakMGradientLp.exists_w1p_pullback [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (α : M) (Ω : Opens E) (hΩ_cpt : IsCompact (closure (Ω : Set E)))
    (hΩ_sub : closure (Ω : Set E) ⊆ (extChartAt I α).target)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (hg : HasWeakMGradientLp I p u g) :
    ∃ U : TauCeti.W1p (volume : Measure E) Ω (ENNReal.ofReal p),
      TauCeti.W1p.value U =ᵐ[(volume : Measure E).restrict (Ω : Set E)]
        (fun y ↦ u ((extChartAt I α).symm y)) ∧
      TauCeti.W1p.gradient U =ᵐ[(volume : Measure E).restrict (Ω : Set E)]
        (fun y ↦ chartGradientRep (I := I) α y (g ((extChartAt I α).symm y))) := by
  obtain ⟨T, _, hTw⟩ :=
    exists_chartPullback_clm (I := I) (M := M) (μ := volume) hp α Ω hΩ_cpt hΩ_sub
  obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp hg
  exact ⟨T w, hTw u g w hwv hwg⟩

omit [I.Boundaryless] in
/-- On a small coordinate ball `Ω ⊆ (extChartAt I c).target`, the piecewise chart map into `E`
pushes the restricted Riemannian volume forward to a bounded multiple of Haar measure on `Ω`. -/
lemma exists_chartFwd_map_le (c : M) {r : ℝ} (hr : 0 < r)
    (hΩ_t : ball (extChartAt I c c) r ⊆ (extChartAt I c).target)
    {Mρ : ℝ} (hρ : ∀ y ∈ ball (extChartAt I c c) r,
      TauCeti.chartVolumeDensity (I := I) c ((extChartAt I c).symm y) ≤ Mρ) :
    let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
    have _ : BorelSpace E := extChartAtBorelSpaceE
    let φ := extChartAt I c
    let V : Set M := φ.source ∩ φ ⁻¹' ball (φ c) r
    ∃ chartFwd : M → E,
      IsOpen V ∧ c ∈ V ∧ (∀ x ∈ V, chartFwd x = φ x) ∧ Measurable chartFwd ∧
      ((TauCeti.riemannianVolume I M).restrict V).map chartFwd ≤
        ENNReal.ofReal Mρ • (Module.finBasis ℝ E).addHaar.restrict (ball (φ c) r) := by
  classical
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  have _ : BorelSpace E := extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar; let dV := TauCeti.riemannianVolume I M
  let φ := extChartAt I c; let V : Set M := φ.source ∩ φ ⁻¹' ball (φ c) r
  have hV_open : IsOpen V := isOpen_extChartAt_preimage' c isOpen_ball
  let chartFwd : M → E := V.piecewise φ (fun _ ↦ φ c)
  have hfwd_meas : Measurable chartFwd := ContinuousOn.measurable_piecewise
    ((continuousOn_extChartAt c).mono inter_subset_left) continuousOn_const hV_open.measurableSet
  refine ⟨chartFwd, hV_open, ⟨mem_extChartAt_source c, mem_ball_self hr⟩,
    fun _ hx ↦ piecewise_eq_of_mem _ _ _ hx, hfwd_meas, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [Measure.map_apply hfwd_meas hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hfwd_meas hs)]
  calc ∫⁻ x in V, (chartFwd ⁻¹' s).indicator 1 x ∂dV
      = ∫⁻ x in V, s.indicator 1 (φ x) ∂dV := setLIntegral_congr_fun hV_open.measurableSet
          fun x hx ↦ by
            by_cases h : φ x ∈ s
            · rw [Set.indicator_of_mem (by
                simpa only [mem_preimage, chartFwd, piecewise_eq_of_mem _ _ _ hx] using h),
                Set.indicator_of_mem h]; rfl
            · rw [Set.indicator_of_notMem (by
                simpa only [mem_preimage, chartFwd, piecewise_eq_of_mem _ _ _ hx] using h),
                Set.indicator_of_notMem h]
    _ = ∫⁻ y in ball (φ c) r, ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) c (φ.symm y)) *
          s.indicator 1 (φ (φ.symm y)) ∂μ :=
        TauCeti.setLIntegral_riemannianVolume_inter_preimage c isOpen_ball hΩ_t _
    _ ≤ ∫⁻ y in ball (φ c) r, ENNReal.ofReal Mρ * s.indicator 1 y ∂μ :=
        setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦ by
          rw [φ.right_inv (hΩ_t hy)]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hρ y hy)) bot_le
    _ = ENNReal.ofReal Mρ * ∫⁻ y in ball (φ c) r, s.indicator 1 y ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma ae_of_chart_ball {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {P : M → Prop}
    (hloc : ∀ c : M,
      let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
      have _ : BorelSpace E := extChartAtBorelSpaceE
      let μ := (Module.finBasis ℝ E).addHaar
      ∀ (Ω : Opens E)
        (T : w1pSub (I := I) (M := M) p →L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal p)),
        (Ω : Set E) ⊆ (extChartAt I c).target →
        (∀ (u : M → ℝ) (g : (x : M) → TangentSpace I x) (w : w1pSub (I := I) (M := M) p),
          w1pValL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M] u →
          w1pGradL (I := I) (M := M) w.val =ᵐ[TauCeti.riemannianVolume I M]
            (fun x ↦ w1pFrame (I := I) (M := M) x (g x)) →
          TauCeti.W1p.value (T w) =ᵐ[μ.restrict (Ω : Set E)]
            (fun y ↦ u ((extChartAt I c).symm y)) ∧
          TauCeti.W1p.gradient (T w) =ᵐ[μ.restrict (Ω : Set E)]
            (fun y ↦ chartGradientRep (I := I) c y (g ((extChartAt I c).symm y)))) →
        ∀ᵐ y ∂μ.restrict (Ω : Set E), P ((extChartAt I c).symm y)) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), P x := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  have _ : BorelSpace E := extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar
  have hcov (c : M) : ∃ V : Set M, IsOpen V ∧ c ∈ V ∧
      ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict V, P x := by
    let φ := extChartAt I c
    obtain ⟨_, _, r, hr, hrt, hball⟩ :=
      exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) c
    let Ω : Opens E := ⟨ball (φ c) (r / 2), isOpen_ball⟩
    have hΩ_sub : closure (Ω : Set E) ⊆ φ.target :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
        ((closedBall_subset_ball (half_lt_self hr)).trans hrt)
    have hΩ_cpt : IsCompact (closure (Ω : Set E)) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    have hΩ_t : (Ω : Set E) ⊆ φ.target := subset_closure.trans hΩ_sub
    obtain ⟨T, _, hTw⟩ := exists_chartPullback_clm (I := I) (M := M) (μ := μ) hp c Ω hΩ_cpt hΩ_sub
    obtain ⟨chartFwd, hV_open, hcV, hfwd, hmeas, hmap⟩ := exists_chartFwd_map_le (I := I) c
      (half_pos hr) hΩ_t fun y hy ↦ (hball y (ball_subset_ball (by linarith) hy)).2.2.le
    refine ⟨_, hV_open, hcV, ?_⟩
    filter_upwards [(QuasiMeasurePreserving.of_map_le_smul hmeas.aemeasurable hmap).ae
        (hloc c Ω T hΩ_t hTw), ae_restrict_mem hV_open.measurableSet] with x hx hmem
    rwa [hfwd x hmem, φ.left_inv hmem.1] at hx
  choose V hV_open hcV hV_ae using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun c _ ↦ mem_iUnion.mpr ⟨c, hcV c⟩)
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    ((measure_biUnion_null_iff s.countable_toSet).mpr fun c _ ↦ by
      have h1 := hV_ae c
      rwa [MeasureTheory.ae_iff, Measure.restrict_apply' (hV_open c).measurableSet, inter_comm]
        at h1)
  rcases mem_iUnion₂.mp (hs (mem_univ x)) with ⟨c, hcs, hxc⟩
  exact mem_iUnion₂.mpr ⟨c, hcs, hxc, hx⟩

/-- **Almost-everywhere uniqueness of weak gradients**: on a compact boundaryless Riemannian
manifold, any two weak `W^{1,p}` gradients (`1 < p`) of the same function `u` agree almost
everywhere with respect to Riemannian volume. -/
theorem HasWeakMGradientLp.ae_eq_gradient {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace I x}
    (h₁ : HasWeakMGradientLp I p u g₁) (h₂ : HasWeakMGradientLp I p u g₂) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), g₁ x = g₂ x := by
  let _ := fact_one_le_ofReal hp
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  have _ : BorelSpace E := extChartAtBorelSpaceE
  refine ae_of_chart_ball (I := I) (M := M) hp fun c Ω T hΩ_t hTw ↦ ?_
  obtain ⟨w₁, hwv₁, hwg₁⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp h₁
  obtain ⟨w₂, hwv₂, hwg₂⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp h₂
  obtain ⟨hU1v, hU1g⟩ := hTw u g₁ w₁ hwv₁ hwg₁; obtain ⟨hU2v, hU2g⟩ := hTw u g₂ w₂ hwv₂ hwg₂
  have hUeq : T w₁ = T w₂ := TauCeti.W1p.ext_value (Lp.ext (hU1v.trans hU2v.symm))
  filter_upwards [hU1g, hU2g, ae_restrict_mem Ω.isOpen.measurableSet] with y hy1 hy2 hyΩ
  rw [hUeq] at hy1; exact chartGradientRep_injective c (hΩ_t hyΩ) (hy1.symm.trans hy2)

/-! ### 3. Stampacchia zero-level-set lemma and lattice truncations (`posPart`, `negPart`, `abs`) -/

/-- **Stampacchia level-set lemma on compact boundaryless Riemannian manifolds**: if
`HasWeakMGradientLp I p u g` (`1 < p`), then `g x = 0` for almost every `x` with `u x = 0`. -/
theorem HasWeakMGradientLp.ae_eq_zero_of_eq_zero {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), u x = 0 → g x = 0 := by
  let _ := fact_one_le_ofReal hp
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  have _ : BorelSpace E := extChartAtBorelSpaceE
  refine ae_of_chart_ball (I := I) (M := M) hp fun c Ω T hΩ_t hTw ↦ ?_
  obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp h
  obtain ⟨hUv, hUg⟩ := hTw u g w hwv hwg
  filter_upwards [hUv, hUg, TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofReal_ne_top
      (T w) 0, ae_restrict_mem Ω.isOpen.measurableSet] with y hyv hyg hlev hyΩ hu0
  exact chartGradientRep_injective c (hΩ_t hyΩ)
    (by rw [chartGradientRep_zero, ← hyg, hlev (hyv.trans hu0)])

private def smoothPosPart (ε t : ℝ) : ℝ := if t ≤ 0 then 0 else Real.sqrt (t ^ 2 + ε ^ 2) - ε

private def smoothPosPartDeriv (ε t : ℝ) : ℝ := if t ≤ 0 then 0 else t / Real.sqrt (t ^ 2 + ε ^ 2)

private lemma hasDerivAt_smoothPosPart {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothPosPart ε) (smoothPosPartDeriv ε t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [smoothPosPartDeriv, ht.le, ite_true]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.mem_of_superset (Iio_mem_nhds ht) fun s hs ↦ by simp [smoothPosPart, hs.le]
  · simp only [smoothPosPartDeriv, le_rfl, ite_true, hasDerivAt_iff_isLittleO_nhds_zero, zero_add,
      smoothPosPart, sub_zero, smul_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos hc hε)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hs0 : s ≤ 0
    · simp only [hs0, ite_true, abs_zero]; positivity
    · simp only [hs0, ite_false]
      have hpos : 0 < Real.sqrt (s ^ 2 + ε ^ 2) + ε := by positivity
      have hsq : Real.sqrt (s ^ 2 + ε ^ 2) - ε = s ^ 2 / (Real.sqrt (s ^ 2 + ε ^ 2) + ε) := by
        field_simp [hpos.ne']; nlinarith [Real.sq_sqrt (show 0 ≤ s ^ 2 + ε ^ 2 by positivity)]
      rw [hsq, abs_div, abs_of_nonneg (sq_nonneg s), abs_of_pos hpos]
      calc s ^ 2 / (Real.sqrt (s ^ 2 + ε ^ 2) + ε) ≤ s ^ 2 / ε :=
            div_le_div_of_nonneg_left (sq_nonneg s) hε (le_add_of_nonneg_left (Real.sqrt_nonneg _))
        _ = (|s| / ε) * |s| := by rw [← sq_abs s]; ring
        _ ≤ c * |s| := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mpr hs.le) (abs_nonneg s)
  · simp only [smoothPosPartDeriv, not_le.mpr ht, ite_false]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + ε ^ 2) - ε)
        ((2 * t ^ (2 - 1)) / (2 * Real.sqrt (t ^ 2 + ε ^ 2))) t := by
      simpa only [add_zero, sub_zero, Nat.cast_ofNat] using
        (((hasDerivAt_pow 2 t).add_const (ε ^ 2)).sqrt (by positivity)).sub_const ε
    exact (hd.congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one]; field_simp)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦ by simp [smoothPosPart, not_le.mpr hs])

private lemma contDiff_smoothPosPart {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (smoothPosPart ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothPosPart hε t).differentiableAt, ?_⟩
  rw [show deriv (smoothPosPart ε) = smoothPosPartDeriv ε from
    funext fun t ↦ (hasDerivAt_smoothPosPart hε t).deriv]
  refine (Continuous.div (f := fun t : ℝ ↦ max t 0) (g := fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε ^ 2))
    (continuous_id.max continuous_const) (((continuous_pow 2).add continuous_const).sqrt)
    (fun _ ↦ by positivity)).congr fun t ↦ ?_
  by_cases ht : t ≤ 0
  · simp [smoothPosPartDeriv, ht]
  · simp [smoothPosPartDeriv, ht, max_eq_left (le_of_not_ge ht)]

private lemma smoothPosPart_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |smoothPosPart ε t - max t 0| ≤ ε ∧ 0 ≤ smoothPosPartDeriv ε t ∧
      smoothPosPartDeriv ε t ≤ 1 := by
  by_cases ht : t ≤ 0
  · simp [smoothPosPart, smoothPosPartDeriv, ht, hε.le]
  · have ht0 : 0 < t := lt_of_not_ge ht
    have hle : t ≤ Real.sqrt (t ^ 2 + ε ^ 2) :=
      (Real.sqrt_sq ht0.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
    have hge : Real.sqrt (t ^ 2 + ε ^ 2) ≤ t + ε :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    refine ⟨?_, by simp only [smoothPosPartDeriv, ht, ite_false]; positivity,
      by simp only [smoothPosPartDeriv, ht, ite_false]; exact (div_le_one (by positivity)).mpr hle⟩
    simp only [smoothPosPart, ht, ite_false, max_eq_left ht0.le]
    rw [abs_le]; constructor <;> linarith

/-- **Positive-part truncation in `W^{1,p}(M)`**: if `HasWeakMGradientLp I p u g` (`1 < p`) on a
compact boundaryless Riemannian manifold, then `max (u ·) 0` belongs to `W^{1,p}(M)` with weak
gradient `fun x ↦ if 0 < u x then g x else 0`. -/
theorem HasWeakMGradientLp.posPart {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    HasWeakMGradientLp I p (fun x ↦ max (u x) 0) (fun x ↦ if 0 < u x then g x else 0) := by
  set dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hu_lp, _, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff ..).mp h
  obtain ⟨ψ, hψ, hae⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint_u hconv_u
  have hae_u : ∀ᵐ x ∂dV, Tendsto (fun j ↦ uSeq (ψ j) x) atTop (𝓝 (u x)) :=
    hae.mono fun _ hx ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) (by simpa [Real.norm_eq_abs])
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by positivity
  let vSeq (j : ℕ) (x : M) : ℝ := smoothPosPart (ε j) (uSeq (ψ j) x)
  have hv_c1 (j : ℕ) : ContMDiff I 𝓘(ℝ) 1 (vSeq j) :=
    ((contDiff_smoothPosPart (hε j)).contMDiff).comp (huSeq (ψ j))
  have hv_grad (j : ℕ) (x : M) : mgradient I (vSeq j) x =
      smoothPosPartDeriv (ε j) (uSeq (ψ j) x) • mgradient I (uSeq (ψ j)) x :=
    mgradient_comp_hasDerivAt (hasDerivAt_smoothPosPart (hε j) (uSeq (ψ j) x))
      ((huSeq (ψ j)).mdifferentiable one_ne_zero x)
  let gPos (x : M) : TangentSpace I x := if 0 < u x then g x else 0
  have hbd_u (j : ℕ) (x : M) :
      |vSeq j x - max (u x) 0| ^ p ≤ (2 : ℝ) ^ p * (ε j ^ p + |uSeq (ψ j) x - u x| ^ p) := by
    have htri := abs_add_le (vSeq j x - max (uSeq (ψ j) x) 0) (max (uSeq (ψ j) x) 0 - max (u x) 0)
    rw [sub_add_sub_cancel] at htri
    exact (Real.rpow_le_rpow (abs_nonneg _) (htri.trans (add_le_add
      (smoothPosPart_bounds (hε j) (uSeq (ψ j) x)).1 (abs_max_sub_max_le_abs _ _ _)))
      hp0.le).trans (add_rpow_le_two_rpow_mul hp0 (hε j).le (abs_nonneg _))
  have hint_vu (j : ℕ) : Integrable (fun x ↦ |vSeq j x - max (u x) 0| ^ p) dV := by
    have hm2 : AEStronglyMeasurable (fun x ↦ max (u x) (0 : ℝ)) dV :=
      hu_lp.aestronglyMeasurable.sup aestronglyMeasurable_const
    have hmeas : AEStronglyMeasurable (fun x ↦ |vSeq j x - max (u x) 0| ^ p) dV := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((((hv_c1 j).continuous.aestronglyMeasurable.sub hm2).norm).aemeasurable.pow_const
          p).aestronglyMeasurable
    exact (((integrable_const (ε j ^ p)).add (hint_u (ψ j))).const_mul _).mono' hmeas
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]; exact hbd_u j x)
  let cDiff (j : ℕ) (x : M) : ℝ :=
    smoothPosPartDeriv (ε j) (uSeq (ψ j) x) - if 0 < u x then 1 else 0
  have hbd_g (j : ℕ) (x : M) : ‖mgradient I (vSeq j) x - gPos x‖ ^ p ≤
      (2 : ℝ) ^ p * (‖mgradient I (uSeq (ψ j)) x - g x‖ ^ p + |cDiff j x| ^ p * ‖g x‖ ^ p) := by
    have ⟨_, h0, h1⟩ := smoothPosPart_bounds (hε j) (uSeq (ψ j) x)
    have hpt : ‖mgradient I (vSeq j) x - gPos x‖ ≤
        ‖mgradient I (uSeq (ψ j)) x - g x‖ + |cDiff j x| * ‖g x‖ := by
      rw [show mgradient I (vSeq j) x - gPos x =
          smoothPosPartDeriv (ε j) (uSeq (ψ j) x) • (mgradient I (uSeq (ψ j)) x - g x) +
            cDiff j x • g x from by
        rw [hv_grad j x]; by_cases hux : 0 < u x <;> simp [gPos, cDiff, hux, smul_sub, sub_smul]]
      refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs]))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    exact (Real.rpow_le_rpow (norm_nonneg _) hpt hp0.le).trans
      ((add_rpow_le_two_rpow_mul hp0 (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))).trans_eq (by
        rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]))
  have hcDiff_le (j : ℕ) (x : M) : |cDiff j x| ≤ 1 := by
    have ⟨_, h0, h1⟩ := smoothPosPart_bounds (hε j) (uSeq (ψ j) x)
    rw [abs_le]; by_cases hux : 0 < u x <;> simp [cDiff, hux] <;> constructor <;> linarith
  have hcDiff_meas (j : ℕ) : AEStronglyMeasurable (cDiff j) dV := by
    have h1 : Continuous (fun x ↦ smoothPosPartDeriv (ε j) (uSeq (ψ j) x)) :=
      (((contDiff_smoothPosPart (hε j)).continuous_deriv le_rfl).comp
        (huSeq (ψ j)).continuous).congr fun x ↦ (hasDerivAt_smoothPosPart (hε j) _).deriv
    exact h1.aestronglyMeasurable.sub <| ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀
        (hu_lp.aestronglyMeasurable.aemeasurable.nullMeasurable
          (measurableSet_Ioi (a := (0 : ℝ))))).congr
      (Eventually.of_forall fun x ↦ by by_cases hx : 0 < u x <;> simp [hx])
  have hdom_g : Integrable (fun x ↦ ‖g x‖ ^ p) dV := h.integrable_norm_rpow hp0
  have hmid_bd (j : ℕ) (x : M) : ‖|cDiff j x| ^ p * ‖g x‖ ^ p‖ ≤ ‖g x‖ ^ p := by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) p))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) p)
      ((Real.rpow_le_rpow (abs_nonneg _) (hcDiff_le j x) hp0.le).trans_eq (Real.one_rpow p))
  have hint_mid (j : ℕ) : Integrable (fun x ↦ |cDiff j x| ^ p * ‖g x‖ ^ p) dV :=
    hdom_g.mono' ((((hcDiff_meas j).norm.aemeasurable.pow_const p).aestronglyMeasurable.mul
      hdom_g.aestronglyMeasurable).congr (by filter_upwards with x; simp [Real.norm_eq_abs]))
      (Eventually.of_forall (hmid_bd j))
  have hint_vg (j : ℕ) : Integrable (fun x ↦ ‖mgradient I (vSeq j) x - gPos x‖ ^ p) dV := by
    have hgPos_meas : AEStronglyMeasurable (fun x ↦ w1pFrame (I := I) (M := M) x (gPos x)) dV := by
      rw [show (fun x ↦ w1pFrame (I := I) (M := M) x (gPos x)) =
          {y | 0 < u y}.indicator (fun y ↦ w1pFrame (I := I) (M := M) y (g y)) from by
        ext x; by_cases hx : 0 < u x <;> simp [gPos, hx]]
      exact (aestronglyMeasurable_w1pFrame_of_hasWeakMGradientLp hp h).indicator₀
        (hu_lp.aestronglyMeasurable.aemeasurable.nullMeasurable (measurableSet_Ioi (a := (0 : ℝ))))
    have hmeas : AEStronglyMeasurable (fun x ↦ ‖mgradient I (vSeq j) x - gPos x‖ ^ p) dV := by
      refine ((((aestronglyMeasurable_w1pFrame_mgradient (hv_c1 j)).sub
          hgPos_meas).norm.aemeasurable.pow_const p).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ ?_)
      change ‖w1pFrame x (mgradient I (vSeq j) x) - w1pFrame x (gPos x)‖ ^ p = _
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (((hint_g (ψ j)).add (hint_mid j)).const_mul _).mono' hmeas
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hbd_g j x)
  have hmid_zero : Tendsto (fun j ↦ ∫ x, |cDiff j x| ^ p * ‖g x‖ ^ p ∂dV) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ p)
      (fun j ↦ (hint_mid j).aestronglyMeasurable) hdom_g
      (fun j ↦ Eventually.of_forall (hmid_bd j)) (by
        filter_upwards [hae_u, h.ae_eq_zero_of_eq_zero hp] with x hx hzero
        rcases lt_trichotomy (u x) 0 with hlt | heq | hgt
        · refine tendsto_const_nhds.congr' ((hx.eventually (Iio_mem_nhds hlt)).mono fun j hj ↦ ?_)
          change 0 = |cDiff j x| ^ p * ‖g x‖ ^ p
          simp [cDiff, not_lt.mpr hlt.le, smoothPosPartDeriv, hj.le, Real.zero_rpow hp0.ne']
        · refine tendsto_const_nhds.congr fun j ↦ ?_
          rw [hzero heq, norm_zero, Real.zero_rpow hp0.ne', mul_zero]
        · have hden : Tendsto (fun j ↦ Real.sqrt (uSeq (ψ j) x ^ 2 + ε j ^ 2)) atTop
              (𝓝 (Real.sqrt (u x ^ 2 + 0 ^ 2))) :=
            ((hx.pow 2).add (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2)).sqrt
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hgt.le] at hden
          have hdiv := (hx.div hden hgt.ne').sub_const (1 : ℝ)
          rw [div_self hgt.ne', sub_self] at hdiv
          have hpt : Tendsto (fun j ↦ cDiff j x) atTop (𝓝 0) :=
            hdiv.congr' ((hx.eventually (Ioi_mem_nhds hgt)).mono fun j hj ↦ by
              simp [cDiff, hgt, smoothPosPartDeriv, not_le.mpr hj])
          simpa [Real.zero_rpow hp0.ne'] using
            (hpt.abs.rpow_const (Or.inr hp0.le)).mul_const (‖g x‖ ^ p))
    simpa only [integral_zero] using hlim
  refine hasWeakMGradientLp_of_tendsto hp (fun j ↦ hasWeakMGradientLp_of_contMDiff hp0 (hv_c1 j))
    hint_vu hint_vg ?_ ?_
  · have hεp : Tendsto (fun j ↦ ε j ^ p * dV.real Set.univ) atTop (𝓝 0) := by
      simpa [ε, one_div, Real.zero_rpow hp0.ne'] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const (Or.inr hp0.le)).mul_const
          (dV.real Set.univ)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (fun j ↦ ?_) (by simpa only [add_zero, mul_zero] using
        (hεp.add (hconv_u.comp hψ.tendsto_atTop)).const_mul ((2 : ℝ) ^ p))
    refine (integral_mono (hint_vu j) (((integrable_const (ε j ^ p)).add
        (hint_u (ψ j))).const_mul ((2 : ℝ) ^ p)) (hbd_u j)).trans_eq ?_
    rw [integral_const_mul]; congr 1
    exact (integral_add (integrable_const _) (hint_u (ψ j))).trans
      (by rw [integral_const, smul_eq_mul, mul_comm]; rfl)
  · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (fun j ↦ ?_) (by simpa only [add_zero, mul_zero] using
        ((hconv_g.comp hψ.tendsto_atTop).add hmid_zero).const_mul ((2 : ℝ) ^ p))
    refine (integral_mono (hint_vg j) (((hint_g (ψ j)).add (hint_mid j)).const_mul
        ((2 : ℝ) ^ p)) (hbd_g j)).trans_eq ?_
    rw [integral_const_mul]; exact congrArg _ (integral_add (hint_g (ψ j)) (hint_mid j))

/-- **Negative-part truncation in `W^{1,p}(M)`**: if `HasWeakMGradientLp I p u g` (`1 < p`), then
`max (-u ·) 0` belongs to `W^{1,p}(M)` with weak gradient `fun x ↦ if u x < 0 then -g x else 0`. -/
theorem HasWeakMGradientLp.negPart {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    HasWeakMGradientLp I p (fun x ↦ max (-u x) 0) (fun x ↦ if u x < 0 then -g x else 0) := by
  refine hasWeakMGradientLp_congr_ae hp ((hasWeakMGradientLp_neg h).posPart hp) EventuallyEq.rfl
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : u x < 0
  · simp [hx, neg_pos.mpr hx]
  · simp [hx, show ¬(0 < -u x) from not_lt.mpr (neg_nonpos.mpr (not_lt.mp hx))]

/-- **Absolute value in `W^{1,p}(M)`**: if `HasWeakMGradientLp I p u g` (`1 < p`), then `|u|`
belongs to `W^{1,p}(M)` with weak gradient `TauCeti.realSign (u ·) • g ·`. -/
theorem HasWeakMGradientLp.abs {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    HasWeakMGradientLp I p (fun x ↦ |u x|) (fun x ↦ TauCeti.realSign (u x) • g x) := by
  refine hasWeakMGradientLp_congr_ae hp (hasWeakMGradientLp_add hp (h.posPart hp) (h.negPart hp))
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · change max (u x) 0 + max (-u x) 0 = |u x|
    rcases le_or_gt 0 (u x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
    · rw [max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le), zero_add, abs_of_neg hx]
  · change (if 0 < u x then g x else 0) + (if u x < 0 then -g x else 0) =
      TauCeti.realSign (u x) • g x
    rcases lt_trichotomy (u x) 0 with hlt | heq | hgt
    · simp [not_lt.mpr hlt.le, hlt, TauCeti.realSign_of_neg hlt]
    · simp [heq, TauCeti.realSign_zero]
    · simp [hgt, not_lt.mpr hgt.le, TauCeti.realSign_of_pos hgt]

/-- Almost everywhere, the weak gradient of `|u|` has the same pointwise norm as `g`. -/
theorem HasWeakMGradientLp.ae_norm_abs_gradient_eq {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), ‖TauCeti.realSign (u x) • g x‖ = ‖g x‖ := by
  filter_upwards [h.ae_eq_zero_of_eq_zero hp] with x hz
  rw [norm_smul, Real.norm_eq_abs]
  rcases lt_trichotomy (u x) 0 with hlt | heq | hgt
  · rw [TauCeti.realSign_of_neg hlt, _root_.abs_neg, abs_one, one_mul]
  · rw [hz heq, norm_zero, mul_zero]
  · rw [TauCeti.realSign_of_pos hgt, abs_one, one_mul]

/-- Almost everywhere, the `p`-th power gradient energies of `u⁺` and `u⁻` sum to `‖g x‖ ^ p`. -/
theorem HasWeakMGradientLp.ae_norm_posPart_add_negPart_rpow {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M),
      ‖if 0 < u x then g x else 0‖ ^ p + ‖if u x < 0 then -g x else 0‖ ^ p = ‖g x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  filter_upwards [h.ae_eq_zero_of_eq_zero hp] with x hz
  rcases lt_trichotomy (u x) 0 with hlt | heq | hgt
  · simp [not_lt.mpr hlt.le, hlt, Real.zero_rpow hp0.ne']
  · simp [heq, hz heq, Real.zero_rpow hp0.ne']
  · simp [hgt, not_lt.mpr hgt.le, Real.zero_rpow hp0.ne']

end BoundarylessSobolev
end TauCeti.Manifold
end
