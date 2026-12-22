/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.ComplexSobolevCalculus

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Topology.Sets.Opens

/-!
# Complex Sobolev Exponent Monotonicity, Ball Embeddings, and Local Morrey Regularity

This module proves finite-measure exponent monotonicity for complex Sobolev spaces `ComplexWkp`,
zero-trace subspaces `complexWkp0Submodule`, Dirichlet trace predicates `HasZeroDirichletTraceM`,
and local Sobolev classes `MemComplexWkpLoc`; establishes the higher-order Gagliardo–Nirenberg–
Sobolev `L^q` embedding on Euclidean balls (`exists_ballComplexSobolevLpEmbeddingL`,
`memLp_weakMultiDeriv_ball_of_lt_dim`); and proves the subcritical and supercritical local Sobolev
`L^q` embeddings (`MemComplexWkpLoc.memComplexLpLoc_of_subcritical`,
`MemComplexWkpLoc.memComplexLpLoc_of_supercritical`) together with the higher-order local Morrey–
Hölder regularity theorem (`MemComplexWkpLoc.memComplexCkHolderLoc_of_morrey`) under standard Lean
axioms.

## Main declarations

* `HigherOrderElliptic.complexWkpMonoExpL`,
  `HigherOrderElliptic.toLp_complexWkpMonoExpL_ae`,
  `HigherOrderElliptic.complexWkpMonoExpL_ofComplexTestFunction`,
  `HigherOrderElliptic.complexWkpMonoExpL_mem_complexWkp0Submodule`,
  `HigherOrderElliptic.lowerOrderLe_complexWkpMonoExpL`,
  `HigherOrderElliptic.HasZeroDirichletTraceM.complexWkpMonoExpL`,
  `HigherOrderElliptic.MemComplexWkpLoc.mono_exponent`.
* `HigherOrderElliptic.exists_ballComplexSobolevLpEmbeddingL`,
  `HigherOrderElliptic.memLp_weakMultiDeriv_ball_of_lt_dim`.
* `HigherOrderElliptic.MemComplexWkpLoc.memComplexLpLoc_of_subcritical`,
  `HigherOrderElliptic.MemComplexWkpLoc.memComplexLpLoc_of_supercritical`,
  `HigherOrderElliptic.MemComplexWkpLoc.memComplexCkHolderLoc_of_morrey`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Finite-Measure Exponent Monotonicity for `ComplexWkp` and `MemComplexWkpLoc` -/

section ExponentMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Opens E}

private def wkpMonoExpL (hU : μ U ≠ ⊤) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (k : ℕ) : TauCeti.Wkp μ U p k →L[ℝ] TauCeti.Wkp μ U q k :=
  have : IsFiniteMeasure (μ.restrict (U : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.lt_top⟩
  Wkp.ofExponentLEL hqp k

private lemma value_wkpMonoExpL_ae (hU : μ U ≠ ⊤) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (k : ℕ) (u : TauCeti.Wkp μ U p k) :
    (Wkp.value k (wkpMonoExpL hU hqp k u) : E → ℝ) =ᵐ[μ.restrict U] Wkp.value k u :=
  have : IsFiniteMeasure (μ.restrict (U : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.lt_top⟩
  Wkp.value_ofExponentLEL_ae hqp k u

/-- Continuous `ℂ`-linear exponent-lowering inclusion `W^{k, p}(U, μ; ℂ) →L[ℂ] W^{k, q}(U, μ; ℂ)`
for `1 ≤ q ≤ p ≤ ∞` on a finite-measure open set `U`. -/
def complexWkpMonoExpL (hU : μ U ≠ ⊤) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (k : ℕ) : ComplexWkp μ U p k →L[ℂ] ComplexWkp μ U q k :=
  (wkpMonoExpL hU hqp k).complexify

/-- `complexWkpMonoExpL` preserves the underlying `L^p` / `L^q` value almost everywhere on `U`. -/
theorem toLp_complexWkpMonoExpL_ae (hU : μ U ≠ ⊤) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (k : ℕ) (u : ComplexWkp μ U p k) :
    (ComplexWkp.toLp (complexWkpMonoExpL hU hqp k u) : E → ℂ) =ᵐ[μ.restrict U]
      ComplexWkp.toLp u := by
  filter_upwards [ComplexWkp.toLp_ae_eq (complexWkpMonoExpL hU hqp k u),
    ComplexWkp.toLp_ae_eq u, value_wkpMonoExpL_ae hU hqp k u.re,
    value_wkpMonoExpL_ae hU hqp k u.im] with x h1 h2 hre him
  rw [h1, h2]
  simp only [complexWkpMonoExpL, ContinuousLinearMap.complexify_apply_re,
    ContinuousLinearMap.complexify_apply_im]
  rw [hre, him]

/-- `complexWkpMonoExpL` commutes with the canonical embedding of complex test functions. -/
@[simp]
theorem complexWkpMonoExpL_ofComplexTestFunction (hU : μ U ≠ ⊤) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hqp : q ≤ p) (k : ℕ) (φ : 𝓓(U, ℂ)) :
    complexWkpMonoExpL hU hqp k (ComplexWkp.ofComplexTestFunction k φ) =
      ComplexWkp.ofComplexTestFunction k φ := by
  apply ComplexWkp.toLp_injective
  apply Lp.ext
  exact (toLp_complexWkpMonoExpL_ae hU hqp k _).trans
    ((ComplexWkp.toLp_ofComplexTestFunction_ae k φ).trans
      (ComplexWkp.toLp_ofComplexTestFunction_ae k φ).symm)

/-- `complexWkpMonoExpL` maps `W^{k, p}_0(U, μ; ℂ)` into `W^{k, q}_0(U, μ; ℂ)`. -/
theorem complexWkpMonoExpL_mem_complexWkp0Submodule (hU : μ U ≠ ⊤) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) {k : ℕ} {u : ComplexWkp μ U p k}
    (hu : u ∈ complexWkp0Submodule μ U p k) :
    complexWkpMonoExpL hU hqp k u ∈ complexWkp0Submodule μ U q k := by
  have hcl : u ∈ closure (Set.range
      (ComplexWkp.ofComplexTestFunction (μ := μ) (Ω := U) (p := p) k)) := by
    rwa [← complexWkp0Submodule_eq_closure_range]
  have hsub : closure (Set.range
      (ComplexWkp.ofComplexTestFunction (μ := μ) (Ω := U) (p := p) k)) ⊆
      complexWkpMonoExpL hU hqp k ⁻¹'
        (complexWkp0Submodule μ U q k : Set (ComplexWkp μ U q k)) :=
    closure_minimal
      (Set.range_subset_iff.2 fun φ ↦ by
        change complexWkpMonoExpL hU hqp k (ComplexWkp.ofComplexTestFunction k φ) ∈
          complexWkp0Submodule μ U q k
        rw [complexWkpMonoExpL_ofComplexTestFunction]
        exact ofComplexTestFunction_mem_complexWkp0Submodule k φ)
      ((complexWkp0Submodule μ U q k).isClosed.preimage (complexWkpMonoExpL hU hqp k).continuous)
  exact hsub hcl

/-- `complexWkpMonoExpL` commutes with lower-order Sobolev projections `ComplexWkp.lowerOrderLe`. -/
theorem lowerOrderLe_complexWkpMonoExpL (hU : μ U ≠ ⊤) {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hqp : q ≤ p) {m k : ℕ} (hmk : m ≤ k) (u : ComplexWkp μ U p k) :
    ComplexWkp.lowerOrderLe hmk (complexWkpMonoExpL hU hqp k u) =
      complexWkpMonoExpL hU hqp m (ComplexWkp.lowerOrderLe hmk u) := by
  apply ComplexWkp.toLp_injective
  apply Lp.ext
  rw [ComplexWkp.toLp_lowerOrderLe]
  exact (toLp_complexWkpMonoExpL_ae hU hqp k u).trans
    ((ComplexWkp.toLp_lowerOrderLe hmk u).symm ▸ (toLp_complexWkpMonoExpL_ae hU hqp m _).symm)

/-- `complexWkpMonoExpL` preserves zero Dirichlet traces of order `m ≤ k`. -/
theorem HasZeroDirichletTraceM.complexWkpMonoExpL {k m : ℕ} {hmk : m ≤ k}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : ComplexWkp μ U p k}
    (hu : HasZeroDirichletTraceM m hmk u) (hU : μ U ≠ ⊤) (hqp : q ≤ p) :
    HasZeroDirichletTraceM m hmk (HigherOrderElliptic.complexWkpMonoExpL hU hqp k u) := by
  rw [hasZeroDirichletTraceM_def, lowerOrderLe_complexWkpMonoExpL]
  exact complexWkpMonoExpL_mem_complexWkp0Submodule hU hqp hu

end ExponentMonotonicity

/-- Local Sobolev exponent monotonicity: `W^{k, p}_loc(Ω; ℂ) ⊆ W^{k, q}_loc(Ω; ℂ)` for
`1 ≤ q ≤ p ≤ ∞`. -/
theorem MemComplexWkpLoc.mono_exponent {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {k : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpLoc Ω p k u) (hqp : q ≤ p) :
    MemComplexWkpLoc Ω q k u := fun U hU ↦ by
  have hUfin : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hU.1.measure_lt_top).ne
  obtain ⟨w, hw⟩ := hu U hU
  exact ⟨complexWkpMonoExpL hUfin hqp k w, (toLp_complexWkpMonoExpL_ae hUfin hqp k w).trans hw⟩

/-! ### 2. Higher-Order Sobolev `L^q` Embedding on Euclidean Balls -/

section BallSobolevEmbedding

private lemma one_le_toReal_of_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    1 ≤ p.toReal := by
  simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).2 (Fact.out : (1 : ℝ≥0∞) ≤ p)

private lemma toLp_weakMultiDerivL {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (β : MultiIndex N) {k : ℕ} (hβ : MultiIndex.degree β ≤ k) (u : ComplexWkp μ Ω p k) :
    ComplexWkp.toLp (weakMultiDerivL β hβ u) = weakMultiDeriv β hβ u := by
  have h := weakMultiDeriv_add_index (0 : MultiIndex N) β (by simpa using hβ) hβ (by simp) u
  rw [weakMultiDeriv_zero] at h
  simpa [zero_add] using h.symm

private def euclidConsProdEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))
  map_add' _ _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (PiLp.ext fun _ ↦ rfl))
  map_smul' _ _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (PiLp.ext fun _ ↦ rfl))
  invFun z := WithLp.toLp 2 (Fin.cons z.fst (WithLp.ofLp z.snd))
  left_inv x := PiLp.ext fun i ↦ by
    change Fin.cons (x 0) (Fin.tail (WithLp.ofLp x)) i = x i
    rw [Fin.cons_self_tail]
  right_inv z :=
    (WithLp.equiv 2 _).injective (Prod.ext (by simp) (PiLp.ext fun _ ↦ by simp))
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_succ]
    rfl

private lemma exists_ballRealW1pEmbeddingL (m : ℕ) {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ pstar)] (hp_top : p ≠ ⊤) (hpstar_top : pstar ≠ ⊤)
    (hpN : p.toReal < ((m : ℝ) + 1))
    (hpstar_eq : pstar = ENNReal.ofReal (((m : ℝ) + 1) * p.toReal / (((m : ℝ) + 1) - p.toReal)))
    (x₀ : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r) :
    ∃ S : TauCeti.W1p volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p →L[ℝ]
        Lp ℝ pstar (volume.restrict (Metric.ball x₀ r)),
      ∀ u, (S u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        W1p.value u := by
  let e := euclidConsProdEquiv m
  let B : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let B' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨Metric.ball (e x₀) r, Metric.isOpen_ball⟩
  have hp1 : 1 ≤ p.toReal := one_le_toReal_of_ne_top hp_top
  have hden : 0 < ((m : ℝ) + 1) - p.toReal := sub_pos.2 hpN
  let pstarReal : ℝ := ((m : ℝ) + 1) * p.toReal / (((m : ℝ) + 1) - p.toReal)
  have hpstar1 : 1 ≤ pstarReal := by rw [le_div_iff₀ hden]; nlinarith
  have hfinrank : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) = m + 1 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hexp_real : pstarReal⁻¹ + ((m : ℝ) + 1)⁻¹ = (p.toReal)⁻¹ := by
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    dsimp [pstarReal]
    field_simp
    ring
  have hexp : pstar⁻¹ + (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) : ℝ≥0∞)⁻¹ = p⁻¹ := by
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    have hpstar_pos : 0 < pstarReal := zero_lt_one.trans_le hpstar1
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    rw [hfinrank, hpstar_eq]
    have hm_cast : ((m + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using (ENNReal.ofReal_natCast (m + 1)).symm
    have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_top).symm
    change (ENNReal.ofReal pstarReal)⁻¹ + (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ = p⁻¹
    rw [hm_cast, hp_eq, ← ENNReal.ofReal_inv_of_pos hpstar_pos,
      ← ENNReal.ofReal_inv_of_pos hm_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hpstar_pos.le) (inv_nonneg.2 hm_pos.le), hexp_real]
  have hLip : (B' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))).IsLipschitzDomainWith 1 :=
    TauCeti.isLipschitzDomainWith_ball (e x₀) hr zero_lt_one
  have hBdd : IsBounded (B' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :=
    Metric.isBounded_ball
  obtain ⟨C, hC⟩ :=
    W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith (p := p) (pstar := pstar)
      hpstar_top hexp hLip hBdd le_rfl
  have hB'B : (B' : Set _) = e.symm.toAffineIsometryEquiv ⁻¹' (B : Set _) := by
    ext y
    simp only [B, B', Opens.coe_mk, Set.mem_preimage, Metric.mem_ball,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    rw [← e.dist_map (e.symm y) x₀, e.apply_symm_apply]
  let Φ : TauCeti.W1p volume B p →L[ℝ] TauCeti.W1p volume B' p :=
    W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hB'B
  refine W1p.exists_lpEmbeddingL_of_eLpNorm_value_le (Omega := B) (V := Metric.ball x₀ r)
    subset_rfl ⟨C, fun u ↦ ?_⟩
  have hval_ae : W1p.value (Φ u) =ᵐ[volume.restrict (B' : Set _)]
      (W1p.value u ∘ e.symm) :=
    W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hB'B u
  have heLp_eq : eLpNorm (W1p.value u) pstar (volume.restrict (Metric.ball x₀ r)) =
      eLpNorm (W1p.value (Φ u)) pstar (volume.restrict (B' : Set _)) := by
    rw [eLpNorm_congr_ae hval_ae]
    have hpre : (B' : Set _) = e.symm ⁻¹' Metric.ball x₀ r := hB'B
    rw [hpre, e.symm.measurePreserving.eLpNorm_comp_restrict_preimage
      e.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding]
  rw [heLp_eq]
  refine (hC (Φ u)).trans ?_
  gcongr
  exact eNorm_le_iff_norm_le.2 (W1p.norm_compAffineIsometryEquivL_le _ hB'B u)

private lemma exists_ballRealWkpEmbeddingL (m : ℕ) :
    ∀ (k j : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      p ≠ ⊤ → q ≠ ⊤ →
      (k : ℝ) * p.toReal < (m : ℝ) + 1 →
      q.toReal ≤ ((m : ℝ) + 1) * p.toReal / (((m : ℝ) + 1) - (k : ℝ) * p.toReal) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ}, 0 < r →
        ∃ T : TauCeti.Wkp volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p (k + j) →L[ℝ]
            TauCeti.Wkp volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ q j,
          ∀ u, (Wkp.value j (T u) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
              volume.restrict (Metric.ball x₀ r)] Wkp.value (k + j) u
  | 0, j, p, q, _, _, hp_top, hq_top, _, hqp, x₀, r, _ => by
    let B : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hqp_real : q.toReal ≤ p.toReal := by
      simpa [mul_div_cancel_left₀ p.toReal hm0] using hqp
    have hqp_enn : q ≤ p := (ENNReal.toReal_le_toReal hq_top hp_top).1 hqp_real
    have hBfin : volume (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) ≠ ⊤ := by
      change volume (Metric.ball x₀ r) ≠ ⊤
      exact Metric.isBounded_ball.measure_lt_top.ne
    let T0 := wkpMonoExpL hBfin hqp_enn j
    let hc : 0 + j = j := Nat.zero_add j
    refine ⟨T0.comp (wkpCastOrder hc).toLinearIsometry.toContinuousLinearMap, fun u ↦ ?_⟩
    have hcast_val : Wkp.value j (wkpCastOrder (μ := volume) (Ω := B) (p := p) hc u) =
        Wkp.value (0 + j) u := by
      rw [← wkpCast_def, value_wkpCast]
    have h0 := value_wkpMonoExpL_ae hBfin hqp_enn j
      (wkpCastOrder (μ := volume) (Ω := B) (p := p) hc u)
    rw [hcast_val] at h0
    exact h0
  | k + 1, j, p, q, _, _, hp_top, hq_top, hkp, hqp, x₀, r, hr => by
    let B : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    have hp1 : 1 ≤ p.toReal := one_le_toReal_of_ne_top hp_top
    have hpN : p.toReal < (m : ℝ) + 1 := by
      have hk0 : 0 ≤ (k : ℝ) * p.toReal := by positivity
      push_cast at hkp
      linarith
    have hden1 : 0 < ((m : ℝ) + 1) - p.toReal := sub_pos.2 hpN
    let pstarReal : ℝ := ((m : ℝ) + 1) * p.toReal / (((m : ℝ) + 1) - p.toReal)
    have hpstar1 : 1 ≤ pstarReal := by rw [le_div_iff₀ hden1]; nlinarith
    let pstar : ℝ≥0∞ := ENNReal.ofReal pstarReal
    have : Fact (1 ≤ pstar) := ⟨ENNReal.one_le_ofReal.2 hpstar1⟩
    have hpstar_top : pstar ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpstar_toReal : pstar.toReal = pstarReal :=
      ENNReal.toReal_ofReal (zero_le_one.trans hpstar1)
    obtain ⟨S1, hS1⟩ := exists_ballRealW1pEmbeddingL m hp_top hpstar_top hpN rfl x₀ hr
    obtain ⟨T1, hT1⟩ := Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S1 hS1 (k + j)
    have hkp' : (k : ℝ) * pstar.toReal < (m : ℝ) + 1 := by
      rw [hpstar_toReal]
      dsimp [pstarReal]
      rw [mul_div_assoc', div_lt_iff₀ hden1]
      have hm_pos : 0 < (m : ℝ) + 1 := by positivity
      push_cast at hkp
      nlinarith
    have hqp' : q.toReal ≤
        ((m : ℝ) + 1) * pstar.toReal / (((m : ℝ) + 1) - (k : ℝ) * pstar.toReal) := by
      rw [hpstar_toReal]
      have hden_k1 : 0 < ((m : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) * p.toReal := sub_pos.2 hkp
      have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hden_eq : ((m : ℝ) + 1) - (k : ℝ) * pstarReal =
          ((m : ℝ) + 1) * (((m : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) * p.toReal) /
            (((m : ℝ) + 1) - p.toReal) := by
        dsimp [pstarReal]
        push_cast
        field_simp [hden1.ne']
        ring
      have hquot_eq :
          ((m : ℝ) + 1) * pstarReal / (((m : ℝ) + 1) - (k : ℝ) * pstarReal) =
            ((m : ℝ) + 1) * p.toReal / (((m : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) * p.toReal) := by
        rw [hden_eq]
        dsimp [pstarReal]
        field_simp [hden1.ne', hden_k1.ne', hm0]
      rwa [hquot_eq]
    obtain ⟨T2, hT2⟩ :=
      exists_ballRealWkpEmbeddingL m k j hpstar_top hq_top hkp' hqp' x₀ hr
    have hc : (k + 1) + j = (k + j) + 1 := Nat.succ_add k j
    let Tcast := (wkpCastOrder (μ := volume) (Ω := B) (p := p) hc).toLinearIsometry
      |>.toContinuousLinearMap
    refine ⟨T2.comp (T1.comp Tcast), fun u ↦ ?_⟩
    exact (hT2 (T1 (Tcast u))).trans ((hT1 (Tcast u)).trans (by
      rw [show Tcast u = wkpCast u hc from rfl, value_wkpCast]))

/-- **Higher-Order Ball Sobolev `L^q` Embedding.** On any Euclidean ball `B(x₀, r) ⊆ ℝ^N`
(`N ≥ 1`, `r > 0`), if `1 ≤ p < ∞`, `k * p < N`, and `1 ≤ q ≤ N * p / (N - k * p)` (`q < ∞`),
the canonical inclusion `W^{k, p}(B(x₀, r); ℂ) → L^q(B(x₀, r); ℂ)` is realized by a continuous
`ℂ`-linear operator agreeing almost everywhere with `ComplexWkp.toLp`. -/
theorem exists_ballComplexSobolevLpEmbeddingL
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    (hkp : (k : ℝ) * p.toReal < (N : ℝ))
    (hqp : q.toReal ≤ (N : ℝ) * p.toReal / ((N : ℝ) - (k : ℝ) * p.toReal))
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    ∃ S : ComplexWkp volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p k →L[ℂ]
        Lp ℂ q (volume.restrict (Metric.ball x₀ r)),
      ∀ u, (S u : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        ComplexWkp.toLp u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hkp' : (k : ℝ) * p.toReal < (m : ℝ) + 1 := by simpa using hkp
  have hqp' : q.toReal ≤ ((m : ℝ) + 1) * p.toReal / (((m : ℝ) + 1) - (k : ℝ) * p.toReal) := by
    simpa using hqp
  obtain ⟨T, hT⟩ := exists_ballRealWkpEmbeddingL m k 0 hp_top hq_top hkp' hqp' x₀ hr
  let B : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  refine ⟨(ComplexWkp.toLp (μ := volume) (Ω := B) (p := q) (k := 0)).comp T.complexify,
    fun u ↦ ?_⟩
  filter_upwards [ComplexWkp.toLp_ae_eq (T.complexify u), ComplexWkp.toLp_ae_eq u,
    hT u.re, hT u.im] with x h1 h2 hre him
  change (ComplexWkp.toLp (T.complexify u) : _ → ℂ) x = _
  rw [h1, h2]
  simp only [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
  rw [hre, him]
  rfl

/-- Weak partial derivatives `D^β u` of strictly lower order `|β| < k` on a ball `B(x₀, r) ⊆ ℝ^N`
belong to `L^q(B(x₀, r); ℂ)` for `1 ≤ p < N` and `1 ≤ q ≤ N * p / (N - p)` (`q < ∞`). -/
theorem memLp_weakMultiDeriv_ball_of_lt_dim
    {N k : ℕ} (hN : 1 ≤ N) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (hpN : p.toReal < (N : ℝ))
    (hqp : q.toReal ≤ (N : ℝ) * p.toReal / ((N : ℝ) - p.toReal))
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) {β : MultiIndex N}
    (hβ : MultiIndex.degree β < k)
    (u : ComplexWkp volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p k) :
    MemLp (weakMultiDeriv β hβ.le u) q (volume.restrict (Metric.ball x₀ r)) := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let v : ComplexWkp volume B p 1 :=
    ComplexWkp.lowerOrderLe (by omega : 1 ≤ k - MultiIndex.degree β) (weakMultiDerivL β hβ.le u)
  obtain ⟨S, hS⟩ := exists_ballComplexSobolevLpEmbeddingL hN 1 hp_top hq_top
    (by simpa using hpN) (by simpa using hqp) x₀ hr
  have hv : ComplexWkp.toLp v = weakMultiDeriv β hβ.le u :=
    (ComplexWkp.toLp_lowerOrderLe _ _).trans (toLp_weakMultiDerivL β hβ.le u)
  exact (Lp.memLp (S v)).ae_eq (hv ▸ hS v)

end BallSobolevEmbedding

/-! ### 3. Local Sobolev `L^q` Embeddings and Higher-Order Local Morrey–Hölder Regularity -/

section LocalSobolevAndMorrey

/-- **Subcritical Local Sobolev Embedding.** If `1 ≤ p < ∞`, `k * p < N`, and
`1 ≤ q ≤ N * p / (N - k * p)` (`q < ∞`), then `W^{k, p}_loc(Ω; ℂ) ⊆ L^q_loc(Ω; ℂ)`. -/
theorem MemComplexWkpLoc.memComplexLpLoc_of_subcritical
    {N k : ℕ} (hN : 1 ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    (hkp : (k : ℝ) * p.toReal < (N : ℝ))
    (hqp : q.toReal ≤ (N : ℝ) * p.toReal / ((N : ℝ) - (k : ℝ) * p.toReal))
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u) :
    MemComplexLpLoc Ω q u := by
  rw [memComplexLpLoc_iff_forall_ball]
  intro x₀ r hr hball
  obtain ⟨w, hw⟩ := (memComplexWkpLoc_iff_forall_ball.1 hu) x₀ r hr hball
  obtain ⟨S, hS⟩ := exists_ballComplexSobolevLpEmbeddingL hN k hp_top hq_top hkp hqp x₀ hr
  exact (Lp.memLp (S w)).ae_eq ((hS w).trans hw)

/-- **Critical and Supercritical Local Sobolev Embedding.** If `k < N`, `1 ≤ p < ∞`,
`N ≤ k * p`, and `1 ≤ q < ∞`, then `W^{k, p}_loc(Ω; ℂ) ⊆ L^q_loc(Ω; ℂ)`. -/
theorem MemComplexWkpLoc.memComplexLpLoc_of_supercritical
    {N k : ℕ} (hkN : k < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    (hkp : (N : ℝ) ≤ (k : ℝ) * p.toReal)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u) :
    MemComplexLpLoc Ω q u := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hk_pos : 0 < k := by
    by_contra! hk0
    have hk_zero : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk_zero
    simp at hkp
    linarith
  let q' : ℝ := max q.toReal ((N : ℝ) + 1)
  have hq'_gt_N : (N : ℝ) < q' := by
    have : (N : ℝ) < (N : ℝ) + 1 := by linarith
    exact this.trans_le (le_max_right _ _)
  have hq'_pos : 0 < q' := hN_pos.trans hq'_gt_N
  let d : ℝ := (q')⁻¹ + (k : ℝ) / (N : ℝ)
  have hd_pos : 0 < d := by positivity
  have hd_lt_one : d < 1 := by
    have h1 : (q')⁻¹ < 1 / (N : ℝ) := by
      rw [one_div]
      exact inv_strictAnti₀ hN_pos hq'_gt_N
    have h2 : (k : ℝ) / (N : ℝ) ≤ ((N : ℝ) - 1) / (N : ℝ) := by
      gcongr
      have : k + 1 ≤ N := hkN
      exact_mod_cast Nat.le_sub_one_of_lt hkN
    calc d = (q')⁻¹ + (k : ℝ) / (N : ℝ) := rfl
      _ < 1 / (N : ℝ) + ((N : ℝ) - 1) / (N : ℝ) := add_lt_add_of_lt_of_le h1 h2
      _ = 1 := by field_simp [hN_pos.ne']; ring
  let pTilde : ℝ := d⁻¹
  have hpTilde_gt_one : 1 < pTilde := by
    dsimp [pTilde]
    rw [lt_inv_comm₀ zero_lt_one hd_pos]
    simpa using hd_lt_one
  have hp_pos : 0 < p.toReal :=
    zero_lt_one.trans_le (one_le_toReal_of_ne_top hp_top)
  have hpTilde_le_p : pTilde ≤ p.toReal := by
    rw [inv_le_comm₀ hd_pos hp_pos]
    have hpinv : (p.toReal)⁻¹ ≤ (k : ℝ) / (N : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hp_pos, div_mul_eq_mul_div, le_div_iff₀ hN_pos, one_mul]
      exact hkp
    have hqinv : 0 < (q')⁻¹ := inv_pos.2 hq'_pos
    dsimp [d]
    linarith
  let p' : ℝ≥0∞ := ENNReal.ofReal pTilde
  have : Fact (1 ≤ p') := ⟨ENNReal.one_le_ofReal.2 hpTilde_gt_one.le⟩
  have hp'_top : p' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp'_toReal : p'.toReal = pTilde :=
    ENNReal.toReal_ofReal (zero_le_one.trans hpTilde_gt_one.le)
  have hp'_le_p : p' ≤ p := by
    rw [← ENNReal.ofReal_toReal hp_top]
    exact ENNReal.ofReal_le_ofReal hpTilde_le_p
  have hkp' : (k : ℝ) * p'.toReal < (N : ℝ) := by
    rw [hp'_toReal]
    have hkN_lt : (k : ℝ) / (N : ℝ) < d := by
      dsimp [d]
      linarith [inv_pos.2 hq'_pos]
    have hpTilde_pos : 0 < pTilde := zero_lt_one.trans hpTilde_gt_one
    have h1 : (k : ℝ) / (N : ℝ) * pTilde < 1 := by
      calc (k : ℝ) / (N : ℝ) * pTilde < d * d⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hd_pos.ne'
    rw [div_mul_eq_mul_div, div_lt_one hN_pos] at h1
    exact h1
  have hqp' : q.toReal ≤ (N : ℝ) * p'.toReal / ((N : ℝ) - (k : ℝ) * p'.toReal) := by
    rw [hp'_toReal]
    have hden_pos : 0 < (N : ℝ) - (k : ℝ) * pTilde := sub_pos.2 (hp'_toReal ▸ hkp')
    have hquot : (N : ℝ) * pTilde / ((N : ℝ) - (k : ℝ) * pTilde) = q' := by
      dsimp [pTilde, d]
      have hq0 : q' ≠ 0 := hq'_pos.ne'
      have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hd0 : (q')⁻¹ + (k : ℝ) / (N : ℝ) ≠ 0 := hd_pos.ne'
      field_simp [hden_pos.ne', hq0, hN0, hd0]
      ring
    rw [hquot]
    exact le_max_left _ _
  exact (hu.mono_exponent hp'_le_p).memComplexLpLoc_of_subcritical hN1 hp'_top hq_top hkp' hqp'

private def morreyPreciseDeriv {N k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpLoc Ω p (k + 1) u) (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k)
    (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  Complex.ofReal (preciseRepresentative volume
      (fun y ↦ (localWeakMultiDeriv α (Nat.le_succ_of_le hα) hu y).re) x) +
    Complex.I *
      Complex.ofReal (preciseRepresentative volume
        (fun y ↦ (localWeakMultiDeriv α (Nat.le_succ_of_le hα) hu y).im) x)

private lemma morreyPreciseDeriv_eqOn_of_isCompactlyContained
    {N k : ℕ} {Ω U : Opens (EuclideanSpace ℝ (Fin N))} (hU : IsCompactlyContained U Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpLoc Ω p (k + 1) u)
    (w : ComplexWkp volume U p (k + 1))
    (hw : (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict U] u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    let wα : ComplexWkp volume U p 1 :=
      ComplexWkp.lowerOrderLe (by omega : 1 ≤ k + 1 - MultiIndex.degree α)
        (weakMultiDerivL α (Nat.le_succ_of_le hα) w)
    EqOn (morreyPreciseDeriv hu α hα)
      (fun x ↦ Complex.ofReal (preciseRepresentative volume (W1p.value wα.re : _ → ℝ) x) +
        Complex.I *
          Complex.ofReal (preciseRepresentative volume (W1p.value wα.im : _ → ℝ) x)) U := by
  intro wα x hx
  have hloc := localWeakMultiDeriv_ae_eq α (Nat.le_succ_of_le hα) hu hU w hw
  have htoLp : ComplexWkp.toLp wα = weakMultiDeriv α (Nat.le_succ_of_le hα) w :=
    (ComplexWkp.toLp_lowerOrderLe _ _).trans (toLp_weakMultiDerivL α (Nat.le_succ_of_le hα) w)
  have hwα_ae := ComplexWkp.toLp_ae_eq wα
  rw [htoLp] at hwα_ae
  have hcomb : localWeakMultiDeriv α (Nat.le_succ_of_le hα) hu =ᵐ[volume.restrict U]
      fun y ↦ (W1p.value wα.re y : ℂ) + Complex.I * (W1p.value wα.im y : ℂ) := by
    filter_upwards [hloc, hwα_ae] with y h1 h2
    simpa [Wkp.value_one] using h1.trans h2
  have hre : (fun y ↦ (localWeakMultiDeriv α (Nat.le_succ_of_le hα) hu y).re) =ᵐ[
      volume.restrict U] (W1p.value wα.re : _ → ℝ) := by
    filter_upwards [hcomb] with y hy
    simpa using congrArg Complex.re hy
  have him : (fun y ↦ (localWeakMultiDeriv α (Nat.le_succ_of_le hα) hu y).im) =ᵐ[
      volume.restrict U] (W1p.value wα.im : _ → ℝ) := by
    filter_upwards [hcomb] with y hy
    simpa using congrArg Complex.im hy
  have hnhds : (U : Set (EuclideanSpace ℝ (Fin N))) ∈ 𝓝 x := U.isOpen.mem_nhds hx
  dsimp [morreyPreciseDeriv]
  rw [preciseRepresentative_congr_ae_nhds hnhds hre,
    preciseRepresentative_congr_ae_nhds hnhds him]

private lemma continuousOn_morreyPreciseDeriv
    {N k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (k + 1) u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    ContinuousOn (morreyPreciseDeriv hu α hα) Ω := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
  have hU : IsCompactlyContained U Ω :=
    isCompactlyContained_ball ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)
  obtain ⟨w, hw⟩ := hu U hU
  let wα : ComplexWkp volume U p 1 :=
    ComplexWkp.lowerOrderLe (by omega : 1 ≤ k + 1 - MultiIndex.degree α)
      (weakMultiDerivL α (Nat.le_succ_of_le hα) w)
  have heq := morreyPreciseDeriv_eqOn_of_isCompactlyContained hU hu w hw α hα
  have hcre : ContinuousOn (preciseRepresentative volume (W1p.value wα.re : _ → ℝ)) U :=
    W1p.continuousOn_preciseRepresentative hp_dim wα.re
  have hcim : ContinuousOn (preciseRepresentative volume (W1p.value wα.im : _ → ℝ)) U :=
    W1p.continuousOn_preciseRepresentative hp_dim wα.im
  have hcU : ContinuousOn (fun y ↦
      Complex.ofReal (preciseRepresentative volume (W1p.value wα.re : _ → ℝ) y) +
        Complex.I *
          Complex.ofReal (preciseRepresentative volume (W1p.value wα.im : _ → ℝ) y)) U :=
    (Complex.continuous_ofReal.comp_continuousOn hcre).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcim))
  have hc_morrey : ContinuousOn (morreyPreciseDeriv hu α hα) U := hcU.congr heq
  exact (hc_morrey.continuousAt
    (U.isOpen.mem_nhds (Metric.mem_ball_self (half_pos hr)))).continuousWithinAt

private lemma ae_eq_morreyPreciseDeriv
    {N k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (k + 1) u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    localWeakMultiDeriv α (Nat.le_succ_of_le hα) hu =ᵐ[volume.restrict (Ω : Set _)]
      morreyPreciseDeriv hu α hα := by
  have hcov : (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      ⋃ V : {V : Opens (EuclideanSpace ℝ (Fin N)) // IsCompactlyContained V Ω},
          (V.val : Set _) := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
      exact Set.mem_iUnion.2 ⟨⟨⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩,
        isCompactlyContained_ball ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)⟩,
        Metric.mem_ball_self (half_pos hr)⟩
    · obtain ⟨V, hxV⟩ := Set.mem_iUnion.1 hx
      exact V.property.le hxV
  refine TauCeti.ae_restrict_of_subset_iUnion_isOpen (fun V ↦ V.val.isOpen) hcov.subset fun V ↦ ?_
  obtain ⟨w, hw⟩ := hu V.val V.property
  let wα : ComplexWkp volume V.val p 1 :=
    ComplexWkp.lowerOrderLe (by omega : 1 ≤ k + 1 - MultiIndex.degree α)
      (weakMultiDerivL α (Nat.le_succ_of_le hα) w)
  have heq := morreyPreciseDeriv_eqOn_of_isCompactlyContained V.property hu w hw α hα
  have hloc := localWeakMultiDeriv_ae_eq α (Nat.le_succ_of_le hα) hu V.property w hw
  have htoLp : ComplexWkp.toLp wα = weakMultiDeriv α (Nat.le_succ_of_le hα) w :=
    (ComplexWkp.toLp_lowerOrderLe _ _).trans (toLp_weakMultiDerivL α (Nat.le_succ_of_le hα) w)
  have hwα_ae := ComplexWkp.toLp_ae_eq wα
  rw [htoLp] at hwα_ae
  filter_upwards [ae_restrict_mem V.val.isOpen.measurableSet, hloc, hwα_ae,
    ae_eq_restrict_preciseRepresentative V.val.isOpen
      (Lp.locallyIntegrableOn (W1p.value wα.re) Fact.out),
    ae_eq_restrict_preciseRepresentative V.val.isOpen
      (Lp.locallyIntegrableOn (W1p.value wα.im) Fact.out)]
    with x hxV h1 h2 hpre hpim
  rw [h1, h2, heq hxV]
  have h1re : Wkp.value 1 wα.re = W1p.value wα.re := Wkp.value_one wα.re
  have h1im : Wkp.value 1 wα.im = W1p.value wα.im := Wkp.value_one wα.im
  rw [h1re, h1im, hpre, hpim]

private lemma hasWeakFDerivOn_morreyPreciseDeriv
    {N k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (k + 1) u)
    (α : MultiIndex N) (hα : MultiIndex.degree α + 1 ≤ k) :
    HasWeakFDerivOn volume Ω (morreyPreciseDeriv hu α (Nat.le_of_succ_le hα))
      (fun x ↦ ∑ i : Fin N,
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (morreyPreciseDeriv hu (Pi.single i 1 + α)
            (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) x)) := by
  have hcg := continuousOn_morreyPreciseDeriv hp_dim hu α (Nat.le_of_succ_le hα)
  refine (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.hasWeakFDerivOn_of_forall
    (hcg.locallyIntegrableOn Ω.isOpen.measurableSet) fun j ↦ ?_
  have hj_deg : MultiIndex.degree (Pi.single j 1 + α) ≤ k := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
  have hproj : ∀ x,
      (∑ i : Fin N,
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (morreyPreciseDeriv hu (Pi.single i 1 + α)
            (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) x))
        ((EuclideanSpace.basisFun (Fin N) ℝ).toBasis j) =
      morreyPreciseDeriv hu (Pi.single j 1 + α) hj_deg x := fun x ↦ by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.proj, PiLp.single_apply]
  simp_rw [hproj]
  have hcg_j := continuousOn_morreyPreciseDeriv hp_dim hu (Pi.single j 1 + α) hj_deg
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hcg.locallyIntegrableOn Ω.isOpen.measurableSet,
    hcg_j.locallyIntegrableOn Ω.isOpen.measurableSet, fun φ ↦ ?_⟩
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure φ.hasCompactSupport.isCompact Ω.isOpen
      φ.tsupport_subset
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨V, hVo⟩
  have hU : IsCompactlyContained U Ω := ⟨hVc, hVΩ⟩
  obtain ⟨w, hw⟩ := hu U hU
  let φU : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hKV⟩
  let dφU : 𝓓(U, ℝ) := coordMultiDerivTest (Pi.single j 1) φU
  have hibp1 := weakMultiDeriv_ibp_real α (by omega : MultiIndex.degree α ≤ k + 1) w dφU
  have hibp2 := weakMultiDeriv_ibp_real (Pi.single j 1 + α)
    (Nat.le_succ_of_le hj_deg) w φU
  have hcd_eq : coordMultiDeriv α (dφU : EuclideanSpace ℝ (Fin N) → ℝ) =
      coordMultiDeriv (Pi.single j 1 + α) (φU : EuclideanSpace ℝ (Fin N) → ℝ) := by
    funext x
    simpa [dφU, add_comm α (Pi.single j 1)] using
      (coordMultiDeriv_add_index α (Pi.single j 1)
        (φU.contDiff.contDiffAt.of_le (by simp))).symm
  rw [hcd_eq] at hibp1
  have hpow : ((-1 : ℂ) ^ MultiIndex.degree α) ≠ 0 := by simp
  have hdeg_add : MultiIndex.degree (Pi.single j 1 + α) = MultiIndex.degree α + 1 := by
    rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm]
  have hpow_eq : (-1 : ℂ) ^ MultiIndex.degree (Pi.single j 1 + α) =
      -((-1 : ℂ) ^ MultiIndex.degree α) := by
    rw [hdeg_add, pow_succ]
    ring
  have hrel : ∫ x, (weakMultiDeriv α (by omega) w : _ → ℂ) x * (dφU x : ℂ) =
      -∫ x, (weakMultiDeriv (Pi.single j 1 + α) (Nat.le_succ_of_le hj_deg) w : _ → ℂ) x *
        (φU x : ℂ) := by
    apply mul_left_cancel₀ hpow
    calc (-1 : ℂ) ^ MultiIndex.degree α *
            ∫ x, (weakMultiDeriv α (by omega) w : _ → ℂ) x * (dφU x : ℂ)
        = ∫ x, (ComplexWkp.toLp w : _ → ℂ) x *
            ((coordMultiDeriv (Pi.single j 1 + α) (φU : _ → ℝ) x : ℝ) : ℂ) := hibp1.symm
      _ = (-1 : ℂ) ^ MultiIndex.degree (Pi.single j 1 + α) *
            ∫ x, (weakMultiDeriv (Pi.single j 1 + α) (Nat.le_succ_of_le hj_deg) w : _ → ℂ) x *
              (φU x : ℂ) := hibp2
      _ = (-1 : ℂ) ^ MultiIndex.degree α *
            (-∫ x, (weakMultiDeriv (Pi.single j 1 + α) (Nat.le_succ_of_le hj_deg) w : _ → ℂ) x *
              (φU x : ℂ)) := by
            rw [hpow_eq]
            ring
  have hae_α : morreyPreciseDeriv hu α (Nat.le_of_succ_le hα) =ᵐ[volume.restrict U]
      weakMultiDeriv α (by omega) w :=
    EventuallyEq.trans
      (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hU.le
        (ae_eq_morreyPreciseDeriv hu α (Nat.le_of_succ_le hα))))
      (localWeakMultiDeriv_ae_eq α (by omega) hu hU w hw)
  have hae_j : morreyPreciseDeriv hu (Pi.single j 1 + α) hj_deg =ᵐ[volume.restrict U]
      weakMultiDeriv (Pi.single j 1 + α) (Nat.le_succ_of_le hj_deg) w :=
    EventuallyEq.trans
      (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hU.le
        (ae_eq_morreyPreciseDeriv hu (Pi.single j 1 + α) hj_deg)))
      (localWeakMultiDeriv_ae_eq (Pi.single j 1 + α) (Nat.le_succ_of_le hj_deg) hu hU w hw)
  have hlhs : ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single j 1) •
      morreyPreciseDeriv hu α (Nat.le_of_succ_le hα) x =
      ∫ x, (weakMultiDeriv α (by omega) w : _ → ℂ) x * (dφU x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 hae_α] with x hx
    have hld : lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single j 1) = dφU x := by
      rw [coe_coordMultiDerivTest, coordMultiDeriv_single_one]
      exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    by_cases hxU : x ∈ (U : Set _)
    · rw [hx hxU, hld, Complex.real_smul, mul_comm]
    · have h0 : dφU x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (dφU.tsupport_subset hm)
      rw [hld, h0]
      simp
  have hrhs : ∫ x, (φ : _ → ℝ) x • morreyPreciseDeriv hu (Pi.single j 1 + α) hj_deg x =
      ∫ x, (weakMultiDeriv (Pi.single j 1 + α) (Nat.le_succ_of_le hj_deg) w : _ → ℂ) x *
        (φU x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 hae_j] with x hx
    by_cases hxU : x ∈ (U : Set _)
    · rw [hx hxU, Complex.real_smul, mul_comm]
      rfl
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (hKV hm)
      have h0U : φU x = 0 := h0
      rw [h0, h0U]
      simp
  rw [hlhs, hrhs, hrel]

private lemma contDiffOn_morreyPreciseDeriv
    {N k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (k + 1) u) :
    ∀ (m : ℕ) (hm : m ≤ k) (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k - m),
      ContDiffOn ℝ m (morreyPreciseDeriv hu α (by omega)) Ω
  | 0, _, α, hα => contDiffOn_zero.2 (continuousOn_morreyPreciseDeriv hp_dim hu α (by omega))
  | m + 1, hm, α, hα => by
    have hweak := hasWeakFDerivOn_morreyPreciseDeriv hp_dim hu α (by omega)
    have hcg := continuousOn_morreyPreciseDeriv hp_dim hu α (by omega)
    have hcdG : ContDiffOn ℝ (m : ℕ∞)
        (fun x ↦ ∑ i : Fin N,
          (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
            (morreyPreciseDeriv hu (Pi.single i 1 + α)
              (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) x)) Ω := by
      refine ContDiffOn.sum fun i _ ↦ ?_
      let L : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) :=
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin N)) ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) i)
      have hih := contDiffOn_morreyPreciseDeriv hp_dim hu m (Nat.le_of_succ_le hm)
        (Pi.single i 1 + α) (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)
      exact L.contDiff.comp_contDiffOn hih
    exact hweak.contDiffOn_succ hcg hcdG

private lemma eqOn_coordMultiDeriv_morreyPreciseDeriv_zero
    {N k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (k + 1) u) :
    ∀ (n : ℕ) (α : MultiIndex N), MultiIndex.degree α = n → ∀ (hα : MultiIndex.degree α ≤ k),
      EqOn (coordMultiDeriv α (morreyPreciseDeriv hu 0 (by simp)))
        (morreyPreciseDeriv hu α hα) Ω
  | 0, α, hn, _ => by
    have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hn
    subst hα0
    intro x _
    simp [coordMultiDeriv_zero]
  | n + 1, α, hn, hα => by
    have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hn
    obtain ⟨j, hj⟩ : ∃ j : Fin N, 0 < α j := by
      by_contra! h
      exact hne (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
    let α' : MultiIndex N := α - Pi.single j 1
    have hα_eq : α = Pi.single j 1 + α' := by
      ext r
      by_cases hrj : r = j
      · subst hrj; simp [α']; omega
      · simp [α', hrj]
    have hn' : MultiIndex.degree α' = n := by
      have h := congrArg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hn] at h
      omega
    have hα'_le : MultiIndex.degree α' ≤ k := by omega
    have hih := eqOn_coordMultiDeriv_morreyPreciseDeriv_zero hp_dim hu n α' hn' hα'_le
    have hcd0 : ContDiffOn ℝ k (morreyPreciseDeriv hu 0 (by simp)) Ω :=
      contDiffOn_morreyPreciseDeriv hp_dim hu k le_rfl 0 (by simp)
    have hweak := hasWeakFDerivOn_morreyPreciseDeriv hp_dim hu α' (by omega)
    have hcg' := continuousOn_morreyPreciseDeriv hp_dim hu α' hα'_le
    have hcG : ContinuousOn
        (fun x ↦ ∑ i : Fin N,
          (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
            (morreyPreciseDeriv hu (Pi.single i 1 + α')
              (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) x)) Ω := by
      refine (ContDiffOn.sum (𝕜 := ℝ) (n := (0 : ℕ∞ω)) fun i _ ↦ ?_).continuousOn
      let L : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) :=
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin N)) ℂ
          (EuclideanSpace.proj (𝕜 := ℝ) i)
      exact L.contDiff.comp_contDiffOn
        (contDiffOn_zero.2 (continuousOn_morreyPreciseDeriv hp_dim hu (Pi.single i 1 + α') _))
    intro x hx
    have hcd_at : ContDiffAt ℝ k (morreyPreciseDeriv hu 0 (by simp)) x :=
      hcd0.contDiffAt (Ω.isOpen.mem_nhds hx)
    have hadd := coordMultiDeriv_add_index (Pi.single j 1) α'
      (hcd_at.of_le (by rw [← MultiIndex.degree_add]; exact_mod_cast (hα_eq ▸ hα)))
    have hfev : coordMultiDeriv α' (morreyPreciseDeriv hu 0 (by simp)) =ᶠ[𝓝 x]
        morreyPreciseDeriv hu α' hα'_le :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ hih hy
    have hfd_eq := hweak.fderiv_eq_of_continuousOn hcg' hcG hx
    calc coordMultiDeriv α (morreyPreciseDeriv hu 0 (by simp)) x
        = coordMultiDeriv (Pi.single j 1 + α') (morreyPreciseDeriv hu 0 (by simp)) x := by
          rw [← hα_eq]
      _ = coordMultiDeriv (Pi.single j 1)
            (coordMultiDeriv α' (morreyPreciseDeriv hu 0 (by simp))) x := hadd
      _ = fderiv ℝ (morreyPreciseDeriv hu α' hα'_le) x (EuclideanSpace.single j 1) := by
          rw [coordMultiDeriv_single_one, hfev.fderiv_eq]
      _ = morreyPreciseDeriv hu (Pi.single j 1 + α')
            (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) x := by
          rw [hfd_eq]
          simp [EuclideanSpace.proj, PiLp.single_apply]
      _ = morreyPreciseDeriv hu α hα x := by
          congr 1; exact hα_eq.symm

/-- **Higher-Order Local Morrey–Hölder Regularity.** If `N ≥ 1`, `1 ≤ p < ∞`, `0 < γ < 1`, and
`N / (1 - γ) < p`, then `W^{k+1, p}_loc(Ω; ℂ) ⊆ C^{k, γ}_loc(Ω; ℂ)`. -/
theorem MemComplexWkpLoc.memComplexCkHolderLoc_of_morrey
    {N k : ℕ} (hN : 1 ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : (γ : ℝ) < 1)
    (hpγ : (N : ℝ) / (1 - (γ : ℝ)) < p.toReal)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (k + 1) u) :
    MemComplexCkHolderLoc Ω k γ u := by
  have hγ_pos : 0 < (γ : ℝ) := by exact_mod_cast hγ0
  have h1γ_pos : 0 < 1 - (γ : ℝ) := sub_pos.2 hγ1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_lt_p : (N : ℝ) < p.toReal := by
    have hle : (N : ℝ) ≤ (N : ℝ) / (1 - (γ : ℝ)) := by
      rw [le_div_iff₀ h1γ_pos]
      nlinarith
    exact hle.trans_lt hpγ
  have hp_dim : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞) < p := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (hN_pos.trans hN_lt_p)).2 hN_lt_p
  let uTilde := morreyPreciseDeriv hu 0 (by simp)
  have hu_ae : u =ᵐ[volume.restrict (Ω : Set _)] uTilde := by
    have hcov : (Ω : Set (EuclideanSpace ℝ (Fin N))) =
        ⋃ V : {V : Opens (EuclideanSpace ℝ (Fin N)) // IsCompactlyContained V Ω}, (V.val : Set _) :=
      by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
        exact Set.mem_iUnion.2 ⟨⟨⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩,
          isCompactlyContained_ball
            ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)⟩,
          Metric.mem_ball_self (half_pos hr)⟩
      · obtain ⟨V, hxV⟩ := Set.mem_iUnion.1 hx
        exact V.property.le hxV
    have hu0 : u =ᵐ[volume.restrict (Ω : Set _)]
        localWeakMultiDeriv (0 : MultiIndex N) (by simp) hu := by
      refine TauCeti.ae_restrict_of_subset_iUnion_isOpen
          (fun V ↦ V.val.isOpen) hcov.subset fun V ↦ ?_
      obtain ⟨w, hw⟩ := hu V.val V.property
      have hloc := localWeakMultiDeriv_ae_eq (0 : MultiIndex N) (by simp) hu V.property w hw
      rw [weakMultiDeriv_zero] at hloc
      exact hw.symm.trans hloc.symm
    exact hu0.trans (ae_eq_morreyPreciseDeriv hu 0 (by simp))
  have hcd : ContDiffOn ℝ k uTilde Ω :=
    contDiffOn_morreyPreciseDeriv hp_dim hu k le_rfl 0 (by simp)
  refine ⟨hγ0, by exact_mod_cast hγ1.le, uTilde, hu_ae, hcd, fun α hα K hKΩ hKc ↦ ?_⟩
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure hKc Ω.isOpen hKΩ
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨V, hVo⟩
  have hU : IsCompactlyContained U Ω := ⟨hVc, hVΩ⟩
  obtain ⟨w, hw⟩ := hu U hU
  let wα : ComplexWkp volume U p 1 :=
    ComplexWkp.lowerOrderLe (by omega : 1 ≤ k + 1 - MultiIndex.degree α)
      (weakMultiDerivL α (Nat.le_succ_of_le hα.le) w)
  obtain ⟨Cre, hCre⟩ :=
    W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hp_dim wα.re hKc hKV
  obtain ⟨Cim, hCim⟩ :=
    W1p.exists_holderOnWith_preciseRepresentative_of_isCompact hp_dim wα.im hKc hKV
  let μExp : ℝ≥0 := ((1 : ℝ≥0∞) - finrank ℝ (EuclideanSpace ℝ (Fin N)) / p).toNNReal
  let pre := preciseRepresentative volume (W1p.value wα.re : _ → ℝ)
  let pim := preciseRepresentative volume (W1p.value wα.im : _ → ℝ)
  have heqK : EqOn (coordMultiDeriv α uTilde)
      (fun x ↦ Complex.ofReal (pre x) + Complex.I * Complex.ofReal (pim x)) K := fun x hx ↦
    (eqOn_coordMultiDeriv_morreyPreciseDeriv_zero hp_dim hu k α hα hα.le (hKΩ hx)).trans
      (morreyPreciseDeriv_eqOn_of_isCompactlyContained hU hu w hw α hα.le (hKV hx))
  have hhol_μ : HolderOnWith (Cre + Cim) μExp (coordMultiDeriv α uTilde) K := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [heqK hx, heqK hy, Complex.dist_eq]
    have h1 := hCre.dist_le hx hy
    have h2 := hCim.dist_le hx hy
    rw [Real.dist_eq] at h1 h2
    have htri : ‖(Complex.ofReal (pre x) + Complex.I * Complex.ofReal (pim x)) -
          (Complex.ofReal (pre y) + Complex.I * Complex.ofReal (pim y))‖ ≤
        |pre x - pre y| + |pim x - pim y| := by
      have hsub : (Complex.ofReal (pre x) + Complex.I * Complex.ofReal (pim x)) -
          (Complex.ofReal (pre y) + Complex.I * Complex.ofReal (pim y)) =
          Complex.ofReal (pre x - pre y) + Complex.I * Complex.ofReal (pim x - pim y) := by
        simp only [Complex.ofReal_sub]; ring
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖(Complex.ofReal (pre x) + Complex.I * Complex.ofReal (pim x)) -
            (Complex.ofReal (pre y) + Complex.I * Complex.ofReal (pim y))‖
        ≤ (Cre : ℝ) * dist x y ^ (μExp : ℝ) + (Cim : ℝ) * dist x y ^ (μExp : ℝ) :=
          htri.trans (add_le_add h1 h2)
      _ = ((Cre + Cim : ℝ≥0) : ℝ) * dist x y ^ (μExp : ℝ) := by push_cast; ring
  have hγ_le_μ : γ ≤ μExp := by
    rw [← NNReal.coe_le_coe]
    have hp_pos : 0 < p.toReal := hN_pos.trans hN_lt_p
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    have hdiv_le : (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞) / p ≤ 1 :=
      (ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl hp_top)).2 (by simpa using hp_dim.le)
    have hμ_coe : (μExp : ℝ) = 1 - (N : ℝ) / p.toReal := by
      change ((1 : ℝ≥0∞) - (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞) / p).toReal = _
      rw [ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_div, finrank_euclideanSpace_fin, ENNReal.toReal_natCast]
    rw [hμ_coe]
    have hmul : (N : ℝ) < (1 - (γ : ℝ)) * p.toReal := by
      linarith [(div_lt_iff₀ h1γ_pos).1 hpγ]
    have hdiv_lt : (N : ℝ) / p.toReal < 1 - (γ : ℝ) := (div_lt_iff₀ hp_pos).2 hmul
    linarith
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
  let Rnn : ℝ≥0 := ⟨max R 0, le_max_right _ _⟩
  have hbd : ∀ x ∈ K, ∀ y ∈ K, edist x y ≤ (2 * Rnn : ℝ≥0) := fun x hx y hy ↦ by
    have hxR : dist x 0 ≤ Rnn := (Metric.mem_closedBall.1 (hR hx)).trans (le_max_left _ _)
    have hyR : dist y 0 ≤ Rnn := (Metric.mem_closedBall.1 (hR hy)).trans (le_max_left _ _)
    rw [edist_dist]
    have htri : dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
    rw [dist_comm 0 y] at htri
    have hle : dist x y ≤ ((2 * Rnn : ℝ≥0) : ℝ) := by push_cast; linarith
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal
  exact ⟨_, hhol_μ.of_le hbd hγ_le_μ⟩

end LocalSobolevAndMorrey

end HigherOrderElliptic
