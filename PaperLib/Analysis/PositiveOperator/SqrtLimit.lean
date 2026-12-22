module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.RankOneNet

import all PaperLib.Analysis.OperatorDilation.MonotoneLimit

/-!
# Operator Monotonicity, Commutant Preservation, and SOT Continuity of the Positive Square Root

This module establishes order, commutant, and strong-operator-topology (SOT) limit properties for
the positive square root `ContinuousLinearMap.posSqrt` of bounded operators on a Hilbert space `H`
over an arbitrary `RCLike 𝕜`:

1. **Norm-to-Loewner contraction equivalence**: for `0 ≤ T`, `‖T‖ ≤ 1 ↔ T ≤ 1`
   (`ContinuousLinearMap.norm_le_one_iff_le_one_of_nonneg`).
2. **Löwner–Heinz operator monotonicity at exponent `1/2` over `RCLike 𝕜`**: if `A ≤ B` in
   `H →L[𝕜] H`, then `A.posSqrt ≤ B.posSqrt` (`ContinuousLinearMap.posSqrt_mono`,
   `ContinuousLinearMap.monotone_posSqrt`), proved by descending along realification
   `restrictScalars ℝ` and ascending along the Hilbert-space complexification `complexifyL2` to the
   complex $C^*$-algebra continuous functional calculus.
3. **Commutant preservation**: any bounded operator commuting with `T` commutes with `T.posSqrt`
   (`Commute.posSqrt_right`, `Commute.posSqrt_left`).
4. **SOT continuity of `posSqrt` along monotone and antitone nets**: if an antitone net `S`
   bounded below by `0 ≤ L` (or a monotone net `0 ≤ S i ≤ L`) converges in the strong operator
   topology to `L`, then `(S i).posSqrt` converges in the strong operator topology to `L.posSqrt`,
   combining operator monotonicity, Vigier's theorem, uniform norm bounds on order intervals, and
   SOT continuity of bounded multiplication.
5. **Non-scalar two-dimensional witness**: a non-constant antitone sequence on
   `EuclideanSpace 𝕜 (Fin 2)` converging strongly to a nonzero, non-invertible rank-one orthogonal
   projection together with strong convergence of its positive square roots.

## Main declarations

* `ContinuousLinearMap.norm_le_one_iff_le_one_of_nonneg`
* `ContinuousLinearMap.posSqrt_mono`
* `ContinuousLinearMap.monotone_posSqrt`
* `Commute.posSqrt_right`
* `Commute.posSqrt_left`
* `ContinuousLinearMap.tendsto_posSqrt_of_antitone`
* `ContinuousLinearMap.tendsto_pointwiseConvergence_posSqrt_of_antitone`
* `ContinuousLinearMap.tendsto_posSqrt_of_monotone`
* `ContinuousLinearMap.tendsto_pointwiseConvergence_posSqrt_of_monotone`
* `ContinuousLinearMap.exists_antitone_posSqrt_sotLimit_finTwo`

## References

* James Tian, *Alternating Weighted Residual Flows and the Non-Commutative Gap*,
  arXiv:2512.06968 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct NNReal

namespace ContinuousLinearMap

section NormLeOne

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For a positive bounded operator `T` on an inner product space over `RCLike 𝕜`, `‖T‖ ≤ 1` if and
only if `T ≤ 1` in the Loewner order. -/
theorem norm_le_one_iff_le_one_of_nonneg {T : H →L[𝕜] H} (hT : 0 ≤ T) :
    ‖T‖ ≤ 1 ↔ T ≤ 1 := by
  have hT_pos : T.IsPositive := nonneg_iff_isPositive.mp hT
  constructor
  · intro hnorm
    rw [le_def, isPositive_def]
    refine ⟨isPositive_one.isSymmetric.sub hT_pos.isSymmetric, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      inner_self_eq_norm_sq]
    have h1 : RCLike.re ⟪T x, x⟫_𝕜 ≤ ‖T x‖ * ‖x‖ := re_inner_le_norm (T x) x
    have h2 : ‖T x‖ * ‖x‖ ≤ ‖x‖ ^ 2 := by
      calc ‖T x‖ * ‖x‖
          ≤ (1 * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (T.le_of_opNorm_le hnorm x) (norm_nonneg x)
        _ = ‖x‖ ^ 2 := by ring
    linarith
  · intro hle
    refine hT_pos.opNorm_le_of_re_inner_le zero_le_one fun y ↦ ?_
    have hpos : 0 ≤ RCLike.re ⟪(1 - T) y, y⟫_𝕜 := (le_def.mp hle).re_inner_nonneg_left y
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      inner_self_eq_norm_sq] at hpos
    linarith

private lemma opNorm_le_of_nonneg_of_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  refine (nonneg_iff_isPositive.mp hA).opNorm_le_of_re_inner_le (norm_nonneg B) fun y ↦ ?_
  have hpos : 0 ≤ RCLike.re ⟪(B - A) y, y⟫_𝕜 := (le_def.mp hAB).re_inner_nonneg_left y
  simp only [sub_apply, inner_sub_left, map_sub] at hpos
  have hBy : RCLike.re ⟪B y, y⟫_𝕜 ≤ ‖B‖ * ‖y‖ ^ 2 := by
    calc RCLike.re ⟪B y, y⟫_𝕜 ≤ ‖B y‖ * ‖y‖ := re_inner_le_norm (B y) y
      _ ≤ (‖B‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg y)
      _ = ‖B‖ * ‖y‖ ^ 2 := by ring
  linarith

end NormLeOne

section RealComplexification

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma nonneg_complexifyL2_iff {D : X →L[ℝ] X} :
    0 ≤ D.complexifyL2 ↔ 0 ≤ D := by
  simp only [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_complexifyL2_iff,
    reApplyInnerSelf_apply]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h z ↦ ?_⟩
  · have hx := h (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
    simpa [WithLp.complexification_re_inner] using hx
  · have hre := h z.ofLp.re
    have him := h z.ofLp.im
    change 0 ≤ ⟪D z.ofLp.re, z.ofLp.re⟫_ℝ at hre
    change 0 ≤ ⟪D z.ofLp.im, z.ofLp.im⟫_ℝ at him
    have hz : RCLike.re ⟪D.complexifyL2 z, z⟫_ℂ =
        ⟪D z.ofLp.re, z.ofLp.re⟫_ℝ + ⟪D z.ofLp.im, z.ofLp.im⟫_ℝ := by
      simp [WithLp.complexification_re_inner]
    linarith

private lemma complexifyL2_le_complexifyL2_iff {A B : X →L[ℝ] X} :
    A.complexifyL2 ≤ B.complexifyL2 ↔ A ≤ B := by
  have hsub : (B - A).complexifyL2 = B.complexifyL2 - A.complexifyL2 := by
    simpa only [complexifyL2StarAlgHom_apply] using map_sub (complexifyL2StarAlgHom X) B A
  rw [← sub_nonneg, ← hsub, nonneg_complexifyL2_iff, sub_nonneg]

private lemma complexifyL2_sqrt {T : X →L[ℝ] X} (hT : 0 ≤ T) :
    (CFC.sqrt T).complexifyL2 = CFC.sqrt T.complexifyL2 := by
  have hpos : 0 ≤ (CFC.sqrt T).complexifyL2 := nonneg_complexifyL2_iff.mpr (CFC.sqrt_nonneg T)
  have hsq : (CFC.sqrt T).complexifyL2 * (CFC.sqrt T).complexifyL2 = T.complexifyL2 := by
    simpa only [complexifyL2StarAlgHom_apply, CFC.sqrt_mul_sqrt_self T hT] using
      (map_mul (complexifyL2StarAlgHom X) (CFC.sqrt T) (CFC.sqrt T)).symm
  exact (CFC.sqrt_unique hsq hpos).symm

private lemma sqrt_le_sqrt_real {A B : X →L[ℝ] X} (hA : 0 ≤ A) (hAB : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B := by
  have hB : 0 ≤ B := hA.trans hAB
  rw [← complexifyL2_le_complexifyL2_iff, complexifyL2_sqrt hA, complexifyL2_sqrt hB]
  exact CFC.sqrt_le_sqrt _ _ (complexifyL2_le_complexifyL2_iff.mpr hAB)

end RealComplexification

section OrderAndCommute

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

section RealAlgebra

attribute [local instance] realAlgebra realIsScalarTower

private lemma posSqrt_eq_sqrt_realAlgebra (T : H →L[𝕜] H) : T.posSqrt = CFC.sqrt T :=
  rfl

private lemma posSqrt_of_not_nonneg {T : H →L[𝕜] H} (hT : ¬ 0 ≤ T) : T.posSqrt = 0 := by
  rw [posSqrt_eq_sqrt_realAlgebra]
  exact CFC.sqrt_of_not_nonneg hT

/-- Any bounded operator commuting with `T` also commutes with `T.posSqrt`. -/
theorem _root_.Commute.posSqrt_right {P T : H →L[𝕜] H} (h : Commute P T) :
    Commute P T.posSqrt := by
  rw [posSqrt_eq_sqrt_realAlgebra]
  exact (h.symm.cfcₙ_nnreal NNReal.sqrt).symm

end RealAlgebra

/-- If `T` commutes with `P`, then `T.posSqrt` commutes with `P`. -/
theorem _root_.Commute.posSqrt_left {T P : H →L[𝕜] H} (h : Commute T P) :
    Commute T.posSqrt P :=
  (h.symm.posSqrt_right).symm

/-- **Löwner–Heinz operator monotonicity at exponent `1/2`**: if `A ≤ B` in `H →L[𝕜] H` for a
Hilbert space `H` over `RCLike 𝕜`, then `A.posSqrt ≤ B.posSqrt`. -/
@[gcongr]
theorem posSqrt_mono {A B : H →L[𝕜] H} (h : A ≤ B) : A.posSqrt ≤ B.posSqrt := by
  by_cases hA : 0 ≤ A
  · have hB : 0 ≤ B := hA.trans h
    let := InnerProductSpace.rclikeToReal 𝕜 H
    have hnonneg_iff : ∀ D : H →L[𝕜] H, 0 ≤ D.restrictScalars ℝ ↔ 0 ≤ D := fun D ↦ by
      simp only [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_restrictScalars_iff,
        reApplyInnerSelf_apply, coe_restrictScalars', real_inner_eq_re_inner 𝕜, RCLike.re_to_real]
    have hle_iff : ∀ C D : H →L[𝕜] H, C.restrictScalars ℝ ≤ D.restrictScalars ℝ ↔ C ≤ D :=
      fun C D ↦ by rw [← sub_nonneg, ← restrictScalars_sub, hnonneg_iff, sub_nonneg]
    have hsqrt_eq : ∀ {T : H →L[𝕜] H}, 0 ≤ T →
        T.posSqrt.restrictScalars ℝ = CFC.sqrt (T.restrictScalars ℝ) := fun {T} hT ↦ by
      have hpos : 0 ≤ T.posSqrt.restrictScalars ℝ := (hnonneg_iff _).mpr (posSqrt_nonneg T)
      have hsq : T.posSqrt.restrictScalars ℝ * T.posSqrt.restrictScalars ℝ =
          T.restrictScalars ℝ := by
        change (T.posSqrt ∘L T.posSqrt).restrictScalars ℝ = T.restrictScalars ℝ
        rw [posSqrt_comp_posSqrt hT]
      exact (CFC.sqrt_unique hsq hpos).symm
    rw [← hle_iff, hsqrt_eq hA, hsqrt_eq hB]
    exact sqrt_le_sqrt_real ((hnonneg_iff A).mpr hA) ((hle_iff A B).mpr h)
  · rw [posSqrt_of_not_nonneg hA]
    exact posSqrt_nonneg B

/-- The positive square root `posSqrt` is operator monotone with respect to the Loewner order. -/
theorem monotone_posSqrt : Monotone (posSqrt : (H →L[𝕜] H) → (H →L[𝕜] H)) :=
  fun _ _ h ↦ posSqrt_mono h

end OrderAndCommute

section SOTLimits

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **SOT continuity of `posSqrt` along antitone nets**: if an antitone net `S` of bounded
operators on a Hilbert space over `RCLike 𝕜` is bounded below by `0 ≤ L` and converges pointwise
to `L`, then `(S i).posSqrt` converges pointwise to `L.posSqrt`. -/
theorem tendsto_posSqrt_of_antitone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {S : ι → H →L[𝕜] H} {L : H →L[𝕜] H} (hanti : Antitone S) (hL : 0 ≤ L)
    (hle : ∀ i, L ≤ S i) (hlim : ∀ x : H, Tendsto (fun i ↦ S i x) atTop (𝓝 (L x)))
    (x : H) :
    Tendsto (fun i ↦ (S i).posSqrt x) atTop (𝓝 (L.posSqrt x)) := by
  let R : ι → H →L[𝕜] H := fun i ↦ (S i).posSqrt
  have hR_anti : Antitone R := fun _ _ hij ↦ posSqrt_mono (hanti hij)
  have hR_bdd : ∀ i, L.posSqrt ≤ R i := fun i ↦ posSqrt_mono (hle i)
  obtain ⟨M, -, hR_lim, _, hLsqrt_le_M⟩ :=
    exists_sotLimit_of_antitone_bddBelow (isSelfAdjoint_posSqrt L) hR_anti hR_bdd
  have hM_pos : 0 ≤ M := (posSqrt_nonneg L).trans hLsqrt_le_M
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hR_norm : ∀ᶠ i in atTop, ‖R i‖ ≤ ‖R i₀‖ :=
    (Filter.eventually_ge_atTop i₀).mono fun i hi ↦
      opNorm_le_of_nonneg_of_le (posSqrt_nonneg (S i)) (hR_anti hi)
  have hMM : M ∘L M = L := by
    ext y
    have hsq := tendsto_comp_apply_of_eventually_norm_le hR_lim hR_lim hR_norm y
    have hS_eq : (fun i ↦ (R i).comp (R i) y) = fun i ↦ S i y := by
      ext i
      exact posSqrt_posSqrt_apply (hL.trans (hle i)) y
    rw [hS_eq] at hsq
    exact tendsto_nhds_unique hsq (hlim y)
  have hM_eq : M = L.posSqrt := (eq_posSqrt_iff hL).mpr ⟨hM_pos, hMM⟩
  exact hM_eq ▸ hR_lim x

/-- **SOT continuity of `posSqrt` along antitone nets (`PointwiseConvergenceCLM` form)**: if an
antitone net `S` bounded below by `0 ≤ L` converges to `L` in `H →Lₚₜ[𝕜] H`, then `(S i).posSqrt`
converges to `L.posSqrt` in `H →Lₚₜ[𝕜] H`. -/
theorem tendsto_pointwiseConvergence_posSqrt_of_antitone
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {S : ι → H →L[𝕜] H} {L : H →L[𝕜] H} (hanti : Antitone S) (hL : 0 ≤ L)
    (hle : ∀ i, L ≤ S i)
    (hlim : Tendsto (fun i ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (S i)) atTop
      (𝓝 (toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H L))) :
    Tendsto (fun i ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (S i).posSqrt) atTop
      (𝓝 (toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H L.posSqrt)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr <|
    tendsto_posSqrt_of_antitone hanti hL hle
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim)

/-- **SOT continuity of `posSqrt` along monotone nets**: if a monotone net `S` of positive bounded
operators on a Hilbert space over `RCLike 𝕜` satisfies `S i ≤ L` for all `i` and converges
pointwise to `L`, then `(S i).posSqrt` converges pointwise to `L.posSqrt`. -/
theorem tendsto_posSqrt_of_monotone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {S : ι → H →L[𝕜] H} {L : H →L[𝕜] H} (hmono : Monotone S) (hpos : ∀ i, 0 ≤ S i)
    (hle : ∀ i, S i ≤ L) (hlim : ∀ x : H, Tendsto (fun i ↦ S i x) atTop (𝓝 (L x)))
    (x : H) :
    Tendsto (fun i ↦ (S i).posSqrt x) atTop (𝓝 (L.posSqrt x)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hL : 0 ≤ L := (hpos i₀).trans (hle i₀)
  let R : ι → H →L[𝕜] H := fun i ↦ (S i).posSqrt
  have hR_mono : Monotone R := fun _ _ hij ↦ posSqrt_mono (hmono hij)
  have hR_bdd : ∀ i, R i ≤ L.posSqrt := fun i ↦ posSqrt_mono (hle i)
  obtain ⟨M, -, hR_lim, hR_le_M, _⟩ :=
    exists_sotLimit_of_monotone_bddAbove (isSelfAdjoint_posSqrt L) hR_mono hR_bdd
  have hM_pos : 0 ≤ M := (posSqrt_nonneg (S i₀)).trans (hR_le_M i₀)
  have hR_norm : ∀ᶠ i in atTop, ‖R i‖ ≤ ‖L.posSqrt‖ :=
    Filter.Eventually.of_forall fun i ↦
      opNorm_le_of_nonneg_of_le (posSqrt_nonneg (S i)) (hR_bdd i)
  have hMM : M ∘L M = L := by
    ext y
    have hsq := tendsto_comp_apply_of_eventually_norm_le hR_lim hR_lim hR_norm y
    have hS_eq : (fun i ↦ (R i).comp (R i) y) = fun i ↦ S i y := by
      ext i
      exact posSqrt_posSqrt_apply (hpos i) y
    rw [hS_eq] at hsq
    exact tendsto_nhds_unique hsq (hlim y)
  have hM_eq : M = L.posSqrt := (eq_posSqrt_iff hL).mpr ⟨hM_pos, hMM⟩
  exact hM_eq ▸ hR_lim x

/-- **SOT continuity of `posSqrt` along monotone nets (`PointwiseConvergenceCLM` form)**: if a
monotone net `S` of positive bounded operators with `S i ≤ L` converges to `L` in `H →Lₚₜ[𝕜] H`,
then `(S i).posSqrt` converges to `L.posSqrt` in `H →Lₚₜ[𝕜] H`. -/
theorem tendsto_pointwiseConvergence_posSqrt_of_monotone
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {S : ι → H →L[𝕜] H} {L : H →L[𝕜] H} (hmono : Monotone S) (hpos : ∀ i, 0 ≤ S i)
    (hle : ∀ i, S i ≤ L)
    (hlim : Tendsto (fun i ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (S i)) atTop
      (𝓝 (toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H L))) :
    Tendsto (fun i ↦ toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H (S i).posSqrt) atTop
      (𝓝 (toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) H H L.posSqrt)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr <|
    tendsto_posSqrt_of_monotone hmono hpos hle
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim)

end SOTLimits

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Concrete non-scalar witness on `EuclideanSpace 𝕜 (Fin 2)` for SOT antitone continuity of
`posSqrt`: there exist a nonzero, non-invertible orthogonal projection `L` and a non-constant
antitone sequence `S` bounded below by `L` such that `S n → L` and `(S n).posSqrt → L.posSqrt`
in the strong operator topology. -/
theorem exists_antitone_posSqrt_sotLimit_finTwo :
    ∃ (S : ℕ → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (L : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
      IsStarProjection L ∧ 0 ≤ L ∧ L ≠ 0 ∧ ¬ IsUnit L ∧ S 0 ≠ L ∧
        Antitone S ∧ (∀ n, L ≤ S n) ∧
        (∀ x, Tendsto (fun n ↦ S n x) atTop (𝓝 (L x))) ∧
        (∀ x, Tendsto (fun n ↦ (S n).posSqrt x) atTop (𝓝 (L.posSqrt x))) := by
  let e0 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  let P0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 e0 e0
  let P1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    InnerProductSpace.rankOne 𝕜 e1 e1
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let S : ℕ → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    fun n ↦ P0 + (c n : 𝕜) • P1
  have he01 : ⟪e0, e1⟫_𝕜 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have hnorm_e0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm_e1 : ‖e1‖ = 1 := by simp [e1]
  have hP0_pos : P0.IsPositive := InnerProductSpace.isPositive_rankOne_self e0
  have hP1_pos : P1.IsPositive := InnerProductSpace.isPositive_rankOne_self e1
  have hP0_e0 : P0 e0 = e0 := by simp [P0, InnerProductSpace.rankOne_apply, hnorm_e0]
  have hP0_e1 : P0 e1 = 0 := by simp [P0, InnerProductSpace.rankOne_apply, he01]
  have hP1_e1 : P1 e1 = e1 := by simp [P1, InnerProductSpace.rankOne_apply, hnorm_e1]
  have hP0_proj : IsStarProjection P0 := by
    refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, hP0_pos.isSelfAdjoint⟩
    change P0 (P0 x) = P0 x
    rw [show P0 x = ⟪e0, x⟫_𝕜 • e0 from InnerProductSpace.rankOne_apply e0 e0 x, map_smul, hP0_e0]
  have hP0_nonneg : 0 ≤ P0 := nonneg_iff_isPositive.mpr hP0_pos
  have hP0_ne : P0 ≠ 0 := by
    intro h0
    have h1 : ‖P0 e0‖ = 0 := by simp [h0]
    rw [hP0_e0, hnorm_e0] at h1
    norm_num at h1
  have hP0_not_unit : ¬ IsUnit P0 := by
    rintro ⟨u, hu⟩
    have h1 : (↑u⁻¹ : _ →L[𝕜] _) (P0 e1) = e1 := by
      rw [← hu]
      exact congr($(u.inv_mul) e1)
    rw [hP0_e1, map_zero] at h1
    have h2 : ‖e1‖ = 0 := by rw [← h1, norm_zero]
    linarith
  have hS0_ne : S 0 ≠ P0 := by
    intro h0
    have h1 := congr($h0 e1)
    simp only [S, c, Nat.cast_zero, zero_add, inv_one, RCLike.ofReal_one, one_smul, add_apply,
      hP0_e1, hP1_e1, zero_add] at h1
    have h2 : ‖e1‖ = 0 := by rw [h1, norm_zero]
    linarith
  have hc_anti : Antitone c := fun m n hmn ↦ by
    dsimp only [c]
    exact inv_anti₀ (by positivity) (by gcongr)
  have hS_anti : Antitone S := fun m n hmn ↦ by
    rw [le_def]
    have hsub : S m - S n = (((c m - c n : ℝ) : 𝕜) • P1) := by
      simp only [S, RCLike.ofReal_sub, sub_smul]
      abel
    rw [hsub]
    exact hP1_pos.smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (sub_nonneg.mpr (hc_anti hmn)))
  have hS_ge : ∀ n, P0 ≤ S n := fun n ↦ by
    rw [le_def]
    have hsub : S n - P0 = ((c n : 𝕜) • P1) := add_sub_cancel_left P0 _
    rw [hsub]
    exact hP1_pos.smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := 𝕜)).mpr (by dsimp only [c]; positivity))
  have hS_lim : ∀ x, Tendsto (fun n ↦ S n x) atTop (𝓝 (P0 x)) := fun x ↦ by
    have hc0 : Tendsto c atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hck0 : Tendsto (fun n ↦ (c n : 𝕜)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, RCLike.ofReal_zero] using
        (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hc0
    have hsmul : Tendsto (fun n ↦ P0 x + (c n : 𝕜) • P1 x) atTop (𝓝 (P0 x + (0 : 𝕜) • P1 x)) :=
      tendsto_const_nhds.add (hck0.smul_const (P1 x))
    simpa only [S, add_apply, smul_apply, zero_smul, add_zero] using hsmul
  exact ⟨S, P0, hP0_proj, hP0_nonneg, hP0_ne, hP0_not_unit, hS0_ne, hS_anti, hS_ge, hS_lim,
    tendsto_posSqrt_of_antitone hS_anti hP0_nonneg hS_ge hS_lim⟩

end Witnesses

end ContinuousLinearMap
