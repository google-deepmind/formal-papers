module

public import PaperLib.Geometry.Lie.BCHSeries
public import PaperLib.Geometry.Lie.Nilmanifold

import PaperLib.Geometry.Lie.Exponential.Expansions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RepresentationTheory.Lie.Ado.CharacteristicZero

/-!
# Nilpotency of Lie Algebras and Global BCH Polynomiality

This module establishes the Lie-algebraic and Baker--Campbell--Hausdorff (BCH) foundations for
nilpotent smooth real Lie groups and Lie algebras:

1. Lie-algebra nilpotency from group nilpotency via iterated commutator differentials at `1`
   (`PaperLib.LieGroup.lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent`,
   `PaperLib.LieGroup.isLieNilpotent_of_isNilpotent`).
2. Global polynomiality, convergence, smoothness (`ContDiff ℝ ∞`), and associativity of the
   Baker--Campbell--Hausdorff series on nilpotent real Lie algebras
   (`PaperLib.LieAlgebra.bchTerm_eq_zero_of_lowerCentral_eq_bot`,
   `PaperLib.LieAlgebra.bchConverges_of_isNilpotent`,
   `PaperLib.LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot`,
   `PaperLib.LieAlgebra.contDiff_bch_of_isNilpotent`,
   `PaperLib.LieAlgebra.bch_assoc_of_isNilpotent`).

## Main results

- `PaperLib.LieGroup.lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent`: if `G` satisfies
  `γ_{s+1}(G) = ⊥`, then `γ_{s+1}(𝔤) = ⊥`.
- `PaperLib.LieGroup.isLieNilpotent_of_isNilpotent`: every nilpotent finite-dimensional Hausdorff
  smooth real Lie group has a nilpotent Lie algebra.
- `PaperLib.LieAlgebra.bchTerm_eq_zero_of_lowerCentral_eq_bot`,
  `PaperLib.LieAlgebra.bchConverges_of_isNilpotent`,
  `PaperLib.LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot`,
  `PaperLib.LieAlgebra.contDiff_bch_of_isNilpotent`,
  `PaperLib.LieAlgebra.bch_assoc_of_isNilpotent`: global convergence, finite polynomiality, `C^∞`
  regularity, and global associativity of `LieAlgebra.bch` on nilpotent real Lie algebras.

## References

- L. J. Corwin and F. P. Greenleaf, *Representations of Nilpotent Lie Groups and Their
  Applications*, Cambridge University Press, 1990, Section 1.2.
- V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Graduate Texts in
  Mathematics **102**, Springer, 1984, Section 3.6.
* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace PaperLib

/-! ### 1. Lie-Algebra Nilpotency from Group Nilpotency -/

namespace LieGroup

section NilpotentLieAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private lemma mfderiv_conj_mul_inv_one {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] (g : G) :
    mfderiv I I (fun y : G ↦ g * y * g⁻¹ * y⁻¹) 1 =
      (TauCeti.Lie.tangentAd (I := I) g).toLinearMap.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (TangentSpace I (1 : G)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let c₁ : G → G := fun y ↦ g * y * g⁻¹
  let c₂ : G → G := fun y ↦ y⁻¹
  have hsm₁ : ContMDiff I I ∞ c₁ := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hc₁ : HasMFDerivAt I I c₁ 1
      (TauCeti.Lie.tangentAd (I := I) g).toLinearMap.toContinuousLinearMap := by
    have hd : HasMFDerivAt I I c₁ 1 (mfderiv I I c₁ 1) :=
      (hsm₁.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    refine hd.congr_mfderiv ?_
    ext v
    have hcongr : mfderiv I I c₁ 1 =
        mfderiv I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) g) 1 :=
      mfderiv_congr (I := I) (I' := I)
        (funext fun x ↦ (TauCeti.Lie.conjDiffeomorph_apply g x).symm)
    rw [hcongr]
    change mfderiv I I (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) g) 1 v =
      (TauCeti.Lie.tangentAd (I := I) g) v
    rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
  have hc₂ : HasMFDerivAt I I c₂ 1 (-ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))) := by
    have hd : HasMFDerivAt I I c₂ 1 (mfderiv I I c₂ 1) :=
      ((contMDiff_inv I ∞ (1 : G)).mdifferentiableAt (by simp)).hasMFDerivAt
    refine hd.congr_mfderiv ?_
    ext v
    have hinv := GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField (I := I) (G := G) v 1
    have h1 : (fun x : G ↦ (1 : G) * x) = id := funext one_mul
    have h2 : (fun x : G ↦ x * (1 : G)⁻¹) = id := funext fun x ↦ by simp
    rw [GroupLieAlgebra.mulInvariantVectorField_apply, mulRightInvariantVectorField_apply,
      h1, h2, mfderiv_id] at hinv
    exact hinv
  have hmul : HasMFDerivAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1)
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1)) :=
    ((contMDiff_mul I ∞ (1, 1)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hmul' : HasMFDerivAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (c₁ 1, c₂ 1)
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (1, 1)) := by
    rw [show (c₁ 1, c₂ 1) = (1, 1) by simp [c₁, c₂]]
    exact hmul
  have hcomp := hmul'.comp 1 (hc₁.prodMk hc₂)
  change mfderiv I I ((fun p : G × G ↦ p.1 * p.2) ∘ fun y ↦ (c₁ y, c₂ y)) 1 = _
  rw [hcomp.mfderiv]
  ext v
  have htan := tangentMap_mul_prod_apply (I := I) (G := G)
    (⟨1, (TauCeti.Lie.tangentAd (I := I) g) v⟩ : TangentBundle I G)
    (⟨1, (-v : TangentSpace I (1 : G))⟩ : TangentBundle I G)
  have hsnd := congrArg Bundle.TotalSpace.snd htan
  have h1 : (fun x : G ↦ x * (1 : G)) = id := funext mul_one
  have h2 : (fun x : G ↦ (1 : G) * x) = id := funext one_mul
  rw [h1, h2, mfderiv_id] at hsnd
  have hsnd' : (mfderiv (I.prod I) I (fun r : G × G ↦ r.1 * r.2) (1, 1))
      ((TauCeti.Lie.tangentAd (I := I) g) v, -v) =
      (TauCeti.Lie.tangentAd (I := I) g) v - v := by
    simp only [tangentMap, equivTangentBundleProd, sub_eq_add_neg] at hsnd ⊢
    exact hsnd
  exact hsnd'

private def iterComm {G : Type*} [Group G] : (k : ℕ) → (Fin k → G) → G → G
  | 0, _, y => y
  | _ + 1, gs, y =>
    let z := iterComm _ (fun i ↦ gs i.succ) y
    gs 0 * z * (gs 0)⁻¹ * z⁻¹

private lemma iterComm_spec {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] (k : ℕ) (gs : Fin k → G) :
    (∀ y : G, iterComm k gs y ∈ Group.lowerCentralFiltration G (k + 1)) ∧
      iterComm k gs 1 = 1 ∧
      ContMDiff I I ∞ (iterComm k gs) ∧
      mfderiv I I (iterComm k gs) 1 =
        (List.ofFn fun j : Fin k ↦
          (TauCeti.Lie.tangentAd (I := I) (gs j)).toLinearMap.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))).prod := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ by simp, rfl, contMDiff_id, ?_⟩
    change mfderiv I I id 1 = ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))
    rw [mfderiv_id]
  | succ k ih =>
    rcases ih (fun i ↦ gs i.succ) with ⟨hmem, h1, hsm, hderiv⟩
    have hsm_c : ContMDiff I I ∞ (fun y : G ↦ gs 0 * y * (gs 0)⁻¹ * y⁻¹) :=
      ((contMDiff_const.mul contMDiff_id).mul contMDiff_const).mul (contMDiff_inv I ∞)
    have hmem' : ∀ y : G, iterComm (k + 1) gs y ∈ Group.lowerCentralFiltration G (k + 2) := by
      intro y
      rw [Group.lowerCentralFiltration_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (gs 0))
        (by simpa [Group.lowerCentralFiltration_succ] using hmem y)
    have h1' : iterComm (k + 1) gs 1 = 1 := by simp [iterComm, h1]
    have hsm' : ContMDiff I I ∞ (iterComm (k + 1) gs) := hsm_c.comp hsm
    have hd_c : HasMFDerivAt I I (fun y : G ↦ gs 0 * y * (gs 0)⁻¹ * y⁻¹)
        (iterComm k (fun i ↦ gs i.succ) 1)
        ((TauCeti.Lie.tangentAd (I := I) (gs 0)).toLinearMap.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))) := by
      rw [h1, ← mfderiv_conj_mul_inv_one (I := I) (gs 0)]
      exact (hsm_c.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have hd_F : HasMFDerivAt I I (iterComm k (fun i ↦ gs i.succ)) 1
        (List.ofFn fun j : Fin k ↦
          (TauCeti.Lie.tangentAd (I := I) (gs j.succ)).toLinearMap.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))).prod := by
      rw [← hderiv]
      exact (hsm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    refine ⟨hmem', h1', hsm', ?_⟩
    change mfderiv I I ((fun y : G ↦ gs 0 * y * (gs 0)⁻¹ * y⁻¹) ∘
      iterComm k (fun i ↦ gs i.succ)) 1 = _
    rw [(hd_c.comp 1 hd_F).mfderiv, List.ofFn_succ, List.prod_cons]
    rfl

private lemma adCLM_prod_eq_zero_of_AdCLM_prod {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [BoundarylessManifold I G] {s : ℕ}
    (hAd : ∀ gs : Fin s → G,
      (List.ofFn fun j : Fin s ↦
        LeftInvariantDerivation.AdCLM I (gs j) -
          ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod = 0) :
    ∀ (k : ℕ) (_hk : k ≤ s) (Xs : Fin k → LeftInvariantDerivation I G) (gs : Fin (s - k) → G),
      (List.ofFn fun j : Fin k ↦ LeftInvariantDerivation.adCLM I G (Xs j)).prod *
        (List.ofFn fun j : Fin (s - k) ↦
          LeftInvariantDerivation.AdCLM I (gs j) -
            ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod = 0 := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have htend_ad : ∀ X : LeftInvariantDerivation I G,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
        ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)))
        (𝓝[≠] 0) (𝓝 (LeftInvariantDerivation.adCLM I G X)) := by
    intro X
    have hbig := LeftInvariantDerivation.isBigO_AdCLM_lieExp_sub_linear (I := I) (G := G)
    have hcont : Continuous (fun t : ℝ ↦ t • X) := continuous_id.smul continuous_const
    have h0 : Tendsto (fun t : ℝ ↦ t • X) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨C, _hC_nonneg, hC⟩ := (hbig.comp_tendsto h0).exists_nonneg
    have hrem : Tendsto (fun t : ℝ ↦ t⁻¹ • (LeftInvariantDerivation.AdCLM I
        (lieExp (I := I) (t • X)) - (1 + LeftInvariantDerivation.adCLM I G (t • X))))
        (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (g := fun t : ℝ ↦ C * ‖X‖ ^ 2 * |t|)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hC.bound] with t ht0 htC
        rw [norm_smul, norm_inv, Real.norm_eq_abs]
        have ht_pos : 0 < |t| := abs_pos.mpr ht0
        have htC' : ‖LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
            (1 + LeftInvariantDerivation.adCLM I G (t • X))‖ ≤ C * ‖‖t • X‖ ^ 2‖ := by
          simpa only [Function.comp_apply] using htC
        calc |t|⁻¹ * ‖LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
              (1 + LeftInvariantDerivation.adCLM I G (t • X))‖
          _ ≤ |t|⁻¹ * (C * ‖‖t • X‖ ^ 2‖) := by gcongr
          _ = |t|⁻¹ * (C * (t ^ 2 * ‖X‖ ^ 2)) := by
              rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          _ = C * ‖X‖ ^ 2 * |t| := by
              rw [← sq_abs t, sq]; field_simp [ht_pos.ne']
      · have hlim : Tendsto (fun t : ℝ ↦ C * ‖X‖ ^ 2 * |t|) (𝓝[≠] 0) (𝓝 (C * ‖X‖ ^ 2 * |0|)) :=
          ((continuous_const.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using hlim
    have heq : (fun t : ℝ ↦ t⁻¹ • (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
        ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G))) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ t⁻¹ • (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
          (1 + LeftInvariantDerivation.adCLM I G (t • X))) +
          LeftInvariantDerivation.adCLM I G X := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      have hlin : LeftInvariantDerivation.adCLM I G (t • X) =
          t • LeftInvariantDerivation.adCLM I G X := map_smul _ t X
      rw [hlin, show ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G) = 1 from rfl]
      have hid : t⁻¹ • (t • LeftInvariantDerivation.adCLM I G X) =
          LeftInvariantDerivation.adCLM I G X := by
        rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
      calc t⁻¹ • (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) - 1)
        _ = t⁻¹ • ((LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
              (1 + t • LeftInvariantDerivation.adCLM I G X)) +
              t • LeftInvariantDerivation.adCLM I G X) := by abel_nf
        _ = t⁻¹ • (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
              (1 + t • LeftInvariantDerivation.adCLM I G X)) +
              LeftInvariantDerivation.adCLM I G X := by rw [smul_add, hid]
    simpa using (hrem.add tendsto_const_nhds).congr' heq.symm
  intro k
  induction k with
  | zero =>
    intro _ Xs gs
    simpa using hAd gs
  | succ k ih =>
    intro hk Xs gs
    let A := (List.ofFn fun j : Fin k ↦
      LeftInvariantDerivation.adCLM I G (Fin.init Xs j)).prod
    let B := (List.ofFn fun j : Fin (s - (k + 1)) ↦
      LeftInvariantDerivation.AdCLM I (gs j) -
        ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod
    let X := Xs (Fin.last k)
    have hsn : s - k = (s - (k + 1)) + 1 := by omega
    let gs' : ℝ → Fin (s - k) → G := fun t j ↦
      (Fin.cons (lieExp (I := I) (t • X)) gs : Fin (s - (k + 1) + 1) → G) (Fin.cast hsn j)
    have hzero : ∀ t : ℝ, (t ≠ 0) →
        A * (t⁻¹ • (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
          ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G))) * B = 0 := by
      intro t _
      have hih := ih (by omega) (Fin.init Xs) (gs' t)
      have hcast : (List.ofFn fun j : Fin (s - k) ↦
          LeftInvariantDerivation.AdCLM I (gs' t j) -
            ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod =
          (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
            ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)) * B := by
        have hlen : (List.ofFn fun j : Fin (s - k) ↦
            LeftInvariantDerivation.AdCLM I (gs' t j) -
              ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)) =
            (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
              ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)) ::
            (List.ofFn fun j : Fin (s - (k + 1)) ↦
              LeftInvariantDerivation.AdCLM I (gs j) -
                ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)) := by
          refine List.ext_getElem (by simp [hsn]) fun i hi₁ hi₂ ↦ ?_
          rcases i with _ | i
          · simp [gs']
          · simp only [List.getElem_ofFn, List.getElem_cons_succ, gs']
            congr 2
        rw [hlen, List.prod_cons]
      change A * (List.ofFn fun j : Fin (s - k) ↦ _).prod = 0 at hih
      rw [hcast] at hih
      calc A * (t⁻¹ • (LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
            ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G))) * B
        _ = t⁻¹ • (A * ((LeftInvariantDerivation.AdCLM I (lieExp (I := I) (t • X)) -
              ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)) * B)) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = t⁻¹ • 0 := by rw [hih]
        _ = 0 := smul_zero _
    have hlim : Tendsto (fun t : ℝ ↦ A * (t⁻¹ • (LeftInvariantDerivation.AdCLM I
        (lieExp (I := I) (t • X)) -
        ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G))) * B)
        (𝓝[≠] 0) (𝓝 (A * LeftInvariantDerivation.adCLM I G X * B)) :=
      ((tendsto_const_nhds.mul (htend_ad X)).mul tendsto_const_nhds)
    have hlim0 : Tendsto (fun t : ℝ ↦ A * (t⁻¹ • (LeftInvariantDerivation.AdCLM I
        (lieExp (I := I) (t • X)) -
        ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G))) * B)
        (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hzero t ht).symm)
    have hprod_eq := tendsto_nhds_unique hlim hlim0
    have hA_eq : (List.ofFn fun j : Fin (k + 1) ↦
        LeftInvariantDerivation.adCLM I G (Xs j)).prod =
        A * LeftInvariantDerivation.adCLM I G X := by
      rw [List.ofFn_succ', List.prod_concat]; rfl
    change (List.ofFn fun j : Fin (k + 1) ↦ LeftInvariantDerivation.adCLM I G (Xs j)).prod * B = 0
    rw [hA_eq, hprod_eq]

private lemma mem_lowerCentralFiltration_adCLM_eq_zero {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
    [BoundarylessManifold I G] :
    ∀ (k m : ℕ) (Xs : Fin m → LeftInvariantDerivation I G) (v : LeftInvariantDerivation I G),
      v ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation I G) (k + 1) →
      (∀ (Ys : Fin (m + k) → LeftInvariantDerivation I G) (Z : LeftInvariantDerivation I G),
        (List.ofFn fun j : Fin (m + k) ↦ LeftInvariantDerivation.adCLM I G (Ys j)).prod Z = 0) →
      (List.ofFn fun j : Fin m ↦ LeftInvariantDerivation.adCLM I G (Xs j)).prod v = 0 := by
  intro k
  induction k with
  | zero =>
    intro m Xs v _ hYs
    exact hYs Xs v
  | succ k ih =>
    intro m Xs v hv hYs
    rw [LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega),
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hv
    rintro _ ⟨a, -, b, hb, rfl⟩
    have hb' : b ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation I G) (k + 1) := hb
    let Xs' : Fin (m + 1) → LeftInvariantDerivation I G :=
      Fin.snoc (α := fun _ ↦ LeftInvariantDerivation I G) Xs a
    have hsnoc : (List.ofFn fun j : Fin m ↦ LeftInvariantDerivation.adCLM I G (Xs j)).prod ⁅a, b⁆ =
        (List.ofFn fun j : Fin (m + 1) ↦ LeftInvariantDerivation.adCLM I G (Xs' j)).prod b := by
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Xs', Fin.snoc_castSucc, Fin.snoc_last, mul_apply_eq_comp,
        LeftInvariantDerivation.adCLM_apply]
    rw [hsnoc]
    refine ih (m + 1) Xs' b hb' fun Ys Z ↦ ?_
    have hcast : (List.ofFn fun j : Fin (m + 1 + k) ↦ LeftInvariantDerivation.adCLM I G (Ys j)) =
        List.ofFn fun j : Fin (m + (k + 1)) ↦
          LeftInvariantDerivation.adCLM I G ((Ys ∘ Fin.cast (by omega)) j) :=
      List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ by
        simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]
    rw [hcast]
    exact hYs (Ys ∘ Fin.cast (by omega)) Z

/-- If `G` is a finite-dimensional Hausdorff smooth real Lie group satisfying
`γ_{s+1}(G) = ⊥`, then its Lie algebra `𝔤 = LeftInvariantDerivation I G` satisfies
`γ_{s+1}(𝔤) = ⊥`. -/
theorem lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G]
    [LieGroup I ∞ G] [BoundarylessManifold I G]
    {s : ℕ} (hs : Group.lowerCentralFiltration G (s + 1) = ⊥) :
    (LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation I G) (s + 1)).toSubmodule = ⊥ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let h1 : I.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h1
  have hAd : ∀ gs : Fin s → G,
      (List.ofFn fun j : Fin s ↦
        LeftInvariantDerivation.AdCLM I (gs j) -
          ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod = 0 := by
    intro gs
    obtain ⟨hmem, -, -, hderiv⟩ := iterComm_spec (I := I) s gs
    have hconst : iterComm s gs = fun _ ↦ 1 := funext fun y ↦ by
      rw [← Subgroup.mem_bot, ← hs]; exact hmem y
    have hm0 : mfderiv I I (iterComm s gs) 1 = 0 := by
      rw [hconst, mfderiv_const]
    have hprod_tan : (List.ofFn fun j : Fin s ↦
        (TauCeti.Lie.tangentAd (I := I) (gs j)).toLinearMap.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))).prod = 0 := by
      rw [← hderiv, hm0]; rfl
    refine ContinuousLinearMap.ext fun X ↦ e.injective ?_
    simp only [zero_apply, map_zero]
    have hconj : ∀ (k : ℕ) (hs : Fin k → G) (Y : LeftInvariantDerivation I G),
        e ((List.ofFn fun j : Fin k ↦ LeftInvariantDerivation.AdCLM I (hs j) -
          ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod Y) =
        (List.ofFn fun j : Fin k ↦
          (TauCeti.Lie.tangentAd (I := I) (hs j)).toLinearMap.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (TangentSpace I (1 : G))).prod (e Y) := by
      intro k hs Y
      induction k generalizing Y with
      | zero => simp
      | succ k ihk =>
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
        change e ((LeftInvariantDerivation.AdCLM I (hs 0) -
          ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G))
            ((List.ofFn fun j : Fin k ↦ LeftInvariantDerivation.AdCLM I (hs j.succ) -
              ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod Y)) = _
        rw [sub_apply, ContinuousLinearMap.coe_id', id_eq, map_sub,
          LeftInvariantDerivation.AdCLM_apply]
        dsimp only [e]
        rw [TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad]
        dsimp only [e] at ihk
        rw [ihk (fun i ↦ hs i.succ) Y]
        rfl
    change e ((List.ofFn fun j : Fin s ↦ LeftInvariantDerivation.AdCLM I (gs j) -
        ContinuousLinearMap.id ℝ (LeftInvariantDerivation I G)).prod X) = 0
    rw [hconj s gs X, hprod_tan, zero_apply]
  have had_s := adCLM_prod_eq_zero_of_AdCLM_prod hAd s le_rfl
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 := mem_lowerCentralFiltration_adCLM_eq_zero (I := I) s 0 Fin.elim0 v hv
    fun Ys Z ↦ by
      have h0 := had_s (Ys ∘ Fin.cast (by omega)) (Fin.elim0 ∘ Fin.cast (Nat.sub_self s))
      have hZ := DFunLike.congr_fun h0 Z
      have hcast : (List.ofFn fun j : Fin (0 + s) ↦ LeftInvariantDerivation.adCLM I G (Ys j)) =
          List.ofFn fun j : Fin s ↦
            LeftInvariantDerivation.adCLM I G ((Ys ∘ Fin.cast (by omega)) j) :=
        List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
          simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]
      rw [hcast]
      simpa using hZ
  simpa using hv0

/-- Every nilpotent finite-dimensional Hausdorff smooth real Lie group has a nilpotent Lie
algebra. -/
theorem isLieNilpotent_of_isNilpotent {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G]
    [LieGroup I ∞ G] [BoundarylessManifold I G] [Group.IsNilpotent G] :
    LieModule.IsNilpotent (LeftInvariantDerivation I G) (LeftInvariantDerivation I G) := by
  obtain ⟨s, hs⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  have hbot := lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent I
    (by rw [Group.lowerCentralFiltration_succ (G := G) s]; exact hs)
  rw [LieModule.isNilpotent_iff ℝ]
  refine ⟨s, ?_⟩
  rw [← LieAlgebra.lowerCentralFiltration_succ ℝ (LeftInvariantDerivation I G) s]
  exact LieSubmodule.toSubmodule_injective hbot

end NilpotentLieAlgebra

end LieGroup

/-! ### 2. Global Polynomiality and Associativity of BCH on Nilpotent Lie Algebras -/

namespace LieAlgebra

section BCHPolynomial

private lemma lieIdeal_oper_lowerCentralFiltration_le {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    ∀ j ℓ : ℕ, 1 ≤ j → 1 ≤ ℓ →
      ⁅_root_.LieAlgebra.lowerCentralFiltration ℝ L j,
          _root_.LieAlgebra.lowerCentralFiltration ℝ L ℓ⁆ ≤
        _root_.LieAlgebra.lowerCentralFiltration ℝ L (j + ℓ) := by
  intro j
  induction j with
  | zero => intro _ hj; omega
  | succ j ih =>
    intro ℓ _ hℓ
    rcases j with _ | j
    · rw [show 0 + 1 + ℓ = ℓ + 1 by omega, _root_.LieAlgebra.lowerCentralFiltration_one,
        ← _root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hℓ]
    · have hj1 : 1 ≤ j + 1 := by omega
      rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hj1,
        ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span']
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      change ⁅x, y⁆ ∈ (_root_.LieAlgebra.lowerCentralFiltration ℝ L (j + 1 + 1 + ℓ)).toSubmodule
      revert y
      refine Submodule.span_induction ?_ (fun _ _ ↦ by simp)
        (fun u v _ _ hu hv y hy ↦ by
          rw [add_lie]; exact Submodule.add_mem _ (hu y hy) (hv y hy))
        (fun c u _ hu y hy ↦ by
          rw [smul_lie]; exact Submodule.smul_mem _ c (hu y hy)) hx
      rintro _ ⟨a, -, b, hb, rfl⟩ y hy
      have hjac : ⁅⁅a, b⁆, y⁆ = ⁅a, ⁅b, y⁆⁆ - ⁅b, ⁅a, y⁆⁆ := by
        rw [lie_lie]
      rw [hjac]
      refine Submodule.sub_mem _ ?_ ?_
      · have hby : ⁅b, y⁆ ∈ _root_.LieAlgebra.lowerCentralFiltration ℝ L (j + 1 + ℓ) :=
          ih ℓ hj1 hℓ (LieSubmodule.lie_mem_lie hb hy)
        have h1 : ⁅a, ⁅b, y⁆⁆ ∈
            ⁅(⊤ : LieIdeal ℝ L), _root_.LieAlgebra.lowerCentralFiltration ℝ L (j + 1 + ℓ)⁆ :=
          LieSubmodule.lie_mem_lie trivial hby
        rw [← _root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega : 1 ≤ j + 1 + ℓ),
          show j + 1 + ℓ + 1 = j + 1 + 1 + ℓ by omega] at h1
        exact h1
      · have hay : ⁅a, y⁆ ∈ _root_.LieAlgebra.lowerCentralFiltration ℝ L (ℓ + 1) := by
          rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hℓ]
          exact LieSubmodule.lie_mem_lie trivial hy
        have h2 : ⁅b, ⁅a, y⁆⁆ ∈
            ⁅_root_.LieAlgebra.lowerCentralFiltration ℝ L (j + 1),
              _root_.LieAlgebra.lowerCentralFiltration ℝ L (ℓ + 1)⁆ :=
          LieSubmodule.lie_mem_lie hb hay
        have hle := ih (ℓ + 1) hj1 (by omega) h2
        rwa [show j + 1 + (ℓ + 1) = j + 1 + 1 + ℓ by omega] at hle

private lemma ad_pow_mem_lowerCentralFiltration {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (u v : L) (k : ℕ) :
    ((_root_.LieAlgebra.ad ℝ L v) ^ k) u ∈
      _root_.LieAlgebra.lowerCentralFiltration ℝ L (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply,
      show k + 1 + 1 = (k + 1) + 1 by omega,
      _root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega)]
    exact LieSubmodule.lie_mem_lie trivial ih

private lemma bchBracketCoeff_mem_lowerCentralFiltration {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {H : ℕ → L} (k r : ℕ) (hk : 1 ≤ k)
    (hH : ∀ j, 1 ≤ j → j ≤ r → H j ∈ _root_.LieAlgebra.lowerCentralFiltration ℝ L j) :
    _root_.LieAlgebra.bchBracketCoeff H k r ∈
      _root_.LieAlgebra.lowerCentralFiltration ℝ L (r + 1) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [_root_.LieAlgebra.bchBracketCoeff_succ]
    refine sum_mem fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have h1 := hH j hj1 hj.2
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [_root_.LieAlgebra.bchBracketCoeff_zero]
      have hrj : 1 ≤ r - j + 1 := by omega
      have h2 : ((r - j + 1 : ℕ) : ℝ) • H (r - j + 1) ∈
          _root_.LieAlgebra.lowerCentralFiltration ℝ L (r - j + 1) :=
        (_root_.LieAlgebra.lowerCentralFiltration ℝ L (r - j + 1)).smul_mem _
          (hH (r - j + 1) hrj (by omega))
      have hle := lieIdeal_oper_lowerCentralFiltration_le j (r - j + 1) hj1 hrj
        (LieSubmodule.lie_mem_lie h1 h2)
      rwa [show j + (r - j + 1) = r + 1 by omega] at hle
    · have hrj : 1 ≤ r - j + 1 := by omega
      have h2 := ih (r - j) hk_pos fun m hm1 hm2 ↦ hH m hm1 (by omega)
      have hle := lieIdeal_oper_lowerCentralFiltration_le j (r - j + 1) hj1 hrj
        (LieSubmodule.lie_mem_lie h1 h2)
      rwa [show j + (r - j + 1) = r + 1 by omega] at hle

private lemma bchTerm_mem_lowerCentralFiltration {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (u v : L) :
    ∀ n : ℕ, 1 ≤ n → _root_.LieAlgebra.bchTerm n u v ∈
      _root_.LieAlgebra.lowerCentralFiltration ℝ L n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · simp
    · rw [_root_.LieAlgebra.bchTerm_succ_succ]
      refine (_root_.LieAlgebra.lowerCentralFiltration ℝ L (m + 2)).smul_mem _ ?_
      refine sub_mem ((_root_.LieAlgebra.lowerCentralFiltration ℝ L (m + 2)).smul_mem _
        (ad_pow_mem_lowerCentralFiltration u v (m + 1))) ?_
      refine sum_mem fun j hj ↦
        (_root_.LieAlgebra.lowerCentralFiltration ℝ L (m + 2)).smul_mem _ ?_
      rw [Finset.mem_Icc] at hj
      exact bchBracketCoeff_mem_lowerCentralFiltration j (m + 1) hj.1 fun k hk1 hk2 ↦
        ih k (by omega) hk1

/-- In a real Lie algebra with `γ_{s+1}(L) = ⊥`, all homogeneous BCH terms of degree `n ≥ s + 1`
vanish. -/
theorem bchTerm_eq_zero_of_lowerCentral_eq_bot {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {s : ℕ} (hs : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥)
    (u v : L) {n : ℕ} (hn : s + 1 ≤ n) : _root_.LieAlgebra.bchTerm n u v = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · omega
  · have hmem := bchTerm_mem_lowerCentralFiltration u v n hn_pos
    have hle : _root_.LieAlgebra.lowerCentralFiltration ℝ L n ≤
        _root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1) :=
      _root_.LieAlgebra.antitone_lowerCentralFiltration ℝ L hn
    have h0 : _root_.LieAlgebra.bchTerm n u v ∈ (⊥ : Submodule ℝ L) := hs ▸ hle hmem
    exact (Submodule.mem_bot ℝ).mp h0

/-- In any nilpotent topological real Lie algebra, `LieAlgebra.BCHConverges u v` holds globally
for all `u, v`. -/
theorem bchConverges_of_isNilpotent {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [LieModule.IsNilpotent L L] (u v : L) :
    _root_.LieAlgebra.BCHConverges u v := by
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ L L).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  rw [_root_.LieAlgebra.bchConverges_iff]
  apply summable_of_ne_finset_zero (s := Finset.range (s + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  exact bchTerm_eq_zero_of_lowerCentral_eq_bot hbot u v hn

/-- On a nilpotent Hausdorff topological real Lie algebra with `γ_{s+1}(L) = ⊥`, `bch u v` equals
the finite sum of `bchTerm n u v` for `n ≤ s`. -/
theorem bch_eq_sum_of_lowerCentral_eq_bot {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] {s : ℕ}
    (hs : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥) (u v : L) :
    _root_.LieAlgebra.bch u v =
      ∑ n ∈ Finset.range (s + 1), _root_.LieAlgebra.bchTerm n u v := by
  rw [_root_.LieAlgebra.bch_def]
  apply tsum_eq_sum
  intro n hn
  exact bchTerm_eq_zero_of_lowerCentral_eq_bot hs u v (by simpa [Finset.mem_range] using hn)

private lemma contDiff_bchTerm_equiv {L E : Type*} [LieRing L] [LieAlgebra ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : L ≃ₗ[ℝ] E) :
    ∀ n : ℕ, ContDiff ℝ ∞
      (fun p : E × E ↦ e (_root_.LieAlgebra.bchTerm n (e.symm p.1) (e.symm p.2))) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let hlieB : ContDiff ℝ ∞ (fun p : E × E ↦ e ⁅e.symm p.1, e.symm p.2⁆) := by
    let B : E →L[ℝ] E →L[ℝ] E :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ LinearMap.toContinuousLinearMap
            { toFun := fun y ↦ e ⁅e.symm x, e.symm y⁆
              map_add' := fun y₁ y₂ ↦ by simp [lie_add]
              map_smul' := fun c y ↦ by simp [lie_smul] }
          map_add' := fun x₁ x₂ ↦ by ext y; simp [add_lie]
          map_smul' := fun c x ↦ by ext y; simp [smul_lie] }
    exact B.isBoundedBilinearMap.contDiff
  have had : ∀ k : ℕ, ContDiff ℝ ∞ (fun p : E × E ↦
      e (((_root_.LieAlgebra.ad ℝ L (e.symm p.2)) ^ k) (e.symm p.1))) := by
    intro k
    induction k with
    | zero => simpa using contDiff_fst
    | succ k ih =>
      have heq : (fun p : E × E ↦
          e (((_root_.LieAlgebra.ad ℝ L (e.symm p.2)) ^ (k + 1)) (e.symm p.1))) =
          fun p : E × E ↦ e ⁅e.symm p.2,
            e.symm (e (((_root_.LieAlgebra.ad ℝ L (e.symm p.2)) ^ k) (e.symm p.1)))⁆ := by
        ext p
        simp [pow_succ', _root_.LieAlgebra.ad_apply]
      rw [heq]
      exact hlieB.comp (contDiff_snd.prodMk ih)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simpa using contDiff_const
    · simpa using contDiff_fst.add contDiff_snd
    · have hcoeff : ∀ j d : ℕ, 1 ≤ j → d ≤ m + 1 → ContDiff ℝ ∞ (fun p : E × E ↦
          e (_root_.LieAlgebra.bchBracketCoeff
            (fun k ↦ _root_.LieAlgebra.bchTerm k (e.symm p.1) (e.symm p.2)) j d)) := by
        intro j
        induction j with
        | zero => intro _ hj _; omega
        | succ j ihj =>
          intro d _ hd
          simp only [_root_.LieAlgebra.bchBracketCoeff_succ, map_sum]
          refine ContDiff.sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · have heq : (fun p : E × E ↦ e ⁅_root_.LieAlgebra.bchTerm k (e.symm p.1) (e.symm p.2),
                _root_.LieAlgebra.bchBracketCoeff
                  (fun m' ↦ _root_.LieAlgebra.bchTerm m' (e.symm p.1) (e.symm p.2)) 0 (d - k)⁆) =
                fun p : E × E ↦ ((d - k + 1 : ℕ) : ℝ) •
                  e ⁅e.symm (e (_root_.LieAlgebra.bchTerm k (e.symm p.1) (e.symm p.2))),
                    e.symm (e (_root_.LieAlgebra.bchTerm (d - k + 1)
                      (e.symm p.1) (e.symm p.2)))⁆ := by
              ext p
              simp [_root_.LieAlgebra.bchBracketCoeff_zero]
            rw [heq]
            exact contDiff_const.smul
              (hlieB.comp ((ih k (by omega)).prodMk (ih (d - k + 1) (by omega))))
          · have heq : (fun p : E × E ↦ e ⁅_root_.LieAlgebra.bchTerm k (e.symm p.1) (e.symm p.2),
                _root_.LieAlgebra.bchBracketCoeff
                  (fun m' ↦ _root_.LieAlgebra.bchTerm m' (e.symm p.1) (e.symm p.2)) j (d - k)⁆) =
                fun p : E × E ↦
                  e ⁅e.symm (e (_root_.LieAlgebra.bchTerm k (e.symm p.1) (e.symm p.2))),
                    e.symm (e (_root_.LieAlgebra.bchBracketCoeff
                      (fun m' ↦ _root_.LieAlgebra.bchTerm m' (e.symm p.1) (e.symm p.2)) j
                        (d - k)))⁆ := by
              ext p; simp
            rw [heq]
            exact hlieB.comp ((ih k (by omega)).prodMk (ihj (d - k) hj_pos (by omega)))
      have heq : (fun p : E × E ↦ e (_root_.LieAlgebra.bchTerm (m + 2) (e.symm p.1) (e.symm p.2))) =
          fun p : E × E ↦ ((m + 2 : ℕ) : ℝ)⁻¹ •
            (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
                e (((_root_.LieAlgebra.ad ℝ L (e.symm p.2)) ^ (m + 1)) (e.symm p.1)) -
              ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
                e (_root_.LieAlgebra.bchBracketCoeff
                  (fun k ↦ _root_.LieAlgebra.bchTerm k (e.symm p.1) (e.symm p.2)) j (m + 1))) := by
        ext p
        rw [_root_.LieAlgebra.bchTerm_succ_succ m, map_smul, map_sub, map_smul, map_sum]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
      rw [heq]
      refine contDiff_const.smul ((contDiff_const.smul (had (m + 1))).sub ?_)
      exact ContDiff.sum fun j hj ↦
        contDiff_const.smul (hcoeff j (m + 1) (Finset.mem_Icc.mp hj).1 le_rfl)

/-- On any finite-dimensional nilpotent real Lie algebra transferred to a normed space via
`e : L ≃ₗ[ℝ] E`, `(u, v) ↦ e (bch (e.symm u) (e.symm v))` is `C^∞`. -/
theorem contDiff_bch_of_isNilpotent {L E : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [LieModule.IsNilpotent L L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : L ≃ₗ[ℝ] E) :
    ContDiff ℝ ∞ (fun p : E × E ↦ e (_root_.LieAlgebra.bch (e.symm p.1) (e.symm p.2))) := by
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ L L).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  have heq : (fun p : E × E ↦ e (_root_.LieAlgebra.bch (e.symm p.1) (e.symm p.2))) =
      fun p : E × E ↦ ∑ n ∈ Finset.range (s + 1),
        e (_root_.LieAlgebra.bchTerm n (e.symm p.1) (e.symm p.2)) := by
    ext p
    rw [bch_eq_sum_of_lowerCentral_eq_bot hbot, map_sum]
  rw [heq]
  exact ContDiff.sum fun n _ ↦ contDiff_bchTerm_equiv e n

private def IsPolyMap {L : Type*} [AddCommMonoid L] [Module ℝ L] (f : ℝ → L) : Prop :=
  ∃ cs : List (ℕ × L), ∀ t : ℝ, f t = (cs.map fun p ↦ t ^ p.1 • p.2).sum

private lemma isPolyMap_const {L : Type*} [AddCommMonoid L] [Module ℝ L] (c : L) :
    IsPolyMap (fun _ : ℝ ↦ c) :=
  ⟨[(0, c)], fun _ ↦ by simp⟩

private lemma isPolyMap_smul_id {L : Type*} [AddCommMonoid L] [Module ℝ L] (u : L) :
    IsPolyMap (fun t : ℝ ↦ t • u) :=
  ⟨[(1, u)], fun _ ↦ by simp⟩

private lemma isPolyMap_add {L : Type*} [AddCommMonoid L] [Module ℝ L] {f g : ℝ → L}
    (hf : IsPolyMap f) (hg : IsPolyMap g) : IsPolyMap (fun t ↦ f t + g t) := by
  rcases hf with ⟨cf, hcf⟩; rcases hg with ⟨cg, hcg⟩
  exact ⟨cf ++ cg, fun t ↦ by simp [hcf t, hcg t]⟩

private lemma isPolyMap_smul_const {L : Type*} [AddCommGroup L] [Module ℝ L] (a : ℝ)
    {f : ℝ → L} (hf : IsPolyMap f) : IsPolyMap (fun t ↦ a • f t) := by
  rcases hf with ⟨cf, hcf⟩
  refine ⟨cf.map fun p ↦ (p.1, a • p.2), fun t ↦ ?_⟩
  dsimp only; rw [hcf t]; clear hcf
  induction cf with
  | nil => simp
  | cons p ps ih => simp [smul_add, smul_comm a (t ^ p.1), ih]

private lemma isPolyMap_sub {L : Type*} [AddCommGroup L] [Module ℝ L] {f g : ℝ → L}
    (hf : IsPolyMap f) (hg : IsPolyMap g) : IsPolyMap (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    isPolyMap_add hf (isPolyMap_smul_const (-1 : ℝ) hg)

private lemma isPolyMap_lie {L : Type*} [LieRing L] [LieAlgebra ℝ L] {f g : ℝ → L}
    (hf : IsPolyMap f) (hg : IsPolyMap g) : IsPolyMap (fun t ↦ ⁅f t, g t⁆) := by
  rcases hf with ⟨cf, hcf⟩; rcases hg with ⟨cg, hcg⟩
  refine ⟨cf.flatMap fun p ↦ cg.map fun q ↦ (p.1 + q.1, ⁅p.2, q.2⁆), fun t ↦ ?_⟩
  dsimp only; rw [hcf t, hcg t]; clear hcf hcg
  induction cf with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, add_lie, List.flatMap_cons, List.map_append,
      List.sum_append, ih]
    congr 1
    clear ih
    induction cg with
    | nil => simp
    | cons q qs ihq =>
      simp only [List.map_cons, List.sum_cons, lie_add, smul_lie, lie_smul, pow_add, smul_smul,
        ihq]
      congr 1; rw [mul_comm (t ^ q.1)]

private lemma isPolyMap_bchTerm {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    ∀ (n : ℕ) {f g : ℝ → L}, IsPolyMap f → IsPolyMap g →
      IsPolyMap (fun t ↦ _root_.LieAlgebra.bchTerm n (f t) (g t)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f g hf hg
    rcases n with _ | _ | m
    · simpa using isPolyMap_const (0 : L)
    · simpa using isPolyMap_add hf hg
    · have had : ∀ k : ℕ,
          IsPolyMap (fun t ↦ ((_root_.LieAlgebra.ad ℝ L (g t)) ^ k) (f t)) := by
        intro k
        induction k with
        | zero => simpa using hf
        | succ k ihk =>
          have heq : (fun t ↦ ((_root_.LieAlgebra.ad ℝ L (g t)) ^ (k + 1)) (f t)) =
              fun t ↦ ⁅g t, ((_root_.LieAlgebra.ad ℝ L (g t)) ^ k) (f t)⁆ := by
            ext t; rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
          rw [heq]; exact isPolyMap_lie hg ihk
      have hcoeff : ∀ j d : ℕ, 1 ≤ j → d ≤ m + 1 → IsPolyMap (fun t ↦
          _root_.LieAlgebra.bchBracketCoeff
            (fun k ↦ _root_.LieAlgebra.bchTerm k (f t) (g t)) j d) := by
        intro j
        induction j with
        | zero => intro _ hj _; omega
        | succ j ihj =>
          intro d _ hd
          simp only [_root_.LieAlgebra.bchBracketCoeff_succ]
          suffices hs : ∀ (S : Finset ℕ), (∀ k ∈ S, 1 ≤ k ∧ k ≤ d) →
              IsPolyMap (fun t ↦ ∑ k ∈ S,
                ⁅_root_.LieAlgebra.bchTerm k (f t) (g t),
                  _root_.LieAlgebra.bchBracketCoeff
                    (fun m' ↦ _root_.LieAlgebra.bchTerm m' (f t) (g t)) j (d - k)⁆) from
            hs _ fun k hk ↦ Finset.mem_Icc.mp hk
          intro S
          classical
          induction S using Finset.induction with
          | empty => intro _; simpa using isPolyMap_const (0 : L)
          | @insert k S hk hS =>
            intro hmem
            have hk_bd := hmem k (Finset.mem_insert_self k S)
            have h1 := ih k (by omega) hf hg
            have h2 : IsPolyMap (fun t ↦ _root_.LieAlgebra.bchBracketCoeff
                (fun m' ↦ _root_.LieAlgebra.bchTerm m' (f t) (g t)) j (d - k)) := by
              rcases Nat.eq_zero_or_pos j with rfl | hj_pos
              · simpa [_root_.LieAlgebra.bchBracketCoeff_zero] using
                  isPolyMap_smul_const ((d - k + 1 : ℕ) : ℝ)
                    (ih (d - k + 1) (by omega) hf hg)
              · exact ihj (d - k) hj_pos (by omega)
            have hsum := hS fun a ha ↦ hmem a (Finset.mem_insert_of_mem ha)
            simpa only [Finset.sum_insert hk] using isPolyMap_add (isPolyMap_lie h1 h2) hsum
      have hsum_coeff : IsPolyMap (fun t ↦ ∑ j ∈ Finset.Icc 1 (m + 1),
          ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
            _root_.LieAlgebra.bchBracketCoeff
              (fun k ↦ _root_.LieAlgebra.bchTerm k (f t) (g t)) j (m + 1)) := by
        suffices hs : ∀ (S : Finset ℕ), (∀ j ∈ S, 1 ≤ j ∧ j ≤ m + 1) →
            IsPolyMap (fun t ↦ ∑ j ∈ S, ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
              _root_.LieAlgebra.bchBracketCoeff
                (fun k ↦ _root_.LieAlgebra.bchTerm k (f t) (g t)) j (m + 1)) from
          hs _ fun j hj ↦ Finset.mem_Icc.mp hj
        intro S
        classical
        induction S using Finset.induction with
        | empty => intro _; simpa using isPolyMap_const (0 : L)
        | @insert j S hj hS =>
          intro hmem
          have hj_bd := hmem j (Finset.mem_insert_self j S)
          have h1 := isPolyMap_smul_const ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ))
            (hcoeff j (m + 1) hj_bd.1 le_rfl)
          have h2 := hS fun a ha ↦ hmem a (Finset.mem_insert_of_mem ha)
          simpa only [Finset.sum_insert hj] using isPolyMap_add h1 h2
      have heq : (fun t ↦ _root_.LieAlgebra.bchTerm (m + 2) (f t) (g t)) = fun t ↦
          ((m + 2 : ℕ) : ℝ)⁻¹ •
            (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
                ((_root_.LieAlgebra.ad ℝ L (g t)) ^ (m + 1)) (f t) -
              ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
                _root_.LieAlgebra.bchBracketCoeff
                  (fun k ↦ _root_.LieAlgebra.bchTerm k (f t) (g t)) j (m + 1)) := by
        ext t; exact _root_.LieAlgebra.bchTerm_succ_succ m (f t) (g t)
      rw [heq]
      exact isPolyMap_smul_const _ (isPolyMap_sub
        (isPolyMap_smul_const _ (had (m + 1))) hsum_coeff)

private lemma isPolyMap_bch {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] {s : ℕ}
    (hs : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥)
    {f g : ℝ → L} (hf : IsPolyMap f) (hg : IsPolyMap g) :
    IsPolyMap (fun t ↦ _root_.LieAlgebra.bch (f t) (g t)) := by
  have heq : (fun t ↦ _root_.LieAlgebra.bch (f t) (g t)) =
      fun t ↦ ∑ n ∈ Finset.range (s + 1), _root_.LieAlgebra.bchTerm n (f t) (g t) := by
    ext t; exact bch_eq_sum_of_lowerCentral_eq_bot hs (f t) (g t)
  rw [heq]
  clear heq
  induction Finset.range (s + 1) using Finset.induction with
  | empty => simpa using isPolyMap_const (0 : L)
  | @insert n S hn ih =>
    simpa only [Finset.sum_insert hn] using isPolyMap_add (isPolyMap_bchTerm n hf hg) ih

private lemma isPolyMap_apply_eq_zero_at_one {L : Type*} [AddCommGroup L]
    [Module ℝ L] {f : ℝ → L} (hf : IsPolyMap f) {δ : ℝ} (hδ : 0 < δ)
    (hvan : ∀ t ∈ Set.Ioo (-δ) δ, f t = 0) (α : L →ₗ[ℝ] ℝ) : α (f 1) = 0 := by
  rcases hf with ⟨cs, hcs⟩
  let P : Polynomial ℝ := (cs.map fun p ↦ Polynomial.C (α p.2) * Polynomial.X ^ p.1).sum
  have hP_eval : ∀ t : ℝ, P.eval t = α (f t) := fun t ↦ by
    rw [hcs t]
    dsimp only [P]
    clear hcs hvan
    induction cs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_add, map_smul,
        smul_eq_mul, ih]
      rw [mul_comm (α p.2)]
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : Set.Ioo (-δ) δ ⊆ (P.roots.toFinset : Set ℝ) := fun t ht ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        hP_eval t, hvan t ht, map_zero]
    exact (Set.Ioo_infinite (by linarith)) (P.roots.toFinset.finite_toSet.subset hsub)
  have h1 := hP_eval 1
  rw [hP0, Polynomial.eval_zero] at h1
  exact h1.symm

private lemma isPolyMap_continuous {L : Type*} [AddCommMonoid L] [Module ℝ L]
    [TopologicalSpace L] [ContinuousAdd L] [ContinuousSMul ℝ L] {f : ℝ → L}
    (hf : IsPolyMap f) : Continuous f := by
  rcases hf with ⟨cs, hcs⟩
  have heq : f = fun t ↦ (cs.map fun p ↦ t ^ p.1 • p.2).sum := funext hcs
  rw [heq]
  clear hcs heq
  induction cs with
  | nil => simpa using continuous_const
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((continuous_id.pow p.1).smul continuous_const).add ih

/-- On any finite-dimensional nilpotent Hausdorff topological real Lie algebra, `bch` is
globally associative. -/
theorem bch_assoc_of_isNilpotent {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L] (u v w : L) :
    _root_.LieAlgebra.bch (_root_.LieAlgebra.bch u v) w =
      _root_.LieAlgebra.bch u (_root_.LieAlgebra.bch v w) := by
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ L L).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  obtain ⟨V, _, _, _, ρ, hρ_inj⟩ := TauCeti.adoCharZero ℝ L
  let m := Module.finrank ℝ V
  let eV : V ≃ₗ[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ V).equivFun
  let A := (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  let _ : LieRing (Module.End ℝ V) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (Module.End ℝ V) := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing (Module.End ℝ (Fin m → ℝ)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (Module.End ℝ (Fin m → ℝ)) := LieAlgebra.ofAssociativeAlgebra
  let _ : LieRing A := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ A := LieAlgebra.ofAssociativeAlgebra
  let endEquiv : Module.End ℝ (Fin m → ℝ) ≃ₗ⁅ℝ⁆ A :=
    { LinearMap.toContinuousLinearMap with map_lie' := fun {_ _} ↦ by ext x; rfl }
  let Φ : L →ₗ⁅ℝ⁆ A := endEquiv.toLieHom.comp (eV.lieConj.toLieHom.comp ρ)
  have hΦ_inj : Function.Injective Φ := endEquiv.injective.comp (eV.lieConj.injective.comp hρ_inj)
  have hΦ_cont : Continuous Φ := Φ.toLinearMap.continuous_of_finiteDimensional
  let _ : ContinuousAdd L := inferInstance
  let f1 : ℝ → L := fun t ↦ _root_.LieAlgebra.bch (t • u) (t • v)
  let f2 : ℝ → L := fun t ↦ _root_.LieAlgebra.bch (t • v) (t • w)
  let lhs : ℝ → L := fun t ↦ _root_.LieAlgebra.bch (f1 t) (t • w)
  let rhs : ℝ → L := fun t ↦ _root_.LieAlgebra.bch (t • u) (f2 t)
  have hf1_poly : IsPolyMap f1 := isPolyMap_bch hbot (isPolyMap_smul_id u) (isPolyMap_smul_id v)
  have hf2_poly : IsPolyMap f2 := isPolyMap_bch hbot (isPolyMap_smul_id v) (isPolyMap_smul_id w)
  have hlhs_poly : IsPolyMap lhs := isPolyMap_bch hbot hf1_poly (isPolyMap_smul_id w)
  have hrhs_poly : IsPolyMap rhs := isPolyMap_bch hbot (isPolyMap_smul_id u) hf2_poly
  have ht_u : Tendsto (fun t : ℝ ↦ Φ (t • u)) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Φ (t • u)) (𝓝 0) (𝓝 (Φ ((0 : ℝ) • u))) :=
      (hΦ_cont.comp (continuous_id.smul continuous_const)).tendsto 0
    simpa only [zero_smul, map_zero] using h0
  have ht_v : Tendsto (fun t : ℝ ↦ Φ (t • v)) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Φ (t • v)) (𝓝 0) (𝓝 (Φ ((0 : ℝ) • v))) :=
      (hΦ_cont.comp (continuous_id.smul continuous_const)).tendsto 0
    simpa only [zero_smul, map_zero] using h0
  have ht_w : Tendsto (fun t : ℝ ↦ Φ (t • w)) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Φ (t • w)) (𝓝 0) (𝓝 (Φ ((0 : ℝ) • w))) :=
      (hΦ_cont.comp (continuous_id.smul continuous_const)).tendsto 0
    simpa only [zero_smul, map_zero] using h0
  have ht_f1 : Tendsto (fun t : ℝ ↦ Φ (f1 t)) (𝓝 0) (𝓝 0) := by
    have hf1_0 : f1 0 = 0 := by simp [f1]
    simpa only [Function.comp_def, hf1_0, map_zero] using
      (hΦ_cont.comp (isPolyMap_continuous hf1_poly)).tendsto 0
  have ht_f2 : Tendsto (fun t : ℝ ↦ Φ (f2 t)) (𝓝 0) (𝓝 0) := by
    have hf2_0 : f2 0 = 0 := by simp [f2]
    simpa only [Function.comp_def, hf2_0, map_zero] using
      (hΦ_cont.comp (isPolyMap_continuous hf2_poly)).tendsto 0
  have hev_conv : ∀ᶠ p : A × A in 𝓝 0 ×ˢ 𝓝 0, _root_.LieAlgebra.BCHConverges p.1 p.2 := by
    rw [← nhds_prod_eq]; exact NormedSpace.eventually_bchConverges A
  have hev_log : ∀ᶠ p : A × A in 𝓝 0 ×ˢ 𝓝 0,
      _root_.LieAlgebra.bch p.1 p.2 =
        NormedSpace.log (NormedSpace.exp p.1 * NormedSpace.exp p.2) := by
    rw [← nhds_prod_eq]; exact NormedSpace.eventually_bch_eq_log_exp_mul_exp A
  have hev_all : ∀ᶠ t : ℝ in 𝓝 0, lhs t = rhs t := by
    filter_upwards [(ht_u.prodMk ht_v).eventually hev_conv,
      (ht_v.prodMk ht_w).eventually hev_conv,
      (ht_f1.prodMk ht_w).eventually hev_log,
      (ht_u.prodMk ht_f2).eventually hev_log] with t hc1 hc2 hl1 hl2
    apply hΦ_inj
    have hL : Φ (lhs t) = _root_.LieAlgebra.bch (Φ (f1 t)) (Φ (t • w)) :=
      Φ.map_bch_of_finiteDimensional (bchConverges_of_isNilpotent (f1 t) (t • w))
    have hR : Φ (rhs t) = _root_.LieAlgebra.bch (Φ (t • u)) (Φ (f2 t)) :=
      Φ.map_bch_of_finiteDimensional (bchConverges_of_isNilpotent (t • u) (f2 t))
    have hf1_map : Φ (f1 t) = _root_.LieAlgebra.bch (Φ (t • u)) (Φ (t • v)) :=
      Φ.map_bch_of_finiteDimensional (bchConverges_of_isNilpotent (t • u) (t • v))
    have hf2_map : Φ (f2 t) = _root_.LieAlgebra.bch (Φ (t • v)) (Φ (t • w)) :=
      Φ.map_bch_of_finiteDimensional (bchConverges_of_isNilpotent (t • v) (t • w))
    rw [hL, hl1, hf1_map, ← NormedSpace.exp_mul_exp_eq_exp_bch hc1, mul_assoc,
      NormedSpace.exp_mul_exp_eq_exp_bch hc2, ← hf2_map, ← hl2, ← hR]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  let b := Module.finBasis ℝ L
  have hzero : lhs 1 - rhs 1 = 0 := b.repr.injective (Finsupp.ext fun i ↦ by
    simpa using isPolyMap_apply_eq_zero_at_one (isPolyMap_sub hlhs_poly hrhs_poly) hδ
      (fun t ht ↦ sub_eq_zero.mpr (hball t (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact ht))) (b.coord i))
  simpa [lhs, rhs, f1, f2] using sub_eq_zero.mp hzero

end BCHPolynomial

end LieAlgebra

end PaperLib
