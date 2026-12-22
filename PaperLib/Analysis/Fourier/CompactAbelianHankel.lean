module

public import PaperLib.Analysis.Fourier.CompactAbelianHardy
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hankel Operators on Ordered Compact Abelian Groups

Let $G$ be a compact commutative topological group with normalized Haar probability measure
`TauCeti.haarProb G` and linearly ordered Pontryagin dual $\widehat{G}$
(`[LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)]`). Building on the
Hardy space theory in `PaperLib.Analysis.Fourier.CompactAbelianHardy`, this module develops:

1. **Hankel operators and the Hankel equation**: the bounded linear operator
   `hankelOp G φ : HardySpace G →L[ℂ] NegHardySpace G`, its symbol map `hankelOpCLM G`, its
   Fourier matrix entries `inner_negHardyBasis_hankelOp_hardyBasis`, kernel characterization
   `hankelOp_eq_zero_iff` ($\ker(\mathrm{hankelOp}) = H^\infty(G)$), and the shift-intertwining
   predicate `IsHankelEq`.
2. **Nehari–Wang theorem (under standard Lean axioms)**: every operator satisfying `IsHankelEq H`
   is realized as `hankelOp G φ` with `‖φ‖ ≤ ‖H‖` (`exists_hankelOp_eq_of_hankelEq`), yielding
   the distance identity `norm_hankelOp_eq_infDist_hInfty`
   ($\|H_\varphi\| = \mathrm{dist}(\varphi, H^\infty(G))$).
3. **Least positive characters and compactness**: `HasLeastPosChar G`, the semigroup ideal
   property `positiveCone_sdiff_powers_isIdeal`, unilateral shift projection identities, the
   Yan–Chen–Guo / Mirotin compactness criterion `exists_ne_zero_isCompactOperator_hankelOp_iff`,
   and the concrete realization `circle_compact_hankel_witness` on `Circle`.

## Main declarations

- `CompactAbelianHardy.hankelOp`, `CompactAbelianHardy.hankelOpCLM`,
  `CompactAbelianHardy.inner_negHardyBasis_hankelOp_hardyBasis`,
  `CompactAbelianHardy.hankelOp_eq_zero_iff`, `CompactAbelianHardy.IsHankelEq`,
  `CompactAbelianHardy.isHankelEq_hankelOp`
- `CompactAbelianHardy.exists_hankelOp_eq_of_hankelEq`,
  `CompactAbelianHardy.norm_hankelOp_eq_infDist_hInfty`
- `CompactAbelianHardy.HasLeastPosChar`,
  `CompactAbelianHardy.positiveCone_sdiff_powers_isIdeal`,
  `CompactAbelianHardy.posShift_comp_adjoint_least`,
  `CompactAbelianHardy.negShift_comp_adjoint_least`,
  `CompactAbelianHardy.hankelOp_charToLinfty_least_inv`,
  `CompactAbelianHardy.exists_ne_zero_isCompactOperator_hankelOp_iff`,
  `CompactAbelianHardy.circle_compact_hankel_witness`

## References

* A. R. Mirotin, *$\mu$-Hankel Operators on Compact Abelian Groups*, arXiv:2208.06215 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace CompactAbelianHardy

/-! ### 1. Hankel Operators and the Hankel Equation -/

section HankelBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma fourierCoeff_congr_ae {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[TauCeti.haarProb G] f₂)
    (χ : PontryaginDual G) :
    PontryaginDual.fourierCoeff f₁ χ = PontryaginDual.fourierCoeff f₂ χ := by
  rw [PontryaginDual.fourierCoeff_def, PontryaginDual.fourierCoeff_def]
  exact integral_congr_ae (h.mono fun _ _ ↦ by dsimp only; congr 1)

private def toLp2OfInfty (φ : Lp ℂ ∞ (TauCeti.haarProb G)) : Lp ℂ 2 (TauCeti.haarProb G) :=
  ((Lp.memLp φ).mono_exponent le_top).toLp (φ : G → ℂ)

private lemma coeFn_toLp2OfInfty (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    (toLp2OfInfty φ : G → ℂ) =ᵐ[TauCeti.haarProb G] φ :=
  MemLp.coeFn_toLp ((Lp.memLp φ).mono_exponent le_top)

private lemma norm_toLp_one_eq_integral (p : C(G, ℂ)) :
    ‖ContinuousMap.toLp 1 (TauCeti.haarProb G) ℂ p‖ =
      ∫ g : G, ‖p g‖ ∂TauCeti.haarProb G := by
  let μ := TauCeti.haarProb G
  have hsq := Lp.integral_norm_rpow_eq_norm_rpow (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top
    (ContinuousMap.toLp 1 μ ℂ p)
  simp only [ENNReal.toReal_one, Real.rpow_one] at hsq
  rw [← hsq]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ p] with g hg
  rw [hg]

variable [LinearOrder (PontryaginDual G)]

private lemma toLp2OfInfty_mem_hardy {φ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hφ : φ ∈ hInftySubmodule G) : toLp2OfInfty φ ∈ hardySubmodule G := by
  rw [mem_hardySubmodule_iff]
  intro ψ hψ
  rw [fourierCoeff_congr_ae (coeFn_toLp2OfInfty φ) ψ]
  exact (mem_hInftySubmodule_iff φ).mp hφ ψ hψ

variable (G) in
/-- The Hankel operator $H_\varphi = P_- M_\varphi|_{H^2(G)} : H^2(G) \to H^2_-(G)$ associated
to an essentially bounded symbol $\varphi \in L^\infty(G, \mu_G)$. -/
def hankelOp (φ : Lp ℂ ∞ (TauCeti.haarProb G)) : HardySpace G →L[ℂ] NegHardySpace G :=
  projMinus G ∘L Lp.multiplicationOperator φ ∘L (hardySubmodule G).subtypeL

/-- Definitional unfolding of `hankelOp`. -/
theorem hankelOp_def (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOp G φ = projMinus G ∘L Lp.multiplicationOperator φ ∘L (hardySubmodule G).subtypeL := by
  rfl

/-- Applying `hankelOp G φ` to a Hardy vector `f` projects `φ • f` onto `NegHardySpace G`. -/
@[simp]
theorem hankelOp_apply (φ : Lp ℂ ∞ (TauCeti.haarProb G)) (f : HardySpace G) :
    hankelOp G φ f = projMinus G (φ • (f : Lp ℂ 2 (TauCeti.haarProb G))) := by
  rw [hankelOp_def]
  simp [Lp.multiplicationOperator_apply]

/-- Ambient $L^2(G, \mu_G)$ value of `hankelOp G φ f` as `φ • f - P_+(φ • f)`. -/
theorem coe_hankelOp_apply (φ : Lp ℂ ∞ (TauCeti.haarProb G)) (f : HardySpace G) :
    (hankelOp G φ f : Lp ℂ 2 (TauCeti.haarProb G)) =
      φ • (f : Lp ℂ 2 (TauCeti.haarProb G)) -
        (projPlus G (φ • (f : Lp ℂ 2 (TauCeti.haarProb G))) : Lp ℂ 2 (TauCeti.haarProb G)) := by
  rw [hankelOp_apply]
  exact eq_sub_of_add_eq' (coe_projPlus_add_coe_projMinus _)

/-- The operator norm of `hankelOp G φ` is bounded by `‖φ‖`. -/
theorem norm_hankelOp_le (φ : Lp ℂ ∞ (TauCeti.haarProb G)) : ‖hankelOp G φ‖ ≤ ‖φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [hankelOp_apply, projMinus_def]
  calc ‖(negHardySubmodule G).orthogonalProjectionOnto
        (φ • (f : Lp ℂ 2 (TauCeti.haarProb G)))‖
      ≤ ‖φ • (f : Lp ℂ 2 (TauCeti.haarProb G))‖ :=
        (negHardySubmodule G).norm_orthogonalProjectionOnto_apply_le _
    _ ≤ ‖φ‖ * ‖(f : Lp ℂ 2 (TauCeti.haarProb G))‖ := Lp.norm_smul_le φ f.val
    _ = ‖φ‖ * ‖f‖ := by rw [norm_coe]

variable (G) in
/-- The Hankel symbol map $\varphi \mapsto H_\varphi$ as a continuous linear map
`Lp ℂ ∞ (TauCeti.haarProb G) →L[ℂ] (HardySpace G →L[ℂ] NegHardySpace G)`. -/
def hankelOpCLM :
    Lp ℂ ∞ (TauCeti.haarProb G) →L[ℂ] (HardySpace G →L[ℂ] NegHardySpace G) :=
  LinearMap.mkContinuous
    { toFun := hankelOp G
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [hankelOp_def, Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      map_smul' := fun c φ ↦ by
        simp only [hankelOp_def, Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 fun φ ↦ (one_mul ‖φ‖).symm ▸ norm_hankelOp_le φ

/-- Definitional unfolding of `hankelOpCLM`. -/
theorem hankelOpCLM_def :
    hankelOpCLM G =
      LinearMap.mkContinuous
        { toFun := hankelOp G
          map_add' := fun φ₁ φ₂ ↦ by
            simp only [hankelOp_def, Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
              ContinuousLinearMap.comp_add]
          map_smul' := fun c φ ↦ by
            simp only [hankelOp_def, Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
              ContinuousLinearMap.comp_smul, RingHom.id_apply] }
        1 fun φ ↦ (one_mul ‖φ‖).symm ▸ norm_hankelOp_le φ := by
  rfl

/-- Applying `hankelOpCLM G` yields `hankelOp G`. -/
@[simp]
theorem hankelOpCLM_apply (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOpCLM G φ = hankelOp G φ := by
  rfl

/-- The operator norm of `hankelOpCLM G` is at most `1`. -/
theorem norm_hankelOpCLM_le : ‖hankelOpCLM G‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The Hankel operator of `0` is `0`. -/
@[simp]
theorem hankelOp_zero : hankelOp G (0 : Lp ℂ ∞ (TauCeti.haarProb G)) = 0 := by
  rw [← hankelOpCLM_apply, map_zero]

/-- `hankelOp` is additive in the symbol. -/
@[simp]
theorem hankelOp_add (φ₁ φ₂ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOp G (φ₁ + φ₂) = hankelOp G φ₁ + hankelOp G φ₂ := by
  rw [← hankelOpCLM_apply, map_add, hankelOpCLM_apply, hankelOpCLM_apply]

/-- `hankelOp` preserves negation of the symbol. -/
@[simp]
theorem hankelOp_neg (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOp G (-φ) = -hankelOp G φ := by
  rw [← hankelOpCLM_apply, map_neg, hankelOpCLM_apply]

/-- `hankelOp` preserves subtraction of symbols. -/
@[simp]
theorem hankelOp_sub (φ₁ φ₂ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOp G (φ₁ - φ₂) = hankelOp G φ₁ - hankelOp G φ₂ := by
  rw [← hankelOpCLM_apply, map_sub, hankelOpCLM_apply, hankelOpCLM_apply]

/-- `hankelOp` is homogeneous in the symbol. -/
@[simp]
theorem hankelOp_smul (c : ℂ) (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOp G (c • φ) = c • hankelOp G φ := by
  rw [← hankelOpCLM_apply, map_smul, hankelOpCLM_apply]

section OrderedMonoid

variable [IsOrderedMonoid (PontryaginDual G)]

/-- Fourier matrix entry of `hankelOp G φ` with respect to `hardyBasis G` and
`negHardyBasis G`:
`⟪negHardyBasis G ξ, hankelOp G φ (hardyBasis G χ)⟫_ℂ = fourierCoeff φ (χ.1 * ξ.1)⁻¹`. -/
theorem inner_negHardyBasis_hankelOp_hardyBasis (φ : Lp ℂ ∞ (TauCeti.haarProb G))
    (ξ : {ξ : PontryaginDual G // 1 < ξ}) (χ : positiveCone G) :
    ⟪negHardyBasis G ξ, hankelOp G φ (hardyBasis G χ)⟫_ℂ =
      PontryaginDual.fourierCoeff (φ : G → ℂ) (χ.val * ξ.val)⁻¹ := by
  rw [hankelOp_apply, ← Lp.multiplicationOperator_apply, projMinus_def,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, coe_negHardyBasis, coe_hardyBasis,
    L2.inner_def, PontryaginDual.fourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [PontryaginDual.coeFn_toLp ξ.val⁻¹,
    Lp.multiplicationOperator_ae φ (PontryaginDual.toLp χ.val),
    PontryaginDual.coeFn_toLp χ.val] with g hξ hm hχ
  rw [RCLike.inner_apply, hξ, hm, smul_eq_mul, hχ]
  simp only [PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul,
    Circle.coe_inv_eq_conj, ← Complex.star_def, star_mul, star_star]
  ring

/-- `hankelOp G φ = 0` iff `φ ∈ hInftySubmodule G`. -/
theorem hankelOp_eq_zero_iff (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOp G φ = 0 ↔ φ ∈ hInftySubmodule G := by
  constructor
  · intro hφ
    rw [mem_hInftySubmodule_iff]
    intro η hη
    have hinv : 1 < η⁻¹ := one_lt_inv.mpr hη
    have h0 := congrArg (fun T ↦ ⟪negHardyBasis G ⟨η⁻¹, hinv⟩, T (hardyBasis G 1)⟫_ℂ) hφ
    rw [zero_apply, inner_zero_right, inner_negHardyBasis_hankelOp_hardyBasis] at h0
    simpa using h0
  · intro hφ
    refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ χ ↦ ?_
    rw [zero_apply, inner_zero_right, inner_negHardyBasis_hankelOp_hardyBasis]
    have hgt : 1 < χ.val * ξ.val :=
      lt_of_lt_of_le ξ.property
        (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.property))
    exact (mem_hInftySubmodule_iff φ).mp hφ (χ.val * ξ.val)⁻¹ (inv_lt_one_iff_one_lt.mpr hgt)

/-- Two bounded symbols induce the same Hankel operator iff their difference lies in
`hInftySubmodule G`. -/
theorem hankelOp_eq_hankelOp_iff (φ₁ φ₂ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    hankelOp G φ₁ = hankelOp G φ₂ ↔ φ₁ - φ₂ ∈ hInftySubmodule G := by
  rw [← sub_eq_zero, ← hankelOp_sub, hankelOp_eq_zero_iff]

/-- Two bounded symbols differing by an element of `hInftySubmodule G` define the same
Hankel operator. -/
theorem hankelOp_eq_of_sub_mem_hInfty {φ₁ φ₂ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (h : φ₁ - φ₂ ∈ hInftySubmodule G) : hankelOp G φ₁ = hankelOp G φ₂ :=
  (hankelOp_eq_hankelOp_iff φ₁ φ₂).mpr h

/-- **Hankel intertwining equation**: $H \circ S_\chi = P_- \circ \mathcal{S}_\chi|_{H^2_-} \circ H$
for every $\chi \in \widehat{G}_+$. -/
def IsHankelEq (H : HardySpace G →L[ℂ] NegHardySpace G) : Prop :=
  ∀ χ : positiveCone G,
    H ∘L posShift χ = projMinus G ∘L bilateralShift χ.val ∘L (negHardySubmodule G).subtypeL ∘L H

/-- Definitional unfolding of `IsHankelEq`. -/
theorem isHankelEq_def (H : HardySpace G →L[ℂ] NegHardySpace G) :
    IsHankelEq H ↔ ∀ χ : positiveCone G,
      H ∘L posShift χ =
        projMinus G ∘L bilateralShift χ.val ∘L (negHardySubmodule G).subtypeL ∘L H := by
  rfl

/-- Every Hankel operator `hankelOp G φ` satisfies the Hankel equation `IsHankelEq`. -/
theorem isHankelEq_hankelOp (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    IsHankelEq (hankelOp G φ) := by
  intro χ
  refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, posShift_hardyBasis,
    inner_negHardyBasis_hankelOp_hardyBasis]
  have hadj : (projMinus G ∘L bilateralShift χ.val ∘L (negHardySubmodule G).subtypeL ∘L
        hankelOp G φ) (hardyBasis G ψ) =
      (ContinuousLinearMap.adjoint (negShift χ)) (hankelOp G φ (hardyBasis G ψ)) := by
    rw [adjoint_negShift χ]
    simp only [ContinuousLinearMap.comp_apply]
  rw [hadj, ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis,
    inner_negHardyBasis_hankelOp_hardyBasis]
  congr 2
  rw [Submonoid.coe_mul]
  dsimp only
  rw [mul_assoc]
  exact mul_left_comm χ.val ψ.val ξ.val

end OrderedMonoid

end HankelBasic

/-! ### 2. Nehari–Wang Theorem -/

private def strictPosTrigPoly (G : Type*) [CommGroup G] [TopologicalSpace G]
    [LinearOrder (PontryaginDual G)] : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ {f : C(G, ℂ) | ∃ η : PontryaginDual G,
    1 < η ∧ PontryaginDual.toContinuousMap η = f}

section NehariWang

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

private lemma multiplicationOperator_mem_hardySubmodule {φ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hφ : φ ∈ hInftySubmodule G) (f : HardySpace G) :
    Lp.multiplicationOperator φ (f : Lp ℂ 2 (TauCeti.haarProb G)) ∈ hardySubmodule G := by
  have hzero : hankelOp G φ f = 0 := by
    rw [(hankelOp_eq_zero_iff φ).mpr hφ, zero_apply]
  rw [hankelOp_apply, ← Lp.multiplicationOperator_apply, projMinus_def,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, negHardySubmodule_def,
    (hardySubmodule G).orthogonal_orthogonal] at hzero
  exact hzero

private def hardyMultOp {φ : Lp ℂ ∞ (TauCeti.haarProb G)} (hφ : φ ∈ hInftySubmodule G) :
    HardySpace G →L[ℂ] HardySpace G :=
  (Lp.multiplicationOperator φ).restrict fun _ hf ↦
    multiplicationOperator_mem_hardySubmodule hφ ⟨_, hf⟩

private lemma coe_hardyMultOp_apply {φ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hφ : φ ∈ hInftySubmodule G) (f : HardySpace G) :
    (hardyMultOp hφ f : Lp ℂ 2 (TauCeti.haarProb G)) =
      Lp.multiplicationOperator φ (f : Lp ℂ 2 (TauCeti.haarProb G)) := by
  rfl

private lemma hardyMultOp_hardyBasis {Ψ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hΨ : Ψ ∈ hInftySubmodule G) (χ : positiveCone G) :
    hardyMultOp hΨ (hardyBasis G χ) = posShift χ ⟨toLp2OfInfty Ψ, toLp2OfInfty_mem_hardy hΨ⟩ := by
  apply Subtype.ext
  rw [coe_hardyMultOp_apply, coe_posShift_apply, coe_hardyBasis, bilateralShift_def]
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae Ψ (PontryaginDual.toLp χ.val),
    PontryaginDual.coeFn_toLp χ.val,
    Lp.multiplicationOperator_ae (charToLinfty χ.val) (toLp2OfInfty Ψ),
    coeFn_charToLinfty χ.val, coeFn_toLp2OfInfty Ψ] with g h1 h2 h3 h4 h5
  rw [h1, smul_eq_mul, h2, h3, smul_eq_mul, h4, h5, mul_comm]

private lemma hardyMultOp_toLp2OfInfty_eq_one {Φ Ψ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hΦ : Φ ∈ hInftySubmodule G) (hΨ : Ψ ∈ hInftySubmodule G) (hΦΨ : Φ * Ψ = 1) :
    hardyMultOp hΨ ⟨toLp2OfInfty Φ, toLp2OfInfty_mem_hardy hΦ⟩ = hardyBasis G 1 := by
  apply Subtype.ext
  rw [coe_hardyMultOp_apply, coe_hardyBasis, Submonoid.coe_one]
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae Ψ (toLp2OfInfty Φ), coeFn_toLp2OfInfty Φ,
    PontryaginDual.coeFn_toLp (1 : PontryaginDual G), Lp.coeFn_mul Φ Ψ,
    (Lp.coeFn_one : ((1 : Lp ℂ ∞ (TauCeti.haarProb G)) : G → ℂ) =ᵐ[_] 1)] with
    g h1 h2 h3 hm h1e
  rw [h1, smul_eq_mul, h2, h3, PontryaginDual.one_apply, Circle.coe_one]
  have hmul : (Φ : G → ℂ) g * (Ψ : G → ℂ) g = 1 := by
    rw [← Pi.mul_apply, ← hm, hΦΨ, h1e, Pi.one_apply]
  rw [mul_comm, hmul]

private lemma integral_char_mul_hInfty_hankel_eq {H : HardySpace G →L[ℂ] NegHardySpace G}
    (hH : IsHankelEq H) {Φ Ψ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hΦ : Φ ∈ hInftySubmodule G) (hΨ : Ψ ∈ hInftySubmodule G) (hΦΨ : Φ * Ψ = 1)
    {η : PontryaginDual G} (hη : 1 < η) :
    ∫ g : G, (η g : ℂ) * (Φ : G → ℂ) g *
        ((H ⟨toLp2OfInfty Ψ, toLp2OfInfty_mem_hardy hΨ⟩ : NegHardySpace G) : G → ℂ) g
        ∂TauCeti.haarProb G =
      ∫ g : G, (η g : ℂ) * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g
        ∂TauCeti.haarProb G := by
  let μ := TauCeti.haarProb G
  let u : HardySpace G := ⟨toLp2OfInfty Ψ, toLp2OfInfty_mem_hardy hΨ⟩
  let Φ₂ : HardySpace G := ⟨toLp2OfInfty Φ, toLp2OfInfty_mem_hardy hΦ⟩
  let w₀ : G → ℂ := fun g ↦ star ((η g : ℂ) * ((H u : NegHardySpace G) : G → ℂ) g)
  have hw₀_mem : MemLp w₀ 2 μ := by
    have hη_mem : MemLp (fun g : G ↦ (η g : ℂ) * ((H u : NegHardySpace G) : G → ℂ) g) 2 μ :=
      (Lp.memLp (bilateralShift η (H u : Lp ℂ 2 μ))).ae_eq
        (coeFn_bilateralShift η (H u : Lp ℂ 2 μ))
    exact hη_mem.star
  let z₀ : Lp ℂ 2 μ := hw₀_mem.toLp w₀
  let L₁ : HardySpace G →L[ℂ] ℂ := innerSL ℂ z₀ ∘L (hardySubmodule G).subtypeL
  let L₂ : HardySpace G →L[ℂ] ℂ :=
    innerSL ℂ (negHardyBasis G ⟨η, hη⟩) ∘L H ∘L hardyMultOp hΨ
  have hL₁_apply (w : HardySpace G) :
      L₁ w = ∫ g : G, (η g : ℂ) * (w : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g ∂μ := by
    change ⟪z₀, (w : Lp ℂ 2 μ)⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw₀_mem.coeFn_toLp] with g hg
    rw [RCLike.inner_apply, ← Complex.star_def, hg, star_star]
    ring
  have hL₁₂ : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (hardyBasis G).dense_span) ?_
    rintro _ ⟨χ, rfl⟩
    rw [hL₁_apply (hardyBasis G χ)]
    have hleft : ∫ g : G, (η g : ℂ) * ((hardyBasis G χ : Lp ℂ 2 μ) : G → ℂ) g *
          ((H u : Lp ℂ 2 μ) : G → ℂ) g ∂μ =
        ⟪negHardyBasis G ⟨η, hη⟩,
          projMinus G (bilateralShift χ.val ((H u : NegHardySpace G) : Lp ℂ 2 μ))⟫_ℂ := by
      rw [projMinus_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        coe_negHardyBasis, L2.inner_def, coe_hardyBasis]
      refine integral_congr_ae ?_
      filter_upwards [PontryaginDual.coeFn_toLp η⁻¹, coeFn_bilateralShift χ.val (H u : Lp ℂ 2 μ),
        PontryaginDual.coeFn_toLp χ.val] with g hηinv hb hχ
      rw [RCLike.inner_apply, ← Complex.star_def, hηinv, hb, hχ, PontryaginDual.inv_apply,
        Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
      ring
    have hright : projMinus G (bilateralShift χ.val ((H u : NegHardySpace G) : Lp ℂ 2 μ)) =
        H (hardyMultOp hΨ (hardyBasis G χ)) := by
      have hcomm := congrArg (fun T ↦ T u) (hH χ)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply] at hcomm
      rw [← hcomm, hardyMultOp_hardyBasis hΨ χ]
    rw [hleft, hright]
    rfl
  have hΦeq := congrArg (fun L ↦ L Φ₂) hL₁₂
  rw [hL₁_apply Φ₂] at hΦeq
  have hΦ_lhs : ∫ g : G, (η g : ℂ) * (Φ₂ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g ∂μ =
      ∫ g : G, (η g : ℂ) * (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toLp2OfInfty Φ] with g hg
    change (η g : ℂ) * (toLp2OfInfty Φ : G → ℂ) g * _ = _
    rw [hg]
  have hΦ_rhs : L₂ Φ₂ =
      ∫ g : G, (η g : ℂ) * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g ∂μ := by
    change ⟪negHardyBasis G ⟨η, hη⟩, H (hardyMultOp hΨ Φ₂)⟫_ℂ = _
    rw [hardyMultOp_toLp2OfInfty_eq_one hΦ hΨ hΦΨ, Submodule.coe_inner, coe_negHardyBasis,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [PontryaginDual.coeFn_toLp η⁻¹] with g hηinv
    rw [RCLike.inner_apply, ← Complex.star_def, hηinv, PontryaginDual.inv_apply,
      Circle.coe_inv_eq_conj, ← Complex.star_def, star_star, mul_comm]
  rw [← hΦ_lhs, hΦeq, hΦ_rhs]

private lemma integral_trigPoly_mul_hInfty_hankel_eq {H : HardySpace G →L[ℂ] NegHardySpace G}
    (hH : IsHankelEq H) {Φ Ψ : Lp ℂ ∞ (TauCeti.haarProb G)}
    (hΦ : Φ ∈ hInftySubmodule G) (hΨ : Ψ ∈ hInftySubmodule G) (hΦΨ : Φ * Ψ = 1)
    {p : C(G, ℂ)} (hp : p ∈ strictPosTrigPoly G) :
    ∫ g : G, p g * (Φ : G → ℂ) g *
        ((H ⟨toLp2OfInfty Ψ, toLp2OfInfty_mem_hardy hΨ⟩ : NegHardySpace G) : G → ℂ) g
        ∂TauCeti.haarProb G =
      ∫ g : G, p g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g
        ∂TauCeti.haarProb G := by
  let μ := TauCeti.haarProb G
  let u : HardySpace G := ⟨toLp2OfInfty Ψ, toLp2OfInfty_mem_hardy hΨ⟩
  have hΦHu : Integrable (fun g : G ↦ (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) μ :=
    ((Lp.memLp (Lp.multiplicationOperator Φ (H u : Lp ℂ 2 μ))).integrable one_le_two).congr
      ((Lp.multiplicationOperator_ae Φ (H u : Lp ℂ 2 μ)).mono fun g hg ↦ by
        simpa [smul_eq_mul] using hg)
  have hH1 : Integrable (fun g : G ↦ ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g) μ :=
    (Lp.memLp (H (hardyBasis G 1) : Lp ℂ 2 μ)).integrable one_le_two
  refine Submodule.span_induction (p := fun q _ ↦
    ∫ g : G, q g * (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g ∂μ =
      ∫ g : G, q g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g ∂μ)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨η, hη, rfl⟩
    simpa [PontryaginDual.toContinuousMap_apply] using
      integral_char_mul_hInfty_hankel_eq hH hΦ hΨ hΦΨ hη
  · simp
  · intro q₁ q₂ _ _ hq₁ hq₂
    have hi₁ : Integrable (fun g : G ↦ q₁ g * ((Φ : G → ℂ) g *
        ((H u : NegHardySpace G) : G → ℂ) g)) μ :=
      hΦHu.bdd_mul q₁.continuous.aestronglyMeasurable
        (Eventually.of_forall fun g ↦ ContinuousMap.norm_coe_le_norm q₁ g)
    have hi₂ : Integrable (fun g : G ↦ q₂ g * ((Φ : G → ℂ) g *
        ((H u : NegHardySpace G) : G → ℂ) g)) μ :=
      hΦHu.bdd_mul q₂.continuous.aestronglyMeasurable
        (Eventually.of_forall fun g ↦ ContinuousMap.norm_coe_le_norm q₂ g)
    have hj₁ : Integrable (fun g : G ↦ q₁ g *
        ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g) μ :=
      hH1.bdd_mul q₁.continuous.aestronglyMeasurable
        (Eventually.of_forall fun g ↦ ContinuousMap.norm_coe_le_norm q₁ g)
    have hj₂ : Integrable (fun g : G ↦ q₂ g *
        ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g) μ :=
      hH1.bdd_mul q₂.continuous.aestronglyMeasurable
        (Eventually.of_forall fun g ↦ ContinuousMap.norm_coe_le_norm q₂ g)
    have hL : (fun g : G ↦ (q₁ + q₂) g * (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) =
        fun g : G ↦ q₁ g * ((Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) +
          q₂ g * ((Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) :=
      funext fun g ↦ by simp only [add_apply]; ring
    have hR : (fun g : G ↦ (q₁ + q₂) g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g) =
        fun g : G ↦ q₁ g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g +
          q₂ g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g :=
      funext fun g ↦ by simp only [add_apply]; ring
    rw [hL, hR, integral_add hi₁ hi₂, integral_add hj₁ hj₂]
    have hq₁' : ∫ g : G, q₁ g * ((Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) ∂μ =
        ∫ g : G, q₁ g * (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g ∂μ := by
      congr 1; ext g; ring
    have hq₂' : ∫ g : G, q₂ g * ((Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) ∂μ =
        ∫ g : G, q₂ g * (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g ∂μ := by
      congr 1; ext g; ring
    rw [hq₁', hq₂', hq₁, hq₂]
  · intro c q _ hq
    have hL : (fun g : G ↦ (c • q) g * (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) =
        fun g : G ↦ c * (q g * (Φ : G → ℂ) g * ((H u : NegHardySpace G) : G → ℂ) g) :=
      funext fun g ↦ by simp only [smul_apply, smul_eq_mul]; ring
    have hR : (fun g : G ↦ (c • q) g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g) =
        fun g : G ↦ c * (q g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g) :=
      funext fun g ↦ by simp only [smul_apply, smul_eq_mul]; ring
    rw [hL, hR, integral_const_mul, integral_const_mul, hq]

private lemma norm_integral_strictPosTrigPoly_mul_le (H : HardySpace G →L[ℂ] NegHardySpace G)
    (hH : IsHankelEq H) {p : C(G, ℂ)} (hp : p ∈ strictPosTrigPoly G) :
    ‖∫ g : G, p g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g ∂TauCeti.haarProb G‖ ≤
      ‖H‖ * ∫ g : G, ‖p g‖ ∂TauCeti.haarProb G := by
  let μ := TauCeti.haarProb G
  let I : ℝ := ∫ g : G, ‖p g‖ ∂μ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hp_int : Integrable (fun g : G ↦ ‖p g‖) μ :=
    p.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heps : ∀ ε : ℝ, 0 < ε →
      ‖∫ g : G, p g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g ∂μ‖ ≤
        ‖H‖ * (I + ε) := by
    intro ε hε
    let w : G → ℝ := fun g ↦ ‖p g‖ + ε
    have hw_meas : AEMeasurable w μ :=
      (p.continuous.norm.add continuous_const).measurable.aemeasurable
    have hw_bd : ∀ᵐ g ∂μ, ε ≤ w g ∧ w g ≤ ‖p‖ + ε := Eventually.of_forall fun g ↦
      ⟨le_add_of_nonneg_left (norm_nonneg _),
        add_le_add (ContinuousMap.norm_coe_le_norm p g) le_rfl⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hΦΨ, hΦw, hΨw⟩ := exists_hInfty_factorization_of_bounds hw_meas hε hw_bd
    let u : HardySpace G := ⟨toLp2OfInfty Ψ, toLp2OfInfty_mem_hardy hΨ⟩
    let pLp : Lp ℂ ∞ μ := ContinuousMap.toLp ∞ μ ℂ p
    let fProd : Lp ℂ 2 μ := toLp2OfInfty (star (pLp * Φ))
    let v : NegHardySpace G := projMinus G fProd
    have hv_inner : ⟪v, H u⟫_ℂ =
        ∫ g : G, p g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g ∂μ := by
      have h1 : ⟪v, H u⟫_ℂ = ⟪fProd, (H u : Lp ℂ 2 μ)⟫_ℂ := by
        dsimp [v]
        rw [projMinus_def]
        exact (negHardySubmodule G).inner_orthogonalProjectionOnto_eq_of_mem_right (H u) fProd
      rw [h1, L2.inner_def, ← integral_trigPoly_mul_hInfty_hankel_eq hH hΦ hΨ hΦΨ hp]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toLp2OfInfty (star (pLp * Φ)), Lp.coeFn_star (pLp * Φ),
        Lp.coeFn_mul pLp Φ, ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) μ p] with
        g hf hs hm hpc
      rw [RCLike.inner_apply, ← Complex.star_def, hf, hs, Pi.star_apply, star_star, hm,
        Pi.mul_apply, hpc]
      ring
    have hu_sq : ‖u‖ ^ 2 = I + ε := by
      rw [← norm_coe, show (u : Lp ℂ 2 μ) = toLp2OfInfty Ψ from rfl,
        ← Lp.integral_norm_sq_eq_norm_sq (toLp2OfInfty Ψ)]
      calc ∫ g : G, ‖(toLp2OfInfty Ψ : G → ℂ) g‖ ^ 2 ∂μ
          = ∫ g : G, (‖p g‖ + ε) ∂μ := integral_congr_ae <| by
            filter_upwards [coeFn_toLp2OfInfty Ψ, hΨw] with g hg1 hg2
            rw [hg1, hg2]
        _ = I + ε := by
            rw [integral_add hp_int (integrable_const ε), integral_const, smul_eq_mul,
              measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hv_sq : ‖v‖ ^ 2 ≤ I + ε := by
      have hv_le : ‖v‖ ≤ ‖fProd‖ := by
        dsimp [v]; rw [projMinus_def]
        exact (negHardySubmodule G).norm_orthogonalProjectionOnto_apply_le _
      calc ‖v‖ ^ 2 ≤ ‖fProd‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
        _ = ∫ g : G, ‖(fProd : G → ℂ) g‖ ^ 2 ∂μ := (Lp.integral_norm_sq_eq_norm_sq fProd).symm
        _ ≤ ∫ g : G, (‖p g‖ + ε) ∂μ := by
            refine integral_mono_ae ((Lp.memLp fProd).norm.integrable_sq)
              (hp_int.add (integrable_const ε)) ?_
            filter_upwards [coeFn_toLp2OfInfty (star (pLp * Φ)), Lp.coeFn_star (pLp * Φ),
              Lp.coeFn_mul pLp Φ, ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) μ p,
              hΦw] with g hf hs hm hpc hfw
            rw [hf, hs, Pi.star_apply, norm_star, hm, Pi.mul_apply, hpc, norm_mul, mul_pow]
            calc ‖p g‖ ^ 2 * ‖(Φ : G → ℂ) g‖ ^ 2
                ≤ (‖p g‖ + ε) ^ 2 * ‖(Φ : G → ℂ) g‖ ^ 2 := by
                  gcongr
                  exact le_add_of_nonneg_right hε.le
              _ = (‖p g‖ + ε) * (‖(Φ : G → ℂ) g‖ ^ 2 * (‖p g‖ + ε)) := by ring
              _ = ‖p g‖ + ε := by rw [hfw, mul_one]
        _ = I + ε := by
            rw [integral_add hp_int (integrable_const ε), integral_const, smul_eq_mul,
              measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hu_le : ‖u‖ ≤ Real.sqrt (I + ε) := Real.le_sqrt_of_sq_le hu_sq.le
    have hv_le : ‖v‖ ≤ Real.sqrt (I + ε) := Real.le_sqrt_of_sq_le hv_sq
    calc ‖∫ g : G, p g * ((H (hardyBasis G 1) : NegHardySpace G) : G → ℂ) g ∂μ‖
        = ‖⟪v, H u⟫_ℂ‖ := by rw [hv_inner]
      _ ≤ ‖v‖ * ‖H u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖H‖ * ‖u‖) := by gcongr; exact H.le_opNorm u
      _ = ‖H‖ * (‖v‖ * ‖u‖) := by ring
      _ ≤ ‖H‖ * (Real.sqrt (I + ε) * Real.sqrt (I + ε)) := by gcongr
      _ = ‖H‖ * (I + ε) := by rw [Real.mul_self_sqrt (by linarith)]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε := heps (δ / (‖H‖ + 1)) (div_pos hδ (by positivity))
  have hbd : ‖H‖ * (δ / (‖H‖ + 1)) ≤ δ := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).mpr (by linarith))
  linarith

/-- **Nehari–Wang theorem**: every bounded operator $H : H^2(G) \to H^2_-(G)$ satisfying the
Hankel intertwining equation `IsHankelEq H` is of the form `hankelOp G φ` for a symbol
$\varphi \in L^\infty(G, \mu_G)$ with `‖φ‖ ≤ ‖H‖`. -/
theorem exists_hankelOp_eq_of_hankelEq {H : HardySpace G →L[ℂ] NegHardySpace G}
    (hH : IsHankelEq H) :
    ∃ φ : Lp ℂ ∞ (TauCeti.haarProb G), hankelOp G φ = H ∧ ‖φ‖ ≤ ‖H‖ := by
  let μ := TauCeti.haarProb G
  let ι₁ : C(G, ℂ) →L[ℂ] Lp ℂ 1 μ := ContinuousMap.toLp 1 μ ℂ
  let S₁ : Submodule ℂ (Lp ℂ 1 μ) := (strictPosTrigPoly G).map ι₁.toLinearMap
  let h₁ : Lp ℂ 2 μ := (H (hardyBasis G 1) : Lp ℂ 2 μ)
  have hmem2 : ∀ f : S₁, MemLp (f.val : G → ℂ) 2 μ := fun ⟨f, hf⟩ ↦ by
    obtain ⟨p, -, rfl⟩ := Submodule.mem_map.mp hf
    have hae : (ι₁ p : G → ℂ) =ᵐ[μ] (ContinuousMap.toLp 2 μ ℂ p : G → ℂ) :=
      (ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ p).trans
        (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ p).symm
    exact (Lp.memLp (ContinuousMap.toLp 2 μ ℂ p)).ae_eq hae.symm
  let Λ₀ : S₁ →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ g : G, (f.val : G → ℂ) g * h₁ g ∂μ
      map_add' := fun f₁ f₂ ↦ by
        have hi₁ : Integrable (fun g : G ↦ (f₁.val : G → ℂ) g * h₁ g) μ :=
          (hmem2 f₁).integrable_mul (Lp.memLp h₁)
        have hi₂ : Integrable (fun g : G ↦ (f₂.val : G → ℂ) g * h₁ g) μ :=
          (hmem2 f₂).integrable_mul (Lp.memLp h₁)
        calc ∫ g : G, ((f₁.val + f₂.val : Lp ℂ 1 μ) : G → ℂ) g * h₁ g ∂μ
            = ∫ g : G, ((f₁.val : G → ℂ) g * h₁ g + (f₂.val : G → ℂ) g * h₁ g) ∂μ :=
              integral_congr_ae <| (Lp.coeFn_add f₁.val f₂.val).mono fun g hg ↦ by
                dsimp only; rw [hg, Pi.add_apply, add_mul]
          _ = (∫ g : G, (f₁.val : G → ℂ) g * h₁ g ∂μ) +
              (∫ g : G, (f₂.val : G → ℂ) g * h₁ g ∂μ) := integral_add hi₁ hi₂
      map_smul' := fun c f ↦ by
        calc ∫ g : G, ((c • f.val : Lp ℂ 1 μ) : G → ℂ) g * h₁ g ∂μ
            = ∫ g : G, c * ((f.val : G → ℂ) g * h₁ g) ∂μ :=
              integral_congr_ae <| (Lp.coeFn_smul c f.val).mono fun g hg ↦ by
                dsimp only; rw [hg, Pi.smul_apply, smul_eq_mul, mul_assoc]
          _ = c * ∫ g : G, (f.val : G → ℂ) g * h₁ g ∂μ := integral_const_mul c _ }
  let Λ : StrongDual ℂ S₁ := LinearMap.mkContinuous Λ₀ ‖H‖ fun f ↦ by
    obtain ⟨p, hp, hfp⟩ := Submodule.mem_map.mp f.property
    have hae : (f.val : G → ℂ) =ᵐ[μ] p := by
      rw [← hfp]
      exact ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ p
    have hcongr : ∫ g : G, (f.val : G → ℂ) g * h₁ g ∂μ = ∫ g : G, p g * h₁ g ∂μ :=
      integral_congr_ae (hae.mono fun g hg ↦ by dsimp only; rw [hg])
    change ‖∫ g : G, (f.val : G → ℂ) g * h₁ g ∂μ‖ ≤ ‖H‖ * ‖f‖
    rw [hcongr, ← norm_coe, ← hfp]
    dsimp [ι₁]
    rw [norm_toLp_one_eq_integral p]
    exact norm_integral_strictPosTrigPoly_mul_le H hH hp
  obtain ⟨Λext, hΛext_eq, hΛext_norm⟩ := exists_extension_norm_eq S₁ Λ
  let φ : Lp ℂ ∞ μ := (MeasureTheory.Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).symm Λext
  refine ⟨φ, ?_, ?_⟩
  · refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ χ ↦ ?_
    have hη : 1 < χ.val * ξ.val :=
      lt_of_lt_of_le ξ.property
        (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ.property))
    let pη : C(G, ℂ) := PontryaginDual.toContinuousMap (χ.val * ξ.val)
    have hpη_mem : ι₁ pη ∈ S₁ := Submodule.mem_map_of_mem <|
      Submodule.subset_span ⟨χ.val * ξ.val, hη, rfl⟩
    have hL : ⟪negHardyBasis G ξ, hankelOp G φ (hardyBasis G χ)⟫_ℂ =
        ∫ g : G, pη g * h₁ g ∂μ := by
      rw [inner_negHardyBasis_hankelOp_hardyBasis, PontryaginDual.fourierCoeff_def]
      calc ∫ g : G, star (((χ.val * ξ.val)⁻¹ : PontryaginDual G) g : ℂ) * (φ : G → ℂ) g ∂μ
          = ∫ g : G, (φ : G → ℂ) g * (ι₁ pη : G → ℂ) g ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ pη] with
              g hpg
            rw [hpg, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, ← Complex.star_def,
              star_star, PontryaginDual.toContinuousMap_apply, mul_comm]
        _ = Λext (ι₁ pη) :=
          MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := ∞) ENNReal.one_ne_top Λext (ι₁ pη)
        _ = Λ ⟨ι₁ pη, hpη_mem⟩ := hΛext_eq ⟨ι₁ pη, hpη_mem⟩
        _ = ∫ g : G, pη g * h₁ g ∂μ := by
            change ∫ g : G, (ι₁ pη : G → ℂ) g * h₁ g ∂μ = _
            refine integral_congr_ae ?_
            filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ pη] with
              g hpg
            rw [hpg]
    have hR : ⟪negHardyBasis G ξ, H (hardyBasis G χ)⟫_ℂ = ∫ g : G, pη g * h₁ g ∂μ := by
      have hadj : (ContinuousLinearMap.adjoint (negShift χ)) (H (hardyBasis G 1)) =
          H (hardyBasis G χ) := by
        rw [adjoint_negShift χ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply]
        have hcomm := congrArg (fun T ↦ T (hardyBasis G 1)) (hH χ)
        rw [ContinuousLinearMap.comp_apply, posShift_hardyBasis, mul_one,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hcomm
        exact hcomm.symm
      rw [← hadj, ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis,
        Submodule.coe_inner, coe_negHardyBasis, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [PontryaginDual.coeFn_toLp (χ.val * ξ.val)⁻¹] with g hinv
      rw [RCLike.inner_apply, ← Complex.star_def, hinv, PontryaginDual.inv_apply,
        Circle.coe_inv_eq_conj, ← Complex.star_def, star_star,
        PontryaginDual.toContinuousMap_apply, mul_comm]
    rw [hL, hR]
  · calc ‖φ‖ = ‖Λext‖ :=
          (MeasureTheory.Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).symm.norm_map Λext
      _ = ‖Λ‖ := hΛext_norm
      _ ≤ ‖H‖ := LinearMap.mkContinuous_norm_le Λ₀ (norm_nonneg H) _

/-- **Nehari–Wang distance formula**: the operator norm of `hankelOp G φ` equals the $L^\infty$
distance from $\varphi$ to `hInftySubmodule G`. -/
theorem norm_hankelOp_eq_infDist_hInfty (φ : Lp ℂ ∞ (TauCeti.haarProb G)) :
    ‖hankelOp G φ‖ =
      Metric.infDist φ (hInftySubmodule G : Set (Lp ℂ ∞ (TauCeti.haarProb G))) := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist ⟨0, (hInftySubmodule G).zero_mem⟩).mpr fun ψ hψ ↦ ?_
    rw [dist_eq_norm, hankelOp_eq_of_sub_mem_hInfty (φ₂ := φ - ψ) (by rwa [sub_sub_cancel])]
    exact norm_hankelOp_le (φ - ψ)
  · obtain ⟨φ₀, hφ₀_eq, hφ₀_norm⟩ := exists_hankelOp_eq_of_hankelEq (isHankelEq_hankelOp φ)
    have hmem : φ - φ₀ ∈ hInftySubmodule G :=
      (hankelOp_eq_hankelOp_iff φ φ₀).mp hφ₀_eq.symm
    calc Metric.infDist φ (hInftySubmodule G : Set (Lp ℂ ∞ (TauCeti.haarProb G)))
        ≤ dist φ (φ - φ₀) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖φ₀‖ := by rw [dist_eq_norm, sub_sub_cancel]
      _ ≤ ‖hankelOp G φ‖ := hφ₀_norm

end NehariWang

/-! ### 3. Least Positive Characters, Shift Projections, and Compactness -/

section Compactness

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]

/-- Predicate asserting that the strictly positive cone `strictPosCone G` has a least element
in $\widehat{G}$. -/
def HasLeastPosChar : Prop :=
  ∃ χ₁ : PontryaginDual G, IsLeast (strictPosCone G) χ₁

/-- Definitional unfolding of `HasLeastPosChar`. -/
theorem hasLeastPosChar_def :
    HasLeastPosChar G ↔ ∃ χ₁ : PontryaginDual G, IsLeast (strictPosCone G) χ₁ := by
  rfl

variable {G}

section IdealAndShifts

variable [IsOrderedMonoid (PontryaginDual G)]

/-- When `χ₁` is the least element of `strictPosCone G`, the complement of `{χ₁ ^ n | n : ℕ}`
in `positiveCone G` lies strictly above every power `χ₁ ^ n` and forms a semigroup ideal in
`positiveCone G`. -/
theorem positiveCone_sdiff_powers_isIdeal {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {χ : positiveCone G}
    (hχ : χ.val ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n)) :
    (∀ n : ℕ, χ₁ ^ n < χ.val) ∧
      ∀ ξ : positiveCone G, (ξ * χ).val ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) := by
  have hpow : ∀ n : ℕ, χ₁ ^ n < χ.val := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact lt_of_le_of_ne ((mem_positiveCone_iff G _).mp χ.property) fun h ↦ hχ ⟨0, by simp [h]⟩
    | succ n ih =>
      have hpos : 1 < (χ₁ ^ n)⁻¹ * χ.val := by
        have hle := mul_le_mul_right ih.le (χ₁ ^ n)⁻¹
        rw [inv_mul_cancel] at hle
        exact lt_of_le_of_ne hle fun h ↦ ih.ne <| by
          have hmul := congrArg (fun x ↦ χ₁ ^ n * x) h
          simpa using hmul
      have hge : χ₁ ≤ (χ₁ ^ n)⁻¹ * χ.val := hχ₁.2 ((mem_strictPosCone_iff G _).mpr hpos)
      have hle_succ : χ₁ ^ (n + 1) ≤ χ.val := by
        calc χ₁ ^ (n + 1) = χ₁ ^ n * χ₁ := pow_succ χ₁ n
          _ ≤ χ₁ ^ n * ((χ₁ ^ n)⁻¹ * χ.val) := mul_le_mul_right hge (χ₁ ^ n)
          _ = χ.val := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      exact lt_of_le_of_ne hle_succ fun h ↦ hχ ⟨n + 1, h⟩
  refine ⟨hpow, fun ξ ⟨n, hn⟩ ↦ ?_⟩
  have hle : χ.val ≤ χ₁ ^ n := by
    calc χ.val = 1 * χ.val := (one_mul _).symm
      _ ≤ ξ.val * χ.val := mul_le_mul_left ((mem_positiveCone_iff G _).mp ξ.property) χ.val
      _ = χ₁ ^ n := hn.symm
  exact (hpow n).not_ge hle

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- For every $\chi \in \widehat{G}_+$, $S_\chi^* S_\chi = \mathrm{id}_{H^2(G)}$. -/
theorem adjoint_posShift_comp_posShift (χ : positiveCone G) :
    ContinuousLinearMap.adjoint (posShift χ) ∘L posShift χ =
      ContinuousLinearMap.id ℂ (HardySpace G) :=
  (posShift χ).isometry_iff_adjoint_comp_self.mp (isometry_posShift χ)

/-- For every $\chi \in \widehat{G}_+$, $S_{\overline{\chi}}^* S_{\overline{\chi}} =
\mathrm{id}_{H^2_-(G)}$. -/
theorem adjoint_negShift_comp_negShift (χ : positiveCone G) :
    ContinuousLinearMap.adjoint (negShift χ) ∘L negShift χ =
      ContinuousLinearMap.id ℂ (NegHardySpace G) :=
  (negShift χ).isometry_iff_adjoint_comp_self.mp (isometry_negShift χ)

/-- For the least strictly positive character `χ₁`, $S_{\chi_1}^* S_{\chi_1} = \mathrm{id}$. -/
theorem adjoint_posShift_comp_posShift_least {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    ContinuousLinearMap.adjoint
          (posShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
            (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩) ∘L
        posShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
          (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩ =
      ContinuousLinearMap.id ℂ (HardySpace G) :=
  adjoint_posShift_comp_posShift _

/-- For the least strictly positive character `χ₁`, $S_{\overline{\chi_1}}^* S_{\overline{\chi_1}}
= \mathrm{id}$. -/
theorem adjoint_negShift_comp_negShift_least {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    ContinuousLinearMap.adjoint
          (negShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
            (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩) ∘L
        negShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
          (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩ =
      ContinuousLinearMap.id ℂ (NegHardySpace G) :=
  adjoint_negShift_comp_negShift _

/-- For the least strictly positive character `χ₁`, $S_{\chi_1}^*$ annihilates the constant mode
`hardyBasis G 1`. -/
theorem adjoint_posShift_hardyBasis_one {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    ContinuousLinearMap.adjoint
        (posShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
          (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩)
        (hardyBasis G 1) = 0 := by
  rw [adjoint_posShift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, coe_hardyBasis, Submonoid.coe_one, bilateralShift_toLp, mul_one,
    projPlus_def, Submodule.orthogonalProjectionOnto_eq_zero_iff, ← negHardySubmodule_def]
  exact toLp_mem_negHardySubmodule
    (inv_lt_one_iff_one_lt.mpr ((mem_strictPosCone_iff G _).mp hχ₁.1))

/-- For the least strictly positive character `χ₁`, $S_{\overline{\chi_1}}^*$ annihilates
`negHardyBasis G ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩`. -/
theorem adjoint_negShift_negHardyBasis_least {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    ContinuousLinearMap.adjoint
        (negShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
          (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩)
        (negHardyBasis G ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩) = 0 := by
  rw [adjoint_negShift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, coe_negHardyBasis, bilateralShift_toLp, mul_inv_cancel,
    projMinus_def, Submodule.orthogonalProjectionOnto_eq_zero_iff, negHardySubmodule_def,
    (hardySubmodule G).orthogonal_orthogonal]
  exact toLp_mem_hardySubmodule le_rfl

/-- For the least strictly positive character `χ₁`,
$S_{\chi_1} S_{\chi_1}^* = \mathrm{id}_{H^2(G)} - |1\rangle\langle 1|$. -/
theorem posShift_comp_adjoint_least {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    posShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
          (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩ ∘L
        ContinuousLinearMap.adjoint
          (posShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
            (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩) =
      ContinuousLinearMap.id ℂ (HardySpace G) -
        InnerProductSpace.rankOne ℂ (hardyBasis G 1) (hardyBasis G 1) := by
  let χ₁Pos : positiveCone G :=
    ⟨χ₁, (mem_positiveCone_iff G _).mpr (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (hardyBasis G).dense_span) ?_
  rintro _ ⟨ψ, rfl⟩
  rw [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply]
  by_cases hψ : ψ = 1
  · subst hψ
    have h11 : ⟪hardyBasis G 1, hardyBasis G 1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (hardyBasis G).orthonormal.norm_eq_one 1]; norm_num
    rw [adjoint_posShift_hardyBasis_one hχ₁, map_zero, h11, one_smul, sub_self]
  · have hgt : 1 < ψ.val := lt_of_le_of_ne ((mem_positiveCone_iff G _).mp ψ.property)
      fun h ↦ hψ (Subtype.ext h.symm)
    have hge : χ₁ ≤ ψ.val := hχ₁.2 ((mem_strictPosCone_iff G _).mpr hgt)
    have hge_inv : 1 ≤ χ₁⁻¹ * ψ.val := by
      have h := mul_le_mul_right hge χ₁⁻¹
      rwa [inv_mul_cancel] at h
    let ψ' : positiveCone G := ⟨χ₁⁻¹ * ψ.val, (mem_positiveCone_iff G _).mpr hge_inv⟩
    have hadj : ContinuousLinearMap.adjoint (posShift χ₁Pos) (hardyBasis G ψ) =
        hardyBasis G ψ' := by
      rw [adjoint_posShift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, coe_hardyBasis, bilateralShift_toLp]
      have hmul' : χ₁Pos.val⁻¹ * ψ.val = ψ'.val := rfl
      rw [hmul', ← coe_hardyBasis ψ']
      exact projPlus_mem_subspace_eq_self (hardyBasis G ψ')
    have hmul : χ₁Pos * ψ' = ψ := Subtype.ext (by simp [χ₁Pos, ψ'])
    rw [hadj, posShift_hardyBasis, hmul, (hardyBasis G).orthonormal.inner_eq_zero (Ne.symm hψ),
      zero_smul, sub_zero]

/-- For the least strictly positive character `χ₁`,
$S_{\overline{\chi_1}} S_{\overline{\chi_1}}^* =
\mathrm{id}_{H^2_-(G)} - |\chi_1^{-1}\rangle\langle\chi_1^{-1}|$. -/
theorem negShift_comp_adjoint_least {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    negShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
          (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩ ∘L
        ContinuousLinearMap.adjoint
          (negShift ⟨χ₁, (mem_positiveCone_iff G _).mpr
            (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩) =
      ContinuousLinearMap.id ℂ (NegHardySpace G) -
        InnerProductSpace.rankOne ℂ
          (negHardyBasis G ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩)
          (negHardyBasis G ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩) := by
  let χ₁Pos : positiveCone G :=
    ⟨χ₁, (mem_positiveCone_iff G _).mpr (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩
  let χ₁Strict : {ξ : PontryaginDual G // 1 < ξ} :=
    ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (negHardyBasis G).dense_span) ?_
  rintro _ ⟨ξ, rfl⟩
  rw [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.rankOne_apply]
  by_cases hξ : ξ = χ₁Strict
  · subst hξ
    have hss : ⟪negHardyBasis G χ₁Strict, negHardyBasis G χ₁Strict⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (negHardyBasis G).orthonormal.norm_eq_one χ₁Strict]; norm_num
    rw [adjoint_negShift_negHardyBasis_least hχ₁, map_zero, hss, one_smul, sub_self]
  · have hge : χ₁ ≤ ξ.val := hχ₁.2 ((mem_strictPosCone_iff G _).mpr ξ.property)
    have hgt : χ₁ < ξ.val := lt_of_le_of_ne hge fun h ↦ hξ (Subtype.ext h.symm)
    have hgt_inv : 1 < χ₁⁻¹ * ξ.val := by
      have h := mul_le_mul_right hgt.le χ₁⁻¹
      rw [inv_mul_cancel] at h
      exact lt_of_le_of_ne h fun heq ↦ hgt.ne <| by
        have hm := congrArg (fun x ↦ χ₁ * x) heq
        simpa using hm
    let ξ' : {ξ : PontryaginDual G // 1 < ξ} := ⟨χ₁⁻¹ * ξ.val, hgt_inv⟩
    have hadj : ContinuousLinearMap.adjoint (negShift χ₁Pos) (negHardyBasis G ξ) =
        negHardyBasis G ξ' := by
      rw [adjoint_negShift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, coe_negHardyBasis, bilateralShift_toLp]
      have hinv : χ₁Pos.val * ξ.val⁻¹ = ξ'.val⁻¹ := by
        dsimp [χ₁Pos, ξ']
        rw [mul_inv_rev, inv_inv, mul_comm]
      rw [hinv, ← coe_negHardyBasis ξ']
      exact projMinus_mem_subspace_eq_self (negHardyBasis G ξ')
    rw [hadj, negShift_negHardyBasis]
    have hsub : (⟨χ₁Pos.val * ξ'.val, lt_of_lt_of_le ξ'.property
        (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ₁Pos.property))⟩ :
        {ξ : PontryaginDual G // 1 < ξ}) = ξ := Subtype.ext (by simp [χ₁Pos, ξ'])
    rw [hsub, (negHardyBasis G).orthonormal.inner_eq_zero (Ne.symm hξ), zero_smul, sub_zero]

/-- When `χ₁` is the least strictly positive character, the Hankel operator with symbol
`charToLinfty χ₁⁻¹` is the rank-one operator sending `hardyBasis G 1` to
`negHardyBasis G ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩`. -/
theorem hankelOp_charToLinfty_least_inv {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    hankelOp G (charToLinfty χ₁⁻¹) =
      InnerProductSpace.rankOne ℂ
        (negHardyBasis G ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩) (hardyBasis G 1) := by
  classical
  let χ₁Strict : {ξ : PontryaginDual G // 1 < ξ} :=
    ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩
  refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ χ ↦ ?_
  rw [inner_negHardyBasis_hankelOp_hardyBasis, InnerProductSpace.rankOne_apply,
    inner_smul_right, fourierCoeff_congr_ae (coeFn_charToLinfty χ₁⁻¹) _,
    show (fun g : G ↦ (χ₁⁻¹ g : ℂ)) = PontryaginDual.toContinuousMap χ₁⁻¹ from
      funext fun g ↦ (PontryaginDual.toContinuousMap_apply _ g).symm,
    PontryaginDual.fourierCoeff_toContinuousMap]
  by_cases h1 : χ = 1
  · by_cases h2 : ξ = χ₁Strict
    · subst h1; subst h2
      have h11 : ⟪hardyBasis G 1, hardyBasis G 1⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, (hardyBasis G).orthonormal.norm_eq_one 1]; norm_num
      have h22 : ⟪negHardyBasis G χ₁Strict, negHardyBasis G χ₁Strict⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, (negHardyBasis G).orthonormal.norm_eq_one χ₁Strict]
        norm_num
      rw [h11, h22, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd (by simp [χ₁Strict]) h]
    · subst h1
      rw [(negHardyBasis G).orthonormal.inner_eq_zero h2, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext (by
          simpa using inv_injective h)) h2]
  · rw [(hardyBasis G).orthonormal.inner_eq_zero (Ne.symm h1), zero_mul,
      ite_eq_right_iff.mpr fun h ↦ ?_]
    have hmul : χ.val * ξ.val = χ₁ := inv_injective h
    have hle : χ₁ ≤ ξ.val := hχ₁.2 ((mem_strictPosCone_iff G _).mpr ξ.property)
    have hge : ξ.val ≤ χ₁ := by
      calc ξ.val = 1 * ξ.val := (one_mul _).symm
        _ ≤ χ.val * ξ.val := mul_le_mul_left ((mem_positiveCone_iff G _).mp χ.property) ξ.val
        _ = χ₁ := hmul
    have hξeq : ξ.val = χ₁ := le_antisymm hge hle
    rw [hξeq] at hmul
    exact absurd (Subtype.ext (mul_right_cancel (hmul.trans (one_mul χ₁).symm))) h1

end IdealAndShifts

end Compactness

/-- **Yan–Chen–Guo / Mirotin compactness criterion**: an ordered compact abelian group `G`
admits a nonzero compact Hankel operator `hankelOp G φ` if and only if `HasLeastPosChar G`. -/
theorem exists_ne_zero_isCompactOperator_hankelOp_iff (G : Type*) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [LinearOrder (PontryaginDual G)] [IsOrderedMonoid (PontryaginDual G)] :
    (∃ φ : Lp ℂ ∞ (TauCeti.haarProb G), IsCompactOperator (hankelOp G φ) ∧ hankelOp G φ ≠ 0) ↔
      HasLeastPosChar G := by
  constructor
  · rintro ⟨φ, hcomp, hne⟩
    by_contra hno
    have hnotmem : φ ∉ hInftySubmodule G := mt (hankelOp_eq_zero_iff φ).mpr hne
    rw [mem_hInftySubmodule_iff] at hnotmem
    push Not at hnotmem
    obtain ⟨ζ₀, hζ₀_lt, hc⟩ := hnotmem
    let η : PontryaginDual G := ζ₀⁻¹
    have hη : 1 < η := one_lt_inv.mpr hζ₀_lt
    let c : ℂ := PontryaginDual.fourierCoeff (φ : G → ℂ) η⁻¹
    have hc' : c ≠ 0 := by simpa [c, η] using hc
    have hstep : ∀ x : PontryaginDual G, 1 < x → ∃ y : PontryaginDual G, 1 < y ∧ y < x := by
      intro x hx
      by_contra hnone
      push Not at hnone
      exact hno ⟨x, (mem_strictPosCone_iff G _).mpr hx,
        fun y hy ↦ hnone y ((mem_strictPosCone_iff G _).mp hy)⟩
    let stepFn : {x : PontryaginDual G // 1 < x} → {x : PontryaginDual G // 1 < x} :=
      fun x ↦ ⟨(hstep x.val x.property).choose, (hstep x.val x.property).choose_spec.1⟩
    have hstepFn : ∀ x : {x : PontryaginDual G // 1 < x}, (stepFn x).val < x.val :=
      fun x ↦ (hstep x.val x.property).choose_spec.2
    let seq : ℕ → {x : PontryaginDual G // 1 < x} := Nat.rec (stepFn ⟨η, hη⟩) fun _ x ↦ stepFn x
    have hseq_succ : ∀ n : ℕ, (seq (n + 1)).val < (seq n).val := fun n ↦ hstepFn (seq n)
    have hseq_lt_η : ∀ n : ℕ, (seq n).val < η := by
      intro n
      induction n with
      | zero => exact hstepFn ⟨η, hη⟩
      | succ n ih => exact (hseq_succ n).trans ih
    have hseq_anti : StrictAnti fun n ↦ (seq n).val := strictAnti_nat_of_succ_lt hseq_succ
    let idxNeg : ℕ → {ξ : PontryaginDual G // 1 < ξ} := fun n ↦
      ⟨η * (seq n).val⁻¹, by
        have h := mul_le_mul_left (hseq_lt_η n).le (seq n).val⁻¹
        rw [mul_inv_cancel] at h
        exact lt_of_le_of_ne h fun heq ↦ (hseq_lt_η n).ne <| by
          have hm := congrArg (fun x ↦ x * (seq n).val) heq
          simpa using hm⟩
    have hidx_inj : Function.Injective idxNeg := by
      intro m n hmn
      have heq : η * (seq m).val⁻¹ = η * (seq n).val⁻¹ := congrArg Subtype.val hmn
      exact hseq_anti.injective (inv_injective (mul_left_cancel heq))
    let e : ℕ → NegHardySpace G := fun n ↦ negHardyBasis G (idxNeg n)
    have he_ortho : Orthonormal ℂ e := (negHardyBasis G).orthonormal.comp idxNeg hidx_inj
    let f : ℕ → HardySpace G := fun n ↦
      hardyBasis G ⟨(seq n).val, (mem_positiveCone_iff G _).mpr (le_of_lt (seq n).property)⟩
    let u : ℕ → NegHardySpace G := fun n ↦ hankelOp G φ (f n)
    have hu_inner (n : ℕ) : ⟪e n, u n⟫_ℂ = c := by
      change ⟪negHardyBasis G (idxNeg n),
        hankelOp G φ (hardyBasis G ⟨(seq n).val, (mem_positiveCone_iff G _).mpr
          (le_of_lt (seq n).property)⟩)⟫_ℂ = c
      rw [inner_negHardyBasis_hankelOp_hardyBasis]
      simp [idxNeg, c, η]
    have hK_compact : IsCompact (closure (hankelOp G φ '' Metric.closedBall 0 1)) :=
      hcomp.isCompact_closure_image_closedBall 1
    have hu_mem : ∀ n : ℕ, u n ∈ closure (hankelOp G φ '' Metric.closedBall 0 1) := fun n ↦
      subset_closure ⟨f n, by
        simp [f, Metric.mem_closedBall, dist_zero_right, (hardyBasis G).orthonormal.norm_eq_one],
        rfl⟩
    obtain ⟨w, -, ψ, hψ_mono, hw⟩ := hK_compact.isSeqCompact hu_mem
    have hdist_tend : Tendsto (fun k ↦ ‖u (ψ k) - w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hw
    have hbessel_tend : Tendsto (fun k ↦ ‖⟪e (ψ k), w⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
      (he_ortho.inner_products_summable w).tendsto_atTop_zero.comp hψ_mono.tendsto_atTop
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc'
    have hev1 : ∀ᶠ k in atTop, ‖u (ψ k) - w‖ < ‖c‖ / 2 :=
      hdist_tend (Iio_mem_nhds (half_pos hc_pos))
    have hev2 : ∀ᶠ k in atTop, ‖⟪e (ψ k), w⟫_ℂ‖ ^ 2 < (‖c‖ / 2) ^ 2 :=
      hbessel_tend (Iio_mem_nhds (pow_pos (half_pos hc_pos) 2))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hk2' : ‖⟪e (ψ k), w⟫_ℂ‖ < ‖c‖ / 2 := by
      nlinarith [norm_nonneg ⟪e (ψ k), w⟫_ℂ, half_pos hc_pos]
    have htri : ‖c‖ ≤ ‖u (ψ k) - w‖ + ‖⟪e (ψ k), w⟫_ℂ‖ := by
      calc ‖c‖ = ‖⟪e (ψ k), u (ψ k)⟫_ℂ‖ := by rw [hu_inner]
        _ = ‖⟪e (ψ k), u (ψ k) - w⟫_ℂ + ⟪e (ψ k), w⟫_ℂ‖ := by
            rw [← inner_add_right, sub_add_cancel]
        _ ≤ ‖⟪e (ψ k), u (ψ k) - w⟫_ℂ‖ + ‖⟪e (ψ k), w⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖e (ψ k)‖ * ‖u (ψ k) - w‖ + ‖⟪e (ψ k), w⟫_ℂ‖ := by
            gcongr; exact norm_inner_le_norm _ _
        _ = ‖u (ψ k) - w‖ + ‖⟪e (ψ k), w⟫_ℂ‖ := by
            rw [he_ortho.norm_eq_one (ψ k), one_mul]
    linarith
  · rintro ⟨χ₁, hχ₁⟩
    refine ⟨charToLinfty χ₁⁻¹, ?_, ?_⟩
    · rw [hankelOp_charToLinfty_least_inv hχ₁]
      refine LinearMap.HasFiniteRange.isCompactOperator ?_
      refine (hardyBasis G).hasFiniteRange_of_apply_eq_zero _ {1} fun χ hχ ↦ ?_
      rw [Finset.mem_singleton] at hχ
      rw [InnerProductSpace.rankOne_apply,
        (hardyBasis G).orthonormal.inner_eq_zero (Ne.symm hχ), zero_smul]
    · rw [hankelOp_charToLinfty_least_inv hχ₁]
      exact InnerProductSpace.rankOne_ne_zero
        ((negHardyBasis G).orthonormal.ne_zero ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩)
        ((hardyBasis G).orthonormal.ne_zero 1)

/-- Concrete compactness witness on `Circle`: equipping `PontryaginDual Circle` with the
integer-exponent order makes `PontryaginDual Circle` an ordered monoid satisfying
`HasLeastPosChar Circle`, and the monomial symbol `charToLinfty (PontryaginDual.zpowHom (-1))`
defines a nonzero compact Hankel operator. -/
theorem circle_compact_hankel_witness :
    ∃ ord : LinearOrder (PontryaginDual Circle),
      let _ := ord
      IsOrderedMonoid (PontryaginDual Circle) ∧
        HasLeastPosChar Circle ∧
        IsCompactOperator (hankelOp Circle (charToLinfty (PontryaginDual.zpowHom (-1)))) ∧
        hankelOp Circle (charToLinfty (PontryaginDual.zpowHom (-1))) ≠ 0 := by
  let ord : LinearOrder (PontryaginDual Circle) := LinearOrder.lift'
    (fun χ : PontryaginDual Circle ↦ Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm χ))
    (Multiplicative.toAdd.injective.comp PontryaginDual.zpowEquiv.symm.injective)
  refine ⟨ord, ?_⟩
  let _ := ord
  have hord : IsOrderedMonoid (PontryaginDual Circle) :=
    { mul_le_mul_left := fun a b hab c ↦ by
        change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (a * c)) ≤
          Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (b * c))
        simp only [map_mul, toAdd_mul]
        exact add_le_add hab le_rfl }
  have hsym (k : ℤ) : PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom k) =
      Multiplicative.ofAdd k :=
    PontryaginDual.zpowEquiv.symm_apply_eq.mpr <| PontryaginDual.ext fun z ↦ by
      rw [PontryaginDual.zpowEquiv_apply, toAdd_ofAdd, PontryaginDual.zpowHom_apply]
  have hχ₁ : IsLeast (strictPosCone Circle) (PontryaginDual.zpowHom 1) := by
    constructor
    · rw [mem_strictPosCone_iff, ← PontryaginDual.zpowHom_zero]
      change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom 0)) <
        Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom 1))
      rw [hsym 0, hsym 1, toAdd_ofAdd, toAdd_ofAdd]
      norm_num
    · intro ψ hψ
      rw [mem_strictPosCone_iff, ← PontryaginDual.zpowHom_zero] at hψ
      change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom 0)) <
        Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm ψ) at hψ
      rw [hsym 0, toAdd_ofAdd] at hψ
      change Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom 1)) ≤
        Multiplicative.toAdd (PontryaginDual.zpowEquiv.symm ψ)
      rw [hsym 1, toAdd_ofAdd]
      omega
  have hcomp : IsCompactOperator
      (hankelOp Circle (charToLinfty (PontryaginDual.zpowHom (-1)))) := by
    rw [PontryaginDual.zpowHom_neg 1, hankelOp_charToLinfty_least_inv hχ₁]
    refine LinearMap.HasFiniteRange.isCompactOperator ?_
    refine (hardyBasis Circle).hasFiniteRange_of_apply_eq_zero _ {1} fun χ hχ ↦ ?_
    rw [Finset.mem_singleton] at hχ
    rw [InnerProductSpace.rankOne_apply,
      (hardyBasis Circle).orthonormal.inner_eq_zero (Ne.symm hχ), zero_smul]
  have hne : hankelOp Circle (charToLinfty (PontryaginDual.zpowHom (-1))) ≠ 0 := by
    rw [PontryaginDual.zpowHom_neg 1, hankelOp_charToLinfty_least_inv hχ₁]
    exact InnerProductSpace.rankOne_ne_zero
      ((negHardyBasis Circle).orthonormal.ne_zero
        ⟨PontryaginDual.zpowHom 1, (mem_strictPosCone_iff Circle _).mp hχ₁.1⟩)
      ((hardyBasis Circle).orthonormal.ne_zero 1)
  exact ⟨hord, ⟨PontryaginDual.zpowHom 1, hχ₁⟩, hcomp, hne⟩

end CompactAbelianHardy
