module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.MeasureTheory.Group.Inversion
public import TauCeti.RepresentationTheory.Compact.TraceCoefficient.HilbertSum

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Operator-Valued Compact Fourier Coefficients, Synthesis, and Plancherel Theory

This module develops operator-valued Fourier coefficients, finite-support Fourier synthesis,
Plancherel and Parseval identities, pointwise Fourier inversion, and $L^1$/$L^p$ uniqueness on
compact topological groups directly on `TauCeti`'s Peter–Weyl skeleton infrastructure
(`TauCeti.IrrepModel`, `TauCeti.IsIrrepSkeleton`, `TauCeti.peterWeylBasis`, and
`TauCeti.peterWeylTraceEquiv`).

## Main declarations

* `TauCeti.IrrepModel.fourierOp`: operator-valued Fourier coefficient
  $\widehat{f}(m) = \int_G f(x)\,m.\mathrm{rep}(x)^*\,d\mu(x)$ on
  `EuclideanSpace ℂ (Fin m.dim)`, with linearity and left-translation covariance
  `m.fourierOp (leftRegularLp ℂ G g f) = m.fourierOp f ∘L (m.rep g).adjoint`.
* `TauCeti.fourierSynthesis`, `TauCeti.fourierOp_fourierSynthesis`: finite-support Fourier synthesis
  $x \mapsto \sum_{i \in S} d_i\,\mathrm{tr}(\pi_i(x) F(i)) \in C(G, \mathbb{C})$ and Schur
  synthesis orthogonality.
* `TauCeti.peterWeylTraceEquiv_invLp_apply_eq_fourierOp`: bridge between
  `TauCeti.peterWeylTraceEquiv` coordinates of `invLpₗᵢ ℂ f` and `TauCeti.IrrepModel.fourierOp`.
* `TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp`, `TauCeti.tsum_trace_adjoint_fourierOp`,
  `TauCeti.fourierSynthesis_fourierOp_eq`, `TauCeti.ae_eq_zero_of_fourierOp_eq_zero`,
  `TauCeti.eq_zero_of_fourierOp_eq_zero_lp`: operator-valued Plancherel and Parseval identities,
  exact pointwise Fourier inversion on $C(G, \mathbb{C})$, and $L^1$ / $L^p$ ($1 \le p \le \infty$)
  Fourier uniqueness.
-/

public section

open Filter MeasureTheory Matrix Topology
open scoped ENNReal InnerProductSpace

/-! ### Operator-valued compact-group Fourier coefficients and Fourier synthesis -/

namespace TauCeti

section CompactFourierSynthesis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Operator-valued compact-group Fourier coefficient
$\widehat{f}(m) = \int_G f(x)\,m.\mathrm{rep}(x)^*\,d\mu(x)$ of a scalar function `f : G → ℂ` at an
irreducible unitary model `m : IrrepModel ℂ G` with respect to `haarProb G`. -/
noncomputable def IrrepModel.fourierOp (m : IrrepModel ℂ G) (f : G → ℂ) :
    EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim) :=
  ∫ x, f x • (m.rep x).adjoint ∂haarProb G

/-- Unfolding identity for `IrrepModel.fourierOp` as a Bochner integral against `haarProb G`. -/
lemma IrrepModel.fourierOp_def (m : IrrepModel ℂ G) (f : G → ℂ) :
    m.fourierOp f = ∫ x, f x • (m.rep x).adjoint ∂haarProb G := by
  rw [IrrepModel.fourierOp]

/-- Almost-everywhere congruence for `IrrepModel.fourierOp`. -/
theorem IrrepModel.fourierOp_congr_ae (m : IrrepModel ℂ G) {f₁ f₂ : G → ℂ}
    (h : f₁ =ᵐ[haarProb G] f₂) :
    m.fourierOp f₁ = m.fourierOp f₂ := by
  rw [IrrepModel.fourierOp_def, IrrepModel.fourierOp_def]
  exact integral_congr_ae (h.mono fun x hx ↦ congrArg (· • (m.rep x).adjoint) hx)

/-- Bochner integrability of `x ↦ f x • (m.rep x).adjoint` for `f ∈ L¹(haarProb G)`. -/
theorem IrrepModel.integrable_smul_adjoint (m : IrrepModel ℂ G) {f : G → ℂ}
    (hf : Integrable f (haarProb G)) :
    Integrable (fun x ↦ f x • (m.rep x).adjoint) (haarProb G) := by
  have hcont : Continuous fun x : G ↦ (m.rep x).adjoint := by
    have heq : (fun x : G ↦ (m.rep x).adjoint) = fun x : G ↦ m.rep x⁻¹ :=
      funext fun x ↦ m.isUnitary.adjoint_eq_inv x
    rw [heq]
    exact m.continuous_rep.comp continuous_inv
  refine (hf.norm.const_mul 1).mono'
    (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, mul_comm]
  gcongr
  rw [m.isUnitary.adjoint_eq_inv]
  exact m.isUnitary.norm_le_one x⁻¹

/-- The operator-valued Fourier coefficient of the zero function vanishes. -/
@[simp, grind =]
lemma IrrepModel.fourierOp_zero (m : IrrepModel ℂ G) :
    m.fourierOp 0 = 0 := by
  simp [IrrepModel.fourierOp_def]

/-- Scalar homogeneity of `IrrepModel.fourierOp`. -/
@[simp]
theorem IrrepModel.fourierOp_smul (m : IrrepModel ℂ G) (c : ℂ) (f : G → ℂ) :
    m.fourierOp (c • f) = c • m.fourierOp f := by
  rw [IrrepModel.fourierOp_def, IrrepModel.fourierOp_def]
  simp_rw [Pi.smul_apply, smul_assoc]
  exact integral_smul c _

/-- Additivity of `IrrepModel.fourierOp` on `L¹(haarProb G)`. -/
theorem IrrepModel.fourierOp_add (m : IrrepModel ℂ G) {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G)) :
    m.fourierOp (f₁ + f₂) = m.fourierOp f₁ + m.fourierOp f₂ := by
  rw [IrrepModel.fourierOp_def, IrrepModel.fourierOp_def, IrrepModel.fourierOp_def]
  simp_rw [Pi.add_apply, add_smul]
  exact integral_add (m.integrable_smul_adjoint hf₁) (m.integrable_smul_adjoint hf₂)

/-- Negation compatibility of `IrrepModel.fourierOp`. -/
@[simp]
lemma IrrepModel.fourierOp_neg (m : IrrepModel ℂ G) (f : G → ℂ) :
    m.fourierOp (-f) = -m.fourierOp f := by
  rw [IrrepModel.fourierOp_def, IrrepModel.fourierOp_def]
  simp_rw [Pi.neg_apply, neg_smul]
  exact integral_neg _

/-- Subtraction compatibility of `IrrepModel.fourierOp` on `L¹(haarProb G)`. -/
theorem IrrepModel.fourierOp_sub (m : IrrepModel ℂ G) {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ (haarProb G)) (hf₂ : Integrable f₂ (haarProb G)) :
    m.fourierOp (f₁ - f₂) = m.fourierOp f₁ - m.fourierOp f₂ := by
  rw [sub_eq_add_neg, m.fourierOp_add hf₁ hf₂.neg, m.fourierOp_neg, ← sub_eq_add_neg]

/-- Matrix-element characterization of `IrrepModel.fourierOp`: for `f ∈ L¹(haarProb G)`,
`⟪u, m.fourierOp f v⟫_ℂ = ∫ x, f x * ⟪m.rep x u, v⟫_ℂ ∂haarProb G`. -/
theorem IrrepModel.inner_fourierOp_right (m : IrrepModel ℂ G) {f : G → ℂ}
    (hf : Integrable f (haarProb G)) (u v : EuclideanSpace ℂ (Fin m.dim)) :
    ⟪u, m.fourierOp f v⟫_ℂ = ∫ x, f x * ⟪m.rep x u, v⟫_ℂ ∂haarProb G := by
  have hint := m.integrable_smul_adjoint hf
  rw [IrrepModel.fourierOp_def, ContinuousLinearMap.integral_apply hint]
  simp only [smul_apply]
  have hint_vec : Integrable (fun x ↦ f x • (m.rep x).adjoint v) (haarProb G) := by
    simpa using (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin m.dim)) v).integrable_comp hint
  have hcomm := (innerSL ℂ u).integral_comp_comm hint_vec
  dsimp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change ⟪u, f x • (m.rep x).adjoint v⟫_ℂ = f x * ⟪m.rep x u, v⟫_ℂ
  rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]

/-- Left-translation covariance of `IrrepModel.fourierOp`:
`m.fourierOp (leftRegularLp ℂ G g f) = m.fourierOp f ∘L (m.rep g).adjoint`. -/
theorem IrrepModel.fourierOp_leftRegularLp (m : IrrepModel ℂ G) (g : G)
    (f : Lp ℂ 2 (haarProb G)) :
    m.fourierOp (leftRegularLp ℂ G g f) = m.fourierOp f ∘L (m.rep g).adjoint := by
  have hf_int : Integrable f (haarProb G) := (Lp.memLp f).integrable one_le_two
  have hLg_int : Integrable (leftRegularLp ℂ G g f) (haarProb G) :=
    (Lp.memLp (leftRegularLp ℂ G g f)).integrable one_le_two
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [m.inner_fourierOp_right hLg_int u v, ContinuousLinearMap.comp_apply,
    m.inner_fourierOp_right hf_int u ((m.rep g).adjoint v)]
  have hae : (fun x ↦ (leftRegularLp ℂ G g f : G → ℂ) x * ⟪m.rep x u, v⟫_ℂ) =ᵐ[haarProb G]
      fun x ↦ (f : G → ℂ) (g⁻¹ * x) * ⟪m.rep x u, v⟫_ℂ :=
    (coeFn_leftRegularLp g f).mono fun x hx ↦ by
      change (leftRegularLp ℂ G g f : G → ℂ) x * _ = _; rw [hx]
  rw [integral_congr_ae hae]
  have hsub := integral_mul_left_eq_self
    (μ := haarProb G) (fun y ↦ (f : G → ℂ) y * ⟪m.rep (g * y) u, v⟫_ℂ) g⁻¹
  rw [(integral_congr_ae (Eventually.of_forall fun x ↦ by rw [mul_inv_cancel_left])).trans hsub]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Finite-support Fourier synthesis $\mathcal{F}^{-1}_S(F) \in C(G, \mathbb{C})$ defined by
`x ↦ ∑ i ∈ S, ((models i).dim : ℂ) * LinearMap.trace ℂ _ ((models i).rep x ∘L F i).toLinearMap`. -/
noncomputable def fourierSynthesis {ι : Type*} (models : ι → IrrepModel ℂ G) (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) : C(G, ℂ) :=
  ∑ i ∈ S,
    { toFun := fun x ↦ ((models i).dim : ℂ) *
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
          ((models i).rep x ∘L F i).toLinearMap
      continuous_toFun := by
        refine continuous_const.mul ?_
        have hc : Continuous fun x : G ↦ (models i).rep x ∘L F i :=
          (models i).continuous_rep.clm_comp continuous_const
        exact ((traceCLM ℂ (EuclideanSpace ℂ (Fin (models i).dim))).continuous.comp hc).congr
          fun _ ↦ traceCLM_apply _ }

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Pointwise evaluation formula for `fourierSynthesis`. -/
@[simp, grind =]
lemma fourierSynthesis_apply {ι : Type*} (models : ι → IrrepModel ℂ G) (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) (x : G) :
    fourierSynthesis models S F x = ∑ i ∈ S, ((models i).dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        ((models i).rep x ∘L F i).toLinearMap := by
  rw [fourierSynthesis, FunLike.coe_sum, Finset.sum_apply]; rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma fourierSynthesis_eq_sum_star_matrixCoeff {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) (x : G) :
    fourierSynthesis models S F x =
      ∑ i ∈ S, ((models i).dim : ℂ) *
        ∑ k : Fin (models i).dim,
          (starRingEnd ℂ)
            (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
              (F i ((models i).basis k)) ((models i).basis k) x) := by
  rw [fourierSynthesis_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [LinearMap.trace_eq_sum_inner _ (models i).basis]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContRepresentation.matrixCoeff_apply, ← inner_conj_symm ((models i).basis k)]
  rfl

/-- Synthesis orthogonality: for any irreducible skeleton `h : IsIrrepSkeleton models`, finite set
`S : Finset ι`, operator family `F`, and index `i₀ : ι`,
`(models i₀).fourierOp (fourierSynthesis models S F) = if i₀ ∈ S then F i₀ else 0`. -/
theorem fourierOp_fourierSynthesis {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) [DecidableEq ι] (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) (i₀ : ι) :
    (models i₀).fourierOp (fourierSynthesis models S F) = if i₀ ∈ S then F i₀ else 0 := by
  have hint_syn : Integrable (fourierSynthesis models S F) (haarProb G) :=
    integrable_continuousMap G (fourierSynthesis models S F)
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [(models i₀).inner_fourierOp_right hint_syn u v]
  have hfun : (fun x : G ↦ fourierSynthesis models S F x * ⟪(models i₀).rep x u, v⟫_ℂ) =
      fun x : G ↦ ∑ i ∈ S, ∑ k : Fin (models i).dim,
        ((models i).dim : ℂ) *
          ((starRingEnd ℂ)
            (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
              (F i ((models i).basis k)) ((models i).basis k) x) *
            ⟪(models i₀).rep x u, v⟫_ℂ) := by
    ext x
    rw [fourierSynthesis_eq_sum_star_matrixCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  have hint_term : ∀ i : ι, ∀ k : Fin (models i).dim,
      Integrable (fun x : G ↦ ((models i).dim : ℂ) *
        ((starRingEnd ℂ)
          (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
            (F i ((models i).basis k)) ((models i).basis k) x) *
          ⟪(models i₀).rep x u, v⟫_ℂ)) (haarProb G) := fun i k ↦ by
    let cCM : C(G, ℂ) := ((models i).dim : ℂ) •
      (star (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
        (F i ((models i).basis k)) ((models i).basis k)) *
        ContRepresentation.matrixCoeff (models i₀).rep (models i₀).continuous_rep u v)
    exact (integrable_continuousMap G cCM).congr (Eventually.of_forall fun x ↦ by
      simp [cCM, ContRepresentation.matrixCoeff_apply, RCLike.star_def])
  rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_term i k]
  have hinner_lp : ∀ i : ι, ∀ k : Fin (models i).dim,
      ∫ x : G, ((models i).dim : ℂ) *
        ((starRingEnd ℂ)
          (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
            (F i ((models i).basis k)) ((models i).basis k) x) *
          ⟪(models i₀).rep x u, v⟫_ℂ) ∂haarProb G =
        ((models i).dim : ℂ) *
          ⟪ContRepresentation.matrixCoeffLp (models i).rep (models i).continuous_rep
              (F i ((models i).basis k)) ((models i).basis k),
            ContRepresentation.matrixCoeffLp (models i₀).rep (models i₀).continuous_rep u v⟫_ℂ := by
    intro i k
    rw [integral_const_mul]
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContRepresentation.coeFn_matrixCoeffLp (models i).rep (models i).continuous_rep
      (F i ((models i).basis k)) ((models i).basis k),
      ContRepresentation.coeFn_matrixCoeffLp (models i₀).rep (models i₀).continuous_rep u v]
      with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, ContRepresentation.matrixCoeff_apply, mul_comm]
  have hstep : ∑ i ∈ S, ∫ x : G, ∑ k : Fin (models i).dim,
      ((models i).dim : ℂ) *
        ((starRingEnd ℂ)
          (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
            (F i ((models i).basis k)) ((models i).basis k) x) *
          ⟪(models i₀).rep x u, v⟫_ℂ) ∂haarProb G =
      ∑ i ∈ S, ∑ k : Fin (models i).dim,
        ((models i).dim : ℂ) *
          ⟪ContRepresentation.matrixCoeffLp (models i).rep (models i).continuous_rep
              (F i ((models i).basis k)) ((models i).basis k),
            ContRepresentation.matrixCoeffLp (models i₀).rep (models i₀).continuous_rep u v⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_term i k]
    exact Finset.sum_congr rfl fun k _ ↦ hinner_lp i k
  rw [hstep]
  by_cases hmem : i₀ ∈ S
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hd0 : ((models i₀).dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (models i₀).dim_pos.ne'
      have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ (Fin (models i₀).dim)) =
          (models i₀).dim := finrank_euclideanSpace_fin
      have hterm : ∀ k : Fin (models i₀).dim,
          ((models i₀).dim : ℂ) *
            ⟪ContRepresentation.matrixCoeffLp (models i₀).rep (models i₀).continuous_rep
                (F i₀ ((models i₀).basis k)) ((models i₀).basis k),
              ContRepresentation.matrixCoeffLp (models i₀).rep (models i₀).continuous_rep u v⟫_ℂ =
            (starRingEnd ℂ) ⟪F i₀ ((models i₀).basis k), u⟫_ℂ * ⟪(models i₀).basis k, v⟫_ℂ := by
        intro k
        rw [(models i₀).rep.schur_orthogonality_self (models i₀).continuous_rep
          (models i₀).isUnitary (models i₀).isIrreducible, hfinrank, ← mul_assoc,
          mul_inv_cancel₀ hd0, one_mul]
      simp_rw [hterm]
      have hexp := ((models i₀).basis).sum_repr v
      conv_rhs => rw [← hexp, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply,
        ← inner_conj_symm u, mul_comm]
    · intro i _ hne
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [(models i).rep.schur_orthogonality (models i).continuous_rep
        (models i₀).rep (models i₀).continuous_rep (models i₀).isUnitary
        (models i).isIrreducible (models i₀).isIrreducible (h.pairwise_isEmpty_equiv hne),
        mul_zero]
    · intro hnot; exact absurd hmem hnot
  · simp only [hmem, ↓reduceIte, zero_apply, inner_zero_right]
    refine Finset.sum_eq_zero fun i hiS ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i ≠ i₀ := fun heq ↦ hmem (heq ▸ hiS)
    rw [(models i).rep.schur_orthogonality (models i).continuous_rep
      (models i₀).rep (models i₀).continuous_rep (models i₀).isUnitary
      (models i).isIrreducible (models i₀).isIrreducible (h.pairwise_isEmpty_equiv hne),
      mul_zero]

/-! ### Operator-valued Plancherel, Parseval, pointwise inversion, and `Lᵖ` uniqueness -/

private lemma inner_fourierOp_basis (m : IrrepModel ℂ G) (f : Lp ℂ 2 (haarProb G))
    (j k : Fin m.dim) :
    ⟪m.basis j, m.fourierOp f (m.basis k)⟫_ℂ =
      ((Real.sqrt m.dim : ℂ))⁻¹ *
        ⟪(peterWeylBlockOrthonormalBasis m (k, j) : Lp ℂ 2 (haarProb G)), invLpₗᵢ ℂ f⟫_ℂ := by
  rw [m.inner_fourierOp_right ((Lp.memLp f).integrable one_le_two),
    coe_peterWeylBlockOrthonormalBasis (fun _ : Unit ↦ m) () (k, j), L2.inner_def,
    ← integral_const_mul, ← integral_inv_eq_self (μ := haarProb G)
      (fun x : G ↦ (f : G → ℂ) x * ⟪m.rep x (m.basis j), m.basis k⟫_ℂ)]
  refine integral_congr_ae ?_
  have hd : (0 : ℝ) < m.dim := Nat.cast_pos.mpr m.dim_pos
  have hsqrt_ne : (Real.sqrt m.dim : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  filter_upwards [coeFn_peterWeylFamily (fun _ : Unit ↦ m) ⟨(), (k, j)⟩,
    coeFn_invLpₗᵢ (𝕜 := ℂ) f] with x hpw hfi
  have hunit : ⟪m.basis j, m.rep x (m.basis k)⟫_ℂ = ⟪m.rep x⁻¹ (m.basis j), m.basis k⟫_ℂ := by
    simpa using (m.isUnitary.inner_map_left x⁻¹ (m.basis j) (m.basis k)).symm
  rw [RCLike.inner_apply, hpw, hfi, map_mul, RCLike.conj_ofReal, inner_conj_symm, hunit]
  calc
    (f : G → ℂ) x⁻¹ * ⟪m.rep x⁻¹ (m.basis j), m.basis k⟫_ℂ
      = (((Real.sqrt m.dim : ℂ))⁻¹ * (Real.sqrt m.dim : ℂ)) *
          ⟪m.rep x⁻¹ (m.basis j), m.basis k⟫_ℂ * (f : G → ℂ) x⁻¹ := by
          rw [inv_mul_cancel₀ hsqrt_ne, one_mul, mul_comm]
    _ = (Real.sqrt m.dim : ℂ)⁻¹ *
          ((f : G → ℂ) x⁻¹ * ((Real.sqrt m.dim : ℂ) * ⟪m.rep x⁻¹ (m.basis j), m.basis k⟫_ℂ)) := by
          ring

/-- Bridge between `peterWeylTraceEquiv` coordinates of `invLpₗᵢ ℂ f` and `IrrepModel.fourierOp`:
`peterWeylTraceEquiv h (invLpₗᵢ ℂ f) i (j, k) = √d_i * ⟪e_j, (models i).fourierOp f e_k⟫_ℂ`. -/
theorem peterWeylTraceEquiv_invLp_apply_eq_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp ℂ 2 (haarProb G)) (i : ι)
    (j k : Fin (models i).dim) :
    peterWeylTraceEquiv h (invLpₗᵢ ℂ f) i (j, k) =
      (Real.sqrt (models i).dim : ℂ) *
        ⟪(models i).basis j, (models i).fourierOp f ((models i).basis k)⟫_ℂ := by
  have hd : (0 : ℝ) < (models i).dim := Nat.cast_pos.mpr (models i).dim_pos
  have hsqrt_ne : (Real.sqrt (models i).dim : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  rw [inner_fourierOp_basis (models i) f j k, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul,
    peterWeylTraceEquiv_apply]

private noncomputable def fourierTraceEquiv {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) :
    Lp ℂ 2 (haarProb G) ≃ₗᵢ[ℂ]
      lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
  (invLpₗᵢ ℂ).trans (peterWeylTraceEquiv h)

private lemma fourierTraceEquiv_apply_eq_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp ℂ 2 (haarProb G)) (i : ι)
    (j k : Fin (models i).dim) :
    fourierTraceEquiv h f i (j, k) =
      (Real.sqrt (models i).dim : ℂ) *
        ⟪(models i).basis j, (models i).fourierOp f ((models i).basis k)⟫_ℂ :=
  peterWeylTraceEquiv_invLp_apply_eq_fourierOp h f i j k

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma sq_hilbertSchmidtNorm_euclidean {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d,
        ‖⟪EuclideanSpace.basisFun (Fin d) ℂ j, T (EuclideanSpace.basisFun (Fin d) ℂ k)⟫_ℂ‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℂ
  rw [T.sq_hilbertSchmidtNorm e.toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_comm]
  rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma trace_adjoint_comp_eq_sum_inner {d : ℕ}
    (A B : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) (A.adjoint ∘L B).toLinearMap =
      ∑ j : Fin d, ∑ k : Fin d,
        (starRingEnd ℂ)
          ⟪EuclideanSpace.basisFun (Fin d) ℂ j, A (EuclideanSpace.basisFun (Fin d) ℂ k)⟫_ℂ *
          ⟪EuclideanSpace.basisFun (Fin d) ℂ j, B (EuclideanSpace.basisFun (Fin d) ℂ k)⟫_ℂ := by
  let e := EuclideanSpace.basisFun (Fin d) ℂ
  rw [LinearMap.trace_eq_sum_inner _ e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ⟪e k, A.adjoint (B (e k))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, ← e.repr.inner_map_map,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, e.repr_apply_apply, e.repr_apply_apply, mul_comm]

private lemma norm_sq_peterWeylTraceEquiv_fiber {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp ℂ 2 (haarProb G)) (i : ι) :
    ‖fourierTraceEquiv h f i‖ ^ 2 =
      ((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq_hilbertSchmidtNorm_euclidean,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ‖(fourierTraceEquiv h f i).ofLp (j, k)‖ ^ 2 = _
  have heq := fourierTraceEquiv_apply_eq_fourierOp h f i j k
  change (fourierTraceEquiv h f i).ofLp (j, k) = _ at heq
  rw [heq, IrrepModel.basis_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Summability of the operator-valued Plancherel series
`∑' i, ((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2`. -/
theorem summable_hilbertSchmidtNorm_sq_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp ℂ 2 (haarProb G)) :
    Summable fun i : ι ↦
      ((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 := by
  have hmem : Summable fun i : ι ↦ ‖fourierTraceEquiv h f i‖ ^ 2 := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
      (lp.memℓp (fourierTraceEquiv h f))
  exact hmem.congr fun i ↦ norm_sq_peterWeylTraceEquiv_fiber h f i

/-- Operator-valued Plancherel theorem: for any irreducible skeleton `h : IsIrrepSkeleton models`
and `f : Lp ℂ 2 (haarProb G)`,
`∑' i, ((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2 = ‖f‖ ^ 2`. -/
theorem tsum_hilbertSchmidtNorm_sq_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f : Lp ℂ 2 (haarProb G)) :
    (∑' i : ι, ((models i).dim : ℝ) * ((models i).fourierOp f).hilbertSchmidtNorm ^ 2) =
      ‖f‖ ^ 2 := by
  have htsum : (∑' i : ι, ‖fourierTraceEquiv h f i‖ ^ 2) = ‖f‖ ^ 2 := by
    simpa [(fourierTraceEquiv h).norm_map f] using
      (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (fourierTraceEquiv h f)).tsum_eq
  rw [← htsum]
  exact tsum_congr fun i ↦ (norm_sq_peterWeylTraceEquiv_fiber h f i).symm

private lemma trace_adjoint_fourierOp_eq_inner_fiber {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f₁ f₂ : Lp ℂ 2 (haarProb G)) (i : ι) :
    ((models i).dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        (((models i).fourierOp f₁).adjoint ∘L (models i).fourierOp f₂).toLinearMap =
      ⟪fourierTraceEquiv h f₁ i, fourierTraceEquiv h f₂ i⟫_ℂ := by
  rw [trace_adjoint_comp_eq_sum_inner, Finset.mul_sum,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq₁ := fourierTraceEquiv_apply_eq_fourierOp h f₁ i j k
  have heq₂ := fourierTraceEquiv_apply_eq_fourierOp h f₂ i j k
  change (fourierTraceEquiv h f₁ i).ofLp (j, k) = _ at heq₁
  change (fourierTraceEquiv h f₂ i).ofLp (j, k) = _ at heq₂
  change _ = (fourierTraceEquiv h f₂ i).ofLp (j, k) *
    (starRingEnd ℂ) ((fourierTraceEquiv h f₁ i).ofLp (j, k))
  rw [heq₁, heq₂, IrrepModel.basis_def, map_mul, Complex.conj_ofReal]
  have hd : ((models i).dim : ℂ) =
      ((Real.sqrt (models i).dim * Real.sqrt (models i).dim : ℝ) : ℂ) := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [hd]; push_cast; ring

/-- Summability of the operator-valued Parseval series
`∑' i, d_i * tr(((models i).fourierOp f₁)† ∘ ((models i).fourierOp f₂))`. -/
theorem summable_trace_adjoint_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f₁ f₂ : Lp ℂ 2 (haarProb G)) :
    Summable fun i : ι ↦ ((models i).dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        (((models i).fourierOp f₁).adjoint ∘L (models i).fourierOp f₂).toLinearMap :=
  (lp.summable_inner (𝕜 := ℂ) (fourierTraceEquiv h f₁) (fourierTraceEquiv h f₂)).congr
    fun i ↦ (trace_adjoint_fourierOp_eq_inner_fiber h f₁ f₂ i).symm

/-- Operator-valued Parseval identity: for all `f₁, f₂ : Lp ℂ 2 (haarProb G)`,
`∑' i, d_i * tr(((models i).fourierOp f₁)† ∘ ((models i).fourierOp f₂)) = ⟪f₁, f₂⟫_ℂ`. -/
theorem tsum_trace_adjoint_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (f₁ f₂ : Lp ℂ 2 (haarProb G)) :
    (∑' i : ι, ((models i).dim : ℂ) *
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        (((models i).fourierOp f₁).adjoint ∘L (models i).fourierOp f₂).toLinearMap) =
      ⟪f₁, f₂⟫_ℂ := by
  rw [← (fourierTraceEquiv h).inner_map_map f₁ f₂, lp.inner_eq_tsum]
  exact tsum_congr (trace_adjoint_fourierOp_eq_inner_fiber h f₁ f₂)

/-- `L²` injectivity of `IrrepModel.fourierOp` over an irreducible skeleton. -/
theorem eq_zero_of_fourierOp_eq_zero_l2 {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {f : Lp ℂ 2 (haarProb G)}
    (hf : ∀ i : ι, (models i).fourierOp f = 0) : f = 0 := by
  have hsq := tsum_hilbertSchmidtNorm_sq_fourierOp h f
  simp only [hf, ContinuousLinearMap.hilbertSchmidtNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, tsum_zero] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)

/-- Two `L²` functions with equal operator-valued Fourier coefficients over a skeleton coincide. -/
theorem eq_of_fourierOp_eq_l2 {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {f₁ f₂ : Lp ℂ 2 (haarProb G)}
    (hf : ∀ i : ι, (models i).fourierOp f₁ = (models i).fourierOp f₂) : f₁ = f₂ := by
  refine sub_eq_zero.mp (eq_zero_of_fourierOp_eq_zero_l2 h fun i ↦ ?_)
  rw [(models i).fourierOp_congr_ae (Lp.coeFn_sub f₁ f₂),
    (models i).fourierOp_sub ((Lp.memLp f₁).integrable one_le_two)
      ((Lp.memLp f₂).integrable one_le_two), hf i, sub_self]

/-- Exact pointwise Fourier inversion on `C(G, ℂ)`: if `{i | (models i).fourierOp f ≠ 0} ⊆ S`,
then `fourierSynthesis models S (fun i ↦ (models i).fourierOp f) = f`. -/
theorem fourierSynthesis_fourierOp_eq {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (S : Finset ι) (f : C(G, ℂ))
    (hsupp : {i : ι | (models i).fourierOp f ≠ 0} ⊆ (S : Set ι)) :
    fourierSynthesis models S (fun i ↦ (models i).fourierOp f) = f := by
  classical
  let g : C(G, ℂ) := fourierSynthesis models S (fun i ↦ (models i).fourierOp f) - f
  have hg_four : ∀ i : ι, (models i).fourierOp (ContinuousMap.toLp 2 (haarProb G) ℂ g) = 0 := by
    intro i
    rw [(models i).fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) g),
      show (g : G → ℂ) = (fourierSynthesis models S (fun j ↦ (models j).fourierOp f) : G → ℂ) -
        (f : G → ℂ) from rfl,
      (models i).fourierOp_sub
        (integrable_continuousMap G (fourierSynthesis models S fun j ↦ (models j).fourierOp f))
        (integrable_continuousMap G f),
      fourierOp_fourierSynthesis h S (fun j ↦ (models j).fourierOp f) i]
    by_cases hi : i ∈ S
    · simp [hi]
    · have h0 : (models i).fourierOp f = 0 := by_contra fun hne ↦ hi (hsupp hne)
      simp [hi, h0]
  have hlp0 : ContinuousMap.toLp 2 (haarProb G) ℂ g = 0 :=
    eq_zero_of_fourierOp_eq_zero_l2 h hg_four
  have hae0 : (g : G → ℂ) =ᵐ[haarProb G] (0 : C(G, ℂ)) :=
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) g).symm.trans
      (by rw [hlp0]; exact Lp.coeFn_zero ℂ 2 (haarProb G))
  exact sub_eq_zero.mp (ContinuousMap.ext (congrFun
    ((g.continuous.ae_eq_iff_eq (μ := haarProb G) (0 : C(G, ℂ)).continuous).mp hae0)))

/-- `L¹` Fourier uniqueness on compact groups: if `f ∈ L¹(haarProb G)` satisfies
`(models i).fourierOp f = 0` for every `i : ι` in an irreducible skeleton `models`, then
`f =ᵐ[haarProb G] 0`. -/
theorem ae_eq_zero_of_fourierOp_eq_zero {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {f : G → ℂ} (hf : Integrable f (haarProb G))
    (hfour : ∀ i : ι, (models i).fourierOp f = 0) :
    f =ᵐ[haarProb G] 0 := by
  have hint_cont : ∀ w : C(G, ℂ), Integrable (fun x ↦ f x * w x) (haarProb G) := fun w ↦
    (hf.norm.const_mul ‖w‖).mono' (hf.aestronglyMeasurable.mul w.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        change ‖f x * w x‖ ≤ ‖w‖ * ‖f x‖; rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w x) (norm_nonneg _))
  let Φ : C(G, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun w := ∫ x, f x * w x ∂haarProb G
      map_add' w₁ w₂ := by
        simp only [add_apply, mul_add]
        exact integral_add (hint_cont w₁) (hint_cont w₂)
      map_smul' c w := by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun x ↦ f x * (c * w x)) = fun x ↦ c * (f x * w x) by ext; ring,
          integral_const_mul] }
    (∫ x, ‖f x‖ ∂haarProb G) fun w ↦ by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.norm.const_mul ‖w‖)
        (Eventually.of_forall fun x ↦ ?_)).trans_eq (by rw [integral_const_mul, mul_comm]))
      change ‖f x * w x‖ ≤ ‖w‖ * ‖f x‖
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w x) (norm_nonneg _)
  have hK : ∀ (i : ι) (u v : EuclideanSpace ℂ (Fin (models i).dim)),
      Φ (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep u v) = 0 := by
    intro i u v
    change ∫ x,
      f x * (ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep u v) x
      ∂haarProb G = 0
    simp_rw [ContRepresentation.matrixCoeff_apply]
    rw [← (models i).inner_fourierOp_right hf u v, hfour i]; simp
  have hΦ_conv : ∀ (k : C(G, ℂ)) (g : Lp ℂ 2 (haarProb G)), Φ (convolutionCLM k g) = 0 := by
    intro k g
    let Ψ : Lp ℂ 2 (haarProb G) →L[ℂ] ℂ := Φ.comp (convolutionCLM k)
    have hker : Submodule.span ℂ (Set.range (peterWeylFamily models)) ≤
        LinearMap.ker (Ψ : Lp ℂ 2 (haarProb G) →ₗ[ℂ] ℂ) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, j, l⟩, rfl⟩
      let w' : EuclideanSpace ℂ (Fin (models i).dim) :=
        ∫ z, k z • (models i).rep z ((models i).basis l) ∂haarProb G
      have hint_w' : Integrable
          (fun z : G ↦ k z • (models i).rep z ((models i).basis l)) (haarProb G) :=
        (k.continuous.smul
          ((models i).continuous_rep.clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hconv_eq : convolutionCLM k (peterWeylFamily models ⟨i, (j, l)⟩) =
          (Real.sqrt (models i).dim : ℂ) •
            ContRepresentation.matrixCoeff (models i).rep (models i).continuous_rep
              ((models i).basis j) w' := by
        ext x
        rw [peterWeylFamily_eq_toLp, convolutionCLM_toLp_apply, smul_apply,
          smul_eq_mul, ContRepresentation.matrixCoeff_apply]
        simp only [smul_apply, smul_eq_mul, ContRepresentation.matrixCoeff_apply]
        calc ∫ z : G, k z * ((Real.sqrt (models i).dim : ℂ) *
                ⟪(models i).rep (z⁻¹ * x) ((models i).basis j), (models i).basis l⟫_ℂ) ∂haarProb G
            = ∫ z : G, (Real.sqrt (models i).dim : ℂ) *
                ⟪(models i).rep x ((models i).basis j),
                  k z • (models i).rep z ((models i).basis l)⟫_ℂ ∂haarProb G := by
              refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
              dsimp only
              have hunit : ⟪(models i).rep (z⁻¹ * x) ((models i).basis j), (models i).basis l⟫_ℂ =
                  ⟪(models i).rep x ((models i).basis j),
                    (models i).rep z ((models i).basis l)⟫_ℂ := by
                rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                  (models i).isUnitary.inner_map_left z⁻¹ ((models i).rep x ((models i).basis j))
                    ((models i).basis l), inv_inv]
              rw [hunit, inner_smul_right]; ring
          _ = (Real.sqrt (models i).dim : ℂ) *
                ⟪(models i).rep x ((models i).basis j), w'⟫_ℂ := by
              rw [integral_const_mul]
              congr 1
              have hcomm := (innerSL ℂ ((models i).rep x ((models i).basis j))).integral_comp_comm
                hint_w'
              simpa only [innerSL_apply_apply] using hcomm
      change Φ (convolutionCLM k (peterWeylFamily models ⟨i, (j, l)⟩)) = 0
      rw [hconv_eq, map_smul, hK i ((models i).basis j) w', smul_zero]
    have hdense : Dense (Submodule.span ℂ (Set.range (peterWeylFamily models)) :
        Set (Lp ℂ 2 (haarProb G))) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (Submodule.topologicalClosure_eq_top_iff.mpr h.orthogonal_span_peterWeylFamily_eq_bot)
    exact closure_minimal hker (isClosed_singleton.preimage Ψ.continuous) (hdense g)
  have hΦ_all : ∀ w : C(G, ℂ), ∫ x, f x * w x ∂haarProb G = 0 := fun w ↦ by
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    rw [zero_add]
    obtain ⟨k, -, hk⟩ := exists_isMollifier_norm_convolutionCLM_toLp_sub_le ℂ w
      (div_pos hε (by positivity : (0 : ℝ) < ‖Φ‖ + 1)) Filter.univ_mem
    have hdiff : Φ w = Φ (w - convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) ℂ w)) := by
      rw [map_sub, hΦ_conv, sub_zero]
    change ‖Φ w‖ ≤ ε
    rw [hdiff]
    calc ‖Φ (w - convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) ℂ w))‖
        ≤ ‖Φ‖ * ‖w - convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) ℂ w)‖ := Φ.le_opNorm _
      _ ≤ (‖Φ‖ + 1) * (ε / (‖Φ‖ + 1)) := by
          rw [norm_sub_rev]
          exact mul_le_mul (by linarith) hk (norm_nonneg _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs ↦ ?_
  let εSeq : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε0 : ∀ n : ℕ, εSeq n ≠ 0 := fun n ↦ ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  choose V hsV hVo _ hVdiff using fun n : ℕ ↦
    hs.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top (haarProb G) s) (hε0 n)
  choose φ hφ0 hφ1 hφIcc using fun n : ℕ ↦
    exists_continuous_zero_one_of_isClosed (X := G) (hVo n).isClosed_compl hs
      (Set.disjoint_compl_left_iff_subset.mpr (hsV n))
  have hnorm_le : ∀ n : ℕ, ‖∫ x in s, f x ∂haarProb G‖ ≤
      ∫ x in V n \ s, ‖f x‖ ∂haarProb G := fun n ↦ by
    let φC : C(G, ℂ) := ⟨fun x ↦ (φ n x : ℂ), Complex.continuous_ofReal.comp (φ n).continuous⟩
    have h0 := hΦ_all φC
    have hsplit : ∫ x, f x * φC x ∂haarProb G =
        (∫ x in s, f x ∂haarProb G) + ∫ x in V n \ s, f x * φC x ∂haarProb G := by
      have hind : (fun x ↦ f x * φC x) =
          fun x ↦ s.indicator f x + (V n \ s).indicator (fun x ↦ f x * φC x) x := by
        ext x; by_cases hxs : x ∈ s
        · simp [hxs, φC, hφ1 n hxs]
        · by_cases hxV : x ∈ V n
          · simp [hxs, hxV]
          · simp [hxs, hxV, φC, hφ0 n hxV]
      have hsum_eq : ∫ x, f x * φC x ∂haarProb G =
          (∫ x, s.indicator f x ∂haarProb G) +
            ∫ x, (V n \ s).indicator (fun x ↦ f x * φC x) x ∂haarProb G := by
        conv_lhs => rw [hind]
        exact integral_add (hf.indicator hs.measurableSet)
          ((hint_cont φC).indicator ((hVo n).measurableSet.diff hs.measurableSet))
      rw [hsum_eq, integral_indicator hs.measurableSet,
        integral_indicator ((hVo n).measurableSet.diff hs.measurableSet)]
    have heq : ∫ x in s, f x ∂haarProb G = -∫ x in V n \ s, f x * φC x ∂haarProb G := by
      rw [hsplit] at h0; exact eq_neg_of_add_eq_zero_left h0
    rw [heq, norm_neg]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm.integrableOn
      (Eventually.of_forall fun x ↦ ?_))
    dsimp only [φC, ContinuousMap.coe_mk]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφIcc n x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hφIcc n x).2
  have hε_tend : Tendsto εSeq atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hμ0 : Tendsto (haarProb G ∘ fun n : ℕ ↦ V n \ s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend
      (fun _ ↦ bot_le) fun n ↦ (hVdiff n).le
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto (hf.norm.tendsto_setIntegral_nhds_zero hμ0)
    (Eventually.of_forall hnorm_le)) (norm_nonneg _))

/-- `Lᵖ` Fourier uniqueness on compact groups (`1 ≤ p ≤ ∞`): if `f : Lp ℂ p (haarProb G)` has
vanishing operator-valued Fourier coefficients over an irreducible skeleton, then `f = 0`. -/
theorem eq_zero_of_fourierOp_eq_zero_lp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : Lp ℂ p (haarProb G)}
    (hfour : ∀ i : ι, (models i).fourierOp f = 0) : f = 0 := by
  rw [Lp.ext_iff]
  exact (ae_eq_zero_of_fourierOp_eq_zero h ((Lp.memLp f).integrable (Fact.out : 1 ≤ p))
    hfour).trans (Lp.coeFn_zero ℂ p (haarProb G)).symm

end CompactFourierSynthesis

end TauCeti
