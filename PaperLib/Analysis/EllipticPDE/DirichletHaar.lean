module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.Sobolev.Trace.HalfSpace
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Coordinate Splitting, Linear-Isometry Transport, and Haar Scaling for `W^{2,p}`

This module provides linear-isometric and Haar-measure infrastructure for the global strong
`W^{2,p}` Dirichlet problem on bounded `C^{1,1}` domains:

* `TauCeti.PDE.DirichletW2p.splitFirstEquiv`: linear isometry equivalence identifying
  `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))`
  and mapping `upperHalfSpace hn` onto `TauCeti.normalHalfSpace 0`.
* `TauCeti.PDE.DirichletW2p.wkp2CompLinearIsometry`: transport of `W^{2,p}` functions, weak
  gradients, weak Hessians, norms, and `W^{1,p}_0` zero boundary values across linear isometries.
* `TauCeti.PDE.DirichletW2p.wkp2ToHaar` and `TauCeti.PDE.DirichletW2p.wkp2FromHaar`: reduction of
  `W^{2,p}(Ω, μ)` for any additive Haar measure `μ` to Lebesgue measure `volume`, with exact norm
  scaling `c^(1/p)` and preservation of `W^{1,p}_0` and `strongNonDivergenceOp`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE.DirichletW2p

/-! ### Splitting off the first Euclidean coordinate -/

section SplitFirst

/-- Forward linear map sending `x ∈ ℝⁿ` (`n ≥ 1`) to `(x₀, (x₁, ..., x_{n-1}))` in
`WithLp 2 (ℝ × ℝ^{n-1})`. -/
private def splitFirstLinear {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) where
  toFun x :=
    WithLp.toLp 2 (x ⟨0, hn⟩, WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.val + 1, by omega⟩)
  map_add' x y := WithLp.ofLp_injective 2 (Prod.ext rfl (by ext i; rfl))
  map_smul' c x := WithLp.ofLp_injective 2 (Prod.ext rfl (by ext i; rfl))

/-- Inverse linear map sending `(t, y) ∈ WithLp 2 (ℝ × ℝ^{n-1})` back to `ℝⁿ`. -/
private def splitFirstInvLinear {n : ℕ} (hn : 0 < n) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p :=
    WithLp.toLp 2 fun k : Fin n ↦
      if h : k.val = 0 then (WithLp.ofLp p).1 else (WithLp.ofLp p).2 ⟨k.val - 1, by omega⟩
  map_add' p q := by
    ext k
    by_cases h : k.val = 0 <;> simp [h]
  map_smul' c p := by
    ext k
    by_cases h : k.val = 0 <;> simp [h]

/-- Linear isometry equivalence `EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ^{n-1})`
splitting off the `0`-th coordinate. -/
def splitFirstEquiv {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) where
  toLinearEquiv := LinearEquiv.ofLinearMap (splitFirstLinear hn) (splitFirstInvLinear hn)
    (by
      ext p
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp [splitFirstLinear, splitFirstInvLinear]
      · ext i
        simp [splitFirstLinear, splitFirstInvLinear])
    (by
      ext x k
      by_cases hk : k.val = 0
      · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk
        subst hkeq
        simp [splitFirstLinear, splitFirstInvLinear]
      · have hkeq : (⟨k.val - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        simp [splitFirstLinear, splitFirstInvLinear, hk, hkeq])
  norm_map' x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hsq : ‖splitFirstLinear hn x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]
      simp only [splitFirstLinear, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
      rfl
    change ‖splitFirstLinear hn x‖ = ‖x‖
    nlinarith [norm_nonneg (splitFirstLinear hn x), norm_nonneg x]

@[simp]
theorem splitFirstEquiv_fst {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    (splitFirstEquiv hn x).fst = x ⟨0, hn⟩ := by
  change (WithLp.ofLp (splitFirstLinear hn x)).1 = x ⟨0, hn⟩
  rfl

@[simp]
theorem splitFirstEquiv_symm_zero {n : ℕ} (hn : 0 < n)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :
    (splitFirstEquiv hn).symm p ⟨0, hn⟩ = (WithLp.ofLp p).1 := by
  change (splitFirstInvLinear hn p) ⟨0, hn⟩ = (WithLp.ofLp p).1
  simp [splitFirstInvLinear]

/-- The open upper half-space `{x ∈ ℝⁿ | 0 < x₀}` in Euclidean coordinates. -/
def upperHalfSpace {n : ℕ} (hn : 0 < n) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{x : EuclideanSpace ℝ (Fin n) | 0 < x ⟨0, hn⟩},
    isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous⟩

theorem mem_upperHalfSpace {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ↔ 0 < x ⟨0, hn⟩ :=
  Iff.rfl

theorem splitFirstEquiv_mem_normalHalfSpace {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    splitFirstEquiv hn x ∈
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0 :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) ↔
      x ∈ (upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [SetLike.mem_coe, mem_normalHalfSpace, splitFirstEquiv_fst, mem_upperHalfSpace]

theorem preimage_normalHalfSpace_splitFirstEquiv {n : ℕ} (hn : 0 < n) :
    (upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) =
      splitFirstEquiv hn ⁻¹'
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (n - 1))) 0 :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) := by
  ext x
  exact (splitFirstEquiv_mem_normalHalfSpace hn x).symm

end SplitFirst

/-! ### Transporting `W^{2,p}` across linear isometries -/

section LinearIsometryTransport

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {V : Opens F}

private lemma measurePreserving_restrict_lie (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V) :
    MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set F)) :=
  hUV ▸ e.measurePreserving.restrict_preimage V.isOpen.measurableSet

/-- Conjugating a linear endomorphism of `F` by a linear isometry `e : E ≃ₗᵢ[ℝ] F` as a linear
isometry equivalence on operator spaces. -/
private def conjEndCLM (e : E ≃ₗᵢ[ℝ] F) : (F →L[ℝ] F) ≃ₗᵢ[ℝ] (E →L[ℝ] E) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun A ↦ (e.symm : F →L[ℝ] E).comp (A.comp (e : E →L[ℝ] F))
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
    { toFun := fun B ↦ (e : E →L[ℝ] F).comp (B.comp (e.symm : F →L[ℝ] E))
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
    (by ext B x; simp)
    (by ext A x; simp)
  norm_map' A := by
    change ‖(e.symm : F →L[ℝ] E).comp (A.comp (e : E →L[ℝ] F))‖ = ‖A‖
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
      change ‖e.symm (A (e x))‖ ≤ ‖A‖ * ‖x‖
      rw [e.symm.norm_map]
      exact (A.le_opNorm (e x)).trans_eq (by rw [e.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := ((e.symm : F →L[ℝ] E).comp (A.comp (e : E →L[ℝ] F))).le_opNorm (e.symm y)
      change ‖e.symm (A (e (e.symm y)))‖ ≤ _ * ‖e.symm y‖ at h
      simpa [e.symm.norm_map, e.apply_symm_apply] using h

/-- Pullback of a `W^{2,p}(V)` function along a linear isometry `e : E ≃ₗᵢ[ℝ] F` with
`U = e ⁻¹' V`, producing an element of `W^{2,p}(U)` with identical norm. -/
def wkp2CompLinearIsometry (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) : Wkp (volume : Measure E) U p 2 :=
  let w₁ : Wkp (volume : Measure E) U p 1 :=
    W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV (Wkp.firstOrder 1 u)
  let hmp := measurePreserving_restrict_lie e hUV
  let D : Lp (E →L[ℝ] E) p (volume.restrict (U : Set E)) :=
    (conjEndCLM e).toContinuousLinearMap.compLp
      (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient 1 u))
  have hD_ae : (D : E → E →L[ℝ] E) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ (e.symm : F →L[ℝ] E) ∘L (Wkp.iteratedGradient 1 u (e x)) ∘L (e : E →L[ℝ] F) := by
    filter_upwards [(conjEndCLM e).toContinuousLinearMap.coeFn_compLp _,
      Lp.coeFn_compMeasurePreserving (Wkp.iteratedGradient 1 u) hmp] with x h1 h2
    rw [h1, h2]
    rfl
  have hweak : HasWeakFDerivOn (volume : Measure E) U (Wkp.iteratedGradient 0 w₁) D := by
    have hcomp := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).comp_continuousLinearEquiv
      e.toContinuousLinearEquiv e.measurePreserving (hUV ▸ mapsTo_preimage e V)
    have hclm := hcomp.clm_comp (e.symm : F →L[ℝ] E)
    refine (hclm.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV
          (Wkp.firstOrder 1 u)] with x hx
      have h0 : Wkp.iteratedGradient 0 w₁ = W1p.gradient w₁ := Wkp.iteratedGradient_zero w₁
      change e.symm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (e x)) =
        Wkp.iteratedGradient 0 w₁ x
      rw [h0, hx, Wkp.gradient_firstOrder_one]
      rfl
    · filter_upwards [hD_ae] with x hx
      rw [hx]
      ext v
      simp [ContinuousLinearMap.comp_apply]
  Wkp.mk 0 w₁ D hweak

private lemma wkp2CompLinearIsometry_lowerOrder (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    Wkp.lowerOrder 1 (wkp2CompLinearIsometry e hUV u) =
      W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV (Wkp.firstOrder 1 u) :=
  Wkp.lowerOrder_mk 0 _ _ _

private lemma wkp2CompLinearIsometry_iteratedGradient (e : E ≃ₗᵢ[ℝ] F)
    (hUV : (U : Set E) = e ⁻¹' V) (u : Wkp (volume : Measure F) V p 2) :
    Wkp.iteratedGradient 1 (wkp2CompLinearIsometry e hUV u) =
      (conjEndCLM e).toContinuousLinearMap.compLp
        (Lp.compMeasurePreserving e (measurePreserving_restrict_lie e hUV)
          (Wkp.iteratedGradient 1 u)) :=
  Wkp.iteratedGradient_mk 0 _ _ _

theorem wkp2CompLinearIsometry_value_ae (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    (Wkp.value 2 (wkp2CompLinearIsometry e hUV u) : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ Wkp.value 2 u (e x) := by
  have hval : Wkp.value 2 (wkp2CompLinearIsometry e hUV u) =
      W1p.value
        (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV (Wkp.firstOrder 1 u)) := by
    rw [Wkp.value_succ, wkp2CompLinearIsometry_lowerOrder]
    exact Wkp.value_one _
  rw [hval]
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV
    (Wkp.firstOrder 1 u)] with x hx
  rw [hx, Wkp.value_firstOrder]
  rfl

theorem wkp2CompLinearIsometry_gradient_ae (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp2CompLinearIsometry e hUV u)) : E → E)
      =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ e.symm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (e x)) := by
  have hgrad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp2CompLinearIsometry e hUV u)) =
      W1p.gradient
        (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV (Wkp.firstOrder 1 u)) := by
    rw [wkp2CompLinearIsometry_lowerOrder]
    exact Wkp.iteratedGradient_zero _
  rw [hgrad]
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV
    (Wkp.firstOrder 1 u)] with x hx
  rw [hx, Wkp.gradient_firstOrder_one]
  rfl

theorem wkp2CompLinearIsometry_hessian_ae (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    (Wkp.iteratedGradient 1 (wkp2CompLinearIsometry e hUV u) : E → E →L[ℝ] E)
      =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ (e.symm : F →L[ℝ] E) ∘L (Wkp.iteratedGradient 1 u (e x)) ∘L (e : E →L[ℝ] F) := by
  rw [wkp2CompLinearIsometry_iteratedGradient]
  filter_upwards [(conjEndCLM e).toContinuousLinearMap.coeFn_compLp _,
    Lp.coeFn_compMeasurePreserving (Wkp.iteratedGradient 1 u)
      (measurePreserving_restrict_lie e hUV)] with x h1 h2
  rw [h1, h2]
  rfl

theorem wkp2CompLinearIsometry_firstOrder_mem_w1p0_iff (e : E ≃ₗᵢ[ℝ] F)
    (hUV : (U : Set E) = e ⁻¹' V) (u : Wkp (volume : Measure F) V p 2) :
    Wkp.firstOrder 1 (wkp2CompLinearIsometry e hUV u) ∈ w1p0Submodule volume U p ↔
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume V p := by
  rw [Wkp.firstOrder_one, wkp2CompLinearIsometry_lowerOrder]
  exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff e.toAffineIsometryEquiv hUV

private lemma wkp2CompLinearIsometry_norm_le (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    ‖wkp2CompLinearIsometry e hUV u‖ ≤ ‖u‖ := by
  have hsq1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0
    (wkp2CompLinearIsometry e hUV u)
  have hsq2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u
  have hlo : ‖Wkp.lowerOrder 1 (wkp2CompLinearIsometry e hUV u)‖ ≤ ‖Wkp.lowerOrder 1 u‖ := by
    rw [wkp2CompLinearIsometry_lowerOrder, ← Wkp.firstOrder_one u]
    exact W1p.norm_compAffineIsometryEquivL_le e.toAffineIsometryEquiv hUV (Wkp.firstOrder 1 u)
  have hhe : ‖Wkp.iteratedGradient 1 (wkp2CompLinearIsometry e hUV u)‖ ≤
      ‖Wkp.iteratedGradient 1 u‖ := by
    rw [wkp2CompLinearIsometry_iteratedGradient]
    have hmp := measurePreserving_restrict_lie e hUV
    calc ‖(conjEndCLM e).toContinuousLinearMap.compLp
            (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient 1 u))‖
        ≤ ‖(conjEndCLM e).toContinuousLinearMap‖ *
            ‖Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient 1 u)‖ :=
          ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ 1 * ‖Wkp.iteratedGradient 1 u‖ := by
          gcongr
          · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
              simp
          · exact (Lp.norm_compMeasurePreserving (Wkp.iteratedGradient 1 u) hmp).le
      _ = ‖Wkp.iteratedGradient 1 u‖ := one_mul _
  nlinarith [norm_nonneg (wkp2CompLinearIsometry e hUV u), norm_nonneg u,
    norm_nonneg (Wkp.lowerOrder 1 (wkp2CompLinearIsometry e hUV u)),
    norm_nonneg (Wkp.lowerOrder 1 u),
    norm_nonneg (Wkp.iteratedGradient 1 (wkp2CompLinearIsometry e hUV u)),
    norm_nonneg (Wkp.iteratedGradient 1 u)]

@[simp]
theorem wkp2CompLinearIsometry_symm_apply (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (hVU : (V : Set F) = e.symm ⁻¹' U) (u : Wkp (volume : Measure F) V p 2) :
    wkp2CompLinearIsometry e.symm hVU (wkp2CompLinearIsometry e hUV u) = u := by
  refine Wkp.ext 2 (Lp.ext ?_)
  have hmpV := measurePreserving_restrict_lie e.symm hVU
  filter_upwards [wkp2CompLinearIsometry_value_ae e.symm hVU (wkp2CompLinearIsometry e hUV u),
    hmpV.quasiMeasurePreserving.ae (wkp2CompLinearIsometry_value_ae e hUV u)] with y h1 h2
  rw [h1, h2, LinearIsometryEquiv.apply_symm_apply]

theorem wkp2CompLinearIsometry_norm (e : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = e ⁻¹' V)
    (u : Wkp (volume : Measure F) V p 2) :
    ‖wkp2CompLinearIsometry e hUV u‖ = ‖u‖ := by
  have hVU : (V : Set F) = e.symm ⁻¹' U := by
    ext y; simp [hUV]
  refine le_antisymm (wkp2CompLinearIsometry_norm_le e hUV u) ?_
  calc ‖u‖ = ‖wkp2CompLinearIsometry e.symm hVU (wkp2CompLinearIsometry e hUV u)‖ := by
        rw [wkp2CompLinearIsometry_symm_apply]
    _ ≤ ‖wkp2CompLinearIsometry e hUV u‖ := wkp2CompLinearIsometry_norm_le e.symm hVU _

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- Transporting `traceCLM (A ∘L D²u)` along a linear isometry `e : E ≃ₗᵢ[ℝ] F`. -/
theorem traceCLM_conjEnd_ae (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (D : F →L[ℝ] F) :
    traceCLM ℝ E (((e.symm : F →L[ℝ] E) ∘L A ∘L (e : E →L[ℝ] F)) ∘L
      ((e.symm : F →L[ℝ] E) ∘L D ∘L (e : E →L[ℝ] F))) =
      traceCLM ℝ F (A ∘L D) := by
  have hmul : ((((e.symm : F →L[ℝ] E) ∘L A ∘L (e : E →L[ℝ] F)) ∘L
      ((e.symm : F →L[ℝ] E) ∘L D ∘L (e : E →L[ℝ] F))).toLinearMap) =
      e.symm.toLinearEquiv.conj (A ∘L D).toLinearMap := by
    ext x
    simp [LinearEquiv.conj_apply]
  rw [TauCeti.traceCLM_apply, TauCeti.traceCLM_apply, hmul]
  exact LinearMap.trace_conj' (A ∘L D).toLinearMap e.symm.toLinearEquiv

end LinearIsometryTransport

/-! ### Reduction from an arbitrary additive Haar measure `μ` to `volume` -/

section HaarScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Omega : Opens E}

/-- The positive real Haar scaling factor `c` with `μ = ENNReal.ofReal c • volume`. -/
def haarScale (mu : Measure E) [mu.IsAddHaarMeasure] : ℝ :=
  (Measure.addHaarScalarFactor mu volume : ℝ)

theorem haarScale_pos (mu : Measure E) [mu.IsAddHaarMeasure] : 0 < haarScale mu :=
  NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume)

theorem measure_eq_haarScale_smul (mu : Measure E) [mu.IsAddHaarMeasure] :
    mu = ENNReal.ofReal (haarScale mu) • (volume : Measure E) := by
  rw [haarScale, ENNReal.ofReal_coe_nnreal]
  exact Measure.isAddLeftInvariant_eq_smul mu volume

theorem restrict_eq_haarScale_smul (mu : Measure E) [mu.IsAddHaarMeasure] (s : Set E) :
    mu.restrict s = ENNReal.ofReal (haarScale mu) • (volume : Measure E).restrict s := by
  conv_lhs => rw [measure_eq_haarScale_smul mu]
  exact Measure.restrict_smul _ _ _

theorem ae_restrict_haar_iff (mu : Measure E) [mu.IsAddHaarMeasure] (s : Set E)
    {P : E → Prop} :
    (∀ᵐ x ∂mu.restrict s, P x) ↔ ∀ᵐ x ∂(volume : Measure E).restrict s, P x := by
  rw [restrict_eq_haarScale_smul mu s,
    Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 (haarScale_pos mu)).ne']

variable {p : ℝ≥0∞}

/-- Re-packaging an `Lp` element from `volume.restrict s` to `mu.restrict s`. -/
def lpToHaar {F : Type*} [NormedAddCommGroup F] (mu : Measure E) [mu.IsAddHaarMeasure]
    (s : Set E) (f : Lp F p ((volume : Measure E).restrict s)) : Lp F p (mu.restrict s) :=
  have hmem : MemLp f p (mu.restrict s) := by
    rw [restrict_eq_haarScale_smul mu s]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  hmem.toLp f

/-- Re-packaging an `Lp` element from `mu.restrict s` to `volume.restrict s`. -/
def lpFromHaar {F : Type*} [NormedAddCommGroup F] (mu : Measure E) [mu.IsAddHaarMeasure]
    (s : Set E) (f : Lp F p (mu.restrict s)) : Lp F p ((volume : Measure E).restrict s) :=
  have hmem : MemLp (f : E → F) p ((volume : Measure E).restrict s) := by
    have h : MemLp (f : E → F) p
        (ENNReal.ofReal (haarScale mu) • (volume : Measure E).restrict s) :=
      restrict_eq_haarScale_smul mu s ▸ Lp.memLp f
    have hc : (ENNReal.ofReal (haarScale mu))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (haarScale_pos mu)).ne'
    have hsmul := h.smul_measure hc
    rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (haarScale_pos mu)).ne'
      ENNReal.ofReal_ne_top, one_smul] at hsmul
  hmem.toLp f

theorem lpToHaar_ae {F : Type*} [NormedAddCommGroup F] (mu : Measure E) [mu.IsAddHaarMeasure]
    (s : Set E) (f : Lp F p ((volume : Measure E).restrict s)) :
    (lpToHaar mu s f : E → F) =ᵐ[mu.restrict s] f := by
  rw [lpToHaar]
  exact MemLp.coeFn_toLp _

theorem lpFromHaar_ae {F : Type*} [NormedAddCommGroup F] (mu : Measure E) [mu.IsAddHaarMeasure]
    (s : Set E) (f : Lp F p (mu.restrict s)) :
    (lpFromHaar mu s f : E → F) =ᵐ[(volume : Measure E).restrict s] f := by
  rw [lpFromHaar]
  exact MemLp.coeFn_toLp _

@[simp]
theorem lpFromHaar_lpToHaar {F : Type*} [NormedAddCommGroup F] (mu : Measure E)
    [mu.IsAddHaarMeasure] (s : Set E) (f : Lp F p ((volume : Measure E).restrict s)) :
    lpFromHaar mu s (lpToHaar mu s f) = f := by
  refine Lp.ext ?_
  exact Filter.EventuallyEq.trans (lpFromHaar_ae mu s (lpToHaar mu s f))
    ((ae_restrict_haar_iff mu s).1 (lpToHaar_ae mu s f))

@[simp]
theorem lpToHaar_lpFromHaar {F : Type*} [NormedAddCommGroup F] (mu : Measure E)
    [mu.IsAddHaarMeasure] (s : Set E) (f : Lp F p (mu.restrict s)) :
    lpToHaar mu s (lpFromHaar mu s f) = f := by
  refine Lp.ext ?_
  exact Filter.EventuallyEq.trans (lpToHaar_ae mu s (lpFromHaar mu s f))
    ((ae_restrict_haar_iff mu s).2 (lpFromHaar_ae mu s f))

theorem norm_lpToHaar {F : Type*} [NormedAddCommGroup F] (mu : Measure E) [mu.IsAddHaarMeasure]
    (s : Set E) (f : Lp F p ((volume : Measure E).restrict s)) :
    ‖lpToHaar mu s f‖ = (haarScale mu) ^ (1 / p).toReal * ‖f‖ := by
  have hc := haarScale_pos mu
  rw [Lp.norm_def, Lp.norm_def, lpToHaar, eLpNorm_congr_ae (MemLp.coeFn_toLp _),
    restrict_eq_haarScale_smul mu s, eLpNorm_smul_measure_of_ne_zero
      (ENNReal.ofReal_pos.2 hc).ne', smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hc.le]

theorem norm_lpFromHaar {F : Type*} [NormedAddCommGroup F] (mu : Measure E) [mu.IsAddHaarMeasure]
    (s : Set E) (f : Lp F p (mu.restrict s)) :
    ‖lpFromHaar mu s f‖ = (haarScale mu)⁻¹ ^ (1 / p).toReal * ‖f‖ := by
  have h := norm_lpToHaar mu s (lpFromHaar mu s f)
  rw [lpToHaar_lpFromHaar] at h
  have hc := haarScale_pos mu
  have hpos : 0 < (haarScale mu) ^ (1 / p).toReal := Real.rpow_pos_of_pos hc _
  rw [Real.inv_rpow hc.le]
  exact mul_left_cancel₀ hpos.ne' (by rw [← h, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])

private lemma locallyIntegrableOn_haar_iff {F : Type*} [NormedAddCommGroup F]
    (mu : Measure E) [mu.IsAddHaarMeasure] {s : Set E} {f : E → F} :
    LocallyIntegrableOn f s mu ↔ LocallyIntegrableOn f s volume := by
  have hc := haarScale_pos mu
  have hne : ENNReal.ofReal (haarScale mu) ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have htop : ENNReal.ofReal (haarScale mu) ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro h x hx
    obtain ⟨t, ht, hti⟩ := h x hx
    refine ⟨t, ht, ?_⟩
    have hti' : Integrable f (ENNReal.ofReal (haarScale mu) • (volume : Measure E).restrict t) :=
      restrict_eq_haarScale_smul mu t ▸ hti
    exact (integrable_smul_measure hne htop).1 hti'
  · intro h x hx
    obtain ⟨t, ht, hti⟩ := h x hx
    refine ⟨t, ht, ?_⟩
    rw [IntegrableOn, restrict_eq_haarScale_smul mu t]
    exact (integrable_smul_measure hne htop).2 hti

theorem hasWeakFDerivOn_haar_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (mu : Measure E) [mu.IsAddHaarMeasure] {u : E → F}
    {Du : E → E →L[ℝ] F} :
    HasWeakFDerivOn mu Omega u Du ↔ HasWeakFDerivOn volume Omega u Du := by
  have hc := haarScale_pos mu
  have hsmul : mu = ENNReal.ofReal (haarScale mu) • (volume : Measure E) :=
    measure_eq_haarScale_smul mu
  have hreal : (ENNReal.ofReal (haarScale mu)).toReal ≠ 0 := by
    rw [ENNReal.toReal_ofReal hc.le]; exact hc.ne'
  rw [hasWeakFDerivOn_iff, hasWeakFDerivOn_iff]
  refine forall_congr' fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu := (locallyIntegrableOn_haar_iff mu).1 h.locallyIntegrableOn
    have hDu := (locallyIntegrableOn_haar_iff mu).1 h.locallyIntegrableOn_deriv
    refine (hasWeakLineDerivOn_iff hu hDu).2 fun φ hφ hφc hφs ↦ ?_
    have hφeq := ((hasWeakLineDerivOn_iff h.locallyIntegrableOn
      h.locallyIntegrableOn_deriv).1 h) φ hφ hφc hφs
    rw [hsmul, integral_smul_measure, integral_smul_measure] at hφeq
    exact smul_right_injective F hreal (by simpa [smul_neg] using hφeq)
  · have hu := (locallyIntegrableOn_haar_iff mu).2 h.locallyIntegrableOn
    have hDu := (locallyIntegrableOn_haar_iff mu).2 h.locallyIntegrableOn_deriv
    refine (hasWeakLineDerivOn_iff hu hDu).2 fun φ hφ hφc hφs ↦ ?_
    have hφeq := ((hasWeakLineDerivOn_iff h.locallyIntegrableOn
      h.locallyIntegrableOn_deriv).1 h) φ hφ hφc hφs
    rw [hsmul, integral_smul_measure, integral_smul_measure, hφeq, smul_neg]

variable [Fact (1 ≤ p)]

/-- Bijective transfer `W^{1,p}(Ω, volume) → W^{1,p}(Ω, μ)`. -/
def w1pToHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : W1p volume Omega p) :
    W1p mu Omega p :=
  W1p.mk (lpToHaar mu Omega (W1p.value u)) (lpToHaar mu Omega (W1p.gradient u)) <| by
    rw [hasWeakFDerivOn_haar_iff]
    have hv : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)]
        lpToHaar mu Omega (W1p.value u) :=
      Filter.EventuallyEq.symm ((ae_restrict_haar_iff mu Omega).1 (lpToHaar_ae mu Omega _))
    refine ((W1p.hasWeakFDerivOn u).congr_ae hv).congr_ae_deriv ?_
    filter_upwards [(ae_restrict_haar_iff mu Omega).1 (lpToHaar_ae mu Omega (W1p.gradient u))]
      with x hx
    rw [hx]

/-- Bijective transfer `W^{1,p}(Ω, μ) → W^{1,p}(Ω, volume)`. -/
def w1pFromHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : W1p mu Omega p) :
    W1p volume Omega p :=
  W1p.mk (lpFromHaar mu Omega (W1p.value u)) (lpFromHaar mu Omega (W1p.gradient u)) <| by
    have h := (hasWeakFDerivOn_haar_iff mu).1 (W1p.hasWeakFDerivOn u)
    refine (h.congr_ae (Filter.EventuallyEq.symm (lpFromHaar_ae mu Omega _))).congr_ae_deriv ?_
    filter_upwards [lpFromHaar_ae mu Omega (W1p.gradient u)] with x hx
    rw [hx]

@[simp]
theorem w1pFromHaar_w1pToHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : W1p volume Omega p) :
    w1pFromHaar mu (w1pToHaar mu u) = u := by
  refine W1p.ext_value ?_
  rw [w1pFromHaar, W1p.value_mk, w1pToHaar, W1p.value_mk, lpFromHaar_lpToHaar]

@[simp]
theorem w1pToHaar_w1pFromHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : W1p mu Omega p) :
    w1pToHaar mu (w1pFromHaar mu u) = u := by
  refine W1p.ext_value ?_
  rw [w1pToHaar, W1p.value_mk, w1pFromHaar, W1p.value_mk, lpToHaar_lpFromHaar]

theorem norm_w1pToHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : W1p volume Omega p) :
    ‖w1pToHaar mu u‖ = (haarScale mu) ^ (1 / p).toReal * ‖u‖ := by
  have hc := haarScale_pos mu
  rw [← Submodule.norm_coe, ← Submodule.norm_coe u, Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (w1pToHaar mu u : Sobolev1JetLp mu Omega p) p (mu.restrict Omega) =
      eLpNorm (u : Sobolev1JetLp volume Omega p) p (mu.restrict Omega) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (w1pToHaar mu u),
      (ae_restrict_haar_iff mu Omega).2 (W1p.coe_ae_eq_toLp_value_gradient u),
      lpToHaar_ae mu Omega (W1p.value u), lpToHaar_ae mu Omega (W1p.gradient u)] with x h1 h2 hv hg
    rw [h1, h2]
    change WithLp.toLp 2 (W1p.value (w1pToHaar mu u) x, W1p.gradient (w1pToHaar mu u) x) =
      WithLp.toLp 2 (W1p.value u x, W1p.gradient u x)
    rw [w1pToHaar, W1p.value_mk, W1p.gradient_mk, hv, hg]
  rw [h1, restrict_eq_haarScale_smul mu Omega,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 hc).ne', smul_eq_mul, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc.le]

theorem norm_w1pFromHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : W1p mu Omega p) :
    ‖w1pFromHaar mu u‖ = (haarScale mu)⁻¹ ^ (1 / p).toReal * ‖u‖ := by
  have h := norm_w1pToHaar mu (w1pFromHaar mu u)
  rw [w1pToHaar_w1pFromHaar] at h
  have hc := haarScale_pos mu
  have hpos : 0 < (haarScale mu) ^ (1 / p).toReal := Real.rpow_pos_of_pos hc _
  rw [Real.inv_rpow hc.le]
  exact mul_left_cancel₀ hpos.ne' (by rw [← h, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])

private def w1pToHaarL (mu : Measure E) [mu.IsAddHaarMeasure] :
    W1p volume Omega p →L[ℝ] W1p mu Omega p :=
  LinearMap.mkContinuous
    { toFun := w1pToHaar mu
      map_add' := fun u v ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [lpToHaar_ae mu Omega (W1p.value (u + v)),
          W1p.value_add_ae (w1pToHaar mu u) (w1pToHaar mu v),
          lpToHaar_ae mu Omega (W1p.value u), lpToHaar_ae mu Omega (W1p.value v),
          (ae_restrict_haar_iff mu Omega).2 (W1p.value_add_ae u v)] with x h1 h2 h3 h4 h5
        rw [w1pToHaar, W1p.value_mk, h1, h2, Pi.add_apply, h5, Pi.add_apply,
          w1pToHaar, w1pToHaar, W1p.value_mk, W1p.value_mk, h3, h4])
      map_smul' := fun c u ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [lpToHaar_ae mu Omega (W1p.value (c • u)),
          W1p.value_smul_ae c (w1pToHaar mu u),
          lpToHaar_ae mu Omega (W1p.value u),
          (ae_restrict_haar_iff mu Omega).2 (W1p.value_smul_ae c u)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, w1pToHaar, W1p.value_mk, h1, h2, Pi.smul_apply, h4, Pi.smul_apply,
          w1pToHaar, W1p.value_mk, h3]) }
    ((haarScale mu) ^ (1 / p).toReal)
    (fun u ↦ (norm_w1pToHaar mu u).le)

private def w1pFromHaarL (mu : Measure E) [mu.IsAddHaarMeasure] :
    W1p mu Omega p →L[ℝ] W1p volume Omega p :=
  LinearMap.mkContinuous
    { toFun := w1pFromHaar mu
      map_add' := fun u v ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [lpFromHaar_ae mu Omega (W1p.value (u + v)),
          W1p.value_add_ae (w1pFromHaar mu u) (w1pFromHaar mu v),
          lpFromHaar_ae mu Omega (W1p.value u), lpFromHaar_ae mu Omega (W1p.value v),
          (ae_restrict_haar_iff mu Omega).1 (W1p.value_add_ae u v)] with x h1 h2 h3 h4 h5
        rw [w1pFromHaar, W1p.value_mk, h1, h2, Pi.add_apply, h5, Pi.add_apply,
          w1pFromHaar, w1pFromHaar, W1p.value_mk, W1p.value_mk, h3, h4])
      map_smul' := fun c u ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [lpFromHaar_ae mu Omega (W1p.value (c • u)),
          W1p.value_smul_ae c (w1pFromHaar mu u),
          lpFromHaar_ae mu Omega (W1p.value u),
          (ae_restrict_haar_iff mu Omega).1 (W1p.value_smul_ae c u)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, w1pFromHaar, W1p.value_mk, h1, h2, Pi.smul_apply, h4, Pi.smul_apply,
          w1pFromHaar, W1p.value_mk, h3]) }
    ((haarScale mu)⁻¹ ^ (1 / p).toReal)
    (fun u ↦ (norm_w1pFromHaar mu u).le)

theorem w1pToHaar_mem_w1p0_iff (mu : Measure E) [mu.IsAddHaarMeasure] (u : W1p volume Omega p) :
    w1pToHaar mu u ∈ w1p0Submodule mu Omega p ↔ u ∈ w1p0Submodule volume Omega p := by
  constructor
  · intro hu
    have h := w1p0Submodule_subset_of_isClosed (p := p)
      ((w1p0Submodule volume Omega p).isClosed.preimage (w1pFromHaarL mu).continuous)
      (fun φ ↦ by
        change w1pFromHaar mu (W1p.ofTestFunctionₗ mu Omega p φ) ∈ w1p0Submodule volume Omega p
        have heq : w1pFromHaar mu (W1p.ofTestFunctionₗ mu Omega p φ) =
            W1p.ofTestFunctionₗ volume Omega p φ := by
          refine W1p.ext_value (Lp.ext ?_)
          rw [w1pFromHaar, W1p.value_mk]
          have h1 : (lpFromHaar mu Omega (W1p.value (W1p.ofTestFunctionₗ mu Omega p φ)) : E → ℝ)
              =ᵐ[volume.restrict (Omega : Set E)] W1p.value (W1p.ofTestFunctionₗ mu Omega p φ) :=
            lpFromHaar_ae mu Omega _
          have h2 : (W1p.value (W1p.ofTestFunctionₗ mu Omega p φ) : E → ℝ)
              =ᵐ[volume.restrict (Omega : Set E)] (φ : E → ℝ) :=
            (ae_restrict_haar_iff mu Omega).1 (W1p.value_ofTestFunctionₗ_ae φ)
          have h3 : (W1p.value (W1p.ofTestFunctionₗ volume Omega p φ) : E → ℝ)
              =ᵐ[volume.restrict (Omega : Set E)] (φ : E → ℝ) :=
            W1p.value_ofTestFunctionₗ_ae φ
          exact h1.trans (h2.trans h3.symm)
        rw [heq]
        exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ) hu
    simpa [w1pFromHaarL] using h
  · intro hu
    exact w1p0Submodule_subset_of_isClosed (p := p)
      ((w1p0Submodule mu Omega p).isClosed.preimage (w1pToHaarL mu).continuous)
      (fun φ ↦ by
        change w1pToHaar mu (W1p.ofTestFunctionₗ volume Omega p φ) ∈ w1p0Submodule mu Omega p
        have heq : w1pToHaar mu (W1p.ofTestFunctionₗ volume Omega p φ) =
            W1p.ofTestFunctionₗ mu Omega p φ := by
          refine W1p.ext_value (Lp.ext ?_)
          rw [w1pToHaar, W1p.value_mk]
          have h1 : (lpToHaar mu Omega (W1p.value (W1p.ofTestFunctionₗ volume Omega p φ)) : E → ℝ)
              =ᵐ[mu.restrict (Omega : Set E)] W1p.value (W1p.ofTestFunctionₗ volume Omega p φ) :=
            lpToHaar_ae mu Omega _
          have h2 : (W1p.value (W1p.ofTestFunctionₗ volume Omega p φ) : E → ℝ)
              =ᵐ[mu.restrict (Omega : Set E)] (φ : E → ℝ) :=
            (ae_restrict_haar_iff mu Omega).2 (W1p.value_ofTestFunctionₗ_ae φ)
          have h3 : (W1p.value (W1p.ofTestFunctionₗ mu Omega p φ) : E → ℝ)
              =ᵐ[mu.restrict (Omega : Set E)] (φ : E → ℝ) :=
            W1p.value_ofTestFunctionₗ_ae φ
          exact h1.trans (h2.trans h3.symm)
        rw [heq]
        exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ) hu

/-- Bijective transfer `W^{2,p}(Ω, volume) → W^{2,p}(Ω, μ)`. -/
def wkp2ToHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : Wkp volume Omega p 2) :
    Wkp mu Omega p 2 :=
  Wkp.mk 0 (w1pToHaar mu (Wkp.firstOrder 1 u) : Wkp mu Omega p 1)
    (lpToHaar mu Omega (Wkp.iteratedGradient 1 u)) <| by
      rw [hasWeakFDerivOn_haar_iff]
      have h := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
      have hg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E)
          =ᵐ[volume.restrict (Omega : Set E)]
          Wkp.iteratedGradient 0 (w1pToHaar mu (Wkp.firstOrder 1 u) : Wkp mu Omega p 1) := by
        have h0 : Wkp.iteratedGradient 0 (w1pToHaar mu (Wkp.firstOrder 1 u) : Wkp mu Omega p 1) =
            W1p.gradient (w1pToHaar mu (Wkp.firstOrder 1 u)) := Wkp.iteratedGradient_zero _
        rw [h0, w1pToHaar, W1p.gradient_mk, Wkp.gradient_firstOrder_one]
        exact Filter.EventuallyEq.symm ((ae_restrict_haar_iff mu Omega).1 (lpToHaar_ae mu Omega _))
      have hd : (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E)
          =ᵐ[volume.restrict (Omega : Set E)]
          lpToHaar mu Omega (Wkp.iteratedGradient 1 u) :=
        Filter.EventuallyEq.symm ((ae_restrict_haar_iff mu Omega).1 (lpToHaar_ae mu Omega _))
      exact (h.congr_ae hg).congr_ae_deriv hd

/-- Bijective transfer `W^{2,p}(Ω, μ) → W^{2,p}(Ω, volume)`. -/
def wkp2FromHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : Wkp mu Omega p 2) :
    Wkp volume Omega p 2 :=
  Wkp.mk 0 (w1pFromHaar mu (Wkp.firstOrder 1 u) : Wkp volume Omega p 1)
    (lpFromHaar mu Omega (Wkp.iteratedGradient 1 u)) <| by
      have h := (hasWeakFDerivOn_haar_iff mu).1 (Wkp.hasWeakFDerivOn_iteratedGradient 0 u)
      have hg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) : E → E)
          =ᵐ[volume.restrict (Omega : Set E)]
          Wkp.iteratedGradient 0 (w1pFromHaar mu (Wkp.firstOrder 1 u) : Wkp volume Omega p 1) := by
        have h0 : Wkp.iteratedGradient 0
              (w1pFromHaar mu (Wkp.firstOrder 1 u) : Wkp volume Omega p 1) =
            W1p.gradient (w1pFromHaar mu (Wkp.firstOrder 1 u)) := Wkp.iteratedGradient_zero _
        rw [h0, w1pFromHaar, W1p.gradient_mk, Wkp.gradient_firstOrder_one]
        exact Filter.EventuallyEq.symm (lpFromHaar_ae mu Omega _)
      have hd : (Wkp.iteratedGradient 1 u : E → E →L[ℝ] E)
          =ᵐ[volume.restrict (Omega : Set E)]
          lpFromHaar mu Omega (Wkp.iteratedGradient 1 u) :=
        Filter.EventuallyEq.symm (lpFromHaar_ae mu Omega _)
      exact (h.congr_ae hg).congr_ae_deriv hd

private lemma wkp2ToHaar_lowerOrder (mu : Measure E) [mu.IsAddHaarMeasure]
    (u : Wkp volume Omega p 2) :
    Wkp.lowerOrder 1 (wkp2ToHaar mu u) = w1pToHaar mu (Wkp.firstOrder 1 u) :=
  Wkp.lowerOrder_mk 0 _ _ _

private lemma wkp2ToHaar_iteratedGradient (mu : Measure E) [mu.IsAddHaarMeasure]
    (u : Wkp volume Omega p 2) :
    Wkp.iteratedGradient 1 (wkp2ToHaar mu u) = lpToHaar mu Omega (Wkp.iteratedGradient 1 u) :=
  Wkp.iteratedGradient_mk 0 _ _ _

private lemma wkp2FromHaar_lowerOrder (mu : Measure E) [mu.IsAddHaarMeasure]
    (u : Wkp mu Omega p 2) :
    Wkp.lowerOrder 1 (wkp2FromHaar mu u) = w1pFromHaar mu (Wkp.firstOrder 1 u) :=
  Wkp.lowerOrder_mk 0 _ _ _

@[simp]
theorem wkp2FromHaar_wkp2ToHaar (mu : Measure E) [mu.IsAddHaarMeasure]
    (u : Wkp volume Omega p 2) :
    wkp2FromHaar mu (wkp2ToHaar mu u) = u := by
  refine Wkp.ext_lowerOrder 1 ?_
  rw [wkp2FromHaar_lowerOrder, Wkp.firstOrder_one, wkp2ToHaar_lowerOrder,
    w1pFromHaar_w1pToHaar, Wkp.firstOrder_one]

@[simp]
theorem wkp2ToHaar_wkp2FromHaar (mu : Measure E) [mu.IsAddHaarMeasure]
    (u : Wkp mu Omega p 2) :
    wkp2ToHaar mu (wkp2FromHaar mu u) = u := by
  refine Wkp.ext_lowerOrder 1 ?_
  rw [wkp2ToHaar_lowerOrder, Wkp.firstOrder_one, wkp2FromHaar_lowerOrder,
    w1pToHaar_w1pFromHaar, Wkp.firstOrder_one]

theorem norm_wkp2ToHaar (mu : Measure E) [mu.IsAddHaarMeasure] (u : Wkp volume Omega p 2) :
    ‖wkp2ToHaar mu u‖ = (haarScale mu) ^ (1 / p).toReal * ‖u‖ := by
  have hsq1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0
    (wkp2ToHaar mu u)
  have hsq2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u
  have hlo : ‖Wkp.lowerOrder 1 (wkp2ToHaar mu u)‖ =
      (haarScale mu) ^ (1 / p).toReal * ‖Wkp.lowerOrder 1 u‖ := by
    rw [wkp2ToHaar_lowerOrder, ← Wkp.firstOrder_one u]
    exact norm_w1pToHaar mu (Wkp.firstOrder 1 u)
  have hhe : ‖Wkp.iteratedGradient 1 (wkp2ToHaar mu u)‖ =
      (haarScale mu) ^ (1 / p).toReal * ‖Wkp.iteratedGradient 1 u‖ := by
    rw [wkp2ToHaar_iteratedGradient, norm_lpToHaar]
  have hnonneg : 0 ≤ (haarScale mu) ^ (1 / p).toReal := Real.rpow_nonneg (haarScale_pos mu).le _
  have hsq : ‖wkp2ToHaar mu u‖ ^ 2 = ((haarScale mu) ^ (1 / p).toReal * ‖u‖) ^ 2 := by
    rw [hsq1, hlo, hhe, mul_pow, mul_pow, ← mul_add, ← hsq2, mul_pow]
  nlinarith [norm_nonneg (wkp2ToHaar mu u), mul_nonneg hnonneg (norm_nonneg u)]

theorem wkp2ToHaar_firstOrder_mem_w1p0_iff (mu : Measure E) [mu.IsAddHaarMeasure]
    (u : Wkp volume Omega p 2) :
    Wkp.firstOrder 1 (wkp2ToHaar mu u) ∈ w1p0Submodule mu Omega p ↔
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p := by
  rw [Wkp.firstOrder_one, wkp2ToHaar_lowerOrder]
  exact w1pToHaar_mem_w1p0_iff mu (Wkp.firstOrder 1 u)

theorem strongNonDivergenceOp_wkp2ToHaar_ae {n : ℕ}
    (mu : Measure (EuclideanSpace ℝ (Fin n))) [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : Wkp volume Omega p 2) :
    strongNonDivergenceOp a b c (wkp2ToHaar mu u) =ᵐ[mu.restrict Omega]
      strongNonDivergenceOp a b c u := by
  have hv : (Wkp.value 2 (wkp2ToHaar mu u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega]
      Wkp.value 2 u := by
    have hv1 : Wkp.value 2 (wkp2ToHaar mu u) = lpToHaar mu Omega (Wkp.value 2 u) := by
      rw [Wkp.value_succ, wkp2ToHaar_lowerOrder]
      exact (Wkp.value_one _).trans (by rw [w1pToHaar, W1p.value_mk, Wkp.value_firstOrder])
    rw [hv1]
    exact lpToHaar_ae mu Omega (Wkp.value 2 u)
  have hg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp2ToHaar mu u)) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[mu.restrict Omega]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    have hg1 : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (wkp2ToHaar mu u)) =
        lpToHaar mu Omega (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) := by
      rw [wkp2ToHaar_lowerOrder]
      exact (Wkp.iteratedGradient_zero _).trans
        (by rw [w1pToHaar, W1p.gradient_mk, Wkp.gradient_firstOrder_one])
    rw [hg1]
    exact lpToHaar_ae mu Omega _
  have hh : (Wkp.iteratedGradient 1 (wkp2ToHaar mu u) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      =ᵐ[mu.restrict Omega] Wkp.iteratedGradient 1 u := by
    rw [wkp2ToHaar_iteratedGradient]
    exact lpToHaar_ae mu Omega _
  filter_upwards [hv, hg, hh] with x hxv hxg hxh
  rw [strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, hxv, hxg, hxh]

end HaarScaling

end TauCeti.PDE.DirichletW2p
