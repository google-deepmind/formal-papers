module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.InnerProductSpace.Reproducing.Operations
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Reproducing Kernel Hilbert Space Sums, Multipliers, and Orthogonal Decompositions

Domain-agnostic operations on reproducing kernel Hilbert spaces (`RKHS`), extending Mathlib's
`RKHS.Add'.sumSpace` and `RKHS.PullbackSpace` (`PaperLib.Analysis.PositiveDefinite.Aronszajn`):

1. **Quotient-RKHS engine, bijection pullbacks, and orthogonal-complement decompositions**:
   general reproducing-kernel, variational-norm, and isometric-equivalence lemmas for quotient
   RKHSs `E ⧸ T.ker` induced by `T : E →L[𝕜] (X → V)`, pullback equivalence along
   bijections, finite-dimensional nuclear and Hilbert–Schmidt inclusion bounds, and orthogonal
   decompositions `H₂ ≃ₗᵢ[𝕜] WithLp 2 (H₁ × (J.range)ᗮ)` and
   `H₂ ≃ₗᵢ[𝕜] RKHS.Add'.sumSpace H₁ (J.range)ᗮ` for evaluation-preserving isometries
   `J : H₁ →ₗᵢ[𝕜] H₂`.
2. **Sums of reproducing kernel Hilbert spaces** (`RKHS.Add'`):
   function-space membership characterization, variational infimum norm formulas, continuous
   inclusions `sumLeftCLM` and `sumRightCLM` of norm at most `1`, finite-dimensional ideal
   membership, and the disjoint-intersection direct-sum theorem (`sumSpaceEquivProdL2`,
   isometry and orthogonal complementarity of ranges).
3. **Multiplier / weighted reproducing kernel Hilbert spaces** (`RKHS.MulSpace`):
   realization of `(x, y) ↦ α x * starRingEnd 𝕜 (α y) • kernel H x y`, membership iff,
   variational infimum norm, and isometric equivalence under pointwise injectivity.
4. **Nontrivial positive and negative witnesses** on `Fin 2`.

Tensor-product and spectral power RKHSs reside in the companion module
`PaperLib.Analysis.PositiveDefinite.KernelTensorPower`.

## Main declarations

* `RKHS.pullbackSpaceEquivOfEquiv`, `RKHS.orthogonalProdEquivOfIsometry`,
  `RKHS.disjoint_and_equiv_sumSpace_of_isometry`,
  `ContinuousLinearMap.nuclearENorm_lt_top_of_finiteDimensional`,
  `ContinuousLinearMap.mem_hilbertSchmidt_of_finiteDimensional`.
* `RKHS.Add'.exists_coe_eq_sumSpace_iff`, `RKHS.Add'.norm_sq_sumSpace_eq_sInf`,
  `RKHS.Add'.norm_sumSpace_eq_sInf`, `RKHS.Add'.sumLeftCLM`, `RKHS.Add'.sumRightCLM`,
  `RKHS.Add'.norm_sumLeftCLM_le`, `RKHS.Add'.norm_sumRightCLM_le`,
  `RKHS.Add'.generator_ker_eq_bot_of_disjoint`, `RKHS.Add'.norm_sumLeftCLM_of_disjoint`,
  `RKHS.Add'.norm_sumRightCLM_of_disjoint`, `RKHS.Add'.orthogonal_range_sumLeftCLM_of_disjoint`,
  `RKHS.Add'.sumSpaceEquivProdL2`.
* `RKHS.mulCLM`, `RKHS.mulKer`, `RKHS.MulSpace`, `RKHS.instRKHSMulSpace`,
  `RKHS.kernel_mulSpace`, `RKHS.mem_mulSpace_iff`, `RKHS.norm_mulSpace_eq_sInf`,
  `RKHS.mulSpaceEquivOfInjective`.
* `RKHS.sumSpace_finTwo_witnesses`, `RKHS.mulSpace_finTwo_witnesses`.

## References

* Marius-Constantin Dinu, Markus Holzleitner, Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, et
  al., *Addressing Parameter Choice Issues in Unsupervised Domain Adaptation by Aggregation*,
  arXiv:2305.01281 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace Submodule
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Generic Quotient-RKHS Toolkit, Bijection Pullbacks, and Ideal Helpers -/

namespace RKHS

section QuotientToolkit

variable {𝕜 X V E : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

private lemma quotient_norm_mk_eq_norm_starProjection {T : E →L[𝕜] (X → V)}
    {K : Submodule 𝕜 E} (hK : K = T.ker) [IsClosed (K : Set E)] (e : E) :
    ‖(Submodule.Quotient.mk e : E ⧸ K)‖ = ‖Kᗮ.starProjection e‖ := by
  let p := Kᗮ.starProjection e
  have hp_mem : p ∈ Kᗮ := Kᗮ.starProjection_apply_mem e
  have hmk : (Submodule.Quotient.mk e : E ⧸ K) = Submodule.Quotient.mk p := by
    rw [Submodule.Quotient.eq]
    have hmem := Kᗮ.sub_starProjection_mem_orthogonal e
    rwa [Submodule.orthogonal_orthogonal] at hmem
  rw [hmk, ← K.quotientEquivOrthogonal.norm_map, K.quotientEquivOrthogonal_mk p hp_mem]
  have : K = T.ker := hK
  rfl

/-- Variational norm formula for a quotient RKHS `E ⧸ T.ker`: `‖f‖` equals the infimum of
`‖e‖` over all preimages `e : E` satisfying `∀ x, f x = T e x`. -/
theorem quotient_norm_eq_sInf {T : E →L[𝕜] (X → V)}
    {K : Submodule 𝕜 E} (hK : K = T.ker) [IsClosed (K : Set E)]
    [RKHS 𝕜 (E ⧸ K) X V] (hcoe : ∀ e : E, ⇑(Submodule.Quotient.mk e : E ⧸ K) = T e)
    (f : E ⧸ K) :
    ‖f‖ = sInf {r : ℝ | ∃ e : E, (∀ x, f x = T e x) ∧ r = ‖e‖} := by
  obtain ⟨e₀, rfl⟩ := Submodule.Quotient.mk_surjective K f
  let p := Kᗮ.starProjection e₀
  have hp_eq : ∀ x, (Submodule.Quotient.mk e₀ : E ⧸ K) x = T p x := fun x ↦ by
    have hsub : e₀ - p ∈ K := by
      have hmem := Kᗮ.sub_starProjection_mem_orthogonal e₀
      rwa [Submodule.orthogonal_orthogonal] at hmem
    rw [hK, LinearMap.mem_ker] at hsub
    have hsub' : T (e₀ - p) = 0 := hsub
    have hTp : T e₀ - T p = 0 := by rw [← map_sub, hsub']
    have hx : T e₀ x - T p x = 0 := congrFun hTp x
    rw [hcoe e₀]
    exact sub_eq_zero.mp hx
  have hnorm_p : ‖(Submodule.Quotient.mk e₀ : E ⧸ K)‖ = ‖p‖ :=
    quotient_norm_mk_eq_norm_starProjection hK e₀
  refine le_antisymm (le_csInf ⟨‖p‖, p, hp_eq, rfl⟩ ?_)
    (csInf_le ⟨0, ?_⟩ ⟨p, hp_eq, hnorm_p⟩)
  · rintro _ ⟨e, he, rfl⟩
    have hsub : e - e₀ ∈ K := by
      rw [hK, LinearMap.mem_ker]
      ext x
      have h1 := he x
      rw [hcoe e₀] at h1
      simp [h1]
    have hproj : Kᗮ.starProjection e = Kᗮ.starProjection e₀ := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.starProjection_apply_eq_zero_iff Kᗮ).mpr (K.le_orthogonal_orthogonal hsub)
    rw [hnorm_p, show p = Kᗮ.starProjection e from hproj.symm]
    exact Kᗮ.norm_starProjection_apply_le e
  · rintro _ ⟨e, _, rfl⟩; exact norm_nonneg e

/-- Reproducing kernel vectors in a quotient RKHS `E ⧸ T.ker` are quotient classes of
`((ContinuousLinearMap.proj x ∘L T).adjoint v)`. -/
theorem quotient_kerFun_eq_mk [CompleteSpace V] {T : E →L[𝕜] (X → V)}
    {K : Submodule 𝕜 E} (hK : K = T.ker) [IsClosed (K : Set E)]
    [RKHS 𝕜 (E ⧸ K) X V] (hcoe : ∀ e : E, ⇑(Submodule.Quotient.mk e : E ⧸ K) = T e)
    (x : X) (v : V) :
    kerFun (E ⧸ K) x v =
      Submodule.Quotient.mk ((ContinuousLinearMap.proj x ∘L T).adjoint v) := by
  let w : E := (ContinuousLinearMap.proj x ∘L T).adjoint v
  have hw_orth : w ∈ Kᗮ := fun k hk ↦ by
    rw [hK, LinearMap.mem_ker] at hk
    have hk' : T k = 0 := hk
    dsimp [w]
    rw [ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.proj x ∘L T) k v,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hk', Pi.zero_apply,
      inner_zero_left]
  rw [← K.quotientEquivOrthogonal_symm_eq_mk w hw_orth, K.quotientEquivOrthogonal.eq_symm_apply,
    ext_iff_inner_right (𝕜 := 𝕜)]
  rintro ⟨e, he⟩
  rw [K.quotientEquivOrthogonal.inner_map_eq_flip, K.quotientEquivOrthogonal_symm_eq_mk,
    kerFun_inner, hcoe e]
  change ⟪v, (ContinuousLinearMap.proj x ∘L T) e⟫_𝕜 = ⟪w, e⟫_𝕜
  rw [← ContinuousLinearMap.adjoint_inner_left]

end QuotientToolkit

section QuotientBotEquiv

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
private def topLinearIsometryEquiv : (⊤ : Submodule 𝕜 E) ≃ₗᵢ[𝕜] E :=
  { toLinearEquiv := Submodule.topEquiv
    norm_map' := fun _ ↦ rfl }

/-- When `K = ⊥`, the quotient Hilbert space `E ⧸ K` is linearly isometrically equivalent to
`E`. -/
def quotientEquivOfKerEqBot {K : Submodule 𝕜 E}
    [IsClosed (K : Set E)] (hK : K = ⊥) : (E ⧸ K) ≃ₗᵢ[𝕜] E :=
  (K.quotientEquivOrthogonal).trans
    ((LinearIsometryEquiv.ofEq Kᗮ ⊤ (by rw [hK, Submodule.bot_orthogonal_eq_top])).trans
      (topLinearIsometryEquiv (𝕜 := 𝕜) (E := E)))

/-- `quotientEquivOfKerEqBot` maps `[e]` to `e`. -/
@[simp]
theorem quotientEquivOfKerEqBot_mk {K : Submodule 𝕜 E}
    [IsClosed (K : Set E)] (hK : K = ⊥) (e : E) :
    quotientEquivOfKerEqBot hK (Submodule.Quotient.mk e) = e := by
  have he : e ∈ Kᗮ := by rw [hK, Submodule.bot_orthogonal_eq_top]; trivial
  rw [quotientEquivOfKerEqBot, LinearIsometryEquiv.trans_apply, K.quotientEquivOrthogonal_mk e he]
  rfl

end QuotientBotEquiv

section PullbackBijection

variable {𝕜 X Y V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X V]

/-- When `e : Y ≃ X` is a bijection, `PullbackSpace H e` is linearly isometrically equivalent to
`H`, sending `[f]` to `f`. -/
def pullbackSpaceEquivOfEquiv (e : Y ≃ X) : PullbackSpace H e ≃ₗᵢ[𝕜] H := by
  have hbot : pullbackKer H e = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    refine RKHS.ext fun x ↦ ?_
    simpa using mem_pullbackKer_iff.mp hf (e.symm x)
  exact (pullbackKer H e).quotientEquivOrthogonal.trans
    ((LinearIsometryEquiv.ofEq (pullbackKer H e)ᗮ ⊤
      (by rw [hbot, Submodule.bot_orthogonal_eq_top])).trans
      { toLinearEquiv := Submodule.topEquiv
        norm_map' := fun _ ↦ rfl })

@[simp, grind =]
theorem pullbackSpaceEquivOfEquiv_mk (e : Y ≃ X) (f : H) :
    pullbackSpaceEquivOfEquiv (H := H) e (Submodule.Quotient.mk f) = f := by
  have hbot : pullbackKer H e = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    refine RKHS.ext fun x ↦ ?_
    simpa using mem_pullbackKer_iff.mp hg (e.symm x)
  have hf : f ∈ (pullbackKer H e)ᗮ := by rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial
  rw [pullbackSpaceEquivOfEquiv, LinearIsometryEquiv.trans_apply,
    (pullbackKer H e).quotientEquivOrthogonal_mk f hf]
  rfl

@[simp, grind =]
theorem pullbackSpaceEquivOfEquiv_symm_apply (e : Y ≃ X) (f : H) (y : Y) :
    (pullbackSpaceEquivOfEquiv (H := H) e).symm f y = f (e y) := by
  have hmk : (pullbackSpaceEquivOfEquiv (H := H) e).symm f = Submodule.Quotient.mk f :=
    (pullbackSpaceEquivOfEquiv (H := H) e).symm_apply_eq.mpr
      (pullbackSpaceEquivOfEquiv_mk e f).symm
  rw [hmk, pullbackSpace_mk_apply]

end PullbackBijection

section OrthogonalComplementDecomp

variable {𝕜 X V H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [RKHS 𝕜 H₁ X V] [RKHS 𝕜 H₂ X V]

/-- Given an evaluation-preserving linear isometry `J : H₁ →ₗᵢ[𝕜] H₂`, the range
`J.range` and its orthogonal complement `(J.range)ᗮ` decompose
`H₂ ≃ₗᵢ[𝕜] WithLp 2 (H₁ × (J.range)ᗮ)`. -/
def orthogonalProdEquivOfIsometry (J : H₁ →ₗᵢ[𝕜] H₂) :
    H₂ ≃ₗᵢ[𝕜] WithLp 2 (H₁ × (J.range)ᗮ) :=
  have : CompleteSpace J.range := J.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  J.range.orthogonalDecomposition.trans
    { toLinearEquiv :=
        (WithLp.linearEquiv 2 𝕜 (J.range × (J.range)ᗮ)).trans
          ((J.equivRange.symm.toLinearEquiv.prodCongr (LinearEquiv.refl 𝕜 (J.range)ᗮ)).trans
            (WithLp.linearEquiv 2 𝕜 (H₁ × (J.range)ᗮ)).symm)
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp }

@[simp]
theorem orthogonalProdEquivOfIsometry_symm_apply (J : H₁ →ₗᵢ[𝕜] H₂) (h₁ : H₁)
    (h₂ : (J.range)ᗮ) :
    (orthogonalProdEquivOfIsometry J).symm (WithLp.toLp 2 (h₁, h₂)) = J h₁ + h₂ := by
  have : CompleteSpace J.range := J.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  dsimp [orthogonalProdEquivOfIsometry]
  rw [Submodule.orthogonalDecomposition_symm_apply]
  rfl

/-- For an evaluation-preserving linear isometry `J : H₁ →ₗᵢ[𝕜] H₂`, `H₁` and
`(J.range)ᗮ` have trivial function intersection `{0}` and `H₂` is linearly isometrically
equivalent to `Add'.sumSpace H₁ (J.range)ᗮ` preserving pointwise evaluation. -/
theorem disjoint_and_equiv_sumSpace_of_isometry (J : H₁ →ₗᵢ[𝕜] H₂)
    (hJ : ∀ (f : H₁) (x : X), J f x = f x) :
    (∀ (f₁ : H₁) (f₂ : (J.range)ᗮ), (∀ x, f₁ x = f₂ x) → ∀ x, f₁ x = 0) ∧
      ∃ U : H₂ ≃ₗᵢ[𝕜] Add'.sumSpace H₁ (J.range)ᗮ,
        ∀ (f : H₂) (x : X), U f x = f x := by
  have : CompleteSpace J.range := J.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hdisj :
      ∀ (f₁ : H₁) (f₂ : (J.range)ᗮ), (∀ x, f₁ x = f₂ x) → ∀ x, f₁ x = 0 := by
    intro f₁ f₂ hEq x
    have hJeq : J f₁ = (f₂ : H₂) := RKHS.ext fun y ↦ (hJ f₁ y).trans (hEq y)
    have hmem : (f₂ : H₂) ∈ J.range := hJeq ▸ LinearMap.mem_range_self J.toLinearMap f₁
    have hz : (f₂ : H₂) = 0 := inner_self_eq_zero.mp (f₂.property _ hmem)
    rw [hEq x]
    change (f₂ : H₂) x = 0
    rw [hz, RKHS.coe_zero, Pi.zero_apply]
  let Q := Add'.sumSpace H₁ (J.range)ᗮ
  have hker : (Add'.generator H₁ (J.range)ᗮ).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro p hp
    rw [LinearMap.mem_ker, funext_iff] at hp
    simp only [Pi.zero_apply] at hp
    have h1 : ∀ x, p.fst x = (-p.snd) x := fun x ↦ by
      have hx : Add'.generator H₁ (J.range)ᗮ (WithLp.toLp 2 (p.fst, p.snd)) x = 0 := hp x
      rw [Add'.generator_apply] at hx
      rw [RKHS.coe_neg, Pi.neg_apply]
      exact eq_neg_iff_add_eq_zero.mpr hx
    have hf1 : p.fst = 0 := RKHS.ext fun x ↦ by
      rw [hdisj p.fst (-p.snd) h1 x, RKHS.coe_zero, Pi.zero_apply]
    have hf2 : p.snd = 0 := RKHS.ext fun x ↦ by
      have hx := h1 x
      rw [hf1, RKHS.coe_zero, Pi.zero_apply, RKHS.coe_neg, Pi.neg_apply, zero_eq_neg] at hx
      rw [hx, RKHS.coe_zero, Pi.zero_apply]
    rw [Submodule.mem_bot]
    exact congrArg (WithLp.toLp 2) (Prod.ext hf1 hf2)
  let eqv : Q ≃ₗᵢ[𝕜] WithLp 2 (H₁ × (J.range)ᗮ) := quotientEquivOfKerEqBot hker
  refine ⟨hdisj, (orthogonalProdEquivOfIsometry J).trans eqv.symm, fun f x ↦ ?_⟩
  have hf_eq : f = J (orthogonalProdEquivOfIsometry J f).fst +
      ((orthogonalProdEquivOfIsometry J f).snd : H₂) := by
    calc f = (orthogonalProdEquivOfIsometry J).symm (orthogonalProdEquivOfIsometry J f) :=
          ((orthogonalProdEquivOfIsometry J).symm_apply_apply f).symm
      _ = J (orthogonalProdEquivOfIsometry J f).fst +
          ((orthogonalProdEquivOfIsometry J f).snd : H₂) :=
          orthogonalProdEquivOfIsometry_symm_apply J _ _
  have hmk : eqv.symm (orthogonalProdEquivOfIsometry J f) =
      Submodule.Quotient.mk (p := (Add'.generator H₁ (J.range)ᗮ).ker)
        (orthogonalProdEquivOfIsometry J f) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (quotientEquivOfKerEqBot_mk hker _).symm
  rw [LinearIsometryEquiv.trans_apply, hmk]
  change (Add'.generator H₁ (J.range)ᗮ (WithLp.toLp 2
    ((orthogonalProdEquivOfIsometry J f).fst, (orthogonalProdEquivOfIsometry J f).snd))) x = f x
  rw [Add'.generator_apply]
  conv_rhs => rw [hf_eq]
  simp [hJ, coe_subtypeVal]

end OrthogonalComplementDecomp

end RKHS

namespace ContinuousLinearMap

section FiniteDimensionalIdeals

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every continuous linear map out of a finite-dimensional inner product space is nuclear
(has finite nuclear norm `nuclearENorm < ⊤`). -/
theorem nuclearENorm_lt_top_of_finiteDimensional (T : E →L[𝕜] F) : T.nuclearENorm < ⊤ := by
  have : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) :=
    (T : E →ₗ[𝕜] F).finiteDimensional_range
  have hrank : T.rank ≤ Module.finrank 𝕜 E := by
    calc T.rank = Module.rank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) := rfl
      _ = (Module.finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) : ℕ) :=
          (Module.finrank_eq_rank 𝕜 _).symm
      _ ≤ Module.finrank 𝕜 E := by
        exact_mod_cast LinearMap.finrank_range_le (T : E →ₗ[𝕜] F)
  rw [T.nuclearENorm_eq_kyFanGauge_of_rank_le hrank]
  exact ENNReal.coe_lt_top

/-- Every continuous linear map out of a finite-dimensional inner product space into a complete
Hilbert space belongs to the Hilbert–Schmidt operator ideal. -/
theorem mem_hilbertSchmidt_of_finiteDimensional [CompleteSpace E] [CompleteSpace F]
    (T : E →L[𝕜] F) :
    T ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).finiteSubmodule := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T b,
    T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b]
  exact ENNReal.ofReal_ne_top

end FiniteDimensionalIdeals

end ContinuousLinearMap

/-! ### 2. Sum of Two Reproducing Kernel Hilbert Spaces (`RKHS.Add'`) -/

namespace RKHS

namespace Add'

section SumAPI

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [RKHS 𝕜 H₁ X V] [RKHS 𝕜 H₂ X V]

/-- A function `g : X → V` belongs to `sumSpace H₁ H₂` if and only if
`g = ⇑h₁ + ⇑h₂` for some `h₁ : H₁` and `h₂ : H₂`. -/
theorem exists_coe_eq_sumSpace_iff {g : X → V} :
    (∃ f : sumSpace H₁ H₂, ⇑f = g) ↔
      ∃ (h₁ : H₁) (h₂ : H₂), g = ⇑h₁ + ⇑h₂ := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨h₁, h₂, hfg, _⟩ := exists_eq_add_and_norm_sq_eq_add H₁ H₂ f
    exact ⟨h₁, h₂, hfg⟩
  · rintro ⟨h₁, h₂, rfl⟩
    refine ⟨Submodule.Quotient.mk (WithLp.toLp 2 (h₁, h₂)), ?_⟩
    ext x
    rw [mk_eq, generator_apply]
    rfl

/-- **Variational squared-norm formula for RKHS sums**: `‖f‖²` equals the infimum of
`‖h₁‖² + ‖h₂‖²` over all decompositions `f = h₁ + h₂`. -/
theorem norm_sq_sumSpace_eq_sInf (f : sumSpace H₁ H₂) :
    ‖f‖ ^ 2 = sInf {r : ℝ |
      ∃ (h₁ : H₁) (h₂ : H₂), (∀ x, f x = h₁ x + h₂ x) ∧
        r = ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2} := by
  obtain ⟨f₁, f₂, hcoe, hsq⟩ := exists_eq_add_and_norm_sq_eq_add H₁ H₂ f
  have hmem : ‖f‖ ^ 2 ∈ {r : ℝ |
      ∃ (h₁ : H₁) (h₂ : H₂), (∀ x, f x = h₁ x + h₂ x) ∧
        r = ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2} :=
    ⟨f₁, f₂, fun x ↦ congrFun hcoe x, hsq⟩
  refine le_antisymm (le_csInf ⟨‖f‖ ^ 2, hmem⟩ ?_) (csInf_le ⟨0, ?_⟩ hmem)
  · rintro _ ⟨h₁, h₂, hfx, rfl⟩
    exact norm_sq_le H₁ H₂ f h₁ h₂ (funext hfx)
  · rintro _ ⟨h₁, h₂, _, rfl⟩; positivity

/-- **Variational norm formula for RKHS sums**: `‖f‖` equals the infimum of
`√(‖h₁‖² + ‖h₂‖²)` over all decompositions `f = h₁ + h₂`. -/
theorem norm_sumSpace_eq_sInf (f : sumSpace H₁ H₂) :
    ‖f‖ = sInf {r : ℝ | ∃ (h₁ : H₁) (h₂ : H₂), (∀ x, f x = h₁ x + h₂ x) ∧
      r = Real.sqrt (‖h₁‖ ^ 2 + ‖h₂‖ ^ 2)} := by
  obtain ⟨f₁, f₂, hcoe, hsq⟩ := exists_eq_add_and_norm_sq_eq_add H₁ H₂ f
  have hnorm : ‖f‖ = Real.sqrt (‖f₁‖ ^ 2 + ‖f₂‖ ^ 2) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg f)]
  have hmem : ‖f‖ ∈ {r : ℝ |
      ∃ (h₁ : H₁) (h₂ : H₂), (∀ x, f x = h₁ x + h₂ x) ∧
        r = Real.sqrt (‖h₁‖ ^ 2 + ‖h₂‖ ^ 2)} :=
    ⟨f₁, f₂, fun x ↦ congrFun hcoe x, hnorm⟩
  refine le_antisymm (le_csInf ⟨‖f‖, hmem⟩ ?_) (csInf_le ⟨0, ?_⟩ hmem)
  · rintro _ ⟨h₁, h₂, hfx, rfl⟩
    rw [← Real.sqrt_sq (norm_nonneg f)]
    exact Real.sqrt_le_sqrt (norm_sq_le H₁ H₂ f h₁ h₂ (funext hfx))
  · rintro _ ⟨h₁, h₂, _, rfl⟩; exact Real.sqrt_nonneg _

variable (H₁ H₂)

/-- Canonical continuous linear inclusion `H₁ →L[𝕜] sumSpace H₁ H₂`. -/
@[expose]
def sumLeftCLM : H₁ →L[𝕜] sumSpace H₁ H₂ :=
  ((generator H₁ H₂).ker.mkQL).comp
    ((WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl 𝕜 H₁ H₂))

/-- Canonical continuous linear inclusion `H₂ →L[𝕜] sumSpace H₁ H₂`. -/
@[expose]
def sumRightCLM : H₂ →L[𝕜] sumSpace H₁ H₂ :=
  ((generator H₁ H₂).ker.mkQL).comp
    ((WithLp.prodContinuousLinearEquiv 2 𝕜 H₁ H₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr 𝕜 H₁ H₂))

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Unfolding formula for `RKHS.Add'.sumLeftCLM`. -/
theorem sumLeftCLM_def (h₁ : H₁) :
    sumLeftCLM H₁ H₂ h₁ = Submodule.Quotient.mk (WithLp.toLp 2 (h₁, (0 : H₂))) := by
  simp [sumLeftCLM]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Unfolding formula for `RKHS.Add'.sumRightCLM`. -/
theorem sumRightCLM_def (h₂ : H₂) :
    sumRightCLM H₁ H₂ h₂ = Submodule.Quotient.mk (WithLp.toLp 2 ((0 : H₁), h₂)) := by
  simp [sumRightCLM]

variable {H₁ H₂}

/-- Applying `sumLeftCLM` preserves pointwise function values. -/
@[simp, grind =]
theorem sumLeftCLM_apply_fun (h₁ : H₁) (x : X) :
    sumLeftCLM H₁ H₂ h₁ x = h₁ x := by
  rw [sumLeftCLM_def, mk_eq, generator_apply]
  simp

/-- Applying `sumRightCLM` preserves pointwise function values. -/
@[simp, grind =]
theorem sumRightCLM_apply_fun (h₂ : H₂) (x : X) :
    sumRightCLM H₁ H₂ h₂ x = h₂ x := by
  rw [sumRightCLM_def, mk_eq, generator_apply]
  simp

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The inclusion `sumLeftCLM` is a contraction
(`‖sumLeftCLM H₁ H₂ h₁‖ ≤ ‖h₁‖`). -/
theorem norm_sumLeftCLM_apply_le (h₁ : H₁) :
    ‖sumLeftCLM H₁ H₂ h₁‖ ≤ ‖h₁‖ := by
  rw [sumLeftCLM_def]
  calc ‖(Submodule.Quotient.mk (WithLp.toLp 2 (h₁, (0 : H₂))) : sumSpace H₁ H₂)‖
      ≤ ‖WithLp.toLp 2 (h₁, (0 : H₂))‖ := Submodule.Quotient.norm_mk_le _ _
    _ = ‖h₁‖ := by simp

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The inclusion `sumRightCLM` is a contraction
(`‖sumRightCLM H₁ H₂ h₂‖ ≤ ‖h₂‖`). -/
theorem norm_sumRightCLM_apply_le (h₂ : H₂) :
    ‖sumRightCLM H₁ H₂ h₂‖ ≤ ‖h₂‖ := by
  rw [sumRightCLM_def]
  calc ‖(Submodule.Quotient.mk (WithLp.toLp 2 ((0 : H₁), h₂)) : sumSpace H₁ H₂)‖
      ≤ ‖WithLp.toLp 2 ((0 : H₁), h₂)‖ := Submodule.Quotient.norm_mk_le _ _
    _ = ‖h₂‖ := by simp

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Operator norm bound `‖sumLeftCLM H₁ H₂‖ ≤ 1`. -/
theorem norm_sumLeftCLM_le : ‖sumLeftCLM H₁ H₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h₁ ↦ by
    simpa only [one_mul] using norm_sumLeftCLM_apply_le h₁

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Operator norm bound `‖sumRightCLM H₁ H₂‖ ≤ 1`. -/
theorem norm_sumRightCLM_le : ‖sumRightCLM H₁ H₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h₂ ↦ by
    simpa only [one_mul] using norm_sumRightCLM_apply_le h₂

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Decomposition of a quotient class `[h₁, h₂]` into `sumLeftCLM h₁ + sumRightCLM h₂`. -/
theorem sumLeftCLM_add_sumRightCLM (h₁ : H₁) (h₂ : H₂) :
    (sumLeftCLM H₁ H₂ h₁ + sumRightCLM H₁ H₂ h₂) =
      Submodule.Quotient.mk (WithLp.toLp 2 (h₁, h₂)) := by
  rw [sumLeftCLM_def, sumRightCLM_def, ← Submodule.Quotient.mk_add]
  congr 1
  exact congrArg (WithLp.toLp 2) (by simp)

/-- When `H₁` is finite-dimensional, `sumLeftCLM H₁ H₂` is nuclear and Hilbert–Schmidt. -/
theorem sumLeftCLM_nuclear_and_hilbertSchmidt_of_finiteDimensional [FiniteDimensional 𝕜 H₁] :
    (sumLeftCLM H₁ H₂).nuclearENorm < ⊤ ∧
      sumLeftCLM H₁ H₂ ∈
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
          H₁ (sumSpace H₁ H₂)).finiteSubmodule :=
  ⟨ContinuousLinearMap.nuclearENorm_lt_top_of_finiteDimensional (sumLeftCLM H₁ H₂),
    ContinuousLinearMap.mem_hilbertSchmidt_of_finiteDimensional (sumLeftCLM H₁ H₂)⟩

section DisjointSum

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- If `H₁` and `H₂` intersect trivially as functions on `X`, then
`(generator H₁ H₂).ker = ⊥`. -/
theorem generator_ker_eq_bot_of_disjoint
    (hdisj : ∀ (h₁ : H₁) (h₂ : H₂), (∀ x, h₁ x = h₂ x) → ∀ x, h₁ x = 0) :
    (generator H₁ H₂).ker = ⊥ := by
  rw [eq_bot_iff]
  rintro p hp
  rw [LinearMap.mem_ker, funext_iff] at hp
  simp only [Pi.zero_apply] at hp
  have heq : ∀ x, p.fst x = (-p.snd) x := fun x ↦ by
    have hx : generator H₁ H₂ (WithLp.toLp 2 (p.fst, p.snd)) x = 0 := hp x
    rw [generator_apply] at hx
    rw [RKHS.coe_neg, Pi.neg_apply]
    exact eq_neg_iff_add_eq_zero.mpr hx
  have hf1 : p.fst = 0 := RKHS.ext fun x ↦ by
    rw [hdisj p.fst (-p.snd) heq x, RKHS.coe_zero, Pi.zero_apply]
  have hf2 : p.snd = 0 := RKHS.ext fun x ↦ by
    have hx := heq x
    rw [hf1, RKHS.coe_zero, Pi.zero_apply, RKHS.coe_neg, Pi.neg_apply, zero_eq_neg] at hx
    rw [hx, RKHS.coe_zero, Pi.zero_apply]
  rw [Submodule.mem_bot]
  exact congrArg (WithLp.toLp 2) (Prod.ext hf1 hf2)

/-- Under trivial intersection `{0}`, `sumLeftCLM` is an isometry. -/
theorem norm_sumLeftCLM_of_disjoint
    (hdisj : ∀ (h₁ : H₁) (h₂ : H₂), (∀ x, h₁ x = h₂ x) → ∀ x, h₁ x = 0)
    (h₁ : H₁) :
    ‖sumLeftCLM H₁ H₂ h₁‖ = ‖h₁‖ := by
  have hbot := generator_ker_eq_bot_of_disjoint hdisj
  have hmem : WithLp.toLp 2 (h₁, (0 : H₂)) ∈ (generator H₁ H₂).kerᗮ := by
    rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial
  rw [sumLeftCLM_def, ← (generator H₁ H₂).ker.quotientEquivOrthogonal.norm_map,
    (generator H₁ H₂).ker.quotientEquivOrthogonal_mk _ hmem]
  change ‖WithLp.toLp 2 (h₁, (0 : H₂))‖ = ‖h₁‖
  simp

/-- Under trivial intersection `{0}`, `sumRightCLM` is an isometry. -/
theorem norm_sumRightCLM_of_disjoint
    (hdisj : ∀ (h₁ : H₁) (h₂ : H₂), (∀ x, h₁ x = h₂ x) → ∀ x, h₁ x = 0)
    (h₂ : H₂) :
    ‖sumRightCLM H₁ H₂ h₂‖ = ‖h₂‖ := by
  have hbot := generator_ker_eq_bot_of_disjoint hdisj
  have hmem : WithLp.toLp 2 ((0 : H₁), h₂) ∈ (generator H₁ H₂).kerᗮ := by
    rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial
  rw [sumRightCLM_def, ← (generator H₁ H₂).ker.quotientEquivOrthogonal.norm_map,
    (generator H₁ H₂).ker.quotientEquivOrthogonal_mk _ hmem]
  change ‖WithLp.toLp 2 ((0 : H₁), h₂)‖ = ‖h₂‖
  simp

/-- Under trivial intersection `{0}`, the images of `sumLeftCLM` and `sumRightCLM` are
orthogonal in `sumSpace H₁ H₂`. -/
theorem inner_sumLeftCLM_sumRightCLM_of_disjoint
    (hdisj : ∀ (h₁ : H₁) (h₂ : H₂), (∀ x, h₁ x = h₂ x) → ∀ x, h₁ x = 0)
    (h₁ : H₁) (h₂ : H₂) :
    ⟪sumLeftCLM H₁ H₂ h₁, sumRightCLM H₁ H₂ h₂⟫_𝕜 = 0 := by
  have hbot := generator_ker_eq_bot_of_disjoint hdisj
  have hm₁ : WithLp.toLp 2 (h₁, (0 : H₂)) ∈ (generator H₁ H₂).kerᗮ := by
    rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial
  have hm₂ : WithLp.toLp 2 ((0 : H₁), h₂) ∈ (generator H₁ H₂).kerᗮ := by
    rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial
  rw [sumLeftCLM_def, sumRightCLM_def, Submodule.Quotient.inner_mk_mk _ _ _ hm₁ hm₂]
  simp [WithLp.prod_inner_apply]

/-- Under trivial intersection `{0}`, the range of `sumRightCLM` equals the orthogonal complement
of the range of `sumLeftCLM` in `sumSpace H₁ H₂`. -/
theorem orthogonal_range_sumLeftCLM_of_disjoint
    (hdisj : ∀ (h₁ : H₁) (h₂ : H₂), (∀ x, h₁ x = h₂ x) → ∀ x, h₁ x = 0) :
    (LinearMap.range (sumLeftCLM H₁ H₂ : H₁ →ₗ[𝕜] sumSpace H₁ H₂))ᗮ =
      LinearMap.range (sumRightCLM H₁ H₂ : H₂ →ₗ[𝕜] sumSpace H₁ H₂) := by
  ext f
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hf
    obtain ⟨h₁, h₂, hcoe, _⟩ := exists_eq_add_and_norm_sq_eq_add H₁ H₂ f
    have hf_eq : f = sumLeftCLM H₁ H₂ h₁ + sumRightCLM H₁ H₂ h₂ := by
      refine RKHS.ext fun x ↦ ?_
      rw [RKHS.coe_add, Pi.add_apply, sumLeftCLM_apply_fun, sumRightCLM_apply_fun]
      exact congrFun hcoe x
    have hperp : ⟪sumLeftCLM H₁ H₂ h₁, f⟫_𝕜 = 0 :=
      hf _ ⟨h₁, rfl⟩
    rw [hf_eq, inner_add_right, inner_sumLeftCLM_sumRightCLM_of_disjoint hdisj h₁ h₂, add_zero,
      inner_self_eq_zero] at hperp
    rw [hf_eq, hperp, zero_add]
    exact ⟨h₂, rfl⟩
  · rintro ⟨h₂, rfl⟩ _ ⟨h₁, rfl⟩
    exact inner_sumLeftCLM_sumRightCLM_of_disjoint hdisj h₁ h₂

/-- When `H₁` and `H₂` have trivial function intersection `{0}`, `sumSpace H₁ H₂` is
linearly isometrically equivalent to the Hilbert direct sum `WithLp 2 (H₁ × H₂)`. -/
def sumSpaceEquivProdL2
    (hdisj : ∀ (h₁ : H₁) (h₂ : H₂), (∀ x, h₁ x = h₂ x) → ∀ x, h₁ x = 0) :
    sumSpace H₁ H₂ ≃ₗᵢ[𝕜] WithLp 2 (H₁ × H₂) :=
  quotientEquivOfKerEqBot (generator_ker_eq_bot_of_disjoint hdisj)

@[simp]
theorem sumSpaceEquivProdL2_symm_apply
    (hdisj : ∀ (h₁ : H₁) (h₂ : H₂), (∀ x, h₁ x = h₂ x) → ∀ x, h₁ x = 0)
    (p : WithLp 2 (H₁ × H₂)) :
    (sumSpaceEquivProdL2 hdisj).symm p =
      sumLeftCLM H₁ H₂ p.fst + sumRightCLM H₁ H₂ p.snd := by
  rw [sumLeftCLM_add_sumRightCLM, LinearIsometryEquiv.symm_apply_eq]
  exact (quotientEquivOfKerEqBot_mk (generator_ker_eq_bot_of_disjoint hdisj) p).symm

end DisjointSum

end SumAPI

end Add'

/-! ### 3. Multiplier / Weighted Reproducing Kernel Hilbert Spaces (`RKHS.MulSpace`) -/

section Multiplier

variable {𝕜 X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

section MulOperators

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V]

/-- Continuous linear multiplier operator `H →L[𝕜] (X → V)` sending
`h ↦ fun x ↦ α x • h x`. -/
@[expose]
def mulCLM (α : X → 𝕜) : H →L[𝕜] (X → V) :=
  ContinuousLinearMap.pi fun x ↦ α x • eval H x

/-- Unfolding equation for `RKHS.mulCLM`. -/
theorem mulCLM_def (α : X → 𝕜) :
    mulCLM H α = ContinuousLinearMap.pi fun x ↦ α x • eval H x := rfl

variable {H} in
/-- Applying `RKHS.mulCLM H α` to `h` multiplies pointwise by `α`. -/
@[simp, grind =]
theorem mulCLM_apply (α : X → 𝕜) (h : H) (x : X) :
    mulCLM H α h x = α x • h x := by
  simp [mulCLM]

/-- Nullspace `ker (mulCLM H α)` of functions in `H` vanishing wherever `α x ≠ 0`. -/
@[expose]
def mulKer (α : X → 𝕜) : Submodule 𝕜 H := (mulCLM H α).ker

/-- Unfolding equation for `RKHS.mulKer`. -/
theorem mulKer_def (α : X → 𝕜) : mulKer H α = (mulCLM H α).ker := rfl

variable {H} in
/-- A function `h : H` lies in `mulKer H α` iff `α x • h x = 0` for all `x`. -/
@[simp, grind =]
theorem mem_mulKer_iff {α : X → 𝕜} {h : H} :
    h ∈ mulKer H α ↔ ∀ x, α x • h x = 0 := by
  simp [mulKer, LinearMap.mem_ker, funext_iff]

/-- The multiplier nullspace `mulKer H α` is closed in `H`. -/
instance instIsClosedMulKer (α : X → 𝕜) : IsClosed (mulKer H α : Set H) :=
  (mulCLM H α).isClosed_ker

end MulOperators

/-- Multiplier / weighted reproducing kernel Hilbert space `α • H = H ⧸ mulKer H α`. -/
abbrev MulSpace (α : X → 𝕜) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [RKHS 𝕜 H X V] := H ⧸ mulKer H α

section CompleteMultiplier

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V]
  [CompleteSpace H]

/-- Reproducing kernel Hilbert space structure on `MulSpace α H` over `X → V`. -/
instance instRKHSMulSpace (α : X → 𝕜) : RKHS 𝕜 (MulSpace α H) X V where
  coeCLM := (mulKer H α).liftQL (mulCLM H α) (by rw [mulKer_def])
  coeCLM_injective := fun f g hfg ↦ by
    refine (Function.Injective.eq_iff ?_).mp hfg
    change Function.Injective ⇑((mulKer H α).liftQ (mulCLM H α).toLinearMap _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [mulKer_def])

variable {H} in
/-- Evaluating `[h] : MulSpace α H` at `x` returns `α x • h x`. -/
@[simp]
theorem mulSpace_mk_apply (α : X → 𝕜) (h : H) (x : X) :
    (Submodule.Quotient.mk h : MulSpace α H) x = α x • h x := by
  change (coeCLM 𝕜 (Submodule.Quotient.mk h : MulSpace α H)) x = α x • h x
  change ((mulKer H α).liftQL (mulCLM H α) (by rw [mulKer_def])
    (Submodule.Quotient.mk h)) x = α x • h x
  simp

section CompleteSpaceV

variable [CompleteSpace V]

/-- Reproducing kernel vectors in `MulSpace α H` are `[conj (α x) • kerFun H x v]`. -/
theorem kerFun_mulSpace_apply_eq_mk (α : X → 𝕜) (x : X) (v : V) :
    kerFun (MulSpace α H) x v =
      Submodule.Quotient.mk (starRingEnd 𝕜 (α x) • kerFun H x v) := by
  have hadj : (ContinuousLinearMap.proj x ∘L mulCLM H α).adjoint =
      starRingEnd 𝕜 (α x) • kerFun H x := by
    have hcomp : ContinuousLinearMap.proj x ∘L mulCLM H α = α x • eval H x := by
      ext h; simp
    rw [hcomp, map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := 𝕜)) (α x) (eval H x),
      kerFun_eq_adjoint_eval]
  have hcoe : ∀ h : H,
      ⇑(Submodule.Quotient.mk h : MulSpace α H) = mulCLM H α h := fun h ↦ by
    ext z; simp
  rw [quotient_kerFun_eq_mk (T := mulCLM H α) (mulKer_def H α) hcoe x v, hadj]
  rfl

/-- **Multiplier reproducing kernel identity**:
`kernel (MulSpace α H) x y = (α x * conj (α y)) • kernel H x y`. -/
@[simp]
theorem kernel_mulSpace (α : X → 𝕜) (x y : X) :
    kernel (MulSpace α H) x y = (α x * starRingEnd 𝕜 (α y)) • kernel H x y := by
  ext v
  rw [← kerFun_apply, kerFun_mulSpace_apply_eq_mk, mulSpace_mk_apply, coe_smul, Pi.smul_apply,
    kerFun_apply, smul_smul]
  rfl

end CompleteSpaceV

variable {H}

/-- A map `g : X → V` belongs to `MulSpace α H` iff `g = fun x ↦ α x • h x` for some
`h : H`. -/
theorem mem_mulSpace_iff {α : X → 𝕜} {g : X → V} :
    (∃ f : MulSpace α H, ⇑f = g) ↔ ∃ h : H, ∀ x, g x = α x • h x := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective (mulKer H α) f
    exact ⟨h, mulSpace_mk_apply α h⟩
  · rintro ⟨h, hg⟩
    exact ⟨Submodule.Quotient.mk h, funext fun x ↦ by rw [mulSpace_mk_apply, hg x]⟩

/-- **Variational norm formula for multiplier RKHSs**: `‖f‖` is the infimum of `‖h‖` over
all `h : H` satisfying `f x = α x • h x` for all `x`. -/
theorem norm_mulSpace_eq_sInf (α : X → 𝕜) (f : MulSpace α H) :
    ‖f‖ = sInf {r : ℝ | ∃ h : H, (∀ x, f x = α x • h x) ∧ r = ‖h‖} := by
  have hcoe : ∀ h : H,
      ⇑(Submodule.Quotient.mk h : MulSpace α H) = mulCLM H α h := fun h ↦ by
    ext z; simp
  simpa only [mulCLM_apply] using
    quotient_norm_eq_sInf (T := mulCLM H α) (mulKer_def H α) hcoe f

/-- Quotient contraction bound: if `∀ x, f x = α x • h x`, then `‖f‖ ≤ ‖h‖`. -/
theorem norm_mulSpace_le {α : X → 𝕜} {f : MulSpace α H} {h : H}
    (hf : ∀ x, f x = α x • h x) : ‖f‖ ≤ ‖h‖ := by
  have hmk : f = Submodule.Quotient.mk h := RKHS.ext fun x ↦ by
    rw [mulSpace_mk_apply, hf x]
  rw [hmk]
  exact Submodule.Quotient.norm_mk_le _ _

/-- When multiplication by `α` is injective on `H` (in particular whenever `∀ x, α x ≠ 0`),
`MulSpace α H` is linearly isometrically equivalent to `H`. -/
def mulSpaceEquivOfInjective {α : X → 𝕜}
    (hinj : ∀ h : H, (∀ x, α x • h x = 0) → h = 0) :
    MulSpace α H ≃ₗᵢ[𝕜] H :=
  have hbot : mulKer H α = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Submodule.mem_bot]
    exact hinj h (mem_mulKer_iff.mp hh)
  quotientEquivOfKerEqBot hbot

@[simp]
theorem mulSpaceEquivOfInjective_mk {α : X → 𝕜}
    (hinj : ∀ h : H, (∀ x, α x • h x = 0) → h = 0) (h : H) :
    mulSpaceEquivOfInjective hinj (Submodule.Quotient.mk h) = h :=
  quotientEquivOfKerEqBot_mk
    (by rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]; exact hinj u (mem_mulKer_iff.mp hu)) h

end CompleteMultiplier

end Multiplier

/-! ### 4. Standard `Fin 2` Kernel Spaces and Sum/Multiplier Witnesses -/

section Witnesses

/-- Identity kernel `1_{i = j}` is positive semidefinite on `Fin 2`. -/
theorem posSemidef_finTwo_id :
    Matrix.PosSemidef (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) :=
  TauCeti.posSemidef_of_inner_eq
    (Φ₀ := fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, EuclideanSpace.inner_single_left]

/-- Kolmogorov RKHS of constant functions on `Fin 2` (`K ≡ 1`). -/
abbrev FinTwoConstSpace :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 2) (fun _ _ ↦ (1 : ℝ))
    (TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : Fin 2 ↦ (1 : ℝ)) fun _ _ ↦ by
      rw [RCLike.inner_apply, map_one, one_mul])

/-- Kolmogorov RKHS of functions supported at coordinate `a : Fin 2`. -/
abbrev FinTwoCoordSpace (a : Fin 2) :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 2)
    (fun i j : Fin 2 ↦ if i = a ∧ j = a then (1 : ℝ) else 0)
    (TauCeti.posSemidef_of_inner_eq (Φ₀ := fun i : Fin 2 ↦ if i = a then (1 : ℝ) else 0)
      fun i j ↦ by by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj])

/-- Kolmogorov RKHS of the identity kernel on `Fin 2`. -/
abbrev FinTwoIdSpace :=
  @Matrix.PosSemidef.KolmogorovSpace ℝ _ (Fin 2)
    (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) posSemidef_finTwo_id

/-- Positive and negative `RKHS.Add'` witnesses on `Fin 2`:
disjoint coordinate spaces yield an isometric direct sum
`sumSpace ≃ₗᵢ WithLp 2 (H₀ × H₁)`, whereas self-sum `H_const + H_const`
strictly contracts norms (`‖sumLeftCLM u₀‖² ≤ 1/2 < 1`). -/
theorem sumSpace_finTwo_witnesses :
    (∀ (h₀ : FinTwoCoordSpace 0) (h₁ : FinTwoCoordSpace 1),
      (∀ x, h₀ x = h₁ x) → ∀ x, h₀ x = 0) ∧
    Nonempty (Add'.sumSpace (FinTwoCoordSpace 0) (FinTwoCoordSpace 1) ≃ₗᵢ[ℝ]
      WithLp 2 (FinTwoCoordSpace 0 × FinTwoCoordSpace 1)) ∧
    ∃ u₀ : FinTwoConstSpace,
      ‖u₀‖ ^ 2 = 1 ∧
        ‖Add'.sumLeftCLM FinTwoConstSpace FinTwoConstSpace u₀‖ ^ 2 < ‖u₀‖ ^ 2 := by
  have hpsd_const : Matrix.PosSemidef (fun _ _ : Fin 2 ↦ (1 : ℝ)) :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : Fin 2 ↦ (1 : ℝ)) fun _ _ ↦ by
      rw [RCLike.inner_apply, map_one, one_mul]
  have hpsd_coord : ∀ a : Fin 2,
      Matrix.PosSemidef (fun i j : Fin 2 ↦ if i = a ∧ j = a then (1 : ℝ) else 0) :=
    fun a ↦ TauCeti.posSemidef_of_inner_eq
      (Φ₀ := fun i : Fin 2 ↦ if i = a then (1 : ℝ) else 0) fun i j ↦ by
        by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]
  have hdisj : ∀ (h₀ : FinTwoCoordSpace 0) (h₁ : FinTwoCoordSpace 1),
      (∀ x, h₀ x = h₁ x) → ∀ x, h₀ x = 0 := by
    intro h₀ h₁ heq x
    have hk0 : kerFun (FinTwoCoordSpace 0) 1 1 = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      let _ : Fact (TauCeti.positiveDefiniteKernelOperator
        (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0)).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (hpsd_coord 0)⟩
      rw [kerFun_inner, kerFun_apply, OfKernel.kernel_ofKernel]
      simp
    have hk1 : kerFun (FinTwoCoordSpace 1) 0 1 = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      let _ : Fact (TauCeti.positiveDefiniteKernelOperator
        (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0)).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (hpsd_coord 1)⟩
      rw [kerFun_inner, kerFun_apply, OfKernel.kernel_ofKernel]
      simp
    have h1 : h₀ 1 = 0 := by
      have h := kerFun_inner (H := FinTwoCoordSpace 0) 1 1 h₀
      rw [hk0, inner_zero_left, RCLike.inner_apply, conj_trivial, mul_one] at h
      exact h.symm
    have h0 : h₁ 0 = 0 := by
      have h := kerFun_inner (H := FinTwoCoordSpace 1) 0 1 h₁
      rw [hk1, inner_zero_left, RCLike.inner_apply, conj_trivial, mul_one] at h
      exact h.symm
    fin_cases x
    · exact (heq 0).trans h0
    · exact h1
  refine ⟨hdisj, ⟨Add'.sumSpaceEquivProdL2 hdisj⟩, ?_⟩
  let u₀ : FinTwoConstSpace := kerFun FinTwoConstSpace 0 1
  refine ⟨u₀, ?_, ?_⟩
  · let _ : Fact (TauCeti.positiveDefiniteKernelOperator
        (fun _ _ : Fin 2 ↦ (1 : ℝ))).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd_const⟩
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), kerFun_inner, kerFun_apply,
      OfKernel.kernel_ofKernel]
    simp
  · have hle : ‖Add'.sumLeftCLM FinTwoConstSpace FinTwoConstSpace u₀‖ ^ 2 ≤
        ‖((1 / 2 : ℝ) • u₀)‖ ^ 2 + ‖((1 / 2 : ℝ) • u₀)‖ ^ 2 := by
      refine Add'.norm_sq_le FinTwoConstSpace FinTwoConstSpace _ ((1 / 2 : ℝ) • u₀)
        ((1 / 2 : ℝ) • u₀) (funext fun x ↦ ?_)
      simp [Add'.sumLeftCLM_apply_fun]
      ring
    have hu_sq : ‖u₀‖ ^ 2 = 1 := by
      let _ : Fact (TauCeti.positiveDefiniteKernelOperator
        (fun _ _ : Fin 2 ↦ (1 : ℝ))).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd_const⟩
      rw [← inner_self_eq_norm_sq (𝕜 := ℝ), kerFun_inner, kerFun_apply,
        OfKernel.kernel_ofKernel]
      simp
    have hsum_half :
        ‖((1 / 2 : ℝ) • u₀)‖ ^ 2 + ‖((1 / 2 : ℝ) • u₀)‖ ^ 2 = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hu_sq]
      norm_num
    linarith

/-- Positive and negative `RKHS.MulSpace` witnesses on `Fin 2`:
nonzero weights `![2, 3]` induce an isometric equivalence `MulSpace α₁ H_id ≃ₗᵢ H_id`,
while degenerate weights `![2, 0]` produce a strict quotient norm drop
(`‖[h]‖ ≤ 1 < √2 = ‖h‖`). -/
theorem mulSpace_finTwo_witnesses :
    Nonempty (MulSpace (![2, 3] : Fin 2 → ℝ) FinTwoIdSpace ≃ₗᵢ[ℝ] FinTwoIdSpace) ∧
    ∃ h : FinTwoIdSpace,
      ‖(Submodule.Quotient.mk h :
        MulSpace (![2, 0] : Fin 2 → ℝ) FinTwoIdSpace)‖ < ‖h‖ := by
  have hinj :
      ∀ h : FinTwoIdSpace, (∀ x, (![2, 3] : Fin 2 → ℝ) x • h x = 0) → h = 0 := by
    intro h hx
    refine RKHS.ext fun x ↦ ?_
    have hxx := hx x
    fin_cases x <;> simpa using hxx
  refine ⟨⟨mulSpaceEquivOfInjective hinj⟩, ?_⟩
  let h₀ := kerFun FinTwoIdSpace 0 1
  let h₁ := kerFun FinTwoIdSpace 1 1
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
    (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_finTwo_id⟩
  have h00 : h₀ 0 = 1 := by simp [h₀, kerFun_apply, OfKernel.kernel_ofKernel]
  have h01 : h₀ 1 = 0 := by simp [h₀, kerFun_apply, OfKernel.kernel_ofKernel]
  have h10 : h₁ 0 = 0 := by simp [h₁, kerFun_apply, OfKernel.kernel_ofKernel]
  have h11 : h₁ 1 = 1 := by simp [h₁, kerFun_apply, OfKernel.kernel_ofKernel]
  have hn0 : ‖h₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℝ),
      kerFun_inner, h00]
    simp
  have hnorm : ‖h₀ + h₁‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℝ), inner_add_left,
      inner_add_right, inner_add_right]
    have i00 : ⟪h₀, h₀⟫_ℝ = 1 := by
      calc ⟪h₀, h₀⟫_ℝ = ⟪(1 : ℝ), h₀ 0⟫_ℝ := kerFun_inner 0 1 h₀
        _ = h₀ 0 * 1 := by rw [RCLike.inner_apply, conj_trivial]
        _ = 1 := by rw [h00, mul_one]
    have i01 : ⟪h₀, h₁⟫_ℝ = 0 := by
      calc ⟪h₀, h₁⟫_ℝ = ⟪(1 : ℝ), h₁ 0⟫_ℝ := kerFun_inner 0 1 h₁
        _ = h₁ 0 * 1 := by rw [RCLike.inner_apply, conj_trivial]
        _ = 0 := by rw [h10, zero_mul]
    have i10 : ⟪h₁, h₀⟫_ℝ = 0 := by
      calc ⟪h₁, h₀⟫_ℝ = ⟪(1 : ℝ), h₀ 1⟫_ℝ := kerFun_inner 1 1 h₀
        _ = h₀ 1 * 1 := by rw [RCLike.inner_apply, conj_trivial]
        _ = 0 := by rw [h01, zero_mul]
    have i11 : ⟪h₁, h₁⟫_ℝ = 1 := by
      calc ⟪h₁, h₁⟫_ℝ = ⟪(1 : ℝ), h₁ 1⟫_ℝ := kerFun_inner 1 1 h₁
        _ = h₁ 1 * 1 := by rw [RCLike.inner_apply, conj_trivial]
        _ = 1 := by rw [h11, mul_one]
    rw [i00, i01, i10, i11]
    norm_num
  have hquot :
      (Submodule.Quotient.mk (h₀ + h₁) :
        MulSpace (![2, 0] : Fin 2 → ℝ) FinTwoIdSpace) =
      Submodule.Quotient.mk h₀ := by
    refine RKHS.ext fun x ↦ ?_
    rw [mulSpace_mk_apply, mulSpace_mk_apply]
    fin_cases x <;> simp [h00, h01, h10, h11]
  refine ⟨h₀ + h₁, ?_⟩
  rw [hquot, hnorm]
  calc ‖(Submodule.Quotient.mk h₀ : MulSpace (![2, 0] : Fin 2 → ℝ) FinTwoIdSpace)‖
      ≤ ‖h₀‖ := Submodule.Quotient.norm_mk_le _ _
    _ = 1 := hn0
    _ < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Witnesses

end RKHS
