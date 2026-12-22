module

public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl

/-!
# Sharp Noncommutative Peter–Weyl $L^2$-Multipliers

This module develops noncommutative $L^2$-multiplier theory on compact topological groups directly
on `TauCeti`'s Peter–Weyl skeleton infrastructure and the operator-valued Fourier analysis of
`PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis`.

## Main declarations

* `TauCeti.IsBoundedMultiplier`, `TauCeti.isBoundedMultiplier_iff`: uniform operator-norm
  boundedness predicate for a noncommutative Peter–Weyl symbol family.
* `TauCeti.IsIrrepSkeleton.nonempty`: every irreducible skeleton index type is nonempty.
* `TauCeti.peterWeylMultiplier`, `TauCeti.fourierOp_peterWeylMultiplier`,
  `TauCeti.eq_peterWeylMultiplier_of_fourierOp`: construction, spectral action, and uniqueness of
  the noncommutative Peter–Weyl $L^2$-multiplier operator.
* `TauCeti.isBoundedMultiplier_iff_exists_clm`, `TauCeti.isBoundedMultiplier_iff_existsUnique_clm`,
  `TauCeti.norm_peterWeylMultiplier`: sharp noncommutative Peter–Weyl $L^2$-multiplier theorem
  with exact operator norm $\sup_i \|\sigma(i)\|_{\mathrm{op}}$.
* `TauCeti.peterWeylMultiplier_leftRegularLp`, `TauCeti.IsBoundedMultiplier.comp`,
  `TauCeti.IsBoundedMultiplier.adjoint`, `TauCeti.peterWeylMultiplier_comp`,
  `TauCeti.adjoint_peterWeylMultiplier`, `TauCeti.peterWeylMultiplier_toLp_fourierSynthesis`:
  left-translation equivariance, composition, Hilbert-space adjoints, and synthesis action.
* `TauCeti.isBoundedMultiplier_fourierIrrepModel_inv_natAbs_succ`,
  `TauCeti.not_isBoundedMultiplier_fourierIrrepModel_intCast`: positive decaying and negative
  unbounded `AddCircle` multiplier witnesses.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

/-! ### Sharp noncommutative Peter–Weyl `L²`-multiplier theorem -/

namespace TauCeti

section PeterWeylMultipliers

section MultiplierPredicates

variable {G ι : Type*} [Group G] [TopologicalSpace G] {models : ι → IrrepModel ℂ G}

/-- Uniform operator-norm boundedness predicate for a noncommutative Peter–Weyl symbol family
`σ : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models i).dim)`. -/
def IsBoundedMultiplier
    (σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) : Prop :=
  BddAbove (Set.range fun i : ι ↦ ‖σ i‖)

/-- Characterization of `IsBoundedMultiplier` as uniform boundedness of operator norms. -/
@[simp, grind =]
lemma isBoundedMultiplier_iff
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)} :
    IsBoundedMultiplier σ ↔ BddAbove (Set.range fun i : ι ↦ ‖σ i‖) :=
  Iff.rfl

/-- Every irreducible skeleton index type `ι` is nonempty (inhabited by the class of the trivial
`1`-dimensional representation). -/
theorem IsIrrepSkeleton.nonempty (h : IsIrrepSkeleton models) : Nonempty ι := by
  let π₁ : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin 1)) :=
    ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))
  have h1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  obtain ⟨i, _, _⟩ := h.exists_congr_eq 1 π₁ continuous_const ContRepresentation.isUnitary_trivial
    (Representation.isIrreducible_of_finrank_eq_one _ h1)
  exact ⟨i⟩

/-- Pointwise operator composition preserves `IsBoundedMultiplier`. -/
theorem IsBoundedMultiplier.comp
    {σ₁ σ₂ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (h₁ : IsBoundedMultiplier σ₁) (h₂ : IsBoundedMultiplier σ₂) :
    IsBoundedMultiplier (fun i ↦ σ₁ i ∘L σ₂ i) := by
  rcases h₁ with ⟨B₁, hB₁⟩; rcases h₂ with ⟨B₂, hB₂⟩
  refine ⟨max B₁ 0 * max B₂ 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ((σ₁ i).opNorm_comp_le (σ₂ i)).trans (mul_le_mul
    ((hB₁ ⟨i, rfl⟩).trans (le_max_left _ _)) ((hB₂ ⟨i, rfl⟩).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))

/-- Pointwise Hilbert-space adjoint preserves `IsBoundedMultiplier`. -/
theorem IsBoundedMultiplier.adjoint
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) :
    IsBoundedMultiplier (fun i ↦ (σ i).adjoint) := by
  rcases hσ with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  rw [LinearIsometryEquiv.norm_map]
  exact hB ⟨i, rfl⟩

end MultiplierPredicates

section MultiplierConstruction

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

private noncomputable def hsMatrixEquiv (d : ℕ) :
    EuclideanSpace ℂ (Fin d × Fin d) ≃ₗ[ℂ]
      (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
  let M : EuclideanSpace ℂ (Fin d × Fin d) ≃ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    { toFun a := Matrix.of fun j k ↦ a.ofLp (j, k)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun A := WithLp.toLp 2 fun p ↦ A p.1 p.2
      left_inv _ := rfl
      right_inv _ := rfl }
  M.trans (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv

private lemma inner_hsMatrixEquiv_basis (d : ℕ) (a : EuclideanSpace ℂ (Fin d × Fin d))
    (j k : Fin d) :
    ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
      hsMatrixEquiv d a (EuclideanSpace.basisFun (Fin d) ℂ k)⟫_ℂ = a.ofLp (j, k) := by
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r s ↦ a.ofLp (r, s)
  change ⟪EuclideanSpace.basisFun (Fin d) ℂ j,
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M (EuclideanSpace.basisFun (Fin d) ℂ k)⟫_ℂ =
    a.ofLp (j, k)
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  have h1 := congrFun (Matrix.ofLp_toEuclideanCLM M (EuclideanSpace.single k 1)) j
  rw [h1]
  have h2 : (EuclideanSpace.single k (1 : ℂ)).ofLp = Pi.single k 1 := rfl
  rw [h2, Matrix.mulVec_single_one]
  rfl

private lemma norm_hsMatrixEquiv (d : ℕ) (a : EuclideanSpace ℂ (Fin d × Fin d)) :
    (hsMatrixEquiv d a).hilbertSchmidtNorm = ‖a‖ := by
  have hsq : (hsMatrixEquiv d a).hilbertSchmidtNorm ^ 2 = ‖a‖ ^ 2 := by
    rw [sq_hilbertSchmidtNorm_euclidean, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_hsMatrixEquiv_basis]
  exact (sq_eq_sq₀ (hsMatrixEquiv d a).hilbertSchmidtNorm_nonneg (norm_nonneg a)).mp hsq

private noncomputable def leftCompHS (d : ℕ)
    (S : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d × Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d × Fin d) :=
  LinearMap.mkContinuous
    { toFun a := (hsMatrixEquiv d).symm (S ∘L hsMatrixEquiv d a)
      map_add' a b := by rw [map_add, ContinuousLinearMap.comp_add, map_add]
      map_smul' c a := by
        rw [map_smul, ContinuousLinearMap.comp_smul, map_smul, RingHom.id_apply] }
    ‖S‖ fun a ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let e := EuclideanSpace.basisFun (Fin d) ℂ
      let A := hsMatrixEquiv d a
      rw [← norm_hsMatrixEquiv d ((hsMatrixEquiv d).symm (S ∘L A)),
        LinearEquiv.apply_symm_apply, ← norm_hsMatrixEquiv d a]
      have hfin : A.hilbertSchmidtEnergy e.toHilbertBasis ≠ ∞ := by
        rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
        exact ENNReal.ofReal_ne_top
      have hcomp := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le S A
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) e.toHilbertBasis hfin
      exact hcomp.trans (by
        have hid : ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))‖ ≤ 1 :=
          ContinuousLinearMap.norm_id_le
        calc ‖S‖ * A.hilbertSchmidtNorm * ‖ContinuousLinearMap.id ℂ _‖
            ≤ ‖S‖ * A.hilbertSchmidtNorm * 1 :=
              mul_le_mul_of_nonneg_left hid (mul_nonneg (norm_nonneg S) A.hilbertSchmidtNorm_nonneg)
          _ = ‖S‖ * A.hilbertSchmidtNorm := mul_one _)

private lemma norm_leftCompHS_le (d : ℕ)
    (S : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    ‖leftCompHS d S‖ ≤ ‖S‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg S) _

private lemma hsMatrixEquiv_leftCompHS (d : ℕ)
    (S : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (a : EuclideanSpace ℂ (Fin d × Fin d)) :
    hsMatrixEquiv d (leftCompHS d S a) = S ∘L hsMatrixEquiv d a :=
  LinearEquiv.apply_symm_apply _ _

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {models : ι → IrrepModel ℂ G}

private noncomputable def fourierTraceEquiv (h : IsIrrepSkeleton models) :
    Lp ℂ 2 (haarProb G) ≃ₗᵢ[ℂ]
      lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
  (invLpₗᵢ ℂ).trans (peterWeylTraceEquiv h)

private lemma fourierTraceEquiv_apply_eq_fourierOp (h : IsIrrepSkeleton models)
    (f : Lp ℂ 2 (haarProb G)) (i : ι) (j k : Fin (models i).dim) :
    fourierTraceEquiv h f i (j, k) =
      (Real.sqrt (models i).dim : ℂ) *
        ⟪(models i).basis j, (models i).fourierOp f ((models i).basis k)⟫_ℂ :=
  peterWeylTraceEquiv_invLp_apply_eq_fourierOp h f i j k

private lemma hsMatrixEquiv_fourierTraceEquiv (h : IsIrrepSkeleton models)
    (f : Lp ℂ 2 (haarProb G)) (i : ι) :
    hsMatrixEquiv (models i).dim (fourierTraceEquiv h f i) =
      (Real.sqrt (models i).dim : ℂ) • (models i).fourierOp f := by
  let e := EuclideanSpace.basisFun (Fin (models i).dim) ℂ
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
  have hw := e.sum_repr w
  have hv := e.sum_repr v
  rw [← hw, ← hv]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have heq := fourierTraceEquiv_apply_eq_fourierOp h f i j k
  change (fourierTraceEquiv h f i).ofLp (j, k) = _ at heq
  rw [inner_hsMatrixEquiv_basis, heq, IrrepModel.basis_def, smul_apply, inner_smul_right]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma sum_sq_multiplierTrace_le
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ)
    (a : lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2)
    (S_fin : Finset ι) :
    (∑ i ∈ S_fin, ‖leftCompHS (models i).dim (σ i) (a i)‖ ^ 2) ≤
      (⨆ j, ‖σ j‖) ^ 2 * ‖a‖ ^ 2 := by
  calc
    (∑ i ∈ S_fin, ‖leftCompHS (models i).dim (σ i) (a i)‖ ^ 2)
      ≤ ∑ i ∈ S_fin, ((⨆ j, ‖σ j‖) * ‖a i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (((leftCompHS (models i).dim (σ i)).le_opNorm (a i)).trans
            (mul_le_mul_of_nonneg_right
              ((norm_leftCompHS_le _ _).trans (le_ciSup hσ i)) (norm_nonneg _))) 2
    _ = (⨆ j, ‖σ j‖) ^ 2 * ∑ i ∈ S_fin, ‖a i‖ ^ (2 : ℝ≥0∞).toReal := by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, ← Finset.mul_sum]
    _ ≤ (⨆ j, ‖σ j‖) ^ 2 * ‖a‖ ^ 2 := by
        gcongr
        exact ((memℓp_gen_iff' (f := (a : ∀ i, _)) (p := 2) (by norm_num)).mp
          (lp.memℓp a) S_fin).trans_eq
          (by simpa using (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) a).tsum_eq)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma memℓp_multiplierTrace
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ)
    (a : lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2) :
    Memℓp (fun i ↦ leftCompHS (models i).dim (σ i) (a i)) 2 :=
  memℓp_gen' (C := (⨆ i, ‖σ i‖) ^ 2 * ‖a‖ ^ 2) fun S_fin ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using sum_sq_multiplierTrace_le hσ a S_fin

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private noncomputable def multiplierTraceCLM (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) :
    lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 →L[ℂ]
      lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
  have : Nonempty ι := h.nonempty
  LinearMap.mkContinuous
    { toFun a := ⟨fun i ↦ leftCompHS (models i).dim (σ i) (a i), memℓp_multiplierTrace hσ a⟩
      map_add' a b := lp.ext (funext fun i ↦
        map_add (leftCompHS (models i).dim (σ i)) (a i) (b i))
      map_smul' c a := lp.ext (funext fun i ↦
        map_smul (leftCompHS (models i).dim (σ i)) c (a i)) }
    (⨆ i, ‖σ i‖) fun a ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hsup_nn : 0 ≤ ⨆ i, ‖σ i‖ := (norm_nonneg (σ i₀)).trans (le_ciSup hσ i₀)
      let b : lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
        ⟨fun i ↦ leftCompHS (models i).dim (σ i) (a i), memℓp_multiplierTrace hσ a⟩
      have ht := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) b).tsum_eq
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ht
      have hsum : Summable fun i ↦ ‖b i‖ ^ 2 := by
        simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp b)
      have hsq : ‖b‖ ^ 2 ≤ ((⨆ i, ‖σ i‖) * ‖a‖) ^ 2 := by
        rw [← ht, mul_pow]
        exact Summable.tsum_le_of_sum_le hsum (sum_sq_multiplierTrace_le hσ a)
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hsup_nn (norm_nonneg a)) (by rwa [← sq, ← sq])

/-- Noncommutative Peter–Weyl `L²`-multiplier operator
`T_σ : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G)` attached to an irreducible skeleton
`h : IsIrrepSkeleton models` and a bounded symbol family `hσ : IsBoundedMultiplier σ`. -/
noncomputable def peterWeylMultiplier (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) :
    Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G) :=
  (fourierTraceEquiv h).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    multiplierTraceCLM h hσ ∘L
    (fourierTraceEquiv h).toContinuousLinearEquiv.toContinuousLinearMap

/-- Spectral action of `peterWeylMultiplier`:
`(models i).fourierOp (peterWeylMultiplier h hσ f) = σ i ∘L (models i).fourierOp f`. -/
theorem fourierOp_peterWeylMultiplier (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) (f : Lp ℂ 2 (haarProb G)) (i : ι) :
    (models i).fourierOp (peterWeylMultiplier h hσ f) = σ i ∘L (models i).fourierOp f := by
  have hd : (0 : ℝ) < (models i).dim := Nat.cast_pos.mpr (models i).dim_pos
  have hsqrt_ne : (Real.sqrt (models i).dim : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  apply smul_right_injective _ hsqrt_ne
  dsimp only
  rw [← hsMatrixEquiv_fourierTraceEquiv h (peterWeylMultiplier h hσ f) i]
  have htrace : fourierTraceEquiv h (peterWeylMultiplier h hσ f) i =
      leftCompHS (models i).dim (σ i) (fourierTraceEquiv h f i) := by
    simp [peterWeylMultiplier, fourierTraceEquiv, multiplierTraceCLM]
  rw [htrace, hsMatrixEquiv_leftCompHS, hsMatrixEquiv_fourierTraceEquiv h f i,
    ContinuousLinearMap.comp_smul]

private lemma norm_symbol_le_of_fourierOp_clm (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G))
    (hT : ∀ (f : Lp ℂ 2 (haarProb G)) (i : ι),
      (models i).fourierOp (T f) = σ i ∘L (models i).fourierOp f)
    (i₀ : ι) :
    ‖σ i₀‖ ≤ ‖T‖ := by
  classical
  refine (σ i₀).opNorm_le_bound (norm_nonneg T) fun v ↦ ?_
  let k₀ : Fin (models i₀).dim := ⟨0, (models i₀).dim_pos⟩
  let e := EuclideanSpace.basisFun (Fin (models i₀).dim) ℂ
  let R₁ : EuclideanSpace ℂ (Fin (models i₀).dim) →L[ℂ] EuclideanSpace ℂ (Fin (models i₀).dim) :=
    InnerProductSpace.rankOne ℂ v (e k₀)
  let a₀ : EuclideanSpace ℂ (Fin (models i₀).dim × Fin (models i₀).dim) :=
    (hsMatrixEquiv (models i₀).dim).symm R₁
  let c : lp (fun i ↦ EuclideanSpace ℂ (Fin (models i).dim × Fin (models i).dim)) 2 :=
    lp.single 2 i₀ a₀
  let f : Lp ℂ 2 (haarProb G) := (fourierTraceEquiv h).symm c
  have hR₁_apply : R₁ (e k₀) = v := by
    rw [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp e.orthonormal,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
  have hR₁_other : ∀ k : Fin (models i₀).dim, k ≠ k₀ → R₁ (e k) = 0 := fun k hk ↦ by
    rw [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp e.orthonormal,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, zero_smul]
  have ha₀_norm : ‖a₀‖ = ‖v‖ := by
    rw [← norm_hsMatrixEquiv (models i₀).dim a₀, LinearEquiv.apply_symm_apply]
    have hsq : R₁.hilbertSchmidtNorm ^ 2 = ‖v‖ ^ 2 := by
      rw [R₁.sq_hilbertSchmidtNorm e.toHilbertBasis, ContinuousLinearMap.hilbertSchmidtEnergy_def,
        tsum_fintype]
      simp_rw [OrthonormalBasis.coe_toHilbertBasis]
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top,
        Finset.sum_eq_single k₀]
      · rw [hR₁_apply, ENNReal.toReal_pow, toReal_eNorm]
      · intro k _ hk; rw [hR₁_other k hk, eNorm_zero, zero_pow two_ne_zero, ENNReal.toReal_zero]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    exact (sq_eq_sq₀ R₁.hilbertSchmidtNorm_nonneg (norm_nonneg v)).mp hsq
  have hf_norm : ‖f‖ = ‖v‖ := by
    rw [LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      ha₀_norm]
  have hSR₁_norm : ‖σ i₀ v‖ ≤ (σ i₀ ∘L R₁).hilbertSchmidtNorm := by
    have hsq : ‖σ i₀ v‖ ^ 2 ≤ (σ i₀ ∘L R₁).hilbertSchmidtNorm ^ 2 := by
      rw [(σ i₀ ∘L R₁).sq_hilbertSchmidtNorm e.toHilbertBasis,
        ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
      simp_rw [OrthonormalBasis.coe_toHilbertBasis]
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top]
      have hterm : ‖(σ i₀ ∘L R₁) (e k₀)‖ ^ 2 = ‖σ i₀ v‖ ^ 2 := by
        rw [ContinuousLinearMap.comp_apply, hR₁_apply]
      rw [← hterm, ← toReal_eNorm, ← ENNReal.toReal_pow]
      exact Finset.single_le_sum
        (f := fun k : Fin (models i₀).dim ↦ (‖(σ i₀ ∘L R₁) (e k)‖ₑ ^ 2).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ k₀)
    exact nonneg_le_nonneg_of_sq_le_sq (σ i₀ ∘L R₁).hilbertSchmidtNorm_nonneg (by rwa [← sq, ← sq])
  have hTf_fiber : hsMatrixEquiv (models i₀).dim (fourierTraceEquiv h (T f) i₀) =
      σ i₀ ∘L R₁ := by
    rw [hsMatrixEquiv_fourierTraceEquiv h (T f) i₀, hT f i₀, ← ContinuousLinearMap.comp_smul]
    congr 1
    rw [← hsMatrixEquiv_fourierTraceEquiv h f i₀]
    have hfc : fourierTraceEquiv h f i₀ = a₀ := by
      simp [f, c, fourierTraceEquiv]
    rw [hfc, LinearEquiv.apply_symm_apply]
  have hfib_le : ‖fourierTraceEquiv h (T f) i₀‖ ≤ ‖T f‖ := by
    rw [← (fourierTraceEquiv h).norm_map (T f)]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fourierTraceEquiv h (T f)) i₀
  calc
    ‖σ i₀ v‖ ≤ (σ i₀ ∘L R₁).hilbertSchmidtNorm := hSR₁_norm
    _ = ‖fourierTraceEquiv h (T f) i₀‖ := by
      rw [← hTf_fiber, norm_hsMatrixEquiv]
    _ ≤ ‖T f‖ := hfib_le
    _ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
    _ = ‖T‖ * ‖v‖ := by rw [hf_norm]

/-- Converse `L²`-multiplier boundedness: any continuous linear operator `T` on
`Lp ℂ 2 (haarProb G)` acting on Fourier coefficients by left composition `σ i ∘L ·` forces
`IsBoundedMultiplier σ`. -/
theorem isBoundedMultiplier_of_fourierOp_clm (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G))
    (hT : ∀ (f : Lp ℂ 2 (haarProb G)) (i : ι),
      (models i).fourierOp (T f) = σ i ∘L (models i).fourierOp f) :
    IsBoundedMultiplier σ := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact norm_symbol_le_of_fourierOp_clm h T hT i

/-- Uniqueness of `peterWeylMultiplier` from its action on `IrrepModel.fourierOp`. -/
theorem eq_peterWeylMultiplier_of_fourierOp (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ)
    (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G))
    (hT : ∀ (f : Lp ℂ 2 (haarProb G)) (i : ι),
      (models i).fourierOp (T f) = σ i ∘L (models i).fourierOp f) :
    T = peterWeylMultiplier h hσ :=
  ContinuousLinearMap.ext fun f ↦ eq_of_fourierOp_eq_l2 h fun i ↦ by
    rw [hT f i, fourierOp_peterWeylMultiplier]

/-- Sharp noncommutative Peter–Weyl `L²`-multiplier characterization: `IsBoundedMultiplier σ` holds
if and only if there exists a continuous linear operator `T` on `Lp ℂ 2 (haarProb G)` satisfying
`(models i).fourierOp (T f) = σ i ∘L (models i).fourierOp f` for all `f` and `i`. -/
theorem isBoundedMultiplier_iff_exists_clm (h : IsIrrepSkeleton models)
    (σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    IsBoundedMultiplier σ ↔
      ∃ T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G),
        ∀ (f : Lp ℂ 2 (haarProb G)) (i : ι),
          (models i).fourierOp (T f) = σ i ∘L (models i).fourierOp f :=
  ⟨fun hσ ↦ ⟨peterWeylMultiplier h hσ, fourierOp_peterWeylMultiplier h hσ⟩,
    fun ⟨T, hT⟩ ↦ isBoundedMultiplier_of_fourierOp_clm h T hT⟩

/-- Unique realization form of the Peter–Weyl `L²`-multiplier theorem. -/
theorem isBoundedMultiplier_iff_existsUnique_clm (h : IsIrrepSkeleton models)
    (σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    IsBoundedMultiplier σ ↔
      ∃! T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G),
        ∀ (f : Lp ℂ 2 (haarProb G)) (i : ι),
          (models i).fourierOp (T f) = σ i ∘L (models i).fourierOp f :=
  ⟨fun hσ ↦ ⟨peterWeylMultiplier h hσ, fourierOp_peterWeylMultiplier h hσ,
    fun T hT ↦ eq_peterWeylMultiplier_of_fourierOp h hσ T hT⟩,
    fun ⟨T, hT, _⟩ ↦ isBoundedMultiplier_of_fourierOp_clm h T hT⟩

/-- Exact operator norm of a Peter–Weyl `L²`-multiplier:
`‖peterWeylMultiplier h hσ‖ = ⨆ i, ‖σ i‖`. -/
theorem norm_peterWeylMultiplier (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) :
    ‖peterWeylMultiplier h hσ‖ = ⨆ i, ‖σ i‖ := by
  have : Nonempty ι := h.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsup_nn : 0 ≤ ⨆ i, ‖σ i‖ := (norm_nonneg (σ i₀)).trans (le_ciSup hσ i₀)
  refine le_antisymm ?_
    (ciSup_le (norm_symbol_le_of_fourierOp_clm h _ (fourierOp_peterWeylMultiplier h hσ)))
  refine (peterWeylMultiplier h hσ).opNorm_le_bound hsup_nn fun f ↦ ?_
  have hnorm_eq : ‖peterWeylMultiplier h hσ f‖ =
      ‖multiplierTraceCLM h hσ (fourierTraceEquiv h f)‖ := by
    simp [peterWeylMultiplier]
  have htr_le : ‖multiplierTraceCLM h hσ‖ ≤ ⨆ i, ‖σ i‖ := by
    dsimp only [multiplierTraceCLM]
    exact LinearMap.mkContinuous_norm_le _ hsup_nn _
  rw [hnorm_eq]
  exact ((multiplierTraceCLM h hσ).le_opNorm (fourierTraceEquiv h f)).trans
    ((mul_le_mul_of_nonneg_right htr_le (norm_nonneg _)).trans_eq
      (by rw [(fourierTraceEquiv h).norm_map]))

/-- Left-translation equivariance of `peterWeylMultiplier`:
`peterWeylMultiplier h hσ (leftRegularLp ℂ G g f) =
leftRegularLp ℂ G g (peterWeylMultiplier h hσ f)`. -/
theorem peterWeylMultiplier_leftRegularLp (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) (g : G) (f : Lp ℂ 2 (haarProb G)) :
    peterWeylMultiplier h hσ (leftRegularLp ℂ G g f) =
      leftRegularLp ℂ G g (peterWeylMultiplier h hσ f) :=
  eq_of_fourierOp_eq_l2 h fun i ↦ by
    rw [fourierOp_peterWeylMultiplier, IrrepModel.fourierOp_leftRegularLp,
      IrrepModel.fourierOp_leftRegularLp, fourierOp_peterWeylMultiplier,
      ContinuousLinearMap.comp_assoc]

/-- Composition of Peter–Weyl `L²`-multipliers corresponds to pointwise symbol composition. -/
theorem peterWeylMultiplier_comp (h : IsIrrepSkeleton models)
    {σ₁ σ₂ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (h₁ : IsBoundedMultiplier σ₁) (h₂ : IsBoundedMultiplier σ₂) :
    peterWeylMultiplier h (h₁.comp h₂) =
      peterWeylMultiplier h h₁ ∘L peterWeylMultiplier h h₂ :=
  (eq_peterWeylMultiplier_of_fourierOp h (h₁.comp h₂) _ fun f i ↦ by
    rw [ContinuousLinearMap.comp_apply, fourierOp_peterWeylMultiplier,
      fourierOp_peterWeylMultiplier, ContinuousLinearMap.comp_assoc]).symm

/-- Hilbert-space adjoint of `peterWeylMultiplier` corresponds to the pointwise adjoint symbol. -/
theorem adjoint_peterWeylMultiplier (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) :
    (peterWeylMultiplier h hσ).adjoint = peterWeylMultiplier h hσ.adjoint := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← tsum_trace_adjoint_fourierOp h,
    ← tsum_trace_adjoint_fourierOp h]
  refine tsum_congr fun i ↦ ?_
  rw [fourierOp_peterWeylMultiplier, fourierOp_peterWeylMultiplier,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

/-- Action of `peterWeylMultiplier` on `ContinuousMap.toLp` of `fourierSynthesis`. -/
theorem peterWeylMultiplier_toLp_fourierSynthesis (h : IsIrrepSkeleton models)
    {σ : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)}
    (hσ : IsBoundedMultiplier σ) (S : Finset ι)
    (F : ∀ i : ι, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    peterWeylMultiplier h hσ (ContinuousMap.toLp 2 (haarProb G) ℂ (fourierSynthesis models S F)) =
      ContinuousMap.toLp 2 (haarProb G) ℂ (fourierSynthesis models S fun i ↦ σ i ∘L F i) := by
  classical
  refine eq_of_fourierOp_eq_l2 h fun i ↦ ?_
  rw [fourierOp_peterWeylMultiplier,
    (models i).fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) _),
    fourierOp_fourierSynthesis h,
    (models i).fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) _),
    fourierOp_fourierSynthesis h]
  by_cases hi : i ∈ S <;> simp [hi]

end MultiplierConstruction

section CircleMultiplierWitnesses

/-- Positive `[Nontrivial]` witness on the circle skeleton `fourierIrrepModel T`: the decaying
symbol `k ↦ (|k| + 1)⁻¹ • id` satisfies `IsBoundedMultiplier`. -/
theorem isBoundedMultiplier_fourierIrrepModel_inv_natAbs_succ (T : ℝ) :
    IsBoundedMultiplier (models := fourierIrrepModel T)
      (fun k : ℤ ↦ (((k.natAbs + 1 : ℕ) : ℂ)⁻¹) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (fourierIrrepModel T k).dim))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  have : Nontrivial (EuclideanSpace ℂ (Fin (fourierIrrepModel T k).dim)) :=
    (fourierIrrepModel T k).isIrreducible.nontrivial
  rw [norm_smul, norm_inv, RCLike.norm_natCast, ContinuousLinearMap.norm_id, mul_one]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k.natAbs)

/-- Negative `[Nontrivial]` witness on the circle skeleton `fourierIrrepModel T`: the unbounded
differential symbol `k ↦ (k : ℂ) • id` fails `IsBoundedMultiplier`. -/
theorem not_isBoundedMultiplier_fourierIrrepModel_intCast (T : ℝ) :
    ¬ IsBoundedMultiplier (models := fourierIrrepModel T)
      (fun k : ℤ ↦ (k : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (fourierIrrepModel T k).dim))) := by
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hle := hB ⟨(k : ℤ), rfl⟩
  dsimp only at hle
  have : Nontrivial (EuclideanSpace ℂ (Fin (fourierIrrepModel T (k : ℤ)).dim)) :=
    (fourierIrrepModel T (k : ℤ)).isIrreducible.nontrivial
  rw [norm_smul, Int.cast_natCast, RCLike.norm_natCast, ContinuousLinearMap.norm_id,
    mul_one] at hle
  linarith

end CircleMultiplierWitnesses

end PeterWeylMultipliers

end TauCeti
