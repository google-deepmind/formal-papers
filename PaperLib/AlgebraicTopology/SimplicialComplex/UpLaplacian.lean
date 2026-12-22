module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Simplicial Up-Laplacians and Second Spectral Moments

Weighted and unweighted simplicial up-Laplacians `L_d^{\mathrm{up},(w)}(K) = ∂_d^{(w)} (∂_d^{(w)})*`
on real `ℓ²`-chain spaces `ℋ_d(K)` of finite abstract simplicial complexes, relation to Eckmann's
full Hodge Laplacian, standard cell orthonormal bases `hilbertOrthonormalBasis`, positivity,
self-adjointness, diagonal entries via combinatorial up-degrees, and exact closed-form combinatorial
trace and second-moment formulas in terms of `(d + 1)`-cell counts and ridge-adjacent pairs.

## Main declarations

- `AbstractSimplicialComplex.upLaplacian`, `AbstractSimplicialComplex.upLaplacian_def`,
  `AbstractSimplicialComplex.unitUpLaplacian`, `AbstractSimplicialComplex.unitUpLaplacian_def`,
  `AbstractSimplicialComplex.hodgeLaplacian_zero_eq_upLaplacian`,
  `AbstractSimplicialComplex.hodgeLaplacian_succ_eq_upLaplacian_add`.
- `AbstractSimplicialComplex.isPositive_upLaplacian`,
  `AbstractSimplicialComplex.isSelfAdjoint_upLaplacian`,
  `AbstractSimplicialComplex.isSymmetric_upLaplacian`,
  `AbstractSimplicialComplex.inner_upLaplacian_self`,
  `AbstractSimplicialComplex.inner_unitUpLaplacian_hilbertBasis`.
- `AbstractSimplicialComplex.hilbertOrthonormalBasis`,
  `AbstractSimplicialComplex.hilbertOrthonormalBasis_apply`,
  `AbstractSimplicialComplex.finrank_hilbertChain`,
  `AbstractSimplicialComplex.ridgeAdjacentCellPairs`,
  `AbstractSimplicialComplex.eigenvalues_unitUpLaplacian_nonneg`,
  `AbstractSimplicialComplex.sum_eigenvalues_unitUpLaplacian`,
  `AbstractSimplicialComplex.sum_posEigenvalues_unitUpLaplacian`,
  `AbstractSimplicialComplex.sum_eigenvalues_sq_unitUpLaplacian`,
  `AbstractSimplicialComplex.sum_posEigenvalues_sq_unitUpLaplacian`.
- `AbstractSimplicialComplex.sum_posEigenvalues_sq_unitUpLaplacian_top_fin_three_one` and
  hollow-triangle / filled-triangle second-moment witnesses on `Fin 3`.

## References

* Vinayak Gupta, *Stability of Shifted Complexes via the Second-Moment Defect of the
  Up-Laplacian*, arXiv:2608.15358 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace AbstractSimplicialComplex

/-- Canonical `Fintype` instance on `d`-cells of any abstract simplicial complex with finitely
many faces. -/
instance instFintypeRealizationCell {ι : Type u} (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (d : ℕ) : Fintype (K.RealizationCell d) :=
  Fintype.ofFinite _

/-! ### 1. Weighted and unweighted simplicial up-Laplacians -/

section UpLaplacianDefs

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- The weighted `d`-dimensional simplicial up-Laplacian
`L_d^{\mathrm{up},(w)}(K) = ∂_d^{(w)} ∘ (∂_d^{(w)})* : ℋ_d(K) →L[ℝ] ℋ_d(K)` for a positive
simplicial weight `w`. -/
def upLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (d : ℕ) :
    K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  K.weightedBoundary hw d ∘L ContinuousLinearMap.adjoint (K.weightedBoundary hw d)

/-- Definitional equation for `AbstractSimplicialComplex.upLaplacian`. -/
theorem upLaplacian_def {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (d : ℕ) :
    K.upLaplacian hw d =
      K.weightedBoundary hw d ∘L ContinuousLinearMap.adjoint (K.weightedBoundary hw d) := rfl

/-- The unweighted (unit-weight) `d`-dimensional simplicial up-Laplacian
`L_d^{\mathrm{up}}(K) = ∂_d ∘ ∂_d* : ℋ_d(K) →L[ℝ] ℋ_d(K)`. -/
def unitUpLaplacian (d : ℕ) : K.HilbertChain d →L[ℝ] K.HilbertChain d :=
  K.upLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight d

/-- Definitional equation for `AbstractSimplicialComplex.unitUpLaplacian`. -/
theorem unitUpLaplacian_def (d : ℕ) :
    K.unitUpLaplacian d =
      K.upLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight d := rfl

/-- In degree `0`, Eckmann's weighted Hodge Laplacian equals the weighted up-Laplacian. -/
theorem hodgeLaplacian_zero_eq_upLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) :
    K.hodgeLaplacian hw 0 = K.upLaplacian hw 0 := by
  rw [K.hodgeLaplacian_zero hw, upLaplacian_def]

/-- In positive degree `d + 1`, Eckmann's weighted Hodge Laplacian splits into the up-Laplacian
and the down-Laplacian. -/
theorem hodgeLaplacian_succ_eq_upLaplacian_add {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (d : ℕ) :
    K.hodgeLaplacian hw (d + 1) =
      K.upLaplacian hw (d + 1) +
        ContinuousLinearMap.adjoint (K.weightedBoundary hw d) ∘L K.weightedBoundary hw d := by
  rw [K.hodgeLaplacian_succ hw d, upLaplacian_def]

/-- The weighted simplicial up-Laplacian `L_d^{\mathrm{up},(w)}` is a positive operator. -/
theorem isPositive_upLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (d : ℕ) : (K.upLaplacian hw d).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (K.weightedBoundary hw d)

/-- The weighted simplicial up-Laplacian `L_d^{\mathrm{up},(w)}` is self-adjoint. -/
theorem isSelfAdjoint_upLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (d : ℕ) : IsSelfAdjoint (K.upLaplacian hw d) :=
  (K.isPositive_upLaplacian hw d).isSelfAdjoint

/-- As a linear endomorphism of `ℋ_d(K)`, `L_d^{\mathrm{up},(w)}` is symmetric. -/
theorem isSymmetric_upLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (d : ℕ) :
    (K.upLaplacian hw d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (K.isSelfAdjoint_upLaplacian hw d)

/-- Quadratic form of the weighted up-Laplacian:
`⟪L_d^{\mathrm{up},(w)} x, x⟫ = ‖(∂_d^{(w)})* x‖^2`. -/
theorem inner_upLaplacian_self {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (d : ℕ) (x : K.HilbertChain d) :
    ⟪K.upLaplacian hw d x, x⟫_ℝ =
      ‖ContinuousLinearMap.adjoint (K.weightedBoundary hw d) x‖ ^ 2 := by
  rw [upLaplacian_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

private lemma norm_sq_unit_weightedBoundary_cell (d : ℕ) (F : K.RealizationCell (d + 1)) :
    ‖K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
        (K.hilbertBasis (d + 1) F)‖ ^ 2 =
      ((d + 2 : ℕ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, K.weightedBoundary_hilbertBasis]
  simp only [unitSimplicialWeight_apply, div_one, Real.sqrt_one, mul_one]
  rw [inner_sum]
  have hterm : ∀ j : Fin (d + 2),
      ⟪∑ i : Fin (d + 2), (-1 : ℝ) ^ (i : ℕ) • K.hilbertBasis d (F.face i),
        (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis d (F.face j)⟫_ℝ = 1 := by
    intro j
    rw [sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_left,
        K.hilbertBasis_apply_self, mul_one, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro i _ hij
      have hne : F.face j ≠ F.face i := fun h ↦ hij (F.face_injective h.symm)
      rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_right,
        K.hilbertBasis_apply_of_ne d hne]
      ring
    · simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one]

/-- Diagonal matrix entry of the unweighted up-Laplacian on standard basis vectors:
`⟪L_d^{\mathrm{up}} e_c, e_c⟫ = \deg_{\mathrm{up}}(c)`. -/
theorem inner_unitUpLaplacian_hilbertBasis (d : ℕ) (c : K.RealizationCell d) :
    ⟪K.unitUpLaplacian d (K.hilbertBasis d c), K.hilbertBasis d c⟫_ℝ = (K.upDegree d c : ℝ) := by
  rw [unitUpLaplacian_def]
  have h0 : ⟪K.upLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight d (K.hilbertBasis d c),
      K.hilbertBasis d c⟫_ℝ =
      ⟪K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight d (K.hilbertBasis d c),
        K.hilbertBasis d c⟫_ℝ -
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
          (K.hilbertBasis d c)‖ ^ 2 := by
    rw [K.inner_upLaplacian_self, K.inner_hodgeLaplacian_self]
    ring
  rw [h0]
  cases d with
  | zero =>
    rw [K.inner_unit_hodgeLaplacian_zero_hilbertBasis c, K.weightedOutBoundary_zero,
      zero_apply, norm_zero, zero_pow two_ne_zero, sub_zero]
  | succ m =>
    rw [K.inner_unit_hodgeLaplacian_succ_hilbertBasis m c]
    have hnorm : ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight (m + 1)
        (K.hilbertBasis (m + 1) c)‖ ^ 2 = ((m + 2 : ℕ) : ℝ) := by
      change ‖K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m
        (K.hilbertBasis (m + 1) c)‖ ^ 2 = ((m + 2 : ℕ) : ℝ)
      exact K.norm_sq_unit_weightedBoundary_cell m c
    rw [hnorm]
    push_cast
    ring

/-- The unweighted simplicial up-Laplacian `L_d^{\mathrm{up}}` is a positive operator. -/
theorem isPositive_unitUpLaplacian (d : ℕ) : (K.unitUpLaplacian d).IsPositive :=
  K.isPositive_upLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight d

/-- The unweighted simplicial up-Laplacian `L_d^{\mathrm{up}}` is self-adjoint. -/
theorem isSelfAdjoint_unitUpLaplacian (d : ℕ) : IsSelfAdjoint (K.unitUpLaplacian d) :=
  K.isSelfAdjoint_upLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight d

/-- As a linear endomorphism of `ℋ_d(K)`, `L_d^{\mathrm{up}}` is symmetric. -/
theorem isSymmetric_unitUpLaplacian (d : ℕ) :
    (K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d).IsSymmetric :=
  K.isSymmetric_upLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight d

end UpLaplacianDefs

/-! ### 2. Standard cell orthonormal basis and spectral moments of the up-Laplacian -/

section SpectralMoments

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- The standard orthonormal basis of `K.HilbertChain d` indexed by `d`-cells `K.RealizationCell d`,
whose `c`-th vector is `K.hilbertBasis d c`. -/
def hilbertOrthonormalBasis (d : ℕ) :
    OrthonormalBasis (K.RealizationCell d) ℝ (K.HilbertChain d) :=
  (HilbertBasis.mkOfOrthogonalEqBot (v := K.hilbertBasis d)
    (by
      rw [orthonormal_iff_ite]
      intro c₁ c₂
      rw [K.inner_hilbertBasis_left]
      split_ifs with h
      · subst h; exact K.hilbertBasis_apply_self d c₁
      · exact K.hilbertBasis_apply_of_ne d h)
    (by
      rw [eq_bot_iff]
      intro x hx
      ext c
      rw [Submodule.mem_orthogonal] at hx
      have h0 := hx (K.hilbertBasis d c) (Submodule.subset_span ⟨c, rfl⟩)
      rw [K.inner_hilbertBasis_left] at h0
      simpa using h0)).toOrthonormalBasis

/-- The `c`-th vector of `K.hilbertOrthonormalBasis d` is `K.hilbertBasis d c`. -/
@[simp, grind =]
theorem hilbertOrthonormalBasis_apply (d : ℕ) (c : K.RealizationCell d) :
    K.hilbertOrthonormalBasis d c = K.hilbertBasis d c := by
  rw [hilbertOrthonormalBasis, HilbertBasis.coe_toOrthonormalBasis,
    HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Coordinates of a chain `x ∈ ℋ_d(K)` in `K.hilbertOrthonormalBasis d` equal `x c`. -/
@[simp, grind =]
theorem hilbertOrthonormalBasis_repr_apply (d : ℕ) (x : K.HilbertChain d)
    (c : K.RealizationCell d) :
    (K.hilbertOrthonormalBasis d).repr x c = x c := by
  rw [(K.hilbertOrthonormalBasis d).repr_apply_apply, hilbertOrthonormalBasis_apply,
    K.inner_hilbertBasis_left]

/-- The real vector space dimension of `K.HilbertChain d` equals
`Fintype.card (K.RealizationCell d)`. -/
theorem finrank_hilbertChain (d : ℕ) :
    Module.finrank ℝ (K.HilbertChain d) = Fintype.card (K.RealizationCell d) :=
  Module.finrank_eq_card_basis (K.hilbertOrthonormalBasis d).toBasis

/-- Unordered pairs `{c₁, c₂}` of distinct `(d + 1)`-cells of `K` sharing a `d`-dimensional ridge
(`(c₁.1.1 ∩ c₂.1.1).card = d + 1`). -/
def ridgeAdjacentCellPairs (d : ℕ) :
    Finset (Finset (K.RealizationCell (d + 1))) :=
  (Finset.univ.powersetCard 2).filter fun P ↦
    ∃ c₁ ∈ P, ∃ c₂ ∈ P, c₁ ≠ c₂ ∧ (c₁.val.val ∩ c₂.val.val).card = d + 1

/-- Definitional equation for `AbstractSimplicialComplex.ridgeAdjacentCellPairs`. -/
theorem ridgeAdjacentCellPairs_def (d : ℕ) :
    K.ridgeAdjacentCellPairs d =
      (Finset.univ.powersetCard 2).filter fun P ↦
        ∃ c₁ ∈ P, ∃ c₂ ∈ P, c₁ ≠ c₂ ∧ (c₁.val.val ∩ c₂.val.val).card = d + 1 := rfl

/-- Every eigenvalue of `K.unitUpLaplacian d` is nonnegative. -/
theorem eigenvalues_unitUpLaplacian_nonneg (d : ℕ)
    (i : Fin (Fintype.card (K.RealizationCell d))) :
    0 ≤ (K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i := by
  refine eigenvalue_nonneg_of_nonneg
    ((K.isSymmetric_unitUpLaplacian d).hasEigenvalue_eigenvalues (K.finrank_hilbertChain d) i)
    fun x ↦ ?_
  rw [RCLike.re_to_real, real_inner_comm]
  change 0 ≤ ⟪K.unitUpLaplacian d x, x⟫_ℝ
  rw [unitUpLaplacian_def, K.inner_upLaplacian_self]
  exact sq_nonneg _

private lemma inner_unit_weightedBoundary_sq_eq (d : ℕ)
    (c : K.RealizationCell d) (F : K.RealizationCell (d + 1)) :
    ⟪K.hilbertBasis d c,
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
        (K.hilbertBasis (d + 1) F)⟫_ℝ ^ 2 =
      if c.val.val ⊆ F.val.val then 1 else 0 := by
  rw [K.weightedBoundary_hilbertBasis]
  simp only [unitSimplicialWeight_apply, div_one, Real.sqrt_one, mul_one]
  rw [K.inner_hilbertBasis_left, FunLike.coe_sum, Finset.sum_apply]
  by_cases hsub : c.val.val ⊆ F.val.val
  · rw [ite_eq_left hsub]
    obtain ⟨j, rfl⟩ := (F.exists_face_eq_iff_subset c).mpr hsub
    rw [Finset.sum_eq_single j]
    · simp only [FunLike.coe_smul, Pi.smul_apply, K.hilbertBasis_apply_self, smul_eq_mul, mul_one]
      rw [← pow_mul, mul_comm _ 2, pow_mul]
      norm_num
    · intro i _ hij
      have hne : F.face j ≠ F.face i := fun h ↦ hij (F.face_injective h.symm)
      simp [hne]
    · simp
  · rw [ite_eq_right hsub, Finset.sum_eq_zero]
    · norm_num
    · intro j _
      have hne : c ≠ F.face j := fun h ↦ hsub (h ▸ F.face_val_subset j)
      simp [hne]

/-- First spectral moment of `K.unitUpLaplacian d`: the sum of all eigenvalues of
`L_d^{\mathrm{up}}(K)` equals `(d + 2) * Fintype.card (K.RealizationCell (d + 1))`. -/
theorem sum_eigenvalues_unitUpLaplacian (d : ℕ) :
    ∑ i : Fin (Fintype.card (K.RealizationCell d)),
      (K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i =
      ((d + 2 : ℕ) : ℝ) * (Fintype.card (K.RealizationCell (d + 1)) : ℝ) := by
  let T := (K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d)
  have hT := K.isSymmetric_unitUpLaplacian d
  have hn := K.finrank_hilbertChain d
  rw [← hT.re_trace_eq_sum_eigenvalues hn, RCLike.re_to_real,
    LinearMap.trace_eq_sum_inner T (K.hilbertOrthonormalBasis d)]
  have hterm : ∀ σ : K.RealizationCell d,
      ⟪(K.hilbertOrthonormalBasis d) σ, T ((K.hilbertOrthonormalBasis d) σ)⟫_ℝ =
        ∑ F : K.RealizationCell (d + 1),
          ⟪K.hilbertBasis d σ,
            K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
              (K.hilbertBasis (d + 1) F)⟫_ℝ ^ 2 := by
    intro σ
    rw [hilbertOrthonormalBasis_apply]
    change ⟪K.hilbertBasis d σ,
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
        (ContinuousLinearMap.adjoint
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d)
          (K.hilbertBasis d σ))⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ← (K.hilbertOrthonormalBasis (d + 1)).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [hilbertOrthonormalBasis_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (K.weightedBoundary _ d (K.hilbertBasis (d + 1) F)) (K.hilbertBasis d σ),
      sq]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_comm]
  have hcol : ∀ F : K.RealizationCell (d + 1),
      ∑ σ : K.RealizationCell d,
        ⟪K.hilbertBasis d σ,
          K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
            (K.hilbertBasis (d + 1) F)⟫_ℝ ^ 2 =
        ((d + 2 : ℕ) : ℝ) := by
    intro F
    have hparseval := (K.hilbertOrthonormalBasis d).sum_inner_mul_inner
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
        (K.hilbertBasis (d + 1) F))
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
        (K.hilbertBasis (d + 1) F))
    rw [real_inner_self_eq_norm_sq, norm_sq_unit_weightedBoundary_cell] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hilbertOrthonormalBasis_apply, real_inner_comm, sq]
  rw [Finset.sum_congr rfl fun F _ ↦ hcol F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm]

/-- First spectral moment restricted to strictly positive eigenvalues of `K.unitUpLaplacian d`. -/
theorem sum_posEigenvalues_unitUpLaplacian (d : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (K.RealizationCell d)) ↦
        0 < (K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i),
      (K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i =
      ((d + 2 : ℕ) : ℝ) * (Fintype.card (K.RealizationCell (d + 1)) : ℝ) := by
  rw [← K.sum_eigenvalues_unitUpLaplacian d]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  exact le_antisymm hi (K.eigenvalues_unitUpLaplacian_nonneg d i)

private lemma inner_unit_weightedBoundary_distinct_sq (d : ℕ)
    {F G : K.RealizationCell (d + 1)} (hFG : F ≠ G) :
    ⟪K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
        (K.hilbertBasis (d + 1) F),
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
        (K.hilbertBasis (d + 1) G)⟫_ℝ ^ 2 =
      if (F.val.val ∩ G.val.val).card = d + 1 then 1 else 0 := by
  let bd := K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
  have hparseval : ⟪bd (K.hilbertBasis (d + 1) F), bd (K.hilbertBasis (d + 1) G)⟫_ℝ =
      ∑ σ : K.RealizationCell d,
        ⟪bd (K.hilbertBasis (d + 1) F), K.hilbertBasis d σ⟫_ℝ *
          ⟪K.hilbertBasis d σ, bd (K.hilbertBasis (d + 1) G)⟫_ℝ := by
    simpa [hilbertOrthonormalBasis_apply] using
      ((K.hilbertOrthonormalBasis d).sum_inner_mul_inner
        (bd (K.hilbertBasis (d + 1) F)) (bd (K.hilbertBasis (d + 1) G))).symm
  by_cases hinter : (F.val.val ∩ G.val.val).card = d + 1
  · rw [ite_eq_left hinter, hparseval]
    have hmemK : F.val.val ∩ G.val.val ∈ K := by
      have hne : (F.val.val ∩ G.val.val).Nonempty := Finset.card_pos.mp (by omega)
      exact K.isRelLowerSet_faces.mem_of_le F.val.property Finset.inter_subset_left hne
    let σ₀ : K.RealizationCell d := ⟨⟨F.val.val ∩ G.val.val, hmemK⟩, hinter⟩
    rw [Finset.sum_eq_single σ₀]
    · have h1 : ⟪K.hilbertBasis d σ₀, bd (K.hilbertBasis (d + 1) F)⟫_ℝ ^ 2 = 1 := by
        rw [inner_unit_weightedBoundary_sq_eq]
        exact ite_eq_left Finset.inter_subset_left
      have h2 : ⟪K.hilbertBasis d σ₀, bd (K.hilbertBasis (d + 1) G)⟫_ℝ ^ 2 = 1 := by
        rw [inner_unit_weightedBoundary_sq_eq]
        exact ite_eq_left Finset.inter_subset_right
      have h1' : ⟪bd (K.hilbertBasis (d + 1) F), K.hilbertBasis d σ₀⟫_ℝ ^ 2 = 1 := by
        rw [real_inner_comm]
        exact h1
      rw [mul_pow, h1', h2, one_mul]
    · intro σ _ hne
      have hnot : ¬ (σ.val.val ⊆ F.val.val ∧ σ.val.val ⊆ G.val.val) := by
        rintro ⟨hσF, hσG⟩
        apply hne
        exact RealizationCell.ext (Finset.eq_of_subset_of_card_le
          (Finset.subset_inter hσF hσG) (by rw [σ.property, hinter]))
      rw [not_and_or] at hnot
      rcases hnot with hnotF | hnotG
      · have hzero : ⟪K.hilbertBasis d σ, bd (K.hilbertBasis (d + 1) F)⟫_ℝ = 0 := by
          rw [← sq_eq_zero_iff, inner_unit_weightedBoundary_sq_eq, ite_eq_right hnotF]
        rw [real_inner_comm, hzero, zero_mul]
      · have hzero : ⟪K.hilbertBasis d σ, bd (K.hilbertBasis (d + 1) G)⟫_ℝ = 0 := by
          rw [← sq_eq_zero_iff, inner_unit_weightedBoundary_sq_eq, ite_eq_right hnotG]
        rw [hzero, mul_zero]
    · simp
  · rw [ite_eq_right hinter, hparseval]
    have hsum0 : ∑ σ : K.RealizationCell d,
        ⟪bd (K.hilbertBasis (d + 1) F), K.hilbertBasis d σ⟫_ℝ *
          ⟪K.hilbertBasis d σ, bd (K.hilbertBasis (d + 1) G)⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hlt : (F.val.val ∩ G.val.val).card < d + 1 := by
        have hle : (F.val.val ∩ G.val.val).card ≤ d + 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq F.property
        have hne12 : (F.val.val ∩ G.val.val).card ≠ d + 2 := by
          intro heq
          apply hFG
          have h1 : F.val.val ∩ G.val.val = F.val.val :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [F.property, heq])
          have h2 : F.val.val ∩ G.val.val = G.val.val :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [G.property, heq])
          exact RealizationCell.ext (h1.symm.trans h2)
        omega
      have hnot : ¬ (σ.val.val ⊆ F.val.val ∧ σ.val.val ⊆ G.val.val) := by
        rintro ⟨hσF, hσG⟩
        have hcardle := Finset.card_le_card (Finset.subset_inter hσF hσG)
        rw [σ.property] at hcardle
        omega
      rw [not_and_or] at hnot
      rcases hnot with hnotF | hnotG
      · have hzero : ⟪K.hilbertBasis d σ, bd (K.hilbertBasis (d + 1) F)⟫_ℝ = 0 := by
          rw [← sq_eq_zero_iff, inner_unit_weightedBoundary_sq_eq, ite_eq_right hnotF]
        rw [real_inner_comm, hzero, zero_mul]
      · have hzero : ⟪K.hilbertBasis d σ, bd (K.hilbertBasis (d + 1) G)⟫_ℝ = 0 := by
          rw [← sq_eq_zero_iff, inner_unit_weightedBoundary_sq_eq, ite_eq_right hnotG]
        rw [hzero, mul_zero]
    rw [hsum0, zero_pow two_ne_zero]

private lemma card_ordered_ridgeAdjacent_eq_two_mul (d : ℕ) :
    ((Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
        fun p ↦ p.1 ≠ p.2 ∧ (p.1.val.val ∩ p.2.val.val).card = d + 1).card =
      2 * (K.ridgeAdjacentCellPairs d).card := by
  let S := (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
    fun p ↦ p.1 ≠ p.2 ∧ (p.1.val.val ∩ p.2.val.val).card = d + 1
  let f : K.RealizationCell (d + 1) × K.RealizationCell (d + 1) →
      Finset (K.RealizationCell (d + 1)) := fun p ↦ {p.1, p.2}
  have hQ_eq : K.ridgeAdjacentCellPairs d = S.image f := by
    ext P
    simp only [ridgeAdjacentCellPairs_def, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_image, S, Finset.mem_product, Prod.exists, f]
    constructor
    · rintro ⟨hP2, c₁, hc₁, c₂, hc₂, hne, hinter⟩
      refine ⟨c₁, c₂, ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne, hinter⟩, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hP2, Finset.card_pair hne])
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hc₁
      · rw [Finset.mem_singleton.mp hx]; exact hc₂
    · rintro ⟨c₁, c₂, ⟨_, hne, hinter⟩, rfl⟩
      exact ⟨Finset.card_pair hne, c₁, Finset.mem_insert_self _ _,
        c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hinter⟩
  have hfib_eq := Finset.sum_card_fiberwise_eq_card_filter S (S.image f) f
  have hS_filt : S.filter (fun x ↦ f x ∈ S.image f) = S :=
    Finset.filter_true_of_mem fun _ hp ↦ Finset.mem_image_of_mem f hp
  rw [hS_filt] at hfib_eq
  rw [hQ_eq, ← hfib_eq]
  have hsum2 : ∑ P ∈ S.image f, (S.filter fun q ↦ f q = P).card = ∑ _P ∈ S.image f, 2 := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨⟨c₁, c₂⟩, hpS, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hne, hinter⟩ := (Finset.mem_filter.mp hpS).2
    have hfib : (S.filter fun q ↦ f q = f (c₁, c₂)) = {(c₁, c₂), (c₂, c₁)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, f]
      constructor
      · rintro ⟨⟨hxy, _⟩, hset⟩
        have hx : x = c₁ ∨ x = c₂ := by
          have hmem : x ∈ ({c₁, c₂} : Finset (K.RealizationCell (d + 1))) :=
            hset ▸ Finset.mem_insert_self x {y}
          simpa using hmem
        have hy : y = c₁ ∨ y = c₂ := by
          have hmem : y ∈ ({c₁, c₂} : Finset (K.RealizationCell (d + 1))) :=
            hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          simpa using hmem
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hxy rfl).elim
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2]
          exact ⟨⟨hne, hinter⟩, rfl⟩
        · rw [h1, h2]
          exact ⟨⟨hne.symm, Finset.inter_comm c₂.val.val c₁.val.val ▸ hinter⟩, Finset.pair_comm c₂
              c₁⟩
    rw [hfib, Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))]
  rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_sigma_tau_inner_eq (d : ℕ) (u v : K.HilbertChain d) :
    (∑ σ : K.RealizationCell d, ∑ τ : K.RealizationCell d,
        (⟪u, K.hilbertBasis d τ⟫_ℝ * ⟪K.hilbertBasis d τ, v⟫_ℝ) *
          (⟪u, K.hilbertBasis d σ⟫_ℝ * ⟪K.hilbertBasis d σ, v⟫_ℝ)) =
      ⟪u, v⟫_ℝ ^ 2 := by
  have hparseval : ∀ a b : K.HilbertChain d,
      ∑ x : K.RealizationCell d, ⟪a, K.hilbertBasis d x⟫_ℝ * ⟪K.hilbertBasis d x, b⟫_ℝ =
        ⟪a, b⟫_ℝ := by
    intro a b
    simpa [hilbertOrthonormalBasis_apply] using
      (K.hilbertOrthonormalBasis d).sum_inner_mul_inner a b
  calc
    (∑ σ : K.RealizationCell d, ∑ τ : K.RealizationCell d,
        (⟪u, K.hilbertBasis d τ⟫_ℝ * ⟪K.hilbertBasis d τ, v⟫_ℝ) *
          (⟪u, K.hilbertBasis d σ⟫_ℝ * ⟪K.hilbertBasis d σ, v⟫_ℝ))
        = ∑ σ : K.RealizationCell d,
            (∑ τ : K.RealizationCell d, ⟪u, K.hilbertBasis d τ⟫_ℝ * ⟪K.hilbertBasis d τ, v⟫_ℝ) *
              (⟪u, K.hilbertBasis d σ⟫_ℝ * ⟪K.hilbertBasis d σ, v⟫_ℝ) :=
          Finset.sum_congr rfl fun σ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ σ : K.RealizationCell d,
            ⟪u, v⟫_ℝ * (⟪u, K.hilbertBasis d σ⟫_ℝ * ⟪K.hilbertBasis d σ, v⟫_ℝ) := by
          rw [hparseval u v]
    _ = ⟪u, v⟫_ℝ * ∑ σ : K.RealizationCell d,
            ⟪u, K.hilbertBasis d σ⟫_ℝ * ⟪K.hilbertBasis d σ, v⟫_ℝ :=
          (Finset.mul_sum _ _ _).symm
    _ = ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ := by rw [hparseval u v]
    _ = ⟪u, v⟫_ℝ ^ 2 := (sq _).symm

private lemma sum_four_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    (∑ x : α, ∑ y : α, ∑ a : β, ∑ b : β, f x y a b) =
      ∑ a : β, ∑ b : β, ∑ x : α, ∑ y : α, f x y a b := by
  calc
    (∑ x : α, ∑ y : α, ∑ a : β, ∑ b : β, f x y a b)
        = ∑ x : α, ∑ a : β, ∑ y : α, ∑ b : β, f x y a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : α, ∑ a : β, ∑ b : β, ∑ y : α, f x y a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : β, ∑ x : α, ∑ b : β, ∑ y : α, f x y a b := Finset.sum_comm
    _ = ∑ a : β, ∑ b : β, ∑ x : α, ∑ y : α, f x y a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Second spectral moment of `K.unitUpLaplacian d`: the sum of squares of all eigenvalues of
`L_d^{\mathrm{up}}(K)` equals
`(d + 2)^2 * Fintype.card (K.RealizationCell (d + 1)) + 2 * (K.ridgeAdjacentCellPairs d).card`.
-/
theorem sum_eigenvalues_sq_unitUpLaplacian (d : ℕ) :
    ∑ i : Fin (Fintype.card (K.RealizationCell d)),
      ((K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i) ^ 2 =
      ((d + 2 : ℕ) : ℝ) ^ 2 * (Fintype.card (K.RealizationCell (d + 1)) : ℝ) +
        2 * ((K.ridgeAdjacentCellPairs d).card : ℝ) := by
  let bd := K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight d
  let T2 : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d :=
    (K.unitUpLaplacian d ∘L K.unitUpLaplacian d).toLinearMap
  have hT := K.isSymmetric_unitUpLaplacian d
  have hn := K.finrank_hilbertChain d
  have htr_eig : T2.trace ℝ (K.HilbertChain d) =
      ∑ i : Fin (Fintype.card (K.RealizationCell d)),
        (hT.eigenvalues hn i) ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner T2 (hT.eigenvectorBasis hn)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : (K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d)
        ((hT.eigenvectorBasis hn) i) =
        (hT.eigenvalues hn i) • (hT.eigenvectorBasis hn) i :=
      hT.apply_eigenvectorBasis hn i
    change ⟪(hT.eigenvectorBasis hn) i,
      (K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d)
        ((K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d)
          ((hT.eigenvectorBasis hn) i))⟫_ℝ = _
    have hnorm1 : ⟪(hT.eigenvectorBasis hn) i, (hT.eigenvectorBasis hn) i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (hT.eigenvectorBasis hn).orthonormal.1 i, one_pow]
    rw [happly, map_smul, happly, real_inner_smul_right, real_inner_smul_right, hnorm1, mul_one, sq]
  have htr_cell : T2.trace ℝ (K.HilbertChain d) =
      ∑ F : K.RealizationCell (d + 1), ∑ G : K.RealizationCell (d + 1),
        ⟪bd (K.hilbertBasis (d + 1) F), bd (K.hilbertBasis (d + 1) G)⟫_ℝ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner T2 (K.hilbertOrthonormalBasis d)]
    have hdiag : ∀ σ : K.RealizationCell d,
        ⟪(K.hilbertOrthonormalBasis d) σ, T2 ((K.hilbertOrthonormalBasis d) σ)⟫_ℝ =
          ∑ τ : K.RealizationCell d,
            ⟪K.hilbertBasis d τ, K.unitUpLaplacian d (K.hilbertBasis d σ)⟫_ℝ ^ 2 := by
      intro σ
      rw [hilbertOrthonormalBasis_apply]
      change ⟪K.hilbertBasis d σ,
        (K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d)
          (K.unitUpLaplacian d (K.hilbertBasis d σ))⟫_ℝ = _
      have hsym : ⟪K.hilbertBasis d σ,
          (K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d)
            (K.unitUpLaplacian d (K.hilbertBasis d σ))⟫_ℝ =
          ⟪(K.unitUpLaplacian d : K.HilbertChain d →ₗ[ℝ] K.HilbertChain d) (K.hilbertBasis d σ),
            K.unitUpLaplacian d (K.hilbertBasis d σ)⟫_ℝ :=
        (hT (K.hilbertBasis d σ) (K.unitUpLaplacian d (K.hilbertBasis d σ))).symm
      rw [hsym, ← (K.hilbertOrthonormalBasis d).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hilbertOrthonormalBasis_apply]
      change ⟪K.unitUpLaplacian d (K.hilbertBasis d σ), K.hilbertBasis d τ⟫_ℝ *
          ⟪K.hilbertBasis d τ, K.unitUpLaplacian d (K.hilbertBasis d σ)⟫_ℝ = _
      rw [real_inner_comm ((K.unitUpLaplacian d) (K.hilbertBasis d σ)) (K.hilbertBasis d τ), sq]
    rw [Finset.sum_congr rfl fun σ _ ↦ hdiag σ]
    have hentry : ∀ σ τ : K.RealizationCell d,
        ⟪K.hilbertBasis d τ, K.unitUpLaplacian d (K.hilbertBasis d σ)⟫_ℝ ^ 2 =
          ∑ F : K.RealizationCell (d + 1), ∑ G : K.RealizationCell (d + 1),
            (⟪bd (K.hilbertBasis (d + 1) F), K.hilbertBasis d τ⟫_ℝ *
              ⟪K.hilbertBasis d τ, bd (K.hilbertBasis (d + 1) G)⟫_ℝ) *
            (⟪bd (K.hilbertBasis (d + 1) F), K.hilbertBasis d σ⟫_ℝ *
              ⟪K.hilbertBasis d σ, bd (K.hilbertBasis (d + 1) G)⟫_ℝ) := by
      intro σ τ
      have hinner : ⟪K.hilbertBasis d τ, K.unitUpLaplacian d (K.hilbertBasis d σ)⟫_ℝ =
          ∑ F : K.RealizationCell (d + 1),
            ⟪K.hilbertBasis d τ, bd (K.hilbertBasis (d + 1) F)⟫_ℝ *
              ⟪bd (K.hilbertBasis (d + 1) F), K.hilbertBasis d σ⟫_ℝ := by
        change ⟪K.hilbertBasis d τ, bd (ContinuousLinearMap.adjoint bd (K.hilbertBasis d σ))⟫_ℝ = _
        rw [← ContinuousLinearMap.adjoint_inner_left,
          ← (K.hilbertOrthonormalBasis (d + 1)).sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [hilbertOrthonormalBasis_apply, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_right]
      rw [hinner, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [real_inner_comm (K.hilbertBasis d τ) (bd (K.hilbertBasis (d + 1) F)),
        real_inner_comm (bd (K.hilbertBasis (d + 1) G)) (K.hilbertBasis d σ)]
      ring
    simp_rw [hentry]
    rw [sum_four_swap]
    refine Finset.sum_congr rfl fun F _ ↦ Finset.sum_congr rfl fun G _ ↦ ?_
    exact K.sum_sigma_tau_inner_eq d
      (bd (K.hilbertBasis (d + 1) F)) (bd (K.hilbertBasis (d + 1) G))
  rw [← htr_eig, htr_cell]
  have hsplit :
      ∑ F : K.RealizationCell (d + 1), ∑ G : K.RealizationCell (d + 1),
          ⟪bd (K.hilbertBasis (d + 1) F), bd (K.hilbertBasis (d + 1) G)⟫_ℝ ^ 2 =
        (∑ F : K.RealizationCell (d + 1),
          ⟪bd (K.hilbertBasis (d + 1) F), bd (K.hilbertBasis (d + 1) F)⟫_ℝ ^ 2) +
        ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
            fun p ↦ p.1 ≠ p.2,
          ⟪bd (K.hilbertBasis (d + 1) p.1), bd (K.hilbertBasis (d + 1) p.2)⟫_ℝ ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Finset.univ_product_univ]
    have hunion :
        (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
            (fun p ↦ p.1 = p.2) ∪
          (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
            (fun p ↦ p.1 ≠ p.2) =
          Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1))) :=
      Finset.filter_union_filter_not_eq _ _
    have hdisj : Disjoint
        ((Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
          fun p ↦ p.1 = p.2)
        ((Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
          fun p ↦ p.1 ≠ p.2) :=
      Finset.disjoint_filter_filter_not _ _ _
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    congr 1
    symm
    refine Finset.sum_nbij (M := ℝ) (s := Finset.univ)
      (t := (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
        fun p ↦ p.1 = p.2)
      (fun F : K.RealizationCell (d + 1) ↦ (F, F)) ?_ ?_ ?_ ?_
    · intro F _; simp
    · intro F₁ _ F₂ _ h; exact (Prod.mk.inj h).1
    · rintro ⟨F, G⟩ hp
      obtain ⟨_, hFG⟩ := Finset.mem_filter.mp hp
      change F = G at hFG
      rw [hFG]
      exact ⟨G, Finset.mem_univ G, rfl⟩
    · intro F _; rfl
  rw [hsplit]
  have hdiag_sum :
      ∑ F : K.RealizationCell (d + 1),
          ⟪bd (K.hilbertBasis (d + 1) F), bd (K.hilbertBasis (d + 1) F)⟫_ℝ ^ 2 =
        ((d + 2 : ℕ) : ℝ) ^ 2 * (Fintype.card (K.RealizationCell (d + 1)) : ℝ) := by
    have hF : ∀ F : K.RealizationCell (d + 1),
        ⟪bd (K.hilbertBasis (d + 1) F), bd (K.hilbertBasis (d + 1) F)⟫_ℝ ^ 2 =
          ((d + 2 : ℕ) : ℝ) ^ 2 := by
      intro F
      rw [real_inner_self_eq_norm_sq, norm_sq_unit_weightedBoundary_cell]
    rw [Finset.sum_congr rfl fun F _ ↦ hF F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  have hoff_sum :
      ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
          fun p ↦ p.1 ≠ p.2,
        ⟪bd (K.hilbertBasis (d + 1) p.1), bd (K.hilbertBasis (d + 1) p.2)⟫_ℝ ^ 2 =
        2 * ((K.ridgeAdjacentCellPairs d).card : ℝ) := by
    have hterm : ∀ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
        fun p ↦ p.1 ≠ p.2,
        ⟪bd (K.hilbertBasis (d + 1) p.1), bd (K.hilbertBasis (d + 1) p.2)⟫_ℝ ^ 2 =
          if (p.1.val.val ∩ p.2.val.val).card = d + 1 then (1 : ℝ) else 0 := by
      intro p hp
      exact inner_unit_weightedBoundary_distinct_sq K d (Finset.mem_filter.mp hp).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    have hfilt :
        ((Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
            fun p ↦ p.1 ≠ p.2).filter (fun p ↦ (p.1.val.val ∩ p.2.val.val).card = d + 1) =
          (Finset.univ ×ˢ (Finset.univ : Finset (K.RealizationCell (d + 1)))).filter
            fun p ↦ p.1 ≠ p.2 ∧ (p.1.val.val ∩ p.2.val.val).card = d + 1 := by
      ext p; simp only [Finset.mem_filter, and_assoc]
    rw [hfilt, card_ordered_ridgeAdjacent_eq_two_mul K d]
    push_cast
    rfl
  rw [hdiag_sum, hoff_sum]

/-- Second spectral moment restricted to strictly positive eigenvalues of `K.unitUpLaplacian d`. -/
theorem sum_posEigenvalues_sq_unitUpLaplacian (d : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (K.RealizationCell d)) ↦
        0 < (K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i),
      ((K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i) ^ 2 =
      ((d + 2 : ℕ) : ℝ) ^ 2 * (Fintype.card (K.RealizationCell (d + 1)) : ℝ) +
        2 * ((K.ridgeAdjacentCellPairs d).card : ℝ) := by
  rw [← K.sum_eigenvalues_sq_unitUpLaplacian d]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  have h0 : (K.isSymmetric_unitUpLaplacian d).eigenvalues (K.finrank_hilbertChain d) i = 0 :=
    le_antisymm hi (K.eigenvalues_unitUpLaplacian_nonneg d i)
  simp [h0]

end SpectralMoments

/-! ### 3. Nontrivial second-moment witnesses on `Fin 3` -/

section Witnesses

private theorem mem_standardSuccSimplexBoundary_one_of_card_two {σ : Finset (Fin 3)}
    (hcard : σ.card = 2) : σ ∈ standardSuccSimplexBoundary 1 := by
  rw [mem_standardSuccSimplexBoundary_iff]
  refine ⟨Finset.card_pos.mp (by omega), Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ σ, fun h ↦ by
      have hc := congrArg Finset.card h
      rw [hcard, Finset.card_fin] at hc
      omega⟩⟩

private theorem card_realizationCell_standardSuccSimplexBoundary_one_one :
    Fintype.card ((standardSuccSimplexBoundary 1).RealizationCell 1) = 3 := by
  let S : Finset (Finset (Fin 3)) := Finset.univ.powersetCard 2
  let f : (standardSuccSimplexBoundary 1).RealizationCell 1 → S := fun c ↦
    ⟨c.val.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.property⟩⟩
  have hbij : Fintype.card ((standardSuccSimplexBoundary 1).RealizationCell 1) = S.card := by
    refine Fintype.card_of_bijective (f := f)
      ⟨fun a b h ↦ RealizationCell.ext (Subtype.mk.inj h), fun ⟨σ, hσ⟩ ↦ ?_⟩
    have hcard := (Finset.mem_powersetCard.mp hσ).2
    exact ⟨⟨⟨σ, mem_standardSuccSimplexBoundary_one_of_card_two hcard⟩, hcard⟩, rfl⟩
  rw [hbij]
  decide

private theorem card_ridgeAdjacentCellPairs_standardSuccSimplexBoundary_one_zero :
    ((standardSuccSimplexBoundary 1).ridgeAdjacentCellPairs 0).card = 3 := by
  let S : Finset (Finset (Fin 3)) := Finset.univ.powersetCard 2
  let Q : Finset (Finset (Finset (Fin 3))) := (S.powersetCard 2).filter fun P ↦
    ∃ F ∈ P, ∃ G ∈ P, F ≠ G ∧ (F ∩ G).card = 1
  have hbij : ((standardSuccSimplexBoundary 1).ridgeAdjacentCellPairs 0).card = Q.card := by
    refine Finset.card_bij
      (fun (P : Finset ((standardSuccSimplexBoundary 1).RealizationCell 1)) _ ↦
        P.image fun c ↦ c.val.val) ?_ ?_ ?_
    · intro P hP
      simp only [ridgeAdjacentCellPairs_def, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hP
      obtain ⟨hP2, c₁, hc₁, c₂, hc₂, hne, hinter⟩ := hP
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Q]
      have hinj : Function.Injective
          (fun c : (standardSuccSimplexBoundary 1).RealizationCell 1 ↦ c.val.val) :=
        fun a b h ↦ RealizationCell.ext h
      refine ⟨⟨fun F hF ↦ ?_, (Finset.card_image_of_injective P hinj).trans hP2⟩,
        c₁.val.val, Finset.mem_image_of_mem _ hc₁, c₂.val.val, Finset.mem_image_of_mem _ hc₂,
        fun h ↦ hne (RealizationCell.ext h), hinter⟩
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.property⟩
    · intro P₁ _ P₂ _ h
      exact Finset.image_injective (fun a b hab ↦ RealizationCell.ext hab) h
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Q] at hR
      obtain ⟨⟨hRS, hR2⟩, F, hFR, G, hGR, hFG, hinter⟩ := hR
      let P : Finset ((standardSuccSimplexBoundary 1).RealizationCell 1) :=
        Finset.univ.filter fun c ↦ c.val.val ∈ R
      have himg : P.image (fun c ↦ c.val.val) = R := by
        ext X
        simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun hXR ↦ ?_⟩
        · rintro ⟨c, hc, rfl⟩; exact hc
        · have hcard := (Finset.mem_powersetCard.mp (hRS hXR)).2
          exact ⟨⟨⟨X, mem_standardSuccSimplexBoundary_one_of_card_two hcard⟩, hcard⟩, hXR, rfl⟩
      refine ⟨P, ?_, himg⟩
      simp only [ridgeAdjacentCellPairs_def, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hinj : Function.Injective
          (fun c : (standardSuccSimplexBoundary 1).RealizationCell 1 ↦ c.val.val) :=
        fun a b h ↦ RealizationCell.ext h
      have hcardP : P.card = 2 := by
        rw [← Finset.card_image_of_injective P hinj, himg, hR2]
      have hFcard := (Finset.mem_powersetCard.mp (hRS hFR)).2
      have hGcard := (Finset.mem_powersetCard.mp (hRS hGR)).2
      exact ⟨hcardP,
        ⟨⟨F, mem_standardSuccSimplexBoundary_one_of_card_two hFcard⟩, hFcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFR⟩,
        ⟨⟨G, mem_standardSuccSimplexBoundary_one_of_card_two hGcard⟩, hGcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGR⟩,
        fun h ↦ hFG (congrArg (fun c ↦ c.val.val) h), hinter⟩
  rw [hbij]
  decide

/-- Concrete `[Nontrivial]` witness on `Fin 3`: for the hollow triangle
`S¹₃ = standardSuccSimplexBoundary 1`, the second spectral moment of `L_0^{\mathrm{up}}(S¹₃)`
equals `18 = 4 * 3 + 2 * 3`. -/
theorem sum_posEigenvalues_sq_unitUpLaplacian_standardSuccSimplexBoundary_one_zero :
    ∑ i ∈ Finset.univ.filter (fun i :
        Fin (Fintype.card ((standardSuccSimplexBoundary 1).RealizationCell 0)) ↦
        0 < ((standardSuccSimplexBoundary 1).isSymmetric_unitUpLaplacian 0).eigenvalues
          ((standardSuccSimplexBoundary 1).finrank_hilbertChain 0) i),
      (((standardSuccSimplexBoundary 1).isSymmetric_unitUpLaplacian 0).eigenvalues
        ((standardSuccSimplexBoundary 1).finrank_hilbertChain 0) i) ^ 2 = 18 := by
  rw [(standardSuccSimplexBoundary 1).sum_posEigenvalues_sq_unitUpLaplacian 0,
    card_realizationCell_standardSuccSimplexBoundary_one_one,
    card_ridgeAdjacentCellPairs_standardSuccSimplexBoundary_one_zero]
  norm_num

/-- Concrete `[Nontrivial]` witness on `Fin 3`: for the filled `2`-simplex `Δ²₃ = ⊤`, the second
spectral moment of `L_1^{\mathrm{up}}(Δ²₃)` equals `9 = 9 * 1 + 2 * 0`. -/
theorem sum_posEigenvalues_sq_unitUpLaplacian_top_fin_three_one :
    ∑ i ∈ Finset.univ.filter (fun i :
        Fin (Fintype.card ((⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 1)) ↦
        0 < ((⊤ : AbstractSimplicialComplex (Fin 3)).isSymmetric_unitUpLaplacian 1).eigenvalues
          ((⊤ : AbstractSimplicialComplex (Fin 3)).finrank_hilbertChain 1) i),
      (((⊤ : AbstractSimplicialComplex (Fin 3)).isSymmetric_unitUpLaplacian 1).eigenvalues
        ((⊤ : AbstractSimplicialComplex (Fin 3)).finrank_hilbertChain 1) i) ^ 2 = 9 := by
  rw [(⊤ : AbstractSimplicialComplex (Fin 3)).sum_posEigenvalues_sq_unitUpLaplacian 1]
  have hcell : Fintype.card ((⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2) = 1 := by
    let S : Finset (Finset (Fin 3)) := Finset.univ.powersetCard 3
    let f : (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2 → S := fun c ↦
      ⟨c.val.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.property⟩⟩
    have hbij :
        Fintype.card ((⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 2) = S.card := by
      refine Fintype.card_of_bijective (f := f)
        ⟨fun a b h ↦ RealizationCell.ext (Subtype.mk.inj h), fun ⟨σ, hσ⟩ ↦ ?_⟩
      have hcard := (Finset.mem_powersetCard.mp hσ).2
      exact ⟨⟨⟨σ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (Finset.card_pos.mp (by omega))⟩, hcard⟩, rfl⟩
    rw [hbij]
    decide
  have hridge :
      ((⊤ : AbstractSimplicialComplex (Fin 3)).ridgeAdjacentCellPairs 1).card = 0 := by
    rw [Finset.card_eq_zero, ridgeAdjacentCellPairs_def, Finset.filter_eq_empty_iff]
    rintro P _ ⟨c₁, _, c₂, _, hne, _⟩
    exact hne (RealizationCell.ext ((Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [c₁.property, Finset.card_fin])).trans (Finset.eq_of_subset_of_card_le
        (Finset.subset_univ _) (by rw [c₂.property, Finset.card_fin])).symm))
  rw [hcell, hridge]
  norm_num

end Witnesses

end AbstractSimplicialComplex
