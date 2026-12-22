module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

/-!
# Eckmann's Combinatorial Hodge Theory on Abstract Simplicial Complexes

Positive simplicial weight systems, orthonormal `ℓ²`-chain spaces and standard cell bases, diagonal
weight-rescaling equivalences, weighted boundary operators, Eckmann's weighted simplicial Hodge
Laplacian (built directly on `ContinuousLinearMap.hodgeLaplacian`), harmonic subspaces, the
three-way orthogonal Hodge decomposition, Eckmann's harmonic isomorphism with real simplicial
homology and weight independence of harmonic dimension, combinatorial up- and down-degree diagonal
formulas, and circle-versus-disk harmonic and invertibility witnesses on `Fin 3`.

## Main declarations

- `AbstractSimplicialComplex.IsPositiveSimplicialWeight`,
  `AbstractSimplicialComplex.unitSimplicialWeight`, `AbstractSimplicialComplex.HilbertChain`,
  `AbstractSimplicialComplex.hilbertBasis`, `AbstractSimplicialComplex.PrevHilbertChain`,
  `AbstractSimplicialComplex.weightScaleEquiv`, `AbstractSimplicialComplex.weightedBoundary`,
  `AbstractSimplicialComplex.weightedOutBoundary`, `AbstractSimplicialComplex.hodgeLaplacian`,
  `AbstractSimplicialComplex.harmonicSubspace`.
- `AbstractSimplicialComplex.isPositive_hodgeLaplacian`,
  `AbstractSimplicialComplex.isSelfAdjoint_hodgeLaplacian`,
  `AbstractSimplicialComplex.inner_hodgeLaplacian_self`,
  `AbstractSimplicialComplex.harmonicSubspace_eq_inf_ker`,
  `AbstractSimplicialComplex.harmonicSubspace_eq_orthogonal_inf_ker`,
  `AbstractSimplicialComplex.ker_weightedOutBoundary_eq_sup`,
  `AbstractSimplicialComplex.sup_hodge_subspaces_eq_top`,
  `AbstractSimplicialComplex.existsUnique_hodge_decomposition`,
  `AbstractSimplicialComplex.harmonicHomologyEquiv`,
  `AbstractSimplicialComplex.finrank_harmonicSubspace`,
  `AbstractSimplicialComplex.isInvertible_hodgeLaplacian_iff`.
- `AbstractSimplicialComplex.upDegree`,
  `AbstractSimplicialComplex.inner_unit_hodgeLaplacian_zero_hilbertBasis`,
  `AbstractSimplicialComplex.inner_unit_hodgeLaplacian_succ_hilbertBasis`,
  `AbstractSimplicialComplex.finrank_harmonicSubspace_standardSuccSimplexBoundary_one`,
  `AbstractSimplicialComplex.not_isInvertible_hodgeLaplacian_standardSuccSimplexBoundary_one`,
  `AbstractSimplicialComplex.isInvertible_hodgeLaplacian_top_fin_three`.

## References

* Saugata Basu, Nathanael Cox, *Harmonic Persistent Homology*, arXiv:2105.15170 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace AbstractSimplicialComplex

/-! ### 1. Positive simplicial weights, `ℓ²`-chain spaces, and Eckmann's Hodge Laplacian -/

section SimplicialWeights

variable {ι : Type u}

/-- Predicate that `w : ∀ n : ℕ, K.RealizationCell n → ℝ` assigns a strictly positive real weight
`w n c > 0` to every `n`-cell `c ∈ \mathcal{C}_n(K)`. -/
def IsPositiveSimplicialWeight (K : AbstractSimplicialComplex ι)
    (w : ∀ n : ℕ, K.RealizationCell n → ℝ) : Prop :=
  ∀ (n : ℕ) (c : K.RealizationCell n), 0 < w n c

/-- Definitional characterization of `AbstractSimplicialComplex.IsPositiveSimplicialWeight`. -/
theorem isPositiveSimplicialWeight_def (K : AbstractSimplicialComplex ι)
    (w : ∀ n : ℕ, K.RealizationCell n → ℝ) :
    K.IsPositiveSimplicialWeight w ↔ ∀ (n : ℕ) (c : K.RealizationCell n), 0 < w n c := Iff.rfl

/-- Characterization of `K.IsPositiveSimplicialWeight w`: every cell in every dimension has a
strictly positive weight. -/
@[simp, grind =]
theorem isPositiveSimplicialWeight_iff {K : AbstractSimplicialComplex ι}
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} :
    K.IsPositiveSimplicialWeight w ↔ ∀ (n : ℕ) (c : K.RealizationCell n), 0 < w n c := Iff.rfl

/-- The unit simplicial weight on `K`, assigning weight `1` to every cell in every dimension. -/
def unitSimplicialWeight (K : AbstractSimplicialComplex ι) : ∀ n : ℕ, K.RealizationCell n → ℝ :=
  fun _ _ ↦ 1

/-- Definitional equation for `AbstractSimplicialComplex.unitSimplicialWeight`. -/
theorem unitSimplicialWeight_def (K : AbstractSimplicialComplex ι) :
    K.unitSimplicialWeight = fun _ _ ↦ 1 := rfl

/-- Evaluation of `K.unitSimplicialWeight` on any cell `c` equals `1`. -/
@[simp, grind =]
theorem unitSimplicialWeight_apply (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : K.RealizationCell n) : K.unitSimplicialWeight n c = 1 := rfl

/-- The unit simplicial weight `K.unitSimplicialWeight` is strictly positive on every cell. -/
theorem isPositiveSimplicialWeight_unitSimplicialWeight (K : AbstractSimplicialComplex ι) :
    K.IsPositiveSimplicialWeight K.unitSimplicialWeight :=
  fun _ _ ↦ zero_lt_one

/-- Positive witness on `Fin 3`: there exists a strictly positive simplicial weight on `⊤`. -/
theorem exists_isPositiveSimplicialWeight_fin_three :
    ∃ w : ∀ n : ℕ, (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell n → ℝ,
      (⊤ : AbstractSimplicialComplex (Fin 3)).IsPositiveSimplicialWeight w :=
  ⟨(⊤ : AbstractSimplicialComplex (Fin 3)).unitSimplicialWeight,
    isPositiveSimplicialWeight_unitSimplicialWeight _⟩

/-- Negative witness on `Fin 3`: the identically zero weight on `⊤` is not strictly positive. -/
theorem exists_not_isPositiveSimplicialWeight_fin_three :
    ∃ w : ∀ n : ℕ, (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell n → ℝ,
      ¬ (⊤ : AbstractSimplicialComplex (Fin 3)).IsPositiveSimplicialWeight w :=
  ⟨fun _ _ ↦ 0, fun h ↦
    (lt_irrefl (0 : ℝ)) (h 0 (RealizationCell.vertex ⊤ (0 : Fin 3)))⟩

end SimplicialWeights

section HilbertChainCarriers

variable {ι : Type u}

/-- Orthonormal coordinate space `ℋ_n(K) = ℓ²(\mathcal{C}_n(K); ℝ)` of real `n`-chains of `K`. -/
abbrev HilbertChain (K : AbstractSimplicialComplex ι) (n : ℕ) : Type u :=
  lp (fun _ : K.RealizationCell n ↦ ℝ) 2

/-- Target Hilbert space family `ℋ_n^{\mathrm{prev}}(K) = ℓ²(\mathcal{C}_n^{\mathrm{prev}}(K); ℝ)`
for the outgoing weighted boundary in degree `n`: `0` in degree `0` and `K.HilbertChain (n - 1)`
in positive degrees. -/
abbrev PrevHilbertChain (K : AbstractSimplicialComplex ι) (n : ℕ) : Type u :=
  lp (fun _ : K.OrderedPrevCell n ↦ ℝ) 2

private theorem finiteDimensional_lp_of_finite {α : Type u} [Finite α] :
    FiniteDimensional ℝ (lp (fun _ : α ↦ ℝ) 2) := by
  let := Fintype.ofFinite α
  let e : lp (fun _ : α ↦ ℝ) 2 ≃ₗ[ℝ] (α → ℝ) :=
    { toFun := fun x c ↦ x c
      invFun := fun f ↦ ⟨f, Memℓp.all f⟩
      left_inv := fun x ↦ by ext c; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

private theorem finite_orderedPrevCell (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : (n : ℕ) → Finite (K.OrderedPrevCell n)
  | 0 => inferInstanceAs (Finite PEmpty)
  | n + 1 => inferInstanceAs (Finite (K.RealizationCell n))

/-- When `K` has finitely many faces, `ℋ_n(K)` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalHilbertChain (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) : FiniteDimensional ℝ (K.HilbertChain n) :=
  finiteDimensional_lp_of_finite

/-- Finite-dimensionality of `K.PrevHilbertChain n` when `K` has finitely many faces. -/
instance instFiniteDimensionalPrevHilbertChain (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) : FiniteDimensional ℝ (K.PrevHilbertChain n) := by
  have : Finite (K.OrderedPrevCell n) := finite_orderedPrevCell K n
  exact finiteDimensional_lp_of_finite

end HilbertChainCarriers

section WeightScaleEquiv

variable {ι : Type u} (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]

/-- Diagonal weight-rescaling linear equivalence `D_n^{(w)} : ℋ_n(K) ≃ₗ[ℝ] C_n(K; ℝ)` multiplying
the `c`-th coordinate by `w_n(c)^{-1/2}` for a positive simplicial weight `w`. -/
def weightScaleEquiv {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    (n : ℕ) : K.HilbertChain n ≃ₗ[ℝ] (K.RealizationCell n →₀ ℝ) where
  toFun x :=
    let := Fintype.ofFinite (K.RealizationCell n)
    Finsupp.equivFunOnFinite.symm fun c ↦ (Real.sqrt (w n c))⁻¹ * x c
  invFun z := ⟨fun c ↦ Real.sqrt (w n c) * z c, Memℓp.all _⟩
  left_inv x := by
    ext c
    have hne : Real.sqrt (w n c) ≠ 0 := (Real.sqrt_pos.mpr (hw n c)).ne'
    simp [mul_inv_cancel_left₀ hne]
  right_inv z := by
    ext c
    have hne : Real.sqrt (w n c) ≠ 0 := (Real.sqrt_pos.mpr (hw n c)).ne'
    simp [inv_mul_cancel_left₀ hne]
  map_add' x y := by ext c; simp [mul_add]
  map_smul' r x := by ext c; simp [mul_left_comm]

/-- Definitional formula for `K.weightScaleEquiv hw n x`. -/
theorem weightScaleEquiv_def {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (x : K.HilbertChain n) :
    K.weightScaleEquiv hw n x =
      let := Fintype.ofFinite (K.RealizationCell n)
      Finsupp.equivFunOnFinite.symm fun c ↦ (Real.sqrt (w n c))⁻¹ * x c := rfl

/-- Coordinate evaluation of `K.weightScaleEquiv hw n x` at an `n`-cell `c`. -/
@[simp, grind =]
theorem weightScaleEquiv_apply {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (x : K.HilbertChain n)
    (c : K.RealizationCell n) :
    K.weightScaleEquiv hw n x c = (Real.sqrt (w n c))⁻¹ * x c := by
  simp [weightScaleEquiv_def]

/-- Coordinate evaluation of `(K.weightScaleEquiv hw n).symm z` at an `n`-cell `c`. -/
@[simp, grind =]
theorem weightScaleEquiv_symm_apply {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (z : K.RealizationCell n →₀ ℝ) (c : K.RealizationCell n) :
    (K.weightScaleEquiv hw n).symm z c = Real.sqrt (w n c) * z c := rfl

end WeightScaleEquiv

section HilbertBasis

variable {ι : Type u} [LinearOrder ι]

/-- Standard orthonormal basis vector `e_c ∈ ℋ_n(K)` supported at an `n`-cell `c`. -/
def hilbertBasis (K : AbstractSimplicialComplex ι) (n : ℕ) (c : K.RealizationCell n) :
    K.HilbertChain n :=
  lp.single 2 c 1

/-- Definitional equation for `AbstractSimplicialComplex.hilbertBasis`. -/
theorem hilbertBasis_def (K : AbstractSimplicialComplex ι) (n : ℕ) (c : K.RealizationCell n) :
    K.hilbertBasis n c = lp.single 2 c 1 := rfl

/-- The basis vector `K.hilbertBasis n c` takes value `1` at `c`. -/
@[simp, grind =]
theorem hilbertBasis_apply_self (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : K.RealizationCell n) : K.hilbertBasis n c c = 1 := by
  simp [hilbertBasis_def]

/-- The basis vector `K.hilbertBasis n c` vanishes at every cell `d ≠ c`. -/
@[simp, grind =]
theorem hilbertBasis_apply_of_ne (K : AbstractSimplicialComplex ι) (n : ℕ)
    {c d : K.RealizationCell n} (h : d ≠ c) : K.hilbertBasis n c d = 0 := by
  simp [hilbertBasis_def, h]

/-- Each standard cell basis vector `K.hilbertBasis n c` has unit norm. -/
@[simp, grind =]
theorem norm_hilbertBasis (K : AbstractSimplicialComplex ι) (n : ℕ) (c : K.RealizationCell n) :
    ‖K.hilbertBasis n c‖ = 1 := by
  rw [hilbertBasis_def, lp.norm_single (E := fun _ : K.RealizationCell n ↦ ℝ) (by norm_num) c 1,
    norm_one]

/-- Taking the inner product on the left with `K.hilbertBasis n c` extracts the `c`-coordinate. -/
@[simp, grind =]
theorem inner_hilbertBasis_left (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : K.RealizationCell n) (x : K.HilbertChain n) :
    ⟪K.hilbertBasis n c, x⟫_ℝ = x c := by
  rw [hilbertBasis_def, lp.inner_single_left]; simp

/-- Taking the inner product on the right with `K.hilbertBasis n c` extracts the `c`-coordinate. -/
@[simp, grind =]
theorem inner_hilbertBasis_right (K : AbstractSimplicialComplex ι) (n : ℕ)
    (x : K.HilbertChain n) (c : K.RealizationCell n) :
    ⟪x, K.hilbertBasis n c⟫_ℝ = x c := by
  rw [hilbertBasis_def, lp.inner_single_right]; simp

end HilbertBasis

section WeightedHodgeOperators

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Diagonal weight rescaling sends the standard basis vector `e_c` to
`w_n(c)^{-1/2} • single c 1`. -/
@[simp, grind =]
theorem weightScaleEquiv_hilbertBasis {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (c : K.RealizationCell n) :
    K.weightScaleEquiv hw n (K.hilbertBasis n c) =
      (Real.sqrt (w n c))⁻¹ • Finsupp.single c (1 : ℝ) := by
  ext d
  by_cases h : d = c
  · subst h; simp
  · simp [h]

/-- Weighted simplicial boundary operator `∂_n^{(w)} : ℋ_{n + 1}(K) →L[ℝ] ℋ_n(K)` in orthonormal
coordinates for a positive simplicial weight `w`. -/
def weightedBoundary {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.HilbertChain (n + 1) →L[ℝ] K.HilbertChain n :=
  LinearMap.toContinuousLinearMap
    ((K.weightScaleEquiv hw n).symm.toLinearMap.comp
      ((TauCeti.OrderedSimplicialChain.boundary ℝ n).comp
        (K.weightScaleEquiv hw (n + 1)).toLinearMap))

/-- Definitional equation for `AbstractSimplicialComplex.weightedBoundary`. -/
theorem weightedBoundary_def {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.weightedBoundary hw n =
      LinearMap.toContinuousLinearMap
        ((K.weightScaleEquiv hw n).symm.toLinearMap.comp
          ((TauCeti.OrderedSimplicialChain.boundary ℝ n).comp
            (K.weightScaleEquiv hw (n + 1)).toLinearMap)) := rfl

/-- Diagonal weight rescaling `D_•^{(w)}` intertwines `∂_n^{(w)}` with the ordered simplicial
boundary `∂_n`. -/
@[simp, grind =]
theorem weightScaleEquiv_weightedBoundary {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (x : K.HilbertChain (n + 1)) :
    K.weightScaleEquiv hw n (K.weightedBoundary hw n x) =
      TauCeti.OrderedSimplicialChain.boundary ℝ n (K.weightScaleEquiv hw (n + 1) x) := by
  simp [weightedBoundary_def]

/-- Inverse diagonal weight rescaling intertwines the ordered simplicial boundary `∂_n` with
`∂_n^{(w)}`. -/
@[simp, grind =]
theorem weightedBoundary_symm_weightScaleEquiv {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (z : TauCeti.OrderedSimplicialChain K ℝ (n + 1)) :
    K.weightedBoundary hw n ((K.weightScaleEquiv hw (n + 1)).symm z) =
      (K.weightScaleEquiv hw n).symm (TauCeti.OrderedSimplicialChain.boundary ℝ n z) := by
  simp [weightedBoundary_def]

/-- Explicit action of `∂_n^{(w)}` on the standard orthonormal cell basis `{e_c}`. -/
@[simp, grind =]
theorem weightedBoundary_hilbertBasis {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (c : K.RealizationCell (n + 1)) :
    K.weightedBoundary hw n (K.hilbertBasis (n + 1) c) =
      ∑ j : Fin (n + 2),
        ((-1 : ℝ) ^ (j : ℕ) * Real.sqrt (w n (c.face j) / w (n + 1) c)) •
          K.hilbertBasis n (c.face j) := by
  rw [weightedBoundary_def]
  change (K.weightScaleEquiv hw n).symm
      (TauCeti.OrderedSimplicialChain.boundary ℝ n
        (K.weightScaleEquiv hw (n + 1) (K.hilbertBasis (n + 1) c))) = _
  rw [K.weightScaleEquiv_hilbertBasis hw (n + 1) c, map_smul,
    TauCeti.OrderedSimplicialChain.boundary_single, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext d
  rw [Real.sqrt_div (hw n (c.face j)).le]
  by_cases hd : d = c.face j
  · subst hd
    simp only [map_smul, weightScaleEquiv_symm_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, hilbertBasis_apply_self, div_eq_mul_inv]
    ring
  · simp [hd]

/-- Outgoing weighted boundary `d_n^{\mathrm{out}} : ℋ_n(K) →L[ℝ] ℋ_n^{\mathrm{prev}}(K)`: `0` in
degree `0` and `K.weightedBoundary hw (n - 1)` in degree `n ≥ 1`. -/
def weightedOutBoundary {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) :
    (n : ℕ) → K.HilbertChain n →L[ℝ] K.PrevHilbertChain n
  | 0 => 0
  | n + 1 => K.weightedBoundary hw n

/-- Definitional equation for `AbstractSimplicialComplex.weightedOutBoundary`. -/
theorem weightedOutBoundary_def {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.weightedOutBoundary hw n = match n with | 0 => 0 | m + 1 => K.weightedBoundary hw m := rfl

/-- In degree `0`, the outgoing weighted boundary `K.weightedOutBoundary hw 0` is zero. -/
@[simp, grind =]
theorem weightedOutBoundary_zero {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) :
    K.weightedOutBoundary hw 0 = 0 := rfl

/-- In degree `n + 1`, the outgoing weighted boundary equals `K.weightedBoundary hw n`. -/
@[simp, grind =]
theorem weightedOutBoundary_succ {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.weightedOutBoundary hw (n + 1) = K.weightedBoundary hw n := rfl

/-- Eckmann's weighted simplicial Hodge Laplacian `Δ_n^{(w)} : ℋ_n(K) →L[ℝ] ℋ_n(K)`, defined
directly as `(K.weightedBoundary hw n).hodgeLaplacian (K.weightedOutBoundary hw n)`. -/
def hodgeLaplacian {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.HilbertChain n →L[ℝ] K.HilbertChain n :=
  (K.weightedBoundary hw n).hodgeLaplacian (K.weightedOutBoundary hw n)

/-- Definitional equation for `AbstractSimplicialComplex.hodgeLaplacian`. -/
theorem hodgeLaplacian_def {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.hodgeLaplacian hw n =
      (K.weightedBoundary hw n).hodgeLaplacian (K.weightedOutBoundary hw n) := rfl

/-- In degree `0`, Eckmann's weighted Hodge Laplacian reduces to the up-Laplacian
`∂_0^{(w)} ∘ (∂_0^{(w)})^*`. -/
@[simp, grind =]
theorem hodgeLaplacian_zero {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) :
    K.hodgeLaplacian hw 0 =
      K.weightedBoundary hw 0 ∘L ContinuousLinearMap.adjoint (K.weightedBoundary hw 0) := by
  rw [hodgeLaplacian_def, ContinuousLinearMap.hodgeLaplacian_def, weightedOutBoundary_zero,
    map_zero, ContinuousLinearMap.zero_comp, add_zero]

/-- In degree `n + 1`, Eckmann's weighted Hodge Laplacian equals the sum of the up-Laplacian
`∂_{n + 1}^{(w)} ∘ (∂_{n + 1}^{(w)})^*` and the down-Laplacian `(∂_n^{(w)})^* ∘ ∂_n^{(w)}`. -/
@[simp, grind =]
theorem hodgeLaplacian_succ {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.hodgeLaplacian hw (n + 1) =
      K.weightedBoundary hw (n + 1) ∘L
          ContinuousLinearMap.adjoint (K.weightedBoundary hw (n + 1)) +
        ContinuousLinearMap.adjoint (K.weightedBoundary hw n) ∘L K.weightedBoundary hw n := by
  rw [hodgeLaplacian_def, ContinuousLinearMap.hodgeLaplacian_def]; rfl

/-- The subspace `ℋ_n^{(w)}(K) = \ker Δ_n^{(w)} ≤ ℋ_n(K)` of `w`-harmonic `n`-chains. -/
def harmonicSubspace {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    Submodule ℝ (K.HilbertChain n) :=
  LinearMap.ker (K.hodgeLaplacian hw n).toLinearMap

/-- Definitional equation for `AbstractSimplicialComplex.harmonicSubspace`. -/
theorem harmonicSubspace_def {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) :
    K.harmonicSubspace hw n = LinearMap.ker (K.hodgeLaplacian hw n).toLinearMap := rfl

/-- Membership in `K.harmonicSubspace hw n` is equivalent to annihilation by
`K.hodgeLaplacian hw n`. -/
@[simp, grind =]
theorem mem_harmonicSubspace_iff {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) {x : K.HilbertChain n} :
    x ∈ K.harmonicSubspace hw n ↔ K.hodgeLaplacian hw n x = 0 :=
  LinearMap.mem_ker

end WeightedHodgeOperators

/-! ### 2. Discrete orthogonal Hodge decomposition and Eckmann's harmonic isomorphism -/

section EckmannHodge

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)] {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
  (hw : K.IsPositiveSimplicialWeight w)

/-- Chain complex identity `∂_n^{(w)} ∘ ∂_{n + 1}^{(w)} = 0` for weighted boundaries. -/
@[simp, grind =]
theorem weightedBoundary_comp_weightedBoundary (n : ℕ) :
    (K.weightedBoundary hw n).comp (K.weightedBoundary hw (n + 1)) = 0 := by
  ext x c
  refine congrArg (fun z ↦ z c) ((K.weightScaleEquiv hw n).injective ?_)
  change K.weightScaleEquiv hw n
      (K.weightedBoundary hw n (K.weightedBoundary hw (n + 1) x)) =
    K.weightScaleEquiv hw n 0
  rw [K.weightScaleEquiv_weightedBoundary, K.weightScaleEquiv_weightedBoundary, map_zero,
    ← LinearMap.comp_apply, TauCeti.OrderedSimplicialChain.boundary_boundary,
    LinearMap.zero_apply]

/-- Chain complex identity `d_n^{\mathrm{out}} ∘ ∂_n^{(w)} = 0` in every degree `n : ℕ`. -/
@[simp, grind =]
theorem weightedOutBoundary_comp_weightedBoundary :
    (n : ℕ) → (K.weightedOutBoundary hw n).comp (K.weightedBoundary hw n) = 0
  | 0 => ContinuousLinearMap.zero_comp _
  | n + 1 => K.weightedBoundary_comp_weightedBoundary hw n

/-- Every weighted `n`-boundary lies in `ker (K.weightedOutBoundary hw n)`. -/
theorem range_weightedBoundary_le_ker_weightedOutBoundary (n : ℕ) :
    LinearMap.range (K.weightedBoundary hw n).toLinearMap ≤
      LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap := by
  rintro _ ⟨u, rfl⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ← ContinuousLinearMap.comp_apply, K.weightedOutBoundary_comp_weightedBoundary hw n,
    zero_apply]

/-- Eckmann's weighted simplicial Hodge Laplacian `Δ_n^{(w)}` is a positive operator. -/
theorem isPositive_hodgeLaplacian (n : ℕ) : (K.hodgeLaplacian hw n).IsPositive :=
  (K.weightedBoundary hw n).isPositive_hodgeLaplacian (K.weightedOutBoundary hw n)

/-- Eckmann's weighted simplicial Hodge Laplacian `Δ_n^{(w)}` is self-adjoint. -/
theorem isSelfAdjoint_hodgeLaplacian (n : ℕ) : IsSelfAdjoint (K.hodgeLaplacian hw n) :=
  (K.weightedBoundary hw n).isSelfAdjoint_hodgeLaplacian (K.weightedOutBoundary hw n)

/-- Quadratic form of Eckmann's Hodge Laplacian:
`⟪Δ_n^{(w)} x, x⟫ = ‖(∂_n^{(w)})* x‖^2 + ‖d_n^{\mathrm{out}} x‖^2`. -/
theorem inner_hodgeLaplacian_self (n : ℕ) (x : K.HilbertChain n) :
    ⟪K.hodgeLaplacian hw n x, x⟫_ℝ =
      ‖ContinuousLinearMap.adjoint (K.weightedBoundary hw n) x‖ ^ 2 +
        ‖K.weightedOutBoundary hw n x‖ ^ 2 := by
  simpa [hodgeLaplacian_def] using
    (K.weightedBoundary hw n).inner_hodgeLaplacian_apply_self (K.weightedOutBoundary hw n) x

/-- Harmonic chains coincide with chains that are simultaneously coclosed and closed:
`ℋ_n^{(w)}(K) = \ker (∂_n^{(w)})* ⊓ \ker d_n^{\mathrm{out}}`. -/
theorem harmonicSubspace_eq_inf_ker (n : ℕ) :
    K.harmonicSubspace hw n =
      LinearMap.ker (ContinuousLinearMap.adjoint (K.weightedBoundary hw n)).toLinearMap ⊓
        LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap :=
  (K.weightedBoundary hw n).ker_hodgeLaplacian (K.weightedOutBoundary hw n)

/-- Harmonic chains coincide with closed chains orthogonal to all weighted boundaries:
`ℋ_n^{(w)}(K) = (\mathrm{im} ∂_n^{(w)})ᗮ ⊓ \ker d_n^{\mathrm{out}}`. -/
theorem harmonicSubspace_eq_orthogonal_inf_ker (n : ℕ) :
    K.harmonicSubspace hw n =
      (LinearMap.range (K.weightedBoundary hw n).toLinearMap)ᗮ ⊓
        LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap := by
  rw [K.harmonicSubspace_eq_inf_ker hw n, ← ContinuousLinearMap.orthogonal_range]

private theorem orthogonal_ker_weightedOutBoundary (n : ℕ) :
    (LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap)ᗮ =
      LinearMap.range (ContinuousLinearMap.adjoint (K.weightedOutBoundary hw n)).toLinearMap := by
  rw [ContinuousLinearMap.orthogonal_ker,
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]

/-- Weighted boundaries are orthogonal to `w`-harmonic chains. -/
theorem isOrtho_range_weightedBoundary_harmonicSubspace (n : ℕ) :
    LinearMap.range (K.weightedBoundary hw n).toLinearMap ⟂ K.harmonicSubspace hw n := by
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le,
    K.harmonicSubspace_eq_orthogonal_inf_ker hw n]
  exact inf_le_left

/-- `w`-harmonic chains are orthogonal to weighted coboundaries `im (d_n^{\mathrm{out}})*`. -/
theorem isOrtho_harmonicSubspace_range_adjoint_weightedOutBoundary (n : ℕ) :
    K.harmonicSubspace hw n ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (K.weightedOutBoundary hw n)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_weightedOutBoundary K hw n,
    Submodule.orthogonal_orthogonal, K.harmonicSubspace_eq_orthogonal_inf_ker hw n]
  exact inf_le_right

/-- Weighted boundaries are orthogonal to weighted coboundaries. -/
theorem isOrtho_range_weightedBoundary_range_adjoint_weightedOutBoundary (n : ℕ) :
    LinearMap.range (K.weightedBoundary hw n).toLinearMap ⟂
      LinearMap.range (ContinuousLinearMap.adjoint (K.weightedOutBoundary hw n)).toLinearMap := by
  rw [Submodule.isOrtho_iff_le, ← orthogonal_ker_weightedOutBoundary K hw n,
    Submodule.orthogonal_orthogonal]
  exact K.range_weightedBoundary_le_ker_weightedOutBoundary hw n

/-- Weighted boundaries and `w`-harmonic chains have trivial intersection. -/
theorem disjoint_range_weightedBoundary_harmonicSubspace (n : ℕ) :
    Disjoint (LinearMap.range (K.weightedBoundary hw n).toLinearMap) (K.harmonicSubspace hw n) :=
  (K.isOrtho_range_weightedBoundary_harmonicSubspace hw n).disjoint

/-- Orthogonal cycle splitting: `\ker d_n^{\mathrm{out}} = \mathrm{im} ∂_n^{(w)} ⊔ ℋ_n^{(w)}(K)`. -/
theorem ker_weightedOutBoundary_eq_sup (n : ℕ) :
    LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap =
      LinearMap.range (K.weightedBoundary hw n).toLinearMap ⊔ K.harmonicSubspace hw n := by
  rw [K.harmonicSubspace_eq_orthogonal_inf_ker hw n]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (K.range_weightedBoundary_le_ker_weightedOutBoundary hw n)).symm

/-- Three-way orthogonal Hodge span: weighted boundaries, `w`-harmonic chains, and weighted
coboundaries span `ℋ_n(K)`. -/
theorem sup_hodge_subspaces_eq_top (n : ℕ) :
    LinearMap.range (K.weightedBoundary hw n).toLinearMap ⊔ K.harmonicSubspace hw n ⊔
      LinearMap.range
        (ContinuousLinearMap.adjoint (K.weightedOutBoundary hw n)).toLinearMap = ⊤ := by
  rw [← K.ker_weightedOutBoundary_eq_sup hw n, ← orthogonal_ker_weightedOutBoundary K hw n]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Unique three-way orthogonal Hodge decomposition of every `x ∈ ℋ_n(K)` into a weighted
boundary, a `w`-harmonic chain, and a weighted coboundary. -/
theorem existsUnique_hodge_decomposition (n : ℕ) (x : K.HilbertChain n) :
    ∃! bjc :
      LinearMap.range (K.weightedBoundary hw n).toLinearMap × K.harmonicSubspace hw n ×
        LinearMap.range (ContinuousLinearMap.adjoint (K.weightedOutBoundary hw n)).toLinearMap,
      x = (bjc.1 : K.HilbertChain n) + (bjc.2.1 : K.HilbertChain n) +
        (bjc.2.2 : K.HilbertChain n) := by
  let U := LinearMap.range (K.weightedBoundary hw n).toLinearMap
  let H := K.harmonicSubspace hw n
  let V := LinearMap.range (ContinuousLinearMap.adjoint (K.weightedOutBoundary hw n)).toLinearMap
  have hUV : (U ⊔ H) ⟂ V := Submodule.isOrtho_sup_left.mpr
    ⟨K.isOrtho_range_weightedBoundary_range_adjoint_weightedOutBoundary hw n,
      K.isOrtho_harmonicSubspace_range_adjoint_weightedOutBoundary hw n⟩
  obtain ⟨uh, huh, c, hc, hx_eq⟩ := Submodule.mem_sup.mp
    ((K.sup_hodge_subspaces_eq_top hw n) ▸ Submodule.mem_top (x := x))
  obtain ⟨b, hb, h, hh, huh_eq⟩ := Submodule.mem_sup.mp huh
  refine ⟨(⟨b, hb⟩, ⟨h, hh⟩, ⟨c, hc⟩), by dsimp only; rw [huh_eq, hx_eq], ?_⟩
  rintro ⟨⟨b', hb'⟩, ⟨h', hh'⟩, ⟨c', hc'⟩⟩ hsum'
  dsimp only at hsum'
  have hsub_UV : (b + h) - (b' + h') = c' - c := by
    have heq1 : (b + h) + c = (b' + h') + c' := by rw [huh_eq, hx_eq, hsum']
    calc (b + h) - (b' + h') = ((b + h) + c) - ((b' + h') + c) := by abel
      _ = c' - c := by rw [heq1]; abel
  have hzero_UV : (b + h) - (b' + h') = 0 := (Submodule.mem_bot ℝ).mp (hUV.disjoint.le_bot
    ⟨Submodule.sub_mem _ (Submodule.add_mem_sup hb hh) (Submodule.add_mem_sup hb' hh'),
      hsub_UV ▸ Submodule.sub_mem _ hc' hc⟩)
  have hsub_UH : b - b' = h' - h := by
    calc b - b' = (b + h) - (b' + h) := by abel
      _ = h' - h := by rw [sub_eq_zero.mp hzero_UV]; abel
  have hzero_UH : b - b' = 0 := (Submodule.mem_bot ℝ).mp
    ((K.isOrtho_range_weightedBoundary_harmonicSubspace hw n).disjoint.le_bot
      ⟨Submodule.sub_mem _ hb hb', hsub_UH ▸ Submodule.sub_mem _ hh' hh⟩)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero_UH).symm)
    (Prod.ext (Subtype.ext (sub_eq_zero.mp (hsub_UH.symm.trans hzero_UH)))
      (Subtype.ext (sub_eq_zero.mp (hsub_UV.symm.trans hzero_UV))))

/-- Diagonal weight rescaling maps `ker (K.weightedOutBoundary hw n)` onto
`ker (K.orderedOutBoundary ℝ n)`. -/
theorem weightScaleEquiv_mem_ker_iff :
    (n : ℕ) → ∀ x : K.HilbertChain n,
      K.weightScaleEquiv hw n x ∈ LinearMap.ker (K.orderedOutBoundary ℝ n) ↔
        x ∈ LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap
  | 0, _ => by simp
  | n + 1, x => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change TauCeti.OrderedSimplicialChain.boundary ℝ n (K.weightScaleEquiv hw (n + 1) x) = 0 ↔
      K.weightedBoundary hw n x = 0
    rw [← K.weightScaleEquiv_weightedBoundary hw n x,
      map_eq_zero_iff _ (K.weightScaleEquiv hw n).injective]

private theorem weightScaleEquiv_mem_range_iff (n : ℕ) (x : K.HilbertChain n) :
    K.weightScaleEquiv hw n x ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary ℝ n) ↔
      x ∈ LinearMap.range (K.weightedBoundary hw n).toLinearMap := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(K.weightScaleEquiv hw (n + 1)).symm z, (K.weightScaleEquiv hw n).injective ?_⟩
    rw [ContinuousLinearMap.coe_coe, K.weightScaleEquiv_weightedBoundary,
      LinearEquiv.apply_symm_apply, hz]
  · rintro ⟨u, rfl⟩
    exact ⟨K.weightScaleEquiv hw (n + 1) u, (K.weightScaleEquiv_weightedBoundary hw n u).symm⟩

/-- Every `w`-harmonic `n`-chain lies in `ker (K.weightedOutBoundary hw n)`. -/
theorem harmonicSubspace_le_ker_weightedOutBoundary (n : ℕ) :
    K.harmonicSubspace hw n ≤ LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap := by
  rw [K.harmonicSubspace_eq_orthogonal_inf_ker hw n]; exact inf_le_right

/-- Eckmann's harmonic isomorphism `ℋ_n^{(w)}(K) ≃ₗ[ℝ] H_n(K; ℝ)`, induced by restricting
diagonal weight rescaling `D_n^{(w)}` to `w`-harmonic chains with explicit inverse given by
orthogonal projection onto `K.harmonicSubspace hw n`. -/
def harmonicHomologyEquiv (n : ℕ) :
    K.harmonicSubspace hw n ≃ₗ[ℝ] K.SimplicialHomology ℝ n where
  toFun h := Submodule.Quotient.mk ⟨K.weightScaleEquiv hw n h.val,
    (K.weightScaleEquiv_mem_ker_iff hw n h.val).mpr
      (K.harmonicSubspace_le_ker_weightedOutBoundary hw n h.property)⟩
  map_add' h₁ h₂ := by
    rw [← Submodule.Quotient.mk_add]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add
        (K.weightScaleEquiv hw n) h₁.val h₂.val))
  map_smul' r h := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul (K.weightScaleEquiv hw n) r h.val))
  invFun := ((LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ n)).comap
      (LinearMap.ker (K.orderedOutBoundary ℝ n)).subtype).liftQ
    (((K.harmonicSubspace hw n).starProjection.toLinearMap.comp
      ((K.weightScaleEquiv hw n).symm.toLinearMap.comp
        (LinearMap.ker (K.orderedOutBoundary ℝ n)).subtype)).codRestrict
      (K.harmonicSubspace hw n) fun _ ↦
        (K.harmonicSubspace hw n).starProjection_apply_mem _)
    (by
      intro z hz
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hz
      have hmem : (K.weightScaleEquiv hw n).symm z.val ∈ (K.harmonicSubspace hw n)ᗮ :=
        Submodule.isOrtho_iff_le.mp (K.isOrtho_range_weightedBoundary_harmonicSubspace hw n)
          ((weightScaleEquiv_mem_range_iff K hw n ((K.weightScaleEquiv hw n).symm z.val)).mp
            (by rw [LinearEquiv.apply_symm_apply]; exact hz))
      have hp0 : (K.harmonicSubspace hw n).starProjection
          ((K.weightScaleEquiv hw n).symm z.val) = 0 :=
        LinearMap.mem_ker.mp ((K.harmonicSubspace hw n).ker_starProjection.symm ▸ hmem)
      exact LinearMap.mem_ker.mpr (Subtype.ext hp0))
  left_inv h := Subtype.ext (by
    change (K.harmonicSubspace hw n).starProjection
        ((K.weightScaleEquiv hw n).symm (K.weightScaleEquiv hw n h.val)) = h.val
    rw [LinearEquiv.symm_apply_apply]
    exact (K.harmonicSubspace hw n).starProjection_eq_self_iff.mpr h.property)
  right_inv q := by
    let B : Submodule ℝ (LinearMap.ker (K.orderedOutBoundary ℝ n)) :=
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ n)).comap
        (LinearMap.ker (K.orderedOutBoundary ℝ n)).subtype
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective B q
    rw [Submodule.liftQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
    have hx : (K.weightScaleEquiv hw n).symm z ∈
        LinearMap.ker (K.weightedOutBoundary hw n).toLinearMap := by
      apply (K.weightScaleEquiv_mem_ker_iff hw n _).mp
      rw [LinearEquiv.apply_symm_apply]
      exact hz
    rw [K.ker_weightedOutBoundary_eq_sup hw n] at hx
    obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp hx
    have hb0 : (K.harmonicSubspace hw n).starProjection b = 0 :=
      LinearMap.mem_ker.mp ((K.harmonicSubspace hw n).ker_starProjection.symm ▸
        Submodule.isOrtho_iff_le.mp (K.isOrtho_range_weightedBoundary_harmonicSubspace hw n) hb)
    have hproj :
        (K.harmonicSubspace hw n).starProjection ((K.weightScaleEquiv hw n).symm z) = h := by
      rw [← hbh, map_add, hb0, (K.harmonicSubspace hw n).starProjection_eq_self_iff.mpr hh,
        zero_add]
    change K.weightScaleEquiv hw n
        ((K.harmonicSubspace hw n).starProjection ((K.weightScaleEquiv hw n).symm z)) - z ∈ _
    have hz_eq : z = K.weightScaleEquiv hw n b + K.weightScaleEquiv hw n h := by
      rw [← map_add, hbh]
      exact (LinearEquiv.apply_symm_apply (K.weightScaleEquiv hw n) z).symm
    have hdiff : K.weightScaleEquiv hw n h - z = -(K.weightScaleEquiv hw n b) := by
      rw [hz_eq]; abel
    rw [hproj, hdiff, neg_mem_iff, weightScaleEquiv_mem_range_iff]
    exact hb

/-- Evaluation of `K.harmonicHomologyEquiv hw n` on a harmonic chain `h` yields the homology class
of the weight-rescaled cycle `K.weightScaleEquiv hw n h`. -/
@[simp, grind =]
theorem harmonicHomologyEquiv_apply (n : ℕ) (h : K.harmonicSubspace hw n) :
    K.harmonicHomologyEquiv hw n h =
      Submodule.Quotient.mk ⟨K.weightScaleEquiv hw n h.val,
        (K.weightScaleEquiv_mem_ker_iff hw n h.val).mpr
          (K.harmonicSubspace_le_ker_weightedOutBoundary hw n h.property)⟩ := rfl

/-- The inverse of `K.harmonicHomologyEquiv hw n` sends the homology class of a cycle `z` to the
orthogonal projection of `(K.weightScaleEquiv hw n).symm z` onto `K.harmonicSubspace hw n`. -/
@[simp, grind =]
theorem harmonicHomologyEquiv_symm_apply_mk (n : ℕ)
    (z : LinearMap.ker (K.orderedOutBoundary ℝ n)) :
    ((K.harmonicHomologyEquiv hw n).symm (Submodule.Quotient.mk z) : K.HilbertChain n) =
      (K.harmonicSubspace hw n).starProjection ((K.weightScaleEquiv hw n).symm z.val) := rfl

/-- Weight independence of harmonic dimension: `\dim_ℝ ℋ_n^{(w)}(K) = β_n(K; ℝ)` for every
positive simplicial weight `w` on `K`. -/
theorem finrank_harmonicSubspace (n : ℕ) :
    Module.finrank ℝ (K.harmonicSubspace hw n) = K.bettiNumber ℝ n :=
  (K.harmonicHomologyEquiv hw n).finrank_eq

/-- Eckmann's weighted simplicial Hodge Laplacian `Δ_n^{(w)}` is invertible if and only if
`β_n(K; ℝ) = 0`. -/
theorem isInvertible_hodgeLaplacian_iff (n : ℕ) :
    (K.hodgeLaplacian hw n).IsInvertible ↔ K.bettiNumber ℝ n = 0 := by
  rw [hodgeLaplacian_def, ← ((K.weightedBoundary hw n).exact_iff_isInvertible_hodgeLaplacian
      (K.weightedOutBoundary hw n) (K.weightedOutBoundary_comp_weightedBoundary hw n))]
  change Function.Exact (K.weightedBoundary hw n).toLinearMap
      (K.weightedOutBoundary hw n).toLinearMap ↔ _
  have hle : K.harmonicSubspace hw n ≤
      LinearMap.range (K.weightedBoundary hw n).toLinearMap ↔ K.harmonicSubspace hw n = ⊥ :=
    ⟨fun h ↦ eq_bot_iff.mpr ((K.disjoint_range_weightedBoundary_harmonicSubspace hw n).symm
      le_rfl h), fun h ↦ h ▸ bot_le⟩
  rw [LinearMap.exact_iff, K.ker_weightedOutBoundary_eq_sup hw n, sup_eq_left, hle,
    ← Submodule.finrank_eq_zero, K.finrank_harmonicSubspace hw n]

end EckmannHodge

/-! ### 3. Combinatorial up- and down-degree diagonal formula and homological witnesses -/

section CombinatorialDegree

variable {ι : Type u}

/-- Combinatorial up-degree `\deg_{\mathrm{up}}(c)` of an `n`-cell `c ∈ \mathcal{C}_n(K)`: the
number of `(n + 1)`-cells of `K` containing `c` (taking value `0` if infinite). -/
def upDegree (K : AbstractSimplicialComplex ι) (n : ℕ) (c : K.RealizationCell n) : ℕ :=
  Set.ncard {c' : K.RealizationCell (n + 1) | c.val.val ⊆ c'.val.val}

/-- Definitional equation for `AbstractSimplicialComplex.upDegree`. -/
theorem upDegree_def (K : AbstractSimplicialComplex ι) (n : ℕ) (c : K.RealizationCell n) :
    K.upDegree n c = Set.ncard {c' : K.RealizationCell (n + 1) | c.val.val ⊆ c'.val.val} := rfl

private theorem norm_sq_eq_sum_inner_hilbertBasis [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {n : ℕ} [Fintype (K.RealizationCell n)]
    (y : K.HilbertChain n) :
    ‖y‖ ^ 2 = ∑ c : K.RealizationCell n, ⟪K.hilbertBasis n c, y⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [inner_hilbertBasis_left]
  simp [sq]

section UnitWeightDiagonal

variable [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]

private theorem unit_weightedBoundary_hilbertBasis (n : ℕ) (c : K.RealizationCell (n + 1)) :
    K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n
        (K.hilbertBasis (n + 1) c) =
      ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis n (c.face j) := by
  rw [K.weightedBoundary_hilbertBasis K.isPositiveSimplicialWeight_unitSimplicialWeight n c]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private theorem inner_hilbertBasis_unit_weightedBoundary_sq (n : ℕ) (c : K.RealizationCell n)
    (c' : K.RealizationCell (n + 1)) :
    ⟪K.hilbertBasis n c,
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n
        (K.hilbertBasis (n + 1) c')⟫_ℝ ^ 2 =
      if c.val.val ⊆ c'.val.val then 1 else 0 := by
  classical
  rw [unit_weightedBoundary_hilbertBasis, inner_hilbertBasis_left, FunLike.coe_sum,
    Finset.sum_apply]
  by_cases hsub : c.val.val ⊆ c'.val.val
  · rw [ite_eq_left hsub]
    obtain ⟨j, rfl⟩ := (c'.exists_face_eq_iff_subset c).mpr hsub
    rw [Finset.sum_eq_single j]
    · simp only [FunLike.coe_smul, Pi.smul_apply, hilbertBasis_apply_self, smul_eq_mul, mul_one]
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    · intro i _ hij
      have hne : c'.face j ≠ c'.face i := fun h ↦ hij (c'.face_injective h.symm)
      simp [hne]
    · simp
  · rw [ite_eq_right hsub, Finset.sum_eq_zero]
    · norm_num
    · intro j _
      have hne : c ≠ c'.face j := fun h ↦ hsub (h ▸ c'.face_val_subset j)
      simp [hne]

private theorem norm_sq_adjoint_unit_weightedBoundary_hilbertBasis (n : ℕ)
    (c : K.RealizationCell n) :
    ‖ContinuousLinearMap.adjoint
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n)
        (K.hilbertBasis n c)‖ ^ 2 =
      (K.upDegree n c : ℝ) := by
  classical
  let := Fintype.ofFinite (K.RealizationCell (n + 1))
  rw [norm_sq_eq_sum_inner_hilbertBasis K]
  have hterm : ∀ c' : K.RealizationCell (n + 1),
      ⟪K.hilbertBasis (n + 1) c',
        ContinuousLinearMap.adjoint
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n)
          (K.hilbertBasis n c)⟫_ℝ ^ 2 =
        if c.val.val ⊆ c'.val.val then (1 : ℝ) else 0 := by
    intro c'
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      inner_hilbertBasis_unit_weightedBoundary_sq]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have heq : {c' : K.RealizationCell (n + 1) | c.val.val ⊆ c'.val.val} =
      ((Finset.univ.filter fun c' : K.RealizationCell (n + 1) ↦ c.val.val ⊆ c'.val.val) :
        Set (K.RealizationCell (n + 1))) := by
    ext c'; simp
  rw [upDegree_def, heq, Set.ncard_coe_finset]

private theorem norm_sq_unit_weightedBoundary_hilbertBasis (n : ℕ)
    (c : K.RealizationCell (n + 1)) :
    ‖K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n
        (K.hilbertBasis (n + 1) c)‖ ^ 2 =
      ((n + 1 : ℕ) + 1 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, unit_weightedBoundary_hilbertBasis, inner_sum]
  have hterm : ∀ j : Fin (n + 2),
      ⟪∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) • K.hilbertBasis n (c.face i),
        (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis n (c.face j)⟫_ℝ = 1 := by
    intro j
    rw [sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_left,
        hilbertBasis_apply_self, mul_one, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro i _ hij
      have hne : c.face j ≠ c.face i := fun h ↦ hij (c.face_injective h.symm)
      rw [real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_right,
        hilbertBasis_apply_of_ne K n hne]
      ring
    · simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin]
  push_cast; ring

/-- Combinatorial degree formula in dimension `0`: for the unit simplicial weight `1` on `K`,
`⟪Δ_0^{(1)} e_c, e_c⟫ = \deg_{\mathrm{up}}(c)`. -/
theorem inner_unit_hodgeLaplacian_zero_hilbertBasis (c : K.RealizationCell 0) :
    ⟪K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight 0 (K.hilbertBasis 0 c),
      K.hilbertBasis 0 c⟫_ℝ =
      (K.upDegree 0 c : ℝ) := by
  rw [K.inner_hodgeLaplacian_self, K.weightedOutBoundary_zero, zero_apply, norm_zero,
    zero_pow two_ne_zero, add_zero, norm_sq_adjoint_unit_weightedBoundary_hilbertBasis]

/-- Combinatorial degree formula in positive dimension `m = n + 1`: for the unit simplicial weight
`1` on `K`, `⟪Δ_{n + 1}^{(1)} e_c, e_c⟫ = \deg_{\mathrm{up}}(c) + ((n + 1) + 1)`. -/
theorem inner_unit_hodgeLaplacian_succ_hilbertBasis (n : ℕ) (c : K.RealizationCell (n + 1)) :
    ⟪K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight (n + 1)
        (K.hilbertBasis (n + 1) c), K.hilbertBasis (n + 1) c⟫_ℝ =
      (K.upDegree (n + 1) c : ℝ) + ((n + 1 : ℕ) + 1 : ℝ) := by
  rw [K.inner_hodgeLaplacian_self, norm_sq_adjoint_unit_weightedBoundary_hilbertBasis]
  have hnorm : ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight (n + 1)
        (K.hilbertBasis (n + 1) c)‖ ^ 2 =
      ‖K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n
        (K.hilbertBasis (n + 1) c)‖ ^ 2 := rfl
  rw [hnorm, norm_sq_unit_weightedBoundary_hilbertBasis]

end UnitWeightDiagonal

end CombinatorialDegree

section CircleAndDiskHodgeWitnesses

/-- On the hollow triangle `S¹₃ = standardSuccSimplexBoundary 1`, the `1`-st harmonic subspace
has dimension `1` for every positive simplicial weight `w`. -/
theorem finrank_harmonicSubspace_standardSuccSimplexBoundary_one
    {w : ∀ n : ℕ, (standardSuccSimplexBoundary 1).RealizationCell n → ℝ}
    (hw : (standardSuccSimplexBoundary 1).IsPositiveSimplicialWeight w) :
    Module.finrank ℝ ((standardSuccSimplexBoundary 1).harmonicSubspace hw 1) = 1 := by
  rw [finrank_harmonicSubspace, bettiNumber_standardSuccSimplexBoundary_one_one]

/-- On the hollow triangle `S¹₃ = standardSuccSimplexBoundary 1`, the `1`-st Hodge Laplacian is
not invertible for any positive simplicial weight `w`. -/
theorem not_isInvertible_hodgeLaplacian_standardSuccSimplexBoundary_one
    {w : ∀ n : ℕ, (standardSuccSimplexBoundary 1).RealizationCell n → ℝ}
    (hw : (standardSuccSimplexBoundary 1).IsPositiveSimplicialWeight w) :
    ¬ ((standardSuccSimplexBoundary 1).hodgeLaplacian hw 1).IsInvertible := by
  rw [isInvertible_hodgeLaplacian_iff, bettiNumber_standardSuccSimplexBoundary_one_one]; decide

/-- On the filled triangle `Δ²₃ = ⊤` on `Fin 3`, the `1`-st Hodge Laplacian is invertible for
every positive simplicial weight `w`. -/
theorem isInvertible_hodgeLaplacian_top_fin_three
    {w : ∀ n : ℕ, (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell n → ℝ}
    (hw : (⊤ : AbstractSimplicialComplex (Fin 3)).IsPositiveSimplicialWeight w) :
    ((⊤ : AbstractSimplicialComplex (Fin 3)).hodgeLaplacian hw 1).IsInvertible := by
  exact ((⊤ : AbstractSimplicialComplex (Fin 3)).isInvertible_hodgeLaplacian_iff hw 1).mpr (by simp)

/-- Non-tautology witness on `Fin 3`: there exists an abstract simplicial complex on `Fin 3`
whose `1`-st unit Hodge Laplacian is not invertible (namely `S¹₃`). -/
theorem exists_not_isInvertible_hodgeLaplacian_fin_three :
    ∃ K : AbstractSimplicialComplex (Fin 3),
      ¬ (K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight 1).IsInvertible :=
  ⟨standardSuccSimplexBoundary 1,
    not_isInvertible_hodgeLaplacian_standardSuccSimplexBoundary_one
      (standardSuccSimplexBoundary 1).isPositiveSimplicialWeight_unitSimplicialWeight⟩

/-- Non-vacuity witness on `Fin 3`: there exists an abstract simplicial complex on `Fin 3`
whose `1`-st unit Hodge Laplacian is invertible (namely `Δ²₃ = ⊤`). -/
theorem exists_isInvertible_hodgeLaplacian_fin_three :
    ∃ K : AbstractSimplicialComplex (Fin 3),
      (K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight 1).IsInvertible :=
  ⟨⊤, isInvertible_hodgeLaplacian_top_fin_three
    (⊤ : AbstractSimplicialComplex (Fin 3)).isPositiveSimplicialWeight_unitSimplicialWeight⟩

end CircleAndDiskHodgeWitnesses

end AbstractSimplicialComplex
