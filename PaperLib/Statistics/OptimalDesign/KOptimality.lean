module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Locally $K$-Optimal Designs, Rayleigh-Quotient Certificates, and Orthogonal-Symmetry Reduction

This module builds on `PaperLib.Statistics.OptimalDesign.Basic` and
`PaperLib.Analysis.Matrix.Perturbation` to develop the theory of locally $K$-optimal
approximate experimental designs, which minimize the Euclidean spectral condition number
$\kappa_2(M(\xi)) = \lambda_{\max}(M(\xi)) / \lambda_{\min}(M(\xi))$ over finite-support designs
with positive-definite Fisher information matrix:

1. **Pushforward designs and finite symmetry averaging**:
   `ProbabilityTheory.DiscreteDesign.map` pushes a discrete design forward along any map
   $\sigma : \mathcal{X} \to \mathcal{Y}$ with exact information-matrix functoriality and
   linear-equivariance congruence $M_g(\sigma_* \xi) = Q M_f(\xi) Q^{\top}$, while
   `ProbabilityTheory.DiscreteDesign.symmAverage` averages pushforwards uniformly over any finite
   nonempty index type $G$.
2. **Extended design condition number and locally $K$-optimal designs**:
   `ProbabilityTheory.designCondNumber` extends `Matrix.l2CondNumber` to `WithTop ℝ` by assigning
   `⊤` outside the positive-definite cone, guarding Mathlib's singular inverse totalization and
   characterizing `ProbabilityTheory.IsLocallyKOptimal` via unconditional minimization over all
   discrete designs.
3. **Spectral `l2CondNumber` bridges via Rayleigh quotients**:
   Eigenvalue-ratio representation $\kappa_2(A) = \lambda_0(A) / \lambda_{|\iota|-1}(A)$, upper
   and lower Rayleigh-quotient bounds, exact attainment, and the isotropic characterization
   $\kappa_2(A) = 1 \iff \exists c > 0,\; A = c I$.
4. **Rayleigh-quotient $K$-optimality certificate, support localization, and orthogonal
   symmetrization**:
   Pointwise squared inner-product bounds against extremal unit vectors certify local
   $K$-optimality and localize the support of every design achieving condition number at most
   $L / \mu$, while averaging along an orthogonally equivariant group action preserves positive
   definiteness and never increases $\kappa_2(M(\xi))$.

## Main declarations

* `ProbabilityTheory.DiscreteDesign.map`, `ProbabilityTheory.DiscreteDesign.symmAverage`,
  `ProbabilityTheory.infoMatrix_map`, `ProbabilityTheory.infoMatrix_map_of_mulVec`,
  `ProbabilityTheory.infoMatrix_symmAverage`.
* `ProbabilityTheory.designCondNumber`, `ProbabilityTheory.one_le_designCondNumber`,
  `ProbabilityTheory.IsLocallyKOptimal`,
  `ProbabilityTheory.isLocallyKOptimal_iff_designCondNumber_le`.
* `ProbabilityTheory.l2CondNumber_eq_eigenvalues₀_div`,
  `ProbabilityTheory.l2CondNumber_le_of_rayleigh`,
  `ProbabilityTheory.le_l2CondNumber_of_rayleigh`,
  `ProbabilityTheory.l2CondNumber_eq_of_rayleigh_attained`,
  `ProbabilityTheory.l2CondNumber_eq_one_iff`.
* `ProbabilityTheory.isLocallyKOptimal_of_rayleigh`,
  `ProbabilityTheory.support_subset_of_l2CondNumber_le_of_rayleigh`,
  `ProbabilityTheory.support_subset_of_isLocallyKOptimal_of_rayleigh`,
  `ProbabilityTheory.infoMatrix_symmAverage_posDef`,
  `ProbabilityTheory.l2CondNumber_infoMatrix_symmAverage_le`,
  `ProbabilityTheory.IsLocallyKOptimal.symmAverage`.

## References

* Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang, *Constructing $K-$optimal designs for different
  Scheff\'{e} models*, arXiv:2210.07922 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### 1. Pushforward Designs and Finite Symmetry Averaging -/

namespace DiscreteDesign
section MapAndSymmAverage

/-- Pushforward discrete design `σ_* ξ` assigning to `y : Y` the total `ξ`-mass of `σ ⁻¹' {y}`. -/
@[expose]
noncomputable def map {X Y : Type*} (σ : X → Y) (ξ : DiscreteDesign X) : DiscreteDesign Y where
  weights := ξ.weights.mapDomain σ
  nonneg y := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun x _ ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> [exact ξ.nonneg x; exact le_rfl]
  sum_weights := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact ξ.sum_weights

theorem map_def {X Y : Type*} (σ : X → Y) (ξ : DiscreteDesign X) :
    (ξ.map σ).weights = ξ.weights.mapDomain σ := rfl

theorem map_apply {X Y : Type*} (σ : X → Y) (ξ : DiscreteDesign X) (y : Y) :
    ξ.map σ y = ∑ x ∈ ξ.support, @ite ℝ (σ x = y) (Classical.propDecidable _) (ξ x) 0 := by
  classical
  rw [apply_eq, map_def, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, ← support_def]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Finsupp.single_apply, apply_eq]; exact if_congr eq_comm rfl rfl

/-- The support of a pushforward design `ξ.map σ` is contained in `ξ.support.image σ`. -/
theorem map_support_subset {X Y : Type*} [DecidableEq Y] (σ : X → Y) (ξ : DiscreteDesign X) :
    (ξ.map σ).support ⊆ ξ.support.image σ := by
  rw [support_def, support_def, map_def]; exact Finsupp.mapDomain_support

/-- Uniform symmetry average `|G|⁻¹ ∑_{g : G} (σ g)_* ξ` of a discrete design `ξ` along a
finite nonempty family of self-maps `σ : G → X → X`. -/
@[expose]
noncomputable def symmAverage {G X : Type*} [Fintype G] [Nonempty G] (σ : G → X → X)
    (ξ : DiscreteDesign X) : DiscreteDesign X :=
  finsetComb Finset.univ (fun _ ↦ (Fintype.card G : ℝ)⁻¹) (fun g ↦ ξ.map (σ g))
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [Finset.card_univ, (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')])

theorem symmAverage_def {G X : Type*} [Fintype G] [Nonempty G] (σ : G → X → X)
    (ξ : DiscreteDesign X) :
    ξ.symmAverage σ = finsetComb Finset.univ (fun _ ↦ (Fintype.card G : ℝ)⁻¹)
      (fun g ↦ ξ.map (σ g)) (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (by simp [Finset.card_univ, (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]) := rfl

@[simp, grind =] theorem symmAverage_apply {G X : Type*} [Fintype G] [Nonempty G] (σ : G → X → X)
    (ξ : DiscreteDesign X) (x : X) :
    ξ.symmAverage σ x = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ξ.map (σ g) x := by
  rw [symmAverage_def, finsetComb_apply, ← Finset.mul_sum]

end MapAndSymmAverage
end DiscreteDesign

section InfoMatrixMapAndSymm

/-- Linear congruence of elementary information matrices: `(Q v)(Q v)ᵀ = Q (v vᵀ) Qᵀ`. -/
theorem elemInfoMatrix_mulVec_eq {ι κ : Type*} [Fintype ι] (Q : Matrix κ ι ℝ) (v : ι → ℝ) :
    elemInfoMatrix (Q *ᵥ v) = Q * elemInfoMatrix v * Qᵀ := by
  ext i j
  simp only [elemInfoMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Pushing a discrete design forward along `σ : X → Y` pulls the regression map back:
`infoMatrix g (ξ.map σ) = infoMatrix (g ∘ σ) ξ`. -/
theorem infoMatrix_map {X Y ι : Type*} (g : Y → ι → ℝ) (σ : X → Y) (ξ : DiscreteDesign X) :
    infoMatrix g (ξ.map σ) = infoMatrix (g ∘ σ) ξ := by
  simp only [infoMatrix_def, DiscreteDesign.support_def, DiscreteDesign.apply_eq,
    DiscreteDesign.map_def]
  change (ξ.weights.mapDomain σ).sum (fun y w ↦ w • elemInfoMatrix (g y)) =
    ξ.weights.sum (fun x w ↦ w • elemInfoMatrix (g (σ x)))
  exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- **Equivariant pushforward congruence**: if `g (σ x) = Q *ᵥ f x` for all `x : X`, then
`infoMatrix g (ξ.map σ) = Q * infoMatrix f ξ * Qᵀ`. -/
theorem infoMatrix_map_of_mulVec {X Y ι κ : Type*} [Fintype ι] {f : X → ι → ℝ}
    {g : Y → κ → ℝ} {σ : X → Y} {Q : Matrix κ ι ℝ} (ξ : DiscreteDesign X)
    (h : ∀ x : X, g (σ x) = Q *ᵥ f x) :
    infoMatrix g (ξ.map σ) = Q * infoMatrix f ξ * Qᵀ := by
  rw [infoMatrix_map, infoMatrix_def, infoMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Function.comp_apply, h x, elemInfoMatrix_mulVec_eq, Matrix.mul_smul, Matrix.smul_mul]

/-- The Fisher information matrix of a symmetry-averaged design `ξ.symmAverage σ` is the uniform
average of the pushforward information matrices `infoMatrix f (ξ.map (σ g))`. -/
theorem infoMatrix_symmAverage {G X ι : Type*} [Fintype G] [Nonempty G] (f : X → ι → ℝ)
    (σ : G → X → X) (ξ : DiscreteDesign X) :
    infoMatrix f (ξ.symmAverage σ) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, infoMatrix f (ξ.map (σ g)) := by
  rw [DiscreteDesign.symmAverage_def, infoMatrix_finsetComb, Finset.smul_sum]

end InfoMatrixMapAndSymm

/-! ### 2. Extended Design Condition Number and Locally $K$-Optimal Designs -/

section DesignCondNumberAndKOptimal
variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extended Euclidean condition number valued in `WithTop ℝ`: equals `(M.l2CondNumber : WithTop ℝ)`
when `M.PosDef` and `⊤` otherwise, avoiding Mathlib's `0` convention on singular matrices. -/
@[expose]
noncomputable def designCondNumber (M : Matrix ι ι ℝ) : WithTop ℝ := by
  classical exact if M.PosDef then (M.l2CondNumber : WithTop ℝ) else ⊤

theorem designCondNumber_def (M : Matrix ι ι ℝ) :
    designCondNumber M =
      @ite (WithTop ℝ) M.PosDef (Classical.propDecidable _) (M.l2CondNumber : WithTop ℝ) ⊤ := rfl

/-- On positive-definite matrices, `designCondNumber` coerces `Matrix.l2CondNumber`. -/
theorem designCondNumber_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    designCondNumber M = (M.l2CondNumber : WithTop ℝ) := by simp [designCondNumber_def, hM]

/-- Outside the positive-definite cone, `designCondNumber` evaluates to `⊤`. -/
theorem designCondNumber_of_not_posDef {M : Matrix ι ι ℝ} (hM : ¬ M.PosDef) :
    designCondNumber M = ⊤ := by simp [designCondNumber_def, hM]

/-- On any nonempty finite index type `ι`, `1 ≤ designCondNumber M` for every square matrix `M`. -/
theorem one_le_designCondNumber [Nonempty ι] (M : Matrix ι ι ℝ) :
    (1 : WithTop ℝ) ≤ designCondNumber M := by
  by_cases hM : M.PosDef
  · rw [designCondNumber_of_posDef hM, ← WithTop.coe_one, WithTop.coe_le_coe]
    exact Matrix.one_le_l2CondNumber hM.isUnit
  · rw [designCondNumber_of_not_posDef hM]; exact le_top

/-- A discrete design `ξ_star` is **locally $K$-optimal** for `f : X → ι → ℝ` if its information
matrix `infoMatrix f ξ_star` is positive definite and minimizes `Matrix.l2CondNumber` among all
discrete designs with positive-definite information matrix. -/
@[expose]
def IsLocallyKOptimal (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) : Prop :=
  (infoMatrix f ξ_star).PosDef ∧
    ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
      (infoMatrix f ξ_star).l2CondNumber ≤ (infoMatrix f ξ).l2CondNumber

theorem isLocallyKOptimal_def (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsLocallyKOptimal f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧
      ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        (infoMatrix f ξ_star).l2CondNumber ≤ (infoMatrix f ξ).l2CondNumber := Iff.rfl

theorem isLocallyKOptimal_iff (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsLocallyKOptimal f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧
      ∀ ξ : DiscreteDesign X, (infoMatrix f ξ).PosDef →
        (infoMatrix f ξ_star).l2CondNumber ≤ (infoMatrix f ξ).l2CondNumber := Iff.rfl

/-- Characterization of `IsLocallyKOptimal` via unconditional minimization of the `WithTop ℝ`-valued
`designCondNumber` over all discrete designs on `X`. -/
theorem isLocallyKOptimal_iff_designCondNumber_le (f : X → ι → ℝ) (ξ_star : DiscreteDesign X) :
    IsLocallyKOptimal f ξ_star ↔ (infoMatrix f ξ_star).PosDef ∧ ∀ ξ : DiscreteDesign X,
      designCondNumber (infoMatrix f ξ_star) ≤ designCondNumber (infoMatrix f ξ) := by
  refine ⟨fun ⟨hpos_star, hle⟩ ↦ ⟨hpos_star, fun ξ ↦ ?_⟩,
    fun ⟨hpos_star, hle⟩ ↦ ⟨hpos_star, fun ξ hpos ↦ ?_⟩⟩
  · by_cases hpos : (infoMatrix f ξ).PosDef
    · rw [designCondNumber_of_posDef hpos_star, designCondNumber_of_posDef hpos,
        WithTop.coe_le_coe]; exact hle ξ hpos
    · rw [designCondNumber_of_not_posDef hpos]; exact le_top
  · have h := hle ξ
    rwa [designCondNumber_of_posDef hpos_star, designCondNumber_of_posDef hpos,
      WithTop.coe_le_coe] at h

end DesignCondNumberAndKOptimal

/-! ### 3. Spectral `l2CondNumber` Bridges via Rayleigh Quotients -/

section SpectralCondNumber

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real positive-definite matrix `A`, the Euclidean quadratic form `⟪v, A v⟫_ℝ` is strictly
positive on every nonzero vector `v : EuclideanSpace ℝ ι`. -/
theorem inner_toEuclideanLin_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hv_ofLp : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv_ofLp
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  rwa [hinner]

private lemma exists_unit_inner_eq_eigenvalues₀ {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ⟪u, A.toEuclideanLin u⟫_ℝ = hA.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let u : EuclideanSpace ℝ ι := hA.eigenvectorBasis (e k)
  have hu : ‖u‖ = 1 := hA.eigenvectorBasis.norm_eq_one (e k)
  refine ⟨u, hu, ?_⟩
  have heig : A.toEuclideanLin u = hA.eigenvalues₀ k • u := by
    rw [← hA.eigenvalues_apply_equivOfCardEq k]
    exact hA.toEuclideanLin_eigenvectorBasis (e k)
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]

section Nonempty

variable [Nonempty ι]

private lemma eigenvalues₀_last_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hA.eigenvalues_pos (e ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)

/-- **Eigenvalue-ratio formula for `Matrix.l2CondNumber`**: for a positive-definite real matrix `A`
on a nonempty finite index type `ι`, `A.l2CondNumber` equals `λ_max(A) / λ_min(A)` in Mathlib's
nonincreasing enumeration `eigenvalues₀`. -/
theorem l2CondNumber_eq_eigenvalues₀_div {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.l2CondNumber =
      hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        hA.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  set idxMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set idxMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hspec := hA.isHermitian.spectrum_real_eq_range_eigenvalues
  have hmin : IsLeast (spectrum ℝ A) (hA.isHermitian.eigenvalues₀ idxMin) := by
    rw [hspec]
    refine ⟨⟨e idxMin, hA.isHermitian.eigenvalues_apply_equivOfCardEq idxMin⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← e.apply_symm_apply i, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hA.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idxMin]; omega)
  have hmax : IsGreatest (spectrum ℝ A) (hA.isHermitian.eigenvalues₀ idxMax) := by
    rw [hspec]
    refine ⟨⟨e idxMax, hA.isHermitian.eigenvalues_apply_equivOfCardEq idxMax⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← e.apply_symm_apply i, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm i))
  exact hA.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax

/-- **Rayleigh-quotient upper bound on `Matrix.l2CondNumber`**: if `A.PosDef`, `0 < μ`, and
`μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ ≤ L * ‖v‖ ^ 2` for all `v : EuclideanSpace ℝ ι`, then
`A.l2CondNumber ≤ L / μ`. -/
theorem l2CondNumber_le_of_rayleigh {A : Matrix ι ι ℝ} (hA : A.PosDef) {μ L : ℝ} (hμ : 0 < μ)
    (hray : ∀ v : EuclideanSpace ℝ ι,
      μ * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ ∧ ⟪v, A.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2) :
    A.l2CondNumber ≤ L / μ := by
  set idxMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set idxMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  obtain ⟨u_max, hu_max_norm, hu_max_eq⟩ := exists_unit_inner_eq_eigenvalues₀ hA.isHermitian idxMax
  obtain ⟨u_min, hu_min_norm, hu_min_eq⟩ := exists_unit_inner_eq_eigenvalues₀ hA.isHermitian idxMin
  have hmax_le : hA.isHermitian.eigenvalues₀ idxMax ≤ L := by
    have h := (hray u_max).2
    rwa [hu_max_eq, hu_max_norm, one_pow, mul_one] at h
  have hμ_le : μ ≤ hA.isHermitian.eigenvalues₀ idxMin := by
    have h := (hray u_min).1
    rwa [hu_min_eq, hu_min_norm, one_pow, mul_one] at h
  have hmin_le_max : hA.isHermitian.eigenvalues₀ idxMin ≤ hA.isHermitian.eigenvalues₀ idxMax :=
    hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le idxMin)
  rw [l2CondNumber_eq_eigenvalues₀_div hA]
  exact div_le_div₀ (hμ.le.trans (hμ_le.trans (hmin_le_max.trans hmax_le))) hmax_le hμ hμ_le

/-- **Rayleigh-quotient lower bound on `Matrix.l2CondNumber`**: for `A.PosDef` and any unit vectors
`u, v : EuclideanSpace ℝ ι`, `⟪u, A u⟫_ℝ / ⟪v, A v⟫_ℝ ≤ A.l2CondNumber`. -/
theorem le_l2CondNumber_of_rayleigh {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, A.toEuclideanLin u⟫_ℝ / ⟪v, A.toEuclideanLin v⟫_ℝ ≤ A.l2CondNumber := by
  have hu_le : ⟪u, A.toEuclideanLin u⟫_ℝ ≤ hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    simpa [hu] using (hA.isHermitian.rayleigh_sandwich_toEuclideanLin u).2
  have hv_ge :
      hA.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        ⟪v, A.toEuclideanLin v⟫_ℝ := by
    simpa [hv] using (hA.isHermitian.rayleigh_sandwich_toEuclideanLin v).1
  have hmin_pos := eigenvalues₀_last_pos_of_posDef hA
  have hmax_nn : 0 ≤ hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hA.posSemidef.eigenvalues₀_nonneg _
  rw [l2CondNumber_eq_eigenvalues₀_div hA]
  exact div_le_div₀ hmax_nn hu_le hmin_pos hv_ge

/-- **Exact Rayleigh-quotient attainment for `Matrix.l2CondNumber`**: if `A.PosDef` satisfies the
global Rayleigh sandwich `μ * ‖w‖ ^ 2 ≤ ⟪w, A w⟫_ℝ ≤ L * ‖w‖ ^ 2` and attains `L` and `μ` on unit
vectors `u` and `v`, then `A.l2CondNumber = L / μ`. -/
theorem l2CondNumber_eq_of_rayleigh_attained {A : Matrix ι ι ℝ} (hA : A.PosDef) {μ L : ℝ}
    (hray : ∀ w : EuclideanSpace ℝ ι,
      μ * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ ∧ ⟪w, A.toEuclideanLin w⟫_ℝ ≤ L * ‖w‖ ^ 2)
    {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu_eq : ⟪u, A.toEuclideanLin u⟫_ℝ = L) (hv_eq : ⟪v, A.toEuclideanLin v⟫_ℝ = μ) :
    A.l2CondNumber = L / μ := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hμ_pos : 0 < μ := hv_eq ▸ inner_toEuclideanLin_pos_of_posDef hA hv_ne
  refine le_antisymm (l2CondNumber_le_of_rayleigh hA hμ_pos hray) ?_
  simpa only [hu_eq, hv_eq] using le_l2CondNumber_of_rayleigh hA hu hv

/-- **Isotropic characterization of minimal condition number**: on a nonempty finite index type `ι`,
a positive-definite real matrix `A` satisfies `A.l2CondNumber = 1` if and only if `A = c • 1` for
some `c > 0`. -/
theorem l2CondNumber_eq_one_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.l2CondNumber = 1 ↔ ∃ c : ℝ, 0 < c ∧ A = c • 1 := by
  refine ⟨fun hcond ↦ ?_, fun ⟨c, hc_pos, hAc⟩ ↦ ?_⟩
  · set idxMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    set idxMin : Fin (Fintype.card ι) :=
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hmin_pos := eigenvalues₀_last_pos_of_posDef hA
    rw [l2CondNumber_eq_eigenvalues₀_div hA, div_eq_one_iff_eq hmin_pos.ne'] at hcond
    set c : ℝ := hA.isHermitian.eigenvalues₀ idxMin
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have heig : ∀ i : ι, hA.isHermitian.eigenvalues i = c := fun i ↦ by
      rw [← e.apply_symm_apply i, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
      refine le_antisymm ?_
        (hA.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idxMin]; omega))
      rw [← hcond]
      exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm i))
    refine ⟨c, hmin_pos, ?_⟩
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) =
        c • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, heig]
    rw [hdiag, map_smul, map_one]
  · rw [hAc, Matrix.l2CondNumber_smul_of_ne_zero _ hc_pos.ne', Matrix.l2CondNumber_one]

end Nonempty

end SpectralCondNumber

/-! ### 4. Rayleigh-Quotient $K$-Optimality Certificate and Support Localization -/

section RayleighCertificate

private lemma inner_toEuclideanLin_infoMatrix {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ : DiscreteDesign X) (u : EuclideanSpace ℝ ι) :
    ⟪u, (infoMatrix f ξ).toEuclideanLin u⟫_ℝ =
      ∑ x ∈ ξ.support, ξ x * (⟪u, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2 := by
  have hdot : ⟪u, (infoMatrix f ξ).toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (infoMatrix f ξ *ᵥ u.ofLp) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  rw [hdot, dotProduct_infoMatrix_mulVec]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show ⟪u, WithLp.toLp 2 (f x)⟫_ℝ = u.ofLp ⬝ᵥ f x by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]

private lemma nonempty_of_unit_vec {ι : Type*} [Fintype ι] {u : EuclideanSpace ℝ ι}
    (hu : ‖u‖ = 1) : Nonempty ι := by
  by_contra! h; simp [Subsingleton.elim u 0] at hu

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Rayleigh-quotient $K$-optimality certificate**: if `ξ_star` has positive-definite information
matrix with condition number `L / μ` and unit vectors `u_max, u_min` satisfy the pointwise bound
`(L / μ) * ⟪u_min, f x⟫_ℝ ^ 2 ≤ ⟪u_max, f x⟫_ℝ ^ 2` for every `x : X`, then `ξ_star` is locally
$K$-optimal for `f`. (Note that `‖u_max‖ = 1` and `(infoMatrix f ξ_star).PosDef` automatically
imply `1 ≤ L / μ`, ruling out `μ = 0`.) -/
theorem isLocallyKOptimal_of_rayleigh {f : X → ι → ℝ} {ξ_star : DiscreteDesign X}
    (hpos : (infoMatrix f ξ_star).PosDef) {μ L : ℝ}
    (hcond : (infoMatrix f ξ_star).l2CondNumber = L / μ)
    {u_max u_min : EuclideanSpace ℝ ι} (hu_max : ‖u_max‖ = 1) (hu_min : ‖u_min‖ = 1)
    (hpt : ∀ x : X, (L / μ) * (⟪u_min, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2 ≤
      (⟪u_max, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2) :
    IsLocallyKOptimal f ξ_star := by
  have _ : Nonempty ι := nonempty_of_unit_vec hu_max
  refine ⟨hpos, fun ξ hξ ↦ ?_⟩; rw [hcond]
  have hsum : (L / μ) * ⟪u_min, (infoMatrix f ξ).toEuclideanLin u_min⟫_ℝ ≤
      ⟪u_max, (infoMatrix f ξ).toEuclideanLin u_max⟫_ℝ := by
    rw [inner_toEuclideanLin_infoMatrix, inner_toEuclideanLin_infoMatrix, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm (L / μ) (ξ x), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpt x) (ξ.apply_nonneg x)
  have hu_min_ne : u_min ≠ 0 := fun h0 ↦ by simp [h0] at hu_min
  exact ((le_div_iff₀ (inner_toEuclideanLin_pos_of_posDef hξ hu_min_ne)).mpr hsum).trans
    (le_l2CondNumber_of_rayleigh hξ hu_max hu_min)

/-- **Rayleigh-quotient support localization**: under the pointwise bound
`(L / μ) * ⟪u_min, f x⟫_ℝ ^ 2 ≤ ⟪u_max, f x⟫_ℝ ^ 2` with strict inequality outside `S ⊆ X`, every
discrete design `ξ` with `(infoMatrix f ξ).PosDef` and `(infoMatrix f ξ).l2CondNumber ≤ L / μ` has
support contained in `S`. -/
theorem support_subset_of_l2CondNumber_le_of_rayleigh {f : X → ι → ℝ} {S : Set X} {μ L : ℝ}
    {u_max u_min : EuclideanSpace ℝ ι} (hu_max : ‖u_max‖ = 1) (hu_min : ‖u_min‖ = 1)
    (hpt : ∀ x : X, (L / μ) * (⟪u_min, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2 ≤
      (⟪u_max, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2)
    (hstrict : ∀ x : X, x ∉ S → (L / μ) * (⟪u_min, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2 <
      (⟪u_max, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2)
    {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef)
    (hle : (infoMatrix f ξ).l2CondNumber ≤ L / μ) :
    (ξ.support : Set X) ⊆ S := by
  have _ : Nonempty ι := nonempty_of_unit_vec hu_max
  intro x₀ hx₀; rw [Finset.mem_coe] at hx₀; by_contra hx₀S
  have hsum_lt : (L / μ) * ⟪u_min, (infoMatrix f ξ).toEuclideanLin u_min⟫_ℝ <
      ⟪u_max, (infoMatrix f ξ).toEuclideanLin u_max⟫_ℝ := by
    rw [inner_toEuclideanLin_infoMatrix, inner_toEuclideanLin_infoMatrix, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, hx₀, ?_⟩
    · rw [← mul_assoc, mul_comm (L / μ) (ξ x), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpt x) (ξ.apply_nonneg x)
    · rw [← mul_assoc, mul_comm (L / μ) (ξ x₀), mul_assoc]
      exact mul_lt_mul_of_pos_left (hstrict x₀ hx₀S) (ξ.apply_pos_of_mem_support hx₀)
  have hu_min_ne : u_min ≠ 0 := fun h0 ↦ by simp [h0] at hu_min
  have hlt_cond : L / μ < (infoMatrix f ξ).l2CondNumber :=
    ((lt_div_iff₀ (inner_toEuclideanLin_pos_of_posDef hpos hu_min_ne)).mpr hsum_lt).trans_le
      (le_l2CondNumber_of_rayleigh hpos hu_max hu_min)
  exact lt_irrefl (L / μ) (hlt_cond.trans_le hle)

/-- Every locally $K$-optimal design `ξ` has support contained in `S` whenever a reference design
`ξ_star` satisfies the Rayleigh certificate with strict inequality outside `S`. -/
theorem support_subset_of_isLocallyKOptimal_of_rayleigh {f : X → ι → ℝ} {S : Set X}
    {ξ_star : DiscreteDesign X} (hpos_star : (infoMatrix f ξ_star).PosDef) {μ L : ℝ}
    (hcond : (infoMatrix f ξ_star).l2CondNumber = L / μ)
    {u_max u_min : EuclideanSpace ℝ ι} (hu_max : ‖u_max‖ = 1) (hu_min : ‖u_min‖ = 1)
    (hpt : ∀ x : X, (L / μ) * (⟪u_min, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2 ≤
      (⟪u_max, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2)
    (hstrict : ∀ x : X, x ∉ S → (L / μ) * (⟪u_min, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2 <
      (⟪u_max, WithLp.toLp 2 (f x)⟫_ℝ) ^ 2)
    {ξ : DiscreteDesign X} (hopt : IsLocallyKOptimal f ξ) :
    (ξ.support : Set X) ⊆ S :=
  support_subset_of_l2CondNumber_le_of_rayleigh hu_max hu_min hpt hstrict hopt.1
    ((hopt.2 ξ_star hpos_star).trans_eq hcond)

end RayleighCertificate

/-! ### 5. Orthogonal-Group Symmetrization Inequality -/

section OrthogonalSymmetrization

private lemma infoMatrix_symmAverage_eq_orthogonal_avg {G X ι : Type*} [Fintype G] [Nonempty G]
    [Fintype ι] {f : X → ι → ℝ} {σ : G → X → X} {Q : G → Matrix ι ι ℝ}
    (hf : ∀ g x, f (σ g x) = Q g *ᵥ f x) (ξ : DiscreteDesign X) :
    infoMatrix f (ξ.symmAverage σ) =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, Q g * infoMatrix f ξ * (Q g)ᵀ := by
  rw [infoMatrix_symmAverage]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ infoMatrix_map_of_mulVec ξ (hf g)

variable {G X ι : Type*} [Fintype G] [Nonempty G] [Fintype ι] [DecidableEq ι]

/-- **Positive definiteness under orthogonal symmetrization**: if `f (σ g x) = Q g *ᵥ f x` with
`Q g ∈ Matrix.unitaryGroup ι ℝ` for all `g : G` and `(infoMatrix f ξ).PosDef`, then
`(infoMatrix f (ξ.symmAverage σ)).PosDef`. -/
theorem infoMatrix_symmAverage_posDef {f : X → ι → ℝ} {σ : G → X → X} {Q : G → Matrix ι ι ℝ}
    (hQ : ∀ g : G, Q g ∈ Matrix.unitaryGroup ι ℝ) (hf : ∀ g x, f (σ g x) = Q g *ᵥ f x)
    {ξ : DiscreteDesign X} (hpos : (infoMatrix f ξ).PosDef) :
    (infoMatrix f (ξ.symmAverage σ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨infoMatrix_isHermitian f (ξ.symmAverage σ), fun {v} hv ↦ ?_⟩
  rw [infoMatrix_symmAverage_eq_orthogonal_avg hf ξ, star_trivial, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine mul_pos hcard_pos (Finset.sum_pos (fun g _ ↦ ?_) Finset.univ_nonempty)
  have hQ_mul : Q g * (Q g)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp (hQ g))
  have hQv_ne : (Q g)ᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← hQ_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hquad : v ⬝ᵥ ((Q g * infoMatrix f ξ * (Q g)ᵀ) *ᵥ v) =
      ((Q g)ᵀ *ᵥ v) ⬝ᵥ (infoMatrix f ξ *ᵥ ((Q g)ᵀ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  rw [hquad]
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hQv_ne

/-- **Orthogonal-group symmetrization inequality for `Matrix.l2CondNumber`**: averaging a design
`ξ` with `(infoMatrix f ξ).PosDef` along an orthogonally equivariant action `f (σ g x) = Q g *ᵥ f x`
(`Q g ∈ Matrix.unitaryGroup ι ℝ`) never increases the Euclidean spectral condition number:
`(infoMatrix f (ξ.symmAverage σ)).l2CondNumber ≤ (infoMatrix f ξ).l2CondNumber`. -/
theorem l2CondNumber_infoMatrix_symmAverage_le {f : X → ι → ℝ} {σ : G → X → X}
    {Q : G → Matrix ι ι ℝ} (hQ : ∀ g : G, Q g ∈ Matrix.unitaryGroup ι ℝ)
    (hf : ∀ g x, f (σ g x) = Q g *ᵥ f x) {ξ : DiscreteDesign X}
    (hpos : (infoMatrix f ξ).PosDef) :
    (infoMatrix f (ξ.symmAverage σ)).l2CondNumber ≤ (infoMatrix f ξ).l2CondNumber := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [Subsingleton.elim (infoMatrix f (ξ.symmAverage σ)) (infoMatrix f ξ)]
  · set M := infoMatrix f ξ
    set M_avg := infoMatrix f (ξ.symmAverage σ)
    have hpos_avg : M_avg.PosDef := infoMatrix_symmAverage_posDef hQ hf hpos
    set μ := hpos.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set L := hpos.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    rw [l2CondNumber_eq_eigenvalues₀_div hpos]
    refine l2CondNumber_le_of_rayleigh hpos_avg (eigenvalues₀_last_pos_of_posDef hpos) fun v ↦ ?_
    have havg_inner : ⟪v, M_avg.toEuclideanLin v⟫_ℝ = (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, ⟪(Q g)ᵀ.toEuclideanLin v, M.toEuclideanLin ((Q g)ᵀ.toEuclideanLin v)⟫_ℝ := by
      rw [show M_avg = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, Q g * M * (Q g)ᵀ from
        infoMatrix_symmAverage_eq_orthogonal_avg hf ξ, map_smul, LinearMap.smul_apply,
        real_inner_smul_right, map_sum, LinearMap.sum_apply, inner_sum]
      refine congrArg ((Fintype.card G : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
      simpa only [Matrix.toEuclideanCLM_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose (𝕜 := ℝ) (Q g) M v v
    have hnorm_rot : ∀ g : G, ‖(Q g)ᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := fun g ↦ by
      have hQT_mem : (Q g)ᵀ ∈ Matrix.unitaryGroup ι ℝ := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem (hQ g)
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simpa only [Matrix.toEuclideanCLM_apply] using
        (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hQT_mem) v v
    have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    rw [havg_inner]; constructor
    · calc
        μ * ‖v‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, μ * ‖v‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]
        _ ≤ (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, ⟪(Q g)ᵀ.toEuclideanLin v, M.toEuclideanLin ((Q g)ᵀ.toEuclideanLin v)⟫_ℝ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ by
            rw [← hnorm_rot g]; exact (hpos.isHermitian.rayleigh_sandwich_toEuclideanLin _).1)
            (inv_nonneg.mpr hcard_pos.le)
    · calc
        (Fintype.card G : ℝ)⁻¹ *
            ∑ g : G, ⟪(Q g)ᵀ.toEuclideanLin v, M.toEuclideanLin ((Q g)ᵀ.toEuclideanLin v)⟫_ℝ
          ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, L * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ by
            rw [← hnorm_rot g]; exact (hpos.isHermitian.rayleigh_sandwich_toEuclideanLin _).2)
            (inv_nonneg.mpr hcard_pos.le)
        _ = L * ‖v‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- **Orthogonal-symmetry preservation of local $K$-optimality**: if `ξ_star` is locally
$K$-optimal for `f` and `f (σ g x) = Q g *ᵥ f x` with `Q g ∈ Matrix.unitaryGroup ι ℝ`, then
`ξ_star.symmAverage σ` is also locally $K$-optimal for `f` with the same condition number. -/
theorem IsLocallyKOptimal.symmAverage {f : X → ι → ℝ} {σ : G → X → X} {Q : G → Matrix ι ι ℝ}
    (hQ : ∀ g : G, Q g ∈ Matrix.unitaryGroup ι ℝ) (hf : ∀ g x, f (σ g x) = Q g *ᵥ f x)
    {ξ_star : DiscreteDesign X} (hopt : IsLocallyKOptimal f ξ_star) :
    IsLocallyKOptimal f (ξ_star.symmAverage σ) ∧
      (infoMatrix f (ξ_star.symmAverage σ)).l2CondNumber = (infoMatrix f ξ_star).l2CondNumber := by
  have hpos_avg := infoMatrix_symmAverage_posDef hQ hf hopt.1
  have heq := le_antisymm (l2CondNumber_infoMatrix_symmAverage_le hQ hf hopt.1)
    (hopt.2 (ξ_star.symmAverage σ) hpos_avg)
  exact ⟨⟨hpos_avg, fun ξ hξ ↦ heq ▸ hopt.2 ξ hξ⟩, heq⟩

end OrthogonalSymmetrization

end ProbabilityTheory
