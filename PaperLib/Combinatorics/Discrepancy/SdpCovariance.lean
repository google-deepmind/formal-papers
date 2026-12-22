module

public import PaperLib.Combinatorics.Discrepancy.SdpMatrixExistence
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral Sampling Probability Distributions and SDP Covariance Lemmas

This module constructs the discrete spectral sampling probability mass function associated with a
nonzero positive semidefinite matrix $U \in \mathbb{R}^{\iota \times \iota}$ and derives the
Bansal--Jiang covariance existence theorems under standard Lean axioms.

1. **Finite-sum and Bochner-integral transfer (`Discrepancy.tsum_map_ofFintype`,
   `Discrepancy.integral_eq_tsum_of_support_finite`)**: general pushforward formulas transferring
   `tsum` expectations along `(p.map f)` for any `p : PMF β` on a finite type `β`, together with
   Bochner integral reduction on finite-support `PMF`s.
2. **Spectral sampling distribution (`Discrepancy.spectralWeights`,
   `Discrepancy.spectralSignedVec`, `Discrepancy.spectralSamplingPMF`)**: given
   $U \succeq 0$ with $\mathrm{tr}(U) > 0$, assign probability $\rho_t / (2\,\mathrm{tr}(U))$ to
   each signed eigenvector $\pm e_t$ in an orthonormal eigenbasis of $U$. Every vector in the
   support is a unit vector in $\mathbb{R}^\iota$ (hence entrywise bounded by $1$ in magnitude) and
   lies in $W^\perp$ whenever $U$ annihilates $W$.
3. **Moments and diagonal-dominance covariance bounds
   (`Discrepancy.matrix_eq_sum_eigenvalues_vecMulVec`,
   `Discrepancy.spectralSamplingPMF_mean_zero_tsum`,
   `Discrepancy.spectralSamplingPMF_second_moment_eq`,
   `Discrepancy.spectralSamplingPMF_coord_cov_le`,
   `Discrepancy.spectralSamplingPMF_row_cov_le`)**: symmetry yields zero mean, the spectral
   rank-one decomposition $U = \sum_t \rho_t e_t e_t^\top$ yields exact second moments
   $\mathbb{E}[(a^\top v)(b^\top v)] = a^\top U b / \mathrm{tr}(U)$, and diagonal dominance of
   $U$ and $E U E^\top$ transfers to coordinate and row-group quadratic covariance inequalities
   (in both `tsum` and Bochner-integral forms).
4. **Existence under budget and tenth-space conditions
   (`Discrepancy.exists_pmf_covariance_diag_dom`,
   `Discrepancy.exists_pmf_covariance_diag_dom_integral`,
   `Discrepancy.exists_pmf_covariance_tenth`,
   `Discrepancy.exists_pmf_covariance_tenth_integral`)**: combining
   `Discrepancy.exists_psdMatrix_diag_dom` with `Discrepancy.spectralSamplingPMF` yields the
   finite-support signed-eigenvector distribution satisfying all subspace, moment, and covariance
   bounds, together with sharpness obstructions for $W = \top$ and a concrete non-vacuous witness on
   $\mathrm{Fin}\,10$.

## Main declarations

- `Discrepancy.tsum_map_ofFintype`, `Discrepancy.integral_eq_tsum_of_support_finite`: finite-type
  `PMF.map` expectation transfer and finite-support Bochner integral identity.
- `Discrepancy.spectralWeights`, `Discrepancy.spectralSignedVec`,
  `Discrepancy.spectralSamplingPMF`: spectral sampling weights, signed eigenvectors, and pushforward
  `PMF` on $\mathbb{R}^\iota$.
- `Discrepancy.spectralSamplingPMF_unit_norm`, `Discrepancy.spectralSamplingPMF_mem_orthogonal`,
  `Discrepancy.spectralSamplingPMF_mean_zero_tsum`,
  `Discrepancy.spectralSamplingPMF_second_moment_eq`,
  `Discrepancy.spectralSamplingPMF_coord_cov_le`, `Discrepancy.spectralSamplingPMF_row_cov_le`:
  support geometry, zero mean, exact second-moment matrix formula, and coordinate/row-group
  covariance inequalities.
- `Discrepancy.exists_pmf_covariance_diag_dom`,
  `Discrepancy.exists_pmf_covariance_diag_dom_integral`,
  `Discrepancy.exists_pmf_covariance_tenth`, `Discrepancy.exists_pmf_covariance_tenth_integral`:
  general budget and tenth-space covariance distribution existence theorems.
- `Discrepancy.not_exists_unit_mem_orthogonal_top`,
  `Discrepancy.not_exists_pmf_unit_mem_orthogonal_top`,
  `Discrepancy.not_finrank_top_le_card_div_ten`,
  `Discrepancy.exists_pmf_covariance_tenth_nonvacuous_witness`: sharpness obstructions and
  non-vacuity witness on $\mathrm{Fin}\,10$.

## References

* Dylan J. Altschuler, *Improved Algorithms for Beck--Fiala with Bounded Sets*, arXiv:2609.19714
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Discrepancy

open Matrix WithLp
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Section 1: Finite-Support PMF Transfer Helpers -/

section PmfTransfer

/-- Pushing forward a `PMF β` on a finite type `β` along `f : β → α` converts a weighted `tsum`
on `α` into a finite sum over `β`. -/
theorem tsum_map_ofFintype {α β M : Type*} [Fintype β]
    [AddCommMonoid M] [Module ℝ M] [TopologicalSpace M]
    (p : PMF β) (f : β → α) (g : α → M) :
    ∑' x : α, ((p.map f) x).toReal • g x = ∑ y : β, (p y).toReal • g (f y) := by
  classical
  let s : Finset α := Finset.univ.image f
  have hzero : ∀ x ∉ s, ((p.map f) x).toReal • g x = 0 := by
    intro x hx
    have hx_ne : ∀ y : β, x ≠ f y := fun y hxy ↦
      hx (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hxy.symm⟩)
    have hmap0 : (p.map f) x = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hx_ne y)
    simp [hmap0]
  rw [tsum_eq_sum hzero]
  have hpoint : ∀ x : α, ((p.map f) x).toReal =
      ∑ y : β, if x = f y then (p y).toReal else 0 := by
    intro x
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    · intro y _
      split_ifs
      · exact PMF.apply_ne_top p y
      · exact ENNReal.zero_ne_top
  calc ∑ x ∈ s, ((p.map f) x).toReal • g x
    _ = ∑ x ∈ s, (∑ y : β, if x = f y then (p y).toReal else 0) • g x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hpoint x]
    _ = ∑ x ∈ s, ∑ y : β, if x = f y then (p y).toReal • g x else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ y : β, ∑ x ∈ s, if x = f y then (p y).toReal • g x else 0 := Finset.sum_comm
    _ = ∑ y : β, (p y).toReal • g (f y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hy_mem : f y ∈ s := Finset.mem_image_of_mem f (Finset.mem_univ y)
        rw [Finset.sum_eq_single (f y)]
        · simp
        · intro x _ hne
          simp [hne]
        · intro hmem
          exact absurd hy_mem hmem

private lemma tsum_map_ofFintype_mul {α β : Type*} [Fintype β]
    (p : PMF β) (f : β → α) (g : α → ℝ) :
    ∑' x : α, ((p.map f) x).toReal * g x = ∑ y : β, (p y).toReal * g (f y) := by
  simpa only [smul_eq_mul] using tsum_map_ofFintype p f g

/-- On any measurable space with measurable singletons, the Bochner integral against a
finite-support `PMF` equals the corresponding weighted `tsum`. -/
theorem integral_eq_tsum_of_support_finite {α E : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : PMF α) (hsupp : μ.support.Finite) (g : α → E) :
    ∫ x, g x ∂μ.toMeasure = ∑' x, (μ x).toReal • g x := by
  refine PMF.integral_eq_tsum μ g ?_
  rw [← μ.restrict_toMeasure_support]
  exact MeasureTheory.IntegrableOn.of_finite hsupp

end PmfTransfer

/-! ### Section 2: Spectral Sampling PMF Definition and Support Geometry -/

section SpectralSamplingDef

/-- Spectral sampling weights assigning mass $\rho_t / (2\,\mathrm{tr}(U))$ to each pair
`(t, b) : ι × Bool`, where `ρ_t` is the `t`-th eigenvalue of `U`. -/
noncomputable def spectralWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) : ι × Bool → ℝ≥0∞ :=
  fun p ↦ ENNReal.ofReal (hU.isHermitian.eigenvalues p.1 / (2 * U.trace))

/-- Definitional formula for `Discrepancy.spectralWeights`. -/
theorem spectralWeights_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) :
    spectralWeights U hU =
      fun p ↦ ENNReal.ofReal (hU.isHermitian.eigenvalues p.1 / (2 * U.trace)) := by rfl

/-- Evaluation of `Discrepancy.spectralWeights` at a pair `p : ι × Bool`. -/
@[simp, grind =]
theorem spectralWeights_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (p : ι × Bool) :
    spectralWeights U hU p =
      ENNReal.ofReal (hU.isHermitian.eigenvalues p.1 / (2 * U.trace)) := by rfl

/-- When $U \succeq 0$ and $\mathrm{tr}(U) > 0$, `Discrepancy.spectralWeights U hU` sums to $1$
over `ι × Bool`. -/
theorem sum_spectralWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    ∑ p : ι × Bool, spectralWeights U hU p = 1 := by
  have h2tr_pos : 0 < 2 * U.trace := by linarith
  have hnonneg : ∀ t : ι, 0 ≤ hU.isHermitian.eigenvalues t / (2 * U.trace) := fun t ↦
    div_nonneg (hU.eigenvalues_nonneg t) h2tr_pos.le
  calc ∑ p : ι × Bool, spectralWeights U hU p
    _ = ∑ t : ι, ∑ _b : Bool,
          ENNReal.ofReal (hU.isHermitian.eigenvalues t / (2 * U.trace)) := by
        rw [Fintype.sum_prod_type]
        simp [spectralWeights_apply]
    _ = ∑ t : ι,
          (ENNReal.ofReal (hU.isHermitian.eigenvalues t / (2 * U.trace)) +
           ENNReal.ofReal (hU.isHermitian.eigenvalues t / (2 * U.trace))) := by
        refine Finset.sum_congr rfl fun t _ ↦ by rw [Fintype.sum_bool]
    _ = ∑ t : ι, ENNReal.ofReal (hU.isHermitian.eigenvalues t / U.trace) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← ENNReal.ofReal_add (hnonneg t) (hnonneg t)]
        congr 1
        field_simp [hU_tr.ne']
        ring
    _ = ENNReal.ofReal (∑ t : ι, hU.isHermitian.eigenvalues t / U.trace) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro t _
        exact div_nonneg (hU.eigenvalues_nonneg t) hU_tr.le
    _ = ENNReal.ofReal ((∑ t : ι, hU.isHermitian.eigenvalues t) / U.trace) := by
        rw [← Finset.sum_div]
    _ = ENNReal.ofReal (U.trace / U.trace) := by
        congr 2
        exact hU.isHermitian.trace_eq_sum_eigenvalues.symm
    _ = 1 := by
        rw [div_self hU_tr.ne', ENNReal.ofReal_one]

/-- Signed eigenvector map `(t, b) ↦ ± e_t` sending `(t, true)` to the `t`-th eigenvector of `U`
and `(t, false)` to its negation. -/
noncomputable def spectralSignedVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U.PosSemidef) : ι × Bool → (ι → ℝ) :=
  fun p ↦ if p.2 then (hU.isHermitian.eigenvectorBasis p.1).ofLp
    else -(hU.isHermitian.eigenvectorBasis p.1).ofLp

/-- Definitional formula for `Discrepancy.spectralSignedVec`. -/
theorem spectralSignedVec_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U.PosSemidef) :
    spectralSignedVec hU = fun p ↦
      if p.2 then (hU.isHermitian.eigenvectorBasis p.1).ofLp
      else -(hU.isHermitian.eigenvectorBasis p.1).ofLp := by rfl

/-- Evaluation of `Discrepancy.spectralSignedVec` at `p : ι × Bool`. -/
@[simp, grind =]
theorem spectralSignedVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U.PosSemidef) (p : ι × Bool) :
    spectralSignedVec hU p =
      if p.2 then (hU.isHermitian.eigenvectorBasis p.1).ofLp
      else -(hU.isHermitian.eigenvectorBasis p.1).ofLp := by rfl

/-- The spectral sampling probability mass function on `ι → ℝ` attached to a positive semidefinite
matrix `U` with `0 < U.trace`, selecting `± e_t` with probability `ρ_t / (2 * U.trace)`. -/
noncomputable def spectralSamplingPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) : PMF (ι → ℝ) :=
  (PMF.ofFintype (spectralWeights U hU) (sum_spectralWeights U hU hU_tr)).map
    (spectralSignedVec hU)

/-- Definitional formula for `Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    spectralSamplingPMF U hU hU_tr =
      (PMF.ofFintype (spectralWeights U hU) (sum_spectralWeights U hU hU_tr)).map
        (spectralSignedVec hU) := by rfl

/-- Pointwise mass formula for `Discrepancy.spectralSamplingPMF`. -/
@[simp, grind =]
theorem spectralSamplingPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (v : ι → ℝ) :
    spectralSamplingPMF U hU hU_tr v =
      ∑ t : ι,
        ((if v = (hU.isHermitian.eigenvectorBasis t).ofLp then
            ENNReal.ofReal (hU.isHermitian.eigenvalues t / (2 * U.trace))
          else 0) +
         (if v = -(hU.isHermitian.eigenvectorBasis t).ofLp then
            ENNReal.ofReal (hU.isHermitian.eigenvalues t / (2 * U.trace))
          else 0)) := by
  classical
  rw [spectralSamplingPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [spectralSignedVec_apply, spectralWeights_apply]

/-- Membership characterization for the support of `Discrepancy.spectralSamplingPMF`. -/
theorem mem_support_spectralSamplingPMF_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (v : ι → ℝ) :
    v ∈ (spectralSamplingPMF U hU hU_tr).support ↔
      ∃ t : ι, hU.isHermitian.eigenvalues t ≠ 0 ∧
        (v = (hU.isHermitian.eigenvectorBasis t).ofLp ∨
          v = -(hU.isHermitian.eigenvectorBasis t).ofLp) := by
  rw [spectralSamplingPMF_def, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨t, b⟩, hp, rfl⟩
    rw [PMF.mem_support_ofFintype_iff, spectralWeights_apply] at hp
    have hpos : 0 < hU.isHermitian.eigenvalues t / (2 * U.trace) :=
      ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hp)
    have ht_ne : hU.isHermitian.eigenvalues t ≠ 0 := by
      intro ht0
      simp [ht0] at hpos
    refine ⟨t, ht_ne, ?_⟩
    cases b <;> simp [spectralSignedVec_apply]
  · rintro ⟨t, ht_ne, hv | hv⟩
    · refine ⟨(t, true), ?_, by simp [spectralSignedVec_apply, hv]⟩
      rw [PMF.mem_support_ofFintype_iff, spectralWeights_apply]
      have hpos : 0 < hU.isHermitian.eigenvalues t / (2 * U.trace) :=
        div_pos (lt_of_le_of_ne (hU.eigenvalues_nonneg t) (Ne.symm ht_ne))
          (by linarith)
      exact (ENNReal.ofReal_pos.mpr hpos).ne'
    · refine ⟨(t, false), ?_, by simp [spectralSignedVec_apply, hv]⟩
      rw [PMF.mem_support_ofFintype_iff, spectralWeights_apply]
      have hpos : 0 < hU.isHermitian.eigenvalues t / (2 * U.trace) :=
        div_pos (lt_of_le_of_ne (hU.eigenvalues_nonneg t) (Ne.symm ht_ne))
          (by linarith)
      exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- The support of `Discrepancy.spectralSamplingPMF U hU hU_tr` is contained in the finite image of
`Discrepancy.spectralSignedVec hU`. -/
theorem spectralSamplingPMF_support_subset_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    (spectralSamplingPMF U hU hU_tr).support ⊆ Set.range (spectralSignedVec hU) := by
  intro v hv
  rw [spectralSamplingPMF_def, PMF.support_map] at hv
  rcases hv with ⟨p, _, rfl⟩
  exact ⟨p, rfl⟩

/-- The support of `Discrepancy.spectralSamplingPMF U hU hU_tr` is finite. -/
theorem spectralSamplingPMF_support_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    (spectralSamplingPMF U hU hU_tr).support.Finite :=
  (Set.finite_range (spectralSignedVec hU)).subset
    (spectralSamplingPMF_support_subset_image U hU hU_tr)

/-- There exists a `Finset` of cardinality at most `2 * Fintype.card ι` containing the support
of `Discrepancy.spectralSamplingPMF U hU hU_tr`. -/
theorem exists_finset_card_le_support_spectralSamplingPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    ∃ s : Finset (ι → ℝ),
      s.card ≤ 2 * Fintype.card ι ∧
      (spectralSamplingPMF U hU hU_tr).support ⊆ (s : Set (ι → ℝ)) := by
  classical
  refine ⟨Finset.univ.image (spectralSignedVec hU), ?_, ?_⟩
  · calc (Finset.univ.image (spectralSignedVec hU)).card
      _ ≤ (Finset.univ : Finset (ι × Bool)).card := Finset.card_image_le
      _ = Fintype.card (ι × Bool) := Finset.card_univ
      _ = Fintype.card ι * 2 := by simp
      _ = 2 * Fintype.card ι := mul_comm _ _
  · intro v hv
    obtain ⟨p, rfl⟩ := spectralSamplingPMF_support_subset_image U hU hU_tr hv
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ p))

/-- Every vector in the support of `Discrepancy.spectralSamplingPMF` has unit Euclidean norm
`v ⬝ᵥ v = 1`. -/
theorem spectralSamplingPMF_unit_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    ∀ v ∈ (spectralSamplingPMF U hU hU_tr).support, v ⬝ᵥ v = 1 := by
  intro v hv
  obtain ⟨t, _, hv_eq⟩ := (mem_support_spectralSamplingPMF_iff U hU hU_tr v).mp hv
  have hnorm : ‖hU.isHermitian.eigenvectorBasis t‖ ^ 2 = 1 := by
    rw [hU.isHermitian.eigenvectorBasis.orthonormal.1 t, one_pow]
  have hdot : (hU.isHermitian.eigenvectorBasis t).ofLp ⬝ᵥ
      (hU.isHermitian.eigenvectorBasis t).ofLp = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [dotProduct, sq] using hnorm
  rcases hv_eq with rfl | rfl
  · exact hdot
  · simpa [neg_dotProduct, dotProduct_neg] using hdot

/-- Every vector in the support of `Discrepancy.spectralSamplingPMF` has coordinates bounded in
absolute value by $1$. -/
theorem spectralSamplingPMF_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    ∀ v ∈ (spectralSamplingPMF U hU hU_tr).support, ∀ j : ι, |v j| ≤ 1 := by
  intro v hv j
  have hunit := spectralSamplingPMF_unit_norm U hU hU_tr v hv
  have hsq_le : (v j) ^ 2 ≤ 1 := by
    calc (v j) ^ 2 = v j * v j := sq (v j)
      _ ≤ ∑ i : ι, v i * v i :=
          Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ j)
      _ = v ⬝ᵥ v := rfl
      _ = 1 := hunit
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- If $U$ annihilates a subspace $W \subseteq \mathbb{R}^\iota$, then every vector in the
support of `Discrepancy.spectralSamplingPMF` lies in $W^\perp$. -/
theorem spectralSamplingPMF_mem_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (hW : ∀ w ∈ W, U *ᵥ w.ofLp = 0) :
    ∀ v ∈ (spectralSamplingPMF U hU hU_tr).support, WithLp.toLp 2 v ∈ Wᗮ := by
  intro v hv
  obtain ⟨t, ht_ne, hv_eq⟩ := (mem_support_spectralSamplingPMF_iff U hU hU_tr v).mp hv
  rw [Submodule.mem_orthogonal]
  intro w hw
  let e : ι → ℝ := (hU.isHermitian.eigenvectorBasis t).ofLp
  have hinner_eq (x : ι → ℝ) : ⟪w, WithLp.toLp 2 x⟫_ℝ = w.ofLp ⬝ᵥ x := by
    simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hU_trans : Uᵀ = U := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU.isHermitian.eq
  have heig : U *ᵥ e = hU.isHermitian.eigenvalues t • e :=
    hU.isHermitian.mulVec_eigenvectorBasis t
  have hmul : hU.isHermitian.eigenvalues t * (w.ofLp ⬝ᵥ e) = 0 := by
    calc hU.isHermitian.eigenvalues t * (w.ofLp ⬝ᵥ e)
      _ = w.ofLp ⬝ᵥ (hU.isHermitian.eigenvalues t • e) := by rw [dotProduct_smul, smul_eq_mul]
      _ = w.ofLp ⬝ᵥ (U *ᵥ e) := by rw [heig]
      _ = (w.ofLp ᵥ* U) ⬝ᵥ e := Matrix.dotProduct_mulVec w.ofLp U e
      _ = (Uᵀ *ᵥ w.ofLp) ⬝ᵥ e := by rw [Matrix.mulVec_transpose]
      _ = (U *ᵥ w.ofLp) ⬝ᵥ e := by rw [hU_trans]
      _ = 0 ⬝ᵥ e := by rw [hW w hw]
      _ = 0 := zero_dotProduct e
  have hwe : w.ofLp ⬝ᵥ e = 0 := (mul_eq_zero.mp hmul).resolve_left ht_ne
  rcases hv_eq with rfl | rfl
  · rw [hinner_eq e, hwe]
  · rw [hinner_eq (-e), dotProduct_neg, hwe, neg_zero]

end SpectralSamplingDef

/-! ### Section 3: First and Second Moments and Covariance Inequalities -/

section MomentsAndCovariance

/-- Every real Hermitian (symmetric) matrix equals the eigenvalue-weighted sum of rank-one outer
products of an orthonormal eigenbasis. -/
theorem matrix_eq_sum_eigenvalues_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = ∑ t : ι, hA.eigenvalues t •
      Matrix.vecMulVec (hA.eigenvectorBasis t).ofLp (hA.eigenvectorBasis t).ofLp := by
  let b := hA.eigenvectorBasis
  let B : Matrix ι ι ℝ := ∑ t : ι, hA.eigenvalues t •
    Matrix.vecMulVec (b t).ofLp (b t).ofLp
  have hbasis : ∀ s : ι, B *ᵥ (b s).ofLp = A *ᵥ (b s).ofLp := by
    intro s
    have hvec : ∀ t : ι,
        Matrix.vecMulVec (b t).ofLp (b t).ofLp *ᵥ (b s).ofLp =
          ((b t).ofLp ⬝ᵥ (b s).ofLp) • (b t).ofLp := by
      intro t
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdot : ∀ t : ι, (b t).ofLp ⬝ᵥ (b s).ofLp = if t = s then 1 else 0 := by
      intro t
      have hinner : ⟪b t, b s⟫_ℝ = (b t).ofLp ⬝ᵥ (b s).ofLp := by
        simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, starRingEnd_apply,
          star_trivial]
        refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [← hinner]
      exact (orthonormal_iff_ite.mp b.orthonormal) t s
    calc B *ᵥ (b s).ofLp
      _ = ∑ t : ι, hA.eigenvalues t •
            (Matrix.vecMulVec (b t).ofLp (b t).ofLp *ᵥ (b s).ofLp) := by
          simp [B, Matrix.sum_mulVec, Matrix.smul_mulVec]
      _ = ∑ t : ι, hA.eigenvalues t • ((if t = s then (1 : ℝ) else 0) • (b t).ofLp) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hvec t, hdot t]
      _ = hA.eigenvalues s • (b s).ofLp := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts
            simp [hts]
          · intro hs
            exact absurd (Finset.mem_univ s) hs
      _ = A *ᵥ (b s).ofLp := (hA.mulVec_eigenvectorBasis s).symm
  have hmulVec : ∀ x : ι → ℝ, A *ᵥ x = B *ᵥ x := by
    intro x
    have hx_lp : WithLp.toLp 2 x = ∑ s : ι, ⟪b s, WithLp.toLp 2 x⟫_ℝ • b s :=
      (b.sum_repr' (WithLp.toLp 2 x)).symm
    have hx : x = ∑ s : ι, ⟪b s, WithLp.toLp 2 x⟫_ℝ • (b s).ofLp := by
      simpa using congrArg WithLp.ofLp hx_lp
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hbasis s]
  change A = B
  ext i j
  have hcol := congrFun (hmulVec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using hcol

/-- The vector-valued `tsum` expectation of `Discrepancy.spectralSamplingPMF` is $0$. -/
theorem spectralSamplingPMF_smul_tsum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal • v = 0 := by
  rw [spectralSamplingPMF_def, tsum_map_ofFintype]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [PMF.ofFintype_apply, spectralSignedVec_apply]

/-- The linear functional `v ↦ a ⬝ᵥ v` has zero `tsum` expectation under
`Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_mean_zero_tsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (a : ι → ℝ) :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (a ⬝ᵥ v) = 0 := by
  rw [spectralSamplingPMF_def, tsum_map_ofFintype_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [PMF.ofFintype_apply, spectralSignedVec_apply, dotProduct_neg]

/-- The linear functional `v ↦ a ⬝ᵥ v` has zero Bochner integral under
`Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_dotProduct_mean_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (a : ι → ℝ) :
    ∫ v : ι → ℝ, a ⬝ᵥ v ∂(spectralSamplingPMF U hU hU_tr).toMeasure = 0 := by
  rw [integral_eq_tsum_of_support_finite _ (spectralSamplingPMF_support_finite U hU hU_tr)]
  simpa only [smul_eq_mul] using spectralSamplingPMF_mean_zero_tsum U hU hU_tr a

/-- The vector-valued Bochner integral of `v ↦ v` under `Discrepancy.spectralSamplingPMF` is
$0$. -/
theorem spectralSamplingPMF_integral_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) :
    ∫ v : ι → ℝ, v ∂(spectralSamplingPMF U hU hU_tr).toMeasure = 0 := by
  rw [integral_eq_tsum_of_support_finite _ (spectralSamplingPMF_support_finite U hU hU_tr)]
  exact spectralSamplingPMF_smul_tsum_zero U hU hU_tr

/-- Exact second-moment identity (`tsum` form) for `Discrepancy.spectralSamplingPMF`:
$\mathbb{E}[(a^\top v)(b^\top v)] = a^\top U b / \mathrm{tr}(U)$. -/
theorem spectralSamplingPMF_second_moment_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (a b : ι → ℝ) :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * ((a ⬝ᵥ v) * (b ⬝ᵥ v)) =
      (a ⬝ᵥ (U *ᵥ b)) / U.trace := by
  have h2tr_pos : 0 < 2 * U.trace := by linarith
  have hdecomp := matrix_eq_sum_eigenvalues_vecMulVec hU.isHermitian
  have hmat : a ⬝ᵥ (U *ᵥ b) =
      ∑ t : ι, hU.isHermitian.eigenvalues t *
        ((a ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp) *
         (b ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp)) := by
    conv_lhs => rw [hdecomp]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hrank : a ⬝ᵥ (Matrix.vecMulVec (hU.isHermitian.eigenvectorBasis t).ofLp
        (hU.isHermitian.eigenvectorBasis t).ofLp *ᵥ b) =
        (a ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp) *
          (b ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrank]
  rw [spectralSamplingPMF_def, tsum_map_ofFintype_mul, Fintype.sum_prod_type]
  calc ∑ t : ι, ∑ c : Bool,
        ((PMF.ofFintype (spectralWeights U hU) (sum_spectralWeights U hU hU_tr)) (t, c)).toReal *
          ((a ⬝ᵥ spectralSignedVec hU (t, c)) * (b ⬝ᵥ spectralSignedVec hU (t, c)))
    _ = ∑ t : ι,
          ((hU.isHermitian.eigenvalues t / (2 * U.trace)) *
            ((a ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp) *
             (b ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp)) +
           (hU.isHermitian.eigenvalues t / (2 * U.trace)) *
            ((a ⬝ᵥ (-(hU.isHermitian.eigenvectorBasis t).ofLp)) *
             (b ⬝ᵥ (-(hU.isHermitian.eigenvectorBasis t).ofLp)))) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Fintype.sum_bool]
        have hnonneg : 0 ≤ hU.isHermitian.eigenvalues t / (2 * U.trace) :=
          div_nonneg (hU.eigenvalues_nonneg t) h2tr_pos.le
        simp [PMF.ofFintype_apply, spectralWeights_apply, spectralSignedVec_apply,
          ENNReal.toReal_ofReal hnonneg]
    _ = ∑ t : ι,
          (hU.isHermitian.eigenvalues t *
            ((a ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp) *
             (b ⬝ᵥ (hU.isHermitian.eigenvectorBasis t).ofLp))) / U.trace := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [dotProduct_neg, neg_mul, mul_neg, neg_neg]
        field_simp [hU_tr.ne']
        ring
    _ = (a ⬝ᵥ (U *ᵥ b)) / U.trace := by
        rw [← Finset.sum_div, hmat]

/-- Exact second-moment identity (Bochner-integral form) for `Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_second_moment_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (a b : ι → ℝ) :
    ∫ v : ι → ℝ, (a ⬝ᵥ v) * (b ⬝ᵥ v) ∂(spectralSamplingPMF U hU hU_tr).toMeasure =
      (a ⬝ᵥ (U *ᵥ b)) / U.trace := by
  rw [integral_eq_tsum_of_support_finite _ (spectralSamplingPMF_support_finite U hU hU_tr)]
  simpa only [smul_eq_mul] using spectralSamplingPMF_second_moment_eq U hU hU_tr a b

/-- Quadratic-form second-moment identity for `Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_sq_dotProduct_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (a : ι → ℝ) :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (a ⬝ᵥ v) ^ 2 =
      (a ⬝ᵥ (U *ᵥ a)) / U.trace := by
  simpa only [sq] using spectralSamplingPMF_second_moment_eq U hU hU_tr a a

/-- Coordinate second moment for `Discrepancy.spectralSamplingPMF`:
$\mathbb{E}[v_j^2] = U_{j,j} / \mathrm{tr}(U)$. -/
theorem spectralSamplingPMF_coord_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (j : ι) :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (v j) ^ 2 =
      U j j / U.trace := by
  have hsingle := spectralSamplingPMF_sq_dotProduct_eq U hU hU_tr (Pi.single j 1)
  have hdot_v : ∀ v : ι → ℝ, (Pi.single j (1 : ℝ)) ⬝ᵥ v = v j := by
    intro v
    simp [dotProduct, Pi.single_apply]
  have hdot_U : (Pi.single j (1 : ℝ)) ⬝ᵥ (U *ᵥ Pi.single j 1) = U j j := by
    simp [dotProduct, Pi.single_apply]
  simpa [hdot_v, hdot_U] using hsingle

/-- Row-projection second moment for `Discrepancy.spectralSamplingPMF`:
$\mathbb{E}[(E_i \cdot v)^2] = (E U E^\top)_{i,i} / \mathrm{tr}(U)$. -/
theorem spectralSamplingPMF_row_sq_eq {ι κ' : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace)
    (E : Matrix κ' ι ℝ) (i : κ') :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (E i ⬝ᵥ v) ^ 2 =
      (E * U * Eᵀ) i i / U.trace := by
  have hrow := spectralSamplingPMF_sq_dotProduct_eq U hU hU_tr (E i)
  have hmat : E i ⬝ᵥ (U *ᵥ E i) = (E * U * Eᵀ) i i := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rwa [hmat] at hrow

/-- Coordinate diagonal-dominance covariance inequality (`tsum` form) for
`Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_coord_cov_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (η : ℝ)
    (hη : (η • Matrix.diagonal U.diag - U).PosSemidef) (a : ι → ℝ) :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (a ⬝ᵥ v) ^ 2 ≤
      η * ∑ j : ι, (a j) ^ 2 *
        ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (v j) ^ 2 := by
  have hpsd := hη.dotProduct_mulVec_nonneg a
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hpsd
  have hdiag : a ⬝ᵥ (Matrix.diagonal U.diag *ᵥ a) = ∑ j : ι, (a j) ^ 2 * U j j := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag] at hpsd
  have hquad_le : a ⬝ᵥ (U *ᵥ a) ≤ η * ∑ j : ι, (a j) ^ 2 * U j j := by linarith
  calc ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (a ⬝ᵥ v) ^ 2
    _ = (a ⬝ᵥ (U *ᵥ a)) / U.trace :=
        spectralSamplingPMF_sq_dotProduct_eq U hU hU_tr a
    _ ≤ (η * ∑ j : ι, (a j) ^ 2 * U j j) / U.trace :=
        div_le_div_of_nonneg_right hquad_le hU_tr.le
    _ = η * ∑ j : ι, (a j) ^ 2 * (U j j / U.trace) := by
        rw [mul_div_assoc, Finset.sum_div]
        refine congrArg (η * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        ring
    _ = η * ∑ j : ι, (a j) ^ 2 *
          ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (v j) ^ 2 := by
        refine congrArg (η * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [spectralSamplingPMF_coord_sq_eq U hU hU_tr j]

/-- Coordinate diagonal-dominance covariance inequality (Bochner-integral form) for
`Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_coord_cov_le_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace) (η : ℝ)
    (hη : (η • Matrix.diagonal U.diag - U).PosSemidef) (a : ι → ℝ) :
    ∫ v : ι → ℝ, (a ⬝ᵥ v) ^ 2 ∂(spectralSamplingPMF U hU hU_tr).toMeasure ≤
      η * ∑ j : ι, (a j) ^ 2 *
        ∫ v : ι → ℝ, (v j) ^ 2 ∂(spectralSamplingPMF U hU hU_tr).toMeasure := by
  have hfin := spectralSamplingPMF_support_finite U hU hU_tr
  rw [integral_eq_tsum_of_support_finite _ hfin]
  simp_rw [integral_eq_tsum_of_support_finite _ hfin, smul_eq_mul]
  exact spectralSamplingPMF_coord_cov_le U hU hU_tr η hη a

/-- Row-group diagonal-dominance covariance inequality (`tsum` form) for
`Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_row_cov_le {ι κ' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ'] [DecidableEq κ']
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace)
    (E : Matrix κ' ι ℝ) (α : ℝ)
    (hα : (α • Matrix.diagonal (E * U * Eᵀ).diag - E * U * Eᵀ).PosSemidef)
    (c : κ' → ℝ) :
    ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (∑ i : κ', c i * (E i ⬝ᵥ v)) ^ 2 ≤
      α * ∑ i : κ', (c i) ^ 2 *
        ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (E i ⬝ᵥ v) ^ 2 := by
  let y : ι → ℝ := Eᵀ *ᵥ c
  have hy_dot : ∀ v : ι → ℝ, y ⬝ᵥ v = ∑ i : κ', c i * (E i ⬝ᵥ v) := by
    intro v
    simp only [y, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hy_U : y ⬝ᵥ (U *ᵥ y) = c ⬝ᵥ ((E * U * Eᵀ) *ᵥ c) := by
    calc y ⬝ᵥ (U *ᵥ y)
      _ = (c ᵥ* E) ⬝ᵥ (U *ᵥ (Eᵀ *ᵥ c)) := by simp [y, Matrix.mulVec_transpose]
      _ = c ⬝ᵥ (E *ᵥ (U *ᵥ (Eᵀ *ᵥ c))) := (Matrix.dotProduct_mulVec c E _).symm
      _ = c ⬝ᵥ ((E * U * Eᵀ) *ᵥ c) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hpsd := hα.dotProduct_mulVec_nonneg c
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hpsd
  have hdiag : c ⬝ᵥ (Matrix.diagonal (E * U * Eᵀ).diag *ᵥ c) =
      ∑ i : κ', (c i) ^ 2 * (E * U * Eᵀ) i i := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiag] at hpsd
  have hquad_le : y ⬝ᵥ (U *ᵥ y) ≤ α * ∑ i : κ', (c i) ^ 2 * (E * U * Eᵀ) i i := by
    rw [hy_U]
    linarith
  calc ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal *
        (∑ i : κ', c i * (E i ⬝ᵥ v)) ^ 2
    _ = ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (y ⬝ᵥ v) ^ 2 := by
        refine tsum_congr fun v ↦ ?_
        rw [hy_dot v]
    _ = (y ⬝ᵥ (U *ᵥ y)) / U.trace :=
        spectralSamplingPMF_sq_dotProduct_eq U hU hU_tr y
    _ ≤ (α * ∑ i : κ', (c i) ^ 2 * (E * U * Eᵀ) i i) / U.trace :=
        div_le_div_of_nonneg_right hquad_le hU_tr.le
    _ = α * ∑ i : κ', (c i) ^ 2 * ((E * U * Eᵀ) i i / U.trace) := by
        rw [mul_div_assoc, Finset.sum_div]
        refine congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        ring
    _ = α * ∑ i : κ', (c i) ^ 2 *
          ∑' v : ι → ℝ, (spectralSamplingPMF U hU hU_tr v).toReal * (E i ⬝ᵥ v) ^ 2 := by
        refine congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [spectralSamplingPMF_row_sq_eq U hU hU_tr E i]

/-- Row-group diagonal-dominance covariance inequality (Bochner-integral form) for
`Discrepancy.spectralSamplingPMF`. -/
theorem spectralSamplingPMF_row_cov_le_integral {ι κ' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ'] [DecidableEq κ']
    (U : Matrix ι ι ℝ) (hU : U.PosSemidef) (hU_tr : 0 < U.trace)
    (E : Matrix κ' ι ℝ) (α : ℝ)
    (hα : (α • Matrix.diagonal (E * U * Eᵀ).diag - E * U * Eᵀ).PosSemidef)
    (c : κ' → ℝ) :
    ∫ v : ι → ℝ, (∑ i : κ', c i * (E i ⬝ᵥ v)) ^ 2
        ∂(spectralSamplingPMF U hU hU_tr).toMeasure ≤
      α * ∑ i : κ', (c i) ^ 2 *
        ∫ v : ι → ℝ, (E i ⬝ᵥ v) ^ 2 ∂(spectralSamplingPMF U hU hU_tr).toMeasure := by
  have hfin := spectralSamplingPMF_support_finite U hU hU_tr
  rw [integral_eq_tsum_of_support_finite _ hfin]
  simp_rw [integral_eq_tsum_of_support_finite _ hfin, smul_eq_mul]
  exact spectralSamplingPMF_row_cov_le U hU hU_tr E α hα c

end MomentsAndCovariance

/-! ### Section 4: Covariance PMF Existence Theorems -/

section CovarianceExistence

/-- **General-Budget Spectral Covariance Distribution Theorem** (`tsum` form): under the
Bansal--Jiang spectral budget $\eta^{-1} + \kappa_0 + \sum_l |\kappa_l|/(|\iota|\alpha_l) < 1 -
\delta$ with $\kappa_0 > 0$, there exists a finitely supported probability mass function $\mu$ on
$\mathbb{R}^\iota$ supported on at most $2|\iota|$ unit vectors orthogonal to $W$ with mean zero
and coordinate and row-group diagonal-dominance covariance bounds. -/
theorem exists_pmf_covariance_diag_dom {ι γ : Type*} {κ : γ → Type*}
    [Fintype ι] [Fintype γ] [∀ l, Fintype (κ l)]
    (hh : 1 ≤ Fintype.card ι)
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (E : ∀ l : γ, Matrix (κ l) ι ℝ)
    (δ κ₀ η : ℝ) (α : γ → ℝ)
    (hW : (Module.finrank ℝ W : ℝ) ≤ δ * (Fintype.card ι : ℝ))
    (hκ₀ : 0 < κ₀) (hη : 0 < η) (hα : ∀ l, 0 < α l)
    (hbudget : η⁻¹ + κ₀ + ∑ l : γ, (Fintype.card (κ l) : ℝ) / ((Fintype.card ι : ℝ) * α l) <
      1 - δ) :
    ∃ μ : PMF (ι → ℝ),
      μ.support.Finite ∧
      (∃ s : Finset (ι → ℝ),
        s.card ≤ 2 * Fintype.card ι ∧ μ.support ⊆ (s : Set (ι → ℝ))) ∧
      (∀ v ∈ μ.support, v ⬝ᵥ v = 1) ∧
      (∀ v ∈ μ.support, WithLp.toLp 2 v ∈ Wᗮ) ∧
      (∀ a : ι → ℝ, ∑' v, (μ v).toReal * (a ⬝ᵥ v) = 0) ∧
      (∀ a : ι → ℝ,
        ∑' v, (μ v).toReal * (a ⬝ᵥ v) ^ 2 ≤
          η * ∑ j : ι, (a j) ^ 2 * ∑' v, (μ v).toReal * (v j) ^ 2) ∧
      (∀ l : γ, ∀ c : κ l → ℝ,
        ∑' v, (μ v).toReal * (∑ i : κ l, c i * (E l i ⬝ᵥ v)) ^ 2 ≤
          α l * ∑ i : κ l, (c i) ^ 2 * ∑' v, (μ v).toReal * (E l i ⬝ᵥ v) ^ 2) := by
  classical
  obtain ⟨U, hU, _, hU_tr_le, hU_W, hU_coord, hU_row⟩ :=
    exists_psdMatrix_diag_dom hh W E δ κ₀ η α hW hη hα hbudget
  have hh_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hh
  have hU_tr : 0 < U.trace := lt_of_lt_of_le (mul_pos hκ₀ hh_pos) hU_tr_le
  refine ⟨spectralSamplingPMF U hU hU_tr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact spectralSamplingPMF_support_finite U hU hU_tr
  · exact exists_finset_card_le_support_spectralSamplingPMF U hU hU_tr
  · exact spectralSamplingPMF_unit_norm U hU hU_tr
  · exact spectralSamplingPMF_mem_orthogonal U hU hU_tr W hU_W
  · exact spectralSamplingPMF_mean_zero_tsum U hU hU_tr
  · exact spectralSamplingPMF_coord_cov_le U hU hU_tr η hU_coord
  · exact fun l ↦ spectralSamplingPMF_row_cov_le U hU hU_tr (E l) (α l) (hU_row l)

/-- **General-Budget Spectral Covariance Distribution Theorem** (Bochner-integral form): same as
`Discrepancy.exists_pmf_covariance_diag_dom` with expectations expressed as Bochner integrals
against `μ.toMeasure`. -/
theorem exists_pmf_covariance_diag_dom_integral {ι γ : Type*} {κ : γ → Type*}
    [Fintype ι] [Fintype γ] [∀ l, Fintype (κ l)]
    (hh : 1 ≤ Fintype.card ι)
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (E : ∀ l : γ, Matrix (κ l) ι ℝ)
    (δ κ₀ η : ℝ) (α : γ → ℝ)
    (hW : (Module.finrank ℝ W : ℝ) ≤ δ * (Fintype.card ι : ℝ))
    (hκ₀ : 0 < κ₀) (hη : 0 < η) (hα : ∀ l, 0 < α l)
    (hbudget : η⁻¹ + κ₀ + ∑ l : γ, (Fintype.card (κ l) : ℝ) / ((Fintype.card ι : ℝ) * α l) <
      1 - δ) :
    ∃ μ : PMF (ι → ℝ),
      μ.support.Finite ∧
      (∃ s : Finset (ι → ℝ),
        s.card ≤ 2 * Fintype.card ι ∧ μ.support ⊆ (s : Set (ι → ℝ))) ∧
      (∀ v ∈ μ.support, v ⬝ᵥ v = 1) ∧
      (∀ v ∈ μ.support, WithLp.toLp 2 v ∈ Wᗮ) ∧
      (∀ a : ι → ℝ, ∫ v, a ⬝ᵥ v ∂μ.toMeasure = 0) ∧
      (∀ a : ι → ℝ,
        ∫ v, (a ⬝ᵥ v) ^ 2 ∂μ.toMeasure ≤
          η * ∑ j : ι, (a j) ^ 2 * ∫ v, (v j) ^ 2 ∂μ.toMeasure) ∧
      (∀ l : γ, ∀ c : κ l → ℝ,
        ∫ v, (∑ i : κ l, c i * (E l i ⬝ᵥ v)) ^ 2 ∂μ.toMeasure ≤
          α l * ∑ i : κ l, (c i) ^ 2 * ∫ v, (E l i ⬝ᵥ v) ^ 2 ∂μ.toMeasure) := by
  obtain ⟨μ, hfin, hs, hunit, horth, hmean, hcoord, hrow⟩ :=
    exists_pmf_covariance_diag_dom hh W E δ κ₀ η α hW hκ₀ hη hα hbudget
  refine ⟨μ, hfin, hs, hunit, horth, ?_, ?_, ?_⟩
  · intro a
    rw [integral_eq_tsum_of_support_finite μ hfin]
    simpa only [smul_eq_mul] using hmean a
  · intro a
    rw [integral_eq_tsum_of_support_finite μ hfin]
    simp_rw [integral_eq_tsum_of_support_finite μ hfin, smul_eq_mul]
    exact hcoord a
  · intro l c
    rw [integral_eq_tsum_of_support_finite μ hfin]
    simp_rw [integral_eq_tsum_of_support_finite μ hfin, smul_eq_mul]
    exact hrow l c

/-- **Bansal--Jiang Tenth-Space Spectral Covariance Lemma** (`tsum` form): when
$\dim_{\mathbb{R}} W \le |\iota|/10$ and $\sum_l |\kappa_l| / \alpha_l \le |\iota|/10$ with
$\alpha_l > 0$ and $|\iota| \ge 1$, specializing `Discrepancy.exists_pmf_covariance_diag_dom`
with $\delta = 1/10$, $\kappa_0 = 1/6$, and $\eta = 6$ produces a finite-support signed-eigenvector
`PMF` on $\mathbb{R}^\iota$ with coordinate covariance constant $6$ and row-group constants
$\alpha_l$. -/
theorem exists_pmf_covariance_tenth {ι γ : Type*} {κ : γ → Type*}
    [Fintype ι] [Fintype γ] [∀ l, Fintype (κ l)]
    (hh : 1 ≤ Fintype.card ι)
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (E : ∀ l : γ, Matrix (κ l) ι ℝ)
    (α : γ → ℝ)
    (hW : (Module.finrank ℝ W : ℝ) ≤ (Fintype.card ι : ℝ) / 10)
    (hα : ∀ l, 0 < α l)
    (hsum : ∑ l : γ, (Fintype.card (κ l) : ℝ) / α l ≤ (Fintype.card ι : ℝ) / 10) :
    ∃ μ : PMF (ι → ℝ),
      μ.support.Finite ∧
      (∃ s : Finset (ι → ℝ),
        s.card ≤ 2 * Fintype.card ι ∧ μ.support ⊆ (s : Set (ι → ℝ))) ∧
      (∀ v ∈ μ.support, v ⬝ᵥ v = 1) ∧
      (∀ v ∈ μ.support, WithLp.toLp 2 v ∈ Wᗮ) ∧
      (∀ a : ι → ℝ, ∑' v, (μ v).toReal * (a ⬝ᵥ v) = 0) ∧
      (∀ a : ι → ℝ,
        ∑' v, (μ v).toReal * (a ⬝ᵥ v) ^ 2 ≤
          6 * ∑ j : ι, (a j) ^ 2 * ∑' v, (μ v).toReal * (v j) ^ 2) ∧
      (∀ l : γ, ∀ c : κ l → ℝ,
        ∑' v, (μ v).toReal * (∑ i : κ l, c i * (E l i ⬝ᵥ v)) ^ 2 ≤
          α l * ∑ i : κ l, (c i) ^ 2 * ∑' v, (μ v).toReal * (E l i ⬝ᵥ v) ^ 2) := by
  have hh_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hh
  have hW' : (Module.finrank ℝ W : ℝ) ≤ (1 / 10 : ℝ) * (Fintype.card ι : ℝ) := by
    linarith
  have hsum_div : ∑ l : γ, (Fintype.card (κ l) : ℝ) / ((Fintype.card ι : ℝ) * α l) ≤ 1 / 10 := by
    calc ∑ l : γ, (Fintype.card (κ l) : ℝ) / ((Fintype.card ι : ℝ) * α l)
      _ = (∑ l : γ, (Fintype.card (κ l) : ℝ) / α l) / (Fintype.card ι : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [div_div, mul_comm (α l) (Fintype.card ι : ℝ)]
      _ ≤ ((Fintype.card ι : ℝ) / 10) / (Fintype.card ι : ℝ) :=
          div_le_div_of_nonneg_right hsum hh_pos.le
      _ = 1 / 10 := by
          field_simp [hh_pos.ne']
  have hbudget : (6 : ℝ)⁻¹ + (1 / 6 : ℝ) +
      ∑ l : γ, (Fintype.card (κ l) : ℝ) / ((Fintype.card ι : ℝ) * α l) < 1 - (1 / 10 : ℝ) := by
    linarith
  exact exists_pmf_covariance_diag_dom hh W E (1 / 10) (1 / 6) 6 α hW'
    (by norm_num) (by norm_num) hα hbudget

/-- **Bansal--Jiang Tenth-Space Spectral Covariance Lemma** (Bochner-integral form): same as
`Discrepancy.exists_pmf_covariance_tenth` with expectations expressed as Bochner integrals against
`μ.toMeasure`. -/
theorem exists_pmf_covariance_tenth_integral {ι γ : Type*} {κ : γ → Type*}
    [Fintype ι] [Fintype γ] [∀ l, Fintype (κ l)]
    (hh : 1 ≤ Fintype.card ι)
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (E : ∀ l : γ, Matrix (κ l) ι ℝ)
    (α : γ → ℝ)
    (hW : (Module.finrank ℝ W : ℝ) ≤ (Fintype.card ι : ℝ) / 10)
    (hα : ∀ l, 0 < α l)
    (hsum : ∑ l : γ, (Fintype.card (κ l) : ℝ) / α l ≤ (Fintype.card ι : ℝ) / 10) :
    ∃ μ : PMF (ι → ℝ),
      μ.support.Finite ∧
      (∃ s : Finset (ι → ℝ),
        s.card ≤ 2 * Fintype.card ι ∧ μ.support ⊆ (s : Set (ι → ℝ))) ∧
      (∀ v ∈ μ.support, v ⬝ᵥ v = 1) ∧
      (∀ v ∈ μ.support, WithLp.toLp 2 v ∈ Wᗮ) ∧
      (∀ a : ι → ℝ, ∫ v, a ⬝ᵥ v ∂μ.toMeasure = 0) ∧
      (∀ a : ι → ℝ,
        ∫ v, (a ⬝ᵥ v) ^ 2 ∂μ.toMeasure ≤
          6 * ∑ j : ι, (a j) ^ 2 * ∫ v, (v j) ^ 2 ∂μ.toMeasure) ∧
      (∀ l : γ, ∀ c : κ l → ℝ,
        ∫ v, (∑ i : κ l, c i * (E l i ⬝ᵥ v)) ^ 2 ∂μ.toMeasure ≤
          α l * ∑ i : κ l, (c i) ^ 2 * ∫ v, (E l i ⬝ᵥ v) ^ 2 ∂μ.toMeasure) := by
  obtain ⟨μ, hfin, hs, hunit, horth, hmean, hcoord, hrow⟩ :=
    exists_pmf_covariance_tenth hh W E α hW hα hsum
  refine ⟨μ, hfin, hs, hunit, horth, ?_, ?_, ?_⟩
  · intro a
    rw [integral_eq_tsum_of_support_finite μ hfin]
    simpa only [smul_eq_mul] using hmean a
  · intro a
    rw [integral_eq_tsum_of_support_finite μ hfin]
    simp_rw [integral_eq_tsum_of_support_finite μ hfin, smul_eq_mul]
    exact hcoord a
  · intro l c
    rw [integral_eq_tsum_of_support_finite μ hfin]
    simp_rw [integral_eq_tsum_of_support_finite μ hfin, smul_eq_mul]
    exact hrow l c

end CovarianceExistence

/-! ### Section 5: Sharpness Obstructions and Non-Vacuity Witness -/

section SharpnessAndWitnesses

/-- No unit vector `v : ι → ℝ` (`v ⬝ᵥ v = 1`) can lie in the orthogonal complement of `⊤` in
`EuclideanSpace ℝ ι`. -/
theorem not_exists_unit_mem_orthogonal_top {ι : Type*} [Fintype ι] :
    ¬ ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧
      WithLp.toLp 2 v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι))ᗮ := by
  rintro ⟨v, hv_unit, hv_orth⟩
  have hzero : ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv_orth (WithLp.toLp 2 v) Submodule.mem_top
  have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hzero]
  rw [EuclideanSpace.real_norm_sq_eq] at hnorm
  have hv_dot : v ⬝ᵥ v = 0 := by
    simpa [dotProduct, sq] using hnorm
  linarith

/-- Consequently, no `PMF (ι → ℝ)` can simultaneously have all support points of unit norm and
orthogonal to `⊤` in `EuclideanSpace ℝ ι`. -/
theorem not_exists_pmf_unit_mem_orthogonal_top {ι : Type*} [Fintype ι] :
    ¬ ∃ μ : PMF (ι → ℝ),
      (∀ v ∈ μ.support, v ⬝ᵥ v = 1) ∧
      (∀ v ∈ μ.support, WithLp.toLp 2 v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι))ᗮ) := by
  rintro ⟨μ, hunit, horth⟩
  obtain ⟨v, hv⟩ := μ.support_nonempty
  exact not_exists_unit_mem_orthogonal_top ⟨v, hunit v hv, horth v hv⟩

/-- When `1 ≤ Fintype.card ι`, the full space `W = ⊤` violates the tenth-space dimension
assumption `Module.finrank ℝ W ≤ Fintype.card ι / 10`. -/
theorem not_finrank_top_le_card_div_ten {ι : Type*} [Fintype ι]
    (hh : 1 ≤ Fintype.card ι) :
    ¬ ((Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)) : ℝ) ≤
        (Fintype.card ι : ℝ) / 10) := by
  have hh_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hh
  have htop : (Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)) : ℝ) =
      (Fintype.card ι : ℝ) := by
    simp [finrank_euclideanSpace]
  rw [htop]
  linarith

/-- Concrete non-vacuity witness for `Discrepancy.exists_pmf_covariance_tenth` on `ι = Fin 10`,
`W = ⊥`, `γ = Fin 1`, `κ _ = Fin 1`, `α _ = 1`, and an all-ones constraint matrix. -/
theorem exists_pmf_covariance_tenth_nonvacuous_witness :
    ∃ μ : PMF (Fin 10 → ℝ),
      μ.support.Finite ∧
      (∃ s : Finset (Fin 10 → ℝ),
        s.card ≤ 2 * 10 ∧ μ.support ⊆ (s : Set (Fin 10 → ℝ))) ∧
      (∀ v ∈ μ.support, v ⬝ᵥ v = 1) ∧
      (∀ a : Fin 10 → ℝ, ∑' v, (μ v).toReal * (a ⬝ᵥ v) = 0) ∧
      (∀ a : Fin 10 → ℝ,
        ∑' v, (μ v).toReal * (a ⬝ᵥ v) ^ 2 ≤
          6 * ∑ j : Fin 10, (a j) ^ 2 * ∑' v, (μ v).toReal * (v j) ^ 2) ∧
      (∀ c : Fin 1 → ℝ,
        ∑' v, (μ v).toReal *
          (∑ i : Fin 1,
            c i * ((Matrix.of fun (_ : Fin 1) (_ : Fin 10) ↦ (1 : ℝ)) i ⬝ᵥ v)) ^ 2 ≤
          1 * ∑ i : Fin 1,
            (c i) ^ 2 *
              ∑' v, (μ v).toReal *
                ((Matrix.of fun (_ : Fin 1) (_ : Fin 10) ↦ (1 : ℝ)) i ⬝ᵥ v) ^ 2) := by
  let E : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 10) ℝ :=
    fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
  obtain ⟨μ, hfin, hs, hunit, _, hmean, hcoord, hrow⟩ :=
    exists_pmf_covariance_tenth (ι := Fin 10) (γ := Fin 1) (κ := fun _ ↦ Fin 1)
      (by decide) ⊥ E (fun _ ↦ 1) (by simp) (fun _ ↦ by norm_num) (by norm_num)
  exact ⟨μ, hfin, hs, hunit, hmean, hcoord, hrow 0⟩

end SharpnessAndWitnesses

end Discrepancy
