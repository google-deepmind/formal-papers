module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Nonsmooth Convex Directional Derivatives, Subgradient Armijo Line Search, and Coercivity

First-order nonsmooth convex line-search theory on finite-dimensional real inner product and
normed spaces:

1. **Loewner-bounded operators (`Optimization.IsLoewnerBounded`)**: symmetric real matrices
   satisfying `m • 1 ⪯ B ⪯ M • 1` (`0 < m ≤ M`), together with quadratic form bounds and the
   Euclidean operator norm estimate `‖WithLp.toLp 2 (B *ᵥ v)‖ ≤ M * ‖WithLp.toLp 2 v‖`.
2. **Convex right directional derivative formula**: for a convex function `f : E → ℝ` on a
   finite-dimensional real inner product space `E`, `TauCeti.subdifferential (innerₗ E) ... x`
   is nonempty and compact, and the right directional derivative of `t ↦ f (x + t • v)` at `0`
   exists and equals `sSup {inner ℝ g v | g ∈ ∂f(x)}`.
3. **Subgradient Armijo step-length existence**: for convex `f : E → ℝ` and a descent direction `p`
   satisfying `sSup {inner ℝ g p | g ∈ ∂f(x)} ≤ -(m / 2) * ‖g₀‖ ^ 2` and `‖p‖ ≤ M * ‖g₀‖`, any
   `γ ∈ (0, m / (2 * M ^ 2))` admits `τ > 0` such that the subgradient Armijo condition
   `f (x + α • p) ≤ f x - γ * α * ‖p‖ ^ 2` holds on `[0, τ]`.
4. **Strong convexity coercivity**: every `μ`-strongly convex function (`μ > 0`) on a
   finite-dimensional real normed space is continuous, bounded below, and has compact sublevels.
5. **Nontrivial witnesses** on `EuclideanSpace ℝ (Fin 2)` and `ℝ`.

## Main declarations

* `Optimization.IsLoewnerBounded`, `Optimization.isLoewnerBounded_def`,
  `Optimization.isLoewnerBounded_iff`, `Optimization.SatisfiesSubgradientArmijo`,
  `Optimization.satisfiesSubgradientArmijo_def`, `Optimization.satisfiesSubgradientArmijo_iff`.
* `Optimization.IsLoewnerBounded.isSymm`, `Optimization.IsLoewnerBounded.le_dotProduct_mulVec`,
  `Optimization.IsLoewnerBounded.dotProduct_mulVec_le`,
  `Optimization.IsLoewnerBounded.le_norm_toLp_mulVec`,
  `Optimization.IsLoewnerBounded.norm_toLp_mulVec_le`.
* `Optimization.isCompact_subdifferential_of_convexOn`,
  `Optimization.nonempty_subdifferential_of_convexOn`,
  `Optimization.exists_mem_subdifferential_inner_eq_sSup`,
  `Optimization.hasDerivWithinAt_rightDeriv_convexOn_subdifferential`,
  `Optimization.derivWithin_Ioi_zero_convexOn_eq_sSup_subdifferential`.
* `Optimization.exists_subgradientArmijo_bound`,
  `Optimization.exists_subgradientArmijo_bound_of_loewner`.
* `Optimization.bddBelow_of_strongConvexOn`, `Optimization.isCompact_sublevel_of_strongConvexOn`.
* `Optimization.exists_nontrivial_subgradientArmijo_witness`,
  `Optimization.exists_armijo_unbounded_below_witness`.

## References

* Natasa Krejic, Natasa Krklec Jerinkic, Tijana Ostojic, *An inexact restoration-nonsmooth
  algorithm with variable accuracy for stochastic nonsmooth convex optimization problems in
  machine learning and stochastic linear complementarity problems*, arXiv:2103.13651 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Optimization

section Definitions

variable {ι E : Type*}

/-- A real matrix `B : Matrix ι ι ℝ` satisfies the Loewner sandwich `m • 1 ⪯ B ⪯ M • 1`
when `B - m • 1` and `M • 1 - B` are symmetric positive semidefinite. -/
def IsLoewnerBounded [DecidableEq ι] (m M : ℝ) (B : Matrix ι ι ℝ) : Prop :=
  (B - m • (1 : Matrix ι ι ℝ)).PosSemidef ∧ (M • (1 : Matrix ι ι ℝ) - B).PosSemidef

/-- Definitional expansion of `Optimization.IsLoewnerBounded`. -/
theorem isLoewnerBounded_def [DecidableEq ι] (m M : ℝ) (B : Matrix ι ι ℝ) :
    IsLoewnerBounded m M B =
      ((B - m • (1 : Matrix ι ι ℝ)).PosSemidef ∧
        (M • (1 : Matrix ι ι ℝ) - B).PosSemidef) := rfl

/-- Characterization of `Optimization.IsLoewnerBounded`. -/
@[simp, grind =]
theorem isLoewnerBounded_iff [DecidableEq ι] {m M : ℝ} {B : Matrix ι ι ℝ} :
    IsLoewnerBounded m M B ↔
      (B - m • (1 : Matrix ι ι ℝ)).PosSemidef ∧
        (M • (1 : Matrix ι ι ℝ) - B).PosSemidef := Iff.rfl

/-- The subgradient Armijo sufficient-decrease condition at `x` along direction `p` with
parameter `γ` and step length `α`: `f (x + α • p) ≤ f x - γ * α * ‖p‖ ^ 2`. -/
def SatisfiesSubgradientArmijo [AddCommGroup E] [Module ℝ E] [Norm E]
    (f : E → ℝ) (x p : E) (γ α : ℝ) : Prop :=
  f (x + α • p) ≤ f x - γ * α * ‖p‖ ^ 2

/-- Definitional expansion of `Optimization.SatisfiesSubgradientArmijo`. -/
theorem satisfiesSubgradientArmijo_def [AddCommGroup E] [Module ℝ E] [Norm E]
    (f : E → ℝ) (x p : E) (γ α : ℝ) :
    SatisfiesSubgradientArmijo f x p γ α =
      (f (x + α • p) ≤ f x - γ * α * ‖p‖ ^ 2) := rfl

/-- Characterization of `Optimization.SatisfiesSubgradientArmijo`. -/
@[simp, grind =]
theorem satisfiesSubgradientArmijo_iff [AddCommGroup E] [Module ℝ E] [Norm E]
    {f : E → ℝ} {x p : E} {γ α : ℝ} :
    SatisfiesSubgradientArmijo f x p γ α ↔ f (x + α • p) ≤ f x - γ * α * ‖p‖ ^ 2 := Iff.rfl

end Definitions

section LoewnerNorm

variable {ι : Type*} [DecidableEq ι] {m M : ℝ} {B : Matrix ι ι ℝ}

/-- A Loewner-bounded matrix is Hermitian (symmetric over `ℝ`). -/
theorem IsLoewnerBounded.isHermitian (hB : IsLoewnerBounded m M B) : B.IsHermitian := by
  have h1 : (B - m • (1 : Matrix ι ι ℝ)).IsHermitian := hB.1.1
  have h2 : (m • (1 : Matrix ι ι ℝ)).IsHermitian :=
    (Matrix.isHermitian_one (n := ι) (α := ℝ)).smul (show IsSelfAdjoint m from rfl)
  simpa only [sub_add_cancel] using h1.add h2

/-- A Loewner-bounded real matrix is symmetric. -/
theorem IsLoewnerBounded.isSymm (hB : IsLoewnerBounded m M B) : B.IsSymm :=
  hB.isHermitian

/-- Lower quadratic form bound `m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)`. -/
theorem IsLoewnerBounded.le_dotProduct_mulVec [Fintype ι]
    (hB : IsLoewnerBounded m M B) (v : ι → ℝ) :
    m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  have h0 : 0 ≤ v ⬝ᵥ ((B - m • (1 : Matrix ι ι ℝ)) *ᵥ v) := by
    simpa only [star_trivial] using hB.1.dotProduct_mulVec_nonneg v
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h0
  linarith

/-- Upper quadratic form bound `v ⬝ᵥ (B *ᵥ v) ≤ M * (v ⬝ᵥ v)`. -/
theorem IsLoewnerBounded.dotProduct_mulVec_le [Fintype ι]
    (hB : IsLoewnerBounded m M B) (v : ι → ℝ) :
    v ⬝ᵥ (B *ᵥ v) ≤ M * (v ⬝ᵥ v) := by
  have h0 : 0 ≤ v ⬝ᵥ ((M • (1 : Matrix ι ι ℝ) - B) *ᵥ v) := by
    simpa only [star_trivial] using hB.2.dotProduct_mulVec_nonneg v
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h0
  linarith

/-- If `0 ≤ m` and `m • 1 ⪯ B ⪯ M • 1`, then `B` is positive semidefinite. -/
theorem IsLoewnerBounded.posSemidef (hB : IsLoewnerBounded m M B) (hm : 0 ≤ m) :
    B.PosSemidef := by
  have h1 : (m • (1 : Matrix ι ι ℝ)).PosSemidef := by
    refine ⟨(Matrix.isHermitian_one (n := ι) (α := ℝ)).smul (show IsSelfAdjoint m from rfl),
      fun v ↦ ?_⟩
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_trivial,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    refine Finsupp.sum_nonneg fun i _ ↦ Finsupp.sum_nonneg fun j _ ↦ ?_
    split_ifs with hij
    · subst hij; nlinarith [mul_self_nonneg (v i)]
    · exact le_rfl
  simpa only [sub_add_cancel] using hB.1.add h1

private lemma isLoewnerBounded_eigen_sq_repr [Fintype ι] (hB : IsLoewnerBounded m M B)
    (v : EuclideanSpace ℝ ι) :
    let hH : B.IsHermitian := hB.isHermitian
    let b := hH.eigenvectorBasis
    (∀ i, m ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ M) ∧
      ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)‖ ^ 2 =
        ∑ i : ι, (hH.eigenvalues i * ⟪b i, v⟫_ℝ) ^ 2 ∧
      ‖v‖ ^ 2 = ∑ i : ι, ⟪b i, v⟫_ℝ ^ 2 := by
  have hH : B.IsHermitian := hB.isHermitian
  let b := hH.eigenvectorBasis
  have heig_bounds : ∀ i, m ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ M := fun i ↦ by
    rw [hH.eigenvalues_eq i]
    have hn : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    have hnorm : (WithLp.ofLp (b i)) ⬝ᵥ (WithLp.ofLp (b i)) = 1 := by
      have h1 : ∑ j, (b i j) ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using hn
      simpa [dotProduct, sq] using h1
    have hlo := hB.le_dotProduct_mulVec (WithLp.ofLp (b i))
    have hhi := hB.dotProduct_mulVec_le (WithLp.ofLp (b i))
    rw [hnorm, mul_one] at hlo hhi
    exact ⟨by simpa only [star_trivial, RCLike.re_to_real] using hlo,
      by simpa only [star_trivial, RCLike.re_to_real] using hhi⟩
  have hBv_coord : ∀ i,
      ⟪b i, WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)⟫_ℝ = hH.eigenvalues i * ⟪b i, v⟫_ℝ := fun i ↦ by
    have hsym : Bᵀ = B := hH.eq
    have hinner : ⟪b i, WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)⟫_ℝ =
        ⟪WithLp.toLp 2 (B *ᵥ WithLp.ofLp (b i)), v⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_comm, dotProduct_mulVec]
      have hvec : (b i).ofLp ᵥ* B = Bᵀ *ᵥ (b i).ofLp := (mulVec_transpose B _).symm
      rw [hvec, hsym, dotProduct_comm]
    rw [hinner, hH.mulVec_eigenvectorBasis i, WithLp.toLp_smul, real_inner_smul_left]
  have hsq_Bv : ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)‖ ^ 2 =
      ∑ i : ι, (hH.eigenvalues i * ⟪b i, v⟫_ℝ) ^ 2 := by
    have hrepr := b.repr.norm_map (WithLp.toLp 2 (B *ᵥ WithLp.ofLp v))
    rw [← hrepr, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b.repr_apply_apply, hBv_coord i, Real.norm_eq_abs, sq_abs, mul_pow]
  have hsq_v : ‖v‖ ^ 2 = ∑ i : ι, ⟪b i, v⟫_ℝ ^ 2 := by
    have hrepr := b.repr.norm_map v
    rw [← hrepr, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  exact ⟨heig_bounds, hsq_Bv, hsq_v⟩

/-- Euclidean operator upper bound under Loewner sandwiching: when `0 ≤ m` and `0 ≤ M`,
`‖WithLp.toLp 2 (B *ᵥ v)‖ ≤ M * ‖v‖`. -/
theorem IsLoewnerBounded.norm_toLp_mulVec_le [Fintype ι] (hB : IsLoewnerBounded m M B)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (v : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)‖ ≤ M * ‖v‖ := by
  obtain ⟨heig_bounds, hsq_Bv, hsq_v⟩ := isLoewnerBounded_eigen_sq_repr hB v
  have hsq_le : ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [hsq_Bv, mul_pow, hsq_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam_sq : (hB.isHermitian.eigenvalues i) ^ 2 ≤ M ^ 2 := by
      have := mul_self_le_mul_self (hm.trans (heig_bounds i).1) (heig_bounds i).2
      simpa only [sq] using this
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hM (norm_nonneg v))).2

/-- Euclidean operator lower bound under Loewner sandwiching: when `0 ≤ m`,
`m * ‖v‖ ≤ ‖WithLp.toLp 2 (B *ᵥ v)‖`. -/
theorem IsLoewnerBounded.le_norm_toLp_mulVec [Fintype ι] (hB : IsLoewnerBounded m M B)
    (hm : 0 ≤ m) (v : EuclideanSpace ℝ ι) :
    m * ‖v‖ ≤ ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)‖ := by
  obtain ⟨heig_bounds, hsq_Bv, hsq_v⟩ := isLoewnerBounded_eigen_sq_repr hB v
  have hsq_le : (m * ‖v‖) ^ 2 ≤ ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp v)‖ ^ 2 := by
    rw [hsq_Bv, mul_pow, hsq_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam_sq : m ^ 2 ≤ (hB.isHermitian.eigenvalues i) ^ 2 := by
      have := mul_self_le_mul_self hm (heig_bounds i).1
      simpa only [sq] using this
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg _)).2

end LoewnerNorm

section ConvexDirectionalDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a finite convex function `f : E → ℝ` on a finite-dimensional real inner product space,
the convex subdifferential at any point `x` is compact. -/
theorem isCompact_subdifferential_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    IsCompact (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) := by
  have hep : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
    have h := convexOn_iff_convex_epigraph.1 hf
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using h
  have hbot : ∀ z : E, (f z : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hx : ({x} : Set E) ⊆ interior {z : E | (f z : EReal) ≠ ⊤} := by
    have : {z : E | (f z : EReal) ≠ ⊤} = Set.univ := by ext z; simp
    rw [this, interior_univ]; exact subset_univ _
  simpa only [TauCeti.subgradientImage_singleton] using
    TauCeti.isCompact_subgradientImage hep hbot isCompact_singleton hx

/-- The subdifferential of a finite convex function `f : E → ℝ` on a finite-dimensional real inner
product space is nonempty at every point. -/
theorem nonempty_subdifferential_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x).Nonempty := by
  have hep : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
    have h := convexOn_iff_convex_epigraph.1 hf
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using h
  have hbot : ∀ z : E, (f z : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  exact (TauCeti.eventually_nonempty_subdifferential hep hbot
    (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)).self_of_nhds

/-- For a finite convex function `f : E → ℝ` on a finite-dimensional real inner product space,
`{inner ℝ g v | g ∈ ∂f(x)}` is bounded above and attains its supremum. -/
theorem exists_mem_subdifferential_inner_eq_sSup {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x v : E) :
    ∃ g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x,
      inner ℝ g v =
        sSup ((fun g ↦ inner ℝ g v) ''
          TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) := by
  have hc : IsCompact (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) :=
    isCompact_subdifferential_of_convexOn hf x
  have hne : (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x).Nonempty :=
    nonempty_subdifferential_of_convexOn hf x
  have hcont : Continuous (fun g : E ↦ inner ℝ g v) := continuous_id.inner continuous_const
  obtain ⟨g, hg, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨g, hg, le_antisymm ?_ ?_⟩
  · exact le_csSup (hc.image hcont).bddAbove ⟨g, hg, rfl⟩
  · exact csSup_le (hne.image _) fun r ⟨g', hg', hr⟩ ↦ hr ▸ hmax hg'

/-- **Right directional derivative of a finite convex function**: for `f : E → ℝ` convex on `E`,
the slice `t ↦ f (x + t • v)` has right derivative at `0` equal to
`sSup {inner ℝ g v | g ∈ ∂f(x)}`. -/
theorem hasDerivWithinAt_rightDeriv_convexOn_subdifferential {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x v : E) :
    HasDerivWithinAt (fun t : ℝ ↦ f (x + t • v))
      (sSup ((fun g ↦ inner ℝ g v) ''
        TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x))
      (Set.Ioi 0) 0 := by
  let δ : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hδ_conv : ConvexOn ℝ Set.univ δ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : x + (a • t₁ + b • t₂) • v = a • (x + t₁ • v) + b • (x + t₂ • v) := by
      simp only [smul_eq_mul]
      calc x + (a * t₁ + b * t₂) • v
          = (1 : ℝ) • x + (a * t₁ + b * t₂) • v := by rw [one_smul]
        _ = (a + b) • x + (a * t₁ + b * t₂) • v := by rw [hab]
        _ = a • (x + t₁ • v) + b • (x + t₂ • v) := by
            rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
    simpa only [δ, hpt] using hf.2 (mem_univ _) (mem_univ _) ha hb hab
  have hx0 : (0 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
  have hright := hδ_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hx0
  set d := derivWithin δ (Set.Ioi 0) 0
  set S := (fun g ↦ inner ℝ g v) '' TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x
  have hS_bdd : BddAbove S := by
    have hc := isCompact_subdifferential_of_convexOn hf x
    exact (hc.image (continuous_id.inner continuous_const)).bddAbove
  have hS_ne : S.Nonempty := (nonempty_subdifferential_of_convexOn hf x).image _
  have hs_le_d : sSup S ≤ d := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨g, hg, rfl⟩
    have hslope : ∀ t ∈ Set.Ioi (0 : ℝ), inner ℝ g v ≤ slope δ 0 t := fun t ht ↦ by
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hg (x + t • v)
      simp only [add_sub_cancel_left, map_smul] at hsub
      change f x + t * inner ℝ v g ≤ f (x + t • v) at hsub
      have hδ0 : δ 0 = f x := by simp [δ]
      rw [slope_def_field, hδ0, sub_zero, real_inner_comm]
      have hle : t * inner ℝ v g ≤ δ t - f x := by dsimp [δ]; linarith
      exact (le_div_iff₀ ht).2 (by linarith)
    have htend : Tendsto (slope δ 0) (𝓝[>] 0) (𝓝 d) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hright
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hslope)
  have hd_le_s : d ≤ sSup S := by
    let tSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have ht_pos : ∀ k, 0 < tSeq k := fun k ↦ by positivity
    have ht_le : ∀ k, tSeq k ≤ 1 := fun k ↦
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hg_ex : ∀ k, ∃ g, g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal))
        (x + tSeq k • v) := fun k ↦ nonempty_subdifferential_of_convexOn hf _
    let gSeq : ℕ → E := fun k ↦ Classical.choose (hg_ex k)
    have hgSeq : ∀ k, gSeq k ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal))
        (x + tSeq k • v) := fun k ↦ Classical.choose_spec (hg_ex k)
    let K : Set E := Metric.closedBall x ‖v‖
    have hK : IsCompact K := isCompact_closedBall x ‖v‖
    have hep : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
      have h := convexOn_iff_convex_epigraph.1 hf
      simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using h
    have hbot : ∀ z : E, (f z : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
    have hKD : K ⊆ interior {z : E | (f z : EReal) ≠ ⊤} := by
      have : {z : E | (f z : EReal) ≠ ⊤} = Set.univ := by ext z; simp
      rw [this, interior_univ]; exact subset_univ K
    have hG_comp : IsCompact {z : E × E | z.1 ∈ K ∧
        z.2 ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (f w : EReal)) z.1} :=
      TauCeti.isCompact_setOf_mem_subdifferential hep hbot hK hKD
    have hmemG : ∀ k, (x + tSeq k • v, gSeq k) ∈
        {z : E × E | z.1 ∈ K ∧
          z.2 ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (f w : EReal)) z.1} := fun k ↦ by
      refine ⟨?_, hgSeq k⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (ht_pos k).le]
      exact mul_le_of_le_one_left (norm_nonneg v) (ht_le k)
    obtain ⟨⟨xlim, glim⟩, hlim_mem, φ, hφ_mono, hφ_tend⟩ := hG_comp.tendsto_subseq hmemG
    have hx_tend : Tendsto (fun k ↦ x + tSeq (φ k) • v) atTop (𝓝 x) := by
      have ht_tend : Tendsto (fun k ↦ tSeq (φ k)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
      have hsm : Tendsto (fun k ↦ tSeq (φ k) • v) atTop (𝓝 ((0 : ℝ) • v)) :=
        ht_tend.smul tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := x)).add hsm
    have hx_eq : xlim = x :=
      tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hφ_tend) hx_tend
    have hglim_mem : glim ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (f w : EReal)) x :=
      hx_eq ▸ hlim_mem.2
    have hd_le_k : ∀ k, d ≤ inner ℝ (gSeq k) v := fun k ↦ by
      have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 (hgSeq k) x
      simp only [sub_add_cancel_left, map_neg, map_smul] at hsub
      change f (x + tSeq k • v) - tSeq k * inner ℝ v (gSeq k) ≤ f x at hsub
      have hd_slope : d ≤ slope δ 0 (tSeq k) := by
        have htend : Tendsto (slope δ 0) (𝓝[>] 0) (𝓝 d) :=
          (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hright
        have hmono : ∀ s ∈ Set.Ioo (0 : ℝ) (tSeq k), slope δ 0 s ≤ slope δ 0 (tSeq k) := by
          intro s hs
          have hsec := hδ_conv.secant_mono (mem_univ 0) (mem_univ s) (mem_univ (tSeq k))
            hs.1.ne' (ht_pos k).ne' hs.2.le
          simpa [slope_def_field] using hsec
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT (ht_pos k)] with s hs
        exact hmono s hs
      have hδ0 : δ 0 = f x := by simp [δ]
      rw [slope_def_field, hδ0, sub_zero, le_div_iff₀ (ht_pos k)] at hd_slope
      have h1 : tSeq k * d ≤ δ (tSeq k) - f x := by linarith
      have h2 : δ (tSeq k) - f x ≤ tSeq k * inner ℝ (gSeq k) v := by
        dsimp [δ]; rw [real_inner_comm]; linarith
      exact le_of_mul_le_mul_left (h1.trans h2) (ht_pos k)
    have hg_tend : Tendsto (fun k ↦ inner ℝ (gSeq (φ k)) v) atTop (𝓝 (inner ℝ glim v)) :=
      ((continuous_id.inner continuous_const).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hφ_tend))
    have hd_le_glim : d ≤ inner ℝ glim v :=
      ge_of_tendsto hg_tend (Eventually.of_forall fun k ↦ hd_le_k (φ k))
    exact hd_le_glim.trans (le_csSup hS_bdd ⟨glim, hglim_mem, rfl⟩)
  rw [le_antisymm hs_le_d hd_le_s]
  exact hright

/-- Right derivative formula `derivWithin (fun t ↦ f (x + t • v)) (Set.Ioi 0) 0 =
sSup {inner ℝ g v | g ∈ ∂f(x)}`. -/
theorem derivWithin_Ioi_zero_convexOn_eq_sSup_subdifferential {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x v : E) :
    derivWithin (fun t : ℝ ↦ f (x + t • v)) (Set.Ioi 0) 0 =
      sSup ((fun g ↦ inner ℝ g v) ''
        TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) :=
  (hasDerivWithinAt_rightDeriv_convexOn_subdifferential hf x v).derivWithin
    (uniqueDiffWithinAt_Ioi 0)

end ConvexDirectionalDerivative

section SubgradientArmijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Subgradient Armijo step-length existence**: if `f : E → ℝ` is convex,
`‖p‖ ≤ M * ‖g₀‖`, `sSup {inner ℝ g p | g ∈ ∂f(x)} ≤ -(m / 2) * ‖g₀‖ ^ 2`, and
`0 < γ < m / (2 * M ^ 2)` (with `0 < m`, `0 < M`), then there exists `τ > 0` such that
`f (x + α • p) ≤ f x - γ * α * ‖p‖ ^ 2` for all `α ∈ [0, τ]`. -/
theorem exists_subgradientArmijo_bound {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x p g₀ : E} {m M γ : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hp_norm : ‖p‖ ≤ M * ‖g₀‖)
    (hp_desc : sSup ((fun g ↦ inner ℝ g p) ''
      TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) ≤ -(m / 2) * ‖g₀‖ ^ 2)
    (hγ_pos : 0 < γ) (hγ_lt : γ < m / (2 * M ^ 2)) :
    ∃ τ > 0, ∀ α ∈ Set.Icc (0 : ℝ) τ, SatisfiesSubgradientArmijo f x p γ α := by
  by_cases hg₀ : g₀ = 0
  · refine ⟨1, zero_lt_one, fun α _ ↦ ?_⟩
    have hp0 : p = 0 := by
      have h0 : ‖p‖ ≤ 0 := by simpa [hg₀] using hp_norm
      exact norm_eq_zero.1 (le_antisymm h0 (norm_nonneg p))
    simp [SatisfiesSubgradientArmijo, hp0]
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.2 hg₀
  let δ : ℝ → ℝ := fun t ↦ f (x + t • p)
  set s := sSup ((fun g ↦ inner ℝ g p) ''
    TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x)
  have hs_neg : s < 0 := by
    have hpos : 0 < m / 2 * ‖g₀‖ ^ 2 := by positivity
    linarith
  have hderiv := hasDerivWithinAt_rightDeriv_convexOn_subdifferential hf x p
  have htend : Tendsto (slope δ 0) (𝓝[>] 0) (𝓝 s) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv
  let η : ℝ := (1 + 2 * M ^ 2 * γ / m) / 2
  have hratio_lt : 2 * M ^ 2 * γ / m < 1 := by
    rw [div_lt_one hm]
    have := (lt_div_iff₀ (by positivity : 0 < 2 * M ^ 2)).1 hγ_lt
    linarith
  have hratio_pos : 0 < 2 * M ^ 2 * γ / m := by positivity
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_lt : η < 1 := by dsimp [η]; linarith
  have hη_bound : γ ≤ η * m / (2 * M ^ 2) := by
    dsimp [η]
    rw [le_div_iff₀ (by positivity)]
    have hmul : (2 * M ^ 2 * γ / m) * m = 2 * M ^ 2 * γ := by field_simp [hm.ne']
    nlinarith [mul_le_mul_of_nonneg_right
      (show 2 * M ^ 2 * γ / m ≤ (1 + 2 * M ^ 2 * γ / m) / 2 by linarith) hm.le]
  have hs_lt_eta : s < η * s := by nlinarith
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), slope δ 0 α < η * s :=
    htend.eventually (gt_mem_nhds hs_lt_eta)
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨τ, hτ_pos, hτ_sub⟩ := hev
  refine ⟨τ / 2, half_pos hτ_pos, fun α hα ↦ ?_⟩
  rw [satisfiesSubgradientArmijo_iff]
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · simp
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) τ := ⟨hα_pos, hα.2.trans_lt (half_lt_self hτ_pos)⟩
  have hslope : slope δ 0 α < η * s := hτ_sub hα_Ioo
  have hδ0 : δ 0 = f x := by simp [δ]
  rw [slope_def_field, hδ0, sub_zero, div_lt_iff₀ hα_pos] at hslope
  have h_arm1 : f (x + α • p) ≤ f x + α * (η * s) := by
    dsimp [δ] at hslope; linarith
  have h_arm2 : α * (η * s) ≤ -(α * η * (m / 2) * ‖g₀‖ ^ 2) := by
    have hmul : η * s ≤ η * (-(m / 2) * ‖g₀‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hp_desc hη_pos.le
    nlinarith [hα_pos.le]
  have hp_sq : ‖p‖ ^ 2 ≤ M ^ 2 * ‖g₀‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg p) hp_norm
    nlinarith [sq_nonneg M, sq_nonneg ‖g₀‖]
  have h_arm3 : γ * α * ‖p‖ ^ 2 ≤ α * η * (m / 2) * ‖g₀‖ ^ 2 := by
    calc γ * α * ‖p‖ ^ 2
        ≤ (η * m / (2 * M ^ 2)) * α * (M ^ 2 * ‖g₀‖ ^ 2) := by gcongr
      _ = α * η * (m / 2) * ‖g₀‖ ^ 2 := by field_simp [hM.ne']
  linarith

/-- Matrix-operator specialization of `exists_subgradientArmijo_bound` for `EuclideanSpace ℝ ι`:
for Loewner-bounded `m • 1 ⪯ B ⪯ M • 1`, `p = -WithLp.toLp 2 (B *ᵥ WithLp.ofLp g₀)`, and
subgradient descent `∀ g ∈ ∂f(x), inner ℝ g p ≤ -(m / 2) * ‖g₀‖ ^ 2`, there exists `γ ∈ Ioo 0 1`
and `τ > 0` satisfying the subgradient Armijo condition on `[0, τ]`. -/
theorem exists_subgradientArmijo_bound_of_loewner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x g₀ : EuclideanSpace ℝ ι} {m M : ℝ} {B : Matrix ι ι ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hB : IsLoewnerBounded m M B)
    (hp_desc : ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fun z ↦ (f z : EReal)) x,
      inner ℝ g (-WithLp.toLp 2 (B *ᵥ WithLp.ofLp g₀)) ≤ -(m / 2) * ‖g₀‖ ^ 2) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ τ > 0,
      ∀ α ∈ Set.Icc (0 : ℝ) τ,
        SatisfiesSubgradientArmijo f x (-WithLp.toLp 2 (B *ᵥ WithLp.ofLp g₀)) γ α := by
  let p : EuclideanSpace ℝ ι := -WithLp.toLp 2 (B *ᵥ WithLp.ofLp g₀)
  have hM : 0 < M := hm.trans_le hmM
  have hp_norm : ‖p‖ ≤ M * ‖g₀‖ := by
    dsimp [p]; rw [norm_neg]; exact hB.norm_toLp_mulVec_le hm.le hM.le g₀
  have hsup : sSup ((fun g ↦ inner ℝ g p) ''
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun z ↦ (f z : EReal)) x) ≤
      -(m / 2) * ‖g₀‖ ^ 2 := by
    refine csSup_le ((nonempty_subdifferential_of_convexOn hf x).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hp_desc g hg
  let γ : ℝ := min (1 / 2) (m / (4 * M ^ 2))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_lt1 : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hγ_lt2 : γ < m / (2 * M ^ 2) := (min_le_right _ _).trans_lt (by
    have hpos : 0 < m / (2 * M ^ 2) := by positivity
    calc m / (4 * M ^ 2) = (1 / 2) * (m / (2 * M ^ 2)) := by ring
      _ < m / (2 * M ^ 2) := by linarith)
  obtain ⟨τ, hτ, harm⟩ := exists_subgradientArmijo_bound hf hm hM hp_norm hsup hγ_pos hγ_lt2
  exact ⟨γ, ⟨hγ_pos, hγ_lt1⟩, τ, hτ, harm⟩

end SubgradientArmijo

section StrongConvexityCoercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma quadratic_lower_bound_of_strongConvexOn {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ x : E, f 0 + ℓ x + (μ / 2) * ‖x‖ ^ 2 ≤ f x := by
  have hconv : ConvexOn ℝ Set.univ f := hf.convexOn fun _ ↦ by positivity
  have hcont : Continuous f := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  let epiOpen : Set (E × ℝ) := {p : E × ℝ | f p.1 < p.2}
  have hepi_open : IsOpen epiOpen := isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have hepi_conv : Convex ℝ epiOpen := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    have hfa := hconv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hfa
    simp only [epiOpen, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx₁ hx₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hx₂
    · have h1 : a * f x₁ < a * r₁ := mul_lt_mul_of_pos_left hx₁ ha_pos
      have h2 : b * f x₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left hx₂.le hb
      linarith
  have hnot : (0, f 0) ∉ epiOpen := by simp [epiOpen]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hepi_conv hepi_open hnot
  have hc_neg : L (0, 1) < 0 := by
    have hmem : (0, f 0 + 1) ∈ epiOpen := by simp [epiOpen]
    have hlt := hL (0, f 0 + 1) hmem
    have hsplit : ((0 : E), f 0 + 1) = (0, f 0) + (0, (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add] at hlt
    linarith
  let c : ℝ := -L (0, 1)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let ℓ : E →L[ℝ] ℝ := (c⁻¹) • L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hsupp : ∀ x : E, f 0 + ℓ x ≤ f x := fun x ↦ by
    have hge : ∀ ε ∈ Set.Ioi (0 : ℝ), L (x, f x + ε) < L (0, f 0) := fun ε hε ↦
      hL (x, f x + ε) (by simpa [epiOpen] using hε)
    have hle : L (x, f x) ≤ L (0, f 0) := by
      have hc : Continuous fun ε : ℝ ↦ L (x, f x + ε) :=
        L.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id))
      have htend : Tendsto (fun ε : ℝ ↦ L (x, f x + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (L (x, f x))) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ (hge ε hε).le)
    have hsplit1 : (x, f x) = (x, (0 : ℝ)) + f x • ((0 : E), (1 : ℝ)) := by
      ext <;> simp [smul_eq_mul]
    have hsplit0 : (0, f 0) = f 0 • ((0 : E), (1 : ℝ)) := by ext <;> simp [smul_eq_mul]
    rw [hsplit1, hsplit0, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
    have hLx : L (x, 0) + (-c) * f x ≤ (-c) * f 0 := by
      have : L (0, 1) = -c := by dsimp [c]; ring
      rw [this] at hle
      linarith
    have hLxd : c * f 0 + L (x, 0) ≤ c * f x := by linarith
    have hℓ_eq : ℓ x = c⁻¹ * L (x, 0) := rfl
    rw [hℓ_eq]
    have hmul := mul_le_mul_of_nonneg_left hLxd (inv_pos.2 hc_pos).le
    have hinv : c⁻¹ * (c * f 0 + L (x, 0)) = f 0 + c⁻¹ * L (x, 0) := by
      field_simp [hc_pos.ne']
    have hinv2 : c⁻¹ * (c * f x) = f x := by field_simp [hc_pos.ne']
    linarith
  refine ⟨ℓ, fun x ↦ ?_⟩
  have hsub : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      f 0 + ℓ (t • x) ≤ f (t • x) := fun t _ ↦ hsupp (t • x)
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      f 0 + ℓ x + (1 - t) * (μ / 2 * ‖x‖ ^ 2) ≤ f x := fun t ht ↦ by
    have h := hf.2 (mem_univ (0 : E)) (mem_univ x) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_zero, zero_add, smul_eq_mul, zero_sub, norm_neg] at h
    have hsup := hsub t ht
    rw [ℓ.map_smul, smul_eq_mul] at hsup
    have hineq : t * (f 0 + ℓ x + (1 - t) * (μ / 2 * ‖x‖ ^ 2)) ≤ t * f x := by nlinarith
    exact le_of_mul_le_mul_left hineq ht.1
  have htend : Tendsto (fun t : ℝ ↦ f 0 + ℓ x + (1 - t) * (μ / 2 * ‖x‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (f 0 + ℓ x + 1 * (μ / 2 * ‖x‖ ^ 2))) := by
    have hc : Continuous fun t : ℝ ↦ f 0 + ℓ x + (1 - t) * (μ / 2 * ‖x‖ ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto htend
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hbound t ht)
  linarith

/-- Every `μ`-strongly convex function (`μ > 0`) on a finite-dimensional real normed space is
bounded from below on `Set.univ`. -/
theorem bddBelow_of_strongConvexOn {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ) :
    BddBelow (Set.range f) := by
  obtain ⟨ℓ, hℓ⟩ := quadratic_lower_bound_of_strongConvexOn hf hμ.le
  refine ⟨f 0 - ‖ℓ‖ ^ 2 / (2 * μ), ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := hℓ x
  have h2 : -‖ℓ‖ * ‖x‖ ≤ ℓ x := by
    have := abs_le.1 (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm x)
    linarith
  have h3 : 0 ≤ (μ / 2) * (‖x‖ - ‖ℓ‖ / μ) ^ 2 := by positivity
  have hsq : (μ / 2) * (‖x‖ - ‖ℓ‖ / μ) ^ 2 =
      (μ / 2) * ‖x‖ ^ 2 - ‖ℓ‖ * ‖x‖ + ‖ℓ‖ ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']; ring
  linarith

/-- Every `μ`-strongly convex function (`μ > 0`) on a finite-dimensional real normed space has
compact sublevel sets `{x | f x ≤ c}`. -/
theorem isCompact_sublevel_of_strongConvexOn {f : E → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ) (c : ℝ) :
    IsCompact {x : E | f x ≤ c} := by
  have hconv : ConvexOn ℝ Set.univ f := hf.convexOn fun _ ↦ by positivity
  have hcont : Continuous f := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  obtain ⟨ℓ, hℓ⟩ := quadratic_lower_bound_of_strongConvexOn hf hμ.le
  let D : ℝ := max 0 (c - (f 0 - ‖ℓ‖ ^ 2 / (2 * μ)))
  let R : ℝ := ‖ℓ‖ / μ + Real.sqrt (2 * D / μ)
  refine (isCompact_closedBall (0 : E) R).of_isClosed_subset
    (isClosed_le hcont continuous_const) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := hℓ x
  have h2 : -‖ℓ‖ * ‖x‖ ≤ ℓ x := by
    have := abs_le.1 (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm x)
    linarith
  have hsq : (μ / 2) * (‖x‖ - ‖ℓ‖ / μ) ^ 2 =
      (μ / 2) * ‖x‖ ^ 2 - ‖ℓ‖ * ‖x‖ + ‖ℓ‖ ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']; ring
  have hle : (μ / 2) * (‖x‖ - ‖ℓ‖ / μ) ^ 2 ≤ D := by
    have hc : f x ≤ c := hx
    have hD : c - (f 0 - ‖ℓ‖ ^ 2 / (2 * μ)) ≤ D := le_max_right _ _
    linarith
  have hsq_le : (‖x‖ - ‖ℓ‖ / μ) ^ 2 ≤ 2 * D / μ := by
    rw [le_div_iff₀ hμ]; linarith
  have habs : |‖x‖ - ‖ℓ‖ / μ| ≤ Real.sqrt (2 * D / μ) := Real.abs_le_sqrt hsq_le
  linarith [(abs_le.1 habs).2]

end StrongConvexityCoercivity

section Witnesses

/-- Positive nonsmooth witness on `EuclideanSpace ℝ (Fin 2)`: `f x = |x 0| + x 1 ^ 2` is convex,
has `(0, 2) ∈ ∂f(0, 1)`, and satisfies `SatisfiesSubgradientArmijo f (0, 1) (0, -2) (1 / 4) α`
for every `α ∈ [0, 3 / 4]`. -/
theorem exists_nontrivial_subgradientArmijo_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + (x 1) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let g₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let p : EuclideanSpace ℝ (Fin 2) := -g₀
    ConvexOn ℝ Set.univ f ∧
      g₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ α ∈ Set.Icc (0 : ℝ) (3 / 4), SatisfiesSubgradientArmijo f x₀ p (1 / 4) α := by
  intro f x₀ g₀ p
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have h0 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| := by
      calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
      have hsub : (a * x 1 + b * y 1) ^ 2 - (a * x 1 ^ 2 + b * y 1 ^ 2) =
          -(a * b * (x 1 - y 1) ^ 2) := by
        have : a * x 1 ^ 2 + b * y 1 ^ 2 = (a + b) * (a * x 1 ^ 2 + b * y 1 ^ 2) := by
          rw [hab, one_mul]
        nlinarith
      nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
    linarith
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    simp only [f, x₀, g₀, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply]
    have hsq : 0 ≤ (y 1 - 1) ^ 2 := sq_nonneg _
    have habs : 0 ≤ |y 0| := abs_nonneg _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      abs_zero, zero_add, one_pow]
    nlinarith
  · intro α hα
    rw [satisfiesSubgradientArmijo_iff]
    have hp_sq : ‖p‖ ^ 2 = 4 := by
      dsimp [p, g₀]
      rw [norm_neg, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
      norm_num
    have hval : f (x₀ + α • p) = (1 - 2 * α) ^ 2 := by
      simp [f, x₀, p, g₀, abs_zero]
      ring
    have hx0 : f x₀ = 1 := by simp [f, x₀]
    rw [hval, hx0, hp_sq]
    nlinarith [hα.1, hα.2]

/-- Sharpness witness for unbounded-below objectives: `f x = x` on `ℝ` is convex and satisfies
`SatisfiesSubgradientArmijo id 0 (-1) (1 / 2) α` for all `α ≥ 0` even though `f` is not bounded
from below. -/
theorem exists_armijo_unbounded_below_witness :
    ConvexOn ℝ Set.univ (id : ℝ → ℝ) ∧ ¬ BddBelow (Set.range (id : ℝ → ℝ)) ∧
      ∀ α ≥ (0 : ℝ), SatisfiesSubgradientArmijo id (0 : ℝ) (-1 : ℝ) (1 / 2) α := by
  refine ⟨convexOn_id convex_univ, ?_, fun α hα ↦ ?_⟩
  · rintro ⟨m, hm⟩
    have hle : m ≤ id (m - 1) := hm ⟨m - 1, rfl⟩
    change m ≤ m - 1 at hle
    linarith
  · simp [SatisfiesSubgradientArmijo]; linarith

end Witnesses

end Optimization
