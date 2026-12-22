module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Low-Dimensional Compact Convex Families, Cores, and Balanced Refinements

Foundational definitions and calculus for Lipschitz selections of set-valued mappings from an
extended pseudometric space `M` into low-dimensional nonempty compact convex subsets of a real
normed vector space `X`:

1. **Low-dimensional compact convex families**: `Metric.compactConvexDimLe m X` (`𝓚_m(X)`, defined
   via `Module.rank ℝ (affineSpan ℝ K).direction ≤ m` so infinite-dimensional ambient spaces never
   trigger `Module.finrank = 0` junk values), `Metric.compactConvexFinDim X` (`𝓚(X)`), and
   `Metric.closedConvexNonempty X` (`𝓒(X)`), with singleton, zero-dimensional, closed-convex subset,
   finite-dimensional ambient `finrank`, and compact line-segment membership laws.
2. **Finiteness exponents and finiteness numbers**: `Metric.finitenessExponent m X`
   (`ℓ(m, X) = min (m + 1) (dim_ℝ X)`) and `Metric.finitenessNumber m X` (`N(m, X) = 2 ^ ℓ(m, X)`),
   with finite-dimensional `min (m + 1) (finrank ℝ X)` and infinite-dimensional `m + 1` evaluations
   plus specializations on `ℝ`, `ℝ²`, and spaces of rank `> 1`.
3. **Extended-pseudometric Lipschitz seminorms and selections**: `Metric.lipschitzESeminorm`,
   `Metric.lipschitzESeminormOn`, `Metric.IsLipschitzSelection`, `Metric.HasLipschitzSelection`,
   and `Metric.HasFinsetLipschitzSelection`, with order bridges to `LipschitzWith`, pointwise
   edistance bounds, seminorm algebra, and restriction/cardinality/constant monotonicity.
4. **Extended-radius closed-ball thickenings and Hausdorff distance**: `Metric.closedThickening`
   (`A + closedEBall 0 r` for `r : ℝ≥0∞`), additive semigroup law `closedThickening_add` in any
   real normed space, convexity and compactness-to-closedness preservation across all `r : ℝ≥0∞`,
   and infimal / compact-inclusion characterizations of `Metric.hausdorffEDist`.
5. **Cores and iterated balanced refinements**: `Metric.IsGammaCore`, `Metric.IsCore`,
   `Metric.balancedRefinement`, and `Metric.iteratedBalancedRefinement`, with monotonicity,
   Lipschitz-selection invariance, `compactConvexDimLe` preservation, and fixed-point stabilization
   characterizations of Hausdorff-Lipschitz mappings and `γ`-cores.
6. **Concrete nontrivial witnesses**: non-singleton two-dimensional moving closed-disk cores on
   `EuclideanSpace ℝ (Fin 2)` and strict balanced-refinement contraction of disjoint segments to a
   stabilizing `1`-core on `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)`.

## Main declarations

* `Metric.compactConvexDimLe`, `Metric.compactConvexFinDim`, `Metric.closedConvexNonempty`,
  `Metric.mem_compactConvexDimLe_zero_iff_exists_singleton`,
  `Metric.mem_compactConvexDimLe_of_subset`, `Metric.mem_compactConvexDimLe_of_finrank_le`,
  `Metric.segment_mem_compactConvexDimLe_one`.
* `Metric.finitenessExponent`, `Metric.finitenessNumber`,
  `Metric.finitenessExponent_eq_min_finrank`, `Metric.finitenessExponent_of_not_finiteDimensional`,
  `Metric.finitenessExponent_le_succ`, `Metric.finitenessExponent_two_of_finrank_eq_two`,
  `Metric.finitenessExponent_one_of_one_lt_rank`, `Metric.finitenessNumber_two_of_finrank_eq_two`,
  `Metric.finitenessNumber_one_of_one_lt_rank`, `Metric.finitenessExponent_one_real`,
  `Metric.finitenessNumber_one_real`.
* `Metric.lipschitzESeminorm`, `Metric.lipschitzESeminormOn`, `Metric.IsLipschitzSelection`,
  `Metric.HasLipschitzSelection`, `Metric.HasFinsetLipschitzSelection`,
  `Metric.lipschitzESeminorm_le_of_lipschitzWith`, `Metric.lipschitzWith_of_lipschitzESeminorm_le`,
  `Metric.lipschitzESeminorm_le_iff_lipschitzWith`, `Metric.edist_le_lipschitzESeminorm_mul_edist`,
  `Metric.isLipschitzSelection_iff_lipschitzESeminorm_le`.
* `Metric.closedThickening`, `Metric.closedThickening_add`, `Metric.Convex.closedThickening`,
  `Metric.IsCompact.isClosed_closedThickening`, `Metric.hausdorffEDist_eq_sInf_closedThickening`,
  `Metric.hausdorffEDist_le_of_closedThickening`, `Metric.hausdorffEDist_le_iff_closedThickening`.
* `Metric.IsGammaCore`, `Metric.IsCore`, `Metric.balancedRefinement`,
  `Metric.iteratedBalancedRefinement`, `Metric.IsLipschitzSelection.mem_balancedRefinement`,
  `Metric.IsLipschitzSelection.mem_iteratedBalancedRefinement`,
  `Metric.balancedRefinement_mem_compactConvexDimLe`,
  `Metric.iteratedBalancedRefinement_mem_compactConvexDimLe`,
  `Metric.balancedRefinement_eq_self_iff_hausdorffEDist_le`,
  `Metric.isGammaCore_iff_balancedRefinement_eq_self`,
  `Metric.isGammaCore_iteratedBalancedRefinement_iff`.
* `Metric.closedBall_mem_compactConvexDimLe_two_euclideanSpace`,
  `Metric.finitenessNumber_one_euclideanSpace_fin_two`,
  `Metric.isGammaCore_movingDisk_euclideanSpace`,
  `Metric.finitenessNumber_one_piLp_infty_fin_two`,
  `Metric.balancedRefinement_twoSegmentPiLp_eq`,
  `Metric.isGammaCore_balancedRefinement_twoSegmentPiLp`.

## References

* Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, arXiv:2102.07609
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set
open scoped NNReal ENNReal Pointwise

namespace Metric

/-! ### 1. Low-dimensional compact convex families -/

section CompactConvexFamilies

/-- The family `𝓚_m(X)` of all nonempty compact convex subsets `K ⊆ X` whose affine hull has
real vector-space dimension (`Module.rank`) at most `m`. -/
def compactConvexDimLe (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (Set X) :=
  {K | K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
    Module.rank ℝ (affineSpan ℝ K).direction ≤ (m : Cardinal)}

/-- Definitional expansion of `Metric.compactConvexDimLe`. -/
theorem compactConvexDimLe_def (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    compactConvexDimLe m X =
      {K | K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
        Module.rank ℝ (affineSpan ℝ K).direction ≤ (m : Cardinal)} := rfl

/-- The family `𝓚(X) = ⋃ m : ℕ, 𝓚_m(X)` of all nonempty finite-dimensional compact convex subsets
of `X`. -/
def compactConvexFinDim (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (Set X) :=
  ⋃ m : ℕ, compactConvexDimLe m X

/-- Definitional expansion of `Metric.compactConvexFinDim`. -/
theorem compactConvexFinDim_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    compactConvexFinDim X = ⋃ m : ℕ, compactConvexDimLe m X := rfl

/-- The family `𝓒(X)` of all nonempty closed convex subsets of `X`. -/
def closedConvexNonempty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (Set X) :=
  {K | K.Nonempty ∧ IsClosed K ∧ Convex ℝ K}

/-- Definitional expansion of `Metric.closedConvexNonempty`. -/
theorem closedConvexNonempty_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    closedConvexNonempty X = {K | K.Nonempty ∧ IsClosed K ∧ Convex ℝ K} := rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[simp, grind =]
theorem mem_compactConvexDimLe_iff {m : ℕ} {K : Set X} :
    K ∈ compactConvexDimLe m X ↔
      K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
        Module.rank ℝ (affineSpan ℝ K).direction ≤ (m : Cardinal) := Iff.rfl

@[simp, grind =]
theorem mem_compactConvexFinDim_iff {K : Set X} :
    K ∈ compactConvexFinDim X ↔ ∃ m : ℕ, K ∈ compactConvexDimLe m X := Set.mem_iUnion

@[simp, grind =]
theorem mem_closedConvexNonempty_iff {K : Set X} :
    K ∈ closedConvexNonempty X ↔ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K := Iff.rfl

/-- Every member of `compactConvexDimLe m X` is nonempty. -/
theorem nonempty_of_mem_compactConvexDimLe {m : ℕ} {K : Set X} (hK : K ∈ compactConvexDimLe m X) :
    K.Nonempty := hK.1

/-- Every member of `compactConvexDimLe m X` is compact. -/
theorem isCompact_of_mem_compactConvexDimLe {m : ℕ} {K : Set X} (hK : K ∈ compactConvexDimLe m X) :
    IsCompact K := hK.2.1

/-- Every member of `compactConvexDimLe m X` is closed. -/
theorem isClosed_of_mem_compactConvexDimLe {m : ℕ} {K : Set X} (hK : K ∈ compactConvexDimLe m X) :
    IsClosed K := hK.2.1.isClosed

/-- Every member of `compactConvexDimLe m X` is convex over `ℝ`. -/
theorem convex_of_mem_compactConvexDimLe {m : ℕ} {K : Set X} (hK : K ∈ compactConvexDimLe m X) :
    Convex ℝ K := hK.2.2.1

/-- Every member of `compactConvexDimLe m X` has affine-hull direction of `ℝ`-rank at most `m`. -/
theorem rank_direction_affineSpan_le_of_mem_compactConvexDimLe {m : ℕ} {K : Set X}
    (hK : K ∈ compactConvexDimLe m X) :
    Module.rank ℝ (affineSpan ℝ K).direction ≤ (m : Cardinal) := hK.2.2.2

/-- Monotonicity of `compactConvexDimLe m X` in the dimension bound `m`. -/
theorem compactConvexDimLe_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    compactConvexDimLe m₁ X ⊆ compactConvexDimLe m₂ X :=
  fun _ hK ↦ ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.trans (Nat.cast_le.mpr hm)⟩

/-- Each bounded-dimension family `compactConvexDimLe m X` is contained in `compactConvexFinDim X`.
-/
theorem compactConvexDimLe_subset_compactConvexFinDim (m : ℕ) :
    compactConvexDimLe m X ⊆ compactConvexFinDim X :=
  Set.subset_iUnion (fun k ↦ compactConvexDimLe k X) m

/-- Every compact convex set of affine dimension at most `m` is nonempty, closed, and convex. -/
theorem compactConvexDimLe_subset_closedConvexNonempty (m : ℕ) :
    compactConvexDimLe m X ⊆ closedConvexNonempty X :=
  fun _ hK ↦ ⟨hK.1, hK.2.1.isClosed, hK.2.2.1⟩

/-- Every finite-dimensional compact convex set is nonempty, closed, and convex. -/
theorem compactConvexFinDim_subset_closedConvexNonempty :
    compactConvexFinDim X ⊆ closedConvexNonempty X :=
  Set.iUnion_subset compactConvexDimLe_subset_closedConvexNonempty

/-- Every singleton `{a}` belongs to `compactConvexDimLe m X` for all `m : ℕ`. -/
theorem singleton_mem_compactConvexDimLe (m : ℕ) (a : X) :
    ({a} : Set X) ∈ compactConvexDimLe m X := by
  refine ⟨Set.singleton_nonempty a, isCompact_singleton, convex_singleton a, ?_⟩
  rw [direction_affineSpan, vectorSpan_singleton]
  simp

/-- Zero-dimensional nonempty compact convex subsets of `X` are precisely the singletons. -/
theorem mem_compactConvexDimLe_zero_iff_exists_singleton {K : Set X} :
    K ∈ compactConvexDimLe 0 X ↔ ∃ a : X, K = {a} := by
  constructor
  · rintro ⟨⟨a, ha⟩, -, -, hrank⟩
    rw [Nat.cast_zero, nonpos_iff_eq_zero, rank_zero_iff] at hrank
    have hbot : vectorSpan ℝ K = ⊥ := by
      rw [← direction_affineSpan]
      exact Submodule.eq_bot_of_subsingleton
    have hsub : K.Subsingleton := (vectorSpan_eq_bot_iff_subsingleton ℝ).mp hbot
    exact ⟨a, Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx ↦ hsub hx ha⟩⟩
  · rintro ⟨a, rfl⟩
    exact singleton_mem_compactConvexDimLe 0 a

/-- Any nonempty closed convex subset of a member of `compactConvexDimLe m X` also belongs to
`compactConvexDimLe m X`. -/
theorem mem_compactConvexDimLe_of_subset {m : ℕ} {K₁ K₂ : Set X} (hsub : K₁ ⊆ K₂)
    (hne : K₁.Nonempty) (hcl : IsClosed K₁) (hconv : Convex ℝ K₁)
    (hK₂ : K₂ ∈ compactConvexDimLe m X) : K₁ ∈ compactConvexDimLe m X := by
  refine ⟨hne, hK₂.2.1.of_isClosed_subset hcl hsub, hconv, ?_⟩
  have hdir : (affineSpan ℝ K₁).direction ≤ (affineSpan ℝ K₂).direction := by
    simpa only [direction_affineSpan] using vectorSpan_mono ℝ hsub
  exact (Submodule.rank_mono hdir).trans hK₂.2.2.2

/-- In a finite-dimensional real normed space of `finrank ≤ m`, every nonempty compact convex set
belongs to `compactConvexDimLe m X`. -/
theorem mem_compactConvexDimLe_of_finrank_le [FiniteDimensional ℝ X] {m : ℕ}
    (hdim : Module.finrank ℝ X ≤ m) {K : Set X} (hne : K.Nonempty) (hcomp : IsCompact K)
    (hconv : Convex ℝ K) : K ∈ compactConvexDimLe m X := by
  refine ⟨hne, hcomp, hconv, ?_⟩
  calc
    Module.rank ℝ (affineSpan ℝ K).direction
      ≤ Module.rank ℝ X :=
        ((affineSpan ℝ K).direction.subtype).rank_le_of_injective Subtype.val_injective
    _ = (Module.finrank ℝ X : Cardinal) := (Module.finrank_eq_rank ℝ X).symm
    _ ≤ (m : Cardinal) := Nat.cast_le.mpr hdim

/-- Every compact line segment `segment ℝ a b` belongs to `compactConvexDimLe 1 X`. -/
theorem segment_mem_compactConvexDimLe_one (a b : X) :
    segment ℝ a b ∈ compactConvexDimLe 1 X := by
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  refine ⟨⟨a, left_mem_segment ℝ a b⟩, hcomp, convex_segment a b, ?_⟩
  have hspan : vectorSpan ℝ (segment ℝ a b) ≤ Submodule.span ℝ {b - a} := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [segment_eq_image'] at hp₁ hp₂
    rcases hp₁ with ⟨t₁, -, rfl⟩
    rcases hp₂ with ⟨t₂, -, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, vsub_eq_sub, add_sub_add_left_eq_sub, ← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [direction_affineSpan]
  calc
    Module.rank ℝ (vectorSpan ℝ (segment ℝ a b))
      ≤ Module.rank ℝ (Submodule.span ℝ ({b - a} : Set X)) := Submodule.rank_mono hspan
    _ ≤ Cardinal.mk ({b - a} : Set X) := rank_span_le {b - a}
    _ = ((1 : ℕ) : Cardinal) := by simp

/-- Every compact line segment `segment ℝ a b` belongs to `compactConvexDimLe m X` when `1 ≤ m`. -/
theorem segment_mem_compactConvexDimLe {m : ℕ} (hm : 1 ≤ m) (a b : X) :
    segment ℝ a b ∈ compactConvexDimLe m X :=
  compactConvexDimLe_mono hm (segment_mem_compactConvexDimLe_one a b)

end CompactConvexFamilies

/-! ### 2. Finiteness exponent and finiteness number -/

section FinitenessNumber

/-- The finiteness exponent `ℓ(m, X) = min(m + 1, dim_ℝ X)` governing the Fefferman–Shvartsman
finiteness principle and balanced-refinement depth for `𝓚_m(X)`. -/
noncomputable def finitenessExponent (m : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℕ :=
  Cardinal.toNat (min ((m + 1 : ℕ) : Cardinal) (Module.rank ℝ X))

/-- Definitional expansion of `Metric.finitenessExponent`. -/
theorem finitenessExponent_def (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    finitenessExponent m X = Cardinal.toNat (min ((m + 1 : ℕ) : Cardinal) (Module.rank ℝ X)) := rfl

/-- The finiteness number `N(m, X) = 2 ^ ℓ(m, X)` for `𝓚_m(X)`. -/
noncomputable def finitenessNumber (m : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℕ :=
  2 ^ finitenessExponent m X

/-- Definitional expansion of `Metric.finitenessNumber`. -/
theorem finitenessNumber_def (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    finitenessNumber m X = 2 ^ finitenessExponent m X := rfl

/-- The finiteness exponent `finitenessExponent m X` never exceeds `m + 1`. -/
theorem finitenessExponent_le_succ (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    finitenessExponent m X ≤ m + 1 := by
  rw [finitenessExponent_def]
  exact (Cardinal.toNat_le_toNat (min_le_left _ _) Cardinal.natCast_lt_aleph0).trans_eq
    (Cardinal.toNat_natCast (m + 1))

/-- Every finiteness number `finitenessNumber m X` is strictly positive. -/
theorem finitenessNumber_pos (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    0 < finitenessNumber m X := by
  rw [finitenessNumber_def]
  positivity

/-- Upper bound `finitenessNumber m X ≤ 2 ^ (m + 1)`. -/
theorem finitenessNumber_le_pow_succ (m : ℕ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : finitenessNumber m X ≤ 2 ^ (m + 1) :=
  Nat.pow_le_pow_right (by omega) (finitenessExponent_le_succ m X)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On a finite-dimensional real normed space, `finitenessExponent m X` equals
`min (m + 1) (Module.finrank ℝ X)`. -/
theorem finitenessExponent_eq_min_finrank [FiniteDimensional ℝ X] (m : ℕ) :
    finitenessExponent m X = min (m + 1) (Module.finrank ℝ X) := by
  rw [finitenessExponent_def, ← Module.finrank_eq_rank ℝ X]
  rcases le_total (m + 1) (Module.finrank ℝ X) with h | h
  · rw [min_eq_left (Nat.cast_le.mpr h), min_eq_left h, Cardinal.toNat_natCast]
  · rw [min_eq_right (Nat.cast_le.mpr h), min_eq_right h, Cardinal.toNat_natCast]

/-- On an infinite-dimensional real normed space, `finitenessExponent m X` equals `m + 1`. -/
theorem finitenessExponent_of_not_finiteDimensional (h : ¬ FiniteDimensional ℝ X) (m : ℕ) :
    finitenessExponent m X = m + 1 := by
  have hinf : Cardinal.aleph0 ≤ Module.rank ℝ X := by
    rw [← not_lt]
    exact fun hlt ↦ h (Module.rank_lt_aleph0_iff.mp hlt)
  have hle : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ X :=
    Cardinal.natCast_lt_aleph0.le.trans hinf
  rw [finitenessExponent_def, min_eq_left hle, Cardinal.toNat_natCast]

/-- Monotonicity of `finitenessExponent m X` in `m`. -/
theorem finitenessExponent_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    finitenessExponent m₁ X ≤ finitenessExponent m₂ X := by
  rw [finitenessExponent_def, finitenessExponent_def]
  refine Cardinal.toNat_le_toNat (min_le_min_right _ (Nat.cast_le.mpr (by omega))) ?_
  exact (min_le_left _ _).trans_lt Cardinal.natCast_lt_aleph0

/-- Monotonicity of `finitenessNumber m X` in `m`. -/
theorem finitenessNumber_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    finitenessNumber m₁ X ≤ finitenessNumber m₂ X :=
  Nat.pow_le_pow_right (by omega) (finitenessExponent_mono hm)

/-- On any real normed space of `finrank = 2`, `finitenessExponent 2 X = 2`. -/
theorem finitenessExponent_two_of_finrank_eq_two (h : Module.finrank ℝ X = 2) :
    finitenessExponent 2 X = 2 := by
  have : FiniteDimensional ℝ X := .of_finrank_pos (by omega)
  rw [finitenessExponent_eq_min_finrank, h]
  omega

/-- On any real normed space of `finrank = 2`, `finitenessNumber 2 X = 4`. -/
theorem finitenessNumber_two_of_finrank_eq_two (h : Module.finrank ℝ X = 2) :
    finitenessNumber 2 X = 4 := by
  rw [finitenessNumber_def, finitenessExponent_two_of_finrank_eq_two h]
  rfl

/-- Whenever `1 < Module.rank ℝ X` (finite- or infinite-dimensional), `finitenessExponent 1 X = 2`.
-/
theorem finitenessExponent_one_of_one_lt_rank (h : (1 : Cardinal) < Module.rank ℝ X) :
    finitenessExponent 1 X = 2 := by
  have h2 : ((1 + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ X := by
    rcases lt_or_ge (Module.rank ℝ X) Cardinal.aleph0 with hlt | hge
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
      rw [hn] at h ⊢
      have hn1 : 1 < n := by exact_mod_cast h
      exact Nat.cast_le.mpr (by omega)
    · exact Cardinal.natCast_lt_aleph0.le.trans hge
  rw [finitenessExponent_def, min_eq_left h2, Cardinal.toNat_natCast]

/-- Whenever `1 < Module.rank ℝ X` (finite- or infinite-dimensional), `finitenessNumber 1 X = 4`. -/
theorem finitenessNumber_one_of_one_lt_rank (h : (1 : Cardinal) < Module.rank ℝ X) :
    finitenessNumber 1 X = 4 := by
  rw [finitenessNumber_def, finitenessExponent_one_of_one_lt_rank h]
  rfl

@[simp, grind =]
theorem finitenessExponent_one_real : finitenessExponent 1 ℝ = 1 := by
  rw [finitenessExponent_eq_min_finrank, Module.finrank_self]
  omega

@[simp, grind =]
theorem finitenessNumber_one_real : finitenessNumber 1 ℝ = 2 := by
  rw [finitenessNumber_def, finitenessExponent_one_real]
  rfl

end FinitenessNumber

/-! ### 3. Extended-pseudometric Lipschitz seminorm and selections -/

section LipschitzESeminorm

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

/-- Extended-pseudometric Lipschitz seminorm
`‖f‖_{Lip(M, X)} = ⨅ {L : ℝ≥0 | 0 < L ∧ LipschitzWith L f}, (L : ℝ≥0∞)` valued in `ℝ≥0∞`. -/
noncomputable def lipschitzESeminorm (f : M → X) : ℝ≥0∞ :=
  ⨅ (L : ℝ≥0) (_ : 0 < L) (_ : LipschitzWith L f), (L : ℝ≥0∞)

/-- Definitional expansion of `Metric.lipschitzESeminorm`. -/
theorem lipschitzESeminorm_def (f : M → X) :
    lipschitzESeminorm f = ⨅ (L : ℝ≥0) (_ : 0 < L) (_ : LipschitzWith L f), (L : ℝ≥0∞) := rfl

/-- Extended-pseudometric Lipschitz seminorm of the restriction of `f : M → X` to `S : Set M`. -/
noncomputable def lipschitzESeminormOn (f : M → X) (S : Set M) : ℝ≥0∞ :=
  lipschitzESeminorm (S.domRestrict f)

/-- Definitional expansion of `Metric.lipschitzESeminormOn`. -/
theorem lipschitzESeminormOn_def (f : M → X) (S : Set M) :
    lipschitzESeminormOn f S = lipschitzESeminorm (S.domRestrict f) := rfl

/-- A map `f : M → X` is a `lam`-Lipschitz selection of a set-valued map `F : M → Set X` if
`f x ∈ F x` for all `x` and `LipschitzWith lam f`. -/
def IsLipschitzSelection (F : M → Set X) (lam : ℝ≥0) (f : M → X) : Prop :=
  (∀ x, f x ∈ F x) ∧ LipschitzWith lam f

/-- Definitional expansion of `Metric.IsLipschitzSelection`. -/
theorem isLipschitzSelection_def (F : M → Set X) (lam : ℝ≥0) (f : M → X) :
    IsLipschitzSelection F lam f = ((∀ x, f x ∈ F x) ∧ LipschitzWith lam f) := rfl

@[simp, grind =]
theorem isLipschitzSelection_iff {F : M → Set X} {lam : ℝ≥0} {f : M → X} :
    IsLipschitzSelection F lam f ↔ (∀ x, f x ∈ F x) ∧ LipschitzWith lam f := Iff.rfl

/-- `HasLipschitzSelection F lam` asserts the existence of a global `lam`-Lipschitz selection of
`F : M → Set X`. -/
def HasLipschitzSelection (F : M → Set X) (lam : ℝ≥0) : Prop :=
  ∃ f : M → X, IsLipschitzSelection F lam f

/-- Definitional expansion of `Metric.HasLipschitzSelection`. -/
theorem hasLipschitzSelection_def (F : M → Set X) (lam : ℝ≥0) :
    HasLipschitzSelection F lam = ∃ f : M → X, IsLipschitzSelection F lam f := rfl

@[simp, grind =]
theorem hasLipschitzSelection_iff {F : M → Set X} {lam : ℝ≥0} :
    HasLipschitzSelection F lam ↔ ∃ f : M → X, IsLipschitzSelection F lam f := Iff.rfl

/-- `HasFinsetLipschitzSelection F N lam` asserts that every finite subset `S : Finset M` of
cardinality at most `N` admits a `lam`-Lipschitz selection of `F|_S`. -/
def HasFinsetLipschitzSelection (F : M → Set X) (N : ℕ) (lam : ℝ≥0) : Prop :=
  ∀ S : Finset M, S.card ≤ N → ∃ f : S → X, (∀ x : S, f x ∈ F x.val) ∧ LipschitzWith lam f

/-- Definitional expansion of `Metric.HasFinsetLipschitzSelection`. -/
theorem hasFinsetLipschitzSelection_def (F : M → Set X) (N : ℕ) (lam : ℝ≥0) :
    HasFinsetLipschitzSelection F N lam =
      ∀ S : Finset M, S.card ≤ N → ∃ f : S → X, (∀ x : S, f x ∈ F x.val) ∧ LipschitzWith lam f :=
        rfl

@[simp, grind =]
theorem hasFinsetLipschitzSelection_iff {F : M → Set X} {N : ℕ} {lam : ℝ≥0} :
    HasFinsetLipschitzSelection F N lam ↔
      ∀ S : Finset M, S.card ≤ N → ∃ f : S → X, (∀ x : S, f x ∈ F x.val) ∧ LipschitzWith lam f :=
  Iff.rfl

/-- Every `L`-Lipschitz map (including `L = 0`) has `lipschitzESeminorm f ≤ L`. -/
theorem lipschitzESeminorm_le_of_lipschitzWith {f : M → X} {L : ℝ≥0} (hf : LipschitzWith L f) :
    lipschitzESeminorm f ≤ L := by
  rcases eq_or_ne L 0 with rfl | hL
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [ENNReal.coe_zero, zero_add, lipschitzESeminorm_def]
    exact iInf₂_le_of_le ε hε (iInf_le _ (hf.weaken (zero_le (a := ε))))
  · rw [lipschitzESeminorm_def]
    exact iInf₂_le_of_le L (pos_iff_ne_zero.mpr hL) (iInf_le _ hf)

/-- The positive-constant infimum defining `lipschitzESeminorm` agrees with the infimum over all
`L : ℝ≥0` satisfying `LipschitzWith L f`. -/
theorem lipschitzESeminorm_eq_iInf_lipschitzWith (f : M → X) :
    lipschitzESeminorm f = ⨅ (L : ℝ≥0) (_ : LipschitzWith L f), (L : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun L hf ↦ lipschitzESeminorm_le_of_lipschitzWith hf) ?_
  exact le_iInf₂ fun L _ ↦ le_iInf fun hf ↦ iInf₂_le L hf

/-- For every strictly positive constant `0 < L`, `lipschitzESeminorm f ≤ L` implies
`LipschitzWith L f`. -/
theorem lipschitzWith_of_lipschitzESeminorm_le {f : M → X} {L : ℝ≥0} (hL : 0 < L)
    (hf : lipschitzESeminorm f ≤ L) : LipschitzWith L f := by
  intro x y
  rcases eq_or_ne (edist x y) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (by positivity)]
    exact le_top
  rcases eq_or_ne (edist x y) 0 with hzero | hpos
  · have hlt : lipschitzESeminorm f < ((L + 1 : ℝ≥0) : ℝ≥0∞) :=
      hf.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right L zero_lt_one))
    simp only [lipschitzESeminorm_def, iInf_lt_iff] at hlt
    rcases hlt with ⟨L', -, hL'f, -⟩
    simpa [hzero] using hL'f x y
  · lift edist x y to ℝ≥0 using hfin with d hd
    have hd_pos : 0 < d := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr (hd ▸ hpos))
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    set ε : ℝ≥0 := δ / d
    have hε : 0 < ε := div_pos hδ hd_pos
    have hlt : lipschitzESeminorm f < ((L + ε : ℝ≥0) : ℝ≥0∞) :=
      hf.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right L hε))
    simp only [lipschitzESeminorm_def, iInf_lt_iff] at hlt
    rcases hlt with ⟨L', -, hL'f, hL'lt⟩
    calc
      edist (f x) (f y) ≤ (L' : ℝ≥0∞) * (d : ℝ≥0∞) := by simpa [← hd] using hL'f x y
      _ ≤ ((L + ε : ℝ≥0) : ℝ≥0∞) * (d : ℝ≥0∞) := by gcongr
      _ = (L : ℝ≥0∞) * (d : ℝ≥0∞) + (δ : ℝ≥0∞) := by
        norm_cast
        rw [add_mul, div_mul_cancel₀ δ hd_pos.ne']

/-- For every `0 < L`, `lipschitzESeminorm f ≤ L` holds if and only if `LipschitzWith L f`. -/
theorem lipschitzESeminorm_le_iff_lipschitzWith {f : M → X} {L : ℝ≥0} (hL : 0 < L) :
    lipschitzESeminorm f ≤ L ↔ LipschitzWith L f :=
  ⟨lipschitzWith_of_lipschitzESeminorm_le hL, lipschitzESeminorm_le_of_lipschitzWith⟩

/-- Characterization of `lipschitzESeminorm f < ⊤` by existence of a finite Lipschitz constant. -/
theorem lipschitzESeminorm_lt_top_iff {f : M → X} :
    lipschitzESeminorm f < ⊤ ↔ ∃ L : ℝ≥0, LipschitzWith L f := by
  constructor
  · intro hlt
    simp only [lipschitzESeminorm_def, iInf_lt_iff] at hlt
    rcases hlt with ⟨L, -, hf, -⟩
    exact ⟨L, hf⟩
  · rintro ⟨L, hf⟩
    exact (lipschitzESeminorm_le_of_lipschitzWith hf).trans_lt ENNReal.coe_lt_top

/-- Pointwise extended-distance bound `edist (f x) (f y) ≤ lipschitzESeminorm f * edist x y` for any
map with finite `lipschitzESeminorm` at finite-distance points `edist x y ≠ ⊤`. -/
theorem edist_le_lipschitzESeminorm_mul_edist {f : M → X} (hf : lipschitzESeminorm f ≠ ⊤)
    {x y : M} (hxy : edist x y ≠ ⊤) :
    edist (f x) (f y) ≤ lipschitzESeminorm f * edist x y := by
  lift lipschitzESeminorm f to ℝ≥0 using hf with K hK
  lift edist x y to ℝ≥0 using hxy with d hd
  rcases eq_or_ne d 0 with rfl | hd_ne
  · have hlip : LipschitzWith (K + 1) f :=
      lipschitzWith_of_lipschitzESeminorm_le (by positivity)
        (by rw [← hK]; exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one))
    simpa [← hd] using hlip x y
  · have hd_pos : 0 < d := pos_iff_ne_zero.mpr hd_ne
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    set ε : ℝ≥0 := δ / d
    have hε : 0 < ε := div_pos hδ hd_pos
    have hlip : LipschitzWith (K + ε) f :=
      lipschitzWith_of_lipschitzESeminorm_le (add_pos_of_nonneg_of_pos (zero_le (a := K)) hε)
        (by rw [← hK]; exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right hε.le))
    calc
      edist (f x) (f y) ≤ ((K + ε : ℝ≥0) : ℝ≥0∞) * (d : ℝ≥0∞) := by simpa [← hd] using hlip x y
      _ = (K : ℝ≥0∞) * (d : ℝ≥0∞) + (δ : ℝ≥0∞) := by
        norm_cast
        rw [add_mul, div_mul_cancel₀ δ hd_pos.ne']

/-- On a genuine `EMetricSpace` (`edist x y = 0 → x = y`), `edist (f x) (f y) ≤ lipschitzESeminorm f
* edist x y` holds unconditionally whenever `edist x y ≠ ⊤`. -/
theorem edist_le_lipschitzESeminorm_mul_edist' {N : Type*} [EMetricSpace N] (f : N → X) {x y : N}
    (hxy : edist x y ≠ ⊤) : edist (f x) (f y) ≤ lipschitzESeminorm f * edist x y := by
  rcases eq_or_ne (lipschitzESeminorm f) ⊤ with htop | hfin
  · rcases eq_or_ne (edist x y) 0 with hzero | hpos
    · rw [edist_eq_zero.mp hzero]; simp
    · rw [htop, ENNReal.top_mul hpos]; exact le_top
  · exact edist_le_lipschitzESeminorm_mul_edist hfin hxy

@[simp]
theorem lipschitzESeminorm_const (c : X) : lipschitzESeminorm (fun _ : M ↦ c) = 0 :=
  nonpos_iff_eq_zero.mp (lipschitzESeminorm_le_of_lipschitzWith (LipschitzWith.const c))

@[simp, grind =]
theorem lipschitzESeminorm_zero : lipschitzESeminorm (0 : M → X) = 0 :=
  lipschitzESeminorm_const 0

@[simp]
theorem lipschitzESeminorm_sub_const (f : M → X) (c : X) :
    lipschitzESeminorm (fun x ↦ f x - c) = lipschitzESeminorm f := by
  have hiff : ∀ L : ℝ≥0, LipschitzWith L (fun x ↦ f x - c) ↔ LipschitzWith L f := fun L ↦ by
    simp only [LipschitzWith, edist_sub_right]
  simp_rw [lipschitzESeminorm_def, hiff]

@[simp]
theorem lipschitzESeminorm_add_const (f : M → X) (c : X) :
    lipschitzESeminorm (fun x ↦ f x + c) = lipschitzESeminorm f := by
  simpa only [sub_neg_eq_add] using lipschitzESeminorm_sub_const f (-c)

@[simp]
theorem lipschitzESeminorm_neg (f : M → X) :
    lipschitzESeminorm (fun x ↦ -f x) = lipschitzESeminorm f := by
  have hiff : ∀ L : ℝ≥0, LipschitzWith L (fun x ↦ -f x) ↔ LipschitzWith L f := fun L ↦ by
    simp only [LipschitzWith, edist_neg_neg]
  simp_rw [lipschitzESeminorm_def, hiff]

/-- Subadditivity of `lipschitzESeminorm` under pointwise addition. -/
theorem lipschitzESeminorm_add_le (f g : M → X) :
    lipschitzESeminorm (f + g) ≤ lipschitzESeminorm f + lipschitzESeminorm g := by
  rcases eq_or_ne (lipschitzESeminorm f) ⊤ with hf | hf
  · simp [hf]
  rcases eq_or_ne (lipschitzESeminorm g) ⊤ with hg | hg
  · simp [hg]
  lift lipschitzESeminorm f to ℝ≥0 using hf with Kf hKf
  lift lipschitzESeminorm g to ℝ≥0 using hg with Kg hKg
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  have hf' : LipschitzWith (Kf + ε / 2) f :=
    lipschitzWith_of_lipschitzESeminorm_le (add_pos_of_nonneg_of_pos (zero_le (a := Kf)) hhalf)
      (by rw [← hKf]; exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right hhalf.le))
  have hg' : LipschitzWith (Kg + ε / 2) g :=
    lipschitzWith_of_lipschitzESeminorm_le (add_pos_of_nonneg_of_pos (zero_le (a := Kg)) hhalf)
      (by rw [← hKg]; exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right hhalf.le))
  calc
    lipschitzESeminorm (f + g)
      ≤ (((Kf + ε / 2) + (Kg + ε / 2) : ℝ≥0) : ℝ≥0∞) :=
        lipschitzESeminorm_le_of_lipschitzWith (hf'.add hg')
    _ = (Kf : ℝ≥0∞) + (Kg : ℝ≥0∞) + (ε : ℝ≥0∞) := by
      norm_cast
      calc
        (Kf + ε / 2) + (Kg + ε / 2) = Kf + Kg + (ε / 2 + ε / 2) := by abel
        _ = Kf + Kg + ε := by rw [add_halves]

/-- Subset monotonicity of `lipschitzESeminormOn`. -/
theorem lipschitzESeminormOn_mono {S₁ S₂ : Set M} (hS : S₁ ⊆ S₂) (f : M → X) :
    lipschitzESeminormOn f S₁ ≤ lipschitzESeminormOn f S₂ := by
  rw [lipschitzESeminormOn_def, lipschitzESeminormOn_def, lipschitzESeminorm_def,
    lipschitzESeminorm_def]
  refine iInf₂_mono fun L _ ↦ le_iInf fun hL ↦ iInf_le_of_le ?_ le_rfl
  exact fun x y ↦ hL ⟨x.val, hS x.property⟩ ⟨y.val, hS y.property⟩

/-- Restricting to a subset never increases `lipschitzESeminorm`. -/
theorem lipschitzESeminormOn_le (f : M → X) (S : Set M) :
    lipschitzESeminormOn f S ≤ lipschitzESeminorm f := by
  rw [lipschitzESeminormOn_def, lipschitzESeminorm_def, lipschitzESeminorm_def]
  refine iInf₂_mono fun L _ ↦ le_iInf fun hL ↦ iInf_le_of_le ?_ le_rfl
  exact fun x y ↦ hL x.val y.val

/-- Bridge between `lipschitzESeminormOn` and `LipschitzOnWith` for `0 < L`. -/
theorem lipschitzESeminormOn_le_iff_lipschitzOnWith {f : M → X} {S : Set M} {L : ℝ≥0}
    (hL : 0 < L) : lipschitzESeminormOn f S ≤ L ↔ LipschitzOnWith L f S := by
  rw [lipschitzESeminormOn_def, lipschitzESeminorm_le_iff_lipschitzWith hL,
    lipschitzOnWith_iff_restrict]

/-- Monotonicity of `IsLipschitzSelection` in the Lipschitz constant. -/
theorem IsLipschitzSelection.mono_const {F : M → Set X} {lam₁ lam₂ : ℝ≥0} {f : M → X}
    (hlam : lam₁ ≤ lam₂) (hf : IsLipschitzSelection F lam₁ f) :
    IsLipschitzSelection F lam₂ f := ⟨hf.1, hf.2.weaken hlam⟩

/-- Monotonicity of `IsLipschitzSelection` under pointwise set inclusion. -/
theorem IsLipschitzSelection.mono_set {F₁ F₂ : M → Set X} {lam : ℝ≥0} {f : M → X}
    (hF : ∀ x, F₁ x ⊆ F₂ x) (hf : IsLipschitzSelection F₁ lam f) :
    IsLipschitzSelection F₂ lam f := ⟨fun x ↦ hF x (hf.1 x), hf.2⟩

/-- Monotonicity of `HasLipschitzSelection` in the Lipschitz constant. -/
theorem HasLipschitzSelection.mono_const {F : M → Set X} {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂)
    (h : HasLipschitzSelection F lam₁) : HasLipschitzSelection F lam₂ :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono_const hlam⟩

/-- Monotonicity of `HasFinsetLipschitzSelection` in the cardinality bound `N`. -/
theorem HasFinsetLipschitzSelection.mono_card {F : M → Set X} {N₁ N₂ : ℕ} {lam : ℝ≥0}
    (hN : N₁ ≤ N₂) (h : HasFinsetLipschitzSelection F N₂ lam) :
    HasFinsetLipschitzSelection F N₁ lam := fun S hS ↦ h S (hS.trans hN)

/-- Monotonicity of `HasFinsetLipschitzSelection` in the Lipschitz constant `lam`. -/
theorem HasFinsetLipschitzSelection.mono_const {F : M → Set X} {N : ℕ} {lam₁ lam₂ : ℝ≥0}
    (hlam : lam₁ ≤ lam₂) (h : HasFinsetLipschitzSelection F N lam₁) :
    HasFinsetLipschitzSelection F N lam₂ :=
  fun S hS ↦ let ⟨f, hfF, hflip⟩ := h S hS; ⟨f, hfF, hflip.weaken hlam⟩

/-- Every global `lam`-Lipschitz selection restricts to a `lam`-Lipschitz selection on all finite
subsets of cardinality at most `N`. -/
theorem HasLipschitzSelection.hasFinsetLipschitzSelection {F : M → Set X} {lam : ℝ≥0}
    (h : HasLipschitzSelection F lam) (N : ℕ) : HasFinsetLipschitzSelection F N lam := by
  obtain ⟨f, hfF, hflip⟩ := h
  exact fun S _ ↦ ⟨fun x ↦ f x.val, fun x ↦ hfF x.val, fun x y ↦ hflip x.val y.val⟩

/-- For `0 < lam`, `IsLipschitzSelection F lam f` is equivalent to `∀ x, f x ∈ F x` together with
`lipschitzESeminorm f ≤ lam`. -/
theorem isLipschitzSelection_iff_lipschitzESeminorm_le {F : M → Set X} {lam : ℝ≥0} (hlam : 0 < lam)
    {f : M → X} :
    IsLipschitzSelection F lam f ↔ (∀ x, f x ∈ F x) ∧ lipschitzESeminorm f ≤ lam := by
  rw [isLipschitzSelection_iff, lipschitzESeminorm_le_iff_lipschitzWith hlam]

end LipschitzESeminorm

section LipschitzESeminormSMul

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Scalar multiplication bound for `lipschitzESeminorm` over `ℝ`. -/
theorem lipschitzESeminorm_smul_le (c : ℝ) (f : M → X) :
    lipschitzESeminorm (fun x ↦ c • f x) ≤ (‖c‖₊ : ℝ≥0∞) * lipschitzESeminorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  rcases eq_or_ne (lipschitzESeminorm f) ⊤ with htop | hfin
  · have hc_ne : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simp [hc]
    rw [htop, ENNReal.mul_top hc_ne]
    exact le_top
  lift lipschitzESeminorm f to ℝ≥0 using hfin with K hK
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hc_pos : 0 < ‖c‖₊ := nnNorm_pos.mpr hc
  set ε : ℝ≥0 := δ / ‖c‖₊
  have hε : 0 < ε := div_pos hδ hc_pos
  have hlip : LipschitzWith (K + ε) f :=
    lipschitzWith_of_lipschitzESeminorm_le (add_pos_of_nonneg_of_pos (zero_le (a := K)) hε)
      (by rw [← hK]; exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right hε.le))
  have hsmul : LipschitzWith (‖c‖₊ * (K + ε)) (fun x ↦ c • f x) := fun x y ↦ by
    calc
      edist (c • f x) (c • f y)
        = ENNReal.ofReal (‖c‖ * ‖f x - f y‖) := by
          rw [edist_dist, dist_eq_norm, ← smul_sub, norm_smul]
      _ = (‖c‖₊ : ℝ≥0∞) * edist (f x) (f y) := by
          rw [ENNReal.ofReal_mul (norm_nonneg c), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
            edist_dist, dist_eq_norm]
      _ ≤ (‖c‖₊ : ℝ≥0∞) * ((K + ε : ℝ≥0) * edist x y) := by gcongr; exact hlip x y
      _ = ((‖c‖₊ * (K + ε) : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; rw [mul_assoc]
  calc
    lipschitzESeminorm (fun x ↦ c • f x)
      ≤ ((‖c‖₊ * (K + ε) : ℝ≥0) : ℝ≥0∞) := lipschitzESeminorm_le_of_lipschitzWith hsmul
    _ = (‖c‖₊ : ℝ≥0∞) * (K : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      norm_cast
      rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']

/-- Exact scalar homogeneity of `lipschitzESeminorm` over `ℝ`. -/
@[simp]
theorem lipschitzESeminorm_smul (c : ℝ) (f : M → X) :
    lipschitzESeminorm (fun x ↦ c • f x) = (‖c‖₊ : ℝ≥0∞) * lipschitzESeminorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  refine le_antisymm (lipschitzESeminorm_smul_le c f) ?_
  have hinv := lipschitzESeminorm_smul_le c⁻¹ (fun x ↦ c • f x)
  have heq : (fun x ↦ c⁻¹ • (c • f x)) = f := funext fun x ↦ inv_smul_smul₀ hc (f x)
  rw [heq, nnNorm_inv] at hinv
  calc
    (‖c‖₊ : ℝ≥0∞) * lipschitzESeminorm f
      ≤ (‖c‖₊ : ℝ≥0∞) * (((‖c‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) * lipschitzESeminorm (fun x ↦ c • f x)) := by
        gcongr
    _ = ((‖c‖₊ * ‖c‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) * lipschitzESeminorm (fun x ↦ c • f x) := by
        push_cast; rw [mul_assoc]
    _ = lipschitzESeminorm (fun x ↦ c • f x) := by
        rw [mul_inv_cancel₀ (nnNorm_ne_zero_iff.mpr hc), ENNReal.coe_one, one_mul]

end LipschitzESeminormSMul

/-! ### 4. Closed-ball thickening with `ℝ≥0∞` radius and Hausdorff distance -/

section ClosedThickening

variable {X : Type*} [NormedAddCommGroup X]

/-- Closed-ball Minkowski thickening `A + closedEBall 0 r` of a set `A : Set X` by an extended
radius `r : ℝ≥0∞`. At `r = ⊤`, `closedEBall 0 ⊤ = univ`, so `closedThickening A ⊤` equals `univ`
when `A.Nonempty` and `∅` when `A = ∅`. -/
def closedThickening (A : Set X) (r : ℝ≥0∞) : Set X :=
  A + Metric.closedEBall (0 : X) r

/-- Definitional expansion of `Metric.closedThickening`. -/
theorem closedThickening_def (A : Set X) (r : ℝ≥0∞) :
    closedThickening A r = A + Metric.closedEBall (0 : X) r := rfl

/-- Pointwise membership in `closedThickening A r` via extended distance. -/
@[simp, grind =]
theorem mem_closedThickening_iff {A : Set X} {r : ℝ≥0∞} {x : X} :
    x ∈ closedThickening A r ↔ ∃ a ∈ A, edist x a ≤ r := by
  rw [closedThickening_def, Set.mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Metric.mem_closedEBall, eDist_eq_eNorm_sub, sub_zero] at hb
    exact ⟨a, ha, by simpa [eDist_eq_eNorm_sub] using hb⟩
  · rintro ⟨a, ha, hxa⟩
    refine ⟨a, ha, x - a, ?_, add_sub_cancel a x⟩
    rw [Metric.mem_closedEBall]
    simpa [eDist_eq_eNorm_sub] using hxa

@[simp, grind =]
theorem closedThickening_zero (A : Set X) : closedThickening A 0 = A := by
  rw [closedThickening_def, Metric.closedEBall_zero]
  simp

@[simp, grind =]
theorem closedThickening_empty (r : ℝ≥0∞) : closedThickening (∅ : Set X) r = ∅ := by
  rw [closedThickening_def, Set.empty_add]

@[simp, grind =]
theorem closedThickening_nonempty_iff {A : Set X} {r : ℝ≥0∞} :
    (closedThickening A r).Nonempty ↔ A.Nonempty := by
  rw [closedThickening_def, Set.add_nonempty]
  exact and_iff_left ⟨0, Metric.mem_closedEBall_self⟩

/-- At infinite radius `r = ⊤`, thickening any nonempty subset `A` yields the whole space `univ`. -/
theorem closedThickening_top_of_nonempty {A : Set X} (hA : A.Nonempty) :
    closedThickening A ⊤ = Set.univ := by
  obtain ⟨a, ha⟩ := hA
  exact Set.eq_univ_of_forall fun x ↦ mem_closedThickening_iff.mpr ⟨a, ha, le_top⟩

/-- For `0 ≤ t`, `closedThickening A (ENNReal.ofReal t)` agrees with `A + closedBall 0 t`. -/
theorem closedThickening_ofReal {A : Set X} {t : ℝ} (ht : 0 ≤ t) :
    closedThickening A (ENNReal.ofReal t) = A + Metric.closedBall (0 : X) t := by
  rw [closedThickening_def, Metric.closedEBall_ofReal ht]

/-- For `r : ℝ≥0`, `closedThickening A r` agrees with `A + closedBall 0 r`. -/
theorem closedThickening_coe {A : Set X} (r : ℝ≥0) :
    closedThickening A (r : ℝ≥0∞) = A + Metric.closedBall (0 : X) (r : ℝ) := by
  rw [closedThickening_def, Metric.closedEBall_coe]

/-- Every set `A` is contained in its closed thickening `closedThickening A r`. -/
theorem subset_closedThickening (A : Set X) (r : ℝ≥0∞) : A ⊆ closedThickening A r :=
  fun a ha ↦ mem_closedThickening_iff.mpr ⟨a, ha, by simp⟩

/-- Joint monotonicity of `closedThickening A r` in `A` and `r`. -/
@[gcongr]
theorem closedThickening_mono {A₁ A₂ : Set X} {r₁ r₂ : ℝ≥0∞} (hA : A₁ ⊆ A₂) (hr : r₁ ≤ r₂) :
    closedThickening A₁ r₁ ⊆ closedThickening A₂ r₂ :=
  Set.add_subset_add hA (Metric.closedEBall_subset_closedEBall hr)

/-- The closed thickening of any compact set `A` is closed for every radius `r : ℝ≥0∞` (including
`r = ⊤`). -/
theorem _root_.IsCompact.isClosed_closedThickening {A : Set X} (hA : IsCompact A) (r : ℝ≥0∞) :
    IsClosed (closedThickening A r) :=
  Metric.isClosed_closedEBall.add_left_of_isCompact hA

/-- Mutual closed-ball thickening inclusion bounds `Metric.hausdorffEDist A B ≤ r` for all sets
`A, B : Set X` and all `r : ℝ≥0∞`. -/
theorem hausdorffEDist_le_of_closedThickening {A B : Set X} {r : ℝ≥0∞}
    (hAB : A ⊆ closedThickening B r) (hBA : B ⊆ closedThickening A r) :
    Metric.hausdorffEDist A B ≤ r :=
  Metric.hausdorffEDist_le_of_mem_edist
    (fun _ hx ↦ mem_closedThickening_iff.mp (hAB hx))
    (fun _ hy ↦ mem_closedThickening_iff.mp (hBA hy))

/-- One-sided compact-target inclusion from a Hausdorff edistance bound. -/
theorem subset_closedThickening_of_hausdorffEDist_le {A B : Set X} {r : ℝ≥0∞}
    (hB : IsCompact B) (hBne : B.Nonempty) (h : Metric.hausdorffEDist A B ≤ r) :
    A ⊆ closedThickening B r := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hB.exists_infEDist_eq_edist hBne x
  exact mem_closedThickening_iff.mpr
    ⟨y, hy, hxy ▸ (Metric.infEDist_le_hausdorffEDist_of_mem hx).trans h⟩

/-- Exact infimal closed-thickening formula for `Metric.hausdorffEDist` over `r > 0`. -/
theorem hausdorffEDist_eq_sInf_closedThickening (A B : Set X) :
    Metric.hausdorffEDist A B =
      sInf {r : ℝ≥0∞ | 0 < r ∧ A ⊆ closedThickening B r ∧ B ⊆ closedThickening A r} := by
  refine le_antisymm (le_sInf fun r hr ↦ hausdorffEDist_le_of_closedThickening hr.2.1 hr.2.2) ?_
  rcases eq_or_ne (Metric.hausdorffEDist A B) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set r : ℝ≥0∞ := Metric.hausdorffEDist A B + ε
    have hr_pos : 0 < r := lt_of_lt_of_le (ENNReal.coe_pos.mpr hε) le_add_self
    have hlt : Metric.hausdorffEDist A B < r :=
      ENNReal.lt_add_right hfin (ENNReal.coe_ne_zero.mpr hε.ne')
    refine sInf_le ⟨hr_pos, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨y, hy, hxy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hx hlt
      exact mem_closedThickening_iff.mpr ⟨y, hy, hxy.le⟩
    · rw [Metric.hausdorffEDist_comm] at hlt
      obtain ⟨x, hx, hyx⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hy hlt
      exact mem_closedThickening_iff.mpr ⟨x, hx, hyx.le⟩

/-- For nonempty compact subsets `A, B : Set X` and any `r : ℝ≥0∞`, `Metric.hausdorffEDist A B ≤ r`
is equivalent to mutual `r`-thickening inclusion. -/
theorem hausdorffEDist_le_iff_closedThickening {A B : Set X} (hAne : A.Nonempty)
    (hA : IsCompact A) (hBne : B.Nonempty) (hB : IsCompact B) {r : ℝ≥0∞} :
    Metric.hausdorffEDist A B ≤ r ↔ A ⊆ closedThickening B r ∧ B ⊆ closedThickening A r := by
  refine ⟨fun h ↦ ⟨subset_closedThickening_of_hausdorffEDist_le hB hBne h, ?_⟩,
    fun h ↦ hausdorffEDist_le_of_closedThickening h.1 h.2⟩
  rw [Metric.hausdorffEDist_comm] at h
  exact subset_closedThickening_of_hausdorffEDist_le hA hAne h

end ClosedThickening

section ClosedThickeningNormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma closedEBall_zero_add_closedEBall_zero (r₁ r₂ : ℝ≥0∞) :
    Metric.closedEBall (0 : X) r₁ + Metric.closedEBall (0 : X) r₂ =
      Metric.closedEBall (0 : X) (r₁ + r₂) := by
  rcases eq_or_ne r₁ ⊤ with rfl | hr₁
  · simp only [Metric.closedEBall_top, top_add]
    exact Set.eq_univ_of_forall fun x ↦
      Set.mem_add.mpr ⟨x, trivial, 0, Metric.mem_closedEBall_self, add_zero x⟩
  rcases eq_or_ne r₂ ⊤ with rfl | hr₂
  · simp only [Metric.closedEBall_top, add_top]
    exact Set.eq_univ_of_forall fun x ↦
      Set.mem_add.mpr ⟨0, Metric.mem_closedEBall_self, x, trivial, zero_add x⟩
  lift r₁ to ℝ≥0 using hr₁
  lift r₂ to ℝ≥0 using hr₂
  norm_cast
  simp only [Metric.closedEBall_coe]
  rw [← smul_unitClosedBall_of_nonneg (NNReal.coe_nonneg r₁),
    ← smul_unitClosedBall_of_nonneg (NNReal.coe_nonneg r₂),
    ← (convex_closedBall (0 : X) 1).add_smul (NNReal.coe_nonneg r₁) (NNReal.coe_nonneg r₂),
    smul_unitClosedBall_of_nonneg (add_nonneg (NNReal.coe_nonneg r₁) (NNReal.coe_nonneg r₂)),
    NNReal.coe_add]

/-- Semigroup law for iterated closed thickenings in any real normed vector space (without assuming
finite-dimensionality or `ProperSpace`). -/
@[simp, grind =]
theorem closedThickening_add (A : Set X) (r₁ r₂ : ℝ≥0∞) :
    closedThickening (closedThickening A r₁) r₂ = closedThickening A (r₁ + r₂) := by
  rw [closedThickening_def, closedThickening_def, closedThickening_def, add_assoc,
    closedEBall_zero_add_closedEBall_zero]

/-- Closed-ball thickening preserves convexity over `ℝ` for every radius `r : ℝ≥0∞`. -/
theorem _root_.Convex.closedThickening {A : Set X} (hA : Convex ℝ A) (r : ℝ≥0∞) :
    Convex ℝ (closedThickening A r) := by
  rw [closedThickening_def]
  rcases eq_or_ne r ⊤ with rfl | hr
  · rw [Metric.closedEBall_top]; exact hA.add convex_univ
  · lift r to ℝ≥0 using hr
    rw [Metric.closedEBall_coe]
    exact hA.add (convex_closedBall (0 : X) r)

end ClosedThickeningNormedSpace

/-! ### 5. Cores and balanced refinements -/

section BalancedRefinementBasic

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]

/-- The `lam`-balanced refinement `𝓑_lam(F)(x) = ⋂ z : M, (F z + closedEBall 0 (lam * edist x z))`
of a set-valued map `F : M → Set X`. -/
noncomputable def balancedRefinement (lam : ℝ≥0) (F : M → Set X) (x : M) : Set X :=
  ⋂ z : M, closedThickening (F z) ((lam : ℝ≥0∞) * edist x z)

/-- Definitional expansion of `Metric.balancedRefinement`. -/
theorem balancedRefinement_def (lam : ℝ≥0) (F : M → Set X) (x : M) :
    balancedRefinement lam F x = ⋂ z : M, closedThickening (F z) ((lam : ℝ≥0∞) * edist x z) := rfl

@[simp, grind =]
theorem mem_balancedRefinement_iff {lam : ℝ≥0} {F : M → Set X} {x : M} {v : X} :
    v ∈ balancedRefinement lam F x ↔
      ∀ z : M, v ∈ closedThickening (F z) ((lam : ℝ≥0∞) * edist x z) := Set.mem_iInter

/-- Iterated balanced refinement `F^[k]` along a finite sequence of parameters `lams : List ℝ≥0`,
defined recursively from left to right starting at `F`. -/
noncomputable def iteratedBalancedRefinement (lams : List ℝ≥0) (F : M → Set X) : M → Set X :=
  lams.foldl (fun G lam ↦ balancedRefinement lam G) F

/-- Definitional expansion of `Metric.iteratedBalancedRefinement`. -/
theorem iteratedBalancedRefinement_def (lams : List ℝ≥0) (F : M → Set X) :
    iteratedBalancedRefinement lams F = lams.foldl (fun G lam ↦ balancedRefinement lam G) F := rfl

@[simp, grind =]
theorem iteratedBalancedRefinement_nil (F : M → Set X) : iteratedBalancedRefinement [] F = F := rfl

/-- Cons step for `iteratedBalancedRefinement`. -/
theorem iteratedBalancedRefinement_cons (lam : ℝ≥0) (lams : List ℝ≥0) (F : M → Set X) :
    iteratedBalancedRefinement (lam :: lams) F =
      iteratedBalancedRefinement lams (balancedRefinement lam F) := rfl

@[simp, grind =]
theorem iteratedBalancedRefinement_singleton (lam : ℝ≥0) (F : M → Set X) :
    iteratedBalancedRefinement [lam] F = balancedRefinement lam F := rfl

@[simp, grind =]
theorem iteratedBalancedRefinement_pair (lam₁ lam₂ : ℝ≥0) (F : M → Set X) :
    iteratedBalancedRefinement [lam₁, lam₂] F =
      balancedRefinement lam₂ (balancedRefinement lam₁ F) := rfl

/-- Append law for `iteratedBalancedRefinement`. -/
theorem iteratedBalancedRefinement_append (lams₁ lams₂ : List ℝ≥0) (F : M → Set X) :
    iteratedBalancedRefinement (lams₁ ++ lams₂) F =
      iteratedBalancedRefinement lams₂ (iteratedBalancedRefinement lams₁ F) := List.foldl_append

@[simp, grind =]
theorem iteratedBalancedRefinement_append_singleton (lams : List ℝ≥0) (lam : ℝ≥0) (F : M → Set X) :
    iteratedBalancedRefinement (lams ++ [lam]) F =
      balancedRefinement lam (iteratedBalancedRefinement lams F) := List.foldl_append

/-- Pointwise shrinkage `balancedRefinement lam F x ⊆ F x` (evaluating the intersection at `z = x`).
-/
theorem balancedRefinement_subset (lam : ℝ≥0) (F : M → Set X) (x : M) :
    balancedRefinement lam F x ⊆ F x :=
  fun _ hv ↦ by simpa using mem_balancedRefinement_iff.mp hv x

/-- Joint monotonicity of `balancedRefinement lam F` in `lam` and `F`. -/
theorem balancedRefinement_mono {lam₁ lam₂ : ℝ≥0} (hlam : lam₁ ≤ lam₂) {F₁ F₂ : M → Set X}
    (hF : ∀ z, F₁ z ⊆ F₂ z) (x : M) :
    balancedRefinement lam₁ F₁ x ⊆ balancedRefinement lam₂ F₂ x := by
  intro v hv
  refine mem_balancedRefinement_iff.mpr fun z ↦ ?_
  refine closedThickening_mono (hF z) ?_ (mem_balancedRefinement_iff.mp hv z)
  gcongr

/-- Iterated balanced refinements always lie inside the initial set-valued mapping `F`. -/
theorem iteratedBalancedRefinement_subset (lams : List ℝ≥0) (F : M → Set X) (x : M) :
    iteratedBalancedRefinement lams F x ⊆ F x := by
  induction lams generalizing F with
  | nil => exact Subset.rfl
  | cons lam lams ih =>
    exact (ih (balancedRefinement lam F)).trans (balancedRefinement_subset lam F x)

/-- Appending further balanced-refinement steps shrinks the set-valued mapping monotonically. -/
theorem iteratedBalancedRefinement_append_subset (lams₁ lams₂ : List ℝ≥0) (F : M → Set X)
    (x : M) :
    iteratedBalancedRefinement (lams₁ ++ lams₂) F x ⊆ iteratedBalancedRefinement lams₁ F x := by
  rw [iteratedBalancedRefinement_append]
  exact iteratedBalancedRefinement_subset lams₂ (iteratedBalancedRefinement lams₁ F) x

/-- Every `lam`-Lipschitz selection of `F` takes values in `balancedRefinement lam F`. -/
theorem IsLipschitzSelection.mem_balancedRefinement {F : M → Set X} {lam : ℝ≥0} {f : M → X}
    (hf : IsLipschitzSelection F lam f) (x : M) : f x ∈ balancedRefinement lam F x :=
  mem_balancedRefinement_iff.mpr fun z ↦ mem_closedThickening_iff.mpr ⟨f z, hf.1 z, hf.2 x z⟩

/-- Every `lam`-Lipschitz selection of `F` remains a `lam`-Lipschitz selection of
`balancedRefinement μ F` whenever `lam ≤ μ`. -/
theorem IsLipschitzSelection.balancedRefinement {F : M → Set X} {lam μ : ℝ≥0} {f : M → X}
    (hf : IsLipschitzSelection F lam f) (hμ : lam ≤ μ) :
    IsLipschitzSelection (Metric.balancedRefinement μ F) lam f :=
  ⟨fun x ↦ (hf.mono_const hμ).mem_balancedRefinement x, hf.2⟩

/-- Every `lam`-Lipschitz selection of `F` takes values in `iteratedBalancedRefinement lams F`
whenever `lam ≤ μ` for all `μ ∈ lams`. -/
theorem IsLipschitzSelection.mem_iteratedBalancedRefinement {F : M → Set X} {lam : ℝ≥0}
    {f : M → X} (hf : IsLipschitzSelection F lam f) {lams : List ℝ≥0}
    (hlams : ∀ μ ∈ lams, lam ≤ μ) (x : M) : f x ∈ iteratedBalancedRefinement lams F x := by
  induction lams generalizing F with
  | nil => exact hf.1 x
  | cons μ lams ih =>
    rw [iteratedBalancedRefinement_cons]
    exact ih (hf.balancedRefinement (hlams μ List.mem_cons_self))
      (fun ν hν ↦ hlams ν (List.mem_cons_of_mem μ hν))

/-- For a family of nonempty compact subsets `G : M → Set X`, `balancedRefinement lam G = G`
pointwise if and only if `G` is `lam`-Lipschitz with respect to `Metric.hausdorffEDist`. -/
theorem balancedRefinement_eq_self_iff_hausdorffEDist_le_of_isCompact {lam : ℝ≥0} {G : M → Set X}
    (hcomp : ∀ x, IsCompact (G x)) (hne : ∀ x, (G x).Nonempty) :
    (∀ x, balancedRefinement lam G x = G x) ↔
      ∀ x y, Metric.hausdorffEDist (G x) (G y) ≤ (lam : ℝ≥0∞) * edist x y := by
  constructor
  · intro hfix x y
    refine hausdorffEDist_le_of_closedThickening (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [← hfix x] at hv; exact mem_balancedRefinement_iff.mp hv y
    · rw [← hfix y] at hv; simpa only [edist_comm y x] using mem_balancedRefinement_iff.mp hv x
  · intro hlip x
    refine Subset.antisymm (balancedRefinement_subset lam G x) fun v hv ↦ ?_
    exact mem_balancedRefinement_iff.mpr fun z ↦
      subset_closedThickening_of_hausdorffEDist_le (hcomp z) (hne z) (hlip x z) hv

end BalancedRefinementBasic

section CoresAndRefinements

variable {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `IsGammaCore m γ F G` states that `γ > 0`, `G : M → Set X` maps into `compactConvexDimLe m X`,
`G x ⊆ F x` for all `x`, and `G` is `γ`-Lipschitz in `Metric.hausdorffEDist`. -/
def IsGammaCore (m : ℕ) (γ : ℝ≥0) (F G : M → Set X) : Prop :=
  0 < γ ∧ (∀ x, G x ∈ compactConvexDimLe m X) ∧ (∀ x, G x ⊆ F x) ∧
    ∀ x y, Metric.hausdorffEDist (G x) (G y) ≤ (γ : ℝ≥0∞) * edist x y

/-- Definitional expansion of `Metric.IsGammaCore`. -/
theorem isGammaCore_def (m : ℕ) (γ : ℝ≥0) (F G : M → Set X) :
    IsGammaCore m γ F G =
      (0 < γ ∧ (∀ x, G x ∈ compactConvexDimLe m X) ∧ (∀ x, G x ⊆ F x) ∧
        ∀ x y, Metric.hausdorffEDist (G x) (G y) ≤ (γ : ℝ≥0∞) * edist x y) := rfl

@[simp, grind =]
theorem isGammaCore_iff {m : ℕ} {γ : ℝ≥0} {F G : M → Set X} :
    IsGammaCore m γ F G ↔
      0 < γ ∧ (∀ x, G x ∈ compactConvexDimLe m X) ∧ (∀ x, G x ⊆ F x) ∧
        ∀ x y, Metric.hausdorffEDist (G x) (G y) ≤ (γ : ℝ≥0∞) * edist x y := Iff.rfl

/-- `IsCore m F G` states that `G` is a `γ`-core of `F` for some `γ > 0`. -/
def IsCore (m : ℕ) (F G : M → Set X) : Prop :=
  ∃ γ : ℝ≥0, IsGammaCore m γ F G

/-- Definitional expansion of `Metric.IsCore`. -/
theorem isCore_def (m : ℕ) (F G : M → Set X) : IsCore m F G = ∃ γ : ℝ≥0, IsGammaCore m γ F G := rfl

@[simp, grind =]
theorem isCore_iff {m : ℕ} {F G : M → Set X} : IsCore m F G ↔ ∃ γ : ℝ≥0, IsGammaCore m γ F G :=
  Iff.rfl

/-- Every `γ`-core is a core. -/
theorem IsGammaCore.isCore {m : ℕ} {γ : ℝ≥0} {F G : M → Set X} (h : IsGammaCore m γ F G) :
    IsCore m F G := ⟨γ, h⟩

/-- Monotonicity of `IsGammaCore` in the dimension bound `m`. -/
theorem IsGammaCore.mono_dim {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {γ : ℝ≥0} {F G : M → Set X}
    (h : IsGammaCore m₁ γ F G) : IsGammaCore m₂ γ F G :=
  ⟨h.1, fun x ↦ compactConvexDimLe_mono hm (h.2.1 x), h.2.2.1, h.2.2.2⟩

/-- Monotonicity of `IsGammaCore` in the Hausdorff-Lipschitz constant `γ`. -/
theorem IsGammaCore.mono_const {m : ℕ} {γ₁ γ₂ : ℝ≥0} (hγ : γ₁ ≤ γ₂) {F G : M → Set X}
    (h : IsGammaCore m γ₁ F G) : IsGammaCore m γ₂ F G :=
  ⟨h.1.trans_le hγ, h.2.1, h.2.2.1, fun x y ↦ (h.2.2.2 x y).trans (by gcongr)⟩

/-- Whenever `F` maps into `compactConvexDimLe m X` and `balancedRefinement lam F x` is nonempty,
`balancedRefinement lam F x` also belongs to `compactConvexDimLe m X`. -/
theorem balancedRefinement_mem_compactConvexDimLe {m : ℕ} (lam : ℝ≥0) {F : M → Set X}
    (hF : ∀ z, F z ∈ compactConvexDimLe m X) {x : M} (hne : (balancedRefinement lam F x).Nonempty) :
    balancedRefinement lam F x ∈ compactConvexDimLe m X := by
  have hcl : IsClosed (balancedRefinement lam F x) :=
    isClosed_iInter fun z ↦ (hF z).2.1.isClosed_closedThickening _
  have hconv : Convex ℝ (balancedRefinement lam F x) :=
    convex_iInter fun z ↦ (hF z).2.2.1.closedThickening _
  exact mem_compactConvexDimLe_of_subset (balancedRefinement_subset lam F x) hne hcl hconv (hF x)

/-- Whenever `F` maps into `compactConvexDimLe m X` and `iteratedBalancedRefinement lams F x` is
nonempty at `x`, `iteratedBalancedRefinement lams F x` belongs to `compactConvexDimLe m X`. -/
theorem iteratedBalancedRefinement_mem_compactConvexDimLe {m : ℕ} (lams : List ℝ≥0)
    {F : M → Set X} (hF : ∀ z, F z ∈ compactConvexDimLe m X) {x : M}
    (hne : (iteratedBalancedRefinement lams F x).Nonempty) :
    iteratedBalancedRefinement lams F x ∈ compactConvexDimLe m X := by
  induction lams using List.reverseRecOn generalizing x with
  | nil => exact hF x
  | append_singleton lams lam ih =>
    rw [iteratedBalancedRefinement_append_singleton] at hne ⊢
    have hprev : ∀ z, (iteratedBalancedRefinement lams F z).Nonempty := by
      obtain ⟨v, hv⟩ := hne
      exact fun z ↦ closedThickening_nonempty_iff.mp ⟨v, mem_balancedRefinement_iff.mp hv z⟩
    exact balancedRefinement_mem_compactConvexDimLe lam (fun z ↦ ih (hprev z)) hne

/-- Fixed-point characterization of `lam`-Hausdorff-Lipschitz mappings into `compactConvexDimLe m X`
via `balancedRefinement lam G = G`. -/
theorem balancedRefinement_eq_self_iff_hausdorffEDist_le {m : ℕ} {lam : ℝ≥0} {G : M → Set X}
    (hG : ∀ x, G x ∈ compactConvexDimLe m X) :
    (∀ x, balancedRefinement lam G x = G x) ↔
      ∀ x y, Metric.hausdorffEDist (G x) (G y) ≤ (lam : ℝ≥0∞) * edist x y :=
  balancedRefinement_eq_self_iff_hausdorffEDist_le_of_isCompact
    (fun x ↦ (hG x).2.1) (fun x ↦ (hG x).1)

/-- Stabilization characterization of `IsGammaCore m γ F G` by `balancedRefinement γ G x = G x`. -/
theorem isGammaCore_iff_balancedRefinement_eq_self {m : ℕ} {γ : ℝ≥0} {F G : M → Set X} :
    IsGammaCore m γ F G ↔
      0 < γ ∧ (∀ x, G x ∈ compactConvexDimLe m X) ∧ (∀ x, G x ⊆ F x) ∧
        ∀ x, balancedRefinement γ G x = G x := by
  rw [isGammaCore_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun hG ↦ and_congr_right fun _ ↦
    (balancedRefinement_eq_self_iff_hausdorffEDist_le hG).symm

/-- For `0 < γ` and `F` valued in `compactConvexDimLe m X`, the iterate
`iteratedBalancedRefinement lams F` is a `γ`-core of `F` if and only if it is pointwise nonempty
and stabilizes under one further `γ`-balanced refinement step. -/
theorem isGammaCore_iteratedBalancedRefinement_iff {m : ℕ} {γ : ℝ≥0} (hγ : 0 < γ)
    {lams : List ℝ≥0} {F : M → Set X} (hF : ∀ x, F x ∈ compactConvexDimLe m X) :
    IsGammaCore m γ F (iteratedBalancedRefinement lams F) ↔
      (∀ x, (iteratedBalancedRefinement lams F x).Nonempty) ∧
        ∀ x, iteratedBalancedRefinement (lams ++ [γ]) F x =
          iteratedBalancedRefinement lams F x := by
  rw [isGammaCore_iff_balancedRefinement_eq_self]
  simp only [iteratedBalancedRefinement_append_singleton]
  exact ⟨fun ⟨_, hmem, _, hstab⟩ ↦ ⟨fun x ↦ (hmem x).1, hstab⟩, fun ⟨hne, hstab⟩ ↦
    ⟨hγ, fun x ↦ iteratedBalancedRefinement_mem_compactConvexDimLe lams hF (hne x),
      fun x ↦ iteratedBalancedRefinement_subset lams F x, hstab⟩⟩

end CoresAndRefinements

/-! ### 6. Concrete nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` and `PiLp ∞ (Fin 2 → ℝ)` -/

section ConcreteWitnesses

/-- Every closed ball of nonnegative radius in `EuclideanSpace ℝ (Fin 2)` belongs to
`compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2))`. -/
theorem closedBall_mem_compactConvexDimLe_two_euclideanSpace
    (a : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall a r ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2)) :=
  mem_compactConvexDimLe_of_finrank_le (by simp)
    (Metric.nonempty_closedBall.mpr hr) (isCompact_closedBall a r) (convex_closedBall a r)

/-- Evaluation `finitenessNumber 1 (EuclideanSpace ℝ (Fin 2)) = 4`. -/
theorem finitenessNumber_one_euclideanSpace_fin_two :
    finitenessNumber 1 (EuclideanSpace ℝ (Fin 2)) = 4 := by
  apply finitenessNumber_one_of_one_lt_rank
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace_fin]
  norm_num

/-- Non-singleton two-dimensional moving closed-disk witness on `EuclideanSpace ℝ (Fin 2)`:
`G(t) = closedBall (t • e₀) 1` is a `1`-core of `F(t) = closedBall (t • e₀) (1 + |t|)` and a fixed
point of `balancedRefinement 1`. -/
theorem isGammaCore_movingDisk_euclideanSpace :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let F : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun t ↦ Metric.closedBall (t • e₀) (1 + |t|)
    let G : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun t ↦ Metric.closedBall (t • e₀) 1
    (∀ t, F t ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2))) ∧
      IsGammaCore 2 1 F G ∧ ∀ t, balancedRefinement 1 G t = G t := by
  intro e₀ F G
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hF : ∀ t, F t ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ closedBall_mem_compactConvexDimLe_two_euclideanSpace _ (by positivity)
  have hG : ∀ t, G t ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ closedBall_mem_compactConvexDimLe_two_euclideanSpace _ zero_le_one
  have hGF : ∀ t, G t ⊆ F t :=
    fun t ↦ Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (abs_nonneg t))
  have hsub : ∀ u v : ℝ, G u ⊆ closedThickening (G v) ((1 : ℝ≥0∞) * edist u v) := by
    intro u v x hx
    refine mem_closedThickening_iff.mpr ⟨x + (v - u) • e₀, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      have hshift : (x + (v - u) • e₀) - v • e₀ = x - u • e₀ := by rw [sub_smul]; abel
      rwa [hshift]
    · rw [one_mul, edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
      have hdiff : x - (x + (v - u) • e₀) = (u - v) • e₀ := by rw [sub_smul, sub_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, he₀, mul_one]
  have hcore : IsGammaCore 2 1 F G :=
    ⟨zero_lt_one, hG, hGF, fun s t ↦ hausdorffEDist_le_of_closedThickening (hsub s t)
      (edist_comm t s ▸ hsub t s)⟩
  exact ⟨hF, hcore, (isGammaCore_iff_balancedRefinement_eq_self.mp hcore).2.2.2⟩

/-- Evaluation `finitenessNumber 1 (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 4`. -/
theorem finitenessNumber_one_piLp_infty_fin_two :
    finitenessNumber 1 (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 4 := by
  have hfin : Module.finrank ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 2 := by
    rw [(WithLp.linearEquiv ∞ ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := .of_finrank_pos (by omega)
  apply finitenessNumber_one_of_one_lt_rank
  rw [← Module.finrank_eq_rank ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)), hfin]
  norm_num

private def ptPiLpInfty (a b : ℝ) : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ∞ (fun i : Fin 2 ↦ if i = 0 then a else b)

@[simp] private lemma ptPiLpInfty_zero (a b : ℝ) : ptPiLpInfty a b 0 = a := rfl

@[simp] private lemma ptPiLpInfty_one (a b : ℝ) : ptPiLpInfty a b 1 = b := rfl

@[simp] private lemma ofLp_ptPiLpInfty_zero (a b : ℝ) : (ptPiLpInfty a b).ofLp 0 = a := rfl

@[simp] private lemma ofLp_ptPiLpInfty_one (a b : ℝ) : (ptPiLpInfty a b).ofLp 1 = b := rfl

private def twoPointSet : Set ℝ := {0, 1}

private noncomputable def twoSegmentPiLp (x : twoPointSet) : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
  if (x : ℝ) = 0 then segment ℝ (ptPiLpInfty 0 0) (ptPiLpInfty 2 0)
  else segment ℝ (ptPiLpInfty 2 1) (ptPiLpInfty 4 1)

private noncomputable def twoSegmentCorePiLp (x : twoPointSet) : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
  if (x : ℝ) = 0 then segment ℝ (ptPiLpInfty 1 0) (ptPiLpInfty 2 0)
  else segment ℝ (ptPiLpInfty 2 1) (ptPiLpInfty 3 1)

@[simp] private lemma twoSegmentPiLp_zero :
    twoSegmentPiLp ⟨0, Or.inl rfl⟩ = segment ℝ (ptPiLpInfty 0 0) (ptPiLpInfty 2 0) := by
  simp [twoSegmentPiLp]

@[simp] private lemma twoSegmentPiLp_one :
    twoSegmentPiLp ⟨1, Or.inr rfl⟩ = segment ℝ (ptPiLpInfty 2 1) (ptPiLpInfty 4 1) := by
  simp [twoSegmentPiLp]

@[simp] private lemma twoSegmentCorePiLp_zero :
    twoSegmentCorePiLp ⟨0, Or.inl rfl⟩ = segment ℝ (ptPiLpInfty 1 0) (ptPiLpInfty 2 0) := by
  simp [twoSegmentCorePiLp]

@[simp] private lemma twoSegmentCorePiLp_one :
    twoSegmentCorePiLp ⟨1, Or.inr rfl⟩ = segment ℝ (ptPiLpInfty 2 1) (ptPiLpInfty 3 1) := by
  simp [twoSegmentCorePiLp]

private lemma mem_segment_ptPiLpInfty_horiz {a b y : ℝ} (hab : a ≤ b)
    {p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)} :
    p ∈ segment ℝ (ptPiLpInfty a y) (ptPiLpInfty b y) ↔ a ≤ p 0 ∧ p 0 ≤ b ∧ p 1 = y := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ptPiLpInfty_zero, ptPiLpInfty_one]
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨hp0a, hp0b, hp1⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i; fin_cases i <;> simp [ptPiLpInfty] <;> linarith
    · refine ⟨(p 0 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have hne : b - a ≠ 0 := by linarith
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ptPiLpInfty_zero]
        field_simp; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ptPiLpInfty_one, hp1]
        ring

private lemma edist_ptPiLpInfty_le_iff {p q : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)} {r : ℝ≥0∞}
    (hr : r = 1) : edist p q ≤ r ↔ |p 0 - q 0| ≤ 1 ∧ |p 1 - q 1| ≤ 1 := by
  subst hr
  rw [PiLp.edist_eq_iSup, iSup_le_iff, Fin.forall_fin_two]
  simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one]

private lemma twoPointSet_cases (z : twoPointSet) :
    z = ⟨0, Or.inl rfl⟩ ∨ z = ⟨1, Or.inr rfl⟩ := by
  rcases z with ⟨val, rfl | h1⟩
  · exact Or.inl rfl
  · rw [Set.mem_singleton_iff] at h1; subst h1; exact Or.inr rfl

private lemma twoSegmentCorePiLp_subset (z : twoPointSet) :
    twoSegmentCorePiLp z ⊆ twoSegmentPiLp z := by
  rcases twoPointSet_cases z with rfl | rfl <;> intro p hp
  · rw [twoSegmentCorePiLp_zero, mem_segment_ptPiLpInfty_horiz (by norm_num)] at hp
    rw [twoSegmentPiLp_zero, mem_segment_ptPiLpInfty_horiz (by norm_num)]
    exact ⟨by linarith, hp.2.1, hp.2.2⟩
  · rw [twoSegmentCorePiLp_one, mem_segment_ptPiLpInfty_horiz (by norm_num)] at hp
    rw [twoSegmentPiLp_one, mem_segment_ptPiLpInfty_horiz (by norm_num)]
    exact ⟨hp.1, by linarith, hp.2.2⟩

private lemma twoSegmentCorePiLp_zero_subset :
    twoSegmentCorePiLp ⟨0, Or.inl rfl⟩ ⊆
      closedThickening (twoSegmentCorePiLp ⟨1, Or.inr rfl⟩) 1 := by
  intro p hp
  rw [twoSegmentCorePiLp_zero, mem_segment_ptPiLpInfty_horiz (by norm_num)] at hp
  rw [mem_closedThickening_iff]
  refine ⟨ptPiLpInfty (p 0 + 1) 1, ?_, ?_⟩
  · rw [twoSegmentCorePiLp_one, mem_segment_ptPiLpInfty_horiz (by norm_num),
      ptPiLpInfty_zero, ptPiLpInfty_one]
    exact ⟨by linarith, by linarith, rfl⟩
  · rw [edist_ptPiLpInfty_le_iff rfl, hp.2.2, ptPiLpInfty_zero, ptPiLpInfty_one]
    exact ⟨by rw [abs_le]; constructor <;> linarith, by norm_num⟩

private lemma twoSegmentCorePiLp_one_subset :
    twoSegmentCorePiLp ⟨1, Or.inr rfl⟩ ⊆
      closedThickening (twoSegmentCorePiLp ⟨0, Or.inl rfl⟩) 1 := by
  intro p hp
  rw [twoSegmentCorePiLp_one, mem_segment_ptPiLpInfty_horiz (by norm_num)] at hp
  rw [mem_closedThickening_iff]
  refine ⟨ptPiLpInfty (p 0 - 1) 0, ?_, ?_⟩
  · rw [twoSegmentCorePiLp_zero, mem_segment_ptPiLpInfty_horiz (by norm_num),
      ptPiLpInfty_zero, ptPiLpInfty_one]
    exact ⟨by linarith, by linarith, rfl⟩
  · rw [edist_ptPiLpInfty_le_iff rfl, hp.2.2, ptPiLpInfty_zero, ptPiLpInfty_one]
    exact ⟨by rw [abs_le]; constructor <;> linarith, by norm_num⟩

/-- Exact evaluation of `balancedRefinement 1` on a two-point disjoint-segment family in
`PiLp ∞ (fun _ : Fin 2 ↦ ℝ)`: `[0, 2] × {0}` and `[2, 4] × {1}` strictly contract to the
non-singleton unit segments `[1, 2] × {0}` and `[2, 3] × {1}`. -/
theorem balancedRefinement_twoSegmentPiLp_eq :
    let pt (a b : ℝ) : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp ∞ (fun i : Fin 2 ↦ if i = 0 then a else b)
    let F (x : ({0, 1} : Set ℝ)) : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
      if (x : ℝ) = 0 then segment ℝ (pt 0 0) (pt 2 0) else segment ℝ (pt 2 1) (pt 4 1)
    let G (x : ({0, 1} : Set ℝ)) : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
      if (x : ℝ) = 0 then segment ℝ (pt 1 0) (pt 2 0) else segment ℝ (pt 2 1) (pt 3 1)
    (∀ x, F x ∈ compactConvexDimLe 1 (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))) ∧
      balancedRefinement 1 F ⟨0, Or.inl rfl⟩ = segment ℝ (pt 1 0) (pt 2 0) ∧
      balancedRefinement 1 F ⟨1, Or.inr rfl⟩ = segment ℝ (pt 2 1) (pt 3 1) ∧
      balancedRefinement 1 F = G := by
  intro pt F G
  change (∀ x : twoPointSet,
      twoSegmentPiLp x ∈ compactConvexDimLe 1 (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))) ∧
    balancedRefinement 1 twoSegmentPiLp ⟨0, Or.inl rfl⟩ =
      segment ℝ (ptPiLpInfty 1 0) (ptPiLpInfty 2 0) ∧
    balancedRefinement 1 twoSegmentPiLp ⟨1, Or.inr rfl⟩ =
      segment ℝ (ptPiLpInfty 2 1) (ptPiLpInfty 3 1) ∧
    balancedRefinement 1 twoSegmentPiLp = twoSegmentCorePiLp
  have hmem : ∀ x, twoSegmentPiLp x ∈ compactConvexDimLe 1 (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := by
    intro x
    rcases twoPointSet_cases x with rfl | rfl
    · rw [twoSegmentPiLp_zero]; exact segment_mem_compactConvexDimLe_one _ _
    · rw [twoSegmentPiLp_one]; exact segment_mem_compactConvexDimLe_one _ _
  have hedist01 : edist (⟨0, Or.inl rfl⟩ : twoPointSet) ⟨1, Or.inr rfl⟩ = 1 := by
    change edist (0 : ℝ) (1 : ℝ) = 1; simp [edist_dist]
  have hedist10 : edist (⟨1, Or.inr rfl⟩ : twoPointSet) ⟨0, Or.inl rfl⟩ = 1 := by
    rw [edist_comm, hedist01]
  have hbal0 : balancedRefinement 1 twoSegmentPiLp ⟨0, Or.inl rfl⟩ =
      segment ℝ (ptPiLpInfty 1 0) (ptPiLpInfty 2 0) := by
    ext p
    rw [mem_balancedRefinement_iff, ← twoSegmentCorePiLp_zero]
    constructor
    · intro hp
      have hp0 := hp ⟨0, Or.inl rfl⟩
      simp only [edist_self, mul_zero, closedThickening_zero, twoSegmentPiLp_zero] at hp0
      rw [mem_segment_ptPiLpInfty_horiz (by norm_num)] at hp0
      have hp1 := hp ⟨1, Or.inr rfl⟩
      rw [hedist01, ENNReal.coe_one, one_mul, mem_closedThickening_iff] at hp1
      rcases hp1 with ⟨q, hq, hpq⟩
      rw [twoSegmentPiLp_one, mem_segment_ptPiLpInfty_horiz (by norm_num)] at hq
      rw [edist_ptPiLpInfty_le_iff rfl] at hpq
      rw [twoSegmentCorePiLp_zero, mem_segment_ptPiLpInfty_horiz (by norm_num)]
      exact ⟨by linarith [(abs_le.mp hpq.1).1], hp0.2.1, hp0.2.2⟩
    · intro hp z
      rcases twoPointSet_cases z with rfl | rfl
      · simpa using twoSegmentCorePiLp_subset ⟨0, Or.inl rfl⟩ hp
      · rw [hedist01, ENNReal.coe_one, one_mul]
        exact closedThickening_mono (twoSegmentCorePiLp_subset _) le_rfl
          (twoSegmentCorePiLp_zero_subset hp)
  have hbal1 : balancedRefinement 1 twoSegmentPiLp ⟨1, Or.inr rfl⟩ =
      segment ℝ (ptPiLpInfty 2 1) (ptPiLpInfty 3 1) := by
    ext p
    rw [mem_balancedRefinement_iff, ← twoSegmentCorePiLp_one]
    constructor
    · intro hp
      have hp1 := hp ⟨1, Or.inr rfl⟩
      simp only [edist_self, mul_zero, closedThickening_zero, twoSegmentPiLp_one] at hp1
      rw [mem_segment_ptPiLpInfty_horiz (by norm_num)] at hp1
      have hp0 := hp ⟨0, Or.inl rfl⟩
      rw [hedist10, ENNReal.coe_one, one_mul, mem_closedThickening_iff] at hp0
      rcases hp0 with ⟨q, hq, hpq⟩
      rw [twoSegmentPiLp_zero, mem_segment_ptPiLpInfty_horiz (by norm_num)] at hq
      rw [edist_ptPiLpInfty_le_iff rfl] at hpq
      rw [twoSegmentCorePiLp_one, mem_segment_ptPiLpInfty_horiz (by norm_num)]
      exact ⟨hp1.1, by linarith [(abs_le.mp hpq.1).2], hp1.2.2⟩
    · intro hp z
      rcases twoPointSet_cases z with rfl | rfl
      · rw [hedist10, ENNReal.coe_one, one_mul]
        exact closedThickening_mono (twoSegmentCorePiLp_subset _) le_rfl
          (twoSegmentCorePiLp_one_subset hp)
      · simpa using twoSegmentCorePiLp_subset ⟨1, Or.inr rfl⟩ hp
  have hfun : balancedRefinement 1 twoSegmentPiLp = twoSegmentCorePiLp := by
    funext z; rcases twoPointSet_cases z with rfl | rfl
    · simpa using hbal0
    · simpa using hbal1
  exact ⟨hmem, hbal0, hbal1, hfun⟩

/-- The contracted segment family `balancedRefinement 1 F` on `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` is a
genuine `1`-core of `F` and stabilizes at the second balanced refinement step
(`iteratedBalancedRefinement [1, 1] F = iteratedBalancedRefinement [1] F`). -/
theorem isGammaCore_balancedRefinement_twoSegmentPiLp :
    let pt (a b : ℝ) : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp ∞ (fun i : Fin 2 ↦ if i = 0 then a else b)
    let F (x : ({0, 1} : Set ℝ)) : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
      if (x : ℝ) = 0 then segment ℝ (pt 0 0) (pt 2 0) else segment ℝ (pt 2 1) (pt 4 1)
    IsGammaCore 1 1 F (balancedRefinement 1 F) ∧
      iteratedBalancedRefinement [1, 1] F = iteratedBalancedRefinement [1] F := by
  intro pt F
  change IsGammaCore 1 1 twoSegmentPiLp (balancedRefinement 1 twoSegmentPiLp) ∧
    iteratedBalancedRefinement [1, 1] twoSegmentPiLp =
      iteratedBalancedRefinement [1] twoSegmentPiLp
  have hfun : balancedRefinement 1 twoSegmentPiLp = twoSegmentCorePiLp :=
    balancedRefinement_twoSegmentPiLp_eq.2.2.2
  have hedist01 : edist (⟨0, Or.inl rfl⟩ : twoPointSet) ⟨1, Or.inr rfl⟩ = 1 := by
    change edist (0 : ℝ) (1 : ℝ) = 1; simp [edist_dist]
  have hcore_mem : ∀ z, twoSegmentCorePiLp z ∈ compactConvexDimLe 1
      (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := by
    intro z
    rcases twoPointSet_cases z with rfl | rfl
    · rw [twoSegmentCorePiLp_zero]; exact segment_mem_compactConvexDimLe_one _ _
    · rw [twoSegmentCorePiLp_one]; exact segment_mem_compactConvexDimLe_one _ _
  have hhd01 : Metric.hausdorffEDist (twoSegmentCorePiLp ⟨0, Or.inl rfl⟩)
      (twoSegmentCorePiLp ⟨1, Or.inr rfl⟩) ≤
      (1 : ℝ≥0∞) * edist (⟨0, Or.inl rfl⟩ : twoPointSet) ⟨1, Or.inr rfl⟩ := by
    rw [hedist01, mul_one]
    exact hausdorffEDist_le_of_closedThickening twoSegmentCorePiLp_zero_subset
      twoSegmentCorePiLp_one_subset
  have hcore : IsGammaCore 1 1 twoSegmentPiLp (balancedRefinement 1 twoSegmentPiLp) := by
    refine ⟨zero_lt_one, fun z ↦ hfun ▸ hcore_mem z,
      fun z ↦ balancedRefinement_subset 1 twoSegmentPiLp z, fun u v ↦ ?_⟩
    rw [hfun]
    rcases twoPointSet_cases u with rfl | rfl <;> rcases twoPointSet_cases v with rfl | rfl
    · simp
    · exact hhd01
    · rw [Metric.hausdorffEDist_comm, edist_comm]; exact hhd01
    · simp
  have hstab : iteratedBalancedRefinement [1, 1] twoSegmentPiLp =
      iteratedBalancedRefinement [1] twoSegmentPiLp := by
    ext z p
    simp only [iteratedBalancedRefinement_pair, iteratedBalancedRefinement_singleton]
    rw [(isGammaCore_iff_balancedRefinement_eq_self.mp hcore).2.2.2 z]
  exact ⟨hcore, hstab⟩

end ConcreteWitnesses

end Metric
