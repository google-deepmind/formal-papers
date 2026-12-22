module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unit Simplices and Simplex Balls for Conditional Gradient Optimization

This module develops the convex, polyhedral, and metric geometry of unit simplices, centered
zero-sum simplices, and simplex balls in `ι → ℝ` over a finite index type `ι`, providing the
coordinate and linear-optimization foundations for simplex-ball and spectral-ball conditional
gradient (Frank–Wolfe) methods:

1. **Unit simplex and `Convexity.StdSimplex` bridge**: `PaperLib.Optimization.unitSimplex` with
   `PaperLib.Optimization.mem_unitSimplex_iff_mem_range_stdSimplex` bridging to `TauCeti`'s
   `Convexity.StdSimplex`, convexity, compactness, closedness, basis vertices, uniform barycenter,
   coordinate bounds in `[0, 1]`, and Euclidean squared-sum / `PiLp 2` norm bounds.
2. **Centered zero-sum simplex**: `PaperLib.Optimization.zeroSumSimplex` with zero-sum coordinate
   characterization, convexity, compactness, and closedness.
3. **Simplex balls (`PaperLib.Optimization.simplexBall`)**: affine-sum and coordinatewise
   lower-bound characterization `PaperLib.Optimization.mem_simplexBall_iff_of_nonneg`, center
   membership, zero-radius degeneration, radius monotonicity, convexity, compactness, closedness,
   and center–radius injectivity `PaperLib.Optimization.simplexBall_injective_of_pos` for
   `2 ≤ Fintype.card ι`.
4. **Intersections of simplex balls**: representation of `unitSimplex ι` as a simplex ball,
   closed-form intersection `unitSimplex ι ∩ simplexBall x d` via
   `PaperLib.Optimization.simplexInterCenter` and `PaperLib.Optimization.simplexInterRadius`, and
   closed-form two-ball intersection `simplexBall x₁ d₁ ∩ simplexBall x₂ d₂` via
   `PaperLib.Optimization.twoSimplexInterCenter` and
   `PaperLib.Optimization.twoSimplexInterRadius` (plus arbitrary-center intersection closure).
5. **Closed-form linear minimization and Euclidean containment**: exact vertex attainment and
   `sInf` formula for `y ↦ c ⬝ᵥ y` over `simplexBall x d`, Euclidean `PiLp 2` / `√(∑ (x i - y i)²)`
   containment into `simplexBall x d`, and `Fin 2` / `Fin 1` benchmark and sharpness witnesses.

## Main definitions

- `PaperLib.Optimization.unitSimplex`, `PaperLib.Optimization.zeroSumSimplex`,
  `PaperLib.Optimization.simplexBall`, `PaperLib.Optimization.simplexInterRadius`,
  `PaperLib.Optimization.simplexInterCenter`, `PaperLib.Optimization.twoSimplexInterRadius`,
  `PaperLib.Optimization.twoSimplexInterCenter`.

## Main results

- `PaperLib.Optimization.mem_unitSimplex_iff_mem_range_stdSimplex`,
  `PaperLib.Optimization.convex_unitSimplex`, `PaperLib.Optimization.isCompact_unitSimplex`,
  `PaperLib.Optimization.isClosed_unitSimplex`, `PaperLib.Optimization.single_mem_unitSimplex`,
  `PaperLib.Optimization.const_inv_card_mem_unitSimplex`,
  `PaperLib.Optimization.unitSimplex_nonempty`, `PaperLib.Optimization.mem_Icc_of_mem_unitSimplex`,
  `PaperLib.Optimization.sum_sq_le_one_of_mem_unitSimplex`.
- `PaperLib.Optimization.mem_zeroSumSimplex_iff_sum_eq_zero`,
  `PaperLib.Optimization.convex_zeroSumSimplex`, `PaperLib.Optimization.isCompact_zeroSumSimplex`.
- `PaperLib.Optimization.mem_simplexBall_iff_of_nonneg`,
  `PaperLib.Optimization.self_mem_simplexBall`, `PaperLib.Optimization.simplexBall_zero`,
  `PaperLib.Optimization.simplexBall_mono`, `PaperLib.Optimization.convex_simplexBall`,
  `PaperLib.Optimization.isCompact_simplexBall`, `PaperLib.Optimization.isClosed_simplexBall`,
  `PaperLib.Optimization.simplexBall_injective_of_nonneg`,
  `PaperLib.Optimization.simplexBall_injective_of_pos`.
- `PaperLib.Optimization.unitSimplex_eq_simplexBall`,
  `PaperLib.Optimization.simplexInterRadius_nonneg`,
  `PaperLib.Optimization.simplexInterRadius_pos`,
  `PaperLib.Optimization.simplexInterCenter_mem_unitSimplex`,
  `PaperLib.Optimization.unitSimplex_inter_simplexBall`,
  `PaperLib.Optimization.simplexBall_inter_simplexBall`,
  `PaperLib.Optimization.exists_simplexBall_eq_inter_of_nonempty`.
- `PaperLib.Optimization.single_vertex_mem_simplexBall`,
  `PaperLib.Optimization.isMinOn_dotProduct_simplexBall`,
  `PaperLib.Optimization.sInf_dotProduct_simplexBall`,
  `PaperLib.Optimization.mem_simplexBall_of_norm_toLp_sub_le`,
  `PaperLib.Optimization.mem_simplexBall_of_sqrt_sum_sq_sub_le`.
- `PaperLib.Optimization.exists_nontrivial_unitSimplex_inter_simplexBall_fin_two`,
  `PaperLib.Optimization.exists_simplexBall_strict_superset_euclidean_fin_two`,
  `PaperLib.Optimization.exists_norm_toLp_sub_le_notMem_simplexBall_fin_two`,
  `PaperLib.Optimization.exists_simplexBall_eq_of_card_one`.

## References

- M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Res. Logist. Quart. 3
  (1956), 95–110, `doi:10.1002/nav.3800030109`.
- J. C. Dunn and S. Harshbarger, *Conditional gradient algorithms with open loop step size rules*,
  J. Math. Anal. Appl. 62 (1978), 432–444, `doi:10.1016/0022-247x(78)90137-3`.
- A. Beck, *First-Order Methods in Optimization*, SIAM (2017), `doi:10.1137/1.9781611974997`.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  `doi:10.1017/cbo9780511804441`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  `doi:10.1515/9781400873173`.
* Houduo Qi, Haoning Wang, Liping Zhang, *Rank-Adaptive and Linearly Convergent Frank--Wolfe
  Method over Spectrahedron via Nonconvex Oracle*, arXiv:2609.08522 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Unit Simplex and Bridge to `Convexity.StdSimplex` -/

section UnitSimplex

/-- The standard unit simplex $\Delta_\iota = \{x \in \mathbb{R}^\iota : (\forall i,\, 0 \le x_i)
\wedge \sum_i x_i = 1\}$ on a finite index type `ι`. -/
def unitSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional set equality for `PaperLib.Optimization.unitSimplex`. -/
theorem unitSimplex_def (ι : Type*) [Fintype ι] :
    unitSimplex ι = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by rfl

variable {ι : Type*} [Fintype ι]

/-- Coordinate membership characterization of `PaperLib.Optimization.unitSimplex`. -/
@[grind =]
theorem mem_unitSimplex_iff {x : ι → ℝ} :
    x ∈ unitSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- Bridge identifying `PaperLib.Optimization.unitSimplex ι` with the weight vectors of
`Convexity.StdSimplex ℝ ι`. -/
theorem mem_unitSimplex_iff_mem_range_stdSimplex {x : ι → ℝ} :
    x ∈ unitSimplex ι ↔ x ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.symm

private lemma unitSimplex_eq_range_stdSimplex :
    unitSimplex ι = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) := by
  ext x
  exact mem_unitSimplex_iff_mem_range_stdSimplex

variable (ι) in
/-- The unit simplex `PaperLib.Optimization.unitSimplex ι` is convex over `ℝ`. -/
theorem convex_unitSimplex : Convex ℝ (unitSimplex ι) := by
  rw [unitSimplex_eq_range_stdSimplex]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι

variable (ι) in
/-- The unit simplex `PaperLib.Optimization.unitSimplex ι` is compact in `ι → ℝ`. -/
theorem isCompact_unitSimplex : IsCompact (unitSimplex ι) := by
  rw [unitSimplex_eq_range_stdSimplex]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

variable (ι) in
/-- The unit simplex `PaperLib.Optimization.unitSimplex ι` is closed in `ι → ℝ`. -/
theorem isClosed_unitSimplex : IsClosed (unitSimplex ι) :=
  (isCompact_unitSimplex ι).isClosed

/-- Every canonical basis vector `Pi.single i 1` belongs to
`PaperLib.Optimization.unitSimplex ι`. -/
theorem single_mem_unitSimplex [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ unitSimplex ι := by
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

/-- On a nonempty finite index type `ι`, the uniform barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹`
belongs to `PaperLib.Optimization.unitSimplex ι`. -/
theorem const_inv_card_mem_unitSimplex [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) ∈ unitSimplex ι :=
  ⟨fun _ ↦ by positivity, by simp [Fintype.card_ne_zero]⟩

variable (ι) in
/-- On a nonempty finite index type `ι`, `PaperLib.Optimization.unitSimplex ι` is nonempty. -/
theorem unitSimplex_nonempty [Nonempty ι] : (unitSimplex ι).Nonempty :=
  ⟨_, const_inv_card_mem_unitSimplex⟩

/-- Any element of `PaperLib.Optimization.unitSimplex ι` witnesses that `ι` is nonempty. -/
theorem nonempty_of_mem_unitSimplex {x : ι → ℝ} (hx : x ∈ unitSimplex ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := hx.2
  simp at hsum

variable (ι) in
/-- On an empty index type `ι`, `PaperLib.Optimization.unitSimplex ι` is empty. -/
theorem unitSimplex_eq_empty_of_isEmpty [IsEmpty ι] : unitSimplex ι = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦
    (not_nonempty_iff.mpr ‹IsEmpty ι›) (nonempty_of_mem_unitSimplex hx)

/-- Every coordinate of `x ∈ unitSimplex ι` is nonnegative. -/
theorem apply_nonneg_of_mem_unitSimplex {x : ι → ℝ} (hx : x ∈ unitSimplex ι) (i : ι) :
    0 ≤ x i :=
  hx.1 i

/-- Every coordinate of `x ∈ unitSimplex ι` is at most `1`. -/
theorem apply_le_one_of_mem_unitSimplex {x : ι → ℝ} (hx : x ∈ unitSimplex ι) (i : ι) :
    x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans_eq hx.2

/-- Every coordinate of `x ∈ unitSimplex ι` lies in the unit interval `[0, 1]`. -/
theorem mem_Icc_of_mem_unitSimplex {x : ι → ℝ} (hx : x ∈ unitSimplex ι) (i : ι) :
    x i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨apply_nonneg_of_mem_unitSimplex hx i, apply_le_one_of_mem_unitSimplex hx i⟩

/-- For every `x ∈ unitSimplex ι`, the sum of squared coordinates satisfies `∑ i, x i ^ 2 ≤ 1`. -/
theorem sum_sq_le_one_of_mem_unitSimplex {x : ι → ℝ} (hx : x ∈ unitSimplex ι) :
    ∑ i, x i ^ 2 ≤ 1 := by
  calc ∑ i, x i ^ 2
      ≤ ∑ i, x i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := mem_Icc_of_mem_unitSimplex hx i
        nlinarith [hi.1, hi.2]
    _ = 1 := hx.2

private lemma norm_toLp_two_eq_sqrt_sum_sq (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = √(∑ i, v i ^ 2) := by
  rw [PiLp.norm_eq_sum (p := 2) (by norm_num), Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

/-- Every `x ∈ unitSimplex ι` has Euclidean `ℓ₂` norm `‖WithLp.toLp 2 x‖ ≤ 1`. -/
theorem norm_toLp_le_one_of_mem_unitSimplex {x : ι → ℝ} (hx : x ∈ unitSimplex ι) :
    ‖WithLp.toLp 2 x‖ ≤ 1 := by
  rw [norm_toLp_two_eq_sqrt_sum_sq]
  exact Real.sqrt_le_one.mpr (sum_sq_le_one_of_mem_unitSimplex hx)

end UnitSimplex

/-! ### 2. Centered Zero-Sum Simplex -/

section ZeroSumSimplex

/-- The centered zero-sum simplex $\Delta_{0,\iota} = \{\lambda - |\iota|^{-1}\mathbf{1} :
\lambda \in \Delta_\iota\}$ on a finite index type `ι`. -/
def zeroSumSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {z | ∃ l ∈ unitSimplex ι, z = l - fun _ ↦ (Fintype.card ι : ℝ)⁻¹}

/-- Definitional set equality for `PaperLib.Optimization.zeroSumSimplex`. -/
theorem zeroSumSimplex_def (ι : Type*) [Fintype ι] :
    zeroSumSimplex ι = {z | ∃ l ∈ unitSimplex ι, z = l - fun _ ↦ (Fintype.card ι : ℝ)⁻¹} := by
  rfl

variable {ι : Type*} [Fintype ι]

/-- Existential membership characterization of `PaperLib.Optimization.zeroSumSimplex`. -/
@[grind =]
theorem mem_zeroSumSimplex_iff {z : ι → ℝ} :
    z ∈ zeroSumSimplex ι ↔ ∃ l ∈ unitSimplex ι, z = l - fun _ ↦ (Fintype.card ι : ℝ)⁻¹ :=
  Iff.rfl

/-- On a nonempty finite index type `ι`, `0` belongs to `PaperLib.Optimization.zeroSumSimplex ι`. -/
theorem zero_mem_zeroSumSimplex [Nonempty ι] : (0 : ι → ℝ) ∈ zeroSumSimplex ι :=
  ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, const_inv_card_mem_unitSimplex, (sub_self _).symm⟩

/-- Coordinate characterization of `PaperLib.Optimization.zeroSumSimplex ι` on a nonempty finite
type `ι`: `z ∈ zeroSumSimplex ι` iff `∑ i, z i = 0` and every coordinate satisfies
`-(Fintype.card ι : ℝ)⁻¹ ≤ z i`. -/
theorem mem_zeroSumSimplex_iff_sum_eq_zero [Nonempty ι] {z : ι → ℝ} :
    z ∈ zeroSumSimplex ι ↔ ∑ i, z i = 0 ∧ ∀ i, -(Fintype.card ι : ℝ)⁻¹ ≤ z i := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · simp [Finset.sum_sub_distrib, hl.2, Fintype.card_ne_zero]
    · simp only [Pi.sub_apply]
      linarith [hl.1 i]
  · rintro ⟨hsum, hle⟩
    refine ⟨fun i ↦ z i + (Fintype.card ι : ℝ)⁻¹, ⟨fun i ↦ by linarith [hle i], ?_⟩, ?_⟩
    · simp [Finset.sum_add_distrib, hsum, Fintype.card_ne_zero]
    · ext i; simp

variable (ι) in
/-- The centered zero-sum simplex `PaperLib.Optimization.zeroSumSimplex ι` is convex over `ℝ`. -/
theorem convex_zeroSumSimplex : Convex ℝ (zeroSumSimplex ι) := by
  rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ a b ha hb hab
  refine ⟨a • l₁ + b • l₂, convex_unitSimplex ι hl₁ hl₂ ha hb hab, funext fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hc : (a + b) * (Fintype.card ι : ℝ)⁻¹ = (Fintype.card ι : ℝ)⁻¹ := by rw [hab, one_mul]
  linarith

variable (ι) in
/-- The centered zero-sum simplex `PaperLib.Optimization.zeroSumSimplex ι` is compact in `ι → ℝ`.
-/
theorem isCompact_zeroSumSimplex : IsCompact (zeroSumSimplex ι) := by
  have heq : zeroSumSimplex ι =
      (fun l : ι → ℝ ↦ l - fun _ ↦ (Fintype.card ι : ℝ)⁻¹) '' unitSimplex ι := by
    ext z; simp [mem_zeroSumSimplex_iff, eq_comm]
  rw [heq]
  exact (isCompact_unitSimplex ι).image (by fun_prop)

variable (ι) in
/-- The centered zero-sum simplex `PaperLib.Optimization.zeroSumSimplex ι` is closed in `ι → ℝ`.
-/
theorem isClosed_zeroSumSimplex : IsClosed (zeroSumSimplex ι) :=
  (isCompact_zeroSumSimplex ι).isClosed

end ZeroSumSimplex

/-! ### 3. Simplex Balls: Coordinate Characterization, Convexity, Compactness, and Injectivity -/

section SimplexBall

/-- The simplex ball $\Delta(x, d) = \{(x - d\mathbf{1}) + (|\iota| d)\lambda :
\lambda \in \Delta_\iota\}$ centered at `x : ι → ℝ` with radius parameter `d : ℝ`. -/
def simplexBall {ι : Type*} [Fintype ι] (x : ι → ℝ) (d : ℝ) : Set (ι → ℝ) :=
  {y | ∃ l ∈ unitSimplex ι, y = (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • l}

/-- Definitional set equality for `PaperLib.Optimization.simplexBall`. -/
theorem simplexBall_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (d : ℝ) :
    simplexBall x d =
      {y | ∃ l ∈ unitSimplex ι, y = (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • l} := by
  rfl

variable {ι : Type*} [Fintype ι]

/-- Existential unit-simplex parameterization of `PaperLib.Optimization.simplexBall x d`. -/
@[simp, grind =]
theorem mem_simplexBall_iff_exists {x y : ι → ℝ} {d : ℝ} :
    y ∈ simplexBall x d ↔
      ∃ l ∈ unitSimplex ι, y = (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • l :=
  Iff.rfl

/-- Centered-simplex parameterization of `PaperLib.Optimization.simplexBall x d` on a nonempty `ι`:
`y ∈ simplexBall x d` iff `y = x + ((Fintype.card ι : ℝ) * d) • z` for some
`z ∈ zeroSumSimplex ι`. -/
theorem mem_simplexBall_iff_exists_zeroSumSimplex [Nonempty ι] {x y : ι → ℝ} {d : ℝ} :
    y ∈ simplexBall x d ↔
      ∃ z ∈ zeroSumSimplex ι, y = x + ((Fintype.card ι : ℝ) * d) • z := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l - fun _ ↦ (Fintype.card ι : ℝ)⁻¹, ⟨l, hl, rfl⟩, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hcard]
    ring
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨l, hl, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hcard]
    ring

/-- Every simplex ball `PaperLib.Optimization.simplexBall x d` is convex over `ℝ`. -/
theorem convex_simplexBall (x : ι → ℝ) (d : ℝ) : Convex ℝ (simplexBall x d) := by
  rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ a b ha hb hab
  refine ⟨a • l₁ + b • l₂, convex_unitSimplex ι hl₁ hl₂ ha hb hab, funext fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hc : (a + b) * (x i - d) = x i - d := by rw [hab, one_mul]
  calc a * (x i - d + (Fintype.card ι : ℝ) * d * l₁ i) +
        b * (x i - d + (Fintype.card ι : ℝ) * d * l₂ i)
      = (a + b) * (x i - d) + (Fintype.card ι : ℝ) * d * (a * l₁ i + b * l₂ i) := by ring
    _ = (x i - d) + (Fintype.card ι : ℝ) * d * (a * l₁ i + b * l₂ i) := by rw [hc]

/-- Every simplex ball `PaperLib.Optimization.simplexBall x d` is compact in `ι → ℝ`. -/
theorem isCompact_simplexBall (x : ι → ℝ) (d : ℝ) : IsCompact (simplexBall x d) := by
  have heq : simplexBall x d =
      (fun l : ι → ℝ ↦ (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • l) '' unitSimplex ι := by
    ext y; simp [eq_comm]
  rw [heq]
  exact (isCompact_unitSimplex ι).image (by fun_prop)

/-- Every simplex ball `PaperLib.Optimization.simplexBall x d` is closed in `ι → ℝ`. -/
theorem isClosed_simplexBall (x : ι → ℝ) (d : ℝ) : IsClosed (simplexBall x d) :=
  (isCompact_simplexBall x d).isClosed

/-- On a nonempty finite index type `ι`, the radius-zero simplex ball `simplexBall x 0` is the
singleton `{x}`. -/
theorem simplexBall_zero [Nonempty ι] (x : ι → ℝ) : simplexBall x 0 = {x} := by
  ext y
  constructor
  · rintro ⟨_, _, rfl⟩; ext i; simp
  · rintro rfl
    exact ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, const_inv_card_mem_unitSimplex, by ext i; simp⟩

/-- **Coordinate characterization of simplex balls:** on a nonempty finite index type `ι` with
`0 ≤ d`, `y ∈ simplexBall x d` if and only if `∑ i, y i = ∑ i, x i` and `∀ i, x i - d ≤ y i`. -/
theorem mem_simplexBall_iff_of_nonneg [Nonempty ι] {x y : ι → ℝ} {d : ℝ} (hd : 0 ≤ d) :
    y ∈ simplexBall x d ↔ (∑ i, y i = ∑ i, x i) ∧ ∀ i, x i - d ≤ y i := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hl.2, mul_one]
      ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hnn : 0 ≤ (Fintype.card ι : ℝ) * d * l i :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (hl.1 i)
      linarith
  · rintro ⟨hsum, hle⟩
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · have hzero : ∀ i ∈ Finset.univ, y i - x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by linarith [hle i]).mp
          (by rw [Finset.sum_sub_distrib, hsum, sub_self])
      have hyx : y = x := funext fun i ↦ sub_eq_zero.mp (hzero i (Finset.mem_univ i))
      rw [hyx, simplexBall_zero]
      exact Set.mem_singleton x
    · have hnd : 0 < (Fintype.card ι : ℝ) * d :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hd_pos
      refine ⟨fun i ↦ (y i - (x i - d)) / ((Fintype.card ι : ℝ) * d), ⟨fun i ↦ ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith [hle i]) hnd.le
      · rw [← Finset.sum_div]
        have hnum : ∑ i : ι, (y i - (x i - d)) = (Fintype.card ι : ℝ) * d := by
          have h1 : ∑ i : ι, (y i - (x i - d)) =
              ∑ i : ι, y i - ∑ i : ι, x i + ∑ _ : ι, d := by
            simp only [sub_sub_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            ring
          rw [h1, hsum, sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hnum, div_self hnd.ne']
      · ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_cancel₀ _ hnd.ne']
        ring

/-- On a nonempty finite index type `ι`, the center `x` belongs to `simplexBall x d` whenever
`0 ≤ d`. -/
theorem self_mem_simplexBall [Nonempty ι] (x : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    x ∈ simplexBall x d :=
  (mem_simplexBall_iff_of_nonneg hd).mpr ⟨rfl, fun i ↦ sub_le_self (x i) hd⟩

/-- Monotonicity of `PaperLib.Optimization.simplexBall x d` in the radius parameter `d ≥ 0`. -/
theorem simplexBall_mono (x : ι → ℝ) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    simplexBall x d₁ ⊆ simplexBall x d₂ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · intro y ⟨l, hl, _⟩
    exact False.elim ((not_nonempty_iff.mpr hEmpty) (nonempty_of_mem_unitSimplex hl))
  · intro y hy
    rw [mem_simplexBall_iff_of_nonneg (hd₁.trans hd)]
    obtain ⟨hsum, hle⟩ := (mem_simplexBall_iff_of_nonneg hd₁).mp hy
    exact ⟨hsum, fun i ↦ (sub_le_sub_left hd (x i)).trans (hle i)⟩

/-- **Center and radius injectivity of simplex balls** for nonnegative radii in dimension
`2 ≤ Fintype.card ι`: `simplexBall x₁ d₁ = simplexBall x₂ d₂ ↔ x₁ = x₂ ∧ d₁ = d₂`. -/
theorem simplexBall_injective_of_nonneg (hcard : 2 ≤ Fintype.card ι) {x₁ x₂ : ι → ℝ}
    {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    simplexBall x₁ d₁ = simplexBall x₂ d₂ ↔ x₁ = x₂ ∧ d₁ = d₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hx, hd⟩ ↦ by rw [hx, hd]⟩
  classical
  have h1lt : 1 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hx₁_in : x₁ ∈ simplexBall x₂ d₂ := heq ▸ self_mem_simplexBall x₁ hd₁
  have hsum : ∑ k, x₁ k = ∑ k, x₂ k := ((mem_simplexBall_iff_of_nonneg hd₂).mp hx₁_in).1
  have hcoord : ∀ i, x₁ i - d₁ = x₂ i - d₂ := by
    intro i
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card h1lt i
    have hy₁ : (x₁ - fun _ ↦ d₁) + ((Fintype.card ι : ℝ) * d₁) • Pi.single j (1 : ℝ) ∈
        simplexBall x₂ d₂ :=
      heq ▸ ⟨Pi.single j 1, single_mem_unitSimplex j, rfl⟩
    have hle₁ := ((mem_simplexBall_iff_of_nonneg hd₂).mp hy₁).2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hji.symm,
      smul_eq_mul, mul_zero, add_zero] at hle₁
    have hy₂ : (x₂ - fun _ ↦ d₂) + ((Fintype.card ι : ℝ) * d₂) • Pi.single j (1 : ℝ) ∈
        simplexBall x₁ d₁ :=
      heq.symm ▸ ⟨Pi.single j 1, single_mem_unitSimplex j, rfl⟩
    have hle₂ := ((mem_simplexBall_iff_of_nonneg hd₁).mp hy₂).2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hji.symm,
      smul_eq_mul, mul_zero, add_zero] at hle₂
    linarith
  have hsum_sub : ∑ i : ι, (x₁ i - d₁) = ∑ i : ι, (x₂ i - d₂) :=
    Finset.sum_congr rfl fun i _ ↦ hcoord i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_sub
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have hd_eq : d₁ = d₂ := by
    have hmul : (Fintype.card ι : ℝ) * d₁ = (Fintype.card ι : ℝ) * d₂ := by linarith
    exact mul_left_cancel₀ hcard_pos.ne' hmul
  refine ⟨funext fun i ↦ ?_, hd_eq⟩
  linarith [hcoord i]

/-- **Center and radius injectivity of simplex balls** on `(0, ∞)` when `2 ≤ Fintype.card ι`:
`simplexBall x₁ d₁ = simplexBall x₂ d₂ ↔ x₁ = x₂ ∧ d₁ = d₂`. -/
theorem simplexBall_injective_of_pos (hcard : 2 ≤ Fintype.card ι) {x₁ x₂ : ι → ℝ}
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    simplexBall x₁ d₁ = simplexBall x₂ d₂ ↔ x₁ = x₂ ∧ d₁ = d₂ :=
  simplexBall_injective_of_nonneg hcard hd₁.le hd₂.le

end SimplexBall

/-! ### 4. Unit Simplex Representation and Intersections of Simplex Balls -/

section Intersections

/-- On a nonempty finite index type `ι`, the unit simplex `unitSimplex ι` equals the simplex ball
centered at the uniform barycenter `fun _ ↦ (Fintype.card ι : ℝ)⁻¹` of radius
`(Fintype.card ι : ℝ)⁻¹`. -/
theorem unitSimplex_eq_simplexBall (ι : Type*) [Fintype ι] [Nonempty ι] :
    unitSimplex ι =
      simplexBall (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι : ℝ)⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext y
  rw [mem_simplexBall_iff_of_nonneg (by positivity), mem_unitSimplex_iff]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard, sub_self]
  exact and_comm

/-- Radius $\bar{d}(x, d) = |\iota|^{-1} \sum_i \min(d, x_i)$ of the intersection
`unitSimplex ι ∩ simplexBall x d`. -/
noncomputable def simplexInterRadius {ι : Type*} [Fintype ι] (x : ι → ℝ) (d : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, min d (x i)

/-- Definitional formula for `PaperLib.Optimization.simplexInterRadius`. -/
theorem simplexInterRadius_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (d : ℝ) :
    simplexInterRadius x d = (Fintype.card ι : ℝ)⁻¹ * ∑ i, min d (x i) := by rfl

/-- Center $\bar{x}(x, d) = \max(x, d\mathbf{1}) + (\bar{d}(x, d) - d)\mathbf{1}$ of the
intersection `unitSimplex ι ∩ simplexBall x d`. -/
noncomputable def simplexInterCenter {ι : Type*} [Fintype ι] (x : ι → ℝ) (d : ℝ) : ι → ℝ :=
  (fun i ↦ max (x i) d) + fun _ ↦ (simplexInterRadius x d - d)

/-- Definitional formula for `PaperLib.Optimization.simplexInterCenter`. -/
theorem simplexInterCenter_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (d : ℝ) :
    simplexInterCenter x d = (fun i ↦ max (x i) d) + fun _ ↦ (simplexInterRadius x d - d) := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.simplexInterCenter`. -/
@[simp, grind =]
theorem simplexInterCenter_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) (d : ℝ) (i : ι) :
    simplexInterCenter x d i = max (x i) d + (simplexInterRadius x d - d) := by rfl

variable {ι : Type*} [Fintype ι]

/-- For `x ∈ unitSimplex ι` and `0 ≤ d`, `0 ≤ simplexInterRadius x d`. -/
theorem simplexInterRadius_nonneg {x : ι → ℝ} {d : ℝ} (hx : x ∈ unitSimplex ι) (hd : 0 ≤ d) :
    0 ≤ simplexInterRadius x d := by
  rw [simplexInterRadius_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ le_min hd (hx.1 i))

/-- On a nonempty finite index type `ι`, `simplexInterRadius x d ≤ d` for every `x` and `d`. -/
theorem simplexInterRadius_le [Nonempty ι] (x : ι → ℝ) (d : ℝ) :
    simplexInterRadius x d ≤ d := by
  rw [simplexInterRadius_def]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i, min d (x i) ≤ (Fintype.card ι : ℝ) * d :=
    (Finset.sum_le_sum fun i _ ↦ min_le_left d (x i)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)).trans_eq
    (inv_mul_cancel_left₀ hcard.ne' d)

/-- For `x ∈ unitSimplex ι` and `0 < d`, `0 < simplexInterRadius x d`. -/
theorem simplexInterRadius_pos {x : ι → ℝ} {d : ℝ} (hx : x ∈ unitSimplex ι) (hd : 0 < d) :
    0 < simplexInterRadius x d := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx
  obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < x i :=
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hx.1 i) |>.mp (by linarith [hx.2])
  rw [simplexInterRadius_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (lt_of_lt_of_le (lt_min hd hi₀)
      (Finset.single_le_sum (fun i _ ↦ le_min hd.le (hx.1 i)) (Finset.mem_univ i₀)))

/-- For `x ∈ unitSimplex ι` and `0 ≤ d`, `simplexInterCenter x d ∈ unitSimplex ι`. -/
theorem simplexInterCenter_mem_unitSimplex {x : ι → ℝ} {d : ℝ}
    (hx : x ∈ unitSimplex ι) (hd : 0 ≤ d) :
    simplexInterCenter x d ∈ unitSimplex ι := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [simplexInterCenter_apply]
    linarith [le_max_right (x i) d, simplexInterRadius_nonneg hx hd]
  · have hpoint : ∀ i : ι, simplexInterCenter x d i =
        x i - min d (x i) + simplexInterRadius x d := fun i ↦ by
      have h := max_add_min (x i) d
      rw [min_comm] at h; rw [simplexInterCenter_apply]; linarith
    calc ∑ i, simplexInterCenter x d i
        = ∑ i, (x i - min d (x i) + simplexInterRadius x d) :=
          Finset.sum_congr rfl fun i _ ↦ hpoint i
      _ = ∑ i, x i - ∑ i, min d (x i) + (Fintype.card ι : ℝ) * simplexInterRadius x d := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 1 := by rw [hx.2, simplexInterRadius_def, mul_inv_cancel_left₀ hcard]; ring

/-- **Closed-form intersection of the unit simplex with a simplex ball:** for `x ∈ unitSimplex ι`
and `0 ≤ d`,
`unitSimplex ι ∩ simplexBall x d = simplexBall (simplexInterCenter x d) (simplexInterRadius x d)`.
-/
theorem unitSimplex_inter_simplexBall {x : ι → ℝ} {d : ℝ}
    (hx : x ∈ unitSimplex ι) (hd : 0 ≤ d) :
    unitSimplex ι ∩ simplexBall x d =
      simplexBall (simplexInterCenter x d) (simplexInterRadius x d) := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx
  have hbar_mem := simplexInterCenter_mem_unitSimplex hx hd
  have hbar_nn := simplexInterRadius_nonneg hx hd
  ext y
  rw [Set.mem_inter_iff, mem_unitSimplex_iff, mem_simplexBall_iff_of_nonneg hd,
    mem_simplexBall_iff_of_nonneg hbar_nn, hx.2, hbar_mem.2]
  have hlow : ∀ i, simplexInterCenter x d i - simplexInterRadius x d = max 0 (x i - d) := fun i ↦ by
    rw [simplexInterCenter_apply]
    rcases le_total d (x i) with hdx | hxd
    · rw [max_eq_left hdx, max_eq_right (sub_nonneg.mpr hdx)]; ring
    · rw [max_eq_right hxd, max_eq_left (sub_nonpos.mpr hxd)]; ring
  constructor
  · rintro ⟨⟨hy0, hysum⟩, _, hyle⟩
    exact ⟨hysum, fun i ↦ (hlow i).symm ▸ max_le (hy0 i) (hyle i)⟩
  · rintro ⟨hysum, hyle⟩
    exact ⟨⟨fun i ↦ (le_max_left 0 (x i - d)).trans (hlow i ▸ hyle i), hysum⟩, hysum,
      fun i ↦ (le_max_right 0 (x i - d)).trans (hlow i ▸ hyle i)⟩

/-- Radius $d_3 = |\iota|^{-1}(1 + \sum_i \min(d_1 - x_{1,i}, d_2 - x_{2,i}))$ of the intersection
`simplexBall x₁ d₁ ∩ simplexBall x₂ d₂` for centers `x₁, x₂ ∈ unitSimplex ι`. -/
noncomputable def twoSimplexInterRadius (x₁ : ι → ℝ) (d₁ : ℝ) (x₂ : ι → ℝ) (d₂ : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * (1 + ∑ i, min (d₁ - x₁ i) (d₂ - x₂ i))

/-- Definitional formula for `PaperLib.Optimization.twoSimplexInterRadius`. -/
theorem twoSimplexInterRadius_def (x₁ : ι → ℝ) (d₁ : ℝ) (x₂ : ι → ℝ) (d₂ : ℝ) :
    twoSimplexInterRadius x₁ d₁ x₂ d₂ =
      (Fintype.card ι : ℝ)⁻¹ * (1 + ∑ i, min (d₁ - x₁ i) (d₂ - x₂ i)) := by rfl

/-- Center $x_3 = \max(x_1 - d_1\mathbf{1}, x_2 - d_2\mathbf{1}) + d_3\mathbf{1}$ of the
intersection `simplexBall x₁ d₁ ∩ simplexBall x₂ d₂` for centers `x₁, x₂ ∈ unitSimplex ι`. -/
noncomputable def twoSimplexInterCenter (x₁ : ι → ℝ) (d₁ : ℝ) (x₂ : ι → ℝ) (d₂ : ℝ) : ι → ℝ :=
  (fun i ↦ max (x₁ i - d₁) (x₂ i - d₂)) + fun _ ↦ twoSimplexInterRadius x₁ d₁ x₂ d₂

/-- Definitional formula for `PaperLib.Optimization.twoSimplexInterCenter`. -/
theorem twoSimplexInterCenter_def (x₁ : ι → ℝ) (d₁ : ℝ) (x₂ : ι → ℝ) (d₂ : ℝ) :
    twoSimplexInterCenter x₁ d₁ x₂ d₂ =
      (fun i ↦ max (x₁ i - d₁) (x₂ i - d₂)) + fun _ ↦ twoSimplexInterRadius x₁ d₁ x₂ d₂ := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.twoSimplexInterCenter`. -/
@[simp, grind =]
theorem twoSimplexInterCenter_apply (x₁ : ι → ℝ) (d₁ : ℝ) (x₂ : ι → ℝ) (d₂ : ℝ) (i : ι) :
    twoSimplexInterCenter x₁ d₁ x₂ d₂ i =
      max (x₁ i - d₁) (x₂ i - d₂) + twoSimplexInterRadius x₁ d₁ x₂ d₂ := by rfl

/-- For `x₁, x₂ ∈ unitSimplex ι`, `twoSimplexInterRadius x₁ d₁ x₂ d₂ ≤ min d₁ d₂`. -/
theorem twoSimplexInterRadius_le_min {x₁ x₂ : ι → ℝ} {d₁ d₂ : ℝ} (hx₁ : x₁ ∈ unitSimplex ι)
    (hx₂ : x₂ ∈ unitSimplex ι) :
    twoSimplexInterRadius x₁ d₁ x₂ d₂ ≤ min d₁ d₂ := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx₁
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have haux {z : ι → ℝ} (hz : z ∈ unitSimplex ι) {d : ℝ}
      (hle : ∀ i, min (d₁ - x₁ i) (d₂ - x₂ i) ≤ d - z i) :
      (Fintype.card ι : ℝ)⁻¹ * (1 + ∑ i, min (d₁ - x₁ i) (d₂ - x₂ i)) ≤ d := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hz.2] at hs
    exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hcard.le)).trans_eq
      (inv_mul_cancel_left₀ hcard.ne' d)
  rw [twoSimplexInterRadius_def, le_min_iff]
  exact ⟨haux hx₁ fun i ↦ min_le_left _ _, haux hx₂ fun i ↦ min_le_right _ _⟩

/-- For `x₁ ∈ unitSimplex ι`, the coordinates of `twoSimplexInterCenter x₁ d₁ x₂ d₂` sum to `1`. -/
theorem sum_twoSimplexInterCenter_eq_one {x₁ x₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hx₁ : x₁ ∈ unitSimplex ι) :
    ∑ i, twoSimplexInterCenter x₁ d₁ x₂ d₂ i = 1 := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx₁
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hneg : ∀ i, max (x₁ i - d₁) (x₂ i - d₂) = -min (d₁ - x₁ i) (d₂ - x₂ i) := fun i ↦ by
    rcases le_total (x₁ i - d₁) (x₂ i - d₂) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring
  simp only [twoSimplexInterCenter_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, twoSimplexInterRadius_def, mul_inv_cancel_left₀ hcard]
  have hsum_neg : ∑ i, max (x₁ i - d₁) (x₂ i - d₂) = -∑ i, min (d₁ - x₁ i) (d₂ - x₂ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hneg i
  linarith

/-- If `x₁, x₂ ∈ unitSimplex ι`, `0 ≤ d₁`, `0 ≤ d₂`, and `(simplexBall x₁ d₁ ∩ simplexBall x₂ d₂)`
is nonempty, then `0 ≤ twoSimplexInterRadius x₁ d₁ x₂ d₂`. -/
theorem twoSimplexInterRadius_nonneg {x₁ x₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hx₁ : x₁ ∈ unitSimplex ι) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hne : (simplexBall x₁ d₁ ∩ simplexBall x₂ d₂).Nonempty) :
    0 ≤ twoSimplexInterRadius x₁ d₁ x₂ d₂ := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx₁
  obtain ⟨y, hy₁, hy₂⟩ := hne
  obtain ⟨hysum, hle₁⟩ := (mem_simplexBall_iff_of_nonneg hd₁).mp hy₁
  obtain ⟨-, hle₂⟩ := (mem_simplexBall_iff_of_nonneg hd₂).mp hy₂
  have hmin : ∀ i, -y i ≤ min (d₁ - x₁ i) (d₂ - x₂ i) := fun i ↦
    le_min (by linarith [hle₁ i]) (by linarith [hle₂ i])
  have hsum : -1 ≤ ∑ i, min (d₁ - x₁ i) (d₂ - x₂ i) := by
    calc (-1 : ℝ) = -(∑ i, y i) := by rw [hysum, hx₁.2]
      _ = ∑ i, -y i := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i, min (d₁ - x₁ i) (d₂ - x₂ i) := Finset.sum_le_sum fun i _ ↦ hmin i
  rw [twoSimplexInterRadius_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (by linarith)

/-- **Closed-form intersection of two simplex balls** centered on `unitSimplex ι`: when
`(simplexBall x₁ d₁ ∩ simplexBall x₂ d₂).Nonempty` and `0 ≤ d₁, d₂`,
`simplexBall x₁ d₁ ∩ simplexBall x₂ d₂` equals the simplex ball centered at
`twoSimplexInterCenter x₁ d₁ x₂ d₂` of radius `twoSimplexInterRadius x₁ d₁ x₂ d₂`. -/
theorem simplexBall_inter_simplexBall {x₁ x₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hx₁ : x₁ ∈ unitSimplex ι) (hx₂ : x₂ ∈ unitSimplex ι) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hne : (simplexBall x₁ d₁ ∩ simplexBall x₂ d₂).Nonempty) :
    simplexBall x₁ d₁ ∩ simplexBall x₂ d₂ =
      simplexBall (twoSimplexInterCenter x₁ d₁ x₂ d₂) (twoSimplexInterRadius x₁ d₁ x₂ d₂) := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx₁
  have hd₃ := twoSimplexInterRadius_nonneg hx₁ hd₁ hd₂ hne
  have hsum₃ : ∑ i, twoSimplexInterCenter x₁ d₁ x₂ d₂ i = 1 :=
    sum_twoSimplexInterCenter_eq_one hx₁
  ext y
  rw [Set.mem_inter_iff, mem_simplexBall_iff_of_nonneg hd₁, mem_simplexBall_iff_of_nonneg hd₂,
    mem_simplexBall_iff_of_nonneg hd₃, hx₁.2, hx₂.2, hsum₃]
  constructor
  · rintro ⟨⟨hysum, hle₁⟩, ⟨-, hle₂⟩⟩
    refine ⟨hysum, fun i ↦ ?_⟩
    rw [twoSimplexInterCenter_apply, add_sub_cancel_right]
    exact max_le (hle₁ i) (hle₂ i)
  · rintro ⟨hysum, hle⟩
    have hmax : ∀ i, max (x₁ i - d₁) (x₂ i - d₂) ≤ y i := fun i ↦ by
      simpa only [twoSimplexInterCenter_apply, add_sub_cancel_right] using hle i
    exact ⟨⟨hysum, fun i ↦ (le_max_left _ _).trans (hmax i)⟩,
      ⟨hysum, fun i ↦ (le_max_right _ _).trans (hmax i)⟩⟩

/-- For `x₁, x₂ ∈ unitSimplex ι` and `0 ≤ d₁, d₂`, the intersection
`simplexBall x₁ d₁ ∩ simplexBall x₂ d₂` is nonempty iff `0 ≤ twoSimplexInterRadius x₁ d₁ x₂ d₂`. -/
theorem nonempty_simplexBall_inter_iff {x₁ x₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hx₁ : x₁ ∈ unitSimplex ι) (hx₂ : x₂ ∈ unitSimplex ι) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    (simplexBall x₁ d₁ ∩ simplexBall x₂ d₂).Nonempty ↔
      0 ≤ twoSimplexInterRadius x₁ d₁ x₂ d₂ := by
  refine ⟨twoSimplexInterRadius_nonneg hx₁ hd₁ hd₂, fun hd₃ ↦ ?_⟩
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx₁
  refine ⟨twoSimplexInterCenter x₁ d₁ x₂ d₂, ?_⟩
  have hc := self_mem_simplexBall (twoSimplexInterCenter x₁ d₁ x₂ d₂) hd₃
  obtain ⟨-, hcle⟩ := (mem_simplexBall_iff_of_nonneg hd₃).mp hc
  have hcsum : ∑ i, twoSimplexInterCenter x₁ d₁ x₂ d₂ i = 1 :=
    sum_twoSimplexInterCenter_eq_one hx₁
  have hmax : ∀ i, max (x₁ i - d₁) (x₂ i - d₂) ≤ twoSimplexInterCenter x₁ d₁ x₂ d₂ i := fun i ↦ by
    simpa only [twoSimplexInterCenter_apply, add_sub_cancel_right] using hcle i
  exact ⟨(mem_simplexBall_iff_of_nonneg hd₁).mpr
      ⟨hcsum.trans hx₁.2.symm, fun i ↦ (le_max_left _ _).trans (hmax i)⟩,
    (mem_simplexBall_iff_of_nonneg hd₂).mpr
      ⟨hcsum.trans hx₂.2.symm, fun i ↦ (le_max_right _ _).trans (hmax i)⟩⟩

/-- **General nonempty intersection of two simplex balls** for arbitrary centers `x₁, x₂ : ι → ℝ`
on a nonempty finite index type `ι`: whenever `0 ≤ d₁, d₂` and
`(simplexBall x₁ d₁ ∩ simplexBall x₂ d₂).Nonempty`, the intersection is again a simplex ball of
radius `d₃ ∈ [0, min d₁ d₂]`. -/
theorem exists_simplexBall_eq_inter_of_nonempty [Nonempty ι] {x₁ x₂ : ι → ℝ} {d₁ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hne : (simplexBall x₁ d₁ ∩ simplexBall x₂ d₂).Nonempty) :
    ∃ (x₃ : ι → ℝ) (d₃ : ℝ), 0 ≤ d₃ ∧ d₃ ≤ min d₁ d₂ ∧
      simplexBall x₁ d₁ ∩ simplexBall x₂ d₂ = simplexBall x₃ d₃ := by
  obtain ⟨y₀, hy₀₁, hy₀₂⟩ := hne
  obtain ⟨hsum₀₁, hle₀₁⟩ := (mem_simplexBall_iff_of_nonneg hd₁).mp hy₀₁
  obtain ⟨hsum₀₂, hle₀₂⟩ := (mem_simplexBall_iff_of_nonneg hd₂).mp hy₀₂
  have hsum₁₂ : ∑ i, x₁ i = ∑ i, x₂ i := hsum₀₁.symm.trans hsum₀₂
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let l : ι → ℝ := fun i ↦ max (x₁ i - d₁) (x₂ i - d₂)
  let d₃ : ℝ := (Fintype.card ι : ℝ)⁻¹ * (∑ i, x₁ i - ∑ i, l i)
  let x₃ : ι → ℝ := fun i ↦ l i + d₃
  have hsum_l : ∑ i, l i ≤ ∑ i, x₁ i := by
    calc ∑ i, l i ≤ ∑ i, y₀ i := Finset.sum_le_sum fun i _ ↦ max_le (hle₀₁ i) (hle₀₂ i)
      _ = ∑ i, x₁ i := hsum₀₁
  have hd₃_nn : 0 ≤ d₃ :=
    mul_nonneg (inv_nonneg.mpr hcard.le) (sub_nonneg.mpr hsum_l)
  have hd₃_min : d₃ ≤ min d₁ d₂ := by
    have haux {z : ι → ℝ} (hz : ∑ i, x₁ i = ∑ i, z i) {d : ℝ} (hle : ∀ i, z i - d ≤ l i) :
        d₃ ≤ d := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hcard.le)).trans_eq
        (inv_mul_cancel_left₀ hcard.ne' d)
    exact le_min (haux rfl fun i ↦ le_max_left _ _) (haux hsum₁₂ fun i ↦ le_max_right _ _)
  have hsum₃ : ∑ i, x₃ i = ∑ i, x₁ i := by
    simp only [x₃, d₃, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel_left₀ hcard.ne']
    ring
  refine ⟨x₃, d₃, hd₃_nn, hd₃_min, ?_⟩
  ext y
  rw [Set.mem_inter_iff, mem_simplexBall_iff_of_nonneg hd₁, mem_simplexBall_iff_of_nonneg hd₂,
    mem_simplexBall_iff_of_nonneg hd₃_nn, ← hsum₁₂, hsum₃]
  constructor
  · rintro ⟨⟨hysum, h1⟩, ⟨-, h2⟩⟩
    refine ⟨hysum, fun i ↦ ?_⟩
    dsimp only [x₃]
    rw [add_sub_cancel_right]
    exact max_le (h1 i) (h2 i)
  · rintro ⟨hysum, hle⟩
    have hl : ∀ i, l i ≤ y i := fun i ↦ by
      simpa only [x₃, add_sub_cancel_right] using hle i
    exact ⟨⟨hysum, fun i ↦ (le_max_left _ _).trans (hl i)⟩,
      ⟨hysum, fun i ↦ (le_max_right _ _).trans (hl i)⟩⟩

end Intersections

/-! ### 5. Closed-Form Linear Minimization over `simplexBall x d` -/

section LinearOptimization

variable {ι : Type*} [Fintype ι]

/-- Every vertex `(x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single i 1` belongs to
`PaperLib.Optimization.simplexBall x d`. -/
theorem single_vertex_mem_simplexBall [DecidableEq ι] (x : ι → ℝ) (d : ℝ) (i : ι) :
    (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single i (1 : ℝ) ∈ simplexBall x d :=
  ⟨Pi.single i 1, single_mem_unitSimplex i, rfl⟩

/-- Centered-simplex form of the `i`-th vertex of `PaperLib.Optimization.simplexBall x d`. -/
theorem single_vertex_eq_add_centered [DecidableEq ι] (x : ι → ℝ) (d : ℝ) (i : ι) :
    (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single i (1 : ℝ) =
      x + ((Fintype.card ι : ℝ) * d) • (Pi.single i (1 : ℝ) - fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  have : Nonempty ι := ⟨i⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hcard]
  ring

/-- Exact linear objective value at the `i`-th vertex of `PaperLib.Optimization.simplexBall x d`. -/
theorem dotProduct_single_vertex_simplexBall [DecidableEq ι] (c x : ι → ℝ) (d : ℝ) (i : ι) :
    c ⬝ᵥ ((x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single i (1 : ℝ)) =
      c ⬝ᵥ (x - fun _ ↦ d) + (Fintype.card ι : ℝ) * d * c i := by
  simp [dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Lower bound for `c ⬝ᵥ y` over `y ∈ simplexBall x d` when `0 ≤ d` and `c iStar ≤ c i` for all
`i`. -/
theorem dotProduct_le_of_mem_simplexBall {c x y : ι → ℝ} {d : ℝ} {iStar : ι} (hd : 0 ≤ d)
    (hi : ∀ i, c iStar ≤ c i) (hy : y ∈ simplexBall x d) :
    c ⬝ᵥ (x - fun _ ↦ d) + (Fintype.card ι : ℝ) * d * c iStar ≤ c ⬝ᵥ y := by
  obtain ⟨l, hl, rfl⟩ := hy
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hcl : c iStar ≤ c ⬝ᵥ l := by
    calc c iStar = c iStar * ∑ i, l i := by rw [hl.2, mul_one]
      _ = ∑ i, c iStar * l i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, c i * l i := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi i) (hl.1 i)
      _ = c ⬝ᵥ l := rfl
  have hnd : 0 ≤ (Fintype.card ι : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
  linarith [mul_le_mul_of_nonneg_left hcl hnd]

/-- **Closed-form linear minimization over `simplexBall x d`:** for `0 ≤ d` and any coordinate
`iStar` minimizing `c`, `(x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single iStar 1` minimizes
`fun y ↦ c ⬝ᵥ y` over `simplexBall x d`. -/
theorem isMinOn_dotProduct_simplexBall [DecidableEq ι] {c x : ι → ℝ} {d : ℝ} {iStar : ι}
    (hd : 0 ≤ d) (hi : ∀ i, c iStar ≤ c i) :
    IsMinOn (fun y ↦ c ⬝ᵥ y) (simplexBall x d)
      ((x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single iStar (1 : ℝ)) := by
  intro y hy
  change c ⬝ᵥ ((x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single iStar (1 : ℝ)) ≤ c ⬝ᵥ y
  rw [dotProduct_single_vertex_simplexBall]
  exact dotProduct_le_of_mem_simplexBall hd hi hy

/-- **Closed-form optimal value of linear minimization over `simplexBall x d`:** for `0 ≤ d` and
`∀ i, c iStar ≤ c i`,
`sInf ((fun y ↦ c ⬝ᵥ y) '' simplexBall x d) = c ⬝ᵥ (x - fun _ ↦ d) + card ι * d * c iStar`. -/
theorem sInf_dotProduct_simplexBall {c x : ι → ℝ} {d : ℝ} {iStar : ι}
    (hd : 0 ≤ d) (hi : ∀ i, c iStar ≤ c i) :
    sInf ((fun y ↦ c ⬝ᵥ y) '' simplexBall x d) =
      c ⬝ᵥ (x - fun _ ↦ d) + (Fintype.card ι : ℝ) * d * c iStar := by
  classical
  let yStar := (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single iStar (1 : ℝ)
  have hyStar : yStar ∈ simplexBall x d := single_vertex_mem_simplexBall x d iStar
  have hbd : BddBelow ((fun y ↦ c ⬝ᵥ y) '' simplexBall x d) := by
    refine ⟨c ⬝ᵥ (x - fun _ ↦ d) + (Fintype.card ι : ℝ) * d * c iStar, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact dotProduct_le_of_mem_simplexBall hd hi hy
  refine le_antisymm ?_ ?_
  · rw [← dotProduct_single_vertex_simplexBall c x d iStar]
    exact csInf_le hbd ⟨yStar, hyStar, rfl⟩
  · refine le_csInf ⟨c ⬝ᵥ yStar, yStar, hyStar, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact dotProduct_le_of_mem_simplexBall hd hi hy

/-- Existence of a minimizer and exact minimum value for `y ↦ c ⬝ᵥ y` over `simplexBall x d` on any
nonempty finite index type `ι` (without requiring `[DecidableEq ι]`). -/
theorem exists_isMinOn_dotProduct_simplexBall [Nonempty ι] (c x : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ (iStar : ι) (yStar : ι → ℝ), (∀ i, c iStar ≤ c i) ∧ yStar ∈ simplexBall x d ∧
      IsMinOn (fun y ↦ c ⬝ᵥ y) (simplexBall x d) yStar ∧
      c ⬝ᵥ yStar = c ⬝ᵥ (x - fun _ ↦ d) + (Fintype.card ι : ℝ) * d * c iStar := by
  obtain ⟨iStar, _, hiEq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  have hi : ∀ i, c iStar ≤ c i := fun i ↦ by
    rw [← hiEq]
    exact Finset.inf'_le c (Finset.mem_univ i)
  classical
  let yStar : ι → ℝ := (x - fun _ ↦ d) + ((Fintype.card ι : ℝ) * d) • Pi.single iStar (1 : ℝ)
  have hval : c ⬝ᵥ yStar = c ⬝ᵥ (x - fun _ ↦ d) + (Fintype.card ι : ℝ) * d * c iStar :=
    dotProduct_single_vertex_simplexBall c x d iStar
  have hmin : IsMinOn (fun y ↦ c ⬝ᵥ y) (simplexBall x d) yStar := fun y hy ↦ by
    change c ⬝ᵥ yStar ≤ c ⬝ᵥ y
    rw [hval]
    exact dotProduct_le_of_mem_simplexBall hd hi hy
  exact ⟨iStar, yStar, hi, single_vertex_mem_simplexBall x d iStar, hmin, hval⟩

end LinearOptimization

/-! ### 6. Euclidean Containment for Simplex Balls -/

section EuclideanContainment

variable {ι : Type*} [Fintype ι]

/-- **Equal-sum Euclidean containment:** on a nonempty finite index type `ι`, if
`∑ i, y i = ∑ i, x i`, `0 ≤ d`, and `‖WithLp.toLp 2 (x - y)‖ ≤ d`, then `y ∈ simplexBall x d`. -/
theorem mem_simplexBall_of_sum_eq_of_norm_toLp_sub_le [Nonempty ι] {x y : ι → ℝ} {d : ℝ}
    (hsum : ∑ i, y i = ∑ i, x i) (hd : 0 ≤ d) (hnorm : ‖WithLp.toLp 2 (x - y)‖ ≤ d) :
    y ∈ simplexBall x d := by
  rw [mem_simplexBall_iff_of_nonneg hd]
  refine ⟨hsum, fun i ↦ ?_⟩
  have hcoord : ‖(WithLp.toLp 2 (x - y)).ofLp i‖ ≤ ‖WithLp.toLp 2 (x - y)‖ :=
    PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) i
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hcoord
  linarith [le_abs_self (x i - y i), hcoord.trans hnorm]

/-- **Euclidean containment on the unit simplex (`PiLp 2` form):** for `x, y ∈ unitSimplex ι` and
`0 ≤ d`, if `‖WithLp.toLp 2 (x - y)‖ ≤ d`, then `y ∈ simplexBall x d`. -/
theorem mem_simplexBall_of_norm_toLp_sub_le {x y : ι → ℝ} {d : ℝ}
    (hx : x ∈ unitSimplex ι) (hy : y ∈ unitSimplex ι) (hd : 0 ≤ d)
    (hnorm : ‖WithLp.toLp 2 (x - y)‖ ≤ d) :
    y ∈ simplexBall x d := by
  have : Nonempty ι := nonempty_of_mem_unitSimplex hx
  exact mem_simplexBall_of_sum_eq_of_norm_toLp_sub_le (hy.2.trans hx.2.symm) hd hnorm

/-- **Euclidean containment on the unit simplex (`Real.sqrt` form):** for `x, y ∈ unitSimplex ι`
and `0 ≤ d`, if `√(∑ i, (x i - y i) ^ 2) ≤ d`, then `y ∈ simplexBall x d`. -/
theorem mem_simplexBall_of_sqrt_sum_sq_sub_le {x y : ι → ℝ} {d : ℝ}
    (hx : x ∈ unitSimplex ι) (hy : y ∈ unitSimplex ι) (hd : 0 ≤ d)
    (hsqrt : √(∑ i, (x i - y i) ^ 2) ≤ d) :
    y ∈ simplexBall x d := by
  refine mem_simplexBall_of_norm_toLp_sub_le hx hy hd ?_
  simpa only [norm_toLp_two_eq_sqrt_sum_sq, Pi.sub_apply] using hsqrt

end EuclideanContainment

/-! ### 7. Benchmark and Sharpness Witnesses on `Fin 2` and `Fin 1` -/

section Witnesses

/-- **Non-trivial proper intersection witness on `Fin 2`:** for `x = Pi.single 0 1 ∈ unitSimplex
(Fin 2)` and `d = 1 / 2`, `unitSimplex (Fin 2) ∩ simplexBall x d` has positive radius `1 / 4`, is
nonempty, and is a proper subset of both `unitSimplex (Fin 2)` and `simplexBall x d`. -/
theorem exists_nontrivial_unitSimplex_inter_simplexBall_fin_two :
    ∃ (x : Fin 2 → ℝ) (d : ℝ), x ∈ unitSimplex (Fin 2) ∧ 0 < d ∧
      simplexInterRadius x d = 1 / 4 ∧
      (unitSimplex (Fin 2) ∩ simplexBall x d).Nonempty ∧
      unitSimplex (Fin 2) ∩ simplexBall x d ⊂ unitSimplex (Fin 2) ∧
      unitSimplex (Fin 2) ∩ simplexBall x d ⊂ simplexBall x d := by
  refine ⟨Pi.single 0 1, 1 / 2, single_mem_unitSimplex 0, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [simplexInterRadius_def, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  · rw [unitSimplex_inter_simplexBall (single_mem_unitSimplex 0) (by norm_num)]
    exact ⟨_, self_mem_simplexBall _ (simplexInterRadius_nonneg (single_mem_unitSimplex 0)
      (by norm_num))⟩
  · refine ⟨Set.inter_subset_left, fun hsub ↦ ?_⟩
    have hmem : Pi.single 1 (1 : ℝ) ∈ simplexBall (Pi.single (0 : Fin 2) (1 : ℝ)) (1 / 2) :=
      (hsub (single_mem_unitSimplex 1)).2
    have hle := ((mem_simplexBall_iff_of_nonneg (by norm_num)).mp hmem).2 0
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hle
    linarith
  · refine ⟨Set.inter_subset_right, fun hsub ↦ ?_⟩
    let v : Fin 2 → ℝ :=
      (Pi.single 0 (1 : ℝ) - fun _ ↦ (1 / 2 : ℝ)) + ((Fintype.card (Fin 2) : ℝ) * (1 / 2)) •
        Pi.single 0 (1 : ℝ)
    have hv_ball : v ∈ simplexBall (Pi.single (0 : Fin 2) (1 : ℝ)) (1 / 2) :=
      single_vertex_mem_simplexBall _ (1 / 2) 0
    have hv_nn := (hsub hv_ball).1.1 1
    simp only [v, Fintype.card_fin, Nat.cast_ofNat, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul] at hv_nn
    linarith

/-- **Strict containment of the Euclidean slice inside the simplex ball on `Fin 2`:** there exist
`x, y ∈ unitSimplex (Fin 2)` and `d > 0` such that `y ∈ unitSimplex (Fin 2) ∩ simplexBall x d`
while `d < ‖WithLp.toLp 2 (x - y)‖`. -/
theorem exists_simplexBall_strict_superset_euclidean_fin_two :
    ∃ (x y : Fin 2 → ℝ) (d : ℝ), x ∈ unitSimplex (Fin 2) ∧ y ∈ unitSimplex (Fin 2) ∧ 0 < d ∧
      y ∈ unitSimplex (Fin 2) ∩ simplexBall x d ∧ d < ‖WithLp.toLp 2 (x - y)‖ := by
  let x : Fin 2 → ℝ := fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹
  let y : Fin 2 → ℝ := Pi.single 0 1
  have hx : x ∈ unitSimplex (Fin 2) := const_inv_card_mem_unitSimplex
  have hy : y ∈ unitSimplex (Fin 2) := single_mem_unitSimplex 0
  refine ⟨x, y, (Fintype.card (Fin 2) : ℝ)⁻¹, hx, hy, by positivity, ?_, ?_⟩
  · refine ⟨hy, ?_⟩
    rw [← unitSimplex_eq_simplexBall (Fin 2)]
    exact hy
  · rw [norm_toLp_two_eq_sqrt_sum_sq, Fin.sum_univ_two]
    simp only [x, y, Fintype.card_fin, Nat.cast_ofNat, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num

/-- **Sharpness of equal coordinate sums in Euclidean containment on `Fin 2`:** there exist
`x ∈ unitSimplex (Fin 2)`, a nonnegative vector `y : Fin 2 → ℝ`, and `d > 0` with
`‖WithLp.toLp 2 (x - y)‖ ≤ d` and yet `y ∉ simplexBall x d`. -/
theorem exists_norm_toLp_sub_le_notMem_simplexBall_fin_two :
    ∃ (x y : Fin 2 → ℝ) (d : ℝ), x ∈ unitSimplex (Fin 2) ∧ (∀ i, 0 ≤ y i) ∧ 0 < d ∧
      ‖WithLp.toLp 2 (x - y)‖ ≤ d ∧ y ∉ simplexBall x d := by
  let x : Fin 2 → ℝ := fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
  refine ⟨x, y, 1, const_inv_card_mem_unitSimplex, fun i ↦ by fin_cases i <;> simp [y],
    by norm_num, ?_, ?_⟩
  · rw [norm_toLp_two_eq_sqrt_sum_sq, Fin.sum_univ_two]
    simp only [x, y, Fintype.card_fin, Nat.cast_ofNat, Pi.sub_apply, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0)]
    exact Real.sqrt_le_one.mpr (by norm_num)
  · intro hy_mem
    have hsum := ((mem_simplexBall_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp hy_mem).1
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    simp only [x, y, Fintype.card_fin, Nat.cast_ofNat, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0)] at hsum
    linarith

/-- **Sharpness of `2 ≤ Fintype.card ι` in `simplexBall_injective_of_pos`:** on `Fin 1`, distinct
positive radii `1 ≠ 2` define the same simplex ball. -/
theorem exists_simplexBall_eq_of_card_one :
    ∃ (x : Fin 1 → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≠ d₂ ∧
      simplexBall x d₁ = simplexBall x d₂ := by
  refine ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext y
  rw [mem_simplexBall_iff_of_nonneg (by norm_num), mem_simplexBall_iff_of_nonneg (by norm_num),
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Unique.forall_iff, Fin.default_eq_zero, Pi.zero_apply, zero_sub]
  constructor <;> (rintro ⟨hy, _⟩; exact ⟨hy, by linarith⟩)

end Witnesses

end PaperLib.Optimization
