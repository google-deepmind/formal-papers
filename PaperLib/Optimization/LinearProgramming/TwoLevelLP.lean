module

public import PaperLib.Optimization.LinearProgramming.ParametricSensitivity
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Finset.Sort
public import TauCeti.Topology.PL.Map

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

/-!
# Two-Level Lexicographic Linear Programming, Basis Containment, and Piecewise Affinity

This module develops two-level (lexicographic) linear programming duality, basis structure, and
parametric bounded-polyhedral continuity/piecewise-affinity inside `namespace LinearProgramming`:

1. **Two-level (lexicographic) standard-form LP & Combined LP**: `IsLexPrimalOptimal`,
   `IsCombinedLPFeasible`, `IsCombinedLPOptimal`, exact equivalence between two-level optimality
   and the strong-duality-constrained Combined LP
   (`exists_isCombinedLPOptimal_iff_isLexPrimalOptimal`), and weak/strong duality and
   nondegenerate-basis dual formula for the Combined LP Dual (`IsCombinedLPDualFeasible`,
   `IsCombinedLPDualOptimal`, `exists_isCombinedLPDualOptimal_of_nondegenerateBasis`).
2. **Basis containment & closedness of optimal basis intervals**: `combinedStdMatrix` and proof
   that every invertible basis of the standard-form Combined LP contains an invertible column-basis
   of the Primal LP (`exists_basis_subset_of_combinedStdMatrix_basis`), plus closedness of
   Combined-LP-optimal Primal-LP basis intervals (`isLexPrimalOptimal_basisPrimalVec_Icc_of_Ioo`).
3. **Bounded polyhedral parametric two-level piecewise-affinity and continuity**: via upstream
   Minkowski–Weyl (`TauCeti.isConvexPolyhedron_and_isBounded_iff_convexHull`), every bounded
   polyhedron is a finite convex hull, yielding convexity, piecewise-affinity
   (`TauCeti.IsPiecewiseAffineOn`), and continuity (via `TauCeti.IsPiecewiseAffineOn.continuousOn`)
   for both single-level and two-level parametric linear programs
   (`twoLevelPolyhedral_isPiecewiseAffineOn_and_continuousOn`).

## Main declarations

- `LinearProgramming.IsLexPrimalOptimal`, `LinearProgramming.IsCombinedLPFeasible`,
  `LinearProgramming.IsCombinedLPOptimal`,
  `LinearProgramming.exists_isCombinedLPFeasible_iff_isPrimalOptimal`,
  `LinearProgramming.exists_isCombinedLPOptimal_iff_isLexPrimalOptimal`.
- `LinearProgramming.IsCombinedLPDualFeasible`, `LinearProgramming.IsCombinedLPDualOptimal`,
  `LinearProgramming.combinedLP_weak_duality`,
  `LinearProgramming.exists_isCombinedLPDualOptimal_of_nondegenerateBasis`.
- `LinearProgramming.combinedStdMatrix`,
  `LinearProgramming.exists_basis_subset_of_combinedStdMatrix_basis`,
  `LinearProgramming.isLexPrimalOptimal_basisPrimalVec_Icc_of_Ioo`.
- `LinearProgramming.lowerEnvelope_isPiecewiseAffineOn_of_finset`,
  `LinearProgramming.twoLevelPolyhedral_isPiecewiseAffineOn_and_continuousOn`.

## References

* Luc Cote, Andy Sun, *On Locational Marginal Emissions in Electricity Markets: A Two-Layered
  Dispatch Mechanism and Its Fundamental Theorems*, arXiv:2603.19530 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology BigOperators

namespace LinearProgramming

/-! ### Two-level lexicographic LP, Combined LP, and Combined Dual -/

section LexDefs

variable {m n K : Type*} [Fintype n]

/-- Two-level (lexicographic) primal optimality: `x` is primal optimal for `(A, b, c)` and
minimizes the secondary linear objective `cHat ⬝ᵥ x` among all `(A, b, c)`-optimal vectors. -/
def IsLexPrimalOptimal [CommSemiring K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c cHat : n → K) (x : n → K) : Prop :=
  IsPrimalOptimal A b c x ∧ ∀ x', IsPrimalOptimal A b c x' → cHat ⬝ᵥ x ≤ cHat ⬝ᵥ x'

lemma isLexPrimalOptimal_def [CommSemiring K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c cHat : n → K) (x : n → K) :
    IsLexPrimalOptimal A b c cHat x =
      (IsPrimalOptimal A b c x ∧ ∀ x', IsPrimalOptimal A b c x' → cHat ⬝ᵥ x ≤ cHat ⬝ᵥ x') := rfl

@[simp, grind =]
lemma isLexPrimalOptimal_iff [CommSemiring K] [PartialOrder K]
    {A : Matrix m n K} {b : m → K} {c cHat : n → K} {x : n → K} :
    IsLexPrimalOptimal A b c cHat x ↔
      IsPrimalOptimal A b c x ∧ ∀ x', IsPrimalOptimal A b c x' → cHat ⬝ᵥ x ≤ cHat ⬝ᵥ x' := Iff.rfl

end LexDefs

section TwoLevelCombined

variable {m n K : Type*} [Fintype m] [Fintype n]

/-- Combined LP feasibility: `(x, p)` is primal-dual feasible for `(A, b, c)` and satisfies the
strong-duality constraint `c ⬝ᵥ x - b ⬝ᵥ p ≤ 0`. -/
def IsCombinedLPFeasible [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c : n → K) (x : n → K) (p : m → K) : Prop :=
  IsPrimalFeasible A b x ∧ IsDualFeasible A c p ∧ c ⬝ᵥ x - b ⬝ᵥ p ≤ 0

lemma isCombinedLPFeasible_def [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c : n → K) (x : n → K) (p : m → K) :
    IsCombinedLPFeasible A b c x p =
      (IsPrimalFeasible A b x ∧ IsDualFeasible A c p ∧ c ⬝ᵥ x - b ⬝ᵥ p ≤ 0) := rfl

@[simp, grind =]
lemma isCombinedLPFeasible_iff [CommRing K] [PartialOrder K]
    {A : Matrix m n K} {b : m → K} {c : n → K} {x : n → K} {p : m → K} :
    IsCombinedLPFeasible A b c x p ↔
      IsPrimalFeasible A b x ∧ IsDualFeasible A c p ∧ c ⬝ᵥ x - b ⬝ᵥ p ≤ 0 := Iff.rfl

/-- Combined LP optimality: `(x, p)` is Combined LP feasible and minimizes `cHat ⬝ᵥ x`. -/
def IsCombinedLPOptimal [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c cHat : n → K) (x : n → K) (p : m → K) : Prop :=
  IsCombinedLPFeasible A b c x p ∧
    ∀ x' p', IsCombinedLPFeasible A b c x' p' → cHat ⬝ᵥ x ≤ cHat ⬝ᵥ x'

lemma isCombinedLPOptimal_def [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c cHat : n → K) (x : n → K) (p : m → K) :
    IsCombinedLPOptimal A b c cHat x p =
      (IsCombinedLPFeasible A b c x p ∧
        ∀ x' p', IsCombinedLPFeasible A b c x' p' → cHat ⬝ᵥ x ≤ cHat ⬝ᵥ x') := rfl

@[simp, grind =]
lemma isCombinedLPOptimal_iff [CommRing K] [PartialOrder K]
    {A : Matrix m n K} {b : m → K} {c cHat : n → K} {x : n → K} {p : m → K} :
    IsCombinedLPOptimal A b c cHat x p ↔
      IsCombinedLPFeasible A b c x p ∧
        ∀ x' p', IsCombinedLPFeasible A b c x' p' → cHat ⬝ᵥ x ≤ cHat ⬝ᵥ x' := Iff.rfl

/-- Over any linearly ordered field `K`, `(x, p)` is Combined LP feasible for some `p` iff `x`
is primal optimal for `(A, b, c)`. -/
theorem exists_isCombinedLPFeasible_iff_isPrimalOptimal
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c : n → K} {x : n → K} :
    (∃ p, IsCombinedLPFeasible A b c x p) ↔ IsPrimalOptimal A b c x := by
  rw [isPrimalOptimal_iff_exists_isDualFeasible_eq]
  constructor
  · rintro ⟨p, hx, hp, hgap⟩
    have hwd : b ⬝ᵥ p ≤ c ⬝ᵥ x := weak_duality hx hp
    exact ⟨hx, p, hp, le_antisymm (sub_nonpos.mp hgap) hwd⟩
  · rintro ⟨hx, p, hp, hEq⟩
    exact ⟨p, hx, hp, sub_nonpos.mpr hEq.le⟩

/-- Over any linearly ordered field `K`, `(x, p)` is Combined LP optimal for some `p` iff `x`
is two-level (lexicographically) primal optimal for `(A, b, c, cHat)`. -/
theorem exists_isCombinedLPOptimal_iff_isLexPrimalOptimal
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c cHat : n → K} {x : n → K} :
    (∃ p, IsCombinedLPOptimal A b c cHat x p) ↔ IsLexPrimalOptimal A b c cHat x := by
  constructor
  · rintro ⟨p, hfeas, hmin⟩
    refine ⟨exists_isCombinedLPFeasible_iff_isPrimalOptimal.mp ⟨p, hfeas⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨p', hp'⟩ := exists_isCombinedLPFeasible_iff_isPrimalOptimal.mpr hx'
    exact hmin x' p' hp'
  · rintro ⟨hx, hmin⟩
    obtain ⟨p, hp⟩ := exists_isCombinedLPFeasible_iff_isPrimalOptimal.mpr hx
    exact ⟨p, hp, fun x' p' hp' ↦
      hmin x' (exists_isCombinedLPFeasible_iff_isPrimalOptimal.mp ⟨p', hp'⟩)⟩

/-- Corrected dual feasibility for the Combined LP:
`A *ᵥ piD - piO • b = 0`, `piD ≤ 0`, and `Aᵀ *ᵥ piP + piO • c ≤ cHat`. -/
def IsCombinedLPDualFeasible [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c cHat : n → K)
    (piD : n → K) (piP : m → K) (piO : K) : Prop :=
  A *ᵥ piD - piO • b = 0 ∧ (∀ j, piD j ≤ 0) ∧ (∀ j, (Aᵀ *ᵥ piP + piO • c) j ≤ cHat j)

lemma isCombinedLPDualFeasible_def [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c cHat : n → K)
    (piD : n → K) (piP : m → K) (piO : K) :
    IsCombinedLPDualFeasible A b c cHat piD piP piO =
      (A *ᵥ piD - piO • b = 0 ∧ (∀ j, piD j ≤ 0) ∧
        (∀ j, (Aᵀ *ᵥ piP + piO • c) j ≤ cHat j)) := rfl

@[simp, grind =]
lemma isCombinedLPDualFeasible_iff [CommRing K] [PartialOrder K]
    {A : Matrix m n K} {b : m → K} {c cHat : n → K}
    {piD : n → K} {piP : m → K} {piO : K} :
    IsCombinedLPDualFeasible A b c cHat piD piP piO ↔
      A *ᵥ piD - piO • b = 0 ∧ (∀ j, piD j ≤ 0) ∧
        (∀ j, (Aᵀ *ᵥ piP + piO • c) j ≤ cHat j) := Iff.rfl

/-- Combined LP dual optimality: maximizing `c ⬝ᵥ piD + b ⬝ᵥ piP` over dual feasible triples. -/
def IsCombinedLPDualOptimal [CommRing K] [PartialOrder K]
    (A : Matrix m n K) (b : m → K) (c cHat : n → K)
    (piD : n → K) (piP : m → K) (piO : K) : Prop :=
  IsCombinedLPDualFeasible A b c cHat piD piP piO ∧
    ∀ piD' piP' piO', IsCombinedLPDualFeasible A b c cHat piD' piP' piO' →
      c ⬝ᵥ piD' + b ⬝ᵥ piP' ≤ c ⬝ᵥ piD + b ⬝ᵥ piP

/-- **Weak duality for the corrected Combined LP Dual**: over any ordered commutative ring `K`,
`c ⬝ᵥ piD + b ⬝ᵥ piP ≤ cHat ⬝ᵥ x`. -/
theorem combinedLP_weak_duality [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c cHat : n → K}
    {x : n → K} {p : m → K} {piD : n → K} {piP : m → K} {piO : K}
    (hx : IsCombinedLPFeasible A b c x p)
    (hdual : IsCombinedLPDualFeasible A b c cHat piD piP piO) :
    c ⬝ᵥ piD + b ⬝ᵥ piP ≤ cHat ⬝ᵥ x := by
  have h1 : (Aᵀ *ᵥ p) ⬝ᵥ (-piD) ≤ c ⬝ᵥ (-piD) := Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hx.2.1 j) (neg_nonneg.mpr (hdual.2.1 j))
  have h1' : c ⬝ᵥ piD ≤ piO * (b ⬝ᵥ p) := by
    have hApiD : A *ᵥ piD = piO • b := sub_eq_zero.mp hdual.1
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_neg,
      dotProduct_neg, dotProduct_neg, neg_le_neg_iff, dotProduct_comm p (A *ᵥ piD), hApiD,
      smul_dotProduct, smul_eq_mul] at h1
    exact h1
  have h2 : (Aᵀ *ᵥ piP + piO • c) ⬝ᵥ x ≤ cHat ⬝ᵥ x := Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hdual.2.2 j) (hx.1.2 j)
  have h2' : b ⬝ᵥ piP + piO * (b ⬝ᵥ p) ≤ cHat ⬝ᵥ x := by
    have hgap : c ⬝ᵥ x = b ⬝ᵥ p :=
      le_antisymm (sub_nonpos.mp hx.2.2) (weak_duality hx.1 hx.2.1)
    rw [add_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hx.1.1,
      dotProduct_comm piP b, smul_dotProduct, smul_eq_mul, hgap] at h2
    exact h2
  have hle := add_le_add h1' h2'
  have hle' : (c ⬝ᵥ piD + b ⬝ᵥ piP) + piO * (b ⬝ᵥ p) ≤ cHat ⬝ᵥ x + piO * (b ⬝ᵥ p) := by
    calc (c ⬝ᵥ piD + b ⬝ᵥ piP) + piO * (b ⬝ᵥ p)
        = c ⬝ᵥ piD + (b ⬝ᵥ piP + piO * (b ⬝ᵥ p)) := add_assoc _ _ _
      _ ≤ piO * (b ⬝ᵥ p) + cHat ⬝ᵥ x := hle
      _ = cHat ⬝ᵥ x + piO * (b ⬝ᵥ p) := add_comm _ _
  exact le_of_add_le_add_right hle'

/-- **Nondegenerate-basis dual construction**:
if `B : m ↪ n` is a nondegenerate optimal basis for `(A, b, c)` over `ℝ` (with `p = (A_Bᵀ)⁻¹ *ᵥ c_B`
and `x* = basisPrimalVec B (A_B⁻¹ *ᵥ b)`), then for sufficiently negative `piO < 0`,
`(piO • x*, (A_Bᵀ)⁻¹ *ᵥ (cHat ∘ B - piO • (c ∘ B)), piO)` is dual optimal for the Combined LP
and satisfies `piP + piO • p = (A_Bᵀ)⁻¹ *ᵥ (cHat ∘ B)`. -/
theorem exists_isCombinedLPDualOptimal_of_nondegenerateBasis [DecidableEq m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c cHat : n → ℝ} {B : m ↪ n}
    (hB : IsNondegenerateOptimalBasis A 0 b c 0 B) :
    let p := ((A.submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)
    ∃ piD piP piO,
      IsCombinedLPDualOptimal A b c cHat piD piP piO ∧
        piP + piO • p = ((A.submatrix id B)ᵀ)⁻¹ *ᵥ (cHat ∘ B) := by
  classical
  dsimp only
  rw [isNondegenerateOptimalBasis_def] at hB
  simp only [zero_smul, add_zero] at hB
  rcases hB with ⟨hdet, hxpos, hslack⟩
  have hdetT : IsUnit (A.submatrix id B)ᵀ.det := by rwa [Matrix.det_transpose]
  let x : n → ℝ := basisPrimalVec B ((A.submatrix id B)⁻¹ *ᵥ b)
  let p : m → ℝ := ((A.submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)
  let qHat : m → ℝ := ((A.submatrix id B)ᵀ)⁻¹ *ᵥ (cHat ∘ B)
  have hx_mul_sub : ∀ (M : Matrix m n ℝ) (v : m → ℝ),
      M *ᵥ basisPrimalVec B v = M.submatrix id B *ᵥ v := fun M v ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j ↦ j ∈ Set.range B)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range B),
        M i j * basisPrimalVec B v j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [basisPrimalVec_apply_not_mem B _ (Finset.mem_filter.mp hj).2, mul_zero]
    rw [hz, add_zero]
    refine (Finset.sum_bij (fun i' _ ↦ B i') (fun i' _ ↦ by simp)
      (fun _ _ _ _ h ↦ B.injective h)
      (fun j hj ↦ by
        obtain ⟨i', rfl⟩ := Set.mem_range.mp (Finset.mem_filter.mp hj).2
        exact ⟨i', Finset.mem_univ i', rfl⟩)
      (fun i' _ ↦ by rw [basisPrimalVec_apply_basis])).symm
  have hx_feas : IsPrimalFeasible A b x := by
    refine ⟨?_, fun j ↦ ?_⟩
    · dsimp only [x]
      rw [hx_mul_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · by_cases hj : ∃ i, B i = j
      · obtain ⟨i, rfl⟩ := hj; dsimp only [x]; rw [basisPrimalVec_apply_basis]; exact (hxpos i).le
      · dsimp only [x]; rw [basisPrimalVec_apply_not_mem B _ (by simpa [Set.mem_range] using hj)]
  have hsubT : ∀ (u : m → ℝ) (i : m), (Aᵀ *ᵥ u) (B i) = ((A.submatrix id B)ᵀ *ᵥ u) i :=
    fun u i ↦ by simp [Matrix.mulVec, dotProduct]
  have hpB : (A.submatrix id B)ᵀ *ᵥ p = c ∘ B := by
    dsimp only [p]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have hqB : (A.submatrix id B)ᵀ *ᵥ qHat = cHat ∘ B := by
    dsimp only [qHat]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have hp_feas : IsDualFeasible A c p := fun j ↦ by
    by_cases hj : j ∈ Set.range B
    · obtain ⟨i, rfl⟩ := hj; rw [hsubT, hpB]; rfl
    · exact (hslack j hj).le
  have hgap : c ⬝ᵥ x = b ⬝ᵥ p := by
    have hcs : ∀ j, dualSlack A c p j * x j = 0 := fun j ↦ by
      by_cases hj : j ∈ Set.range B
      · obtain ⟨i, rfl⟩ := hj
        have h0 : dualSlack A c p (B i) = 0 := by rw [dualSlack_apply, hsubT, hpB]; simp
        rw [h0, zero_mul]
      · dsimp only [x]; rw [basisPrimalVec_apply_not_mem B _ hj, mul_zero]
    exact (complementary_slackness_iff hx_feas hp_feas).mpr hcs
  have hcomb_feas : IsCombinedLPFeasible A b c x p :=
    ⟨hx_feas, hp_feas, sub_nonpos.mpr hgap.le⟩
  let S : Finset ℝ := insert 1 <| Finset.univ.image fun j : n ↦
    if j ∈ Set.range B then 1
    else (((Aᵀ *ᵥ qHat) j - cHat j) / (c j - (Aᵀ *ᵥ p) j)) + 1
  let M : ℝ := max 1 (S.sup' ⟨1, Finset.mem_insert_self 1 _⟩ id)
  have hM_pos : 0 < M := by have h1 : (1 : ℝ) ≤ M := le_max_left _ _; linarith
  have hM_ge : ∀ j : n, j ∉ Set.range B →
      (Aᵀ *ᵥ qHat) j - cHat j ≤ M * (c j - (Aᵀ *ᵥ p) j) := fun j hj ↦ by
    have hpos : 0 < c j - (Aᵀ *ᵥ p) j := sub_pos.mpr (hslack j hj)
    have hmem : (((Aᵀ *ᵥ qHat) j - cHat j) / (c j - (Aᵀ *ᵥ p) j)) + 1 ∈ S :=
      Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩
    have hle_sup : (((Aᵀ *ᵥ qHat) j - cHat j) / (c j - (Aᵀ *ᵥ p) j)) + 1 ≤ M :=
      (Finset.le_sup' (f := id) hmem).trans (le_max_right 1 _)
    have hlt : ((Aᵀ *ᵥ qHat) j - cHat j) / (c j - (Aᵀ *ᵥ p) j) ≤ M := by linarith
    exact (div_le_iff₀ hpos).mp hlt
  let piO : ℝ := -M
  let piD : n → ℝ := piO • x
  let piP : m → ℝ := qHat - piO • p
  have hlink : piP + piO • p = qHat := sub_add_cancel _ _
  have hdual_feas : IsCombinedLPDualFeasible A b c cHat piD piP piO := by
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [Matrix.mulVec_smul, hx_feas.1, sub_self]
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM_pos.le) (hx_feas.2 j)
    · have hT : Aᵀ *ᵥ piP + piO • c = Aᵀ *ᵥ qHat + piO • (c - Aᵀ *ᵥ p) := by
        ext j
        simp only [piP, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hT]
      by_cases hj : j ∈ Set.range B
      · obtain ⟨i, rfl⟩ := hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hsubT, hqB, hpB,
          Function.comp_apply, sub_self, mul_zero, add_zero, le_refl]
      · have hle := hM_ge j hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, piO]
        linarith
  have hobj_eq : c ⬝ᵥ piD + b ⬝ᵥ piP = cHat ⬝ᵥ x := by
    have hbq : b ⬝ᵥ qHat = cHat ⬝ᵥ x := by
      have hcs : b ⬝ᵥ qHat = (A *ᵥ x) ⬝ᵥ qHat := by rw [hx_feas.1]
      rw [hcs, dotProduct_comm (A *ᵥ x) qHat, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ Set.range B
      · obtain ⟨i, rfl⟩ := hj
        rw [hsubT, hqB]; simp [mul_comm]
      · dsimp only [x]; rw [basisPrimalVec_apply_not_mem B _ hj, mul_zero, zero_mul]
    rw [show piD = piO • x from rfl, dotProduct_smul, smul_eq_mul,
      show piP = qHat - piO • p from rfl, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hbq, ← hgap]
    ring
  refine ⟨piD, piP, piO, ⟨hdual_feas, fun piD' piP' piO' hdual' ↦ ?_⟩, hlink⟩
  exact (combinedLP_weak_duality hcomb_feas hdual').trans_eq hobj_eq.symm

end TwoLevelCombined

/-! ### Basis containment and closedness of optimal basis intervals -/

section BasisProperties

variable {m n K : Type*} [Fintype m] [Fintype n]

/-- Standard-form Combined LP constraint matrix (`lma:basiscontain`):
`[[A, 0, 0, 0], [0, Aᵀ, -Aᵀ, 1], [-cᵀ, bᵀ, -bᵀ, 0]]`. -/
def combinedStdMatrix [Ring K] [DecidableEq n] (A : Matrix m n K) (b : m → K) (c : n → K) :
    Matrix (m ⊕ n ⊕ Unit) (n ⊕ m ⊕ m ⊕ n) K :=
  Matrix.of fun r col ↦
    match r, col with
    | .inl i, .inl j => A i j
    | .inl _, .inr _ => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl j), .inr (.inl i) => A i j
    | .inr (.inl j), .inr (.inr (.inl i)) => -A i j
    | .inr (.inl j), .inr (.inr (.inr j')) => if j = j' then 1 else 0
    | .inr (.inr ()), .inl j => -c j
    | .inr (.inr ()), .inr (.inl i) => b i
    | .inr (.inr ()), .inr (.inr (.inl i)) => -b i
    | .inr (.inr ()), .inr (.inr (.inr _)) => 0

omit [Fintype m] in
private lemma exists_col_basis_of_row_linearIndependent [Field K] {r : Type*}
    [Finite m] [Finite r] {A : Matrix m r K} (hrows : LinearIndependent K A.row) :
    ∃ e : m ↪ r, LinearIndependent K (fun i : m ↦ A.col (e i)) := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite r
  have hcol : Module.finrank K (Submodule.span K (Set.range A.col)) = Fintype.card m := by
    simpa [Matrix.finrank_span_range_col] using hrows.rank_matrix
  obtain ⟨κ, a, ha_inj, ha_span, ha_ind⟩ := exists_linearIndependent' K A.col
  have : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard : Fintype.card κ = Fintype.card m := by
    have h1 := linearIndependent_iff_card_eq_finrank_span.mp ha_ind
    dsimp [Set.finrank] at h1
    rw [ha_span, hcol] at h1
    exact h1
  let eqv : m ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨⟨a ∘ eqv, ha_inj.comp eqv.injective⟩, ha_ind.comp eqv eqv.injective⟩

/-- **Basis containment (`lma:basiscontain`)**: over any field `K`, any invertible square
submatrix of `combinedStdMatrix A b c` selects a subset of primal columns (`Sum.inl j`) that
contains an invertible `m × m` column-basis `B : m ↪ n` of `A`. -/
theorem exists_basis_subset_of_combinedStdMatrix_basis [Field K] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n K} {b : m → K} {c : n → K}
    {cols : (m ⊕ n ⊕ Unit) ↪ (n ⊕ m ⊕ m ⊕ n)}
    (hunit : IsUnit ((combinedStdMatrix A b c).submatrix id cols).det) :
    ∃ B : m ↪ n, Set.range B ⊆ {j : n | Sum.inl j ∈ Set.range cols} ∧
      IsUnit (A.submatrix id B).det := by
  classical
  let M : Matrix (m ⊕ n ⊕ Unit) (m ⊕ n ⊕ Unit) K := (combinedStdMatrix A b c).submatrix id cols
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hunit
  have hM_rows : LinearIndependent K (fun i : m ↦ M.row (.inl i)) :=
    (Matrix.linearIndependent_rows_of_isUnit hM_unit).comp Sum.inl (fun _ _ h ↦ Sum.inl.inj h)
  let S : Finset n := Finset.univ.filter fun j ↦ Sum.inl j ∈ Set.range cols
  let AS : Matrix m S K := Matrix.of fun i j ↦ A i j.val
  have hAS_rows : LinearIndependent K AS.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine (Fintype.linearIndependent_iff.mp hM_rows) g (funext fun k ↦ ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply]
    cases hck : cols k with
    | inl j =>
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hck⟩
      have hgk := congrFun hg ⟨j, hjS⟩
      simpa [AS, M, combinedStdMatrix, hck] using hgk
    | inr _ =>
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [M, combinedStdMatrix, hck]
  obtain ⟨e, he_ind⟩ := exists_col_basis_of_row_linearIndependent hAS_rows
  let B : m ↪ n := e.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨B, fun j hj ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := Set.mem_range.mp hj
    exact (Finset.mem_filter.mp (e i).property).2
  · have hcols : LinearIndependent K (A.submatrix id B)ᵀ.row := by
      have heq : (A.submatrix id B)ᵀ.row = fun i ↦ AS.col (e i) := by
        ext i r; rfl
      rwa [heq]
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hcols)

/-- **Closedness of optimal Combined-LP basis intervals**:
if `B : m ↪ n` has invertible `A_B` and satisfies dual feasibility `(Aᵀ *ᵥ p) j ≤ c j` for
`p = (A_Bᵀ)⁻¹ *ᵥ (c ∘ B)`, and if the basic solution `basisPrimalVec B (A_B⁻¹ *ᵥ b)` is
two-level optimal on the open segment `{(1 - t) • b₀ + t • b₁ | t ∈ Ioo 0 1}`,
then it remains two-level optimal on the closed segment `{(1 - t) • b₀ + t • b₁ | t ∈ Icc 0 1}`
(in particular at `b₀` and `b₁`). -/
theorem isLexPrimalOptimal_basisPrimalVec_Icc_of_Ioo [DecidableEq m]
    {A : Matrix m n ℝ} {b₀ b₁ : m → ℝ} {c cHat : n → ℝ} {B : m ↪ n}
    (hdet : IsUnit (A.submatrix id B).det)
    (hdual : IsDualFeasible A c (((A.submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)))
    (hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      let b := (1 - t) • b₀ + t • b₁
      IsLexPrimalOptimal A b c cHat (basisPrimalVec B ((A.submatrix id B)⁻¹ *ᵥ b))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let b := (1 - t) • b₀ + t • b₁
      IsLexPrimalOptimal A b c cHat (basisPrimalVec B ((A.submatrix id B)⁻¹ *ᵥ b)) := by
  classical
  have hdetT : IsUnit (A.submatrix id B)ᵀ.det := by rwa [Matrix.det_transpose]
  let p : m → ℝ := ((A.submatrix id B)ᵀ)⁻¹ *ᵥ (c ∘ B)
  let xB : (m → ℝ) → (m → ℝ) := fun b ↦ (A.submatrix id B)⁻¹ *ᵥ b
  let xOf : (m → ℝ) → (n → ℝ) := fun b ↦ basisPrimalVec B (xB b)
  have hx_mul : ∀ b, A *ᵥ xOf b = b := fun b ↦ by
    have hmul : A *ᵥ xOf b = A.submatrix id B *ᵥ xB b := by
      ext i
      simp only [xOf, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun j ↦ j ∈ Set.range B)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range B),
          A i j * basisPrimalVec B (xB b) j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [basisPrimalVec_apply_not_mem B _ (Finset.mem_filter.mp hj).2, mul_zero]
      rw [hz, add_zero]
      refine (Finset.sum_bij (fun i' _ ↦ B i') (fun i' _ ↦ by simp)
        (fun _ _ _ _ h ↦ B.injective h)
        (fun j hj ↦ by
          obtain ⟨i', rfl⟩ := Set.mem_range.mp (Finset.mem_filter.mp hj).2
          exact ⟨i', Finset.mem_univ i', rfl⟩)
        (fun i' _ ↦ by rw [basisPrimalVec_apply_basis])).symm
    rw [hmul, show xB b = (A.submatrix id B)⁻¹ *ᵥ b from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hx_opt_of_nonneg : ∀ b, (∀ i, 0 ≤ xB b i) → IsPrimalOptimal A b c (xOf b) := fun b hnn ↦ by
    have hfeas : IsPrimalFeasible A b (xOf b) := by
      refine ⟨hx_mul b, fun j ↦ ?_⟩
      by_cases hj : ∃ i, B i = j
      · obtain ⟨i, rfl⟩ := hj; rw [show xOf b (B i) = xB b i from basisPrimalVec_apply_basis _ _ _]
        exact hnn i
      · rw [show xOf b j = 0 from
          basisPrimalVec_apply_not_mem _ _ (by simpa [Set.mem_range] using hj)]
    have hcs : ∀ j, dualSlack A c p j * xOf b j = 0 := fun j ↦ by
      by_cases hj : j ∈ Set.range B
      · obtain ⟨i, rfl⟩ := hj
        have hsub : (Aᵀ *ᵥ p) (B i) = ((A.submatrix id B)ᵀ *ᵥ p) i := by
          simp [Matrix.mulVec, dotProduct]
        have heq : (A.submatrix id B)ᵀ *ᵥ p = c ∘ B := by
          dsimp only [p]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
        have h0 : dualSlack A c p (B i) = 0 := by rw [dualSlack_apply, hsub, heq]; simp
        rw [h0, zero_mul]
      · rw [show xOf b j = 0 from basisPrimalVec_apply_not_mem _ _ hj, mul_zero]
    exact isPrimalOptimal_of_complementary_slackness hfeas hdual hcs
  have hIoo_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i, 0 ≤ xB ((1 - t) • b₀ + t • b₁) i := fun t ht i ↦ by
    have hfeas := (hIoo t ht).1.isPrimalFeasible
    simpa [xOf, basisPrimalVec_apply_basis] using hfeas.2 (B i)
  have hxB_aff : ∀ t : ℝ, xB ((1 - t) • b₀ + t • b₁) = (1 - t) • xB b₀ + t • xB b₁ := fun t ↦ by
    ext i; simp [xB, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hIcc_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ xB ((1 - t) • b₀ + t • b₁) i := fun t ht i ↦ by
    have hcont : Continuous (fun s : ℝ ↦ xB ((1 - s) • b₀ + s • b₁) i) := by
      have hfun : (fun s : ℝ ↦ xB ((1 - s) • b₀ + s • b₁) i) =
          fun s : ℝ ↦ (1 - s) * xB b₀ i + s * xB b₁ i := by
        ext s; rw [hxB_aff s]; simp [smul_eq_mul]
      rw [hfun]; fun_prop
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hlim : Tendsto (fun s : ℝ ↦ xB ((1 - s) • b₀ + s • b₁) i) (𝓝[>] 0)
          (𝓝 (xB ((1 - (0 : ℝ)) • b₀ + (0 : ℝ) • b₁) i)) :=
        hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
      exact ge_of_tendsto hlim <| by
        filter_upwards [Ioo_mem_nhdsGT (a := (1 : ℝ)) (b := (0 : ℝ)) zero_lt_one] with s hs
        exact hIoo_nn s hs i
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hlim : Tendsto (fun s : ℝ ↦ xB ((1 - s) • b₀ + s • b₁) i) (𝓝[<] 1)
            (𝓝 (xB ((1 - (1 : ℝ)) • b₀ + (1 : ℝ) • b₁) i)) :=
          hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)))
        exact ge_of_tendsto hlim <| by
          filter_upwards [Ioo_mem_nhdsLT (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one] with s hs
          exact hIoo_nn s hs i
      · exact hIoo_nn t ⟨ht0, ht1⟩ i
  have hxOf_aff : ∀ t : ℝ, xOf ((1 - t) • b₀ + t • b₁) = (1 - t) • xOf b₀ + t • xOf b₁ := fun t ↦ by
    ext j
    by_cases hj : ∃ i, B i = j
    · obtain ⟨i, rfl⟩ := hj
      simp only [xOf, basisPrimalVec_apply_basis, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa [smul_eq_mul] using congrFun (hxB_aff t) i
    · simp [xOf, basisPrimalVec_apply_not_mem B _ (by simpa [Set.mem_range] using hj)]
  have h0_opt : IsPrimalOptimal A b₀ c (xOf b₀) := by
    have h := hIcc_nn 0 ⟨le_rfl, zero_le_one⟩
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h
    exact hx_opt_of_nonneg b₀ h
  have h1_opt : IsPrimalOptimal A b₁ c (xOf b₁) := by
    have h := hIcc_nn 1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, zero_smul, one_smul, zero_add] at h
    exact hx_opt_of_nonneg b₁ h
  let w : m → ℝ := (1 - (1 / 2 : ℝ)) • b₀ + (1 / 2 : ℝ) • b₁
  have hw_opt := hx_opt_of_nonneg w (hIcc_nn (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hxw_c : c ⬝ᵥ xOf w = (1 / 2 : ℝ) * (c ⬝ᵥ xOf b₀) + (1 / 2 : ℝ) * (c ⬝ᵥ xOf b₁) := by
    have hxw := congrArg (c ⬝ᵥ ·) (hxOf_aff (1 / 2))
    change c ⬝ᵥ xOf w = c ⬝ᵥ ((1 - (1 / 2 : ℝ)) • xOf b₀ + (1 / 2 : ℝ) • xOf b₁) at hxw
    rw [hxw, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hxw_hat : cHat ⬝ᵥ xOf w =
      (1 / 2 : ℝ) * (cHat ⬝ᵥ xOf b₀) + (1 / 2 : ℝ) * (cHat ⬝ᵥ xOf b₁) := by
    have hxw := congrArg (cHat ⬝ᵥ ·) (hxOf_aff (1 / 2))
    change cHat ⬝ᵥ xOf w = cHat ⬝ᵥ ((1 - (1 / 2 : ℝ)) • xOf b₀ + (1 / 2 : ℝ) • xOf b₁) at hxw
    rw [hxw, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [show (1 - (0 : ℝ)) • b₀ + (0 : ℝ) • b₁ = b₀ by simp]
    refine ⟨h0_opt, fun x' hx' ↦ ?_⟩
    by_contra hlt; push Not at hlt
    let y : n → ℝ := (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • xOf b₁
    have hy_feas : IsPrimalFeasible A w y := by
      refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg (by norm_num) (hx'.isPrimalFeasible.2 j))
        (mul_nonneg (by norm_num) (h1_opt.isPrimalFeasible.2 j))⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx'.isPrimalFeasible.1,
        hx_mul b₁]
      ext i; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hEq1 : c ⬝ᵥ x' = c ⬝ᵥ xOf b₀ :=
      le_antisymm (hx'.le_dotProduct h0_opt.isPrimalFeasible)
        (h0_opt.le_dotProduct hx'.isPrimalFeasible)
    have hy_val : c ⬝ᵥ y = c ⬝ᵥ xOf w := by
      simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, hEq1, hxw_c]
    have hy_opt : IsPrimalOptimal A w c y :=
      ⟨hy_feas, fun z hz ↦ hy_val.symm ▸ hw_opt.le_dotProduct hz⟩
    have hlex := (hIoo (1 / 2) ⟨by norm_num, by norm_num⟩).2 y hy_opt
    change cHat ⬝ᵥ xOf w ≤ cHat ⬝ᵥ y at hlex
    simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, hxw_hat] at hlex
    linarith
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [show (1 - (1 : ℝ)) • b₀ + (1 : ℝ) • b₁ = b₁ by simp]
      refine ⟨h1_opt, fun x' hx' ↦ ?_⟩
      by_contra hlt; push Not at hlt
      let y : n → ℝ := (1 / 2 : ℝ) • xOf b₀ + (1 / 2 : ℝ) • x'
      have hy_feas : IsPrimalFeasible A w y := by
        refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg (by norm_num) (h0_opt.isPrimalFeasible.2 j))
          (mul_nonneg (by norm_num) (hx'.isPrimalFeasible.2 j))⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx_mul b₀,
          hx'.isPrimalFeasible.1]
        ext i; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hEq1 : c ⬝ᵥ x' = c ⬝ᵥ xOf b₁ :=
        le_antisymm (hx'.le_dotProduct h1_opt.isPrimalFeasible)
          (h1_opt.le_dotProduct hx'.isPrimalFeasible)
      have hy_val : c ⬝ᵥ y = c ⬝ᵥ xOf w := by
        simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, hEq1, hxw_c]
      have hy_opt : IsPrimalOptimal A w c y :=
        ⟨hy_feas, fun z hz ↦ hy_val.symm ▸ hw_opt.le_dotProduct hz⟩
      have hlex := (hIoo (1 / 2) ⟨by norm_num, by norm_num⟩).2 y hy_opt
      change cHat ⬝ᵥ xOf w ≤ cHat ⬝ᵥ y at hlex
      simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, hxw_hat] at hlex
      linarith
    · exact hIoo t ⟨ht0, ht1⟩

end BasisProperties

/-! ### Bounded polyhedral parametric two-level piecewise-affinity and continuity -/

section BoundedPolyhedralPWL

private lemma isConvexPolyhedron_Icc (a b : ℝ) : TauCeti.IsConvexPolyhedron (Set.Icc a b) := by
  let g : Fin 2 → (ℝ →ᴬ[ℝ] ℝ) := fun i ↦
    match i with
    | 0 => ContinuousAffineMap.const ℝ ℝ a - ContinuousAffineMap.id ℝ ℝ
    | 1 => ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ b
  have hset : Set.Icc a b = {x : ℝ | ∀ i : Fin 2, g i x ≤ 0} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_ofPred_eq, Fin.forall_fin_two, g,
      ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      ContinuousAffineMap.coe_id, id_eq, sub_nonpos]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isPiecewiseAffineOn_of_Icc_cover {f : ℝ → ℝ} {D : Set ℝ} {K : ℕ}
    (a b : Fin K → ℝ) (φ : Fin K → ℝ →ᵃ[ℝ] ℝ)
    (hcov : D ⊆ ⋃ k, Set.Icc (a k) (b k))
    (heq : ∀ k, Set.EqOn f (φ k) (D ∩ Set.Icc (a k) (b k))) :
    TauCeti.IsPiecewiseAffineOn f D :=
  TauCeti.isPiecewiseAffineOn_of_finite (C := fun k ↦ Set.Icc (a k) (b k))
    (A := fun k ↦ ⟨φ k, (φ k).continuous_of_finiteDimensional⟩)
    (fun k ↦ isConvexPolyhedron_Icc (a k) (b k)) hcov heq

private lemma isConvexPolyhedron_setOf_linearMap_le {V ι : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : ι → V →ₗ[ℝ] ℝ) (rhs : ι → ℝ) :
    TauCeti.IsConvexPolyhedron { v : V | ∀ i, L i v ≤ rhs i } := by
  let g : ι → V →ᴬ[ℝ] ℝ := fun i ↦
    (L i).toContinuousLinearMap.toContinuousAffineMap - ContinuousAffineMap.const ℝ V (rhs i)
  have hset : { v : V | ∀ i, L i v ≤ rhs i } = { v : V | ∀ i, g i v ≤ 0 } := by
    ext v
    simp [g]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma lowerEnvelope_convexOn_and_closed {S : Finset (ℝ × ℝ)} :
    let K := convexHull ℝ (S : Set (ℝ × ℝ))
    let D : Set ℝ := { α | ∃ y, (α, y) ∈ K }
    let v : ℝ → ℝ := fun α ↦ sInf { y : ℝ | (α, y) ∈ K }
    ConvexOn ℝ D v ∧
      (∀ α ∈ D, (α, v α) ∈ K ∧ ∀ y, (α, y) ∈ K → v α ≤ y) := by
  classical
  dsimp only
  let K : Set (ℝ × ℝ) := convexHull ℝ (S : Set (ℝ × ℝ))
  let D : Set ℝ := { α | ∃ y, (α, y) ∈ K }
  let v : ℝ → ℝ := fun α ↦ sInf { y : ℝ | (α, y) ∈ K }
  have hK_compact : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_bdd : Bornology.IsBounded K := hK_compact.isBounded
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hattain : ∀ α ∈ D, (α, v α) ∈ K ∧ ∀ y, (α, y) ∈ K → v α ≤ y := fun α hα ↦ by
    let Y : Set ℝ := { y : ℝ | (α, y) ∈ K }
    have hY_ne : Y.Nonempty := hα
    have hY_closed : IsClosed Y :=
      hK_closed.preimage (continuous_const.prodMk continuous_id)
    have hY_bddBelow : BddBelow Y := by
      obtain ⟨R, hR⟩ := hK_bdd.exists_norm_le
      refine ⟨-R, fun y hy ↦ ?_⟩
      have hle := hR (α, y) hy
      have hy_norm : |y| ≤ ‖(α, y)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_snd_le (α, y)
      linarith [neg_abs_le y]
    exact ⟨hY_closed.csInf_mem hY_ne hY_bddBelow, fun y hy ↦ csInf_le hY_bddBelow hy⟩
  have hD_conv : Convex ℝ D := fun α₁ h₁ α₂ h₂ a b ha hb hab ↦ by
    obtain ⟨y₁, hy₁⟩ := h₁
    obtain ⟨y₂, hy₂⟩ := h₂
    exact ⟨a * y₁ + b * y₂, hK_conv hy₁ hy₂ ha hb hab⟩
  have hv_conv : ConvexOn ℝ D v := ⟨hD_conv, fun α₁ h₁ α₂ h₂ a b ha hb hab ↦ by
    have hp₁ := (hattain α₁ h₁).1
    have hp₂ := (hattain α₂ h₂).1
    have hcomb : (a * α₁ + b * α₂, a * v α₁ + b * v α₂) ∈ K :=
      hK_conv hp₁ hp₂ ha hb hab
    have hα : a * α₁ + b * α₂ ∈ D := ⟨_, hcomb⟩
    simpa [smul_eq_mul] using (hattain _ hα).2 _ hcomb⟩
  exact ⟨hv_conv, hattain⟩

private lemma affine_convexHull_two_points_mem {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ K) (hp₂ : p₂ ∈ K) (hlt : p₁.1 < p₂.1)
    {α : ℝ} (hα₁ : p₁.1 ≤ α) (hα₂ : α ≤ p₂.1) :
    (α, p₁.2 + ((p₂.2 - p₁.2) / (p₂.1 - p₁.1)) * (α - p₁.1)) ∈ K := by
  have hden : 0 < p₂.1 - p₁.1 := sub_pos.mpr hlt
  let θ : ℝ := (α - p₁.1) / (p₂.1 - p₁.1)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hα₁) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hmem := hK hp₁ hp₂ (sub_nonneg.mpr hθ1) hθ0 (by ring)
  have hfst : (1 - θ) * p₁.1 + θ * p₂.1 = α := by
    dsimp only [θ]; field_simp; ring
  have hsnd : (1 - θ) * p₁.2 + θ * p₂.2 =
      p₁.2 + ((p₂.2 - p₁.2) / (p₂.1 - p₁.1)) * (α - p₁.1) := by
    dsimp only [θ]; field_simp; ring
  have heq : (1 - θ) • p₁ + θ • p₂ =
      (α, p₁.2 + ((p₂.2 - p₁.2) / (p₂.1 - p₁.1)) * (α - p₁.1)) := by
    ext <;> simp [hfst, hsnd]
  rwa [heq] at hmem

private lemma convexHull_partition_fst {S : Finset (ℝ × ℝ)} {t₀ t₁ : ℝ}
    (hgap : ∀ p ∈ S, p.1 ≤ t₀ ∨ t₁ ≤ p.1)
    {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (S : Set (ℝ × ℝ))) (hq1 : t₀ < q.1) (hq2 : q.1 < t₁) :
    ∃ pL ∈ convexHull ℝ ((S.filter (fun p ↦ p.1 ≤ t₀) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)),
      ∃ pR ∈ convexHull ℝ ((S.filter (fun p ↦ t₁ ≤ p.1) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)),
        ∃ θ ∈ Set.Ioo (0 : ℝ) 1, q = (1 - θ) • pL + θ • pR := by
  classical
  let SL : Finset (ℝ × ℝ) := S.filter (fun p ↦ p.1 ≤ t₀)
  let SR : Finset (ℝ × ℝ) := S.filter (fun p ↦ t₁ ≤ p.1)
  have hSL_sub : SL ⊆ S := Finset.filter_subset _ _
  have hSR_sub : SR ⊆ S := Finset.filter_subset _ _
  have hdisj : Disjoint SL SR := Finset.disjoint_filter.mpr fun p _ hpL hpR ↦ by linarith
  have hunion : S = SL ∪ SR := by
    ext p; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (hgap p hp).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rw [Finset.mem_convexHull] at hq
  obtain ⟨w, hw_nn, hw_sum, hqw⟩ := hq
  let wL : ℝ := ∑ p ∈ SL, w p
  let wR : ℝ := ∑ p ∈ SR, w p
  have hwLR : wL + wR = 1 := by
    rw [← hw_sum, hunion, Finset.sum_union hdisj]
  have hwL_nn : 0 ≤ wL := Finset.sum_nonneg fun p hp ↦ hw_nn p (hSL_sub hp)
  have hwR_nn : 0 ≤ wR := Finset.sum_nonneg fun p hp ↦ hw_nn p (hSR_sub hp)
  have hfst_L : ∑ p ∈ SL, w p * p.1 ≤ wL * t₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hp).2 (hw_nn p (hSL_sub hp))
  have hfst_R : wR * t₁ ≤ ∑ p ∈ SR, w p * p.1 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hp).2 (hw_nn p (hSR_sub hp))
  have hqw' : ∑ p ∈ S, w p • p = q := by
    simpa [Finset.centerMass, hw_sum] using hqw
  have hq_fst : q.1 = (∑ p ∈ SL, w p * p.1) + ∑ p ∈ SR, w p * p.1 := by
    have := congrArg Prod.fst hqw'.symm
    rw [hunion, Finset.sum_union hdisj, Prod.fst_add, Prod.fst_sum, Prod.fst_sum] at this
    simpa [smul_eq_mul] using this
  have hwL_pos : 0 < wL := by
    by_contra hle; push Not at hle
    have hwL0 : wL = 0 := le_antisymm hle hwL_nn
    have hw_each : ∀ p ∈ SL, w p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦ hw_nn p (hSL_sub hp)).mp hwL0
    have hL0 : ∑ p ∈ SL, w p * p.1 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hw_each p hp, zero_mul]
    have hwR1 : wR = 1 := by linarith
    have hfst_R' : t₁ ≤ ∑ p ∈ SR, w p * p.1 := by simpa [hwR1] using hfst_R
    linarith
  have hwR_pos : 0 < wR := by
    by_contra hle; push Not at hle
    have hwR0 : wR = 0 := le_antisymm hle hwR_nn
    have hw_each : ∀ p ∈ SR, w p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦ hw_nn p (hSR_sub hp)).mp hwR0
    have hR0 : ∑ p ∈ SR, w p * p.1 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by rw [hw_each p hp, zero_mul]
    have hwL1 : wL = 1 := by linarith
    have hfst_L' : ∑ p ∈ SL, w p * p.1 ≤ t₀ := by simpa [hwL1] using hfst_L
    linarith
  let pL : ℝ × ℝ := SL.centerMass w id
  let pR : ℝ × ℝ := SR.centerMass w id
  have hpL : pL ∈ convexHull ℝ (SL : Set (ℝ × ℝ)) :=
    Finset.centerMass_mem_convexHull SL (fun p hp ↦ hw_nn p (hSL_sub hp)) hwL_pos
      (fun p hp ↦ Finset.mem_coe.mpr hp)
  have hpR : pR ∈ convexHull ℝ (SR : Set (ℝ × ℝ)) :=
    Finset.centerMass_mem_convexHull SR (fun p hp ↦ hw_nn p (hSR_sub hp)) hwR_pos
      (fun p hp ↦ Finset.mem_coe.mpr hp)
  have hθ_mem : wR ∈ Set.Ioo (0 : ℝ) 1 := ⟨hwR_pos, by linarith⟩
  refine ⟨pL, hpL, pR, hpR, wR, hθ_mem, ?_⟩
  rw [← hqw', hunion, Finset.sum_union hdisj]
  have h1 : (1 - wR) • pL = ∑ p ∈ SL, w p • p := by
    dsimp only [pL, Finset.centerMass]
    rw [show 1 - wR = wL from by linarith, smul_smul,
      show wL * (∑ i ∈ SL, w i)⁻¹ = 1 from mul_inv_cancel₀ hwL_pos.ne', one_smul]
    rfl
  have h2 : wR • pR = ∑ p ∈ SR, w p • p := by
    dsimp only [pR, Finset.centerMass]
    rw [smul_smul, show wR * (∑ i ∈ SR, w i)⁻¹ = 1 from mul_inv_cancel₀ hwR_pos.ne', one_smul]
    rfl
  rw [h1, h2]

private lemma lowerEnvelope_exists_Icc_cover (S : Finset (ℝ × ℝ)) :
    let K := convexHull ℝ (S : Set (ℝ × ℝ))
    let D : Set ℝ := { α | ∃ y, (α, y) ∈ K }
    let v : ℝ → ℝ := fun α ↦ sInf { y : ℝ | (α, y) ∈ K }
    ∃ (N : ℕ) (a b : Fin N → ℝ) (φ : Fin N → ℝ →ᵃ[ℝ] ℝ),
      D ⊆ (⋃ k, Set.Icc (a k) (b k)) ∧ ∀ k, Set.EqOn v (φ k) (D ∩ Set.Icc (a k) (b k)) := by
  classical
  dsimp only
  let K := convexHull ℝ (S : Set (ℝ × ℝ))
  let D : Set ℝ := { α | ∃ y, (α, y) ∈ K }
  let v : ℝ → ℝ := fun α ↦ sInf { y : ℝ | (α, y) ∈ K }
  obtain ⟨hv_conv, hattain⟩ := lowerEnvelope_convexOn_and_closed (S := S)
  change ConvexOn ℝ D v at hv_conv
  change ∀ α ∈ D, (α, v α) ∈ K ∧ ∀ y, (α, y) ∈ K → v α ≤ y at hattain
  change ∃ (N : ℕ) (a b : Fin N → ℝ) (φ : Fin N → ℝ →ᵃ[ℝ] ℝ),
    D ⊆ (⋃ k, Set.Icc (a k) (b k)) ∧ ∀ k, Set.EqOn v (φ k) (D ∩ Set.Icc (a k) (b k))
  by_cases hSne : S.Nonempty
  · let xs : List ℝ := (S.image Prod.fst).sort (· ≤ ·)
    have hxs_nodup : xs.Nodup := (S.image Prod.fst).sort_nodup (· ≤ ·)
    have hxs_sorted : xs.Pairwise (· ≤ ·) := (S.image Prod.fst).pairwise_sort (· ≤ ·)
    have hxs_strict : xs.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hxs_sorted ⊢
      intro i j hi hj hij
      have hle := hxs_sorted i j hi hj hij
      have hne : xs[i] ≠ xs[j] := hxs_nodup.getElem_inj_iff.not.mpr hij.ne
      exact lt_of_le_of_ne hle hne
    have hxs_ne : xs ≠ [] := by
      intro hemp
      obtain ⟨p, hp⟩ := hSne
      have hmem : p.1 ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ hp)
      simp [hemp] at hmem
    -- Every `α ∈ D` lies between `xs.head` and `xs.getLast`.
    let aMin := xs.head hxs_ne
    let aMax := xs.getLast hxs_ne
    have hD_bounds : ∀ α ∈ D, aMin ≤ α ∧ α ≤ aMax := fun α ⟨y, hy⟩ ↦ by
      rw [Finset.mem_convexHull] at hy
      obtain ⟨w, hw_nn, hw_sum, hqw⟩ := hy
      have hfst : α = ∑ p ∈ S, w p * p.1 := by
        have := congrArg Prod.fst hqw.symm
        simpa [Finset.centerMass, hw_sum, Prod.fst_sum, smul_eq_mul] using this
      have hp_bounds : ∀ p ∈ S, aMin ≤ p.1 ∧ p.1 ≤ aMax := fun p hp ↦ by
        have hmem : p.1 ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ hp)
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
        rw [← hi_eq]
        constructor
        · by_cases hi0 : i = 0
          · simp [aMin, List.head_eq_getElem, hi0]
          · have h := List.pairwise_iff_getElem.mp hxs_sorted 0 i
              (List.length_pos_of_ne_nil hxs_ne) hi (Nat.pos_of_ne_zero hi0)
            simpa [aMin, List.head_eq_getElem] using h
        · by_cases hil : i = xs.length - 1
          · simp [aMax, List.getLast_eq_getElem, hil]
          · have hlt_last : i < xs.length - 1 :=
              lt_of_le_of_ne (Nat.le_pred_of_lt hi) hil
            have h := List.pairwise_iff_getElem.mp hxs_sorted i (xs.length - 1) hi
              (Nat.sub_lt (List.length_pos_of_ne_nil hxs_ne) Nat.zero_lt_one) hlt_last
            simpa [aMax, List.getLast_eq_getElem] using h
      rw [hfst]
      constructor
      · calc aMin = ∑ p ∈ S, w p * aMin := by rw [← Finset.sum_mul, hw_sum, one_mul]
          _ ≤ ∑ p ∈ S, w p * p.1 := Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_left (hp_bounds p hp).1 (hw_nn p hp)
      · calc ∑ p ∈ S, w p * p.1 ≤ ∑ p ∈ S, w p * aMax := Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_left (hp_bounds p hp).2 (hw_nn p hp)
          _ = aMax := by rw [← Finset.sum_mul, hw_sum, one_mul]
    by_cases hlen1 : xs.length = 1
    · refine ⟨1, fun _ ↦ aMin, fun _ ↦ aMax, fun _ ↦ AffineMap.const ℝ ℝ (v aMin), ?_, ?_⟩
      · intro α hα; simp only [Set.mem_iUnion]; exact ⟨0, hD_bounds α hα⟩
      · intro _ α ⟨hα, hI⟩
        have hEq : aMin = aMax := by
          simp only [aMin, aMax, List.head_eq_getElem, List.getLast_eq_getElem, hlen1]
        have hα_eq : α = aMin := le_antisymm (hI.2.trans_eq hEq.symm) hI.1
        simp [hα_eq]
    · have hlen2 : 2 ≤ xs.length := by
        have hpos := List.length_pos_of_ne_nil hxs_ne
        omega
      let M : ℕ := xs.length - 1
      have hM_pos : 0 < M := by omega
      -- For each `k : Fin M`, `xs[k] < xs[k+1]` and no `p ∈ S` falls strictly between them.
      have hpiece : ∀ k : Fin M, ∃ φ : ℝ →ᵃ[ℝ] ℝ,
          Set.EqOn v φ (D ∩ Set.Icc (xs[k.val]) (xs[k.val + 1])) := fun k ↦ by
        have hk0 : k.val < xs.length := by omega
        have hk1 : k.val + 1 < xs.length := by omega
        let t₀ := xs[k.val]
        let t₁ := xs[k.val + 1]
        have ht_lt : t₀ < t₁ := List.pairwise_iff_getElem.mp hxs_strict k.val (k.val + 1) hk0 hk1
          (Nat.lt_succ_self _)
        have hgap : ∀ p ∈ S, p.1 ≤ t₀ ∨ t₁ ≤ p.1 := fun p hp ↦ by
          have hmem : p.1 ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ hp)
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
          rw [← hj_eq]
          rcases le_or_gt j k.val with hjk | hjk
          · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
            · exact Or.inl le_rfl
            · exact Or.inl (List.pairwise_iff_getElem.mp hxs_sorted j k.val hj hk0 hjk_lt)
          · have hk1j : k.val + 1 ≤ j := hjk
            rcases eq_or_lt_of_le hk1j with rfl | hk1_lt
            · exact Or.inr le_rfl
            · exact Or.inr (List.pairwise_iff_getElem.mp hxs_sorted (k.val + 1) j hk1 hj hk1_lt)
        -- Show `t₀, t₁ ∈ D` since `t₀, t₁ ∈ Prod.fst '' S`.
        have ht0_mem : t₀ ∈ D := by
          have hmem : t₀ ∈ S.image Prod.fst :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk0)
          obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
          exact ⟨p.2, hp_eq ▸ subset_convexHull ℝ (S : Set (ℝ × ℝ)) hp⟩
        have ht1_mem : t₁ ∈ D := by
          have hmem : t₁ ∈ S.image Prod.fst :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk1)
          obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
          exact ⟨p.2, hp_eq ▸ subset_convexHull ℝ (S : Set (ℝ × ℝ)) hp⟩
        have hIcc_sub : Set.Icc t₀ t₁ ⊆ D := fun α hα ↦ by
          have hD_seg := hv_conv.1.segment_subset ht0_mem ht1_mem
          rw [segment_eq_image] at hD_seg
          have hden : 0 < t₁ - t₀ := sub_pos.mpr ht_lt
          refine hD_seg ⟨(α - t₀) / (t₁ - t₀), ⟨div_nonneg (sub_nonneg.mpr hα.1) hden.le,
            (div_le_one hden).mpr (by linarith [hα.2])⟩, ?_⟩
          simp only [smul_eq_mul]; field_simp; ring
        let α₀ : ℝ := (t₀ + t₁) / 2
        have hα0_Ioo : α₀ ∈ Set.Ioo t₀ t₁ :=
          ⟨by dsimp only [α₀]; linarith, by dsimp only [α₀]; linarith⟩
        have hα0_D : α₀ ∈ D := hIcc_sub ⟨hα0_Ioo.1.le, hα0_Ioo.2.le⟩
        have hq0 : (α₀, v α₀) ∈ K := (hattain α₀ hα0_D).1
        obtain ⟨pL, hpL, pR, hpR, θ, hθ, hq0_eq⟩ :=
          convexHull_partition_fst hgap hq0 hα0_Ioo.1 hα0_Ioo.2
        have hpL_bound : pL.1 ≤ t₀ := by
          rw [Finset.mem_convexHull] at hpL
          obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hpL
          simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq, Prod.fst_sum]
          calc ∑ p ∈ S.filter (fun p ↦ p.1 ≤ t₀), w p * p.1
              ≤ ∑ p ∈ S.filter (fun p ↦ p.1 ≤ t₀), w p * t₀ :=
                Finset.sum_le_sum fun p hp ↦
                  mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hp).2 (hw_nn p hp)
            _ = t₀ := by rw [← Finset.sum_mul, hw_sum, one_mul]
        have hpR_bound : t₁ ≤ pR.1 := by
          rw [Finset.mem_convexHull] at hpR
          obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hpR
          simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq, Prod.fst_sum]
          calc t₁ = ∑ p ∈ S.filter (fun p ↦ t₁ ≤ p.1), w p * t₁ := by
                rw [← Finset.sum_mul, hw_sum, one_mul]
            _ ≤ ∑ p ∈ S.filter (fun p ↦ t₁ ≤ p.1), w p * p.1 :=
                Finset.sum_le_sum fun p hp ↦
                  mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hp).2 (hw_nn p hp)
        have hpL_K : pL ∈ K :=
          convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hpL
        have hpR_K : pR ∈ K :=
          convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hpR
        have hpLR_lt : pL.1 < pR.1 := lt_of_le_of_lt hpL_bound (lt_of_lt_of_le ht_lt hpR_bound)
        let slope : ℝ := (pR.2 - pL.2) / (pR.1 - pL.1)
        let φ : ℝ →ᵃ[ℝ] ℝ :=
          { toFun := fun α ↦ pL.2 + slope * (α - pL.1)
            linear := slope • LinearMap.id
            map_vadd' := fun α y ↦ by simp [vadd_eq_add]; ring }
        have hv_le_φ : ∀ α ∈ Set.Icc t₀ t₁, v α ≤ φ α := fun α hα ↦ by
          have hmem := affine_convexHull_two_points_mem (convex_convexHull ℝ _) hpL_K hpR_K
            hpLR_lt (hpL_bound.trans hα.1) (hα.2.trans hpR_bound)
          exact (hattain α (hIcc_sub hα)).2 _ hmem
        have hφ_α0 : φ α₀ = v α₀ := by
          have hfst : α₀ = (1 - θ) * pL.1 + θ * pR.1 := congrArg Prod.fst hq0_eq
          have hsnd : v α₀ = (1 - θ) * pL.2 + θ * pR.2 := congrArg Prod.snd hq0_eq
          have hθ_eq : θ = (α₀ - pL.1) / (pR.1 - pL.1) := by
            have hne : pR.1 - pL.1 ≠ 0 := (sub_pos.mpr hpLR_lt).ne'
            have h1 : θ * (pR.1 - pL.1) = α₀ - pL.1 := by linarith
            exact (eq_div_iff hne).mpr h1
          simp only [φ, AffineMap.coe_mk, slope]
          have hne : pR.1 - pL.1 ≠ 0 := (sub_pos.mpr hpLR_lt).ne'
          rw [hsnd, hθ_eq]
          field_simp; ring
        refine ⟨φ, fun α ⟨_, hα⟩ ↦ ?_⟩
        rcases lt_trichotomy α α₀ with hlt | rfl | hgt
        · have hden : 0 < t₁ - α := by linarith [hα0_Ioo.2]
          let μ : ℝ := (α₀ - α) / (t₁ - α)
          have hμ0 : 0 < μ := div_pos (sub_pos.mpr hlt) hden
          have hμ1 : 0 < 1 - μ := by
            rw [sub_pos, div_lt_one hden]; linarith [hα0_Ioo.2]
          have hcomb : (1 - μ) * α + μ * t₁ = α₀ := by
            dsimp only [μ]; field_simp; ring
          have hconv := hv_conv.2 (hIcc_sub hα) ht1_mem hμ1.le hμ0.le (sub_add_cancel 1 μ)
          have hconv' : v α₀ ≤ (1 - μ) * v α + μ * v t₁ := by
            simpa [smul_eq_mul, hcomb] using hconv
          have hle1 := hv_le_φ α hα
          have hle2 := hv_le_φ t₁ ⟨ht_lt.le, le_rfl⟩
          have hφ_aff : (1 - μ) * φ α + μ * φ t₁ = φ α₀ := by
            simp only [φ, AffineMap.coe_mk]
            calc (1 - μ) * (pL.2 + slope * (α - pL.1)) + μ * (pL.2 + slope * (t₁ - pL.1))
                = ((1 - μ) + μ) * (pL.2 - slope * pL.1) + slope * ((1 - μ) * α + μ * t₁) := by
                  ring
              _ = pL.2 + slope * (α₀ - pL.1) := by rw [hcomb]; ring
          have ht1_nn : 0 ≤ μ * (φ t₁ - v t₁) := mul_nonneg hμ0.le (sub_nonneg.mpr hle2)
          have hzero : (1 - μ) * (φ α - v α) ≤ 0 := by linarith
          have hsub0 : φ α - v α ≤ 0 := nonpos_of_mul_nonpos_right hzero hμ1
          linarith [hle1]
        · exact hφ_α0.symm
        · have hden : 0 < α - t₀ := by linarith [hα0_Ioo.1]
          let μ : ℝ := (α₀ - t₀) / (α - t₀)
          have hμ0 : 0 < μ := div_pos (sub_pos.mpr hα0_Ioo.1) hden
          have hμ1 : 0 < 1 - μ := by
            rw [sub_pos, div_lt_one hden]; linarith
          have hcomb : (1 - μ) * t₀ + μ * α = α₀ := by
            dsimp only [μ]; field_simp; ring
          have hconv := hv_conv.2 ht0_mem (hIcc_sub hα) hμ1.le hμ0.le (sub_add_cancel 1 μ)
          have hconv' : v α₀ ≤ (1 - μ) * v t₀ + μ * v α := by
            simpa [smul_eq_mul, hcomb] using hconv
          have hle1 := hv_le_φ t₀ ⟨le_rfl, ht_lt.le⟩
          have hle2 := hv_le_φ α hα
          have hφ_aff : (1 - μ) * φ t₀ + μ * φ α = φ α₀ := by
            simp only [φ, AffineMap.coe_mk]
            calc (1 - μ) * (pL.2 + slope * (t₀ - pL.1)) + μ * (pL.2 + slope * (α - pL.1))
                = ((1 - μ) + μ) * (pL.2 - slope * pL.1) + slope * ((1 - μ) * t₀ + μ * α) := by
                  ring
              _ = pL.2 + slope * (α₀ - pL.1) := by rw [hcomb]; ring
          have ht0_nn : 0 ≤ (1 - μ) * (φ t₀ - v t₀) := mul_nonneg hμ1.le (sub_nonneg.mpr hle1)
          have hzero : μ * (φ α - v α) ≤ 0 := by linarith
          have hsub0 : φ α - v α ≤ 0 := nonpos_of_mul_nonpos_right hzero hμ0
          linarith [hle2]
      choose φ hφ using hpiece
      refine ⟨M, fun k ↦ xs[k.val], fun k ↦ xs[k.val + 1], φ, ?_, hφ⟩
      intro α hα
      obtain ⟨hα_min, hα_max⟩ := hD_bounds α hα
      -- Find `k : Fin M` with `xs[k] ≤ α ≤ xs[k+1]`.
      have hex : ∃ k : ℕ, k < M ∧ xs[k]! ≤ α ∧ α ≤ xs[k + 1]! := by
        -- Induction on `k` from `0` to `M - 1`
        have aux : ∀ r ≤ M, α ≤ xs[r]! → ∃ k < M, xs[k]! ≤ α ∧ α ≤ xs[k + 1]! := by
          intro r hr hle
          induction r with
          | zero =>
            have h0 : xs[0]! = aMin := by
              simp [aMin, List.head_eq_getElem, List.getElem!_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : 0 < xs.length)]
            have h1 : xs[0]! ≤ α := by linarith
            have hle1 : α ≤ xs[1]! := by
              by_contra hlt1
              push Not at hlt1
              have hle01 := List.pairwise_iff_getElem.mp hxs_sorted 0 1
                (by omega) (by omega) Nat.zero_lt_one
              have hx1 : xs[1]! = xs[1] := by
                simp [List.getElem!_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : 1 < xs.length)]
              have hx0 : xs[0]! = xs[0] := by
                simp [List.getElem!_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : 0 < xs.length)]
              rw [hx1] at hlt1; rw [hx0] at h1
              linarith
            exact ⟨0, hM_pos, h1, hle1⟩
          | succ r ih =>
            by_cases hr0 : r = 0
            · subst hr0
              have h0 : xs[0]! = aMin := by
                simp [aMin, List.head_eq_getElem, List.getElem!_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : 0 < xs.length)]
              exact ⟨0, hM_pos, h0.symm ▸ hα_min, hle⟩
            · by_cases hler : α ≤ xs[r]!
              · exact ih (Nat.le_of_succ_le hr) hler
              · push Not at hler
                exact ⟨r, by omega, hler.le, hle⟩
        have hM_eq : xs[M]! = aMax := by
          simp [aMax, M, List.getLast_eq_getElem, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : xs.length - 1 < xs.length)]
        exact aux M le_rfl (hM_eq.symm ▸ hα_max)
      obtain ⟨k, hkM, hk1, hk2⟩ := hex
      simp only [Set.mem_iUnion]
      refine ⟨⟨k, hkM⟩, ?_⟩
      have e1 : xs[k]! = xs[k] := by
        simp [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k < xs.length)]
      have e2 : xs[k + 1]! = xs[k + 1] := by
        simp [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : k + 1 < xs.length)]
      rw [← e1, ← e2]
      exact ⟨hk1, hk2⟩
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun k ↦ Fin.elim0 k⟩
    intro α ⟨y, hy⟩
    have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    simp [K, hSe] at hy

/-- Lower envelope of a finite convex hull in `ℝ × ℝ` is piecewise affine
(`TauCeti.IsPiecewiseAffineOn`) and continuous on its domain
`D = { α | ∃ y, (α, y) ∈ convexHull ℝ S }`. -/
theorem lowerEnvelope_isPiecewiseAffineOn_of_finset (S : Finset (ℝ × ℝ)) :
    let K := convexHull ℝ (S : Set (ℝ × ℝ))
    let D : Set ℝ := { α | ∃ y, (α, y) ∈ K }
    let v : ℝ → ℝ := fun α ↦ sInf { y : ℝ | (α, y) ∈ K }
    TauCeti.IsPiecewiseAffineOn v D ∧ ContinuousOn v D := by
  dsimp only
  obtain ⟨N, a, b, φ, hcov, heq⟩ := lowerEnvelope_exists_Icc_cover S
  have hpwl : TauCeti.IsPiecewiseAffineOn _ _ := isPiecewiseAffineOn_of_Icc_cover a b φ hcov heq
  exact ⟨hpwl, hpwl.continuousOn⟩

/-- **Parametric two-level bounded polyhedral continuity and piecewise-affinity**:
given a bounded polyhedron `P = { (α, x) : ℝ × (n → ℝ) | ∀ i, F i (α, x) ≤ rhs i }` and linear
objectives `obj₁ obj₂ : (n → ℝ) →ₗ[ℝ] ℝ`, the two-level optimal value
`E α = sInf { obj₂ x | (α, x) ∈ P ∧ obj₁ x = sInf { obj₁ x' | (α, x') ∈ P } }`
is piecewise affine (`TauCeti.IsPiecewiseAffineOn`) and continuous on
`D = { α | ∃ x, (α, x) ∈ P }`. -/
theorem twoLevelPolyhedral_isPiecewiseAffineOn_and_continuousOn
    {n ι : Type*} [Finite n] [Finite ι]
    (F : ι → (ℝ × (n → ℝ)) →ₗ[ℝ] ℝ) (rhs : ι → ℝ)
    (obj₁ obj₂ : (n → ℝ) →ₗ[ℝ] ℝ)
    (hbdd : Bornology.IsBounded { z : ℝ × (n → ℝ) | ∀ i, F i z ≤ rhs i }) :
    let P : Set (ℝ × (n → ℝ)) := { z | ∀ i, F i z ≤ rhs i }
    let D : Set ℝ := { α | ∃ x, (α, x) ∈ P }
    let v : ℝ → ℝ := fun α ↦ sInf { y | ∃ x, (α, x) ∈ P ∧ obj₁ x = y }
    let E : ℝ → ℝ := fun α ↦ sInf { y | ∃ x, (α, x) ∈ P ∧ obj₁ x = v α ∧ obj₂ x = y }
    TauCeti.IsPiecewiseAffineOn E D ∧ ContinuousOn E D := by
  classical
  have := Fintype.ofFinite n
  have := Fintype.ofFinite ι
  dsimp only
  let P : Set (ℝ × (n → ℝ)) := { z | ∀ i, F i z ≤ rhs i }
  let D : Set ℝ := { α | ∃ x, (α, x) ∈ P }
  let v : ℝ → ℝ := fun α ↦ sInf { y | ∃ x, (α, x) ∈ P ∧ obj₁ x = y }
  let E : ℝ → ℝ := fun α ↦ sInf { y | ∃ x, (α, x) ∈ P ∧ obj₁ x = v α ∧ obj₂ x = y }
  obtain ⟨S, hPS⟩ := TauCeti.isConvexPolyhedron_and_isBounded_iff_convexHull.mp
    ⟨isConvexPolyhedron_setOf_linearMap_le F rhs, hbdd⟩
  let π₁ : (ℝ × (n → ℝ)) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ (z.1, obj₁ z.2)
      map_add' := fun a b ↦ by simp [map_add]
      map_smul' := fun r a ↦ by simp [map_smul] }
  let S₁ : Finset (ℝ × ℝ) := S.image π₁
  have hconv₁ : convexHull ℝ (S₁ : Set (ℝ × ℝ)) = π₁ '' P := by
    dsimp only [S₁, P]; rw [hPS, Finset.coe_image, ← LinearMap.image_convexHull]
  have hD_eq : D = { α | ∃ y, (α, y) ∈ convexHull ℝ (S₁ : Set (ℝ × ℝ)) } := by
    ext α; rw [hconv₁]; constructor
    · rintro ⟨x, hx⟩; exact ⟨obj₁ x, (α, x), hx, rfl⟩
    · rintro ⟨y, ⟨α', x⟩, hx, heq⟩
      have hα : α' = α := congrArg Prod.fst heq
      subst hα; exact ⟨x, hx⟩
  have hv_eq : ∀ α, v α = sInf { y | (α, y) ∈ convexHull ℝ (S₁ : Set (ℝ × ℝ)) } := fun α ↦ by
    refine congrArg sInf (Set.ext fun y ↦ ?_)
    rw [hconv₁]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(α, x), hx, rfl⟩
    · rintro ⟨⟨α', x⟩, hx, heq⟩
      have hα : α' = α := congrArg Prod.fst heq
      have hy : obj₁ x = y := congrArg Prod.snd heq
      subst hα; exact ⟨x, hx, hy⟩
  obtain ⟨K₁, a₁, b₁, φ₁, hcov₁, hφ₁⟩ := lowerEnvelope_exists_Icc_cover S₁
  have hv_attain : ∀ α ∈ D, ∀ y, (α, y) ∈ convexHull ℝ (S₁ : Set (ℝ × ℝ)) → v α ≤ y := by
    have hatt := (lowerEnvelope_convexOn_and_closed (S := S₁)).2
    intro α hα y hy
    rw [hv_eq α]
    exact (hatt α (hD_eq ▸ hα)).2 y hy
  -- On each interval `[a₁ k, b₁ k]`, `v` is affine (`φ₁ k`), so the optimal-face slice is a
  -- bounded polyhedron and its `obj₂` lower envelope admits a finite `Icc` affine cover.
  have hsub_pwl : ∀ k : Fin K₁,
      ∃ (Mk : ℕ) (ak bk : Fin Mk → ℝ) (φk : Fin Mk → ℝ →ᵃ[ℝ] ℝ),
        (D ∩ Set.Icc (a₁ k) (b₁ k)) ⊆ (⋃ j, Set.Icc (ak j) (bk j)) ∧
          ∀ j, Set.EqOn E (φk j) ((D ∩ Set.Icc (a₁ k) (b₁ k)) ∩ Set.Icc (ak j) (bk j)) :=
    fun k ↦ by
    let φk := φ₁ k
    let slope_k : ℝ := φk 1 - φk 0
    let const_k : ℝ := φk 0
    have hφk_formula : ∀ α : ℝ, φk α = slope_k * α + const_k := fun α ↦ by
      have h' : φk ((1 - α) • (0 : ℝ) + α • (1 : ℝ)) = (1 - α) • φk 0 + α • φk 1 := by
        simpa [AffineMap.lineMap_apply_module] using φk.apply_lineMap (0 : ℝ) (1 : ℝ) α
      have h01 : (1 - α) • (0 : ℝ) + α • (1 : ℝ) = α := by simp [smul_eq_mul]
      rw [h01] at h'
      simp only [slope_k, const_k, smul_eq_mul] at h' ⊢
      linarith
    -- Define linear constraints for
    -- `P_k = { z ∈ P | a₁ k ≤ z.1 ∧ z.1 ≤ b₁ k ∧ obj₁ z.2 ≤ φk z.1 }`.
    let Fk : (ι ⊕ Fin 3) → (ℝ × (n → ℝ)) →ₗ[ℝ] ℝ := Sum.elim F fun r ↦
      match r with
      | 0 => -(LinearMap.fst ℝ ℝ (n → ℝ))
      | 1 => LinearMap.fst ℝ ℝ (n → ℝ)
      | 2 => obj₁.comp (LinearMap.snd ℝ ℝ (n → ℝ)) - slope_k • LinearMap.fst ℝ ℝ (n → ℝ)
    let rhsk : (ι ⊕ Fin 3) → ℝ := Sum.elim rhs fun r ↦
      match r with
      | 0 => -(a₁ k)
      | 1 => b₁ k
      | 2 => const_k
    let Pk : Set (ℝ × (n → ℝ)) := { z | ∀ i, Fk i z ≤ rhsk i }
    have hPk_sub : Pk ⊆ P := fun z hz i ↦ by simpa [Fk, rhsk] using hz (.inl i)
    have hPk_bdd : Bornology.IsBounded Pk := hbdd.subset hPk_sub
    obtain ⟨Sk, hPkSk⟩ := TauCeti.isConvexPolyhedron_and_isBounded_iff_convexHull.mp
      ⟨isConvexPolyhedron_setOf_linearMap_le Fk rhsk, hPk_bdd⟩
    let π₂ : (ℝ × (n → ℝ)) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun z ↦ (z.1, obj₂ z.2)
        map_add' := fun a b ↦ by simp [map_add]
        map_smul' := fun r a ↦ by simp [map_smul] }
    let Sk₂ : Finset (ℝ × ℝ) := Sk.image π₂
    have hconv₂ : convexHull ℝ (Sk₂ : Set (ℝ × ℝ)) = π₂ '' Pk := by
      dsimp only [Sk₂, Pk]; rw [hPkSk, Finset.coe_image, ← LinearMap.image_convexHull]
    have hDk_eq : D ∩ Set.Icc (a₁ k) (b₁ k) =
        { α | ∃ y, (α, y) ∈ convexHull ℝ (Sk₂ : Set (ℝ × ℝ)) } := by
      ext α
      constructor
      · rintro ⟨hαD, hαI⟩
        have hv_mem : (α, v α) ∈ convexHull ℝ (S₁ : Set (ℝ × ℝ)) := by
          rw [hv_eq α]; exact (lowerEnvelope_convexOn_and_closed (S := S₁)).2 α (hD_eq ▸ hαD) |>.1
        rw [hconv₁] at hv_mem
        obtain ⟨⟨α', x⟩, hxP, heq⟩ := hv_mem
        have hα' : α' = α := congrArg Prod.fst heq
        have hx_obj : obj₁ x = v α := congrArg Prod.snd heq
        rw [hα'] at hxP
        have hvφ : v α = φk α := by simpa [hv_eq] using hφ₁ k ⟨hD_eq ▸ hαD, hαI⟩
        have hxPk : (α, x) ∈ Pk := by
          rintro (i | r)
          · exact hxP i
          · fin_cases r
            · simpa [Fk, rhsk] using hαI.1
            · simpa [Fk, rhsk] using hαI.2
            · simp only [Fk, rhsk, Sum.elim_inr, LinearMap.sub_apply, LinearMap.comp_apply,
                LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul]
              linarith [hx_obj, hvφ, hφk_formula α]
        rw [hconv₂]; exact ⟨obj₂ x, (α, x), hxPk, rfl⟩
      · rintro ⟨y, hy⟩
        rw [hconv₂] at hy
        obtain ⟨⟨α', x⟩, hxPk, heq⟩ := hy
        have hα' : α' = α := congrArg Prod.fst heq
        rw [hα'] at hxPk
        have hx0 : a₁ k ≤ α := by simpa [Fk, rhsk] using hxPk (.inr 0)
        have hx1 : α ≤ b₁ k := by simpa [Fk, rhsk] using hxPk (.inr 1)
        exact ⟨⟨x, hPk_sub hxPk⟩, hx0, hx1⟩
    have hE_eq : ∀ α ∈ D ∩ Set.Icc (a₁ k) (b₁ k),
        E α = sInf { y | (α, y) ∈ convexHull ℝ (Sk₂ : Set (ℝ × ℝ)) } := fun α ⟨hαD, hαI⟩ ↦ by
      refine congrArg sInf (Set.ext fun y ↦ ?_)
      rw [hconv₂]; constructor
      · rintro ⟨x, hxP, hobj1, rfl⟩
        have hvφ : v α = φk α := by simpa [hv_eq] using hφ₁ k ⟨hD_eq ▸ hαD, hαI⟩
        have hxPk : (α, x) ∈ Pk := by
          rintro (i | r)
          · exact hxP i
          · fin_cases r
            · simpa [Fk, rhsk] using hαI.1
            · simpa [Fk, rhsk] using hαI.2
            · simp only [Fk, rhsk, Sum.elim_inr, LinearMap.sub_apply, LinearMap.comp_apply,
                LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul]
              linarith [hobj1, hvφ, hφk_formula α]
        exact ⟨(α, x), hxPk, rfl⟩
      · rintro ⟨⟨α', x⟩, hxPk, heq⟩
        have hα' : α' = α := congrArg Prod.fst heq
        have hy : obj₂ x = y := congrArg Prod.snd heq
        rw [hα'] at hxPk
        have hxP : (α, x) ∈ P := hPk_sub hxPk
        have hv_le : v α ≤ obj₁ x := by
          apply hv_attain α hαD
          rw [hconv₁]; exact ⟨(α, x), hxP, rfl⟩
        have hvφ : v α = φk α := by simpa [hv_eq] using hφ₁ k ⟨hD_eq ▸ hαD, hαI⟩
        have hle_φ : obj₁ x ≤ φk α := by
          have h2 := hxPk (.inr 2)
          simp only [Fk, rhsk, Sum.elim_inr, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul] at h2
          linarith [hφk_formula α]
        exact ⟨x, hxP, le_antisymm (hle_φ.trans_eq hvφ.symm) hv_le, hy⟩
    obtain ⟨Mk, ak, bk, φk', hcovk, hφk'⟩ := lowerEnvelope_exists_Icc_cover Sk₂
    refine ⟨Mk, fun j ↦ max (a₁ k) (ak j), fun j ↦ min (b₁ k) (bk j), φk', ?_, ?_⟩
    · intro α hα
      have hmem := hcovk (hDk_eq ▸ hα)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨j, ⟨max_le hα.2.1 hj.1, le_min hα.2.2 hj.2⟩⟩
    · intro j α ⟨hαD, hI⟩
      have hα_k : α ∈ D ∩ Set.Icc (a₁ k) (b₁ k) := hαD
      have hα_j : α ∈ { α | ∃ y, (α, y) ∈ convexHull ℝ (Sk₂ : Set (ℝ × ℝ)) } ∩
          Set.Icc (ak j) (bk j) :=
        ⟨hDk_eq ▸ hα_k, ⟨(le_max_right _ _).trans hI.1, hI.2.trans (min_le_right _ _)⟩⟩
      rw [hE_eq α hα_k]
      exact hφk' j hα_j
  -- Glue the `Fin K₁` piecewise-affine covers into one `Fin (Σ k, Fin (Mk k))` cover.
  choose Mk ak bk φk hcovk hφk using hsub_pwl
  let e : (Σ k : Fin K₁, Fin (Mk k)) ≃ Fin (Fintype.card (Σ k : Fin K₁, Fin (Mk k))) :=
    Fintype.equivFin _
  have hpwl_E : TauCeti.IsPiecewiseAffineOn E D := by
    refine isPiecewiseAffineOn_of_Icc_cover
      (fun idx ↦ max (a₁ (e.symm idx).1) (ak (e.symm idx).1 (e.symm idx).2))
      (fun idx ↦ min (b₁ (e.symm idx).1) (bk (e.symm idx).1 (e.symm idx).2))
      (fun idx ↦ φk (e.symm idx).1 (e.symm idx).2) ?_ ?_
    · intro α hα
      have h1 := hcov₁ (hD_eq ▸ hα)
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h1
      have h2 := hcovk k ⟨hα, hk⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h2
      refine Set.mem_iUnion.mpr ⟨e ⟨k, j⟩, ?_⟩
      change max (a₁ (e.symm (e ⟨k, j⟩)).1) (ak (e.symm (e ⟨k, j⟩)).1 (e.symm (e ⟨k, j⟩)).2) ≤ α ∧
        α ≤ min (b₁ (e.symm (e ⟨k, j⟩)).1) (bk (e.symm (e ⟨k, j⟩)).1 (e.symm (e ⟨k, j⟩)).2)
      rw [e.symm_apply_apply]
      exact ⟨max_le hk.1 hj.1, le_min hk.2 hj.2⟩
    · intro idx α ⟨hαD, hI⟩
      let k := (e.symm idx).1
      let j := (e.symm idx).2
      have hk : α ∈ Set.Icc (a₁ k) (b₁ k) :=
        ⟨(le_max_left _ _).trans hI.1, hI.2.trans (min_le_left _ _)⟩
      have hj : α ∈ Set.Icc (ak k j) (bk k j) :=
        ⟨(le_max_right _ _).trans hI.1, hI.2.trans (min_le_right _ _)⟩
      exact hφk k j ⟨⟨hαD, hk⟩, hj⟩
  exact ⟨hpwl_E, hpwl_E.continuousOn⟩

end BoundedPolyhedralPWL

end LinearProgramming
