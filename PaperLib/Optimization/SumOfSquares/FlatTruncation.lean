module

public import PaperLib.Optimization.SumOfSquares.SOSConvex

/-!
# Localizing Matrices, Flat Moment Truncation, and Curto–Fialkow Atom Extraction

This module develops the truncated moment-matrix and localizing-matrix theory underlying Lasserre's
moment–SOS hierarchy and the Curto–Fialkow flat extension / flat truncation theorem over `ℝ`:

1. **Half-degree ceiling and localizing matrices**: `polyHalfDegree p = (p.totalDegree + 1) / 2`
   and `localizingMatrix d g L` with `(α, β)`-entry `L (g * X^(α + β))`, together with linearity,
   symmetry, trace duality `L (g * gramPoly Q) = (Q * localizingMatrix d g L).trace`, quadratic
   forms, `posSemidef_localizingMatrix_iff`, and rank-one point-evaluation formulas.
2. **Flatness of truncated moment matrices**: `IsFlatMomentMatrix d k L` asserting `1 ≤ k`,
   `k ≤ d`, and `(momentMatrix d L).rank = (momentMatrix (d - k) L).rank`, principal-submatrix rank
   monotonicity (`rank_momentMatrix_mono`), intermediate rank constancy, and step-one flatness.
3. **Curto–Fialkow flat truncation and semialgebraic support localization**: for
   `(momentMatrix d L).PosSemidef` and `IsFlatMomentMatrix d k L`,
   `exists_atomic_rep_of_isFlatMomentMatrix` constructs `r = (momentMatrix d L).rank` pairwise
   distinct atoms `pts`, strictly positive weights `w` with `∑ i, w i = L 1`, linear
   independence of `monomialVec (d - k) (pts i)`, exact degree-`2d` moment representation, and
   degree-`(d - k)` Lagrange interpolants, yielding inequality and equality support localization
   (`eval_nonneg_of_posSemidef_localizingMatrix`, `eval_eq_zero_of_forall_mul_eq_zero`).
4. **Nontrivial `Fin 2` witnesses**: a rank-2 flat atomic functional satisfying
   `IsFlatMomentMatrix 2 1` and a rank-2 PSD non-flat truncated functional refuting it.

## Main declarations

- `polyHalfDegree`, `polyHalfDegree_le_iff`, `localizingMatrix`,
  `rieszLinearMap_mul_gramPoly_eq_trace_mul`, `dotProduct_localizingMatrix_mulVec`,
  `posSemidef_localizingMatrix_iff`, `localizingMatrix_eval_eq_smul_vecMulVec`,
  `posSemidef_localizingMatrix_eval_of_nonneg`.
- `IsFlatMomentMatrix`, `rank_momentMatrix_mono`, `IsFlatMomentMatrix.rank_eq_of_le`,
  `IsFlatMomentMatrix.one`.
- `one_le_rank_momentMatrix_of_map_one`, `exists_atomic_rep_of_isFlatMomentMatrix`,
  `momentMatrix_eq_sum_eval_of_forall_eq`, `eval_nonneg_of_posSemidef_localizingMatrix`,
  `eval_eq_zero_of_forall_mul_eq_zero`, `forall_mul_eq_zero_iff_monomial`.
- `isFlatMomentMatrix_two_atoms_fin2`, `not_isFlatMomentMatrix_nonflat_psd_fin2`.

## References

* Rui Soares Barbosa, Tom Douce, Pierre-Emmanuel Emeriau, Elham Kashefi, Shane Mansfield,
  *Continuous-variable nonlocality and contextuality*, arXiv:1905.08267 (2019) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix RealInnerProductSpace

namespace Optimization.SumOfSquares

/-! ### Half-degree ceiling and localizing matrices -/

section HalfDegreeAndLocalizingBasic

variable {σ : Type*}

/-- The half-degree ceiling `⌈deg(p) / 2⌉ = (p.totalDegree + 1) / 2` of a real multivariate
polynomial `p : MvPolynomial σ ℝ`. -/
noncomputable def polyHalfDegree (p : MvPolynomial σ ℝ) : ℕ := (p.totalDegree + 1) / 2

/-- Definitional formula for `Optimization.SumOfSquares.polyHalfDegree`. -/
theorem polyHalfDegree_def (p : MvPolynomial σ ℝ) :
    polyHalfDegree p = (p.totalDegree + 1) / 2 := rfl

@[simp] theorem polyHalfDegree_zero : polyHalfDegree (0 : MvPolynomial σ ℝ) = 0 := by
  simp [polyHalfDegree_def]

@[simp] theorem polyHalfDegree_one : polyHalfDegree (1 : MvPolynomial σ ℝ) = 0 := by
  simp [polyHalfDegree_def]

@[simp] theorem polyHalfDegree_C (r : ℝ) : polyHalfDegree (C r : MvPolynomial σ ℝ) = 0 := by
  simp [polyHalfDegree_def]

/-- Every polynomial satisfies `p.totalDegree ≤ 2 * polyHalfDegree p`. -/
theorem totalDegree_le_two_mul_polyHalfDegree (p : MvPolynomial σ ℝ) :
    p.totalDegree ≤ 2 * polyHalfDegree p := by rw [polyHalfDegree_def]; omega

/-- A polynomial has half-degree ceiling at most `k` iff its total degree is at most `2 * k`. -/
theorem polyHalfDegree_le_iff {p : MvPolynomial σ ℝ} {k : ℕ} :
    polyHalfDegree p ≤ k ↔ p.totalDegree ≤ 2 * k := by rw [polyHalfDegree_def]; omega

/-- The order-`d` localizing matrix `M_d(g L)` associated to a polynomial `g : MvPolynomial σ ℝ`
and linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ`, with `(α, β)`-entry
`L (g * monomial (α + β) 1)`. -/
noncomputable def localizingMatrix (d : ℕ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ :=
  Matrix.of fun α β ↦ L (g * monomial (α.val + β.val) 1)

/-- Definitional formula for `Optimization.SumOfSquares.localizingMatrix`. -/
theorem localizingMatrix_def (d : ℕ) (g : MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingMatrix d g L = Matrix.of fun α β ↦ L (g * monomial (α.val + β.val) 1) := rfl

@[simp, grind =] lemma localizingMatrix_apply (d : ℕ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (α β : BoundedDegreeIndex σ d) :
    localizingMatrix d g L α β = L (g * monomial (α.val + β.val) 1) := rfl

@[simp] theorem localizingMatrix_one (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingMatrix d 1 L = momentMatrix d L := by ext α β; simp

@[simp] theorem localizingMatrix_zero_poly (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingMatrix d 0 L = 0 := by ext α β; simp

@[simp] theorem localizingMatrix_zero_map (d : ℕ) (g : MvPolynomial σ ℝ) :
    localizingMatrix d g (0 : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) = 0 := by ext α β; simp

/-- `Optimization.SumOfSquares.localizingMatrix` is additive in the polynomial `g`. -/
theorem localizingMatrix_add_poly (d : ℕ) (g₁ g₂ : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingMatrix d (g₁ + g₂) L = localizingMatrix d g₁ L + localizingMatrix d g₂ L := by
  ext α β; simp [add_mul]

/-- `Optimization.SumOfSquares.localizingMatrix` is homogeneous in the polynomial `g`. -/
theorem localizingMatrix_smul_poly (d : ℕ) (c : ℝ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingMatrix d (c • g) L = c • localizingMatrix d g L := by ext α β; simp

/-- `Optimization.SumOfSquares.localizingMatrix` is additive in the Riesz functional `L`. -/
theorem localizingMatrix_add_map (d : ℕ) (g : MvPolynomial σ ℝ)
    (L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingMatrix d g (L₁ + L₂) = localizingMatrix d g L₁ + localizingMatrix d g L₂ := by
  ext α β; simp

/-- `Optimization.SumOfSquares.localizingMatrix` is homogeneous in the Riesz functional `L`. -/
theorem localizingMatrix_smul_map (d : ℕ) (g : MvPolynomial σ ℝ) (c : ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingMatrix d g (c • L) = c • localizingMatrix d g L := by ext α β; simp

/-- Every localizing matrix `localizingMatrix d g L` is symmetric. -/
theorem localizingMatrix_isSymm (d : ℕ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : (localizingMatrix d g L).IsSymm := by
  ext α β; simp only [Matrix.transpose_apply, localizingMatrix_apply, add_comm β.val α.val]

/-- Every localizing matrix `localizingMatrix d g L` is Hermitian (real symmetric). -/
theorem localizingMatrix_isHermitian (d : ℕ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : (localizingMatrix d g L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (localizingMatrix_isSymm d g L)

private lemma eq_zero_of_degree_eq_zero {α : σ →₀ ℕ} (hdeg : α.degree = 0) : α = 0 := by
  ext s; by_cases hs : α s = 0
  · exact hs
  · have hle : α s ≤ α.degree :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
    omega

private lemma exists_peel_exponent {m : ℕ} {α : σ →₀ ℕ} (hdeg : α.degree = m + 1) :
    ∃ (s : σ) (β : σ →₀ ℕ), Finsupp.single s 1 + β = α ∧ β.degree = m := by
  classical
  have hne : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; exact Nat.zero_ne_add_one m hdeg
  obtain ⟨s, hs⟩ : ∃ s : σ, α s ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : Finsupp.single s 1 + (α - Finsupp.single s 1) = α := by
    ext t; by_cases hts : t = s
    · subst hts; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hts]
  have h := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single, hdeg] at h
  exact ⟨s, α - Finsupp.single s 1, hadd, by omega⟩

private lemma exists_add_of_degree_le_two_mul {d : ℕ} :
    ∀ m : ℕ, ∀ α : σ →₀ ℕ, α.degree = m → m ≤ 2 * d →
      ∃ β γ : σ →₀ ℕ, α = β + γ ∧ β.degree ≤ d ∧ γ.degree ≤ d := by
  intro m; induction m with
  | zero => intro α hdeg _; exact ⟨0, 0, by simp [eq_zero_of_degree_eq_zero hdeg], by simp, by simp⟩
  | succ m ih =>
    intro α hdeg hle
    obtain ⟨s, α', hadd, hdeg'⟩ := exists_peel_exponent hdeg
    obtain ⟨β, γ, hEq, hβ, hγ⟩ := ih α' hdeg' (by omega)
    have hsum : β.degree + γ.degree = m := by rw [← map_add, ← hEq, hdeg']
    by_cases hβlt : β.degree < d
    · exact ⟨β + Finsupp.single s 1, γ, by rw [← hadd, hEq]; abel,
        by rw [map_add, Finsupp.degree_single]; omega, hγ⟩
    · exact ⟨β, γ + Finsupp.single s 1, by rw [← hadd, hEq]; abel,
        hβ, by rw [map_add, Finsupp.degree_single]; omega⟩

private lemma totalDegree_X_mul_le {p : MvPolynomial σ ℝ} {m : ℕ} (s : σ)
    (hp : p.totalDegree ≤ m) : (X s * p).totalDegree ≤ m + 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)

private lemma totalDegree_sub_le_of_le {p q : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ m) : (p - q).totalDegree ≤ m := by
  rw [sub_eq_add_neg]; refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
  exact (show (-q).totalDegree ≤ q.totalDegree by
    rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q).trans hq

private def boundedDegreeIndexCast {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    BoundedDegreeIndex σ d₁ → BoundedDegreeIndex σ d₂ := fun α ↦ ⟨α.val, α.property.trans hd⟩

private lemma momentMatrix_submatrix_eq {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentMatrix d₂ L).submatrix (boundedDegreeIndexCast hd) (boundedDegreeIndexCast hd) =
      momentMatrix d₁ L := by ext α β; rfl

private lemma poly_eq_sum_coeff_smul_monomial (p : MvPolynomial σ ℝ) :
    p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ) := by
  conv_lhs => rw [p.as_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]

end HalfDegreeAndLocalizingBasic

section LocalizingFintype

variable {σ : Type*} [Fintype σ]

private lemma totalDegree_sum_boundedDegreeIndex_le {d : ℕ} (c : BoundedDegreeIndex σ d → ℝ) :
    (∑ α : BoundedDegreeIndex σ d, C (c α) * monomial α.val (1 : ℝ)).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun α _ ↦ ?_)
  exact (totalDegree_mul _ _).trans <| by
    rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le α.val 1).trans α.property

/-- **Localizing Riesz–Frobenius trace duality**: applying `L` to `g * gramPoly Q` equals the
matrix trace `(Q * localizingMatrix d g L).trace`. -/
theorem rieszLinearMap_mul_gramPoly_eq_trace_mul {d : ℕ} (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ) :
    L (g * gramPoly Q) = (Q * localizingMatrix d g L).trace := by
  rw [gramPoly_def, Matrix.trace, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show g * (C (Q α β) * monomial (α.val + β.val) (1 : ℝ)) =
      Q α β • (g * monomial (β.val + α.val) 1)
    by rw [smul_eq_C_mul, add_comm β.val α.val]; ring, map_smul, smul_eq_mul,
        localizingMatrix_apply]

/-- The quadratic form `cᵀ M_d(g L) c` of the localizing matrix evaluates `L` on
`g * (∑ α, C (c α) * X^α) ^ 2`. -/
theorem dotProduct_localizingMatrix_mulVec {d : ℕ} (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (c : BoundedDegreeIndex σ d → ℝ) :
    dotProduct c ((localizingMatrix d g L).mulVec c) =
      L (g * (∑ α, C (c α) * monomial α.val 1) ^ 2) := by
  rw [← gramPoly_vecMulVec, rieszLinearMap_mul_gramPoly_eq_trace_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [localizingMatrix_apply, localizingMatrix_apply, add_comm β.val α.val]; ring

/-- The localizing matrix of a point-evaluation functional `MvPolynomial.aeval x` is the scaled
rank-one outer product `eval x g • v_d(x) v_d(x)ᵀ`. -/
theorem localizingMatrix_eval_eq_smul_vecMulVec (d : ℕ) (g : MvPolynomial σ ℝ) (x : σ → ℝ) :
    localizingMatrix d g (aeval x).toLinearMap =
      eval x g • Matrix.vecMulVec (monomialVec d x) (monomialVec d x) := by
  ext α β
  simp only [localizingMatrix_apply, AlgHom.toLinearMap_apply, aeval_eq_eval, map_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, monomialVec_mul_monomialVec]

end LocalizingFintype

section LocalizingFinite

/-- **Localizing-Matrix PSD Duality**: over finitely many variables (`[Finite σ]`), the localizing
matrix `localizingMatrix d g L` is positive semidefinite if and only if `0 ≤ L (g * p)` for every
bounded-degree sum of squares `p` of half-degree at most `d`. -/
theorem posSemidef_localizingMatrix_iff {σ : Type*} [Finite σ] {d : ℕ}
    {g : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    (localizingMatrix d g L).PosSemidef ↔ ∀ p, IsBoundedDegreeSOS d p → 0 ≤ L (g * p) := by
  cases nonempty_fintype σ
  refine ⟨fun hM p hp ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := isBoundedDegreeSOS_iff_exists_posSemidef.mp hp
    rw [rieszLinearMap_mul_gramPoly_eq_trace_mul]; exact hQ.trace_mul_nonneg hM
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (localizingMatrix_isHermitian d g L)
      fun c ↦ ?_
    rw [star_trivial, dotProduct_localizingMatrix_mulVec]
    exact hL _ (isBoundedDegreeSOS_sq (totalDegree_sum_boundedDegreeIndex_le c))

/-- If `0 ≤ eval x g`, then the point-evaluation localizing matrix
`localizingMatrix d g (aeval x).toLinearMap` is positive semidefinite. -/
theorem posSemidef_localizingMatrix_eval_of_nonneg {σ : Type*} [Finite σ] (d : ℕ)
    {g : MvPolynomial σ ℝ} {x : σ → ℝ} (hg : 0 ≤ eval x g) :
    (localizingMatrix d g (aeval x).toLinearMap).PosSemidef := by
  cases nonempty_fintype σ; rw [localizingMatrix_eval_eq_smul_vecMulVec]
  exact (by simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (monomialVec d x) :
    (Matrix.vecMulVec (monomialVec d x) (monomialVec d x)).PosSemidef).smul hg

end LocalizingFinite

/-! ### Flatness of truncated moment matrices -/

section Flatness

variable {σ : Type*}

/-- The flatness condition `IsFlatMomentMatrix d k L` for a truncated moment matrix of order `d`
and shift `k`: `1 ≤ k`, `k ≤ d`, and `rank M_d(L) = rank M_{d - k}(L)`. -/
def IsFlatMomentMatrix (d k : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  1 ≤ k ∧ k ≤ d ∧ (momentMatrix d L).rank = (momentMatrix (d - k) L).rank

/-- Definitional formula for `Optimization.SumOfSquares.IsFlatMomentMatrix`. -/
theorem isFlatMomentMatrix_def (d k : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsFlatMomentMatrix d k L =
      (1 ≤ k ∧ k ≤ d ∧ (momentMatrix d L).rank = (momentMatrix (d - k) L).rank) := rfl

@[simp, grind =] theorem isFlatMomentMatrix_iff {d k : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsFlatMomentMatrix d k L ↔
      1 ≤ k ∧ k ≤ d ∧ (momentMatrix d L).rank = (momentMatrix (d - k) L).rank := Iff.rfl

/-- Monotonicity of truncated moment matrix rank with respect to truncation order `d₁ ≤ d₂`. -/
theorem rank_momentMatrix_mono [Finite σ] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    (momentMatrix d₁ L).rank ≤ (momentMatrix d₂ L).rank := by
  cases nonempty_fintype σ
  rw [← momentMatrix_submatrix_eq hd L]; exact Matrix.rank_submatrix_le (momentMatrix d₂ L) _ _

/-- Under `IsFlatMomentMatrix d k L`, every intermediate moment matrix `momentMatrix t L` with
`d - k ≤ t ≤ d` has the same rank as `momentMatrix (d - k) L`. -/
theorem IsFlatMomentMatrix.rank_eq_of_le [Finite σ] {d k t : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hflat : IsFlatMomentMatrix d k L) (ht1 : d - k ≤ t) (ht2 : t ≤ d) :
    (momentMatrix t L).rank = (momentMatrix (d - k) L).rank :=
  le_antisymm ((rank_momentMatrix_mono ht2).trans_eq hflat.2.2) (rank_momentMatrix_mono ht1)

/-- Any flat moment matrix of shift `k ≥ 1` is in particular step-one flat
(`IsFlatMomentMatrix d 1 L`). -/
theorem IsFlatMomentMatrix.one [Finite σ] {d k : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hflat : IsFlatMomentMatrix d k L) : IsFlatMomentMatrix d 1 L :=
  ⟨le_rfl, hflat.1.trans hflat.2.1,
    hflat.2.2.trans (hflat.rank_eq_of_le (Nat.sub_le_sub_left hflat.1 d) (Nat.sub_le d 1)).symm⟩

end Flatness

/-! ### Simultaneous orthonormal diagonalization and Curto–Fialkow flat truncation -/

section SimultaneousDiagonalization

private theorem exists_orthonormalBasis_simultaneous_eigenvectors_aux {σ : Type*} :
    ∀ m : ℕ, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
      (T : σ → H →ₗ[ℝ] H), Module.finrank ℝ H = m →
      (∀ s, (T s).IsSymmetric) → (∀ s t, (T s).comp (T t) = (T t).comp (T s)) →
      ∃ (b : OrthonormalBasis (Fin m) ℝ H) (Λ : Fin m → σ → ℝ),
        ∀ i s, T s (b i) = Λ i s • b i := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H _ _ _ T hm hsym hcomm
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨(stdOrthonormalBasis ℝ H).reindex (finCongr hm), fun i ↦ Fin.elim0 i, fun i ↦ i.elim0⟩
    · by_cases hall : ∀ s : σ, ∃ μ : ℝ, T s = μ • LinearMap.id
      · choose μ hμ using hall
        exact ⟨(stdOrthonormalBasis ℝ H).reindex (finCongr hm), fun _ s ↦ μ s,
          fun i s ↦ by rw [hμ s]; rfl⟩
      · push Not at hall; obtain ⟨s₀, hs₀⟩ := hall
        have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        let lam : ℝ := (hsym s₀).eigenvalues hm ⟨0, hmpos⟩
        let W : Submodule ℝ H := Module.End.eigenspace (T s₀) lam
        obtain ⟨w₀, hw₀, hw₀ne⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot ((hsym s₀).hasEigenvalue_eigenvalues hm ⟨0, hmpos⟩)
        have hW_pos : 0 < Module.finrank ℝ W :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨w₀, hw₀⟩, 0, fun h ↦ hw₀ne (congrArg Subtype.val h)⟩⟩
        have hW_lt : Module.finrank ℝ W < m := hm ▸ Submodule.finrank_lt fun htop ↦
          hs₀ lam <| LinearMap.ext fun x ↦ by
            simpa [W, Module.End.mem_eigenspace_iff] using (htop ▸ Submodule.mem_top : x ∈ W)
        have hsum_dim : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = m :=
          hm ▸ W.finrank_add_finrank_orthogonal
        have hW_inv : ∀ s : σ, ∀ x ∈ W, T s x ∈ W := fun s x hx ↦ by
          rw [Module.End.mem_eigenspace_iff] at hx ⊢
          calc T s₀ (T s x) = ((T s).comp (T s₀)) x := by rw [← hcomm s₀ s]; rfl
            _ = lam • T s x := by rw [LinearMap.comp_apply, hx, map_smul]
        have hWperp_inv : ∀ s : σ, ∀ x ∈ Wᗮ, T s x ∈ Wᗮ := fun s x hx ↦
          (Submodule.mem_orthogonal W _).mpr fun u hu ↦ by
            rw [← hsym s u x]; exact (Submodule.mem_orthogonal W _).mp hx _ (hW_inv s u hu)
        let TW : σ → W →ₗ[ℝ] W := fun s ↦ (T s).restrict (hW_inv s)
        let TWp : σ → Wᗮ →ₗ[ℝ] Wᗮ := fun s ↦ (T s).restrict (hWperp_inv s)
        have hcomm_res : ∀ (U : Submodule ℝ H) (hU : ∀ s x, x ∈ U → T s x ∈ U) s t,
            ((T s).restrict (hU s)).comp ((T t).restrict (hU t)) =
              ((T t).restrict (hU t)).comp ((T s).restrict (hU s)) := fun _ _ s t ↦
          LinearMap.ext fun u ↦ Subtype.ext (congrArg (fun f : H →ₗ[ℝ] H ↦ f u.val) (hcomm s t))
        obtain ⟨b₁, Λ₁, hb₁⟩ :=
            ih (Module.finrank ℝ W) hW_lt TW rfl (fun s u v ↦ hsym s u.val v.val)
          (hcomm_res W hW_inv)
        obtain ⟨b₂, Λ₂, hb₂⟩ := ih (Module.finrank ℝ Wᗮ) (by omega) TWp rfl
          (fun s u v ↦ hsym s u.val v.val) (hcomm_res Wᗮ hWperp_inv)
        let e : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ) ≃ Fin m :=
          finSumFinEquiv.trans (finCongr hsum_dim)
        let v : Fin m → H := fun i ↦
          match e.symm i with | Sum.inl i₁ => (b₁ i₁ : H) | Sum.inr i₂ => (b₂ i₂ : H)
        let Λ : Fin m → σ → ℝ := fun i ↦
          match e.symm i with | Sum.inl i₁ => Λ₁ i₁ | Sum.inr i₂ => Λ₂ i₂
        have hperp : ∀ c₁ c₂, ⟪(b₁ c₁ : H), (b₂ c₂ : H)⟫ = 0 := fun c₁ c₂ ↦
          (Submodule.mem_orthogonal W _).mp (b₂ c₂).property (b₁ c₁).val (b₁ c₁).property
        have hv_orth : Orthonormal ℝ v := by
          rw [orthonormal_iff_ite]; intro i₁ i₂
          cases h1 : e.symm i₁ with
          | inl c₁ => cases h2 : e.symm i₂ with
            | inl c₂ =>
              simpa [v, h1, h2, ← e.symm.injective.eq_iff, Sum.inl.injEq] using
                (orthonormal_iff_ite.mp b₁.orthonormal) c₁ c₂
            | inr c₂ =>
              simpa [v, h1, h2, (show i₁ ≠ i₂ from fun h ↦ by rw [h, h2] at h1; simp at h1)] using
                hperp c₁ c₂
          | inr c₁ => cases h2 : e.symm i₂ with
            | inl c₂ =>
              simp only [v, h1, h2, (show i₁ ≠ i₂ from fun h ↦ by rw [h, h2] at h1; simp at h1),
                ↓reduceIte]; rw [real_inner_comm]; exact hperp c₂ c₁
            | inr c₂ =>
              simpa [v, h1, h2, ← e.symm.injective.eq_iff, Sum.inr.injEq] using
                (orthonormal_iff_ite.mp b₂.orthonormal) c₁ c₂
        have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
        let bas := basisOfOrthonormalOfCardEqFinrank hv_orth (by rw [Fintype.card_fin, hm])
        have hbas_coe : (bas : Fin m → H) = v := coe_basisOfOrthonormalOfCardEqFinrank _ _
        refine ⟨bas.toOrthonormalBasis (by rwa [hbas_coe]), Λ, fun i s ↦ ?_⟩
        rw [show bas.toOrthonormalBasis (by rwa [hbas_coe]) i = v i by
          rw [Module.Basis.coe_toOrthonormalBasis, hbas_coe]]
        cases hi : e.symm i with
        | inl c₁ => simpa [v, Λ, hi, TW] using congrArg Subtype.val (hb₁ c₁ s)
        | inr c₂ => simpa [v, Λ, hi, TWp] using congrArg Subtype.val (hb₂ c₂ s)

end SimultaneousDiagonalization

section CurtoFialkowHelpers

variable {σ : Type*}

private theorem exists_commuting_mul_operators {d k : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : MvPolynomial σ ℝ →ₗ[ℝ] H) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hinner_φ : ∀ p q : MvPolynomial σ ℝ,
      p.totalDegree ≤ d → q.totalDegree ≤ d → ⟪φ p, φ q⟫ = L (p * q))
    (hsurj_dk : ∀ x : H, ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d - k ∧ φ p = x) :
    ∃ T : σ → H →ₗ[ℝ] H,
      (∀ (s : σ) {p : MvPolynomial σ ℝ}, p.totalDegree ≤ d - 1 → T s (φ p) = φ (X s * p)) ∧
      (∀ s, (T s).IsSymmetric) ∧ (∀ s t, (T s).comp (T t) = (T t).comp (T s)) := by
  have hdk1 : d - k ≤ d - 1 := by omega
  have hshift_zero : ∀ (s : σ) {p : MvPolynomial σ ℝ},
      p.totalDegree ≤ d - 1 → φ p = 0 → φ (X s * p) = 0 := fun s p hp hφp ↦ by
    have hXp_deg : (X s * p).totalDegree ≤ d := (totalDegree_X_mul_le s hp).trans (by omega)
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    obtain ⟨q, hq, hφq⟩ := hsurj_dk (φ (X s * p))
    have hXq_deg : (X s * q).totalDegree ≤ d :=
      (totalDegree_X_mul_le s (hq.trans hdk1)).trans (by omega)
    nth_rw 2 [← hφq]
    calc ⟪φ (X s * p), φ q⟫ = L ((X s * p) * q) :=
          hinner_φ _ _ hXp_deg (hq.trans (Nat.sub_le d k))
      _ = L (p * (X s * q)) := by ring_nf
      _ = ⟪φ p, φ (X s * q)⟫ := (hinner_φ _ _ (hp.trans (Nat.sub_le d 1)) hXq_deg).symm
      _ = 0 := by rw [hφp, inner_zero_left]
  choose rep rep_deg rep_eq using hsurj_dk
  have hXrep_deg : ∀ (s : σ) (x : H), (X s * rep x).totalDegree ≤ d := fun s x ↦
    (totalDegree_X_mul_le s ((rep_deg x).trans hdk1)).trans (by omega)
  have hT_well : ∀ (s : σ) {p : MvPolynomial σ ℝ},
      p.totalDegree ≤ d - 1 → φ (X s * rep (φ p)) = φ (X s * p) := fun s p hp ↦ by
    have h0 := hshift_zero s (totalDegree_sub_le_of_le ((rep_deg (φ p)).trans hdk1) hp)
      (by rw [map_sub, rep_eq, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at h0
  let T : σ → H →ₗ[ℝ] H := fun s ↦
    { toFun := fun x ↦ φ (X s * rep x)
      map_add' := fun x₁ x₂ ↦ by
        have hdeg : (rep x₁ + rep x₂).totalDegree ≤ d - 1 :=
          (MvPolynomial.totalDegree_add _ _).trans
            (max_le ((rep_deg x₁).trans hdk1) ((rep_deg x₂).trans hdk1))
        rw [← (show φ (rep x₁ + rep x₂) = x₁ + x₂ by rw [map_add, rep_eq, rep_eq]),
          hT_well s hdeg, mul_add, map_add]
      map_smul' := fun a x ↦ by
        have hdeg : (a • rep x).totalDegree ≤ d - 1 :=
          (MvPolynomial.totalDegree_smul_le a _).trans ((rep_deg x).trans hdk1)
        rw [RingHom.id_apply, ← (show φ (a • rep x) = a • x by rw [map_smul, rep_eq]),
          hT_well s hdeg, mul_smul_comm, map_smul] }
  have hT_symm : ∀ s, (T s).IsSymmetric := fun s x₁ x₂ ↦ by
    calc ⟪T s x₁, x₂⟫ = ⟪φ (X s * rep x₁), φ (rep x₂)⟫ := by rw [rep_eq x₂]; rfl
      _ = L ((X s * rep x₁) * rep x₂) :=
          hinner_φ _ _ (hXrep_deg s x₁) ((rep_deg x₂).trans (Nat.sub_le d k))
      _ = L (rep x₁ * (X s * rep x₂)) := by ring_nf
      _ = ⟪φ (rep x₁), φ (X s * rep x₂)⟫ :=
          (hinner_φ _ _ ((rep_deg x₁).trans (Nat.sub_le d k)) (hXrep_deg s x₂)).symm
      _ = ⟪x₁, T s x₂⟫ := by rw [rep_eq x₁]; rfl
  have hT_comm : ∀ s t, (T s).comp (T t) = (T t).comp (T s) := fun s t ↦
    LinearMap.ext fun x ↦ ext_inner_right ℝ fun z ↦ by
      calc ⟪((T s).comp (T t)) x, z⟫ = ⟪T t x, T s z⟫ := hT_symm s (T t x) z
        _ = L ((X t * rep x) * (X s * rep z)) := hinner_φ _ _ (hXrep_deg t x) (hXrep_deg s z)
        _ = L ((X s * rep x) * (X t * rep z)) := by ring_nf
        _ = ⟪T s x, T t z⟫ := (hinner_φ _ _ (hXrep_deg s x) (hXrep_deg t z)).symm
        _ = ⟪((T t).comp (T s)) x, z⟫ := (hT_symm t (T s x) z).symm
  exact ⟨T, fun s _ hp ↦ hT_well s hp, hT_symm, hT_comm⟩

private theorem inner_eigenbasis_eval_poly {d r : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : MvPolynomial σ ℝ →ₗ[ℝ] H) (T : σ → H →ₗ[ℝ] H)
    (hT_apply : ∀ (s : σ) {p : MvPolynomial σ ℝ}, p.totalDegree ≤ d - 1 → T s (φ p) = φ (X s * p))
    (hT_symm : ∀ s, (T s).IsSymmetric)
    (b : Fin r → H) (pts : Fin r → σ → ℝ) (hTeig : ∀ i s, T s (b i) = pts i s • b i) :
    ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ d → ∀ i : Fin r,
      ⟪b i, φ p⟫ = eval (pts i) p * ⟪b i, φ 1⟫ := by
  have hmon : ∀ m : ℕ, ∀ α : σ →₀ ℕ, α.degree = m → m ≤ d → ∀ i : Fin r,
      ⟪b i, φ (monomial α 1)⟫ = eval (pts i) (monomial α 1) * ⟪b i, φ 1⟫ := by
    intro m; induction m with
    | zero => intro α hdeg _ i; rw [eq_zero_of_degree_eq_zero hdeg]; simp
    | succ m ih =>
      intro α hdeg hle i
      obtain ⟨s, β, hadd, hdegβ⟩ := exists_peel_exponent hdeg
      have hmon_eq : monomial α (1 : ℝ) = X s * monomial β 1 := by
        rw [X, monomial_mul_monomial, one_mul, hadd]
      have hdeg_monβ : (monomial β (1 : ℝ)).totalDegree ≤ d - 1 :=
        (totalDegree_monomial_le β 1).trans (show β.degree ≤ d - 1 by omega)
      calc ⟪b i, φ (monomial α 1)⟫
          = ⟪T s (b i), φ (monomial β 1)⟫ := by rw [hmon_eq, ← hT_apply s hdeg_monβ, hT_symm s]
        _ = pts i s * (eval (pts i) (monomial β 1) * ⟪b i, φ 1⟫) := by
              rw [hTeig i s, real_inner_smul_left, ih β hdegβ (by omega) i]
        _ = eval (pts i) (monomial α 1) * ⟪b i, φ 1⟫ := by
              rw [hmon_eq, map_mul, eval_X, mul_assoc]
  intro p hp i
  conv_lhs => rw [poly_eq_sum_coeff_smul_monomial p, map_sum, inner_sum]
  conv_rhs => rw [poly_eq_sum_coeff_smul_monomial p, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [map_smul, real_inner_smul_right,
    hmon α.degree α rfl ((MvPolynomial.le_totalDegree hα).trans hp) i,
    smul_eq_C_mul, map_mul, eval_C, mul_assoc]

end CurtoFialkowHelpers

section CurtoFialkow

variable {σ : Type*} [Fintype σ]

private noncomputable def polyOfCoeffs (d : ℕ) (c : BoundedDegreeIndex σ d → ℝ) :
    MvPolynomial σ ℝ := ∑ α : BoundedDegreeIndex σ d, C (c α) * monomial α.val 1

private noncomputable def coeffsOfPolyLin (d : ℕ) :
    MvPolynomial σ ℝ →ₗ[ℝ] (BoundedDegreeIndex σ d → ℝ) where
  toFun p α := p.coeff α.val
  map_add' _ _ := by ext α; simp
  map_smul' _ _ := by ext α; simp

private lemma polyOfCoeffs_coeffsOfPolyLin {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ d) : polyOfCoeffs d (coeffsOfPolyLin d p) = p := by
  classical
  let sEmb : BoundedDegreeIndex σ d ↪ σ →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : p.support ⊆ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map sEmb := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  calc polyOfCoeffs d (coeffsOfPolyLin d p)
      = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ d)).map sEmb,
          monomial s (p.coeff s) := by
            rw [Finset.sum_map]; exact Finset.sum_congr rfl fun α _ ↦ by
              simp [coeffsOfPolyLin, C_mul_monomial, sEmb]
    _ = ∑ s ∈ p.support, monomial s (p.coeff s) :=
          (Finset.sum_subset hsub fun s _ hs ↦ by
            rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = p := p.as_sum.symm

private lemma coeffsOfPolyLin_polyOfCoeffs {d : ℕ} (c : BoundedDegreeIndex σ d → ℝ) :
    coeffsOfPolyLin d (polyOfCoeffs d c) = c := by
  classical
  ext α; simp only [coeffsOfPolyLin, LinearMap.coe_mk, AddHom.coe_mk, polyOfCoeffs, coeff_sum]
  rw [Finset.sum_eq_single α]
  · simp [C_mul_monomial]
  · intro β _ hβα; rw [C_mul_monomial, mul_one, coeff_monomial]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hβα
  · exact fun h ↦ absurd (Finset.mem_univ α) h

private lemma dotProduct_momentMatrix_mulVec_bilin {d : ℕ} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (c₁ c₂ : BoundedDegreeIndex σ d → ℝ) :
    dotProduct c₁ ((momentMatrix d L).mulVec c₂) = L (polyOfCoeffs d c₁ * polyOfCoeffs d c₂) := by
  simp only [polyOfCoeffs]; rw [Finset.sum_mul, map_sum]
  simp only [Finset.mul_sum, map_sum, dotProduct, Matrix.mulVec, momentMatrix_apply]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show C (c₁ α) * monomial α.val (1 : ℝ) * (C (c₂ β) * monomial β.val 1) =
    (c₁ α * c₂ β) • monomial (α.val + β.val) 1 by
    rw [smul_eq_C_mul, map_mul, show monomial (α.val + β.val) (1 : ℝ) =
        monomial α.val 1 * monomial β.val 1
      by rw [monomial_mul_monomial, one_mul]]; ring, map_smul, smul_eq_mul]; ring

omit [Fintype σ] in
/-- If `L 1 = 1`, then the truncated moment matrix `momentMatrix d L` has rank at least `1`. -/
theorem one_le_rank_momentMatrix_of_map_one [Finite σ] {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL1 : L 1 = 1) : 1 ≤ (momentMatrix d L).rank := by
  classical
  cases nonempty_fintype σ
  have hne : momentMatrix d L ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 ⟨0, by simp⟩) ⟨0, by simp⟩
    simp only [momentMatrix_apply, add_zero, Matrix.zero_apply] at h00
    rw [show (monomial (0 : σ →₀ ℕ) (1 : ℝ)) = 1 by simp, hL1] at h00; norm_num at h00
  by_contra hlt
  have hrange : LinearMap.range (momentMatrix d L).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; omega)
  apply hne; ext α β
  have hmem : (momentMatrix d L).mulVec (Pi.single β 1) ∈
      LinearMap.range (momentMatrix d L).mulVecLin := ⟨Pi.single β 1, rfl⟩
  rw [hrange, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVec_single, Matrix.col_apply] using congrFun hmem α

private theorem exists_flat_moment_hilbert_space {d k : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hPSD : (momentMatrix d L).PosSemidef) (hflat : IsFlatMomentMatrix d k L) :
    ∃ (H : Submodule ℝ (EuclideanSpace ℝ (BoundedDegreeIndex σ d)))
      (φ : MvPolynomial σ ℝ →ₗ[ℝ] H),
      Module.finrank ℝ H = (momentMatrix d L).rank ∧
      (∀ p q : MvPolynomial σ ℝ,
        p.totalDegree ≤ d → q.totalDegree ≤ d → ⟪φ p, φ q⟫ = L (p * q)) ∧
      (∀ x : H, ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d ∧ φ p = x) ∧
      (∀ x : H, ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d - k ∧ φ p = x) := by
  classical
  open scoped MatrixOrder in
  let B := BoundedDegreeIndex σ d; let B' := BoundedDegreeIndex σ (d - k)
  let M : Matrix B B ℝ := momentMatrix d L; let S : Matrix B B ℝ := CFC.sqrt M
  have hS_symm : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hS_mul : Sᵀ * S = M := by rw [hS_symm]; exact CFC.sqrt_mul_sqrt_self M hPSD.nonneg
  let toE : (B → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ B := (WithLp.linearEquiv 2 ℝ (B → ℝ)).symm
  let Φ : (B → ℝ) →ₗ[ℝ] EuclideanSpace ℝ B := toE.toLinearMap.comp S.mulVecLin
  let H : Submodule ℝ (EuclideanSpace ℝ B) := LinearMap.range Φ
  let emb : (B → ℝ) →ₗ[ℝ] H := LinearMap.rangeRestrict Φ
  let φ : MvPolynomial σ ℝ →ₗ[ℝ] H := emb.comp (coeffsOfPolyLin d)
  have hinner_emb : ∀ c₁ c₂ : B → ℝ,
      ⟪emb c₁, emb c₂⟫ = L (polyOfCoeffs d c₁ * polyOfCoeffs d c₂) := fun c₁ c₂ ↦ by
    calc ⟪emb c₁, emb c₂⟫ = (S *ᵥ c₂) ⬝ᵥ (S *ᵥ c₁) := by
          change ⟪toE (S *ᵥ c₁), toE (S *ᵥ c₂)⟫ = _; simp [toE, PiLp.inner_apply, dotProduct]
      _ = c₁ ⬝ᵥ (M *ᵥ c₂) := by
          symm; rw [← hS_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, dotProduct_comm]
      _ = L (polyOfCoeffs d c₁ * polyOfCoeffs d c₂) := dotProduct_momentMatrix_mulVec_bilin L c₁ c₂
  have hinner_φ : ∀ p q : MvPolynomial σ ℝ,
      p.totalDegree ≤ d → q.totalDegree ≤ d → ⟪φ p, φ q⟫ = L (p * q) := fun p q hp hq ↦ by
    have h := hinner_emb (coeffsOfPolyLin d p) (coeffsOfPolyLin d q)
    rwa [polyOfCoeffs_coeffsOfPolyLin hp, polyOfCoeffs_coeffsOfPolyLin hq] at h
  have hsurj_d : ∀ x : H, ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d ∧ φ p = x := by
    rintro ⟨v, c, rfl⟩
    refine ⟨polyOfCoeffs d c, totalDegree_sum_boundedDegreeIndex_le c, ?_⟩
    change emb (coeffsOfPolyLin d (polyOfCoeffs d c)) = ⟨Φ c, ⟨c, rfl⟩⟩
    rw [coeffsOfPolyLin_polyOfCoeffs]; rfl
  have hfinrank_H : Module.finrank ℝ H = M.rank := by
    calc Module.finrank ℝ H = S.rank := by
          rw [show H = (LinearMap.range S.mulVecLin).map toE.toLinearMap from
            LinearMap.range_comp S.mulVecLin toE.toLinearMap]
          exact (LinearEquiv.finrank_map_eq toE _).trans (Matrix.finrank_range_mulVecLin S)
      _ = M.rank := by rw [← Matrix.rank_transpose_mul_self S, hS_mul]
  let inc : B' → B := boundedDegreeIndexCast (Nat.sub_le d k)
  let Ssub : Matrix B B' ℝ := S.submatrix id inc
  have hSsub_mul : Ssubᵀ * Ssub = momentMatrix (d - k) L := by
    ext α β; simpa [Ssub, Matrix.mul_apply, M, inc, boundedDegreeIndexCast] using
      congrFun (congrFun hS_mul (inc α)) (inc β)
  let extVec : (B' → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun c α ↦ if h : α.val.degree ≤ d - k then c ⟨α.val, h⟩ else 0
      map_add' := fun _ _ ↦ by ext α; by_cases h : α.val.degree ≤ d - k <;> simp [h]
      map_smul' := fun _ _ ↦ by ext α; by_cases h : α.val.degree ≤ d - k <;> simp [h] }
  have hS_extVec : ∀ c : B' → ℝ, S *ᵥ extVec c = Ssub *ᵥ c := fun c ↦ by
    ext α; simp only [Matrix.mulVec, dotProduct, extVec, LinearMap.coe_mk, AddHom.coe_mk, Ssub,
      Matrix.submatrix_apply, id_eq]
    trans ∑ γ ∈ (Finset.univ : Finset B).filter (fun γ ↦ γ.val.degree ≤ d - k),
        S α γ * (if h : γ.val.degree ≤ d - k then c ⟨γ.val, h⟩ else 0)
    · rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun γ _ ↦ by by_cases h : γ.val.degree ≤ d - k <;> simp [h]
    · refine Finset.sum_bij (fun γ hγ ↦ ⟨γ.val, (Finset.mem_filter.mp hγ).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hEq ↦ Subtype.ext (by simpa using congrArg Subtype.val hEq))
        (fun β _ ↦ ⟨inc β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.property⟩, by ext; rfl⟩)
        (fun γ hγ ↦ by simp [(Finset.mem_filter.mp hγ).2, inc, boundedDegreeIndexCast])
  have hsurj_dk : ∀ x : H, ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ d - k ∧ φ p = x := by
    let H' : Submodule ℝ H := LinearMap.range (emb.comp extVec)
    have hfinrank_H' : Module.finrank ℝ H' = M.rank := by
      have hsub : H'.map H.subtype = (LinearMap.range Ssub.mulVecLin).map toE.toLinearMap := by
        ext v; simp only [H', Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype,
          LinearMap.comp_apply]
        exact ⟨fun ⟨_, ⟨c, hc⟩, hv⟩ ↦ ⟨Ssub *ᵥ c, ⟨c, rfl⟩, by
            subst hv; subst hc; simp [emb, Φ, hS_extVec]⟩,
          fun ⟨_, ⟨c, hc⟩, hv⟩ ↦ ⟨emb (extVec c), ⟨c, rfl⟩, by
            subst hv; subst hc; simp [emb, Φ, hS_extVec]⟩⟩
      calc Module.finrank ℝ H' = Module.finrank ℝ (H'.map H.subtype) :=
            (Submodule.finrank_map_subtype_eq H H').symm
        _ = Ssub.rank := by
            rw [hsub]
            exact (LinearEquiv.finrank_map_eq toE _).trans (Matrix.finrank_range_mulVecLin Ssub)
        _ = M.rank := by rw [← Matrix.rank_transpose_mul_self Ssub, hSsub_mul]; exact hflat.2.2.symm
    have hH'_top : H' = ⊤ := Submodule.eq_top_of_finrank_eq (hfinrank_H'.trans hfinrank_H.symm)
    intro x; obtain ⟨c, rfl⟩ := (hH'_top ▸ Submodule.mem_top : x ∈ H')
    refine ⟨polyOfCoeffs (d - k) c, totalDegree_sum_boundedDegreeIndex_le c, ?_⟩
    have hvec : coeffsOfPolyLin d (polyOfCoeffs (d - k) c) = extVec c := by
      ext α; simp only [coeffsOfPolyLin, LinearMap.coe_mk, AddHom.coe_mk, polyOfCoeffs, coeff_sum,
        extVec]
      by_cases hmem : α.val.degree ≤ d - k
      · simp only [hmem, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨α.val, hmem⟩]
        · simp [C_mul_monomial]
        · intro β _ hne; rw [C_mul_monomial, mul_one, coeff_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · simp only [hmem, ↓reduceDIte]; exact Finset.sum_eq_zero fun β _ ↦ by
          rw [C_mul_monomial, mul_one, coeff_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ β.property) hmem
    simp only [φ, LinearMap.comp_apply, hvec]
  exact ⟨H, φ, hfinrank_H, hinner_φ, hsurj_d, hsurj_dk⟩

/-- **Curto–Fialkow Flat Truncation Theorem**: if `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` satisfies
`(momentMatrix d L).PosSemidef` and `IsFlatMomentMatrix d k L`, then for
`r := (momentMatrix d L).rank`, there exist `r` pairwise distinct atoms `pts : Fin r → σ → ℝ`,
strictly positive weights `w : Fin r → ℝ` with `∑ i, w i = L 1`, linearly independent vectors
`monomialVec (d - k) (pts i)`, and degree-`(d - k)` Lagrange interpolants `interp` such that `L`
agrees with `∑ i, w i δ_{pts i}` on all polynomials of total degree at most `2 * d`. -/
theorem exists_atomic_rep_of_isFlatMomentMatrix {d k : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hPSD : (momentMatrix d L).PosSemidef) (hflat : IsFlatMomentMatrix d k L) :
    let r := (momentMatrix d L).rank
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ) (interp : Fin r → MvPolynomial σ ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = L 1 ∧
      LinearIndependent ℝ (fun i ↦ monomialVec (d - k) (pts i)) ∧
      (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (pts i) p) ∧
      (∀ i, (interp i).totalDegree ≤ d - k) ∧
      (∀ i j, eval (pts j) (interp i) = if j = i then 1 else 0) := by
  intro r
  obtain ⟨H, φ, hfinrank_H, hinner_φ, hsurj_d, hsurj_dk⟩ :=
    exists_flat_moment_hilbert_space hPSD hflat
  obtain ⟨T, hT_apply, hT_symm, hT_comm⟩ :=
    exists_commuting_mul_operators φ hflat.1 hflat.2.1 hinner_φ hsurj_dk
  obtain ⟨b0, Λ0, hb0⟩ := exists_orthonormalBasis_simultaneous_eigenvectors_aux
    (Module.finrank ℝ H) T rfl hT_symm hT_comm
  let er : Fin (Module.finrank ℝ H) ≃ Fin r := finCongr hfinrank_H
  let b : OrthonormalBasis (Fin r) ℝ H := b0.reindex er
  let pts : Fin r → σ → ℝ := fun i ↦ Λ0 (er.symm i)
  let c : Fin r → ℝ := fun i ↦ ⟪b i, φ 1⟫; let w : Fin r → ℝ := fun i ↦ c i ^ 2
  have hinner_poly : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ d → ∀ i : Fin r,
      ⟪b i, φ p⟫ = eval (pts i) p * c i :=
    inner_eigenbasis_eval_poly φ T hT_apply hT_symm (fun i ↦ b i) pts
      fun i s ↦ by simpa [b, pts] using hb0 (er.symm i) s
  have hparseval : ∀ p q : MvPolynomial σ ℝ, p.totalDegree ≤ d → q.totalDegree ≤ d →
      L (p * q) = ∑ i : Fin r, w i * eval (pts i) p * eval (pts i) q := fun p q hp hq ↦ by
    rw [← hinner_φ p q hp hq, ← b.sum_inner_mul_inner (φ p) (φ q)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (b i) (φ p), hinner_poly p hp i, hinner_poly q hq i]; simp only [w]; ring
  have hc_ne : ∀ i : Fin r, c i ≠ 0 := fun i hci ↦ by
    obtain ⟨p, hp, hφp⟩ := hsurj_d (b i)
    have hself : ⟪b i, b i⟫ = 0 := by nth_rw 2 [← hφp]; rw [hinner_poly p hp i, hci, mul_zero]
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i] at hself; norm_num at hself
  have hpts_inj : Function.Injective pts := fun i₁ i₂ hpts ↦ by
    by_contra hne
    let u : H := (c i₁)⁻¹ • b i₁ - (c i₂)⁻¹ • b i₂
    have hu0 : ⟪u, u⟫ = 0 := by
      obtain ⟨p, hp, hφp⟩ := hsurj_d u
      nth_rw 2 [← hφp]; simp only [u, inner_sub_left, real_inner_smul_left, hinner_poly p hp, hpts]
      field_simp [hc_ne i₁, hc_ne i₂]; ring
    have horth : ⟪b i₂, b i₁⟫ = 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal i₂ i₁]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    have hinner1 : ⟪u, b i₁⟫ = (c i₁)⁻¹ := by
      simp only [u, inner_sub_left, real_inner_smul_left,
        orthonormal_iff_ite.mp b.orthonormal i₁ i₁, ↓reduceIte, mul_one, horth, mul_zero, sub_zero]
    rw [inner_self_eq_zero.mp hu0, inner_zero_left] at hinner1
    exact inv_ne_zero (hc_ne i₁) hinner1.symm
  have hmom : ∀ α : σ →₀ ℕ, α.degree ≤ 2 * d →
      L (monomial α 1) = ∑ i : Fin r, w i * eval (pts i) (monomial α 1) := fun α hα ↦ by
    obtain ⟨β, γ, rfl, hβ, hγ⟩ := exists_add_of_degree_le_two_mul α.degree α rfl hα
    have h := hparseval (monomial β 1) (monomial γ 1)
      ((totalDegree_monomial_le β 1).trans hβ) ((totalDegree_monomial_le γ 1).trans hγ)
    rw [monomial_mul_monomial, one_mul] at h; rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [show monomial (β + γ) (1 : ℝ) = monomial β 1 * monomial γ 1 by simp, map_mul, mul_assoc]
  have hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d →
      L p = ∑ i : Fin r, w i * eval (pts i) p := fun p hp ↦ by
    conv_lhs => rw [poly_eq_sum_coeff_smul_monomial p, map_sum]
    calc ∑ α ∈ p.support, L (p.coeff α • monomial α 1)
        = ∑ α ∈ p.support, ∑ i : Fin r, p.coeff α * (w i * eval (pts i) (monomial α 1)) :=
            Finset.sum_congr rfl fun α hα ↦ by
              rw [map_smul, smul_eq_mul, hmom α ((MvPolynomial.le_totalDegree hα).trans hp),
                Finset.mul_sum]
      _ = ∑ i : Fin r, ∑ α ∈ p.support, w i * (p.coeff α * eval (pts i) (monomial α 1)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin r, w i * eval (pts i) p := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.mul_sum]; congr 1
            conv_rhs => rw [poly_eq_sum_coeff_smul_monomial p, map_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, map_mul, eval_C]
  have hlag : ∀ i : Fin r, ∃ q : MvPolynomial σ ℝ,
      q.totalDegree ≤ d - k ∧ ∀ j : Fin r, eval (pts j) q = if j = i then 1 else 0 := fun i ↦ by
    obtain ⟨q, hq, hφq⟩ := hsurj_dk (c i • b i)
    refine ⟨q, hq, fun j ↦ ?_⟩
    have hEq : eval (pts j) q * c j = c i * ⟪b j, b i⟫ := by
      rw [← hinner_poly q (hq.trans (Nat.sub_le d k)) j, hφq, real_inner_smul_right]
    rw [orthonormal_iff_ite.mp b.orthonormal j i] at hEq
    by_cases hji : j = i
    · subst hji; exact mul_right_cancel₀ (hc_ne j) (by simpa using hEq)
    · simp only [hji, ↓reduceIte, mul_zero] at hEq ⊢
      exact (mul_eq_zero.mp hEq).resolve_right (hc_ne j)
  choose interp hinterp_deg hinterp_eval using hlag
  have hlin : LinearIndependent ℝ (fun i ↦ monomialVec (d - k) (pts i)) :=
    Fintype.linearIndependent_iff.mpr fun a ha j ↦ by
      have h0 : ∑ α : BoundedDegreeIndex σ (d - k), (interp j).coeff α.val *
          (∑ i, a i • monomialVec (d - k) (pts i)) α = 0 := by rw [ha]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h0
      rw [Finset.sum_comm] at h0
      simpa [hinterp_eval] using (Finset.sum_congr rfl fun i _ ↦ by
        nth_rw 1 [← polyOfCoeffs_coeffsOfPolyLin (hinterp_deg j)]
        simp [polyOfCoeffs, coeffsOfPolyLin, Finset.mul_sum, eval_monomial_eq_monomialVec,
          mul_left_comm] : ∑ i, a i * eval (pts i) (interp j) = _).trans h0
  exact ⟨pts, w, interp, hpts_inj, fun i ↦ sq_pos_of_ne_zero (hc_ne i), by
    simpa using (hparseval 1 1 (by simp) (by simp)).symm, hlin, hrep, hinterp_deg, hinterp_eval⟩

end CurtoFialkow

section SupportLocalization

/-- If `L` agrees with the finitely atomic functional `∑ i, w i * eval (pts i)` on all polynomials
of total degree at most `2 * d`, then `momentMatrix d L` equals the corresponding weighted sum of
rank-one evaluation moment matrices. -/
theorem momentMatrix_eq_sum_eval_of_forall_eq {σ : Type*} {d r : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {pts : Fin r → σ → ℝ} {w : Fin r → ℝ}
    (hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (pts i) p) :
    momentMatrix d L = ∑ i : Fin r, w i • momentMatrix d (aeval (pts i)).toLinearMap := by
  ext α β; simp only [momentMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    AlgHom.toLinearMap_apply, aeval_eq_eval]
  have hdeg : (α.val + β.val).degree ≤ 2 * d := by
      rw [map_add]; have := α.property; have := β.property; omega
  exact hrep (monomial (α.val + β.val) 1) ((totalDegree_monomial_le _ _).trans hdeg)

private lemma atomic_eval_mul_interp_sq {σ : Type*} {d k dm r : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {pts : Fin r → σ → ℝ} {w : Fin r → ℝ}
    {interp : Fin r → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hdk : k ≤ d) (hdm : dm ≤ k) (hf_deg : f.totalDegree ≤ 2 * dm)
    (hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (pts i) p)
    (hinterp_deg : ∀ i, (interp i).totalDegree ≤ d - k)
    (hinterp_eval : ∀ i j, eval (pts j) (interp i) = if j = i then 1 else 0) (i : Fin r) :
    L (f * interp i ^ 2) = w i * eval (pts i) f := by
  have hi_deg : (interp i).totalDegree ≤ d - dm :=
    (hinterp_deg i).trans (Nat.sub_le_sub_left hdm d)
  have hdeg_prod : (f * interp i ^ 2).totalDegree ≤ 2 * d := (totalDegree_mul _ _).trans <|
    (Nat.add_le_add hf_deg
      ((totalDegree_pow (interp i) 2).trans (Nat.mul_le_mul_left 2 hi_deg))).trans (by omega)
  rw [hrep (f * interp i ^ 2) hdeg_prod, Finset.sum_eq_single i]
  · simp [hinterp_eval i i]
  · intro j _ hji; simp [hinterp_eval i j, hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Inequality Support Localization**: over finitely many variables (`[Finite σ]`), given an
atomic degree-`2d` representation of `L` with positive weights and degree-`(d - k)` Lagrange
interpolants, if `g` has `g.totalDegree ≤ 2 * dg` with `dg ≤ k` and
`(localizingMatrix (d - dg) g L).PosSemidef`, then `0 ≤ eval (pts i) g` for every atom `pts i`. -/
theorem eval_nonneg_of_posSemidef_localizingMatrix {σ : Type*} [Finite σ] {d k dg r : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {pts : Fin r → σ → ℝ} {w : Fin r → ℝ}
    {interp : Fin r → MvPolynomial σ ℝ} {g : MvPolynomial σ ℝ}
    (hdk : k ≤ d) (hdg : dg ≤ k) (hg_deg : g.totalDegree ≤ 2 * dg) (hw_pos : ∀ i, 0 < w i)
    (hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (pts i) p)
    (hinterp_deg : ∀ i, (interp i).totalDegree ≤ d - k)
    (hinterp_eval : ∀ i j, eval (pts j) (interp i) = if j = i then 1 else 0)
    (hloc : (localizingMatrix (d - dg) g L).PosSemidef) (i : Fin r) : 0 ≤ eval (pts i) g := by
  have hnonneg : 0 ≤ L (g * interp i ^ 2) := (posSemidef_localizingMatrix_iff.mp hloc)
    (interp i ^ 2) (isBoundedDegreeSOS_sq ((hinterp_deg i).trans (Nat.sub_le_sub_left hdg d)))
  rw [atomic_eval_mul_interp_sq hdk hdg hg_deg hrep hinterp_deg hinterp_eval i] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg (hw_pos i)

/-- Vanishing of `L (h * q)` on all polynomials `q` of total degree at most `m` is equivalent to
vanishing on all monomials `X^α` with `α.degree ≤ m`. -/
theorem forall_mul_eq_zero_iff_monomial {σ : Type*} {m : ℕ} {h : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    (∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ m → L (h * q) = 0) ↔
      ∀ α : BoundedDegreeIndex σ m, L (h * monomial α.val 1) = 0 := by
  refine ⟨fun hq α ↦ hq (monomial α.val 1) ((totalDegree_monomial_le α.val 1).trans α.property),
    fun hmon q hq ↦ ?_⟩
  conv_lhs => rw [poly_eq_sum_coeff_smul_monomial q, Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun α hα ↦ by
    rw [mul_smul_comm, map_smul, hmon ⟨α, (MvPolynomial.le_totalDegree hα).trans hq⟩, smul_zero]

/-- **Equality Support Localization**: given an atomic degree-`2d` representation of `L` with
positive weights and degree-`(d - k)` Lagrange interpolants, if `h` has `h.totalDegree ≤ 2 * dh`
with `dh ≤ k` and `L (h * q) = 0` for all `q` with `q.totalDegree ≤ 2 * (d - dh)`, then
`eval (pts i) h = 0` for every atom `pts i`. -/
theorem eval_eq_zero_of_forall_mul_eq_zero {σ : Type*} {d k dh r : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {pts : Fin r → σ → ℝ} {w : Fin r → ℝ}
    {interp : Fin r → MvPolynomial σ ℝ} {h : MvPolynomial σ ℝ}
    (hdk : k ≤ d) (hdh : dh ≤ k) (hh_deg : h.totalDegree ≤ 2 * dh) (hw_pos : ∀ i, 0 < w i)
    (hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (pts i) p)
    (hinterp_deg : ∀ i, (interp i).totalDegree ≤ d - k)
    (hinterp_eval : ∀ i j, eval (pts j) (interp i) = if j = i then 1 else 0)
    (hvan : ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ 2 * (d - dh) → L (h * q) = 0) (i : Fin r) :
    eval (pts i) h = 0 := by
  have hzero : L (h * interp i ^ 2) = 0 := hvan (interp i ^ 2) <|
    (totalDegree_pow (interp i) 2).trans
      (Nat.mul_le_mul_left 2 ((hinterp_deg i).trans (Nat.sub_le_sub_left hdh d)))
  rw [atomic_eval_mul_interp_sq hdk hdh hh_deg hrep hinterp_deg hinterp_eval i] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (hw_pos i).ne'

end SupportLocalization

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma add_eq_zero_iff_boundedDegreeIndex {d : ℕ} (α β : BoundedDegreeIndex (Fin 2) d) :
    α.val + β.val = 0 ↔ α = ⟨0, by simp⟩ ∧ β = ⟨0, by simp⟩ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hd := congrArg Finsupp.degree h; rw [map_add, map_zero] at hd
  exact ⟨Subtype.ext (eq_zero_of_degree_eq_zero (by omega)),
    Subtype.ext (eq_zero_of_degree_eq_zero (by omega))⟩

private lemma rank_eq_of_transpose_mul_self_submatrix_det_ne_zero {m : ℕ} {n : Type*} [Finite n]
    {M : Matrix n n ℝ} (A : Matrix (Fin m) n ℝ) (hM : M = Aᵀ * A) (cols : Fin m → n)
    (hdet : (A.submatrix id cols).det ≠ 0) : M.rank = m := by
  rw [hM, Matrix.rank_transpose_mul_self]
  have hle1 : A.rank ≤ m := A.rank_le_card_height.trans (by simp)
  have hr : (A.submatrix id cols).rank = m := by
    simpa using Matrix.rank_of_isUnit (A.submatrix id cols)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hsub_le := Matrix.rank_submatrix_le A id cols; omega

private lemma rank_momentMatrix_two_atoms_eq_two (d : ℕ) (hd : 1 ≤ d) :
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      (1 / 2 : ℝ) • (aeval (![0, 0] : Fin 2 → ℝ)).toLinearMap +
        (1 / 2 : ℝ) • (aeval (![1, 0] : Fin 2 → ℝ)).toLinearMap
    (momentMatrix d L).rank = 2 := by
  intro L
  let v₀ := monomialVec d (![0, 0] : Fin 2 → ℝ); let v₁ := monomialVec d (![1, 0] : Fin 2 → ℝ)
  let A : Matrix (Fin 2) (BoundedDegreeIndex (Fin 2) d) ℝ :=
    Matrix.of fun j α ↦ (1 / Real.sqrt 2) * (if j = 0 then v₀ α else v₁ α)
  have hM : momentMatrix d L = Aᵀ * A := by
    ext α β; simp only [L, momentMatrix_add, momentMatrix_smul, momentMatrix_eval_eq_vecMulVec,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue]
    change (1 / 2 : ℝ) * (v₀ α * v₀ β) + (1 / 2 : ℝ) * (v₁ α * v₁ β) =
      (1 / Real.sqrt 2 * v₀ α) * (1 / Real.sqrt 2 * v₀ β) +
      (1 / Real.sqrt 2 * v₁ α) * (1 / Real.sqrt 2 * v₁ β)
    rw [show (1 / 2 : ℝ) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]; ring
  let α₀ : BoundedDegreeIndex (Fin 2) d := ⟨0, by simp⟩
  let α₁ : BoundedDegreeIndex (Fin 2) d := ⟨Finsupp.single 0 1, by simp [hd]⟩
  refine rank_eq_of_transpose_mul_self_submatrix_det_ne_zero A hM ![α₀, α₁] ?_
  rw [Matrix.det_fin_two]
  simp only [A, v₀, v₁, α₀, α₁, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte,
    one_ne_zero, monomialVec_apply, Fin.prod_univ_two, FunLike.coe_zero, Pi.zero_apply, pow_zero,
    mul_one, Finsupp.single_eq_same, pow_one, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  nlinarith [mul_self_pos.mpr (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)]

/-- Positive non-vacuity witness on `Fin 2`: the equal-weight two-atom functional
`(1/2) δ_{(0,0)} + (1/2) δ_{(1,0)}` satisfies `IsFlatMomentMatrix 2 1` of rank `2`. -/
theorem isFlatMomentMatrix_two_atoms_fin2 :
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      (1 / 2 : ℝ) • (aeval (![0, 0] : Fin 2 → ℝ)).toLinearMap +
        (1 / 2 : ℝ) • (aeval (![1, 0] : Fin 2 → ℝ)).toLinearMap
    IsFlatMomentMatrix 2 1 L ∧ (momentMatrix 2 L).rank = 2 := by
  intro L
  have hr2 := rank_momentMatrix_two_atoms_eq_two 2 (by omega)
  have hr1 := rank_momentMatrix_two_atoms_eq_two 1 le_rfl
  exact ⟨⟨le_rfl, by omega, by rw [hr2, hr1]⟩, hr2⟩

/-- Negative non-tautology witness on `Fin 2`: the truncated Riesz functional `L` supported on
monomials `0` and `4 e_0` (with value `1` on both and `0` elsewhere) has
`(momentMatrix 2 L).PosSemidef` and `(momentMatrix 2 L).rank = 2`, while
`(momentMatrix 1 L).rank = 1`, so `¬ IsFlatMomentMatrix 2 1 L`. -/
theorem not_isFlatMomentMatrix_nonflat_psd_fin2 :
    ∃ y : BoundedDegreeIndex (Fin 2) 4 → ℝ,
      let L := truncatedRieszMap 2 y
      L 1 = 1 ∧ (momentMatrix 2 L).PosSemidef ∧
      (momentMatrix 2 L).rank = 2 ∧ (momentMatrix 1 L).rank = 1 ∧
      ¬ IsFlatMomentMatrix 2 1 L := by
  classical
  let e04 : Fin 2 →₀ ℕ := Finsupp.single 0 4
  let y : BoundedDegreeIndex (Fin 2) 4 → ℝ := fun α ↦ if α.val = 0 ∨ α.val = e04 then 1 else 0
  let L := truncatedRieszMap 2 y
  let α₀ : BoundedDegreeIndex (Fin 2) 2 := ⟨0, by simp⟩
  let α₂ : BoundedDegreeIndex (Fin 2) 2 := ⟨Finsupp.single 0 2, by simp⟩
  have hne02 : α₀ ≠ α₂ := fun h ↦ by
    have := congrArg (fun γ : BoundedDegreeIndex (Fin 2) 2 ↦ γ.val 0) h; simp [α₀, α₂] at this
  let A : Matrix (Fin 2) (BoundedDegreeIndex (Fin 2) 2) ℝ :=
    Matrix.of fun j α ↦ if j = 0 then (if α = α₀ then 1 else 0) else (if α = α₂ then 1 else 0)
  have hM2_eq : momentMatrix 2 L = Aᵀ * A := by
    ext α β; rw [momentMatrix_truncatedRieszMap_apply]
    have hdeg2 : ∀ γ : BoundedDegreeIndex (Fin 2) 2, γ.val 0 + γ.val 1 ≤ 2 := fun γ ↦ by
      have h : (γ.val.sum fun _ e ↦ e) ≤ 2 := γ.property
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    have hα := hdeg2 α; have hβ := hdeg2 β
    have h4_iff : α.val + β.val = e04 ↔ α = α₂ ∧ β = α₂ := by
      refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> simp [α₂, e04]⟩
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp only [e04, add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
      exact ⟨Subtype.ext (Finsupp.ext fun i ↦ by fin_cases i <;> simp [α₂] <;> omega),
        Subtype.ext (Finsupp.ext fun i ↦ by fin_cases i <;> simp [α₂] <;> omega)⟩
    simp only [y, add_eq_zero_iff_boundedDegreeIndex α β, h4_iff, A, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    by_cases hα0 : α = α₀ <;> by_cases hβ0 : β = α₀ <;>
      by_cases hα2 : α = α₂ <;> by_cases hβ2 : β = α₂ <;> simp_all [α₀]
  have hr2 : (momentMatrix 2 L).rank = 2 :=
    rank_eq_of_transpose_mul_self_submatrix_det_ne_zero A hM2_eq ![α₀, α₂] <| by
      rw [show A.submatrix id ![α₀, α₂] = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, hne02, hne02.symm]]; simp
  let β₀ : BoundedDegreeIndex (Fin 2) 1 := ⟨0, by simp⟩
  let C : Matrix (Fin 1) (BoundedDegreeIndex (Fin 2) 1) ℝ :=
    Matrix.of fun _ α ↦ if α = β₀ then 1 else 0
  have hM1_eq : momentMatrix 1 L = Cᵀ * C := by
    ext α β
    have hdeg_add : (α.val + β.val).degree ≤ 2 := by
        rw [map_add]; exact Nat.add_le_add α.property β.property
    have hne4 : α.val + β.val ≠ e04 := fun h ↦ by
      have hd := congrArg Finsupp.degree h; simp only [e04, Finsupp.degree_single] at hd; omega
    rw [momentMatrix_apply, truncatedRieszMap_monomial 2 y ⟨α.val + β.val, by omega⟩]
    simp only [y, hne4, or_false, add_eq_zero_iff_boundedDegreeIndex α β, C, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]
    by_cases hα : α = β₀ <;> by_cases hβ : β = β₀ <;> simp [hα, hβ, β₀]
  have hr1 : (momentMatrix 1 L).rank = 1 :=
    rank_eq_of_transpose_mul_self_submatrix_det_ne_zero C hM1_eq (fun _ ↦ β₀) <| by
      rw [show C.submatrix id (fun _ ↦ β₀) = (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        ext i j; fin_cases i; fin_cases j; simp [C]]; simp
  refine ⟨y, by simp [y], ?_, hr2, hr1, fun hflat ↦ ?_⟩
  · rw [hM2_eq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  · have hEq := hflat.2.2; rw [hr2, hr1] at hEq; omega

end Witnesses

end Optimization.SumOfSquares
