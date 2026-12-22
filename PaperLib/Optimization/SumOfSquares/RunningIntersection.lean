module

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.Supported

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Sparse Sum-of-Squares Cones, the Running Intersection Property, and Positive Decomposition

Convex-algebraic and correlative-sparsity foundations for structured sum-of-squares (SOS)
polynomial optimization over `ℝ`, following Kojima–Kim–Waki (2005), Waki–Kim–Kojima–Muramatsu
(2006), Lasserre (2006), and Grimm–Netzer–Schweighofer (2007):

1. **Exponent-support sparse SOS cones**: `IsSupportedSOS F p`, cone closure and convexity, degree
   bounds (`IsSupportedSOS.isBoundedDegreeSOS`), Minkowski power-support containment
   (`support_pow_subset_nsmul`, `isSupportedSOS_pow_two_mul`), and the Gram-matrix PSD
   characterization on `Matrix F F ℝ` (`supportedGramPoly`, `isSupportedSOS_iff_exists_posSemidef`).
2. **Variable-subset SOS cones**: `IsVarsBoundedSOS d C p` and `IsVarsSOS C p` for `C : Set σ`,
   cone closure, convexity, monotonicity, `Set.univ` specializations, and subtype rename
   characterization (`isVarsSOS_iff_exists_rename_isSumSq`).
3. **Running intersection property and positive decomposition**: `HasRunningIntersection C`, prefix
   restriction, and Grimm–Netzer–Schweighofer positive decomposition on nonempty compact Cartesian
   products (`exists_supported_pos_decomp_of_hasRunningIntersection`,
   `exists_supported_pos_decomp_box`).
4. **Sharpness counterexamples and benchmark witnesses**: failure on a non-Cartesian compact
   diagonal (`not_exists_supported_pos_decomp_diagonal`), failure on `[-1, 1]^3` for the 3-cycle
   `{0, 1}, {1, 2}, {0, 2}` (`not_exists_supported_pos_decomp_three_cycle`), and `Fin 2` witnesses.

## Main declarations

- `IsSupportedSOS`, `convex_setOf_isSupportedSOS`, `IsSupportedSOS.isBoundedDegreeSOS`,
  `support_pow_subset_nsmul`, `isSupportedSOS_pow_two_mul`, `supportedGramPoly`,
  `eval_supportedGramPoly`, `supportedGramPoly_vecMulVec`, `isSupportedSOS_iff_exists_posSemidef`.
- `IsVarsBoundedSOS`, `IsVarsSOS`, `convex_setOf_isVarsBoundedSOS`, `convex_setOf_isVarsSOS`,
  `isVarsSOS_iff_exists_isVarsBoundedSOS`, `isVarsBoundedSOS_univ_iff`, `isVarsSOS_univ_iff`,
  `isVarsSOS_iff_exists_rename_isSumSq`.
- `HasRunningIntersection`, `hasRunningIntersection_of_le_one`, `HasRunningIntersection.castLE`,
  `exists_supported_pos_decomp_of_hasRunningIntersection`, `exists_supported_pos_decomp_box`.
- `not_exists_supported_pos_decomp_diagonal`, `not_exists_supported_pos_decomp_three_cycle`,
  `isSupportedSOS_singleton_X_zero_sq`, `not_isVarsSOS_singleton_zero_X_one_sq`
  (all in `Optimization.SumOfSquares`).

## References

* Masakazu Muramatsu, Hayato Waki, Levent Tuncel, *A Perturbed Sums of Squares Theorem for
  Polynomial Optimization and its Applications*, arXiv:1304.0065 (2013) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix Pointwise

namespace Optimization.SumOfSquares

/-! ### Exponent-support sparse sum-of-squares cone and Gram-matrix LMI -/

section SupportedSOS

variable {σ : Type*}

/-- A real multivariate polynomial `p : MvPolynomial σ ℝ` belongs to the *exponent-support sparse
sum-of-squares cone* associated to `F : Finset (σ →₀ ℕ)` if it is a finite sum `∑ j, g j ^ 2` of
squares of polynomials with `(g j).support ⊆ F`. -/
def IsSupportedSOS (F : Finset (σ →₀ ℕ)) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ), (∀ j, (g j).support ⊆ F) ∧ p = ∑ j, g j ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.IsSupportedSOS`. -/
theorem isSupportedSOS_def (F : Finset (σ →₀ ℕ)) (p : MvPolynomial σ ℝ) :
    IsSupportedSOS F p = (∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
      (∀ j, (g j).support ⊆ F) ∧ p = ∑ j, g j ^ 2) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsSupportedSOS`. -/
theorem isSupportedSOS_iff {F : Finset (σ →₀ ℕ)} {p : MvPolynomial σ ℝ} :
    IsSupportedSOS F p ↔ ∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
      (∀ j, (g j).support ⊆ F) ∧ p = ∑ j, g j ^ 2 := Iff.rfl

/-- Zero belongs to `IsSupportedSOS F` for every multi-index set `F`. -/
theorem isSupportedSOS_zero (F : Finset (σ →₀ ℕ)) : IsSupportedSOS F 0 :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- A polynomial belongs to `IsSupportedSOS ∅` if and only if it is `0`. -/
theorem isSupportedSOS_empty_iff {p : MvPolynomial σ ℝ} :
    IsSupportedSOS (∅ : Finset (σ →₀ ℕ)) p ↔ p = 0 :=
  ⟨fun ⟨_, g, hg, hp⟩ ↦ hp ▸ Finset.sum_eq_zero fun j _ ↦ by
    simp [support_eq_empty.mp (Finset.subset_empty.mp (hg j))],
    fun hp ↦ hp ▸ isSupportedSOS_zero ∅⟩

/-- The square of any polynomial whose support is contained in `F` satisfies `IsSupportedSOS F`. -/
theorem isSupportedSOS_sq {F : Finset (σ →₀ ℕ)} {g : MvPolynomial σ ℝ} (hg : g.support ⊆ F) :
    IsSupportedSOS F (g ^ 2) := ⟨1, fun _ ↦ g, fun _ ↦ hg, by simp⟩

private lemma support_C_subset_of_zero_mem {F : Finset (σ →₀ ℕ)} (h0 : 0 ∈ F) (r : ℝ) :
    (MvPolynomial.C r : MvPolynomial σ ℝ).support ⊆ F := by
  classical
  intro α hα; rw [mem_support_iff, coeff_C] at hα
  split_ifs at hα with h; · exact h ▸ h0
  exact absurd rfl hα

/-- Every nonnegative real constant polynomial belongs to `IsSupportedSOS F` whenever `0 ∈ F`. -/
theorem isSupportedSOS_C {F : Finset (σ →₀ ℕ)} (h0 : 0 ∈ F) {c : ℝ} (hc : 0 ≤ c) :
    IsSupportedSOS F (MvPolynomial.C c) := by
  rw [show (MvPolynomial.C c : MvPolynomial σ ℝ) = MvPolynomial.C (Real.sqrt c) ^ 2 by
    rw [← map_pow, Real.sq_sqrt hc]]
  exact isSupportedSOS_sq (support_C_subset_of_zero_mem h0 _)

/-- The constant polynomial `1` belongs to `IsSupportedSOS F` whenever `0 ∈ F`. -/
theorem isSupportedSOS_one {F : Finset (σ →₀ ℕ)} (h0 : 0 ∈ F) : IsSupportedSOS F 1 := by
  simpa only [map_one] using isSupportedSOS_C h0 zero_le_one

private lemma sum_addCases_sq {k₁ k₂ : ℕ} (g₁ : Fin k₁ → MvPolynomial σ ℝ)
    (g₂ : Fin k₂ → MvPolynomial σ ℝ) :
    (∑ j : Fin (k₁ + k₂), Fin.addCases g₁ g₂ j ^ 2) = (∑ i, g₁ i ^ 2) + ∑ i, g₂ i ^ 2 := by
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp)
    (Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- `IsSupportedSOS F` is closed under polynomial addition. -/
theorem IsSupportedSOS.add {F : Finset (σ →₀ ℕ)} {p q : MvPolynomial σ ℝ}
    (hp : IsSupportedSOS F p) (hq : IsSupportedSOS F q) : IsSupportedSOS F (p + q) := by
  obtain ⟨k₁, g₁, hg₁, rfl⟩ := hp; obtain ⟨k₂, g₂, hg₂, rfl⟩ := hq
  exact ⟨k₁ + k₂, Fin.addCases g₁ g₂, fun j ↦ Fin.addCases
    (fun i ↦ by simpa only [Fin.addCases_left] using hg₁ i)
    (fun i ↦ by simpa only [Fin.addCases_right] using hg₂ i) j, (sum_addCases_sq g₁ g₂).symm⟩

/-- `IsSupportedSOS F` is closed under nonnegative real scalar multiplication. -/
theorem IsSupportedSOS.smul {F : Finset (σ →₀ ℕ)} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : IsSupportedSOS F p) : IsSupportedSOS F (c • p) := by
  obtain ⟨k, g, hg, rfl⟩ := hp; refine ⟨k, fun j ↦ Real.sqrt c • g j, fun j α hα ↦ ?_, ?_⟩
  · rw [mem_support_iff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hα
    exact hg j (mem_support_iff.mpr (right_ne_zero_of_mul hα))
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_pow, Real.sq_sqrt hc]

/-- Finite sums of polynomials in `IsSupportedSOS F` remain in `IsSupportedSOS F`. -/
theorem IsSupportedSOS.sum {ι : Type*} {F : Finset (σ →₀ ℕ)} {s : Finset ι}
    {f : ι → MvPolynomial σ ℝ} (hf : ∀ i ∈ s, IsSupportedSOS F (f i)) :
    IsSupportedSOS F (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s
    (fun _ ↦ by simpa only [Finset.sum_empty] using isSupportedSOS_zero F) (fun a t hat ih hft ↦ ?_)
    hf
  rw [Finset.sum_insert hat]
  exact (hft a (t.mem_insert_self a)).add (ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))

/-- Monotonicity of `IsSupportedSOS` in the exponent-support set `F`. -/
theorem IsSupportedSOS.mono {F₁ F₂ : Finset (σ →₀ ℕ)} (hF : F₁ ⊆ F₂) {p : MvPolynomial σ ℝ}
    (hp : IsSupportedSOS F₁ p) : IsSupportedSOS F₂ p :=
  let ⟨k, g, hg, hp⟩ := hp; ⟨k, g, fun j ↦ (hg j).trans hF, hp⟩

/-- For every `F : Finset (σ →₀ ℕ)`, `{p : MvPolynomial σ ℝ | IsSupportedSOS F p}` is convex. -/
theorem convex_setOf_isSupportedSOS (F : Finset (σ →₀ ℕ)) :
    Convex ℝ {p : MvPolynomial σ ℝ | IsSupportedSOS F p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

/-- Every polynomial in `IsSupportedSOS F` is a sum of squares (`IsSumSq`). -/
theorem IsSupportedSOS.isSumSq {F : Finset (σ →₀ ℕ)} {p : MvPolynomial σ ℝ}
    (hp : IsSupportedSOS F p) : IsSumSq p := let ⟨_, g, _, hp⟩ := hp; hp ▸ IsSumSq.sum_sq .univ g

/-- Every polynomial in `IsSupportedSOS F` evaluates nonnegatively at every real point. -/
theorem IsSupportedSOS.eval_nonneg {F : Finset (σ →₀ ℕ)} {p : MvPolynomial σ ℝ}
    (hp : IsSupportedSOS F p) (x : σ → ℝ) : 0 ≤ eval x p :=
  MvPolynomial.isSumSq_eval_nonneg hp.isSumSq x

/-- If `∀ α ∈ F, α.degree ≤ d`, then `IsSupportedSOS F p` implies `IsBoundedDegreeSOS d p`. -/
theorem IsSupportedSOS.isBoundedDegreeSOS {F : Finset (σ →₀ ℕ)} {d : ℕ}
    (hF : ∀ α ∈ F, α.degree ≤ d) {p : MvPolynomial σ ℝ} (hp : IsSupportedSOS F p) :
    IsBoundedDegreeSOS d p := by
  obtain ⟨k, g, hg, rfl⟩ := hp; refine isBoundedDegreeSOS_iff.mpr ⟨k, g, fun j ↦ ?_, rfl⟩
  rw [MvPolynomial.totalDegree]; exact Finset.sup_le fun α hα ↦ hF α (hg j hα)

/-- If `∀ α ∈ F, α.degree ≤ d`, then `IsSupportedSOS F p` implies `p.totalDegree ≤ 2 * d`. -/
theorem IsSupportedSOS.totalDegree_le {F : Finset (σ →₀ ℕ)} {d : ℕ}
    (hF : ∀ α ∈ F, α.degree ≤ d) {p : MvPolynomial σ ℝ} (hp : IsSupportedSOS F p) :
    p.totalDegree ≤ 2 * d := (hp.isBoundedDegreeSOS hF).totalDegree_le

private lemma support_mul_subset_add [DecidableEq σ] (p q : MvPolynomial σ ℝ) :
    (p * q).support ⊆ p.support + q.support := by
  intro γ hγ; rw [mem_support_iff, coeff_mul] at hγ
  obtain ⟨⟨α, β⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  exact Finset.mem_add.mpr ⟨α, mem_support_iff.mpr (left_ne_zero_of_mul hne),
    β, mem_support_iff.mpr (right_ne_zero_of_mul hne), Finset.mem_antidiagonal.mp hmem⟩

/-- If `g.support ⊆ F`, then `(g ^ r).support ⊆ r • F` for every `r : ℕ`. -/
theorem support_pow_subset_nsmul [DecidableEq σ] {F : Finset (σ →₀ ℕ)}
    {g : MvPolynomial σ ℝ} (hg : g.support ⊆ F) (r : ℕ) : (g ^ r).support ⊆ r • F := by
  induction r with
  | zero =>
    rw [pow_zero, zero_nsmul, ← map_one MvPolynomial.C]
    exact support_C_subset_of_zero_mem (Finset.mem_zero.mpr rfl) 1
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (support_mul_subset_add (g ^ n) g).trans (Finset.add_subset_add ih hg)

/-- If `g.support ⊆ F`, then `g ^ (2 * r)` belongs to `IsSupportedSOS (r • F)` for every `r : ℕ`. -/
theorem isSupportedSOS_pow_two_mul [DecidableEq σ] {F : Finset (σ →₀ ℕ)}
    {g : MvPolynomial σ ℝ} (hg : g.support ⊆ F) (r : ℕ) : IsSupportedSOS (r • F) (g ^ (2 * r)) := by
  rw [mul_comm, pow_mul]; exact isSupportedSOS_sq (support_pow_subset_nsmul hg r)

/-- The polynomial `∑ α : F, ∑ β : F, C (Q α β) * monomial (α + β) 1` associated to `Q`. -/
noncomputable def supportedGramPoly {F : Finset (σ →₀ ℕ)} (Q : Matrix F F ℝ) : MvPolynomial σ ℝ :=
  ∑ α : F, ∑ β : F, MvPolynomial.C (Q α β) * monomial (α.val + β.val) 1

/-- Definitional formula for `Optimization.SumOfSquares.supportedGramPoly`. -/
theorem supportedGramPoly_def {F : Finset (σ →₀ ℕ)} (Q : Matrix F F ℝ) :
    supportedGramPoly Q =
        ∑ α : F, ∑ β : F, MvPolynomial.C (Q α β) * monomial (α.val + β.val) 1 := rfl

/-- The sparse Gram polynomial of the zero matrix is `0`. -/
@[simp] theorem supportedGramPoly_zero (F : Finset (σ →₀ ℕ)) :
    supportedGramPoly (0 : Matrix F F ℝ) = (0 : MvPolynomial σ ℝ) := by simp [supportedGramPoly_def]

/-- `Optimization.SumOfSquares.supportedGramPoly` is additive in the Gram matrix. -/
@[simp] theorem supportedGramPoly_add {F : Finset (σ →₀ ℕ)} (Q₁ Q₂ : Matrix F F ℝ) :
    supportedGramPoly (Q₁ + Q₂) = supportedGramPoly Q₁ + supportedGramPoly Q₂ := by
  simp only [supportedGramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `Optimization.SumOfSquares.supportedGramPoly` is homogeneous under real scaling. -/
@[simp] theorem supportedGramPoly_smul {F : Finset (σ →₀ ℕ)} (c : ℝ) (Q : Matrix F F ℝ) :
    supportedGramPoly (c • Q) = c • supportedGramPoly Q := by
  simp only [supportedGramPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- `Optimization.SumOfSquares.supportedGramPoly` commutes with finite sums of matrices. -/
theorem supportedGramPoly_sum {ι : Type*} {F : Finset (σ →₀ ℕ)} (s : Finset ι)
    (Q : ι → Matrix F F ℝ) :
    supportedGramPoly (∑ i ∈ s, Q i) = ∑ i ∈ s, supportedGramPoly (Q i) := by
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  rw [Finset.sum_insert hat, supportedGramPoly_add, ih, Finset.sum_insert hat]

/-- Transposing the Gram matrix leaves `Optimization.SumOfSquares.supportedGramPoly` unchanged. -/
@[simp] theorem supportedGramPoly_transpose {F : Finset (σ →₀ ℕ)} (Q : Matrix F F ℝ) :
    supportedGramPoly Qᵀ = supportedGramPoly Q := by
  simp only [supportedGramPoly_def, Matrix.transpose_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [add_comm β.val α.val]

/-- Pointwise evaluation of `supportedGramPoly Q` at `x : σ → ℝ` equals the quadratic form of `Q`
at `α ↦ eval x (monomial α.1 1)`. -/
theorem eval_supportedGramPoly {F : Finset (σ →₀ ℕ)} (Q : Matrix F F ℝ) (x : σ → ℝ) :
    eval x (supportedGramPoly Q) =
      dotProduct (fun α : F ↦ eval x (monomial α.val 1))
        (Q.mulVec (fun α : F ↦ eval x (monomial α.val 1))) := by
  simp only [supportedGramPoly_def, map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show monomial (α.val + β.val) (1 : ℝ) = monomial α.val 1 * monomial β.val 1 by
    rw [monomial_mul_monomial, one_mul], map_mul]; ring

/-- The sparse Gram polynomial of `c cᵀ` equals `(∑ α : F, C (c α) * monomial α.1 1) ^ 2`. -/
theorem supportedGramPoly_vecMulVec {F : Finset (σ →₀ ℕ)} (c : F → ℝ) :
    supportedGramPoly (Matrix.vecMulVec c c) =
      (∑ α : F, MvPolynomial.C (c α) * monomial α.val 1) ^ 2 := by
  rw [supportedGramPoly_def, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, map_mul]
  rw [show monomial (α.val + β.val) (1 : ℝ) = monomial α.val 1 * monomial β.val 1 by
    rw [monomial_mul_monomial, one_mul]]; ring

private lemma eq_sum_finset_of_support_subset {F : Finset (σ →₀ ℕ)} {g : MvPolynomial σ ℝ}
    (hg : g.support ⊆ F) : g = ∑ α : F, MvPolynomial.C (g.coeff α.val) * monomial α.val 1 := by
  classical
  have hsub : g.support ⊆ (Finset.univ : Finset F).map ⟨Subtype.val, Subtype.val_injective⟩ :=
    fun s hs ↦ Finset.mem_map.mpr ⟨⟨s, hg hs⟩, Finset.mem_univ _, rfl⟩
  calc g = ∑ s ∈ g.support, monomial s (g.coeff s) := g.as_sum
    _ = ∑ s ∈ (Finset.univ : Finset F).map ⟨Subtype.val, Subtype.val_injective⟩,
          monomial s (g.coeff s) :=
        Finset.sum_subset hsub fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : F, monomial α.val (g.coeff α.val) := by rw [Finset.sum_map]; rfl
    _ = ∑ α : F, MvPolynomial.C (g.coeff α.val) * monomial α.val 1 :=
        Finset.sum_congr rfl fun α _ ↦ by rw [C_mul_monomial, mul_one]

private lemma support_sum_finset_subset {F : Finset (σ →₀ ℕ)} (c : F → ℝ) :
    (∑ α : F, MvPolynomial.C (c α) * monomial α.val (1 : ℝ)).support ⊆ F := by
  classical
  refine support_sum.trans (Finset.biUnion_subset.mpr fun α _ β hβ ↦ ?_)
  rw [C_mul_monomial, mul_one, mem_support_iff, coeff_monomial] at hβ
  split_ifs at hβ with h; · exact h.symm ▸ α.property
  exact absurd rfl hβ

private lemma posSemidef_finset_sum {ι n : Type*} {s : Finset ι}
    {A : ι → Matrix n n ℝ} (hA : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  refine Finset.induction_on s
    (fun _ ↦ by simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero)
    (fun a t hat ih hAt ↦ ?_) hA
  rw [Finset.sum_insert hat]
  exact (hAt a (t.mem_insert_self a)).add (ih fun i hi ↦ hAt i (Finset.mem_insert_of_mem hi))

/-- **Sparse Gram-Matrix LMI Characterization**: `IsSupportedSOS F p` holds if and only if
`p = supportedGramPoly Q` for some positive semidefinite matrix `Q : Matrix F F ℝ`. -/
theorem isSupportedSOS_iff_exists_posSemidef {F : Finset (σ →₀ ℕ)} {p : MvPolynomial σ ℝ} :
    IsSupportedSOS F p ↔ ∃ Q : Matrix F F ℝ, Q.PosSemidef ∧ supportedGramPoly Q = p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, g, hg, rfl⟩; let c : Fin k → F → ℝ := fun j α ↦ (g j).coeff α.val
    refine ⟨∑ j : Fin k, Matrix.vecMulVec (c j) (c j), posSemidef_finset_sum fun j _ ↦ ?_, ?_⟩
    · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (c j)
    · rw [supportedGramPoly_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [supportedGramPoly_vecMulVec, ← eq_sum_finset_of_support_subset (hg j)]
  · rintro ⟨Q, hQ, rfl⟩; classical
    open scoped MatrixOrder in
    let R := CFC.sqrt Q
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
    have hR_symm : ∀ α γ : F, R α γ = R γ α := fun α γ ↦ by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hR_psd.isHermitian γ) α
    have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
    have hQ_eq : Q = ∑ γ : F, Matrix.vecMulVec (fun α ↦ R γ α) (fun α ↦ R γ α) := by
      ext α β; rw [← hRR, Matrix.mul_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [Matrix.vecMulVec_apply, hR_symm α γ]
    let e := Fintype.equivFin F
    refine ⟨Fintype.card F, fun j ↦ ∑ α : F, MvPolynomial.C (R (e.symm j) α) * monomial α.val 1,
      fun _ ↦ support_sum_finset_subset _, ?_⟩
    rw [hQ_eq, supportedGramPoly_sum]; conv_lhs => arg 2; ext γ; rw [supportedGramPoly_vecMulVec]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm

/-- The sparse Gram polynomial of any positive semidefinite `Q` belongs to `IsSupportedSOS F`. -/
theorem isSupportedSOS_supportedGramPoly_of_posSemidef {F : Finset (σ →₀ ℕ)}
    {Q : Matrix F F ℝ} (hQ : Q.PosSemidef) : IsSupportedSOS F (supportedGramPoly Q) :=
  isSupportedSOS_iff_exists_posSemidef.mpr ⟨Q, hQ, rfl⟩

end SupportedSOS

/-! ### Variable-subset sum-of-squares cones (`IsVarsBoundedSOS`, `IsVarsSOS`) -/

section VarsSOS

variable {σ : Type*}

/-- A real multivariate polynomial `p : MvPolynomial σ ℝ` belongs to `IsVarsBoundedSOS d C` if it
is a finite sum of squares of polynomials in `MvPolynomial.supported ℝ C` of total degree `≤ d`. -/
def IsVarsBoundedSOS (d : ℕ) (C : Set σ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
    (∀ j, g j ∈ MvPolynomial.supported ℝ C ∧ (g j).totalDegree ≤ d) ∧ p = ∑ j, g j ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.IsVarsBoundedSOS`. -/
theorem isVarsBoundedSOS_def (d : ℕ) (C : Set σ) (p : MvPolynomial σ ℝ) :
    IsVarsBoundedSOS d C p = (∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
      (∀ j, g j ∈ MvPolynomial.supported ℝ C ∧ (g j).totalDegree ≤ d) ∧ p = ∑ j, g j ^ 2) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsVarsBoundedSOS`. -/
theorem isVarsBoundedSOS_iff {d : ℕ} {C : Set σ} {p : MvPolynomial σ ℝ} :
    IsVarsBoundedSOS d C p ↔ ∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
      (∀ j, g j ∈ MvPolynomial.supported ℝ C ∧ (g j).totalDegree ≤ d) ∧ p = ∑ j, g j ^ 2 := Iff.rfl

/-- A real multivariate polynomial `p : MvPolynomial σ ℝ` belongs to `IsVarsSOS C` if it is a
finite sum of squares of polynomials in `MvPolynomial.supported ℝ C`. -/
def IsVarsSOS (C : Set σ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
    (∀ j, g j ∈ MvPolynomial.supported ℝ C) ∧ p = ∑ j, g j ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.IsVarsSOS`. -/
theorem isVarsSOS_def (C : Set σ) (p : MvPolynomial σ ℝ) :
    IsVarsSOS C p = (∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
      (∀ j, g j ∈ MvPolynomial.supported ℝ C) ∧ p = ∑ j, g j ^ 2) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsVarsSOS`. -/
theorem isVarsSOS_iff {C : Set σ} {p : MvPolynomial σ ℝ} :
    IsVarsSOS C p ↔ ∃ (k : ℕ) (g : Fin k → MvPolynomial σ ℝ),
      (∀ j, g j ∈ MvPolynomial.supported ℝ C) ∧ p = ∑ j, g j ^ 2 := Iff.rfl

/-- Zero belongs to `IsVarsBoundedSOS d C` for every `d` and `C`. -/
theorem isVarsBoundedSOS_zero (d : ℕ) (C : Set σ) : IsVarsBoundedSOS d C 0 :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- Zero belongs to `IsVarsSOS C` for every `C : Set σ`. -/
theorem isVarsSOS_zero (C : Set σ) : IsVarsSOS C 0 := ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- The square of a `C`-supported polynomial of degree at most `d` satisfies `IsVarsBoundedSOS`. -/
theorem isVarsBoundedSOS_sq {d : ℕ} {C : Set σ} {g : MvPolynomial σ ℝ}
    (hg : g ∈ MvPolynomial.supported ℝ C) (hdeg : g.totalDegree ≤ d) :
    IsVarsBoundedSOS d C (g ^ 2) := ⟨1, fun _ ↦ g, fun _ ↦ ⟨hg, hdeg⟩, by simp⟩

/-- The square of any `C`-supported polynomial belongs to `IsVarsSOS C`. -/
theorem isVarsSOS_sq {C : Set σ} {g : MvPolynomial σ ℝ} (hg : g ∈ MvPolynomial.supported ℝ C) :
    IsVarsSOS C (g ^ 2) := ⟨1, fun _ ↦ g, fun _ ↦ hg, by simp⟩

/-- Every nonnegative real constant polynomial belongs to `IsVarsBoundedSOS d C`. -/
theorem isVarsBoundedSOS_C (d : ℕ) (C : Set σ) {r : ℝ} (hr : 0 ≤ r) :
    IsVarsBoundedSOS d C (MvPolynomial.C r) := by
  rw [show (MvPolynomial.C r : MvPolynomial σ ℝ) = MvPolynomial.C (Real.sqrt r) ^ 2 by
    rw [← map_pow, Real.sq_sqrt hr]]
  exact isVarsBoundedSOS_sq ((MvPolynomial.supported ℝ C).algebraMap_mem (Real.sqrt r)) (by simp)

/-- Every nonnegative real constant polynomial belongs to `IsVarsSOS C`. -/
theorem isVarsSOS_C (C : Set σ) {r : ℝ} (hr : 0 ≤ r) : IsVarsSOS C (MvPolynomial.C r) :=
  let ⟨k, g, hg, hp⟩ := isVarsBoundedSOS_C 0 C hr; ⟨k, g, fun j ↦ (hg j).1, hp⟩

/-- The constant polynomial `1` belongs to `IsVarsBoundedSOS d C` for every `d` and `C`. -/
theorem isVarsBoundedSOS_one (d : ℕ) (C : Set σ) : IsVarsBoundedSOS d C 1 := by
  simpa only [map_one] using isVarsBoundedSOS_C d C zero_le_one

/-- The constant polynomial `1` belongs to `IsVarsSOS C` for every `C : Set σ`. -/
theorem isVarsSOS_one (C : Set σ) : IsVarsSOS C 1 := by
  simpa only [map_one] using isVarsSOS_C C zero_le_one

/-- `IsVarsBoundedSOS d C` is closed under addition. -/
theorem IsVarsBoundedSOS.add {d : ℕ} {C : Set σ} {p q : MvPolynomial σ ℝ}
    (hp : IsVarsBoundedSOS d C p) (hq : IsVarsBoundedSOS d C q) : IsVarsBoundedSOS d C (p + q) := by
  obtain ⟨k₁, g₁, hg₁, rfl⟩ := hp; obtain ⟨k₂, g₂, hg₂, rfl⟩ := hq
  exact ⟨k₁ + k₂, Fin.addCases g₁ g₂, fun j ↦ Fin.addCases
    (fun i ↦ by simpa only [Fin.addCases_left] using hg₁ i)
    (fun i ↦ by simpa only [Fin.addCases_right] using hg₂ i) j, (sum_addCases_sq g₁ g₂).symm⟩

/-- `IsVarsSOS C` is closed under addition. -/
theorem IsVarsSOS.add {C : Set σ} {p q : MvPolynomial σ ℝ}
    (hp : IsVarsSOS C p) (hq : IsVarsSOS C q) : IsVarsSOS C (p + q) := by
  obtain ⟨k₁, g₁, hg₁, rfl⟩ := hp; obtain ⟨k₂, g₂, hg₂, rfl⟩ := hq
  exact ⟨k₁ + k₂, Fin.addCases g₁ g₂, fun j ↦ Fin.addCases
    (fun i ↦ by simpa only [Fin.addCases_left] using hg₁ i)
    (fun i ↦ by simpa only [Fin.addCases_right] using hg₂ i) j, (sum_addCases_sq g₁ g₂).symm⟩

/-- `IsVarsBoundedSOS d C` is closed under nonnegative real scalar multiplication. -/
theorem IsVarsBoundedSOS.smul {d : ℕ} {C : Set σ} {c : ℝ} (hc : 0 ≤ c)
    {p : MvPolynomial σ ℝ} (hp : IsVarsBoundedSOS d C p) : IsVarsBoundedSOS d C (c • p) := by
  obtain ⟨k, g, hg, rfl⟩ := hp
  refine ⟨k, fun j ↦ Real.sqrt c • g j, fun j ↦ ⟨(MvPolynomial.supported ℝ C).smul_mem (hg j).1 _,
    (totalDegree_smul_le _ _).trans (hg j).2⟩, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_pow, Real.sq_sqrt hc]

/-- `IsVarsSOS C` is closed under nonnegative real scalar multiplication. -/
theorem IsVarsSOS.smul {C : Set σ} {c : ℝ} (hc : 0 ≤ c)
    {p : MvPolynomial σ ℝ} (hp : IsVarsSOS C p) : IsVarsSOS C (c • p) := by
  obtain ⟨k, g, hg, rfl⟩ := hp
  refine ⟨k, fun j ↦ Real.sqrt c • g j,
    fun j ↦ (MvPolynomial.supported ℝ C).smul_mem (hg j) _, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_pow, Real.sq_sqrt hc]

/-- Finite sums of polynomials in `IsVarsBoundedSOS d C` remain in `IsVarsBoundedSOS d C`. -/
theorem IsVarsBoundedSOS.sum {ι : Type*} {d : ℕ} {C : Set σ} {s : Finset ι}
    {f : ι → MvPolynomial σ ℝ} (hf : ∀ i ∈ s, IsVarsBoundedSOS d C (f i)) :
    IsVarsBoundedSOS d C (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s
    (fun _ ↦ by simpa only [Finset.sum_empty] using isVarsBoundedSOS_zero d C)
    (fun a t hat ih hft ↦ ?_) hf
  rw [Finset.sum_insert hat]
  exact (hft a (t.mem_insert_self a)).add (ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))

/-- Finite sums of polynomials in `IsVarsSOS C` remain in `IsVarsSOS C`. -/
theorem IsVarsSOS.sum {ι : Type*} {C : Set σ} {s : Finset ι}
    {f : ι → MvPolynomial σ ℝ} (hf : ∀ i ∈ s, IsVarsSOS C (f i)) :
    IsVarsSOS C (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s (fun _ ↦ by simpa only [Finset.sum_empty] using isVarsSOS_zero C)
    (fun a t hat ih hft ↦ ?_) hf
  rw [Finset.sum_insert hat]
  exact (hft a (t.mem_insert_self a)).add (ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))

/-- For every `d` and `C`, `{p : MvPolynomial σ ℝ | IsVarsBoundedSOS d C p}` is convex. -/
theorem convex_setOf_isVarsBoundedSOS (d : ℕ) (C : Set σ) :
    Convex ℝ {p : MvPolynomial σ ℝ | IsVarsBoundedSOS d C p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

/-- For every `C : Set σ`, `{p : MvPolynomial σ ℝ | IsVarsSOS C p}` is convex. -/
theorem convex_setOf_isVarsSOS (C : Set σ) : Convex ℝ {p : MvPolynomial σ ℝ | IsVarsSOS C p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

/-- Joint monotonicity of `IsVarsBoundedSOS d C` in the half-degree `d` and variable set `C`. -/
theorem IsVarsBoundedSOS.mono {d₁ d₂ : ℕ} {C₁ C₂ : Set σ} (hd : d₁ ≤ d₂) (hC : C₁ ⊆ C₂)
    {p : MvPolynomial σ ℝ} (hp : IsVarsBoundedSOS d₁ C₁ p) : IsVarsBoundedSOS d₂ C₂ p :=
  let ⟨k, g, hg, hp⟩ := hp
  ⟨k, g, fun j ↦ ⟨MvPolynomial.supported_mono hC (hg j).1, (hg j).2.trans hd⟩, hp⟩

/-- Monotonicity of `IsVarsSOS C` in the variable subset `C`. -/
theorem IsVarsSOS.mono {C₁ C₂ : Set σ} (hC : C₁ ⊆ C₂) {p : MvPolynomial σ ℝ} (hp : IsVarsSOS C₁ p) :
    IsVarsSOS C₂ p :=
  let ⟨k, g, hg, hp⟩ := hp; ⟨k, g, fun j ↦ MvPolynomial.supported_mono hC (hg j), hp⟩

/-- Forgetting the half-degree bound maps `IsVarsBoundedSOS d C` into `IsVarsSOS C`. -/
theorem IsVarsBoundedSOS.isVarsSOS {d : ℕ} {C : Set σ} {p : MvPolynomial σ ℝ}
    (hp : IsVarsBoundedSOS d C p) : IsVarsSOS C p :=
  let ⟨k, g, hg, hp⟩ := hp; ⟨k, g, fun j ↦ (hg j).1, hp⟩

/-- Forgetting variable support maps `IsVarsBoundedSOS d C` into `IsBoundedDegreeSOS d`. -/
theorem IsVarsBoundedSOS.isBoundedDegreeSOS {d : ℕ} {C : Set σ} {p : MvPolynomial σ ℝ}
    (hp : IsVarsBoundedSOS d C p) : IsBoundedDegreeSOS d p :=
  let ⟨k, g, hg, hp⟩ := hp; isBoundedDegreeSOS_iff.mpr ⟨k, g, fun j ↦ (hg j).2, hp⟩

/-- Every polynomial in `IsVarsSOS C` belongs to `MvPolynomial.supported ℝ C`. -/
theorem IsVarsSOS.mem_supported {C : Set σ} {p : MvPolynomial σ ℝ} (hp : IsVarsSOS C p) :
    p ∈ MvPolynomial.supported ℝ C := by
  obtain ⟨_, g, hg, rfl⟩ := hp
  exact (MvPolynomial.supported ℝ C).sum_mem fun j _ ↦ (MvPolynomial.supported ℝ C).pow_mem (hg j) 2

/-- Every polynomial in `IsVarsSOS C` is a sum of squares (`IsSumSq`). -/
theorem IsVarsSOS.isSumSq {C : Set σ} {p : MvPolynomial σ ℝ} (hp : IsVarsSOS C p) : IsSumSq p :=
  let ⟨_, g, _, hp⟩ := hp; hp ▸ IsSumSq.sum_sq Finset.univ g

/-- Every polynomial in `IsVarsSOS C` evaluates nonnegatively at every real point. -/
theorem IsVarsSOS.eval_nonneg {C : Set σ} {p : MvPolynomial σ ℝ} (hp : IsVarsSOS C p)
    (x : σ → ℝ) : 0 ≤ eval x p := MvPolynomial.isSumSq_eval_nonneg hp.isSumSq x

/-- `IsVarsSOS C p` is the union over all half-degrees `d : ℕ` of `IsVarsBoundedSOS d C p`. -/
theorem isVarsSOS_iff_exists_isVarsBoundedSOS {C : Set σ} {p : MvPolynomial σ ℝ} :
    IsVarsSOS C p ↔ ∃ d : ℕ, IsVarsBoundedSOS d C p :=
  ⟨fun ⟨k, g, hg, hp⟩ ↦ ⟨Finset.univ.sup fun j : Fin k ↦ (g j).totalDegree, k, g,
    fun j ↦ ⟨hg j, Finset.le_sup (f := fun j : Fin k ↦ (g j).totalDegree) (Finset.mem_univ j)⟩, hp⟩,
    fun ⟨_, hp⟩ ↦ hp.isVarsSOS⟩

/-- On `Set.univ`, `IsVarsBoundedSOS d Set.univ` coincides with `IsBoundedDegreeSOS d`. -/
theorem isVarsBoundedSOS_univ_iff {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsVarsBoundedSOS d (Set.univ : Set σ) p ↔ IsBoundedDegreeSOS d p := by
  rw [isVarsBoundedSOS_iff, isBoundedDegreeSOS_iff]; simp [MvPolynomial.supported_univ]

/-- On `Set.univ`, `IsVarsSOS Set.univ` coincides with `IsSumSq`. -/
theorem isVarsSOS_univ_iff {p : MvPolynomial σ ℝ} :
    IsVarsSOS (Set.univ : Set σ) p ↔ IsSumSq p := by
  rw [isVarsSOS_iff_exists_isVarsBoundedSOS, isSumSq_iff_exists_isBoundedDegreeSOS]
  simp only [isVarsBoundedSOS_univ_iff]

/-- **Subtype Rename Equivalence for Variable-Subset SOS**: `IsVarsSOS C p` holds if and only if
`p = MvPolynomial.rename Subtype.val q` for some `q : MvPolynomial C ℝ` satisfying `IsSumSq q`. -/
theorem isVarsSOS_iff_exists_rename_isSumSq {C : Set σ} {p : MvPolynomial σ ℝ} :
    IsVarsSOS C p ↔ ∃ q : MvPolynomial C ℝ, IsSumSq q ∧ MvPolynomial.rename Subtype.val q = p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, g, hg, rfl⟩
    have hex : ∀ j : Fin k, ∃ q : MvPolynomial C ℝ, MvPolynomial.rename Subtype.val q = g j :=
      fun j ↦ by have h := hg j; rwa [MvPolynomial.supported_eq_range_rename, AlgHom.mem_range] at h
    choose q hq using hex
    refine ⟨∑ j : Fin k, q j ^ 2, IsSumSq.sum_sq Finset.univ q, ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow, hq j]
  · rintro ⟨q, hq, rfl⟩; induction hq with
    | zero => simpa only [map_zero] using isVarsSOS_zero C
    | @sq_add a b _ ih =>
      rw [map_add, map_mul, ← sq]
      exact (isVarsSOS_sq (by rw [MvPolynomial.supported_eq_range_rename]; exact ⟨a, rfl⟩)).add ih

end VarsSOS

/-! ### Running intersection property and Grimm–Netzer–Schweighofer decomposition -/

section RunningIntersection

/-- A finite family of variable subsets `C : Fin p → Set σ` satisfies the *running intersection
property* (RIP) if for every `h : Fin p` with `h + 1 < p`, `C (h + 1) ∩ ⋃_{s ≤ h} C s ⊆ C t` for
some earlier index `t ≤ h`. -/
def HasRunningIntersection {σ : Type*} {p : ℕ} (C : Fin p → Set σ) : Prop :=
  ∀ (h : Fin p) (hh : h.val + 1 < p),
    ∃ t : Fin p, t.val ≤ h.val ∧ C ⟨h.val + 1, hh⟩ ∩ (⋃ (s : Fin p) (_ : s.val ≤ h.val), C s) ⊆ C t

/-- Definitional formula for `Optimization.SumOfSquares.HasRunningIntersection`. -/
theorem hasRunningIntersection_def {σ : Type*} {p : ℕ} (C : Fin p → Set σ) :
    HasRunningIntersection C = (∀ (h : Fin p) (hh : h.val + 1 < p),
      ∃ t : Fin p, t.val ≤ h.val ∧
        C ⟨h.val + 1, hh⟩ ∩ (⋃ (s : Fin p) (_ : s.val ≤ h.val), C s) ⊆ C t) := rfl

/-- Characterization of `Optimization.SumOfSquares.HasRunningIntersection`. -/
theorem hasRunningIntersection_iff {σ : Type*} {p : ℕ} {C : Fin p → Set σ} :
    HasRunningIntersection C ↔ ∀ (h : Fin p) (hh : h.val + 1 < p),
      ∃ t : Fin p, t.val ≤ h.val ∧
        C ⟨h.val + 1, hh⟩ ∩ (⋃ (s : Fin p) (_ : s.val ≤ h.val), C s) ⊆ C t := Iff.rfl

/-- Every family of at most one variable subset (`p ≤ 1`) satisfies `HasRunningIntersection`. -/
theorem hasRunningIntersection_of_le_one {σ : Type*} {p : ℕ} (hp : p ≤ 1) (C : Fin p → Set σ) :
    HasRunningIntersection C := fun _ hh ↦ by omega

/-- Restricting a family `C : Fin p → Set σ` satisfying `HasRunningIntersection` to any prefix
`Fin q` (`q ≤ p`) preserves `HasRunningIntersection`. -/
theorem HasRunningIntersection.castLE {σ : Type*} {p q : ℕ} (hqp : q ≤ p) {C : Fin p → Set σ}
    (hC : HasRunningIntersection C) :
    HasRunningIntersection (fun i : Fin q ↦ C (Fin.castLE hqp i)) := by
  intro h hh; obtain ⟨t, hth, hsub⟩ := hC (Fin.castLE hqp h) (hh.trans_le hqp)
  refine ⟨⟨t.val, hth.trans_lt h.isLt⟩, hth, ?_⟩; dsimp only
  rw [show Fin.castLE hqp ⟨t.val, hth.trans_lt h.isLt⟩ = t from Fin.ext rfl]
  refine Set.Subset.trans (Set.inter_subset_inter_right _ fun x hx ↦ ?_) hsub
  rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
  exact Set.mem_iUnion₂.mpr ⟨Fin.castLE hqp s, hs, hxs⟩

private lemma eval_eq_of_mem_supported {σ : Type*} {W : Set σ} {q : MvPolynomial σ ℝ}
    (hq : q ∈ MvPolynomial.supported ℝ W) {x₁ x₂ : σ → ℝ}
    (hx : ∀ i ∈ W, x₁ i = x₂ i) : eval x₁ q = eval x₂ q := by
  rw [MvPolynomial.supported_eq_range_rename, AlgHom.mem_range] at hq; obtain ⟨q₀, rfl⟩ := hq
  have hfun : x₁ ∘ (Subtype.val : W → σ) = x₂ ∘ Subtype.val := funext fun ⟨i, hi⟩ ↦ hx i hi
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, hfun]

private lemma continuous_min_fiber {X Z : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Z] [CompactSpace Z] [Nonempty Z] {F : X × Z → ℝ} (hF : Continuous F) :
    ∃ φ : C(X, ℝ), (∀ (x : X) (z : Z), φ x ≤ F (x, z)) ∧ ∀ x : X, ∃ z : Z, φ x = F (x, z) := by
  have hex : ∀ x : X, ∃ z₀ : Z, ∀ z : Z, F (x, z₀) ≤ F (x, z) := fun x ↦
    let ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (hF.comp (Continuous.prodMk_right x)).continuousOn
    ⟨z₀, fun z ↦ hz₀ (Set.mem_univ z)⟩
  choose z₀ hz₀ using hex
  refine ⟨⟨fun x ↦ F (x, z₀ x), Metric.continuous_iff.mpr fun x ε hε ↦ ?_⟩,
    fun x z ↦ hz₀ x z, fun x ↦ ⟨z₀ x, rfl⟩⟩
  obtain ⟨η, hη_pos, huc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF) ε hε
  refine ⟨η, hη_pos, fun x' hx' ↦ ?_⟩
  have hd₀ : dist (x', z₀ x) (x, z₀ x) < η := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hx'
  have hd₁ : dist (x', z₀ x') (x, z₀ x') < η := by
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hx'
  have hu₀ := abs_lt.mp (by simpa only [Real.dist_eq] using huc hd₀)
  have hu₁ := abs_lt.mp (by simpa only [Real.dist_eq] using huc hd₁)
  have hle₀ := hz₀ x' (z₀ x); have hle₁ := hz₀ x (z₀ x')
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma exists_mvPolynomial_approx_on_compact {τ : Type*} {K : Set (τ → ℝ)}
    (hK : IsCompact K) (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial τ ℝ, ∀ y : K, |eval y.val q - f y| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let evalHom : MvPolynomial τ ℝ →ₐ[ℝ] C(K, ℝ) :=
    { toFun := fun q ↦ ⟨fun y : K ↦ eval y.val q,
        (MvPolynomial.continuous_eval q).comp continuous_subtypeVal⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp }
  have hsep : evalHom.range.SeparatesPoints := fun y₁ y₂ hy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : τ, y₁.val i ≠ y₂.val i := by
      by_contra hall; push Not at hall; exact hy (Subtype.ext (funext hall))
    exact ⟨fun y : K ↦ y.val i, ⟨evalHom (X i), ⟨X i, rfl⟩, by ext y; simp [evalHom]⟩, hi⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    evalHom.range hsep
  have hf_mem : f ∈ closure (evalHom.range : Set C(K, ℝ)) :=
    show f ∈ evalHom.range.topologicalClosure by rw [hdense]; trivial
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hf_mem ε hε
  obtain ⟨q, rfl⟩ : ∃ q, evalHom q = g := hg_mem
  refine ⟨q, fun y ↦ ?_⟩
  have hlt := (ContinuousMap.dist_apply_le_dist y).trans_lt (by rwa [dist_comm])
  simpa only [evalHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    ContinuousMap.coe_mk, Real.dist_eq] using hlt

private lemma exists_splitting_poly_step {σ : Type*} [Finite σ]
    {S : σ → Set ℝ} (hS_ne : ∀ i, (S i).Nonempty) (hS_comp : ∀ i, IsCompact (S i))
    {U C_last : Set σ} {Φ ψ : MvPolynomial σ ℝ}
    (hΦ_supp : Φ ∈ MvPolynomial.supported ℝ U) (hψ_supp : ψ ∈ MvPolynomial.supported ℝ C_last)
    (hpos : ∀ x ∈ Set.pi Set.univ S, 0 < eval x (Φ + ψ)) :
    ∃ q ∈ MvPolynomial.supported ℝ (C_last ∩ U),
      (∀ x ∈ Set.pi Set.univ S, 0 < eval x (Φ + q)) ∧
      (∀ x ∈ Set.pi Set.univ S, 0 < eval x (ψ - q)) := by
  cases nonempty_fintype σ; classical
  set B : Set (σ → ℝ) := Set.pi Set.univ S; set I : Set σ := C_last ∩ U
  have hB_ne : B.Nonempty := ⟨fun i ↦ (hS_ne i).some, fun i _ ↦ (hS_ne i).some_mem⟩
  have hB_comp : IsCompact B := isCompact_univ_pi hS_comp
  obtain ⟨x_min, hx_min, hmin⟩ := hB_comp.exists_isMinOn hB_ne
    (MvPolynomial.continuous_eval (Φ + ψ)).continuousOn
  let δ : ℝ := eval x_min (Φ + ψ) / 2; have hδ_pos : 0 < δ := half_pos (hpos x_min hx_min)
  have h2δ_le : ∀ x ∈ B, 2 * δ ≤ eval x Φ + eval x ψ := fun x hx ↦ by
    have hle : eval x_min (Φ + ψ) ≤ eval x (Φ + ψ) := hmin hx
    dsimp [δ]; simp only [map_add] at hle ⊢; linarith
  let B_I : Set (I → ℝ) := Set.pi Set.univ (fun i : I ↦ S i.val)
  have hBI_comp : IsCompact B_I := isCompact_univ_pi fun i : I ↦ hS_comp i.val
  have : CompactSpace B_I := isCompact_iff_compactSpace.mp hBI_comp
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
  have : Nonempty B := hB_ne.to_subtype
  let splice : (I → ℝ) → (σ → ℝ) → (σ → ℝ) := fun y z i ↦ if hi : i ∈ I then y ⟨i, hi⟩ else z i
  have hsplice_cont : Continuous (fun p : B_I × B ↦ eval (splice p.1.val p.2.val) ψ) := by
    refine (MvPolynomial.continuous_eval ψ).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i ∈ I <;> simp only [splice, hi, ↓reduceDIte]
    · exact (continuous_apply (⟨i, hi⟩ : I)).comp (continuous_subtypeVal.comp continuous_fst)
    · exact (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
  obtain ⟨φ, hφ_le, hφ_att⟩ := continuous_min_fiber hsplice_cont
  have hΦ_add_φ : ∀ (x : σ → ℝ) (hx : x ∈ B),
      2 * δ ≤ eval x Φ + φ ⟨fun i : I ↦ x i.val, fun i _ ↦ hx i.val trivial⟩ := by
    intro x hx; let y : B_I := ⟨fun i : I ↦ x i.val, fun i _ ↦ hx i.val trivial⟩
    obtain ⟨z, hz_eq⟩ := hφ_att y; let x' : σ → ℝ := fun i ↦ if i ∈ U then x i else z.val i
    have hx'_mem : x' ∈ B := fun i _ ↦ by
      dsimp [x']; split_ifs
      · exact hx i trivial
      · exact z.property i trivial
    have hevΦ := eval_eq_of_mem_supported hΦ_supp (x₁ := x') (x₂ := x) fun i hi ↦ by simp [x', hi]
    have hevψ : eval x' ψ = φ y := by
      rw [hz_eq]; refine eval_eq_of_mem_supported hψ_supp fun i hi_last ↦ ?_
      by_cases hiU : i ∈ U
      · have hiI : i ∈ I := ⟨hi_last, hiU⟩; simp [x', splice, y, hiU, hiI]
      · have hiI : i ∉ I := fun h ↦ hiU h.2; simp [x', splice, hiU, hiI]
    have hbound := h2δ_le x' hx'_mem; rwa [hevΦ, hevψ] at hbound
  obtain ⟨q₀, hq₀⟩ := exists_mvPolynomial_approx_on_compact hBI_comp
    (φ - ContinuousMap.const B_I δ) (half_pos hδ_pos)
  let q : MvPolynomial σ ℝ := MvPolynomial.rename (Subtype.val : I → σ) q₀
  have hq_mem : q ∈ MvPolynomial.supported ℝ I := by
    rw [MvPolynomial.supported_eq_range_rename]; exact ⟨q₀, rfl⟩
  have hq_eval : ∀ (x : σ → ℝ) (hx : x ∈ B),
      |eval x q - (φ ⟨fun i : I ↦ x i.val, fun i _ ↦ hx i.val trivial⟩ - δ)| < δ / 2 :=
          fun x hx ↦ by
    simpa only [q, MvPolynomial.eval_rename, Function.comp_def, sub_apply,
      ContinuousMap.const_apply] using hq₀ ⟨fun i : I ↦ x i.val, fun i _ ↦ hx i.val trivial⟩
  refine ⟨q, hq_mem, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [map_add]; linarith [(abs_lt.mp (hq_eval x hx)).1, hΦ_add_φ x hx]
  · let y : B_I := ⟨fun i : I ↦ x i.val, fun i _ ↦ hx i.val trivial⟩
    have hid : splice y.val x = x := by ext i; dsimp [splice, y]; split_ifs <;> rfl
    rw [map_sub]; linarith [(abs_lt.mp (hq_eval x hx)).2, show φ y ≤ eval x ψ by
      simpa only [hid] using hφ_le y ⟨x, hx⟩]

/-- **Grimm–Netzer–Schweighofer Positive Decomposition Theorem** (2007, Lemma 3): let `σ` be a
finite variable set (`[Finite σ]`), let `S : σ → Set ℝ` be a family of nonempty compact real sets,
and set `B := Set.pi Set.univ S`. If `C : Fin p → Set σ` satisfies `HasRunningIntersection C` and
`fHat : Fin p → MvPolynomial σ ℝ` satisfies `fHat h ∈ MvPolynomial.supported ℝ (C h)` for every `h`
with `∑ h, fHat h` strictly positive on `B`, then there exist polynomials
`g : Fin p → MvPolynomial σ ℝ` with `g h ∈ MvPolynomial.supported ℝ (C h)` and `0 < eval x (g h)`
on `B` for every `h` such that `∑ h, g h = ∑ h, fHat h`. -/
theorem exists_supported_pos_decomp_of_hasRunningIntersection {σ : Type*} [Finite σ]
    {S : σ → Set ℝ} (hS_ne : ∀ i, (S i).Nonempty) (hS_comp : ∀ i, IsCompact (S i))
    {p : ℕ} {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    {fHat : Fin p → MvPolynomial σ ℝ} (hfHat : ∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h))
    (hpos : ∀ x ∈ Set.pi Set.univ S, 0 < eval x (∑ h, fHat h)) :
    ∃ g : Fin p → MvPolynomial σ ℝ, (∀ h, g h ∈ MvPolynomial.supported ℝ (C h)) ∧
      (∀ h, ∀ x ∈ Set.pi Set.univ S, 0 < eval x (g h)) ∧ ∑ h, g h = ∑ h, fHat h := by
  cases nonempty_fintype σ; classical
  induction p with
  | zero =>
    have h0 := hpos (fun i ↦ (hS_ne i).some) (fun i _ ↦ (hS_ne i).some_mem); simp at h0
  | succ m ihm =>
    cases m with
    | zero =>
      refine ⟨fHat, hfHat, fun h x hx ↦ ?_, rfl⟩
      rw [Fin.eq_zero h]; have hp1 := hpos x hx; rwa [Fin.sum_univ_one] at hp1
    | succ k =>
      let C' : Fin (k + 1) → Set σ := fun s ↦ C (Fin.castSucc s)
      have hrip' : HasRunningIntersection C' := hrip.castLE (Nat.le_succ (k + 1))
      let U : Set σ := ⋃ s : Fin (k + 1), C' s; let C_last : Set σ := C (Fin.last (k + 1))
      obtain ⟨t₀, ht₀, hI_sub₀⟩ :=
        hrip ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ (Nat.lt_succ_self (k + 1))
      let t : Fin (k + 1) := ⟨t₀.val, Nat.lt_succ_of_le ht₀⟩
      have hI_sub_t : C_last ∩ U ⊆ C' t := by
        rw [show C' t = C t₀ from congrArg C (Fin.ext rfl)]; refine Set.Subset.trans ?_ hI_sub₀
        rw [show C_last = C ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ from congrArg C (Fin.ext rfl)]
        refine Set.inter_subset_inter_right _ fun x hx ↦ ?_
        rcases Set.mem_iUnion.mp hx with ⟨s, hxs⟩
        exact Set.mem_iUnion₂.mpr ⟨Fin.castSucc s, Nat.lt_succ_iff.mp s.isLt, hxs⟩
      let Φ : MvPolynomial σ ℝ := ∑ s : Fin (k + 1), fHat (Fin.castSucc s)
      let ψ : MvPolynomial σ ℝ := fHat (Fin.last (k + 1))
      have hsum_split : ∑ h : Fin (k + 2), fHat h = Φ + ψ := Fin.sum_univ_castSucc fHat
      have hΦ_supp : Φ ∈ MvPolynomial.supported ℝ U :=
        (MvPolynomial.supported ℝ U).sum_mem fun s _ ↦
          MvPolynomial.supported_mono (Set.subset_iUnion C' s) (hfHat (Fin.castSucc s))
      have hψ_supp : ψ ∈ MvPolynomial.supported ℝ C_last := hfHat (Fin.last (k + 1))
      obtain ⟨q, hq_mem_I, hΦq_pos, hψq_pos⟩ := exists_splitting_poly_step hS_ne hS_comp
        hΦ_supp hψ_supp fun x hx ↦ hsum_split ▸ hpos x hx
      let fHat' : Fin (k + 1) → MvPolynomial σ ℝ :=
        fun s ↦ fHat (Fin.castSucc s) + if s = t then q else 0
      have hfHat'_supp : ∀ s : Fin (k + 1), fHat' s ∈ MvPolynomial.supported ℝ (C' s) := fun s ↦ by
        dsimp [fHat']; split_ifs with hst
        · rw [hst]
          exact (MvPolynomial.supported ℝ (C' t)).add_mem (hfHat (Fin.castSucc t))
            (MvPolynomial.supported_mono hI_sub_t hq_mem_I)
        · simpa only [add_zero] using hfHat (Fin.castSucc s)
      have hfHat'_sum : ∑ s : Fin (k + 1), fHat' s = Φ + q := by
        simp only [fHat', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      obtain ⟨g', hg'_supp, hg'_pos, hg'_sum⟩ := ihm hrip' hfHat'_supp
        fun x hx ↦ hfHat'_sum.symm ▸ hΦq_pos x hx
      refine ⟨Fin.snoc g' (ψ - q), ?_, ?_, ?_⟩
      · intro h; refine Fin.lastCases ?_ (fun s ↦ ?_) h
        · rw [Fin.snoc_last]
          exact (MvPolynomial.supported ℝ C_last).sub_mem hψ_supp
            (MvPolynomial.supported_mono Set.inter_subset_left hq_mem_I)
        · rw [Fin.snoc_castSucc]; exact hg'_supp s
      · intro h x hx; refine Fin.lastCases ?_ (fun s ↦ ?_) h
        · rw [Fin.snoc_last]; exact hψq_pos x hx
        · rw [Fin.snoc_castSucc]; exact hg'_pos s x hx
      · rw [Fin.sum_univ_castSucc, hsum_split]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [hg'_sum, hfHat'_sum]; ring

/-- **Box Specialization of Grimm–Netzer–Schweighofer Positive Decomposition**: for `0 ≤ b` and any
family `C : Fin p → Set σ` satisfying `HasRunningIntersection C`, every sum `∑ h, fHat h` of
`C h`-supported polynomials strictly positive on `[-b, b]^σ` decomposes as `∑ h, g h` with each
`g h` supported in `C h` and strictly positive on `[-b, b]^σ`. -/
theorem exists_supported_pos_decomp_box {σ : Type*} [Finite σ] {b : ℝ} (hb : 0 ≤ b)
    {p : ℕ} {C : Fin p → Set σ} (hrip : HasRunningIntersection C)
    {fHat : Fin p → MvPolynomial σ ℝ} (hfHat : ∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h))
    (hpos : ∀ x ∈ Set.pi Set.univ (fun _ : σ ↦ Set.Icc (-b) b), 0 < eval x (∑ h, fHat h)) :
    ∃ g : Fin p → MvPolynomial σ ℝ, (∀ h, g h ∈ MvPolynomial.supported ℝ (C h)) ∧
      (∀ h, ∀ x ∈ Set.pi Set.univ (fun _ : σ ↦ Set.Icc (-b) b), 0 < eval x (g h)) ∧
      ∑ h, g h = ∑ h, fHat h :=
  exists_supported_pos_decomp_of_hasRunningIntersection
    (fun _ ↦ Set.nonempty_Icc.mpr (by linarith)) (fun _ ↦ isCompact_Icc) hrip hfHat hpos

end RunningIntersection

/-! ### Sharpness counterexamples and benchmark witnesses -/

section SharpnessAndWitnesses

/-- **Cartesian-Product Sharpness Counterexample**: on `σ = Fin 2` with `C = ![{0}, {1}]`
(satisfying `HasRunningIntersection C`) and the non-Cartesian compact diagonal
`B = {x | ∃ t ∈ [0, 1], x = ![t, t]}`, `fHat 0 = X 0 ^ 2 - 2 * X 0 + 1 / 10` and
`fHat 1 = -(X 1 ^ 2) + 2 * X 1 + 1 / 10` have sum `1 / 5 > 0` on `B`, yet admit no `C h`-supported
decomposition `g 0 + g 1 = fHat 0 + fHat 1` with `g 0, g 1 > 0` on `B`. -/
theorem not_exists_supported_pos_decomp_diagonal :
    let C : Fin 2 → Set (Fin 2) := ![{0}, {1}]
    let B : Set (Fin 2 → ℝ) := {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, x = ![t, t]}
    let fHat : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![X 0 ^ 2 - 2 * X 0 + MvPolynomial.C (1 / 10), -(X 1 ^ 2) + 2 * X 1 + MvPolynomial.C (1 / 10)]
    HasRunningIntersection C ∧ IsCompact B ∧
    (∀ h, fHat h ∈ MvPolynomial.supported ℝ (C h)) ∧ (∀ x ∈ B, 0 < eval x (∑ h, fHat h)) ∧
    ¬ ∃ g : Fin 2 → MvPolynomial (Fin 2) ℝ, (∀ h, g h ∈ MvPolynomial.supported ℝ (C h)) ∧
        (∀ h, ∀ x ∈ B, 0 < eval x (g h)) ∧ ∑ h, g h = ∑ h, fHat h := by
  intro C B fHat; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h hh; have hh0 : h = 0 := Fin.ext (by omega); subst hh0
    refine ⟨0, le_rfl, fun i ⟨hi1, hi0⟩ ↦ ?_⟩; have hi1' : i = 1 := by simpa [C] using hi1
    subst hi1'; rcases Set.mem_iUnion₂.mp hi0 with ⟨s, hs, hmem⟩
    have hs0 : s = 0 := Fin.ext (by omega); subst hs0; simp [C] at hmem
  · rw [show B = (fun t : ℝ ↦ ![t, t]) '' Set.Icc (0 : ℝ) 1 by
      ext x; simp only [B, Set.mem_ofPred_eq, Set.mem_image, eq_comm]]
    refine isCompact_Icc.image (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simpa using continuous_id'
  · intro h; fin_cases h
    · dsimp [C, fHat]
      have hX0 : (X 0 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.supported ℝ {(0 : Fin 2)} :=
        MvPolynomial.X_mem_supported.mpr (Set.mem_singleton 0)
      exact Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hX0 2)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (2 : ℝ)) hX0))
        (Subalgebra.algebraMap_mem _ (1 / 10 : ℝ))
    · dsimp [C, fHat]
      have hX1 : (X 1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.supported ℝ {(1 : Fin 2)} :=
        MvPolynomial.X_mem_supported.mpr (Set.mem_singleton 1)
      exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.neg_mem _
        (Subalgebra.pow_mem _ hX1 2)) (Subalgebra.mul_mem _
        (Subalgebra.algebraMap_mem _ (2 : ℝ)) hX1)) (Subalgebra.algebraMap_mem _ (1 / 10 : ℝ))
  · rintro x ⟨t, -, rfl⟩; rw [Fin.sum_univ_two]
    simp only [fHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, eval_X, eval_C]; linarith
  · rintro ⟨g, hg_supp, hg_pos, hg_sum⟩
    have hg0_eq : eval ![(1 : ℝ), 0] (g 0) = eval ![(1 : ℝ), 1] (g 0) :=
      eval_eq_of_mem_supported (hg_supp 0) fun i hi ↦ by rw [show i = 0 by simpa [C] using hi]; rfl
    have hg1_eq : eval ![(1 : ℝ), 0] (g 1) = eval ![(0 : ℝ), 0] (g 1) :=
      eval_eq_of_mem_supported (hg_supp 1) fun i hi ↦ by rw [show i = 1 by simpa [C] using hi]; rfl
    have hg0_pos : 0 < eval ![(1 : ℝ), 0] (g 0) :=
      hg0_eq.symm ▸ hg_pos 0 ![(1 : ℝ), 1] ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hg1_pos : 0 < eval ![(1 : ℝ), 0] (g 1) :=
      hg1_eq.symm ▸ hg_pos 1 ![(0 : ℝ), 0] ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hev := congrArg (eval ![(1 : ℝ), 0]) hg_sum
    rw [Fin.sum_univ_two, Fin.sum_univ_two, map_add] at hev
    simp only [fHat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, eval_X, eval_C] at hev; linarith

private lemma three_cycle_h_ge_neg_one (u v : ℝ) :
    -1 ≤ 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1 := by
  linarith [show 0 ≤ 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) by positivity]

private lemma three_cycle_h_gt_two_of_same_side {u v : ℝ}
    (h : (u ≤ 1 / 2 ∧ v ≤ 1 / 2) ∨ (1 / 2 ≤ u ∧ 1 / 2 ≤ v)) :
    2 < 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1 := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · nlinarith [show 1 / 4 ≤ (u - 1) ^ 2 + v ^ 2 by nlinarith [sq_nonneg v],
      show 1 / 4 ≤ u ^ 2 + (v - 1) ^ 2 by nlinarith [sq_nonneg u]]
  · nlinarith [show 1 / 4 ≤ (u - 1) ^ 2 + v ^ 2 by nlinarith [sq_nonneg (u - 1)],
      show 1 / 4 ≤ u ^ 2 + (v - 1) ^ 2 by nlinarith [sq_nonneg (v - 1)]]

/-- **Running-Intersection Sharpness Counterexample** (3-Cycle Obstruction): on `σ = Fin 3`, the
three-cycle family `C = ![{0, 1}, {1, 2}, {0, 2}]` violates `HasRunningIntersection C`, and for
`h(u, v) = 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1`, the sum
`f = h(X 0, X 1) + h(X 1, X 2) + h(X 0, X 2)` is strictly positive on `B = [-1, 1]^3`, yet admits
no `C k`-supported decomposition `∑ k, g k = f` with `g k > 0` on `B`. -/
theorem not_exists_supported_pos_decomp_three_cycle :
    let C : Fin 3 → Set (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let B : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1)
    let h : MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ :=
      fun u v ↦ 100 * ((u - 1) ^ 2 + v ^ 2) * (u ^ 2 + (v - 1) ^ 2) - 1
    let fHat : Fin 3 → MvPolynomial (Fin 3) ℝ := ![h (X 0) (X 1), h (X 1) (X 2), h (X 0) (X 2)]
    let f : MvPolynomial (Fin 3) ℝ := h (X 0) (X 1) + h (X 1) (X 2) + h (X 0) (X 2)
    ¬ HasRunningIntersection C ∧ (∀ k, fHat k ∈ MvPolynomial.supported ℝ (C k)) ∧
    ∑ k, fHat k = f ∧ (∀ x ∈ B, 0 < eval x f) ∧
    ¬ ∃ g : Fin 3 → MvPolynomial (Fin 3) ℝ, (∀ k, g k ∈ MvPolynomial.supported ℝ (C k)) ∧
        (∀ k, ∀ x ∈ B, 0 < eval x (g k)) ∧ ∑ k, g k = f := by
  intro C B h fHat f
  have hh_supp : ∀ {W : Set (Fin 3)} {u v : MvPolynomial (Fin 3) ℝ},
      u ∈ MvPolynomial.supported ℝ W → v ∈ MvPolynomial.supported ℝ W →
      h u v ∈ MvPolynomial.supported ℝ W := fun {W u v} hu hv ↦ by
    let A := MvPolynomial.supported ℝ W
    exact A.sub_mem (A.mul_mem (A.mul_mem (A.algebraMap_mem (100 : ℝ))
      (A.add_mem (A.pow_mem (A.sub_mem hu A.one_mem) 2) (A.pow_mem hv 2)))
      (A.add_mem (A.pow_mem hu 2) (A.pow_mem (A.sub_mem hv A.one_mem) 2))) A.one_mem
  refine ⟨?_, ?_, Fin.sum_univ_three fHat, ?_, ?_⟩
  · intro hrip; obtain ⟨t, ht, hsub⟩ := hrip 1 (by decide)
    have h0t : (0 : Fin 3) ∈ C t :=
      hsub ⟨by simp [C], Set.mem_iUnion₂.mpr ⟨0, by decide, by simp [C]⟩⟩
    have h2t : (2 : Fin 3) ∈ C t :=
      hsub ⟨by simp [C], Set.mem_iUnion₂.mpr ⟨1, by decide, by simp [C]⟩⟩
    fin_cases t
    · simp [C] at h2t
    · simp [C] at h0t
    · simp at ht
  · intro k; fin_cases k <;>
      exact hh_supp (MvPolynomial.X_mem_supported.mpr (by simp [C]))
        (MvPolynomial.X_mem_supported.mpr (by simp [C]))
  · intro x _
    have hev : ∀ i j : Fin 3, eval x (h (X i) (X j)) =
        100 * ((x i - 1) ^ 2 + x j ^ 2) * (x i ^ 2 + (x j - 1) ^ 2) - 1 := fun i j ↦ by simp [h]
    dsimp [f]; rw [map_add, map_add, hev, hev, hev]
    have h01 := three_cycle_h_ge_neg_one (x 0) (x 1)
    have h12 := three_cycle_h_ge_neg_one (x 1) (x 2)
    have h02 := three_cycle_h_ge_neg_one (x 0) (x 2)
    rcases le_total (x 0) (1 / 2) with hx0 | hx0 <;> rcases le_total (x 1) (1 / 2) with hx1 | hx1
    · linarith [three_cycle_h_gt_two_of_same_side (Or.inl ⟨hx0, hx1⟩)]
    · rcases le_total (x 2) (1 / 2) with hx2 | hx2
      · linarith [three_cycle_h_gt_two_of_same_side (Or.inl ⟨hx0, hx2⟩)]
      · linarith [three_cycle_h_gt_two_of_same_side (Or.inr ⟨hx1, hx2⟩)]
    · rcases le_total (x 2) (1 / 2) with hx2 | hx2
      · linarith [three_cycle_h_gt_two_of_same_side (Or.inl ⟨hx1, hx2⟩)]
      · linarith [three_cycle_h_gt_two_of_same_side (Or.inr ⟨hx0, hx2⟩)]
    · linarith [three_cycle_h_gt_two_of_same_side (Or.inr ⟨hx0, hx1⟩)]
  · rintro ⟨g, hg_supp, hg_pos, hg_sum⟩
    let p000 : Fin 3 → ℝ := ![0, 0, 0]; let p001 : Fin 3 → ℝ := ![0, 0, 1]
    let p010 : Fin 3 → ℝ := ![0, 1, 0]; let p100 : Fin 3 → ℝ := ![1, 0, 0]
    have hp001 : p001 ∈ B := fun i _ ↦ by fin_cases i <;> simp [p001]
    have hp010 : p010 ∈ B := fun i _ ↦ by fin_cases i <;> simp [p010]
    have hp100 : p100 ∈ B := fun i _ ↦ by fin_cases i <;> simp [p100]
    have hg0_eq : eval p001 (g 0) = eval p000 (g 0) :=
      eval_eq_of_mem_supported (hg_supp 0) fun i hi ↦ by
        rcases (by simpa [C] using hi : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    have hg1_eq : eval p100 (g 1) = eval p000 (g 1) :=
      eval_eq_of_mem_supported (hg_supp 1) fun i hi ↦ by
        rcases (by simpa [C] using hi : i = 1 ∨ i = 2) with rfl | rfl <;> rfl
    have hg2_eq : eval p010 (g 2) = eval p000 (g 2) :=
      eval_eq_of_mem_supported (hg_supp 2) fun i hi ↦ by
        rcases (by simpa [C] using hi : i = 0 ∨ i = 2) with rfl | rfl <;> rfl
    have hf_eval : ∀ x : Fin 3 → ℝ, eval x (g 0) + eval x (g 1) + eval x (g 2) = eval x f :=
      fun x ↦ by
        have heq := congrArg (eval x) hg_sum; rwa [Fin.sum_univ_three, map_add, map_add] at heq
    have hev_pts : eval p000 f = 297 ∧ eval p001 f = 97 ∧ eval p010 f = 97 ∧ eval p100 f = 97 := by
      simp [f, h, p000, p001, p010, p100]; norm_num
    linarith [hf_eval p000, hf_eval p001, hf_eval p010, hf_eval p100, hev_pts.1, hev_pts.2.1,
      hev_pts.2.2.1, hev_pts.2.2.2, hg_pos 0 p010 hp010, hg_pos 0 p100 hp100,
      hg_pos 1 p001 hp001, hg_pos 1 p010 hp010, hg_pos 2 p001 hp001, hg_pos 2 p100 hp100]

/-- Positive benchmark witness on `Fin 2`: `X 0 ^ 2 ∈ IsSupportedSOS {Finsupp.single 0 1}`. -/
theorem isSupportedSOS_singleton_X_zero_sq :
    IsSupportedSOS ({Finsupp.single (0 : Fin 2) 1} : Finset (Fin 2 →₀ ℕ))
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) := by
  refine isSupportedSOS_sq fun α hα ↦ ?_
  rw [X, support_monomial] at hα; simpa only [one_ne_zero, ↓reduceIte] using hα

/-- Negative benchmark witness on `Fin 2`: `X 1 ^ 2 ∉ IsVarsSOS {0}`. -/
theorem not_isVarsSOS_singleton_zero_X_one_sq :
    ¬ IsVarsSOS ({(0 : Fin 2)} : Set (Fin 2))
        ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2) := by
  intro hp
  have heq := eval_eq_of_mem_supported hp.mem_supported (x₁ := ![0, 1]) (x₂ := ![0, 0])
    fun i hi ↦ by rw [Set.mem_singleton_iff.mp hi]; rfl
  simp at heq

end SharpnessAndWitnesses

end Optimization.SumOfSquares
