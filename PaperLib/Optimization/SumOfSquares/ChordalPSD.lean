module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Analysis.Matrix.PosDef

/-!
# Chordal Positive Semidefinite Matrix Decomposition (Agler–Helton–McCullough–Rodman)

This module develops graph sparsity patterns and principal-submatrix support for square matrices,
and proves the complex Agler–Helton–McCullough–Rodman theorem (1988, Theorem 2.3): every complex
positive semidefinite matrix whose sparsity pattern is contained in a finite chordal graph
decomposes as a sum of positive semidefinite matrices supported on the inclusion-maximal cliques
of that graph, and equivalently as a finite sum of rank-one outer products `v k ⊗ star (v k)` of
vectors supported on maximal cliques.

## Main declarations

- `Matrix.HasSparsityPattern`, `Matrix.HasPrincipalSupport`,
  `Matrix.HasPrincipalSupport.hasSparsityPattern_of_isClique`,
  `Matrix.vecMulVec_self_star_hasPrincipalSupport`
- `Matrix.PosSemidef.exists_chordal_clique_decomp`: Agler–Helton–McCullough–Rodman clique
  decomposition for complex positive semidefinite matrices with chordal sparsity pattern
- `Matrix.PosSemidef.exists_vecMulVec_decomp_of_hasPrincipalSupport`: spectral rank-one
  decomposition preserving principal support
- `Matrix.PosSemidef.exists_chordal_vecMulVec_decomp`: rank-one maximal-clique decomposition
- `Matrix.pathThreeWitnessMatrix`, `Matrix.exists_chordal_clique_decomp_pathThreeWitnessMatrix`:
  concrete non-diagonal positive witness on `SimpleGraph.pathGraph 3`
- `Matrix.cycleFourWitnessMatrix`, `Matrix.not_exists_clique_decomp_cycleFourWitnessMatrix`:
  concrete sharpness witness on `SimpleGraph.cycleGraph 4` showing chordality cannot be dropped

## References

* Ahmad Al-Sulami, Hamza Fawzi, Shengding Sun, *Exact algorithms for quadratic optimization over
  roots of unity*, arXiv:2508.02006 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### Graph Sparsity Patterns and Principal-Submatrix Support -/

section SparsityAndSupport

variable {V R : Type*}

/-- A square matrix `A : Matrix V V R` has sparsity pattern `G : SimpleGraph V` if every
off-diagonal entry corresponding to a non-edge of `G` vanishes. -/
def HasSparsityPattern [Zero R] (A : Matrix V V R) (G : SimpleGraph V) : Prop :=
  ∀ i j : V, i ≠ j → ¬ G.Adj i j → A i j = 0

/-- Definitional expansion of `Matrix.HasSparsityPattern`. -/
lemma hasSparsityPattern_def [Zero R] (A : Matrix V V R) (G : SimpleGraph V) :
    A.HasSparsityPattern G = ∀ i j : V, i ≠ j → ¬ G.Adj i j → A i j = 0 := rfl

/-- Logical characterization of `Matrix.HasSparsityPattern`. -/
@[simp, grind =]
theorem hasSparsityPattern_iff [Zero R] {A : Matrix V V R} {G : SimpleGraph V} :
    A.HasSparsityPattern G ↔ ∀ i j : V, i ≠ j → ¬ G.Adj i j → A i j = 0 := Iff.rfl

/-- The zero matrix has every sparsity pattern `G`. -/
theorem HasSparsityPattern.zero [Zero R] (G : SimpleGraph V) :
    (0 : Matrix V V R).HasSparsityPattern G :=
  fun _ _ _ _ ↦ rfl

/-- Adding two matrices with sparsity pattern `G` preserves sparsity pattern `G`. -/
theorem HasSparsityPattern.add [AddZeroClass R] {A B : Matrix V V R} {G : SimpleGraph V}
    (hA : A.HasSparsityPattern G) (hB : B.HasSparsityPattern G) :
    (A + B).HasSparsityPattern G := fun i j hij hnadj ↦ by
  rw [Matrix.add_apply, hA i j hij hnadj, hB i j hij hnadj, add_zero]

/-- Subtracting two matrices with sparsity pattern `G` preserves sparsity pattern `G`. -/
theorem HasSparsityPattern.sub [SubNegZeroMonoid R] {A B : Matrix V V R} {G : SimpleGraph V}
    (hA : A.HasSparsityPattern G) (hB : B.HasSparsityPattern G) :
    (A - B).HasSparsityPattern G := fun i j hij hnadj ↦ by
  rw [Matrix.sub_apply, hA i j hij hnadj, hB i j hij hnadj, sub_zero]

/-- Negating a matrix preserves its sparsity pattern `G`. -/
theorem HasSparsityPattern.neg [NegZeroClass R] {A : Matrix V V R} {G : SimpleGraph V}
    (hA : A.HasSparsityPattern G) : (-A).HasSparsityPattern G := fun i j hij hnadj ↦ by
  rw [Matrix.neg_apply, hA i j hij hnadj, neg_zero]

/-- Scalar multiplication preserves sparsity pattern `G`. -/
theorem HasSparsityPattern.smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    {A : Matrix V V R} {G : SimpleGraph V} (hA : A.HasSparsityPattern G) :
    (c • A).HasSparsityPattern G := fun i j hij hnadj ↦ by
  rw [Matrix.smul_apply, hA i j hij hnadj, smul_zero]

/-- Monotonicity of `Matrix.HasSparsityPattern` with respect to graph inclusion `G ≤ H`. -/
theorem HasSparsityPattern.mono [Zero R] {A : Matrix V V R} {G H : SimpleGraph V}
    (hA : A.HasSparsityPattern G) (hGH : G ≤ H) : A.HasSparsityPattern H :=
  fun i j hij hnadj ↦ hA i j hij fun hadj ↦ hnadj (hGH hadj)

/-- Finite sums of matrices with sparsity pattern `G` retain sparsity pattern `G`. -/
theorem HasSparsityPattern.sum {ι : Type*} [AddCommMonoid R] {s : Finset ι}
    {A : ι → Matrix V V R} {G : SimpleGraph V}
    (hA : ∀ k ∈ s, (A k).HasSparsityPattern G) :
    (∑ k ∈ s, A k).HasSparsityPattern G := fun i j hij hnadj ↦ by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦ hA k hk i j hij hnadj

/-- Restricting a matrix with sparsity pattern `G` to a principal submatrix on `S : Set V`
yields a matrix with sparsity pattern `G.induce S`. -/
theorem HasSparsityPattern.submatrix_induce [Zero R] {A : Matrix V V R} {G : SimpleGraph V}
    (hA : A.HasSparsityPattern G) (S : Set V) :
    (A.submatrix (Subtype.val : S → V) Subtype.val).HasSparsityPattern (G.induce S) :=
  fun i j hij hnadj ↦ hA i.val j.val (Subtype.coe_ne_coe.mpr hij) hnadj

/-- A square matrix `A : Matrix V V R` has principal support on `C : Set V` if `A i j = 0`
whenever `i ∉ C` or `j ∉ C`. -/
def HasPrincipalSupport [Zero R] (A : Matrix V V R) (C : Set V) : Prop :=
  ∀ i j : V, i ∉ C ∨ j ∉ C → A i j = 0

/-- Definitional expansion of `Matrix.HasPrincipalSupport`. -/
lemma hasPrincipalSupport_def [Zero R] (A : Matrix V V R) (C : Set V) :
    A.HasPrincipalSupport C = ∀ i j : V, i ∉ C ∨ j ∉ C → A i j = 0 := rfl

/-- Logical characterization of `Matrix.HasPrincipalSupport`. -/
@[simp, grind =]
theorem hasPrincipalSupport_iff [Zero R] {A : Matrix V V R} {C : Set V} :
    A.HasPrincipalSupport C ↔ ∀ i j : V, i ∉ C ∨ j ∉ C → A i j = 0 := Iff.rfl

/-- The zero matrix has principal support on every subset `C : Set V`. -/
theorem HasPrincipalSupport.zero [Zero R] (C : Set V) :
    (0 : Matrix V V R).HasPrincipalSupport C :=
  fun _ _ _ ↦ rfl

/-- Adding two matrices with principal support on `C` preserves principal support on `C`. -/
theorem HasPrincipalSupport.add [AddZeroClass R] {A B : Matrix V V R} {C : Set V}
    (hA : A.HasPrincipalSupport C) (hB : B.HasPrincipalSupport C) :
    (A + B).HasPrincipalSupport C := fun i j hij ↦ by
  rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

/-- Subtracting two matrices with principal support on `C` preserves principal support on `C`. -/
theorem HasPrincipalSupport.sub [SubNegZeroMonoid R] {A B : Matrix V V R} {C : Set V}
    (hA : A.HasPrincipalSupport C) (hB : B.HasPrincipalSupport C) :
    (A - B).HasPrincipalSupport C := fun i j hij ↦ by
  rw [Matrix.sub_apply, hA i j hij, hB i j hij, sub_zero]

/-- Negating a matrix with principal support on `C` preserves principal support on `C`. -/
theorem HasPrincipalSupport.neg [NegZeroClass R] {A : Matrix V V R} {C : Set V}
    (hA : A.HasPrincipalSupport C) : (-A).HasPrincipalSupport C := fun i j hij ↦ by
  rw [Matrix.neg_apply, hA i j hij, neg_zero]

/-- Scalar multiplication preserves principal support on `C`. -/
theorem HasPrincipalSupport.smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    {A : Matrix V V R} {C : Set V} (hA : A.HasPrincipalSupport C) :
    (c • A).HasPrincipalSupport C := fun i j hij ↦ by
  rw [Matrix.smul_apply, hA i j hij, smul_zero]

/-- Monotonicity of `Matrix.HasPrincipalSupport` with respect to subset inclusion `C ⊆ D`. -/
theorem HasPrincipalSupport.mono [Zero R] {A : Matrix V V R} {C D : Set V}
    (hA : A.HasPrincipalSupport C) (hCD : C ⊆ D) : A.HasPrincipalSupport D :=
  fun i j hij ↦ hA i j (hij.imp (fun hi hC ↦ hi (hCD hC)) (fun hj hC ↦ hj (hCD hC)))

/-- Finite sums of matrices with principal support on `C` retain principal support on `C`. -/
theorem HasPrincipalSupport.sum {ι : Type*} [AddCommMonoid R] {s : Finset ι}
    {A : ι → Matrix V V R} {C : Set V} (hA : ∀ k ∈ s, (A k).HasPrincipalSupport C) :
    (∑ k ∈ s, A k).HasPrincipalSupport C := fun i j hij ↦ by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦ hA k hk i j hij

/-- Any matrix with principal support on a clique `C` of `G` has sparsity pattern `G`. -/
theorem HasPrincipalSupport.hasSparsityPattern_of_isClique [Zero R] {A : Matrix V V R}
    {G : SimpleGraph V} {C : Set V} (hA : A.HasPrincipalSupport C) (hC : G.IsClique C) :
    A.HasSparsityPattern G := by
  intro i j hij hnadj
  by_cases hi : i ∈ C
  · by_cases hj : j ∈ C
    · exact (hnadj (hC hi hj hij)).elim
    · exact hA i j (.inr hj)
  · exact hA i j (.inl hi)

/-- A rank-one Hermitian outer product `vecMulVec u (star u)` has principal support on `C`
whenever `u` vanishes outside `C`. -/
theorem vecMulVec_self_star_hasPrincipalSupport [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    {u : V → R} {C : Set V} (hu : ∀ i, i ∉ C → u i = 0) :
    (Matrix.vecMulVec u (star u)).HasPrincipalSupport C := by
  rintro i j (hi | hj)
  · simp [Matrix.vecMulVec_apply, hu i hi]
  · simp [Matrix.vecMulVec_apply, hu j hj]

end SparsityAndSupport

/-! ### Agler–Helton–McCullough–Rodman Chordal PSD Decomposition -/

section ChordalDecomposition

private def zeroExtend {V : Type*} (U : Set V) [DecidablePred (· ∈ U)]
    (B : Matrix U U ℂ) : Matrix V V ℂ :=
  fun i j ↦ if hi : i ∈ U then if hj : j ∈ U then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private lemma zeroExtend_posSemidef {V : Type*} [Finite V] (U : Set V) [DecidablePred (· ∈ U)]
    {B : Matrix U U ℂ} (hB : B.PosSemidef) : (zeroExtend U B).PosSemidef := by
  have := Fintype.ofFinite V
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [conjTranspose_apply, zeroExtend]
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · simp only [hi, hj, ↓reduceDIte]
      have hH := congrFun (congrFun hB.isHermitian ⟨i, hi⟩) ⟨j, hj⟩
      simpa [conjTranspose_apply] using hH
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · have hquad : star x ⬝ᵥ (zeroExtend U B) *ᵥ x =
        star (fun u : U ↦ x u.val) ⬝ᵥ B *ᵥ (fun u : U ↦ x u.val) := by
      simp only [dotProduct, mulVec, Pi.star_apply, zeroExtend]
      have sum_ite_eq : ∀ f : V → ℂ, (∀ i, i ∉ U → f i = 0) →
          ∑ i : V, f i = ∑ u : U, f u.val := fun f hf ↦ by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ U)))
          (fun i _ hi ↦ hf i (by simpa using hi))]
        exact Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : U))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun u _ ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [sum_ite_eq _ fun i hi ↦ by simp [hi]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [sum_ite_eq _ fun j hj ↦ by simp [i.property, hj]]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [i.property, j.property]
    rw [hquad]
    exact hB.dotProduct_mulVec_nonneg (fun u : U ↦ x u.val)

private lemma zeroExtend_hasPrincipalSupport {V : Type*} (U : Set V) [DecidablePred (· ∈ U)]
    {B : Matrix U U ℂ} {S : Set U} (hB : B.HasPrincipalSupport S) :
    (zeroExtend U B).HasPrincipalSupport (Subtype.val '' S) := by
  rintro i j (hi | hj)
  · by_cases hiU : i ∈ U
    · by_cases hjU : j ∈ U
      · simp only [zeroExtend, hiU, hjU, ↓reduceDIte]
        exact hB ⟨i, hiU⟩ ⟨j, hjU⟩ (.inl fun h ↦ hi ⟨⟨i, hiU⟩, h, rfl⟩)
      · simp [zeroExtend, hiU, hjU]
    · simp [zeroExtend, hiU]
  · by_cases hiU : i ∈ U
    · by_cases hjU : j ∈ U
      · simp only [zeroExtend, hiU, hjU, ↓reduceDIte]
        exact hB ⟨i, hiU⟩ ⟨j, hjU⟩ (.inr fun h ↦ hj ⟨⟨j, hjU⟩, h, rfl⟩)
      · simp [zeroExtend, hiU, hjU]
    · simp [zeroExtend, hiU]

private lemma zeroExtend_sum {V ι : Type*} (U : Set V) [DecidablePred (· ∈ U)]
    (s : Finset ι) (A : ι → Matrix U U ℂ) :
    zeroExtend U (∑ k ∈ s, A k) = ∑ k ∈ s, zeroExtend U (A k) := by
  ext i j
  simp only [zeroExtend, Matrix.sum_apply]
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [hi, hj]

private lemma zeroExtend_submatrix_compl_singleton {V : Type*} (v : V) [DecidableEq V]
    {N : Matrix V V ℂ} (hrow : ∀ w, N v w = 0) (hcol : ∀ w, N w v = 0) :
    zeroExtend ({v}ᶜ : Set V) (N.submatrix Subtype.val Subtype.val) = N := by
  ext i j
  simp only [zeroExtend, Set.mem_compl_iff, Set.mem_singleton_iff, submatrix_apply]
  by_cases hi : i = v
  · subst hi; simp [hrow]
  · by_cases hj : j = v
    · subst hj; simp [hi, hcol]
    · simp [hi, hj]

private lemma star_single_one_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (y : V → ℂ) :
    star (Pi.single v (1 : ℂ)) ⬝ᵥ y = y v := by
  have hs : star (Pi.single v (1 : ℂ)) = (Pi.single v (1 : ℂ) : V → ℂ) := by
    ext i; by_cases hi : i = v <;> simp [hi]
  rw [hs, single_dotProduct, one_mul]

private lemma exists_simplicial_rankOne_elim {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (hv : G.IsSimplicial v) {M : Matrix V V ℂ} (hM : M.PosSemidef)
    (hsp : M.HasSparsityPattern G) :
    ∃ (C : Finset V) (R : Matrix V V ℂ),
      G.IsClique (C : Set V) ∧ R.PosSemidef ∧ R.HasPrincipalSupport (C : Set V) ∧
      (M - R).PosSemidef ∧ (M - R).HasSparsityPattern G ∧
      (∀ w, (M - R) v w = 0) ∧ (∀ w, (M - R) w v = 0) := by
  classical
  have := Fintype.ofFinite V
  let C : Finset V := insert v (G.neighborFinset v)
  have hC_clique : G.IsClique (C : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.coe_neighborFinset, SimpleGraph.isClique_insert]
    exact ⟨hv, fun _ hw _ ↦ hw⟩
  by_cases hvv : M v v = 0
  · have hcol0 : M *ᵥ Pi.single v (1 : ℂ) = 0 := by
      rw [← hM.dotProduct_mulVec_zero_iff, star_single_one_dotProduct, mulVec_single_one]
      exact hvv
    refine ⟨C, 0, hC_clique, PosSemidef.zero, HasPrincipalSupport.zero _, ?_, ?_, ?_, ?_⟩
    · simpa using hM
    · simpa using hsp
    · intro w
      have hcw : M w v = 0 := by simpa [mulVec_single_one] using congrFun hcol0 w
      have hH := congrFun (congrFun hM.isHermitian v) w
      simp only [sub_zero, conjTranspose_apply] at hH ⊢
      rw [← hH, hcw, star_zero]
    · intro w
      simpa [mulVec_single_one] using congrFun hcol0 w
  · have hdiag : 0 ≤ M v v := hM.diag_nonneg
    have hdiag_im : (M v v).im = 0 := (Complex.nonneg_iff.mp hdiag).2.symm
    have hdiag_re_nonneg : 0 ≤ (M v v).re := (Complex.nonneg_iff.mp hdiag).1
    have hdiag_re_pos : 0 < (M v v).re := by
      refine lt_of_le_of_ne hdiag_re_nonneg fun h0 ↦ hvv ?_
      exact Complex.ext h0.symm hdiag_im
    have hMvv_eq : ((M v v).re : ℂ) = M v v := Complex.ext rfl hdiag_im.symm
    let s : ℝ := Real.sqrt (M v v).re
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiag_re_pos
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hss : (s : ℂ) * (s : ℂ) = M v v := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hdiag_re_nonneg, hMvv_eq]
    let u : V → ℂ := fun w ↦ (s : ℂ)⁻¹ * M w v
    let R : Matrix V V ℂ := Matrix.vecMulVec u (star u)
    have hR_psd : R.PosSemidef := posSemidef_vecMulVec_self_star u
    have hR_supp : R.HasPrincipalSupport (C : Set V) := by
      refine vecMulVec_self_star_hasPrincipalSupport fun w hw ↦ ?_
      simp only [C, Finset.coe_insert, SimpleGraph.coe_neighborFinset, Set.mem_insert_iff,
        SimpleGraph.mem_neighborSet, not_or] at hw
      have hMwv : M w v = 0 := hsp w v hw.1 fun hadj ↦ hw.2 hadj.symm
      simp [u, hMwv]
    have hR_sp : R.HasSparsityPattern G := hR_supp.hasSparsityPattern_of_isClique hC_clique
    have huv : u v = (s : ℂ) := by
      simp only [u, ← hss]
      rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
    have hcol : ∀ w, (M - R) w v = 0 := fun w ↦ by
      rw [Matrix.sub_apply]
      have hRwv : R w v = M w v := by
        change u w * star (u v) = M w v
        rw [huv, Complex.star_def, Complex.conj_ofReal]
        simp only [u]
        rw [mul_comm ((s : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]
      rw [hRwv, sub_self]
    have hHerm : (M - R).IsHermitian := hM.isHermitian.sub hR_psd.isHermitian
    have hrow : ∀ w, (M - R) v w = 0 := fun w ↦ by
      have hH := congrFun (congrFun hHerm v) w
      simp only [conjTranspose_apply] at hH
      rw [← hH, hcol w, star_zero]
    have hMR_psd : (M - R).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
      let α : ℂ := (M *ᵥ x) v
      let c : ℂ := -α / M v v
      let y : V → ℂ := x + c • Pi.single v (1 : ℂ)
      have hHerm_entry : ∀ i j, star (M j i) = M i j := fun i j ↦ by
        have hH := congrFun (congrFun hM.isHermitian i) j
        simpa [conjTranspose_apply] using hH
      have hstar_Mvv : star (M v v) = M v v := hHerm_entry v v
      have hsum_u : ∑ j : V, star (u j) * x j = (s : ℂ)⁻¹ * α := by
        simp only [u, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, α, mulVec,
          dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hMvj : starRingEnd ℂ (M j v) = M v j := by
          simpa [Complex.star_def] using hHerm_entry v j
        rw [hMvj]
        ring
      have hsum_x_u : ∑ i : V, star (x i) * u i = (s : ℂ)⁻¹ * star α := by
        have hconj := congrArg star hsum_u
        simp only [star_sum, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal] at hconj
        simpa [Complex.star_def, mul_comm] using hconj
      have hquad_R : star x ⬝ᵥ R *ᵥ x = star α * α / M v v := by
        have hcalc : star x ⬝ᵥ R *ᵥ x =
            (∑ i : V, star (x i) * u i) * (∑ j : V, star (u j) * x j) := by
          rw [Finset.sum_mul]
          simp only [dotProduct, mulVec, R, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hcalc, hsum_x_u, hsum_u, ← hss]
        field_simp [hs_ne]
      have hstar_x_Mv : star x ⬝ᵥ M *ᵥ Pi.single v (1 : ℂ) = star α := by
        have hconj : star α = ∑ i : V, star (M v i) * star (x i) := by
          simp [α, mulVec, dotProduct, star_sum, star_mul']
        rw [hconj]
        simp only [dotProduct, mulVec_single_one, col_apply, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hMiv : star (M v i) = M i v := hHerm_entry i v
        rw [hMiv, mul_comm]
      have hsingle_Mx : star (Pi.single v (1 : ℂ)) ⬝ᵥ M *ᵥ x = α :=
        star_single_one_dotProduct v (M *ᵥ x)
      have hsingle_M_single :
          star (Pi.single v (1 : ℂ)) ⬝ᵥ M *ᵥ Pi.single v (1 : ℂ) = M v v := by
        rw [star_single_one_dotProduct, mulVec_single_one]; rfl
      have hquad_y : star y ⬝ᵥ M *ᵥ y = star x ⬝ᵥ (M - R) *ᵥ x := by
        have hstar_c : star c = -star α / M v v := by
          simp [c, hstar_Mvv]
        have hMy : M *ᵥ y = M *ᵥ x + c • (M *ᵥ Pi.single v (1 : ℂ)) := by
          simp [y, mulVec_add, mulVec_smul]
        have hsy : star y = star x + star c • star (Pi.single v (1 : ℂ)) := by
          simp [y, star_add, star_smul]
        rw [hsy, hMy, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, hstar_x_Mv, hsingle_Mx, hsingle_M_single,
          sub_mulVec, dotProduct_sub, hquad_R, hstar_c]
        simp only [c]
        field_simp [hvv]
        ring
      rw [← hquad_y]
      exact hM.dotProduct_mulVec_nonneg y
    exact ⟨C, R, hC_clique, hR_psd, hR_supp, hMR_psd, hsp.sub hR_sp, hrow, hcol⟩

private lemma exists_clique_sum_decomp_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsChordal → ∀ {M : Matrix V V ℂ},
      M.PosSemidef → M.HasSparsityPattern G →
      ∃ (k : ℕ) (K : Fin k → Finset V) (A : Fin k → Matrix V V ℂ),
        (∀ j, G.IsClique (K j : Set V) ∧ (A j).PosSemidef ∧
          (A j).HasPrincipalSupport (K j : Set V)) ∧
        M = ∑ j : Fin k, A j
  | 0, V, _, _, hcard, _, M, _, _ => by
    have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, ?_⟩
    ext i j
    exact hEmpty.elim i
  | n + 1, V, _, G, hcard, hG, M, hM, hsp => by
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := hG.exists_isSimplicial
    obtain ⟨C, R, hC_cl, hR_psd, hR_supp, hN_psd, hN_sp, hN_row, hN_col⟩ :=
      exists_simplicial_rankOne_elim hv hM hsp
    let U : Set V := ({v}ᶜ : Set V)
    have hcardU : Fintype.card U = n := by
      have h1 : Fintype.card U = Fintype.card V - 1 := by
        simpa [U] using Fintype.card_compl_set ({v} : Set V)
      omega
    let N' : Matrix U U ℂ := (M - R).submatrix Subtype.val Subtype.val
    obtain ⟨k, K', A', hKA', hN'_eq⟩ :=
      exists_clique_sum_decomp_aux n hcardU (hG.induce U) (hN_psd.submatrix Subtype.val)
        (hN_sp.submatrix_induce U)
    let K : Fin (k + 1) → Finset V :=
      Fin.cases C (fun j ↦ (K' j).map ⟨Subtype.val, Subtype.val_injective⟩)
    let A : Fin (k + 1) → Matrix V V ℂ :=
      Fin.cases R (fun j ↦ zeroExtend U (A' j))
    refine ⟨k + 1, K, A, fun j ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact ⟨hC_cl, hR_psd, hR_supp⟩
      · obtain ⟨hK'cl, hA'psd, hA'supp⟩ := hKA' j'
        have hcoe : ((K j'.succ : Finset V) : Set V) = Subtype.val '' (K' j' : Set U) := by
          simp [K]
        refine ⟨hcoe ▸ SimpleGraph.isClique_induce_iff.mp hK'cl,
          zeroExtend_posSemidef U hA'psd, hcoe ▸ zeroExtend_hasPrincipalSupport U hA'supp⟩
    · rw [Fin.sum_univ_succ]
      simp only [A, Fin.cases_zero, Fin.cases_succ]
      rw [← zeroExtend_sum U Finset.univ A', ← hN'_eq,
        zeroExtend_submatrix_compl_singleton v hN_row hN_col, add_sub_cancel]

/-- **Agler–Helton–McCullough–Rodman Theorem (1988, Theorem 2.3)**: every complex positive
semidefinite matrix `M` whose sparsity pattern is contained in a finite chordal graph `G`
decomposes as a sum of positive semidefinite matrices with principal support on the
inclusion-maximal cliques of `G`. -/
theorem PosSemidef.exists_chordal_clique_decomp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsChordal) {M : Matrix V V ℂ}
    (hM : M.PosSemidef) (hsp : M.HasSparsityPattern G) :
    ∃ B : Finset V → Matrix V V ℂ,
      (∀ C ∈ G.maximalCliquesFinset,
        (B C).PosSemidef ∧ (B C).HasPrincipalSupport (C : Set V)) ∧
      M = ∑ C ∈ G.maximalCliquesFinset, B C := by
  classical
  obtain ⟨k, K, A, hKA, hM_eq⟩ := exists_clique_sum_decomp_aux (Fintype.card V) rfl hG hM hsp
  have hmax : ∀ j : Fin k, ∃ C ∈ G.maximalCliquesFinset, K j ⊆ C :=
    fun j ↦ G.exists_mem_maximalCliquesFinset_of_isClique (hKA j).1
  let f : Fin k → Finset V := fun j ↦ Classical.choose (hmax j)
  have hf_mem : ∀ j : Fin k, f j ∈ G.maximalCliquesFinset :=
    fun j ↦ (Classical.choose_spec (hmax j)).1
  have hf_sub : ∀ j : Fin k, K j ⊆ f j :=
    fun j ↦ (Classical.choose_spec (hmax j)).2
  let B : Finset V → Matrix V V ℂ := fun C ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ f j = C), A j
  refine ⟨B, fun C _ ↦ ⟨posSemidef_sum _ fun j hj ↦ (hKA j).2.1,
    HasPrincipalSupport.sum fun j hj ↦ ?_⟩, ?_⟩
  · have hfj : f j = C := (Finset.mem_filter.mp hj).2
    exact (hKA j).2.2.mono (Finset.coe_subset.mpr (hfj ▸ hf_sub j))
  · rw [hM_eq]
    exact (Finset.sum_fiberwise_of_maps_to (fun j _ ↦ hf_mem j) A).symm

/-- Spectral rank-one decomposition preserving principal support: any complex positive semidefinite
matrix `A` with principal support on `C : Set V` is a sum `∑ j : V, vecMulVec (v j) (star (v j))`
where every vector `v j` vanishes outside `C`. -/
theorem PosSemidef.exists_vecMulVec_decomp_of_hasPrincipalSupport {V : Type*} [Fintype V]
    {C : Set V} {A : Matrix V V ℂ} (hA : A.PosSemidef) (hsupp : A.HasPrincipalSupport C) :
    ∃ v : V → V → ℂ, (∀ j i, i ∉ C → v j i = 0) ∧
      A = ∑ j : V, Matrix.vecMulVec (v j) (star (v j)) := by
  classical
  let lam : V → ℝ := hA.isHermitian.eigenvalues
  let e : V → V → ℂ := fun j ↦ ⇑(hA.isHermitian.eigenvectorBasis j)
  let v : V → V → ℂ := fun j i ↦ (Real.sqrt (lam j) : ℂ) * e j i
  refine ⟨v, fun j i hi ↦ ?_, ?_⟩
  · by_cases hlam : lam j = 0
    · simp [v, hlam]
    · have heig := congrFun (hA.isHermitian.mulVec_eigenvectorBasis j) i
      have hzero : (A *ᵥ e j) i = 0 := by
        simp only [mulVec, dotProduct]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hsupp i l (.inl hi), zero_mul]
      have hscaled : (lam j : ℂ) * e j i = 0 := by
        simpa [e, lam, hzero, Complex.real_smul] using heig.symm
      have he0 : e j i = 0 :=
        (mul_eq_zero.mp hscaled).resolve_left (Complex.ofReal_ne_zero.mpr hlam)
      simp [v, he0]
  · ext i l
    let U : Matrix V V ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix V V ℂ)
    let D : Matrix V V ℂ := diagonal (fun j : V ↦ (lam j : ℂ))
    have hspec : A i l = (U * D * star U) i l := by
      have h := congrFun (congrFun hA.isHermitian.spectral_theorem i) l
      simpa [U, D, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
    rw [hspec, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul_diag : (U * D) i j = e j i * (lam j : ℂ) := by
      rw [Matrix.mul_diagonal]
      rfl
    have hstarU : (star U) j l = star (e j l) := rfl
    rw [hmul_diag, hstarU]
    change e j i * (lam j : ℂ) * star (e j l) =
      ((Real.sqrt (lam j) : ℂ) * e j i) * star ((Real.sqrt (lam j) : ℂ) * e j l)
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ) = (lam j : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hA.eigenvalues_nonneg j)]
    calc e j i * (lam j : ℂ) * starRingEnd ℂ (e j l)
        = e j i * ((Real.sqrt (lam j) : ℂ) * (Real.sqrt (lam j) : ℂ)) *
            starRingEnd ℂ (e j l) := by rw [hsq]
      _ = (Real.sqrt (lam j) : ℂ) * e j i *
            ((Real.sqrt (lam j) : ℂ) * starRingEnd ℂ (e j l)) := by ring

/-- Rank-one maximal-clique decomposition of a complex positive semidefinite matrix with chordal
sparsity pattern `G`. -/
theorem PosSemidef.exists_chordal_vecMulVec_decomp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsChordal) {M : Matrix V V ℂ}
    (hM : M.PosSemidef) (hsp : M.HasSparsityPattern G) :
    ∃ (r : ℕ) (c : Fin r → Finset V) (v : Fin r → V → ℂ),
      (∀ k, c k ∈ G.maximalCliquesFinset) ∧
      (∀ k i, i ∉ c k → v k i = 0) ∧
      M = ∑ k : Fin r, Matrix.vecMulVec (v k) (star (v k)) := by
  classical
  obtain ⟨B, hB, hM_eq⟩ := hM.exists_chordal_clique_decomp hG hsp
  have hdecomp : ∀ C : {C : Finset V // C ∈ G.maximalCliquesFinset},
      ∃ w : V → V → ℂ, (∀ j i, i ∉ (C.val : Set V) → w j i = 0) ∧
        B C.val = ∑ j : V, Matrix.vecMulVec (w j) (star (w j)) :=
    fun C ↦ (hB C.val C.property).1.exists_vecMulVec_decomp_of_hasPrincipalSupport
        (hB C.val C.property).2
  let w : {C : Finset V // C ∈ G.maximalCliquesFinset} → V → V → ℂ :=
    fun C ↦ Classical.choose (hdecomp C)
  have hw_supp : ∀ C j i, i ∉ C.val → w C j i = 0 :=
    fun C j i hi ↦ (Classical.choose_spec (hdecomp C)).1 j i hi
  have hw_eq : ∀ C, B C.val = ∑ j : V, Matrix.vecMulVec (w C j) (star (w C j)) :=
    fun C ↦ (Classical.choose_spec (hdecomp C)).2
  let ι := {C : Finset V // C ∈ G.maximalCliquesFinset} × V
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k ↦ (e.symm k).1.val, fun k ↦ w (e.symm k).1 (e.symm k).2,
    fun k ↦ (e.symm k).1.property, fun k i hi ↦ hw_supp _ _ _ hi, ?_⟩
  rw [hM_eq, ← Finset.sum_attach G.maximalCliquesFinset B]
  have hsum :
      ∑ C ∈ G.maximalCliquesFinset.attach, B C.val =
        ∑ p : ι, Matrix.vecMulVec (w p.1 p.2) (star (w p.1 p.2)) := by
    calc ∑ C ∈ G.maximalCliquesFinset.attach, B C.val
        = ∑ C : {C : Finset V // C ∈ G.maximalCliquesFinset},
            ∑ j : V, Matrix.vecMulVec (w C j) (star (w C j)) := by
          refine Finset.sum_congr rfl fun C _ ↦ hw_eq C
      _ = ∑ p : ι, Matrix.vecMulVec (w p.1 p.2) (star (w p.1 p.2)) :=
          (Fintype.sum_prod_type (fun p : ι ↦ Matrix.vecMulVec (w p.1 p.2) (star (w p.1 p.2)))).symm
  rw [hsum]
  exact Fintype.sum_equiv e _ _ fun p ↦ by simp

end ChordalDecomposition

/-! ### Concrete Positive (`P_3`) and Sharpness (`C_4`) Witnesses -/

section Witnesses

/-- Concrete non-diagonal positive semidefinite witness matrix on `Fin 3` with sparsity pattern
`SimpleGraph.pathGraph 3`: `[[1, 1, 0], [1, 2, 1], [0, 1, 1]]`. -/
def pathThreeWitnessMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1

/-- Definitional formula for `Matrix.pathThreeWitnessMatrix`. -/
lemma pathThreeWitnessMatrix_def :
    pathThreeWitnessMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 := rfl

/-- `Matrix.pathThreeWitnessMatrix` is positive semidefinite. -/
theorem pathThreeWitnessMatrix_posSemidef : pathThreeWitnessMatrix.PosSemidef := by
  let u₁ : Fin 3 → ℂ := fun | 0 => 1 | 1 => 1 | 2 => 0
  let u₂ : Fin 3 → ℂ := fun | 0 => 0 | 1 => 1 | 2 => 1
  have heq : pathThreeWitnessMatrix =
      Matrix.vecMulVec u₁ (star u₁) + Matrix.vecMulVec u₂ (star u₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pathThreeWitnessMatrix, u₁, u₂, vecMulVec_apply]; norm_num
  rw [heq]
  exact (posSemidef_vecMulVec_self_star u₁).add (posSemidef_vecMulVec_self_star u₂)

/-- `Matrix.pathThreeWitnessMatrix` has sparsity pattern `SimpleGraph.pathGraph 3`. -/
theorem pathThreeWitnessMatrix_hasSparsityPattern :
    pathThreeWitnessMatrix.HasSparsityPattern (SimpleGraph.pathGraph 3) := by
  intro i j hij hnadj
  fin_cases i <;> fin_cases j <;>
    simp_all [pathThreeWitnessMatrix, SimpleGraph.pathGraph_adj]

/-- Positive witness: `Matrix.pathThreeWitnessMatrix` admits a maximal-clique positive
semidefinite decomposition over `SimpleGraph.pathGraph 3`. -/
theorem exists_chordal_clique_decomp_pathThreeWitnessMatrix :
    ∃ B : Finset (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ C ∈ (SimpleGraph.pathGraph 3).maximalCliquesFinset,
        (B C).PosSemidef ∧ (B C).HasPrincipalSupport (C : Set (Fin 3))) ∧
      pathThreeWitnessMatrix = ∑ C ∈ (SimpleGraph.pathGraph 3).maximalCliquesFinset, B C :=
  pathThreeWitnessMatrix_posSemidef.exists_chordal_clique_decomp
    (SimpleGraph.isAcyclic_pathGraph 3).isChordal pathThreeWitnessMatrix_hasSparsityPattern

/-- Concrete sharpness witness matrix on `Fin 4` for the non-chordal 4-cycle
`SimpleGraph.cycleGraph 4`: `√2 I + M` where `M = [[0,1,0,-1],[1,0,1,0],[0,1,0,1],[-1,0,1,0]]`. -/
noncomputable def cycleFourWitnessMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (Real.sqrt 2 : ℂ) | 0, 1 => 1  | 0, 2 => 0  | 0, 3 => -1
    | 1, 0 => 1  | 1, 1 => (Real.sqrt 2 : ℂ) | 1, 2 => 1  | 1, 3 => 0
    | 2, 0 => 0  | 2, 1 => 1  | 2, 2 => (Real.sqrt 2 : ℂ) | 2, 3 => 1
    | 3, 0 => -1 | 3, 1 => 0  | 3, 2 => 1  | 3, 3 => (Real.sqrt 2 : ℂ)

/-- Definitional formula for `Matrix.cycleFourWitnessMatrix`. -/
lemma cycleFourWitnessMatrix_def :
    cycleFourWitnessMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (Real.sqrt 2 : ℂ) | 0, 1 => 1  | 0, 2 => 0  | 0, 3 => -1
      | 1, 0 => 1  | 1, 1 => (Real.sqrt 2 : ℂ) | 1, 2 => 1  | 1, 3 => 0
      | 2, 0 => 0  | 2, 1 => 1  | 2, 2 => (Real.sqrt 2 : ℂ) | 2, 3 => 1
      | 3, 0 => -1 | 3, 1 => 0  | 3, 2 => 1  | 3, 3 => (Real.sqrt 2 : ℂ) := rfl

/-- `Matrix.cycleFourWitnessMatrix` is positive semidefinite (via `Aᴴ * A = (2√2) • A`). -/
theorem cycleFourWitnessMatrix_posSemidef : cycleFourWitnessMatrix.PosSemidef := by
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmul :
      cycleFourWitnessMatrixᴴ * cycleFourWitnessMatrix =
        (2 * Real.sqrt 2 : ℝ) • cycleFourWitnessMatrix := by
    have hoff : (Real.sqrt 2 : ℂ) + (Real.sqrt 2 : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by ring
    have hoff_neg : -(Real.sqrt 2 : ℂ) + -(Real.sqrt 2 : ℂ) = -(2 * (Real.sqrt 2 : ℂ)) := by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cycleFourWitnessMatrix, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_four,
        Complex.real_smul, hs2, hoff, hoff_neg, mul_assoc, add_assoc] <;>
      ring
  have hc_pos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  have heq :
      cycleFourWitnessMatrix =
        (2 * Real.sqrt 2 : ℝ)⁻¹ • (cycleFourWitnessMatrixᴴ * cycleFourWitnessMatrix) := by
    rw [hmul, inv_smul_smul₀ hc_pos.ne']
  rw [heq]
  exact (posSemidef_conjTranspose_mul_self cycleFourWitnessMatrix).smul
    (inv_nonneg.mpr hc_pos.le)

/-- `Matrix.cycleFourWitnessMatrix` has sparsity pattern `SimpleGraph.cycleGraph 4`. -/
theorem cycleFourWitnessMatrix_hasSparsityPattern :
    cycleFourWitnessMatrix.HasSparsityPattern (SimpleGraph.cycleGraph 4) := by
  intro i j hij hnadj
  have hpair : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
    revert hij hnadj
    fin_cases i <;> fin_cases j <;> decide
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma maximalCliquesFinset_cycleGraph_four :
    (SimpleGraph.cycleGraph 4).maximalCliquesFinset =
      {{0, 1}, {1, 2}, {2, 3}, {3, 0}} := by
  have hdec : ∀ C : Finset (Fin 4),
      ((SimpleGraph.cycleGraph 4).IsClique (C : Set (Fin 4)) ∧
        ∀ x : Fin 4, x ∉ C → ∃ y ∈ C, ¬ (SimpleGraph.cycleGraph 4).Adj x y) ↔
      C ∈ ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset (Fin 4))) := by decide
  ext C
  rw [SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  exact hdec C

private lemma two_mul_re_le_diag_add {P : Matrix (Fin 4) (Fin 4) ℂ} (hP : P.PosSemidef)
    (i j : Fin 4) :
    2 * (P i j).re ≤ (P i i).re + (P j j).re ∧
      -(2 * (P i j).re) ≤ (P i i).re + (P j j).re := by
  have hH : P j i = star (P i j) := by
    have h := congrFun (congrFun hP.isHermitian j) i
    simpa [conjTranspose_apply] using h.symm
  have hre_ji : (P j i).re = (P i j).re := by rw [hH, Complex.star_def, Complex.conj_re]
  have eval_pair (s : ℂ) (hs : star s = s) (hsq : s * s = 1) :
      0 ≤ (P i i).re + (P j j).re + 2 * s.re * (P i j).re := by
    have hnonneg := hP.re_dotProduct_nonneg (Pi.single i (1 : ℂ) + s • Pi.single j (1 : ℂ))
    have him : s.im = 0 := by
      have := congrArg Complex.im hs
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hquad :
        star (Pi.single i (1 : ℂ) + s • Pi.single j (1 : ℂ)) ⬝ᵥ
          P *ᵥ (Pi.single i (1 : ℂ) + s • Pi.single j (1 : ℂ)) =
        P i i + s * P i j + s * P j i + P j j := by
      have hsx : star (Pi.single i (1 : ℂ) + s • Pi.single j (1 : ℂ)) =
          star (Pi.single i (1 : ℂ)) + s • star (Pi.single j (1 : ℂ)) := by
        rw [star_add, star_smul, hs]
      have hPx : P *ᵥ (Pi.single i (1 : ℂ) + s • Pi.single j (1 : ℂ)) =
          P *ᵥ Pi.single i (1 : ℂ) + s • (P *ᵥ Pi.single j (1 : ℂ)) := by
        rw [mulVec_add, mulVec_smul]
      rw [hsx, hPx, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, star_single_one_dotProduct, star_single_one_dotProduct,
        star_single_one_dotProduct, star_single_one_dotProduct, mulVec_single_one,
        mulVec_single_one]
      change P i i + s * P i j + (s * P j i + s * (s * P j j)) =
        P i i + s * P i j + s * P j i + P j j
      calc P i i + s * P i j + (s * P j i + s * (s * P j j))
          = P i i + s * P i j + s * P j i + (s * s) * P j j := by ring
        _ = P i i + s * P i j + s * P j i + P j j := by rw [hsq, one_mul]
    rw [hquad] at hnonneg
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, him, zero_mul, sub_zero,
      hre_ji] at hnonneg
    linarith
  have hminus := eval_pair (-1) (by simp) (by norm_num)
  have hplus := eval_pair 1 (by simp) (by norm_num)
  simp only [Complex.neg_re, Complex.one_re] at hminus hplus
  exact ⟨by linarith, by linarith⟩

/-- **Chordality sharpness witness**: `Matrix.cycleFourWitnessMatrix` is positive semidefinite
with sparsity pattern `SimpleGraph.cycleGraph 4` (which is non-chordal), yet cannot be written as
a sum of positive semidefinite matrices with principal support on the maximal cliques of
`cycleGraph 4`. -/
theorem not_exists_clique_decomp_cycleFourWitnessMatrix :
    ¬ ∃ B : Finset (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ C ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset,
        (B C).PosSemidef ∧ (B C).HasPrincipalSupport (C : Set (Fin 4))) ∧
      cycleFourWitnessMatrix = ∑ C ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset, B C := by
  rintro ⟨B, hB, hEq⟩
  let C01 : Finset (Fin 4) := {0, 1}
  let C12 : Finset (Fin 4) := {1, 2}
  let C23 : Finset (Fin 4) := {2, 3}
  let C30 : Finset (Fin 4) := {3, 0}
  have hmax := maximalCliquesFinset_cycleGraph_four
  have hmem01 : C01 ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset := by rw [hmax]; decide
  have hmem12 : C12 ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset := by rw [hmax]; decide
  have hmem23 : C23 ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset := by rw [hmax]; decide
  have hmem30 : C30 ∈ (SimpleGraph.cycleGraph 4).maximalCliquesFinset := by rw [hmax]; decide
  have hsum_eq :
      cycleFourWitnessMatrix = B C01 + B C12 + B C23 + B C30 := by
    rw [hEq, hmax]
    have h01 : C01 ∉ ({C12, C23, C30} : Finset (Finset (Fin 4))) := by decide
    have h12 : C12 ∉ ({C23, C30} : Finset (Finset (Fin 4))) := by decide
    have h23 : C23 ∉ ({C30} : Finset (Finset (Fin 4))) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
      Finset.sum_singleton]
    abel
  have hA01 : (B C01 0 1).re = 1 := by
    have h := congrFun (congrFun hsum_eq 0) 1
    simp only [Matrix.add_apply] at h
    rw [(hB C12 hmem12).2 0 1 (.inl (by decide)),
      (hB C23 hmem23).2 0 1 (.inl (by decide)),
      (hB C30 hmem30).2 0 1 (.inr (by decide))] at h
    simp only [add_zero] at h
    simpa [cycleFourWitnessMatrix] using congrArg Complex.re h.symm
  have hA12 : (B C12 1 2).re = 1 := by
    have h := congrFun (congrFun hsum_eq 1) 2
    simp only [Matrix.add_apply] at h
    rw [(hB C01 hmem01).2 1 2 (.inr (by decide)),
      (hB C23 hmem23).2 1 2 (.inl (by decide)),
      (hB C30 hmem30).2 1 2 (.inl (by decide))] at h
    simp only [zero_add, add_zero] at h
    simpa [cycleFourWitnessMatrix] using congrArg Complex.re h.symm
  have hA23 : (B C23 2 3).re = 1 := by
    have h := congrFun (congrFun hsum_eq 2) 3
    simp only [Matrix.add_apply] at h
    rw [(hB C01 hmem01).2 2 3 (.inl (by decide)),
      (hB C12 hmem12).2 2 3 (.inr (by decide)),
      (hB C30 hmem30).2 2 3 (.inl (by decide))] at h
    simp only [zero_add, add_zero] at h
    simpa [cycleFourWitnessMatrix] using congrArg Complex.re h.symm
  have hA03 : (B C30 0 3).re = -1 := by
    have h := congrFun (congrFun hsum_eq 0) 3
    simp only [Matrix.add_apply] at h
    rw [(hB C01 hmem01).2 0 3 (.inr (by decide)),
      (hB C12 hmem12).2 0 3 (.inl (by decide)),
      (hB C23 hmem23).2 0 3 (.inl (by decide))] at h
    simp only [zero_add] at h
    simpa [cycleFourWitnessMatrix] using congrArg Complex.re h.symm
  have hle01 : 2 ≤ (B C01 0 0).re + (B C01 1 1).re := by
    have := (two_mul_re_le_diag_add (hB C01 hmem01).1 0 1).1
    linarith
  have hle12 : 2 ≤ (B C12 1 1).re + (B C12 2 2).re := by
    have := (two_mul_re_le_diag_add (hB C12 hmem12).1 1 2).1
    linarith
  have hle23 : 2 ≤ (B C23 2 2).re + (B C23 3 3).re := by
    have := (two_mul_re_le_diag_add (hB C23 hmem23).1 2 3).1
    linarith
  have hle30 : 2 ≤ (B C30 0 0).re + (B C30 3 3).re := by
    have := (two_mul_re_le_diag_add (hB C30 hmem30).1 0 3).2
    linarith
  have hdiag (k : Fin 4) :
      Real.sqrt 2 = (B C01 k k).re + (B C12 k k).re + (B C23 k k).re + (B C30 k k).re := by
    have h := congrArg Complex.re (congrFun (congrFun hsum_eq k) k)
    fin_cases k <;> simpa [cycleFourWitnessMatrix] using h
  have hd0 : Real.sqrt 2 = (B C01 0 0).re + (B C30 0 0).re := by
    have h := hdiag 0
    rw [(hB C12 hmem12).2 0 0 (.inl (by decide)),
      (hB C23 hmem23).2 0 0 (.inl (by decide))] at h
    simpa using h
  have hd1 : Real.sqrt 2 = (B C01 1 1).re + (B C12 1 1).re := by
    have h := hdiag 1
    rw [(hB C23 hmem23).2 1 1 (.inl (by decide)),
      (hB C30 hmem30).2 1 1 (.inl (by decide))] at h
    simpa using h
  have hd2 : Real.sqrt 2 = (B C12 2 2).re + (B C23 2 2).re := by
    have h := hdiag 2
    rw [(hB C01 hmem01).2 2 2 (.inl (by decide)),
      (hB C30 hmem30).2 2 2 (.inl (by decide))] at h
    simpa using h
  have hd3 : Real.sqrt 2 = (B C23 3 3).re + (B C30 3 3).re := by
    have h := hdiag 3
    rw [(hB C01 hmem01).2 3 3 (.inl (by decide)),
      (hB C12 hmem12).2 3 3 (.inl (by decide))] at h
    simpa using h
  have hsqrt : 2 ≤ Real.sqrt 2 := by linarith
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

end Witnesses

end Matrix
