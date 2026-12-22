module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Basic

/-!
# Seidel Spectrum, Seidel Energy, SC-Equivalence, and Weyl Interlacing

This module develops real Seidel eigenvalues, Seidel energy, spectral moments, switching
invariance, switching-and-complement (SC-) equivalence, and rank-one Weyl interlacing between
Seidel and adjacency eigenvalues for finite simple graphs on top of the canonical
`PaperLib.Combinatorics.SpectralGraph.seidelMatrix` and `SimpleGraph.seidelSwitch` definitions from
`PaperLib.Combinatorics.SpectralGraph.SeidelSwitching` and
`PaperLib.Combinatorics.Hypergraph.TwoGraph`, together with
`PaperLib.Combinatorics.SimpleGraph.Spectrum`, `Mathlib.Combinatorics.SimpleGraph.Star`,
`TauCeti.Analysis.Matrix.Eigenvalues.Basic`, `TauCeti.Analysis.Matrix.Spectrum`, and
`TauCeti.LinearAlgebra.Matrix.Rank`.

## Main declarations

- **Additional Seidel matrix identities**: 
  
  `SimpleGraph.isHermitian_seidelMatrix_real`, `SimpleGraph.seidelMatrix_eq_sub_adjMatrix`,
  
  
  `SimpleGraph.seidelMatrix_sq_apply_self`, `SimpleGraph.trace_seidelMatrix_sq`,
  `SimpleGraph.Iso.reindex_seidelMatrix`.
- **Seidel spectrum and energy**: `SimpleGraph.seidelEigenvalues`,
  `SimpleGraph.seidelEigenvalues_def`, `SimpleGraph.seidelEigenvalues_antitone`,
  `SimpleGraph.sum_seidelEigenvalues_eq_zero`, `SimpleGraph.sum_seidelEigenvalues_sq`,
  `SimpleGraph.sum_seidelEigenvalues_pow_four`, `SimpleGraph.seidelEigenvalues_compl_rev`,
  `SimpleGraph.seidelEigenvalues_bot`, `SimpleGraph.seidelEnergy`, `SimpleGraph.seidelEnergy_def`,
  `SimpleGraph.seidelEnergy_nonneg`, `SimpleGraph.seidelEnergy_compl`,
  `SimpleGraph.seidelEnergy_eq_two_mul_sum_pos_part`,
  `SimpleGraph.seidelEnergy_eq_two_mul_sum_neg_part`, `SimpleGraph.Iso.seidelEigenvalues_eq`,
  `SimpleGraph.Iso.seidelEnergy_eq`, `SimpleGraph.seidelEnergy_bot`,
  `SimpleGraph.seidelEnergy_top`.
- **Seidel switching invariance, vertex isolation, and SC-equivalence**:
  `SimpleGraph.seidelSwitch_idem`, `SimpleGraph.not_seidelSwitch_neighborSet_adj`,
  `SimpleGraph.seidelSwitch_starGraph_center`, `SimpleGraph.IsSCEquiv`,
  `SimpleGraph.isSCEquiv_def`, `SimpleGraph.isSCEquiv_refl`, `SimpleGraph.isSCEquiv_symm`,
  `SimpleGraph.isSCEquiv_trans`, `SimpleGraph.seidelEigenvalues_seidelSwitch`,
  `SimpleGraph.seidelEnergy_seidelSwitch`, `SimpleGraph.seidelEnergy_starGraph`,
  `SimpleGraph.IsSCEquiv.seidelEnergy_eq`.
- **Weyl interlacing and witnesses**:
  `SimpleGraph.seidelEigenvalues_le_neg_one_sub_two_mul_adjEigenvalues`,
  `SimpleGraph.neg_one_sub_two_mul_adjEigenvalues_le_seidelEigenvalues`,
  `SimpleGraph.seidelEnergy_completeGraph_fin_three`,
  `SimpleGraph.seidelEnergy_starGraph_fin_four`,
  `SimpleGraph.seidelSwitch_starGraph_fin_four_ne_self`,
  `SimpleGraph.seidelEnergy_seidelSwitch_starGraph_fin_four`.

## References

* M. Einollahzadeh, M. A. Nematollahi, *An improved lower bound for the Seidel energy of tree
  graphs*, arXiv:2109.04826 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Additional Seidel Matrix Identities -/

section SeidelMatrixExtras

variable {V : Type*}

section MatrixRing
variable (G : SimpleGraph V) (R : Type*) [Ring R] [DecidableRel G.Adj] [DecidableEq V]

/-- Fundamental identity relating the Seidel matrix to the adjacency matrix:
`S(G) = J - I - 2 A(G)` with `J = Matrix.of (fun _ _ ↦ 1)`. -/
theorem seidelMatrix_eq_sub_adjMatrix :
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) = Matrix.of (fun _ _ ↦ (1 : R)) - 1 - (2
      : R) • G.adjMatrix R := by
  ext u v
  simp only [Matrix.sub_apply,
    Matrix.of_apply, Matrix.one_apply,
    Matrix.smul_apply, adjMatrix_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · simp [huv, hadj]; norm_num
    · simp [huv, hadj]

/-- Every diagonal entry of `(PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) ^ 2` equals
`|V| - 1`. -/
theorem seidelMatrix_sq_apply_self [Fintype V] (v : V) :
    ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) ^ 2) v v = (Fintype.card V : R) - 1 :=
      by
  rw [sq, Matrix.mul_apply]
  have hterm (w : V) : (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) v w *
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) w v =
      (1 : R) - if w = v then 1 else 0 := by
    by_cases hw : w = v
    · subst hw; simp
    · by_cases hadj : G.Adj v w
      · simp [hw, Ne.symm hw, hadj, hadj.symm]
      · have hadj' : ¬G.Adj w v := fun h ↦ hadj h.symm; simp [hw, Ne.symm hw, hadj, hadj']
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The trace of `(PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) ^ 2` equals `|V| (|V| -
1)`. -/
theorem trace_seidelMatrix_sq [Fintype V] :
    ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) ^ 2).trace = (Fintype.card V : R) *
      ((Fintype.card V : R) - 1) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, seidelMatrix_sq_apply_self, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

end MatrixRing

/-- The real Seidel matrix of any simple graph is Hermitian. -/
theorem isHermitian_seidelMatrix_real (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j; by_cases h : i = j
    <;> simp [h, eq_comm, adj_comm]

/-- Reindexing the Seidel matrix along `e : G ≃g H` yields the Seidel matrix of `H`. -/
theorem Iso.reindex_seidelMatrix {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (R : Type*) [Ring R] [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq V]
    [DecidableEq W] (e : G ≃g H) :
    Matrix.reindex e.toEquiv e.toEquiv (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G R) =
      PaperLib.Combinatorics.SpectralGraph.seidelMatrix H R := by
  ext u v
  simp
    only
    [Matrix.reindex_apply,
    Matrix.submatrix_apply]
  by_cases huv : u = v
  · simp [huv]
  · have hadj : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v := e.symm.map_rel_iff
    by_cases h : H.Adj u v <;> simp [huv, hadj, h]

end SeidelMatrixExtras

/-! ### 2. Real Seidel Eigenvalues and Seidel Energy -/

section SeidelSpectrumHelpers

private lemma isHermitian_smul_add_smul_one {V : Type*} [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (a b : ℝ) : (a • A + b • (1 : Matrix V V ℝ)).IsHermitian := by
  have htr : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, htr]

private lemma allOnes_eq_conjTranspose_mul {V : Type*} :
    Matrix.of (fun _ _ : V ↦ (1 : ℝ)) =
      (Matrix.of fun (_ : Fin 1) (_ : V) ↦ (1 : ℝ))ᴴ *
        Matrix.of fun (_ : Fin 1) (_ : V) ↦ (1 : ℝ) := by
  ext u v; simp [Matrix.mul_apply]

private lemma posSemidef_allOnes {V : Type*} :
    (Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef := by
  rw [allOnes_eq_conjTranspose_mul]; exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma rank_allOnes_le_one {V : Type*} [Finite V] :
    (Matrix.of (fun _ _ : V ↦ (1 : ℝ))).rank ≤ 1 :=
  (Matrix.rank_le_iff_exists_eq_mul _ 1).mpr ⟨_, _, allOnes_eq_conjTranspose_mul⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_congr {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A = B) : hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

private lemma eigenvalues₀_eq_of_charpoly_eq_prod {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {f : Fin (Fintype.card V) → ℝ} (hf : Antitone f)
    (hchar : A.charpoly = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (f i))) :
    hA.eigenvalues₀ = f := by
  have hroots : A.charpoly.roots = Multiset.map f Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

private lemma charpoly_smul_add_smul_one {A : Matrix V V ℝ} (hA : A.IsHermitian) (a b : ℝ) :
    (a • A + b • (1 : Matrix V V ℝ)).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (a * hA.eigenvalues₀ i + b)) := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
  have hdiag : a • A + b • (1 : Matrix V V ℝ) =
      U (Matrix.diagonal fun v ↦ a * hA.eigenvalues v + b) := by
    have hsp : A = U (Matrix.diagonal hA.eigenvalues) := by simpa [U] using hA.spectral_theorem
    have hlin : a • Matrix.diagonal hA.eigenvalues + b • (1 : Matrix V V ℝ) =
        Matrix.diagonal fun v ↦ a * hA.eigenvalues v + b := by
      ext u v; by_cases huv : u = v <;> simp [huv]
    conv_lhs => rw [hsp]
    rw [← map_one U, ← map_smul, ← map_smul, ← map_add, hlin]
  rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp only [Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal]
  refine Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun v ↦ ?_
  have hev := hA.eigenvalues_apply_equivOfCardEq
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v)
  simp only [Equiv.apply_symm_apply] at hev; rw [hev]

private lemma eigenvalues₀_smul_add_smul_one_of_nonneg {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {a b : ℝ} (ha : 0 ≤ a) (hB : (a • A + b • (1 : Matrix V V ℝ)).IsHermitian) :
    hB.eigenvalues₀ = fun i ↦ a * hA.eigenvalues₀ i + b :=
  eigenvalues₀_eq_of_charpoly_eq_prod hB (fun _ _ hij ↦
    add_le_add (mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) ha) le_rfl)
    (charpoly_smul_add_smul_one hA a b)

private lemma eigenvalues₀_smul_add_smul_one_of_nonpos {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {a b : ℝ} (ha : a ≤ 0) (hB : (a • A + b • (1 : Matrix V V ℝ)).IsHermitian) :
    hB.eigenvalues₀ = fun i ↦ a * hA.eigenvalues₀ i.rev + b := by
  refine eigenvalues₀_eq_of_charpoly_eq_prod hB (fun _ _ hij ↦ ?_) ?_
  · exact add_le_add
      (mul_le_mul_of_nonpos_left (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)) ha) le_rfl
  · rw [charpoly_smul_add_smul_one hA a b]
    exact Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by simp

end SeidelSpectrumHelpers

section SeidelSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

section FixedGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The real Seidel eigenvalues of a finite simple graph `G`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def seidelEigenvalues : Fin (Fintype.card V) → ℝ :=
  G.isHermitian_seidelMatrix_real.eigenvalues₀

/-- Definitional expansion of `SimpleGraph.seidelEigenvalues`. -/
theorem seidelEigenvalues_def :
    G.seidelEigenvalues = G.isHermitian_seidelMatrix_real.eigenvalues₀ := by rfl

/-- The real Seidel eigenvalue tuple `G.seidelEigenvalues` is antitone (nonincreasing). -/
theorem seidelEigenvalues_antitone : Antitone G.seidelEigenvalues :=
  G.isHermitian_seidelMatrix_real.eigenvalues₀_antitone

private lemma sum_seidelEigenvalues_pow (k : ℕ) :
    ∑ i : Fin (Fintype.card V), G.seidelEigenvalues i ^ k =
      (((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)) ^ k).trace := by
  have hsum : ∑ i : Fin (Fintype.card V), G.seidelEigenvalues i ^ k =
      ∑ v : V, G.isHermitian_seidelMatrix_real.eigenvalues v ^ k :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _ fun i ↦ by
      rw [seidelEigenvalues_def, G.isHermitian_seidelMatrix_real.eigenvalues_apply_equivOfCardEq]
  have htr : (((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)) ^ k).trace =
      ∑ v : V, G.isHermitian_seidelMatrix_real.eigenvalues v ^ k := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      G.isHermitian_seidelMatrix_real.trace_pow_eq_sum_eigenvalues_pow k
  rw [hsum, ← htr]

/-- The sum of the real Seidel eigenvalues of any finite simple graph is `0`. -/
theorem sum_seidelEigenvalues_eq_zero :
    ∑ i : Fin (Fintype.card V), G.seidelEigenvalues i = 0 := by
  simpa [Matrix.trace] using sum_seidelEigenvalues_pow G 1

/-- The sum of squares of the real Seidel eigenvalues of `G` equals `|V| (|V| - 1)`. -/
theorem sum_seidelEigenvalues_sq :
    ∑ i : Fin (Fintype.card V), G.seidelEigenvalues i ^ 2 =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  rw [sum_seidelEigenvalues_pow G 2, trace_seidelMatrix_sq]

/-- The fourth spectral moment of `G.seidelEigenvalues` equals the sum of squared entries of
`((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)) ^ 2`. -/
theorem sum_seidelEigenvalues_pow_four :
    ∑ i : Fin (Fintype.card V), G.seidelEigenvalues i ^ 4 =
      ∑ u : V, ∑ v : V, (((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ) ^ 2) u v) ^ 2 :=
        by
  have hsymm : (((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)) ^ 2)ᵀ =
    ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)) ^ 2 := by
    rw [sq, Matrix.transpose_mul, (show (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)ᵀ =
      PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ by
      ext i j; by_cases h : i = j <;> simp [h, eq_comm, adj_comm])]
  rw [sum_seidelEigenvalues_pow G 4, show (4 : ℕ) = 2 + 2 from rfl, pow_add, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv : (((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)) ^ 2) v u =
    (((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)) ^ 2) u v := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm u) v
  rw [hv, ← sq]

/-- Taking the complement of a finite simple graph negates and reverses its ordered real Seidel
eigenvalues. -/
theorem seidelEigenvalues_compl_rev [DecidableRel Gᶜ.Adj] (i : Fin (Fintype.card V)) :
    Gᶜ.seidelEigenvalues i = -G.seidelEigenvalues i.rev := by
  have hmat : PaperLib.Combinatorics.SpectralGraph.seidelMatrix Gᶜ ℝ =
      (-1 : ℝ) • (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)
    + (0 : ℝ) • (1 : Matrix V V ℝ) := by
    ext u v; by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
      simp [huv, hadj, compl_adj]
  have hB := isHermitian_smul_add_smul_one G.isHermitian_seidelMatrix_real (-1) 0
  have hev := eigenvalues₀_smul_add_smul_one_of_nonpos G.isHermitian_seidelMatrix_real
    (by norm_num : (-1 : ℝ) ≤ 0) hB
  rw [seidelEigenvalues_def, eigenvalues₀_congr Gᶜ.isHermitian_seidelMatrix_real hB hmat, hev]
  simp [seidelEigenvalues_def]

/-- The **Seidel energy** `E_S(G) = ∑ i, |θᵢ(G)|` of a finite simple graph `G`, defined as the sum
of the absolute values of its real Seidel eigenvalues. -/
noncomputable def seidelEnergy : ℝ :=
  ∑ i : Fin (Fintype.card V), |G.seidelEigenvalues i|

/-- Definitional expansion of `SimpleGraph.seidelEnergy`. -/
theorem seidelEnergy_def : G.seidelEnergy = ∑ i : Fin (Fintype.card V), |G.seidelEigenvalues i| :=
  by rfl

/-- The Seidel energy of any finite simple graph is nonnegative. -/
theorem seidelEnergy_nonneg : 0 ≤ G.seidelEnergy :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Complementing a finite simple graph preserves its Seidel energy. -/
@[simp]
theorem seidelEnergy_compl [DecidableRel Gᶜ.Adj] : Gᶜ.seidelEnergy = G.seidelEnergy := by
  rw [seidelEnergy_def, seidelEnergy_def]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
    rw [seidelEigenvalues_compl_rev, abs_neg]; rfl

/-- The Seidel energy equals twice the sum of the positive parts of the Seidel eigenvalues. -/
theorem seidelEnergy_eq_two_mul_sum_pos_part :
    G.seidelEnergy = 2 * ∑ i : Fin (Fintype.card V), max 0 (G.seidelEigenvalues i) := by
  have hsum : G.seidelEnergy + ∑ i, G.seidelEigenvalues i =
      2 * ∑ i, max 0 (G.seidelEigenvalues i) := by
    rw [seidelEnergy_def, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total 0 (G.seidelEigenvalues i) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right hx]; ring
    · rw [abs_of_nonpos hx, max_eq_left hx]; ring
  rwa [sum_seidelEigenvalues_eq_zero, add_zero] at hsum

/-- The Seidel energy equals twice the sum of the negative parts of the Seidel eigenvalues. -/
theorem seidelEnergy_eq_two_mul_sum_neg_part :
    G.seidelEnergy = 2 * ∑ i : Fin (Fintype.card V), max 0 (-G.seidelEigenvalues i) := by
  classical
  rw [← seidelEnergy_compl G, seidelEnergy_eq_two_mul_sum_pos_part]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by rw [seidelEigenvalues_compl_rev]; rfl

end FixedGraph

/-- Isomorphic finite simple graphs have identical ordered real Seidel eigenvalues up to
`Fin.cast` along the cardinality equivalence. -/
theorem Iso.seidelEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (i : Fin (Fintype.card V)) :
    G.seidelEigenvalues i = H.seidelEigenvalues (Fin.cast (Fintype.card_congr e.toEquiv) i) := by
  have hchar : ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)).charpoly =
    ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix H ℝ)).charpoly := by
    rw [← e.reindex_seidelMatrix ℝ, Matrix.charpoly_reindex]
  have hlist : List.ofFn G.seidelEigenvalues = List.ofFn H.seidelEigenvalues := by
    rw [seidelEigenvalues_def, seidelEigenvalues_def,
      ← G.isHermitian_seidelMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← H.isHermitian_seidelMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg H.seidelEigenvalues (Fin.ext rfl))

/-- Isomorphic finite simple graphs have equal Seidel energy. -/
theorem Iso.seidelEnergy_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.seidelEnergy = H.seidelEnergy := by
  rw [seidelEnergy_def, seidelEnergy_def]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun i ↦ by
    rw [e.seidelEigenvalues_eq i]; rfl

private lemma seidelEnergy_congr_eq {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G = H) : G.seidelEnergy = H.seidelEnergy :=
  Iso.seidelEnergy_eq ⟨Equiv.refl V, by subst h; simp⟩

/-- Explicit real Seidel eigenvalues of the edgeless graph `⊥`: the largest eigenvalue is
`|V| - 1` and all remaining eigenvalues equal `-1`. -/
theorem seidelEigenvalues_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (i : Fin (Fintype.card V)) :
    (⊥ : SimpleGraph V).seidelEigenvalues i =
      if (i : ℕ) = 0 then (Fintype.card V : ℝ) - 1 else -1 := by
  let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
  have hJ_psd : J.PosSemidef := posSemidef_allOnes
  have hJ_tail (j : Fin (Fintype.card V)) (hj : (j : ℕ) ≠ 0) :
      hJ_psd.isHermitian.eigenvalues₀ j = 0 :=
    hJ_psd.eigenvalues₀_eq_zero_of_rank_le rank_allOnes_le_one j (Nat.one_le_iff_ne_zero.mpr hj)
  let i₀ : Fin (Fintype.card V) := ⟨0, Nat.zero_le (i : ℕ) |>.trans_lt i.isLt⟩
  have hJ_zero : hJ_psd.isHermitian.eigenvalues₀ i₀ = (Fintype.card V : ℝ) := by
    have hsum_all : ∑ j : Fin (Fintype.card V), hJ_psd.isHermitian.eigenvalues₀ j =
        (Fintype.card V : ℝ) := by
      have h1 : ∑ j : Fin (Fintype.card V), hJ_psd.isHermitian.eigenvalues₀ j =
          ∑ v : V, hJ_psd.isHermitian.eigenvalues v :=
        (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
      have htr : J.trace = ∑ v : V, hJ_psd.isHermitian.eigenvalues v := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          hJ_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [h1, ← htr]; simp [J, Matrix.trace]
    have hsplit := Finset.add_sum_erase Finset.univ hJ_psd.isHermitian.eigenvalues₀
      (Finset.mem_univ i₀)
    have herase : ∑ j ∈ Finset.univ.erase i₀, hJ_psd.isHermitian.eigenvalues₀ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hJ_tail j fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    linarith
  have hmat :
      (PaperLib.Combinatorics.SpectralGraph.seidelMatrix (⊥ : SimpleGraph V) ℝ) = (1 : ℝ) • J + (-1
        : ℝ) • (1 : Matrix V V ℝ) := by
    ext u v; by_cases h : u = v <;> simp [J, h]
  have hB := isHermitian_smul_add_smul_one hJ_psd.isHermitian 1 (-1)
  have hev := eigenvalues₀_smul_add_smul_one_of_nonneg hJ_psd.isHermitian
    (by norm_num : (0 : ℝ) ≤ 1) hB
  rw [seidelEigenvalues_def,
    eigenvalues₀_congr (⊥ : SimpleGraph V).isHermitian_seidelMatrix_real hB hmat, hev]
  by_cases hi : (i : ℕ) = 0
  · rw [show i = i₀ from Fin.ext hi]; simp only [i₀, ↓reduceIte, hJ_zero, one_mul]; ring
  · simp [hi, hJ_tail i hi]

/-- On any nonempty finite vertex set `V`, the edgeless graph `⊥` has Seidel energy
`2 |V| - 2`. -/
theorem seidelEnergy_bot [Nonempty V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).seidelEnergy = 2 * (Fintype.card V : ℝ) - 2 := by
  rw [seidelEnergy_eq_two_mul_sum_pos_part]
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0 : max 0 ((⊥ : SimpleGraph V).seidelEigenvalues i₀) = (Fintype.card V : ℝ) - 1 := by
    rw [seidelEigenvalues_bot]; simp only [i₀, ↓reduceIte]
    have hcard : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    exact max_eq_right (sub_nonneg.mpr hcard)
  have herase : ∑ i ∈ Finset.univ.erase i₀, max 0 ((⊥ : SimpleGraph V).seidelEigenvalues i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [seidelEigenvalues_bot, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; norm_num
  rw [h0, herase, add_zero]; ring

/-- On any nonempty finite vertex set `V`, the complete graph `⊤` has Seidel energy
`2 |V| - 2`. -/
theorem seidelEnergy_top [Nonempty V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).seidelEnergy = 2 * (Fintype.card V : ℝ) - 2 := by
  classical
  rw [seidelEnergy_congr_eq (compl_bot (α := SimpleGraph V)).symm, seidelEnergy_compl,
    seidelEnergy_bot]

end SeidelSpectrum

/-! ### 3. Seidel Switching Spectral Invariance and SC-Equivalence -/

section SeidelSwitchingSpectral

variable {V : Type*}

/-- Seidel switching with respect to a fixed subset `S` is an involution. -/
theorem seidelSwitch_idem (G : SimpleGraph V) (S : Set V) :
    (G.seidelSwitch S).seidelSwitch S = G := by
  rw [seidelSwitch_seidelSwitch, symmDiff_self, Set.bot_eq_empty, seidelSwitch_empty]

/-- Switching any simple graph `G` along the open neighborhood `G.neighborSet v` converts `v` into
an isolated vertex. -/
theorem not_seidelSwitch_neighborSet_adj (G : SimpleGraph V) (v w : V) :
    ¬ (G.seidelSwitch (G.neighborSet v)).Adj v w := by
  rw [seidelSwitch_adj]
  rintro ⟨_, hiff⟩
  have hv : v ∉ G.neighborSet v := G.notMem_neighborSet_self
  by_cases hvw : G.Adj v w
  · have hw : w ∈ G.neighborSet v := hvw
    exact hv ((hiff.mpr hvw).mpr hw)
  · have hw : w ∉ G.neighborSet v := hvw
    exact hvw (hiff.mp ⟨fun h ↦ (hv h).elim, fun h ↦ (hw h).elim⟩)

/-- Switching the star graph centered at `r` about `{r}` yields the edgeless graph `⊥`. -/
theorem seidelSwitch_starGraph_center (r : V) : (starGraph r).seidelSwitch {r} = ⊥ := by
  ext u v
  simp only [seidelSwitch_adj, starGraph_adj, Set.mem_singleton_iff, bot_adj]
  by_cases hu : u = r <;> by_cases hv : v = r <;> simp [hu, hv]

/-- Two simple graphs on `V` are **SC-equivalent** (switching-and-complement equivalent) if one
can be obtained from the other or its complement by a Seidel switch. -/
def IsSCEquiv (G H : SimpleGraph V) : Prop :=
  ∃ S : Set V, H = G.seidelSwitch S ∨ H = Gᶜ.seidelSwitch S

/-- Definitional characterization of `SimpleGraph.IsSCEquiv`. -/
theorem isSCEquiv_def (G H : SimpleGraph V) :
    G.IsSCEquiv H ↔ ∃ S : Set V, H = G.seidelSwitch S ∨ H = Gᶜ.seidelSwitch S := by rfl

/-- SC-equivalence is reflexive. -/
theorem isSCEquiv_refl (G : SimpleGraph V) : G.IsSCEquiv G :=
  ⟨∅, Or.inl G.seidelSwitch_empty.symm⟩

/-- SC-equivalence is symmetric. -/
theorem isSCEquiv_symm {G H : SimpleGraph V} (h : G.IsSCEquiv H) : H.IsSCEquiv G := by
  rcases h with ⟨S, rfl | rfl⟩
  · exact ⟨S, Or.inl (G.seidelSwitch_idem S).symm⟩
  · exact ⟨S, Or.inr (by rw [← seidelSwitch_compl_graph, compl_compl, seidelSwitch_idem])⟩

/-- SC-equivalence is transitive. -/
theorem isSCEquiv_trans {G H K : SimpleGraph V} (hGH : G.IsSCEquiv H) (hHK : H.IsSCEquiv K) :
    G.IsSCEquiv K := by
  rcases hGH with ⟨S, rfl | rfl⟩ <;> rcases hHK with ⟨T, rfl | rfl⟩
  · exact ⟨symmDiff S T, Or.inl (G.seidelSwitch_seidelSwitch S T)⟩
  · exact ⟨symmDiff S T, Or.inr (by rw [← seidelSwitch_compl_graph, seidelSwitch_seidelSwitch])⟩
  · exact ⟨symmDiff S T, Or.inr (Gᶜ.seidelSwitch_seidelSwitch S T)⟩
  · exact ⟨symmDiff S T, Or.inl (by
      rw [← seidelSwitch_compl_graph, compl_compl, seidelSwitch_seidelSwitch])⟩

section Fintype

variable [Fintype V] [DecidableEq V]

/-- Seidel switching preserves the ordered real Seidel eigenvalues. -/
theorem seidelEigenvalues_seidelSwitch (G : SimpleGraph V) (S : Set V)
    [DecidableRel G.Adj] [DecidableRel (G.seidelSwitch S).Adj] :
    (G.seidelSwitch S).seidelEigenvalues = G.seidelEigenvalues := by
  classical
  let D : Matrix V V ℝ := Matrix.diagonal fun v ↦ if v ∈ S then (1 : ℝ) else -1
  have hDD : D * D = 1 := by
    ext u v
    by_cases huv : u = v
    · subst huv; by_cases hu : u ∈ S <;> simp [D, hu]
    · simp [D, huv]
  have hmat : (PaperLib.Combinatorics.SpectralGraph.seidelMatrix (G.seidelSwitch S) ℝ) = D *
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ) * D := by
    have hcongr : (PaperLib.Combinatorics.SpectralGraph.seidelMatrix (G.seidelSwitch S) ℝ) =
        @PaperLib.Combinatorics.SpectralGraph.seidelMatrix V (G.seidelSwitch S)
          (instDecidableRelSeidelSwitchAdj G S) ℝ _ _ := by
      ext u v; simp [PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply]
    rw [hcongr]
    exact seidelMatrix_seidelSwitch G S ℝ
  have hchar : ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix (G.seidelSwitch S) ℝ)).charpoly =
    ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)).charpoly := by
    rw [hmat, Matrix.charpoly_mul_comm, ← mul_assoc, hDD, one_mul]
  rw [seidelEigenvalues_def, seidelEigenvalues_def]
  exact List.ofFn_inj.mp (by
    rw [← (G.seidelSwitch S).isHermitian_seidelMatrix_real.sort_roots_charpoly_eq_eigenvalues₀,
      ← G.isHermitian_seidelMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, hchar])

/-- Seidel switching preserves Seidel energy. -/
@[simp]
theorem seidelEnergy_seidelSwitch (G : SimpleGraph V) (S : Set V)
    [DecidableRel G.Adj] [DecidableRel (G.seidelSwitch S).Adj] :
    (G.seidelSwitch S).seidelEnergy = G.seidelEnergy := by
  rw [seidelEnergy_def, seidelEnergy_def, seidelEigenvalues_seidelSwitch]

/-- Any star graph on a finite vertex set `V` has Seidel energy `2 |V| - 2`. -/
theorem seidelEnergy_starGraph (r : V) [DecidableRel (starGraph r).Adj] :
    (starGraph r).seidelEnergy = 2 * (Fintype.card V : ℝ) - 2 := by
  have : Nonempty V := ⟨r⟩
  classical
  rw [← seidelEnergy_seidelSwitch (starGraph r) {r},
    seidelEnergy_congr_eq (seidelSwitch_starGraph_center r), seidelEnergy_bot]

/-- SC-equivalent finite simple graphs have equal Seidel energy. -/
theorem IsSCEquiv.seidelEnergy_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.IsSCEquiv H) : G.seidelEnergy = H.seidelEnergy := by
  classical
  rcases h with ⟨S, hH | hH⟩
  · rw [seidelEnergy_congr_eq hH, seidelEnergy_seidelSwitch]
  · rw [seidelEnergy_congr_eq hH, seidelEnergy_seidelSwitch, seidelEnergy_compl]

end Fintype

end SeidelSwitchingSpectral

/-! ### 4. Weyl Rank-One Interlacing Between Seidel and Adjacency Eigenvalues -/

section WeylInterlacing

private lemma seidelMatrix_sub_affine_adjMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ) - ((-2 : ℝ) • G.adjMatrix ℝ + (-1 : ℝ) •
      (1 : Matrix V V ℝ)) =
      Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rw [seidelMatrix_eq_sub_adjMatrix]; ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_affine_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hB : ((-2 : ℝ) • G.adjMatrix ℝ + (-1 : ℝ) • (1 : Matrix V V ℝ)).IsHermitian)
    (j : Fin (Fintype.card V)) :
    hB.eigenvalues₀ j = -1 - 2 * G.adjEigenvalues j.rev := by
  rw [eigenvalues₀_smul_add_smul_one_of_nonpos G.isHermitian_adjMatrix_real (by norm_num) hB,
    adjEigenvalues_def]
  ring

/-- Upper Weyl rank-one interlacing bound between Seidel and adjacency eigenvalues:
`θ_k(G) ≤ -1 - 2 λ_{n - 1 - i}(G)` whenever `i + 1 ≤ k`. -/
theorem seidelEigenvalues_le_neg_one_sub_two_mul_adjEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] {i k : Fin (Fintype.card V)} (hk : (i : ℕ) + 1 ≤ k) :
    G.seidelEigenvalues k ≤ -1 - 2 * G.adjEigenvalues i.rev := by
  have hB := isHermitian_smul_add_smul_one G.isHermitian_adjMatrix_real (-2) (-1)
  have hrank : ((PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ) - ((-2 : ℝ) • G.adjMatrix ℝ
    + (-1 : ℝ) • 1)).rank ≤ 1 := by
    rw [seidelMatrix_sub_affine_adjMatrix]; exact rank_allOnes_le_one
  rw [seidelEigenvalues_def, ← eigenvalues₀_affine_adjMatrix G hB i]
  exact G.isHermitian_seidelMatrix_real.eigenvalues₀_le_of_rank_sub_le hB hrank hk

/-- Lower Weyl rank-one interlacing bound between Seidel and adjacency eigenvalues:
`-1 - 2 λ_{n - 1 - k}(G) ≤ θ_i(G)` whenever `i + 1 ≤ k`. -/
theorem neg_one_sub_two_mul_adjEigenvalues_le_seidelEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] {i k : Fin (Fintype.card V)} (hk : (i : ℕ) + 1 ≤ k) :
    -1 - 2 * G.adjEigenvalues k.rev ≤ G.seidelEigenvalues i := by
  have hB := isHermitian_smul_add_smul_one G.isHermitian_adjMatrix_real (-2) (-1)
  have hrank : (((-2 : ℝ) • G.adjMatrix ℝ + (-1 : ℝ) • 1) -
    (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G ℝ)).rank ≤ 1 := by
    rw [← neg_sub, Matrix.rank_neg, seidelMatrix_sub_affine_adjMatrix]; exact rank_allOnes_le_one
  rw [seidelEigenvalues_def, ← eigenvalues₀_affine_adjMatrix G hB k]
  exact hB.eigenvalues₀_le_of_rank_sub_le G.isHermitian_seidelMatrix_real hrank hk

end WeylInterlacing

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section SeidelWitnesses

/-- The complete graph `K₃` on `Fin 3` has Seidel energy `4`. -/
theorem seidelEnergy_completeGraph_fin_three : (completeGraph (Fin 3)).seidelEnergy = 4 := by
  rw [seidelEnergy_congr_eq (completeGraph_eq_top (Fin 3)), seidelEnergy_top]; norm_num

/-- The star graph on `Fin 4` centered at `0` has Seidel energy `6`. -/
theorem seidelEnergy_starGraph_fin_four : (starGraph (0 : Fin 4)).seidelEnergy = 6 := by
  rw [seidelEnergy_starGraph]; norm_num

/-- Switching the star graph on `Fin 4` centered at `0` along `{1}` strictly changes adjacency
(deleting the edge `{0, 1}`), hence produces a distinct graph. -/
theorem seidelSwitch_starGraph_fin_four_ne_self :
    (starGraph (0 : Fin 4)).seidelSwitch {1} ≠ starGraph (0 : Fin 4) := by
  intro heq
  have hadj : (starGraph (0 : Fin 4)).Adj 0 1 := by simp
  have hnot : ¬ ((starGraph (0 : Fin 4)).seidelSwitch {1}).Adj 0 1 := by simp [seidelSwitch_adj]
  rw [heq] at hnot
  exact hnot hadj

/-- Switching the star graph on `Fin 4` centered at `0` along `{1}` preserves its Seidel energy
`6` while changing its adjacency relation. -/
theorem seidelEnergy_seidelSwitch_starGraph_fin_four :
    ((starGraph (0 : Fin 4)).seidelSwitch {1}).seidelEnergy = 6 := by
  rw [seidelEnergy_seidelSwitch, seidelEnergy_starGraph_fin_four]

end SeidelWitnesses

end SimpleGraph
