module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian

import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Spanning In-Trees, Out-Laplacian Spectrum, and H-Matrix Block Diagonalization

This module develops the rooted spanning-tree spectral and reduced H-matrix block-diagonalization
theory for directed out-Laplacians `Matrix.outLaplacian` of finite nonnegative weight matrices,
building on `PaperLib.Combinatorics.Digraph.InTree`,
`PaperLib.Combinatorics.Digraph.RootedForest`,
`PaperLib.Combinatorics.Digraph.Connectivity`,
`PaperLib.Combinatorics.Digraph.WeightedLaplacian`, and
`PaperLib.Analysis.ODE.Observability`:

1. **Spanning in-trees and rooted reachability equivalences (`namespace Digraph`)**:
   `Digraph.HasSpanningInTree` (`∃ T ≤ D, T.IsInTree`), monotone upward closure, strict spanning
   in-tree refinement (`Digraph.hasSpanningInTree_iff_exists_isStrictRootedInTree`), equivalence
   with global root reachability (`Digraph.hasSpanningInTree_iff_exists_forall_reflTransGen`) and
   converse quasi-strong connectivity
   (`Digraph.hasSpanningInTree_iff_isQuasiStronglyConnected_reverse`) on arbitrary vertex types,
   and equivalence with converse spanning rooted trees
   (`Digraph.hasSpanningInTree_iff_exists_le_reverse_isRootedTree`) on finite vertex types.
2. **Image and spectral location of nonnegative out-Laplacians (`namespace Matrix`)**:
   exclusion of the all-ones vector from `LinearMap.range A.outLaplacian.mulVecLin`
   (`Matrix.outLaplacian_mulVec_ne_one`, `Matrix.one_notMem_range_mulVecLin_outLaplacian`), and
   strictly positive real part of every nonzero eigenvalue of `A.outLaplacian`
   (`Matrix.eq_zero_or_re_pos_of_outLaplacian_eigenvector`,
   `Matrix.eq_zero_or_re_pos_of_aeval_charpoly_outLaplacian_eq_zero`), plus the negated-matrix
   Hurwitz characterization `Matrix.isHurwitzStable_neg_iff`.
3. **Kernel rigidity, normalized left zero-eigenvector, and H-matrix decomposition**:
   under `A.IsNonnegWeightMatrix` and `A.supportDigraph.HasSpanningInTree`, constant right-kernel
   characterization and dimension `1`
   (`Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq_of_hasSpanningInTree`,
   `Matrix.finrank_ker_mulVecLin_outLaplacian_eq_one_of_hasSpanningInTree`), existence,
   uniqueness, and entrywise nonnegativity of the normalized left zero-eigenvector `r`
   (`Matrix.existsUnique_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree`,
   `Matrix.nonneg_of_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree`), and full reduced H-matrix
   similarity block-diagonalization on `Fin n` (`Matrix.exists_outLaplacian_hMatrix_fin`) yielding
   `H = W * A.outLaplacian * U` with `(-H).IsHurwitzStable`.
4. **Concrete witnesses and sharpness (`namespace Matrix`)**:
   `Matrix.inStarWeight3` on `Fin 3` (neither strongly connected nor weight-balanced, yet
   admitting a spanning in-tree and Hurwitz-stable `-H`) and the disconnected zero weight matrix
   on `Fin 2` (`Matrix.zero_fin_two_not_hasSpanningInTree_and_not_isHurwitzStable`).

## Main declarations

- `Digraph.HasSpanningInTree`, `Digraph.hasSpanningInTree_def`, `Digraph.hasSpanningInTree_iff`,
  `Digraph.hasSpanningInTree_iff_exists_isStrictRootedInTree`,
  `Digraph.hasSpanningInTree_iff_exists_forall_reflTransGen`,
  `Digraph.hasSpanningInTree_iff_isQuasiStronglyConnected_reverse`,
  `Digraph.hasSpanningInTree_iff_exists_le_reverse_isRootedTree`
- `Matrix.IsStronglyConnected.hasSpanningInTree_supportDigraph`,
  `Matrix.outLaplacian_mulVec_ne_one`, `Matrix.one_notMem_range_mulVecLin_outLaplacian`,
  `Matrix.eq_zero_or_re_pos_of_outLaplacian_eigenvector`,
  `Matrix.eq_zero_or_re_pos_of_aeval_charpoly_outLaplacian_eq_zero`,
  `Matrix.isHurwitzStable_neg_iff`
- `Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq_of_hasSpanningInTree`,
  `Matrix.eq_const_of_outLaplacian_mulVec_eq_zero_of_hasSpanningInTree`,
  `Matrix.finrank_ker_mulVecLin_outLaplacian_eq_one_of_hasSpanningInTree`,
  `Matrix.existsUnique_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree`,
  `Matrix.nonneg_of_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree`,
  `Matrix.exists_outLaplacian_hMatrix_fin`
- `Matrix.inStarWeight3`, `Matrix.inStarWeight3_properties`,
  `Matrix.zero_fin_two_not_hasSpanningInTree_and_not_isHurwitzStable`

## References

* Zhiyong Chen, *Synchronization of Frequency Modulated Multi-Agent Systems*, arXiv:2108.06719
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Polynomial Relation
open scoped Matrix

/-! ### Spanning In-Trees and Rooted Reachability Equivalences -/

namespace Digraph

section SpanningInTree

variable {V : Type*}

private lemma exists_cons_comp_of_length_pos {Q : V → V → Type*} {x z : V}
    (q : TauCeti.ArrowWalk Q x z) (hq : 0 < q.length) :
    ∃ (y : V) (e : Q x y) (r : TauCeti.ArrowWalk Q y z),
      q = ((TauCeti.ArrowWalk.nil x).cons e).comp r ∧ r.length + 1 = q.length := by
  have hsplit : ∀ {u w : V} (p : TauCeti.ArrowWalk Q u w),
      0 < p.length → ∃ (y : V) (e : Q u y) (r : TauCeti.ArrowWalk Q y w),
        p = ((TauCeti.ArrowWalk.nil u).cons e).comp r ∧ r.length + 1 = p.length := by
    intro u w p hp
    induction p with
    | nil => exact absurd hp (Nat.lt_irrefl 0)
    | @cons v z' p' a ih =>
      rcases Nat.eq_zero_or_pos (TauCeti.ArrowWalk.length p') with h0 | hpos
      · have huv : u = v := @Quiver.Path.eq_of_length_zero V ⟨Q⟩ u v p' h0
        subst huv
        cases p' with
        | nil => exact ⟨z', a, TauCeti.ArrowWalk.nil z', rfl, rfl⟩
        | cons _ _ => exact absurd h0 (Nat.succ_ne_zero _)
      · obtain ⟨y, e, r, hp', hlen⟩ := ih hpos
        refine ⟨y, e, r.cons a, ?_, congrArg (· + 1) hlen⟩
        conv_lhs => rw [hp']
        exact (@Quiver.Path.comp_cons V ⟨Q⟩ u y v z'
          ((TauCeti.ArrowWalk.nil u).cons e) r a).symm
  exact hsplit q hq

private lemma exists_strictRootedInTree_le_of_forall_reflTransGen {D : Digraph V} {r : V}
    (hr : ∀ v : V, ReflTransGen D.Adj v r) :
    ∃ T : Digraph V, T ≤ D ∧ T.IsStrictRootedInTree r := by
  classical
  let S : V → Set ℕ := fun v ↦ {k : ℕ | ∃ p : TauCeti.ArrowWalk D.AdjHom v r, p.length = k}
  let rank : V → ℕ := fun v ↦ sInf (S v)
  have hS_ne : ∀ v : V, (S v).Nonempty := fun v ↦ by
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hr v)
    exact ⟨p.length, p, rfl⟩
  have hstep : ∀ u : V, u ≠ r → ∃ w : V, D.Adj u w ∧ rank w < rank u := fun u hu ↦ by
    obtain ⟨p, hp_len⟩ := Nat.sInf_mem (hS_ne u)
    have hp_pos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦
      hu (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u r p h0)
    obtain ⟨w, e, q, -, hq_len⟩ := exists_cons_comp_of_length_pos p hp_pos
    have hrank_le : rank w ≤ q.length := Nat.sInf_le ⟨q, rfl⟩
    have hlen_eq : q.length + 1 = rank u := hq_len.trans hp_len
    exact ⟨w, e.down, by omega⟩
  let parent : V → V := fun u ↦ if hu : u ≠ r then Classical.choose (hstep u hu) else r
  have hparent : ∀ u : V, u ≠ r → D.Adj u (parent u) ∧ rank (parent u) < rank u := fun u hu ↦ by
    dsimp only [parent]; split_ifs; exact Classical.choose_spec (hstep u hu)
  let T : Digraph V := ⟨fun u v ↦ u ≠ r ∧ parent u = v⟩
  exact ⟨T, fun u v ⟨hu, hpar⟩ ↦ hpar ▸ (hparent u hu).1,
    isStrictRootedInTree_of_parentMap T r parent rank (fun _ _ ↦ .rfl)
      fun u hu ↦ (hparent u hu).2⟩

/-- A digraph `D` admits a **spanning in-tree** if some spanning subdigraph `T ≤ D` is an in-tree
(`Digraph.IsInTree`). -/
def HasSpanningInTree (D : Digraph V) : Prop :=
  ∃ T : Digraph V, T ≤ D ∧ T.IsInTree

/-- Definitional unfolding of `Digraph.HasSpanningInTree`. -/
theorem hasSpanningInTree_def (D : Digraph V) :
    D.HasSpanningInTree = (∃ T : Digraph V, T ≤ D ∧ T.IsInTree) := by rfl

/-- Characterization of `Digraph.HasSpanningInTree`. -/
theorem hasSpanningInTree_iff {D : Digraph V} :
    D.HasSpanningInTree ↔ ∃ T : Digraph V, T ≤ D ∧ T.IsInTree := by rfl

/-- Every in-tree admits itself as a spanning in-tree. -/
theorem IsInTree.hasSpanningInTree {D : Digraph V} (h : D.IsInTree) :
    D.HasSpanningInTree :=
  ⟨D, le_rfl, h⟩

/-- Every rooted in-tree admits a spanning in-tree. -/
theorem IsRootedInTree.hasSpanningInTree {D : Digraph V} {r : V} (h : D.IsRootedInTree r) :
    D.HasSpanningInTree :=
  h.isInTree.hasSpanningInTree

/-- Every strict rooted in-tree admits a spanning in-tree. -/
theorem IsStrictRootedInTree.hasSpanningInTree {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : D.HasSpanningInTree :=
  h.isInTree.hasSpanningInTree

/-- Having a spanning in-tree is upward closed under spanning subdigraph inclusion. -/
theorem HasSpanningInTree.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₁.HasSpanningInTree) : D₂.HasSpanningInTree :=
  let ⟨T, hTD₁, hT⟩ := h
  ⟨T, hTD₁.trans hle, hT⟩

/-- On an empty vertex type, no digraph admits a spanning in-tree. -/
theorem not_hasSpanningInTree_of_isEmpty [IsEmpty V] (D : Digraph V) :
    ¬ D.HasSpanningInTree := by
  rintro ⟨T, -, hT⟩
  exact not_isInTree_of_isEmpty T hT

/-- On a vertex type with at least two vertices, the empty digraph `⊥` admits no spanning
in-tree. -/
theorem not_hasSpanningInTree_bot_of_nontrivial [Nontrivial V] :
    ¬ (⊥ : Digraph V).HasSpanningInTree := by
  rintro ⟨T, hTbot, hT⟩
  rw [le_bot_iff.mp hTbot] at hT
  exact not_isInTree_bot_of_nontrivial hT

/-- **Spanning in-tree vs. rooted reachability**: on any vertex type `V`, `D` admits a spanning
in-tree if and only if there exists a root vertex `r : V` reachable from every vertex `v : V`
along directed walks in `D`. -/
theorem hasSpanningInTree_iff_exists_forall_reflTransGen {D : Digraph V} :
    D.HasSpanningInTree ↔ ∃ r : V, ∀ v : V, ReflTransGen D.Adj v r := by
  constructor
  · rintro ⟨T, hTD, -, r, hr⟩
    refine ⟨r, fun v ↦ ?_⟩
    rcases eq_or_ne v r with rfl | hne
    · exact .refl
    · obtain ⟨⟨p, -⟩, -, -⟩ := hr.2 v hne
      exact ReflTransGen.mono hTD _ _ (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)
  · rintro ⟨r, hr⟩
    obtain ⟨T, hTD, hT⟩ := exists_strictRootedInTree_le_of_forall_reflTransGen hr
    exact ⟨T, hTD, hT.isInTree⟩

/-- Every spanning in-tree can be refined to a spanning strict rooted in-tree
(`IsStrictRootedInTree`) on any vertex type `V`. -/
theorem hasSpanningInTree_iff_exists_isStrictRootedInTree {D : Digraph V} :
    D.HasSpanningInTree ↔ ∃ (T : Digraph V) (r : V), T ≤ D ∧ T.IsStrictRootedInTree r := by
  rw [hasSpanningInTree_iff_exists_forall_reflTransGen]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨T, r, hTD, hT⟩ ↦ ?_⟩
  · obtain ⟨T, hTD, hT⟩ := exists_strictRootedInTree_le_of_forall_reflTransGen hr
    exact ⟨T, r, hTD, hT⟩
  · exact hasSpanningInTree_iff_exists_forall_reflTransGen.mp ⟨T, hTD, hT.isInTree⟩

/-- **Spanning in-tree vs. converse quasi-strong connectivity**: `D` admits a spanning in-tree if
and only if `D.reverse` is quasi-strongly connected (`Digraph.IsQuasiStronglyConnected`). -/
theorem hasSpanningInTree_iff_isQuasiStronglyConnected_reverse {D : Digraph V} :
    D.HasSpanningInTree ↔ D.reverse.IsQuasiStronglyConnected := by
  rw [hasSpanningInTree_iff_exists_forall_reflTransGen, isQuasiStronglyConnected_iff]
  exact exists_congr fun r ↦ forall_congr' fun v ↦ reflTransGen_reverse_iff.symm

/-- **Spanning in-tree vs. converse spanning rooted tree**: on any finite vertex type `V`, `D`
admits a spanning in-tree if and only if `D.reverse` contains a spanning `Digraph.IsRootedTree`
(out-arborescence). -/
theorem hasSpanningInTree_iff_exists_le_reverse_isRootedTree [Finite V] {D : Digraph V} :
    D.HasSpanningInTree ↔ ∃ T : Digraph V, T ≤ D.reverse ∧ T.IsRootedTree := by
  constructor
  · intro h
    obtain ⟨T, r, hTD, hT⟩ := hasSpanningInTree_iff_exists_isStrictRootedInTree.mp h
    exact ⟨T.reverse, reverse_mono hTD, hT.isRootedTree_reverse⟩
  · rintro ⟨T, hTD, hT⟩
    have : Nonempty V := hT.isOrientedTree.connected_toSimpleGraphInclusive.nonempty
    obtain ⟨r, ⟨-, hreach⟩, -⟩ := hT.existsUnique_root
    refine hasSpanningInTree_iff_exists_forall_reflTransGen.mpr ⟨r, fun v ↦ ?_⟩
    exact reflTransGen_reverse_iff.mp (ReflTransGen.mono hTD _ _ (hreach v))

end SpanningInTree

end Digraph

/-! ### Image and Eigenvalues of `Matrix.outLaplacian` for Nonnegative Weights -/

namespace Matrix

/-- Every strongly connected weight matrix on a nonempty vertex type has a spanning in-tree in its
support digraph. -/
theorem IsStronglyConnected.hasSpanningInTree_supportDigraph {V R : Type*} [Zero R] [LT R]
    [Nonempty V] {A : Matrix V V R} (hA : A.IsStronglyConnected) :
    A.supportDigraph.HasSpanningInTree := by
  obtain ⟨r⟩ := ‹Nonempty V›
  exact Digraph.hasSpanningInTree_iff_exists_forall_reflTransGen.mpr ⟨r, fun v ↦ hA v r⟩

section SpectrumAndImage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any nonnegative weight matrix `A : Matrix V V ℝ` on a nonempty finite vertex set, the
all-ones vector `fun _ ↦ 1` is never of the form `A.outLaplacian *ᵥ y`. -/
theorem outLaplacian_mulVec_ne_one [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    (y : V → ℝ) : A.outLaplacian *ᵥ y ≠ fun _ ↦ (1 : ℝ) := by
  intro heq
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  have hle : (A.outLaplacian *ᵥ y) i₀ ≤ 0 := by
    rw [outLaplacian_mulVec_apply]
    refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hA i₀ j) ?_
    linarith [hi₀ j (Finset.mem_univ j)]
  have h1 : (A.outLaplacian *ᵥ y) i₀ = 1 := congrFun heq i₀
  linarith

/-- For any nonnegative weight matrix `A : Matrix V V ℝ` on a nonempty finite vertex set, the
all-ones vector does not belong to `LinearMap.range A.outLaplacian.mulVecLin`. -/
theorem one_notMem_range_mulVecLin_outLaplacian [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) :
    (fun _ : V ↦ (1 : ℝ)) ∉ LinearMap.range A.outLaplacian.mulVecLin := by
  rintro ⟨y, hy⟩
  exact outLaplacian_mulVec_ne_one hA y hy

private lemma exists_stochastic_shift_outLaplacian {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) :
    ∃ (c : ℝ) (P : Matrix V V ℝ), 0 < c ∧ P = 1 - c⁻¹ • A.outLaplacian ∧
      (∀ i j : V, 0 ≤ P i j) ∧ ∀ i : V, ∑ j : V, P i j = 1 := by
  let c : ℝ := (∑ i : V, A.outWeight i) + 1
  have hc_pos : 0 < c :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ outWeight_nonneg hA i) one_pos
  refine ⟨c, 1 - c⁻¹ • A.outLaplacian, hc_pos, rfl, fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hwi : A.outWeight i ≤ ∑ k : V, A.outWeight k :=
        Finset.single_le_sum (fun k _ ↦ outWeight_nonneg hA k) (Finset.mem_univ i)
      have hmul : c⁻¹ * (A.outWeight i - A i i) ≤ 1 := by
        rw [inv_mul_le_iff₀ hc_pos, mul_one]; linarith [hA i i]
      simpa [outLaplacian_diag] using sub_nonneg.mpr hmul
    · simpa [hij, outLaplacian_apply_of_ne A hij] using
        mul_nonneg (inv_nonneg.mpr hc_pos.le) (hA i j)
  · have h1 : ((1 - c⁻¹ • A.outLaplacian) *ᵥ (fun _ : V ↦ (1 : ℝ))) i = 1 := by
      simp [sub_mulVec, smul_mulVec, outLaplacian_mulVec_const]
    simpa [mulVec, dotProduct] using h1

/-- **Positive real part of nonzero out-Laplacian eigenvalues (eigenvector form)**: for a
nonnegative weight matrix `A : Matrix V V ℝ`, every complex eigenpair `(z, v)` of `A.outLaplacian`
with `v ≠ 0` satisfies `z = 0 ∨ 0 < z.re`. -/
theorem eq_zero_or_re_pos_of_outLaplacian_eigenvector {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {z : ℂ} {v : V → ℂ} (hv : v ≠ 0)
    (heig : (A.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z = 0 ∨ 0 < z.re := by
  rw [or_iff_not_imp_right, not_lt]
  intro hz_re
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv
  obtain ⟨c, P, hc_pos, hP_def, hP_nonneg, hP_row⟩ := exists_stochastic_shift_outLaplacian hA
  let w : ℂ := 1 - c⁻¹ • z
  have hPv : ∀ i : V, ∑ j : V, (P i j : ℂ) * v j = w * v i := fun i ↦ by
    have hi : ∑ j : V, (A.outLaplacian i j : ℂ) * v j = z * v i := by
      simpa [mulVec, dotProduct] using congrFun heig i
    have hexp : ∀ j : V, (P i j : ℂ) * v j =
        (if i = j then v j else 0) - ((c⁻¹ : ℝ) : ℂ) * ((A.outLaplacian i j : ℂ) * v j) :=
      fun j ↦ by
        rw [hP_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_mul]
        split_ifs <;> · simp only [Complex.ofReal_one, Complex.ofReal_zero]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hi]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, w, Complex.real_smul]
    ring
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) ⟨i₁, Finset.mem_univ i₁⟩
  let M : ℝ := ‖v i₀‖
  have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hi₀ i₁ (Finset.mem_univ i₁))
  have hw_mul_le : ‖w‖ * M ≤ M := by
    calc
      ‖w‖ * M = ‖w * v i₀‖ := (norm_mul w (v i₀)).symm
      _ = ‖∑ j : V, (P i₀ j : ℂ) * v j‖ := by rw [hPv i₀]
      _ ≤ ∑ j : V, ‖(P i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : V, P i₀ j * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_nonneg i₀ j)]
      _ ≤ ∑ j : V, P i₀ j * M :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hP_nonneg i₀ j)
      _ = M := by rw [← Finset.sum_mul, hP_row i₀, one_mul]
  have hw_le : ‖w‖ ≤ 1 := le_of_mul_le_mul_right (hw_mul_le.trans_eq (one_mul M).symm) hM_pos
  have hnsq : Complex.normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  have hw_re : w.re = 1 - c⁻¹ * z.re := by simp [w]
  have hw_im : w.im = -(c⁻¹ * z.im) := by simp [w]
  rw [Complex.normSq_apply, hw_re, hw_im] at hnsq
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
  have hz_re_eq : c⁻¹ * z.re = 0 := by
    nlinarith [sq_nonneg (c⁻¹ * z.re), sq_nonneg (c⁻¹ * z.im),
      mul_nonpos_of_nonneg_of_nonpos hcinv_pos.le hz_re]
  have hz_im_eq : c⁻¹ * z.im = 0 := by
    have hsq : (c⁻¹ * z.im) ^ 2 ≤ 0 := by
      nlinarith [hz_re_eq, sq_nonneg (c⁻¹ * z.im)]
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact Complex.ext ((mul_eq_zero.mp hz_re_eq).resolve_left hcinv_pos.ne')
    ((mul_eq_zero.mp hz_im_eq).resolve_left hcinv_pos.ne')

/-- **Positive real part of nonzero out-Laplacian eigenvalues (characteristic polynomial form)**:
for a nonnegative weight matrix `A : Matrix V V ℝ`, every complex root `z` of
`A.outLaplacian.charpoly` satisfies `z = 0 ∨ 0 < z.re`. -/
theorem eq_zero_or_re_pos_of_aeval_charpoly_outLaplacian_eq_zero {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {z : ℂ} (hz : aeval z A.outLaplacian.charpoly = 0) :
    z = 0 ∨ 0 < z.re := by
  have haeval : aeval z A.outLaplacian.charpoly =
      (A.outLaplacian.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hmv⟩ := hz
  have heig : (A.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    ext i
    have hi := congrFun hmv i
    simpa [sub_mulVec, scalar_apply, sub_eq_zero, eq_comm] using hi
  exact eq_zero_or_re_pos_of_outLaplacian_eigenvector hA hv heig

/-- For any real square matrix `M`, `-M` is Hurwitz stable if and only if every complex root of
`M.charpoly` has strictly positive real part. -/
theorem isHurwitzStable_neg_iff (M : Matrix V V ℝ) :
    (-M).IsHurwitzStable ↔ ∀ z : ℂ, aeval z M.charpoly = 0 → 0 < z.re := by
  rw [isHurwitzStable_iff]
  have hroot : ∀ w : ℂ, aeval w (-M).charpoly = 0 ↔ aeval (-w) M.charpoly = 0 := fun w ↦ by
    rw [Matrix.charpoly_neg, map_mul, map_pow, map_neg, map_one, aeval_comp, aeval_neg, aeval_X,
      mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  refine ⟨fun h z hz ↦ ?_, fun h w hw ↦ ?_⟩
  · simpa using h (-z) ((hroot (-z)).mpr (by simpa using hz))
  · simpa using h (-w) ((hroot w).mp hw)

end SpectrumAndImage

/-! ### Kernel, Normalized Left Zero-Eigenvector, and H-Matrix Decomposition -/

section SpanningTreeKernelAndHMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_of_isMax_of_reflTransGen {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    {y : V → ℝ} (hy : A.outLaplacian *ᵥ y = 0) {u v : V} (hu : ∀ k : V, y k ≤ y u)
    (huv : ReflTransGen A.supportDigraph.Adj u v) : y v = y u := by
  induction huv with
  | refl => rfl
  | @tail x w _ hxw ih =>
    have hmax_x : ∀ k : V, 0 ≤ y x - y k := fun k ↦ sub_nonneg.mpr ((hu k).trans_eq ih.symm)
    have hsum0 : ∑ k : V, A x k * (y x - y k) = 0 := by
      simpa only [outLaplacian_mulVec_apply, Pi.zero_apply] using congrFun hy x
    have hterm0 : A x w * (y x - y w) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hA x k) (hmax_x k)).mp hsum0 w
        (Finset.mem_univ w)
    have hsub0 : y x - y w = 0 := (mul_eq_zero.mp hterm0).resolve_left hxw.ne'
    linarith

/-- **Right-kernel characterization under a spanning in-tree**: for a nonnegative weight matrix
`A : Matrix V V ℝ` whose support digraph admits a spanning in-tree, `A.outLaplacian *ᵥ x = 0`
holds if and only if `x` is constant on `V`. -/
theorem outLaplacian_mulVec_eq_zero_iff_forall_eq_of_hasSpanningInTree {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) {x : V → ℝ} :
    A.outLaplacian *ᵥ x = 0 ↔ ∀ i j : V, x i = x j := by
  refine ⟨fun hx ↦ ?_, outLaplacian_mulVec_eq_zero_of_const A⟩
  obtain ⟨r, hr⟩ := Digraph.hasSpanningInTree_iff_exists_forall_reflTransGen.mp htree
  have hne : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
  obtain ⟨u_max, -, hu_max⟩ := Finset.exists_max_image Finset.univ x hne
  have hmax_r : x r = x u_max :=
    eq_of_isMax_of_reflTransGen hA hx (fun k ↦ hu_max k (Finset.mem_univ k)) (hr u_max)
  obtain ⟨u_min, -, hu_min⟩ := Finset.exists_max_image Finset.univ (-x) hne
  have hnx : A.outLaplacian *ᵥ (-x) = 0 := by rw [mulVec_neg, hx, neg_zero]
  have hmin_r : (-x) r = (-x) u_min :=
    eq_of_isMax_of_reflTransGen hA hnx (fun k ↦ hu_min k (Finset.mem_univ k)) (hr u_min)
  have hall_eq_r : ∀ i : V, x i = x r := fun i ↦ by
    have hle : x i ≤ x r := (hu_max i (Finset.mem_univ i)).trans_eq hmax_r.symm
    have hge : (-x) i ≤ (-x) r := (hu_min i (Finset.mem_univ i)).trans_eq hmin_r.symm
    simp only [Pi.neg_apply] at hge
    linarith
  exact fun i j ↦ (hall_eq_r i).trans (hall_eq_r j).symm

/-- Constant-vector form of `outLaplacian_mulVec_eq_zero_iff_forall_eq_of_hasSpanningInTree`. -/
theorem eq_const_of_outLaplacian_mulVec_eq_zero_of_hasSpanningInTree {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) {x : V → ℝ}
    (hx : A.outLaplacian *ᵥ x = 0) : ∃ c : ℝ, x = fun _ ↦ c := by
  obtain ⟨r, -⟩ := Digraph.hasSpanningInTree_iff_exists_forall_reflTransGen.mp htree
  have hall := (outLaplacian_mulVec_eq_zero_iff_forall_eq_of_hasSpanningInTree hA htree).mp hx
  exact ⟨x r, funext fun i ↦ hall i r⟩

private lemma ker_mulVecLin_outLaplacian_eq_span_one_of_hasSpanningInTree {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) :
    LinearMap.ker A.outLaplacian.mulVecLin = ℝ ∙ (fun _ : V ↦ (1 : ℝ)) := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := eq_const_of_outLaplacian_mulVec_eq_zero_of_hasSpanningInTree hA htree hx
    exact ⟨c, by ext i; simp [hc]⟩
  · rintro ⟨c, rfl⟩
    have hconst : c • (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ c := by ext; simp
    rw [hconst, outLaplacian_mulVec_const]

/-- If `A` is a nonnegative weight matrix whose support digraph admits a spanning in-tree, then
`LinearMap.ker A.outLaplacian.mulVecLin` has dimension `1`. -/
theorem finrank_ker_mulVecLin_outLaplacian_eq_one_of_hasSpanningInTree {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) :
    Module.finrank ℝ (LinearMap.ker A.outLaplacian.mulVecLin) = 1 := by
  obtain ⟨r₀, -⟩ := Digraph.hasSpanningInTree_iff_exists_forall_reflTransGen.mp htree
  rw [ker_mulVecLin_outLaplacian_eq_span_one_of_hasSpanningInTree hA htree]
  exact finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 r₀)

private lemma finrank_ker_mulVecLin_transpose_outLaplacian_eq_one {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) :
    Module.finrank ℝ (LinearMap.ker A.outLaplacianᵀ.mulVecLin) = 1 := by
  have h1 := A.outLaplacian.mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.outLaplacianᵀ.mulVecLin.finrank_range_add_finrank_ker
  have hrk : A.outLaplacianᵀ.rank = A.outLaplacian.rank := A.outLaplacian.rank_transpose
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at hrk
  have hker := finrank_ker_mulVecLin_outLaplacian_eq_one_of_hasSpanningInTree hA htree
  omega

/-- **Existence and uniqueness of the normalized left zero-eigenvector**: for a nonnegative weight
matrix `A : Matrix V V ℝ` whose support digraph admits a spanning in-tree, there exists a unique
vector `r : V → ℝ` satisfying `r ᵥ* A.outLaplacian = 0` and `r ⬝ᵥ (fun _ ↦ 1) = 1`. -/
theorem existsUnique_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) :
    ∃! r : V → ℝ, r ᵥ* A.outLaplacian = 0 ∧ r ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
  obtain ⟨v₀, -⟩ := Digraph.hasSpanningInTree_iff_exists_forall_reflTransGen.mp htree
  have : Nonempty V := ⟨v₀⟩
  let L := A.outLaplacian
  have hdim_T : Module.finrank ℝ (LinearMap.ker Lᵀ.mulVecLin) = 1 :=
    finrank_ker_mulVecLin_transpose_outLaplacian_eq_one hA htree
  let b₀ : Module.Basis (Fin 1) ℝ (LinearMap.ker Lᵀ.mulVecLin) :=
    Module.finBasisOfFinrankEq ℝ (LinearMap.ker Lᵀ.mulVecLin) hdim_T
  let r₀ : V → ℝ := b₀ 0
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)
  have hr₀_vecMul : r₀ ᵥ* L = 0 := by
    have hmem : Lᵀ *ᵥ r₀ = 0 := (b₀ 0).property
    rwa [← vecMul_transpose, transpose_transpose] at hmem
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ r₀ ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add r₀ x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hφ_ne : φ ≠ 0 := by
    intro hφ0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hr₀_ne
    have hself : r₀ ⬝ᵥ r₀ = 0 := LinearMap.congr_fun hφ0 r₀
    have hpos : 0 < r₀ ⬝ᵥ r₀ := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (r₀ j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    linarith
  have hrange_le : LinearMap.range L.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨y, rfl⟩
    change r₀ ⬝ᵥ (L *ᵥ y) = 0
    rw [dotProduct_mulVec, hr₀_vecMul, zero_dotProduct]
  have hdim_eq :
      Module.finrank ℝ (LinearMap.range L.mulVecLin) = Module.finrank ℝ (LinearMap.ker φ) := by
    dsimp only [L]
    have h1 := A.outLaplacian.mulVecLin.finrank_range_add_finrank_ker
    have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne
    have hker := finrank_ker_mulVecLin_outLaplacian_eq_one_of_hasSpanningInTree hA htree
    omega
  have hrange_eq : LinearMap.range L.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hdim_eq
  have hr₀_one_ne : r₀ ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have hmem : (fun _ : V ↦ (1 : ℝ)) ∈ LinearMap.ker φ := h0
    rw [← hrange_eq] at hmem
    exact one_notMem_range_mulVecLin_outLaplacian hA hmem
  let r : V → ℝ := (r₀ ⬝ᵥ (fun _ : V ↦ (1 : ℝ)))⁻¹ • r₀
  have hr_vecMul : r ᵥ* L = 0 := by simp [r, smul_vecMul, hr₀_vecMul]
  have hr_one : r ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) = 1 := by
    simp [r, smul_dotProduct, inv_mul_cancel₀ hr₀_one_ne]
  refine ⟨r, ⟨hr_vecMul, hr_one⟩, fun r' ⟨hr'_vecMul, hr'_one⟩ ↦ ?_⟩
  have hr'_ker : Lᵀ *ᵥ r' = 0 := by rwa [← vecMul_transpose, transpose_transpose]
  have hrepr : (⟨r', hr'_ker⟩ : LinearMap.ker Lᵀ.mulVecLin) =
      (b₀.repr ⟨r', hr'_ker⟩ 0) • b₀ 0 := by
    simpa [Fin.sum_univ_one] using (b₀.sum_repr ⟨r', hr'_ker⟩).symm
  set α : ℝ := b₀.repr ⟨r', hr'_ker⟩ 0
  have hr'_eq : r' = α • r₀ := congrArg Subtype.val hrepr
  have hα : α * (r₀ ⬝ᵥ (fun _ : V ↦ (1 : ℝ))) = 1 := by
    simpa [hr'_eq, smul_dotProduct] using hr'_one
  have hα_eq : α = (r₀ ⬝ᵥ (fun _ : V ↦ (1 : ℝ)))⁻¹ := eq_inv_of_mul_eq_one_left hα
  rw [hr'_eq, hα_eq]

/-- Any left zero-eigenvector `r` of `A.outLaplacian` with nonnegative sum `0 ≤ r ⬝ᵥ 1` under a
spanning in-tree is entrywise nonnegative (`∀ i, 0 ≤ r i`). -/
theorem nonneg_of_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) {r : V → ℝ}
    (hr : r ᵥ* A.outLaplacian = 0) (hsum : 0 ≤ r ⬝ᵥ (fun _ ↦ (1 : ℝ))) (i : V) :
    0 ≤ r i := by
  obtain ⟨r₁, ⟨hr₁_vecMul, hr₁_one⟩, hr₁_uniq⟩ :=
    existsUnique_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree hA htree
  have hspan : ∀ w : V → ℝ, w ᵥ* A.outLaplacian = 0 → w = (w ⬝ᵥ (fun _ ↦ (1 : ℝ))) • r₁ := by
    intro w hw
    let d : V → ℝ := w - (w ⬝ᵥ (fun _ ↦ (1 : ℝ))) • r₁ + r₁
    have hd_vecMul : d ᵥ* A.outLaplacian = 0 := by
      simp [d, add_vecMul, sub_vecMul, smul_vecMul, hw, hr₁_vecMul]
    have hd_one : d ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
      simp [d, add_dotProduct, sub_dotProduct, smul_dotProduct, hr₁_one]
    have hd_eq : d = r₁ := hr₁_uniq d ⟨hd_vecMul, hd_one⟩
    have hsub0 : w - (w ⬝ᵥ (fun _ ↦ (1 : ℝ))) • r₁ = 0 := by
      simpa [d] using congrArg (· - r₁) hd_eq
    exact sub_eq_zero.mp hsub0
  obtain ⟨c, P, hc_pos, hP_def, hP_nonneg, hP_row⟩ := exists_stochastic_shift_outLaplacian hA
  have hr₁P : r₁ ᵥ* P = r₁ := by simp [hP_def, vecMul_sub, vecMul_smul, hr₁_vecMul]
  let a : V → ℝ := fun u ↦ |r₁ u|
  have ha_le : ∀ v : V, a v ≤ (a ᵥ* P) v := fun v ↦ by
    have hv := congrFun hr₁P v
    calc
      a v = |r₁ v| := rfl
      _ = |∑ u : V, r₁ u * P u v| := by simpa [vecMul, dotProduct] using congrArg abs hv.symm
      _ ≤ ∑ u : V, |r₁ u * P u v| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : V, a u * P u v := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP_nonneg u v)]
      _ = (a ᵥ* P) v := rfl
  have hsum_aP : ∑ v : V, (a ᵥ* P) v = ∑ u : V, a u := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, hP_row u, mul_one]
  have haP_eq : a ᵥ* P = a := by
    ext v
    have h0 : ∑ w : V, ((a ᵥ* P) w - a w) = 0 := by rw [Finset.sum_sub_distrib, hsum_aP, sub_self]
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sub_nonneg.mpr (ha_le w)).mp h0 v
      (Finset.mem_univ v)
    linarith
  have ha_vecMul : a ᵥ* A.outLaplacian = 0 := by
    have hsub : a - c⁻¹ • (a ᵥ* A.outLaplacian) = a := by
      simpa [hP_def, vecMul_sub, vecMul_smul] using haP_eq
    exact (smul_eq_zero.mp (sub_eq_self.mp hsub)).resolve_left (inv_ne_zero hc_pos.ne')
  have ha_span : a = (a ⬝ᵥ (fun _ ↦ (1 : ℝ))) • r₁ := hspan a ha_vecMul
  have ha_sum_pos : 1 ≤ a ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
    calc
      1 = r₁ ⬝ᵥ (fun _ ↦ (1 : ℝ)) := hr₁_one.symm
      _ = ∑ u : V, r₁ u := by simp [dotProduct]
      _ ≤ ∑ u : V, |r₁ u| := Finset.sum_le_sum fun u _ ↦ le_abs_self (r₁ u)
      _ = a ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by simp [dotProduct, a]
  have hr₁_nonneg : ∀ u : V, 0 ≤ r₁ u := fun u ↦ by
    have hu := congrFun ha_span u
    simp only [Pi.smul_apply, smul_eq_mul, a] at hu
    have hnn : 0 ≤ (a ⬝ᵥ (fun _ ↦ (1 : ℝ))) * r₁ u := hu ▸ abs_nonneg (r₁ u)
    exact nonneg_of_mul_nonneg_right hnn (by linarith)
  rw [hspan r hr]
  exact mul_nonneg hsum (hr₁_nonneg i)

private lemma eq_const_complex_of_outLaplacian_mulVec_eq_zero {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) {v : V → ℂ}
    (hv : (A.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v = 0) :
    ∃ c : ℂ, v = fun _ ↦ c := by
  have hre : A.outLaplacian *ᵥ (fun i ↦ (v i).re) = 0 := by
    ext i
    have hi := congrArg Complex.re (congrFun hv i)
    simpa [mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using hi
  have him : A.outLaplacian *ᵥ (fun i ↦ (v i).im) = 0 := by
    ext i
    have hi := congrArg Complex.im (congrFun hv i)
    simpa [mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using hi
  obtain ⟨cre, hcre⟩ := eq_const_of_outLaplacian_mulVec_eq_zero_of_hasSpanningInTree hA htree hre
  obtain ⟨cim, hcim⟩ := eq_const_of_outLaplacian_mulVec_eq_zero_of_hasSpanningInTree hA htree him
  refine ⟨⟨cre, cim⟩, funext fun i ↦ Complex.ext ?_ ?_⟩
  · exact congrFun hcre i
  · exact congrFun hcim i

end SpanningTreeKernelAndHMatrix

section HMatrixFin

/-- **Reduced H-matrix similarity block-diagonalization of `Matrix.outLaplacian`**: for `1 ≤ n`
and any nonnegative weight matrix `A : Matrix (Fin n) (Fin n) ℝ` whose support digraph admits a
spanning in-tree, there exist a normalized nonnegative left zero-eigenvector `r : Fin n → ℝ`, a
left reduction matrix `W : Matrix (Fin (n - 1)) (Fin n) ℝ`, and a right basis matrix
`U : Matrix (Fin n) (Fin (n - 1)) ℝ` such that setting `H := W * A.outLaplacian * U` satisfies:
1. `r ᵥ* A.outLaplacian = 0`, `r ⬝ᵥ (fun _ ↦ 1) = 1`, and `∀ i, 0 ≤ r i`;
2. `W *ᵥ (fun _ ↦ 1) = 0` and `r ᵥ* U = 0`;
3. `W * U = 1` and `Matrix.of (fun _ j ↦ r j) + U * W = 1`;
4. `A.outLaplacian * U * W = A.outLaplacian`, `W * A.outLaplacian = H * W`, and
   `A.outLaplacian * U = U * H`;
5. `(-H).IsHurwitzStable` (every complex eigenvalue of `H` has strictly positive real part). -/
theorem exists_outLaplacian_hMatrix_fin {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsNonnegWeightMatrix) (htree : A.supportDigraph.HasSpanningInTree) :
    ∃ (r : Fin n → ℝ) (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
      (U : Matrix (Fin n) (Fin (n - 1)) ℝ),
      let H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := W * A.outLaplacian * U
      r ᵥ* A.outLaplacian = 0 ∧
      r ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧
      (∀ i : Fin n, 0 ≤ r i) ∧
      W *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
      r ᵥ* U = 0 ∧
      W * U = 1 ∧
      Matrix.of (fun (_ : Fin n) j ↦ r j) + U * W = 1 ∧
      A.outLaplacian * U * W = A.outLaplacian ∧
      W * A.outLaplacian = H * W ∧
      A.outLaplacian * U = U * H ∧
      (-H).IsHurwitzStable := by
  let L := A.outLaplacian
  obtain ⟨r, ⟨hrL, hr1⟩, -⟩ :=
    existsUnique_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree hA htree
  have hr_nn : ∀ i : Fin n, 0 ≤ r i :=
    nonneg_of_vecMul_outLaplacian_eq_zero_of_hasSpanningInTree hA htree hrL (by linarith)
  let oneVec : Fin n → ℝ := fun _ ↦ 1
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ r ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add r x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hφ_ne : φ ≠ 0 := fun h0 ↦ one_ne_zero (hr1.symm.trans (LinearMap.congr_fun h0 oneVec))
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker φ
  have hdim_K : Module.finrank ℝ K = n - 1 := by
    dsimp only [K]
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne
    rw [Module.finrank_fin_fun] at hker
    omega
  let b : Module.Basis (Fin (n - 1)) ℝ K := Module.finBasisOfFinrankEq ℝ K hdim_K
  let πLin : (Fin n → ℝ) →ₗ[ℝ] K :=
    LinearMap.codRestrict K (LinearMap.id - φ.smulRight oneVec) fun x ↦ by
      change r ⬝ᵥ (x - (r ⬝ᵥ x) • oneVec) = 0
      simp [oneVec, dotProduct_sub, dotProduct_smul, hr1]
  let wLin : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) := b.equivFun.toLinearMap.comp πLin
  let U : Matrix (Fin n) (Fin (n - 1)) ℝ := Matrix.of fun i k ↦ (b k : Fin n → ℝ) i
  let W : Matrix (Fin (n - 1)) (Fin n) ℝ := Matrix.of fun k j ↦ wLin (Pi.single j 1) k
  have hW_mulVec : ∀ x : Fin n → ℝ, W *ᵥ x = b.equivFun (πLin x) := fun x ↦ by
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    calc
      W *ᵥ x = fun k ↦ ∑ j : Fin n, x j * wLin (Pi.single j 1) k := by
        ext k; simp [W, mulVec, dotProduct, mul_comm]
      _ = wLin (∑ j : Fin n, x j • Pi.single j (1 : ℝ)) := by
        ext k; simp [map_sum, Finset.sum_apply]
      _ = b.equivFun (πLin x) := by rw [← hx]; rfl
  have hU_mulVec : ∀ y : Fin (n - 1) → ℝ, U *ᵥ y = (b.equivFun.symm y : K) := fun y ↦ by
    ext i
    rw [mulVec, dotProduct, Module.Basis.equivFun_symm_apply]
    simp [U, Finset.sum_apply, mul_comm]
  have hW1 : W *ᵥ oneVec = 0 := by
    have hπ1 : πLin oneVec = 0 := Subtype.ext <| by
      ext i; simp [πLin, φ, oneVec, hr1]
    rw [hW_mulVec, hπ1, map_zero]
  have hrU : r ᵥ* U = 0 := by
    ext k
    change ∑ i : Fin n, r i * (b k : Fin n → ℝ) i = 0
    exact (b k).property
  have hWU : W * U = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro l
    rw [← mulVec_mulVec, hU_mulVec, hW_mulVec]
    set z : K := b.equivFun.symm (Pi.single l 1)
    have hπz : πLin (z : Fin n → ℝ) = z := Subtype.ext (by ext i; simp [πLin, φ])
    rw [hπz, b.equivFun.apply_symm_apply, one_mulVec]
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j ↦ r j
  have hRUW : R + U * W = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let x : Fin n → ℝ := Pi.single j 1
    have hRx : R *ᵥ x = (r ⬝ᵥ x) • oneVec := by
      ext i; simp [R, oneVec, mulVec, dotProduct]
    have hUWx : (U * W) *ᵥ x = x - (r ⬝ᵥ x) • oneVec := by
      rw [← mulVec_mulVec, hU_mulVec, hW_mulVec, b.equivFun.symm_apply_apply]
      rfl
    rw [add_mulVec, hRx, hUWx, add_sub_cancel, one_mulVec]
  have hUW_eq : U * W = 1 - R := eq_sub_of_add_eq' hRUW
  have hLR : L * R = 0 := by
    ext i j
    have hL1 : ∑ k : Fin n, L i k = 0 := by
      have h := congrFun (outLaplacian_mulVec_const A (1 : ℝ)) i
      simpa only [L, mulVec, dotProduct, mul_one, Pi.zero_apply] using h
    rw [Matrix.mul_apply]
    simp [R, ← Finset.sum_mul, hL1]
  have hRL : R * L = 0 := by
    ext i j
    have hrLj : ∑ k : Fin n, r k * L k j = 0 := congrFun hrL j
    rw [Matrix.mul_apply]
    simpa [R] using hrLj
  have hLUW : L * U * W = L := by
    rw [Matrix.mul_assoc, hUW_eq, Matrix.mul_sub, Matrix.mul_one, hLR, sub_zero]
  have hUWL : U * W * L = L := by
    rw [hUW_eq, Matrix.sub_mul, Matrix.one_mul, hRL, sub_zero]
  let H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := W * L * U
  have hWL : W * L = H * W := by
    dsimp only [H]
    calc
      W * L = W * (L * U * W) := by rw [hLUW]
      _ = W * L * U * W := by simp only [Matrix.mul_assoc]
  have hLU : L * U = U * H := by
    dsimp only [H]
    calc
      L * U = U * W * L * U := by rw [hUWL]
      _ = U * (W * L * U) := by simp only [Matrix.mul_assoc]
  have hHurwitz : (-H).IsHurwitzStable := by
    rw [isHurwitzStable_iff_forall_eigenvector]
    intro z u hu hMu
    let φC := algebraMap ℝ ℂ
    have hHu : (H.map φC) *ᵥ u = (-z) • u := by
      have hneg : ((-H).map φC) *ᵥ u = -((H.map φC) *ᵥ u) := by
        ext k; simp [mulVec, dotProduct]
      rw [hneg] at hMu
      simpa [neg_smul] using congrArg Neg.neg hMu
    let v : Fin n → ℂ := (U.map φC) *ᵥ u
    have hWv : (W.map φC) *ᵥ v = u := by
      have hmul : (W.map φC) * (U.map φC) = 1 := by
        rw [← Matrix.map_mul, hWU]
        ext k l; simp [Matrix.one_apply]
      rw [mulVec_mulVec, hmul, one_mulVec]
    have hv_ne : v ≠ 0 := fun hv0 ↦ hu (by simpa [hv0] using hWv.symm)
    have hLv : (L.map φC) *ᵥ v = (-z) • v := by
      have hLUmul : (L.map φC) * (U.map φC) = (U.map φC) * (H.map φC) := by
        rw [← Matrix.map_mul, ← Matrix.map_mul, hLU]
      rw [mulVec_mulVec, hLUmul, ← mulVec_mulVec, hHu, mulVec_smul]
    have hne_z : -z ≠ 0 := by
      intro hz0
      rw [hz0, zero_smul] at hLv
      obtain ⟨c, hc⟩ := eq_const_complex_of_outLaplacian_mulVec_eq_zero hA htree hLv
      have hWc0 : (W.map φC) *ᵥ (fun _ : Fin n ↦ c) = 0 := by
        ext k
        have hk0 : ∑ j : Fin n, W k j = 0 := by
          simpa [oneVec, mulVec, dotProduct] using congrFun hW1 k
        simp only [mulVec, dotProduct, map_apply, φC, Complex.coe_algebraMap, Pi.zero_apply,
          ← Finset.sum_mul, ← Complex.ofReal_sum, hk0, Complex.ofReal_zero, zero_mul]
      exact hu (by rw [← hWv, hc, hWc0])
    have hpos := (eq_zero_or_re_pos_of_outLaplacian_eigenvector hA hv_ne hLv).resolve_left hne_z
    linarith [show (-z).re = -z.re from Complex.neg_re z]
  exact ⟨r, W, U, hrL, hr1, hr_nn, hW1, hrU, hWU, hRUW, hLUW, hWL, hLU, hHurwitz⟩

end HMatrixFin

/-! ### Concrete Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Unit-weight directed in-star matrix on `Fin 3` with arcs `1 → 0` and `2 → 0`. -/
def inStarWeight3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i ≠ 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.inStarWeight3`. -/
theorem inStarWeight3_def :
    inStarWeight3 = Matrix.of fun i j : Fin 3 ↦ if i ≠ 0 ∧ j = 0 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.inStarWeight3`. -/
@[simp, grind =]
theorem inStarWeight3_apply (i j : Fin 3) :
    inStarWeight3 i j = if i ≠ 0 ∧ j = 0 then 1 else 0 := by rfl

/-- **Non-strongly-connected spanning-in-tree witness on `Fin 3`**: `inStarWeight3` is a
nonnegative weight matrix whose support digraph is `Digraph.inStar 2` and admits a spanning
in-tree, yet `inStarWeight3` is neither strongly connected nor weight-balanced, has unique
normalized left zero-eigenvector `![1, 0, 0]`, and admits a Hurwitz-stable reduced H-matrix
decomposition. -/
theorem inStarWeight3_properties :
    inStarWeight3.IsNonnegWeightMatrix ∧
    inStarWeight3.supportDigraph = Digraph.inStar 2 ∧
    inStarWeight3.supportDigraph.HasSpanningInTree ∧
    ¬ inStarWeight3.IsStronglyConnected ∧
    ¬ inStarWeight3.IsWeightBalanced ∧
    ![(1 : ℝ), 0, 0] ᵥ* inStarWeight3.outLaplacian = 0 ∧
    ∃ (W : Matrix (Fin 2) (Fin 3) ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ),
      W * U = 1 ∧ (-(W * inStarWeight3.outLaplacian * U)).IsHurwitzStable := by
  have hnn : inStarWeight3.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [inStarWeight3_apply]; split_ifs <;> norm_num
  have hsupp : inStarWeight3.supportDigraph = Digraph.inStar 2 := by
    ext i j
    simp only [supportDigraph_adj, inStarWeight3_apply, Digraph.inStar_adj]
    split_ifs with h <;> simp [h]
  have htree : inStarWeight3.supportDigraph.HasSpanningInTree := by
    rw [hsupp]
    exact Digraph.isStrictRootedInTree_inStar_two.hasSpanningInTree
  have hnsc : ¬ inStarWeight3.IsStronglyConnected := by
    intro hsc
    have h01 := hsc 0 1
    rw [hsupp] at h01
    cases h01 with
    | tail _ hadj => exact absurd hadj.2 (by decide)
  have hnbal : ¬ inStarWeight3.IsWeightBalanced := by
    intro hbal
    have h0 := hbal 0
    rw [outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three] at h0
    norm_num at h0
  have hleft : ![(1 : ℝ), 0, 0] ᵥ* inStarWeight3.outLaplacian = 0 := by
    ext j
    rw [vecMul, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> simp [outWeight_def]
  obtain ⟨_, W, U, -, -, -, -, -, hWU, -, -, -, -, hHurwitz⟩ :=
    exists_outLaplacian_hMatrix_fin (by decide : 1 ≤ 3) hnn htree
  exact ⟨hnn, hsupp, htree, hnsc, hnbal, hleft, W, U, hWU, hHurwitz⟩

/-- **Disconnected sharpness witness on `Fin 2`**: the zero nonnegative weight matrix on `Fin 2`
lacks a spanning in-tree, admits non-constant vectors in `ker outLaplacian`, and for every pair
`W : Matrix (Fin 1) (Fin 2) ℝ`, `U : Matrix (Fin 2) (Fin 1) ℝ`, the reduced matrix
`H := W * (0 : Matrix (Fin 2) (Fin 2) ℝ).outLaplacian * U` has `0` as a characteristic root and
`(-H)` fails to be Hurwitz stable. -/
theorem zero_fin_two_not_hasSpanningInTree_and_not_isHurwitzStable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    A.IsNonnegWeightMatrix ∧
    ¬ A.supportDigraph.HasSpanningInTree ∧
    (A.outLaplacian *ᵥ ![(1 : ℝ), 0] = 0 ∧ ![(1 : ℝ), 0] 0 ≠ ![(1 : ℝ), 0] 1) ∧
    ∀ (W : Matrix (Fin 1) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ),
      aeval (0 : ℂ) (W * A.outLaplacian * U).charpoly = 0 ∧
      ¬ (-(W * A.outLaplacian * U)).IsHurwitzStable := by
  dsimp only
  refine ⟨isNonnegWeightMatrix_zero, ?_, ?_, fun W U ↦ ?_⟩
  · rw [supportDigraph_zero]
    exact Digraph.not_hasSpanningInTree_bot_of_nontrivial
  · simp [outLaplacian_zero]
  · rw [outLaplacian_zero, Matrix.mul_zero, Matrix.zero_mul]
    have hroot : aeval (0 : ℂ) (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = 0 := by
      simp [Matrix.charpoly_zero]
    exact ⟨hroot, fun hH ↦
      (lt_irrefl (0 : ℝ)) (by simpa using isHurwitzStable_iff.mp hH 0 (by simp))⟩

end Witnesses

end Matrix
