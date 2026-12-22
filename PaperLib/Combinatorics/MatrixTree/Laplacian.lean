module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.SuccPred
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Weighted Grounded Laplacians, Kirchhoff's Matrix-Tree Theorem, and Single-Cofactor Identity

Over an arbitrary commutative ring `R`, this module develops `SimpleGraph.weightedLapMatrix`,
`SimpleGraph.groundedLapMatrix`, `SimpleGraph.coneWeight`, and `SimpleGraph.edgeFinsetClassical`,
proving via Cauchy–Binet (`TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular`) and integer
unimodularity:
1. Weighted & grounded Laplacians: entrywise API, symmetry, column/row sums,
   `eq_groundedLapMatrix_of_support`, `submatrix_weightedLapMatrix_coneGraph_some`.
2. Kirchhoff's Weighted Matrix-Tree Theorem (`det_groundedLapMatrix_eq_sum_spanningTree_cone`,
   `det_groundedLapMatrix_eq_sum_spanningTree`, `det_eq_sum_spanningTree_of_isSymm`) and the
   unpinned cofactor corollary `adjugate_weightedLapMatrix_eq_sum_spanningTree`.
3. Chaiken–Abdesselam Single-Cofactor Identity over `forestConnectedRootTrees G x y` / `G y x`.
4. Order-preserving deleted minor signs (`ordRank`, `eraseOrderEmb`) and concrete witnesses on
   `Fin 2` (`⊤`, `⊥`) and `Fin 3` ($P_3$, `⊤`) over `ℤ` and `ℝ`.

## Main declarations

- `edgeFinsetClassical` (`_def`, `mem_edgeFinsetClassical`, `coe_edgeFinsetClassical`,
  `edgeFinsetClassical_eq_edgeFinset`, `card_edgeFinsetClassical_spanningTree`)
- `coneWeight` (`_none_none`, `_none_some`, `_some_none`, `_some_some`, `_symm`)
- `weightedLapMatrix` (`_def`, `_apply_same`, `_apply_of_ne`, `_apply_of_adj`,
  `_apply_of_not_adj`, `isSymm_weightedLapMatrix`, `sum_col_weightedLapMatrix_eq_zero`,
  `sum_row_weightedLapMatrix_eq_zero`, `det_weightedLapMatrix_eq_zero`)
- `groundedLapMatrix` (`_def`, `_apply_same_eq`, `_apply_same`, `_apply_of_ne`,
  `isSymm_groundedLapMatrix`, `sum_col_groundedLapMatrix_eq`, `sum_row_groundedLapMatrix_eq`,
  `eq_groundedLapMatrix_of_support`, `submatrix_weightedLapMatrix_coneGraph_some`)
- `det_groundedLapMatrix_eq_sum_spanningTree_cone`, `det_groundedLapMatrix_eq_sum_spanningTree`,
  `det_eq_sum_spanningTree_of_isSymm`, `adjugate_weightedLapMatrix_eq_sum_spanningTree`
- `adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees` (`_swap`),
  `adjugate_eq_sum_forestConnectedRootTrees` (`_swap`)
- `ordRank` (`_def`, `_lt_card`, `_fin`, `_eq_orderIsoFin`), `eraseOrderEmb` (`_def`, `_ne`,
  `image_eraseOrderEmb`), `det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate`,
  `det_submatrix_eraseOrderEmb_symm` (`_swap`)
- `witness_laplacian_fin_two_int`, `witness_laplacian_fin_two_bot_int`,
  `witness_laplacian_fin_two_real`, `witness_laplacian_fin_three_path_int`,
  `witness_laplacian_fin_three_top_real`
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

namespace SimpleGraph

/-! ### Classical Edge Finset -/

section EdgeFinsetClassical
variable {V : Type*}

/-- Classical finite set of edges of a simple graph on a finite vertex type. -/
noncomputable def edgeFinsetClassical [Fintype V] (H : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite H.edgeSet).toFinset
/-- Definitional expansion of `SimpleGraph.edgeFinsetClassical`. -/
theorem edgeFinsetClassical_def [Fintype V] (H : SimpleGraph V) :
    H.edgeFinsetClassical = (Set.toFinite H.edgeSet).toFinset := rfl
@[simp, grind =] theorem mem_edgeFinsetClassical [Fintype V] (H : SimpleGraph V) (e : Sym2 V) :
    e ∈ H.edgeFinsetClassical ↔ e ∈ H.edgeSet := Set.Finite.mem_toFinset _
@[simp] theorem coe_edgeFinsetClassical [Fintype V] (H : SimpleGraph V) :
    (H.edgeFinsetClassical : Set (Sym2 V)) = H.edgeSet := Set.Finite.coe_toFinset _
/-- `edgeFinsetClassical` agrees with `edgeFinset` whenever `[Fintype H.edgeSet]` exists. -/
theorem edgeFinsetClassical_eq_edgeFinset [Fintype V] (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinsetClassical = H.edgeFinset := by ext e; simp
/-- Any spanning tree on a finite vertex type `V` satisfies `|E(T)| + 1 = |V|`. -/
theorem card_edgeFinsetClassical_spanningTree [Fintype V] {G : SimpleGraph V}
    (T : G.SpanningTree) : T.toSimpleGraph.edgeFinsetClassical.card + 1 = Fintype.card V := by
  classical rw [edgeFinsetClassical_eq_edgeFinset]; exact card_edgeFinset_spanningTree T
end EdgeFinsetClassical

/-! ### Cone Weights and Weighted / Grounded Laplacians -/

section LaplacianDefs
variable {V R : Type*}

/-- Lift edge weights `w : V → V → R` and grounding weights `d : V → R` to `Option V`:
`(none, none) ↦ 0`, `(none, some i) ↦ d i`, `(some i, none) ↦ d i`, `(some i, some j) ↦ w i j`. -/
def coneWeight [Zero R] (w : V → V → R) (d : V → R) : Option V → Option V → R
  | none, none => 0
  | none, some i => d i
  | some i, none => d i
  | some i, some j => w i j
@[simp, grind =] theorem coneWeight_none_none [Zero R] (w : V → V → R) (d : V → R) :
    coneWeight w d none none = 0 := rfl
@[simp, grind =] theorem coneWeight_none_some [Zero R] (w : V → V → R) (d : V → R) (i : V) :
    coneWeight w d none (some i) = d i := rfl
@[simp, grind =] theorem coneWeight_some_none [Zero R] (w : V → V → R) (d : V → R) (i : V) :
    coneWeight w d (some i) none = d i := rfl
@[simp, grind =] theorem coneWeight_some_some [Zero R] (w : V → V → R) (d : V → R) (i j : V) :
    coneWeight w d (some i) (some j) = w i j := rfl
/-- `coneWeight w d` is symmetric whenever `w` is symmetric. -/
theorem coneWeight_symm [Zero R] {w : V → V → R} (hw : ∀ i j, w i j = w j i) (d : V → R)
    (u v : Option V) : coneWeight w d u v = coneWeight w d v u := by
  cases u <;> cases v <;> simp [hw]

variable [Fintype V] [DecidableEq V] [AddCommGroup R]

/-- Weighted unpinned combinatorial Laplacian of `G : SimpleGraph V` with weights `w`. -/
noncomputable def weightedLapMatrix (G : SimpleGraph V) (w : V → V → R) : Matrix V V R := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then ∑ k : V, if G.Adj k i then w k i else 0
    else if G.Adj i j then -w i j else 0
/-- Definitional formula for `SimpleGraph.weightedLapMatrix`. -/
theorem weightedLapMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → R) :
    weightedLapMatrix G w = Matrix.of fun i j ↦
      if i = j then ∑ k : V, if G.Adj k i then w k i else 0
      else if G.Adj i j then -w i j else 0 := by
  ext i j; simp only [weightedLapMatrix, of_apply]; by_cases h : i = j
  · subst h; simp only [ite_true]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
  · simp only [h, ite_false]; split_ifs <;> rfl
@[simp, grind =] theorem weightedLapMatrix_apply_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → R) (i : V) :
    weightedLapMatrix G w i i = ∑ k : V, if G.Adj k i then w k i else 0 := by
  rw [weightedLapMatrix_def]; simp
/-- Off-diagonal entry of `weightedLapMatrix G w` with explicit decidable adjacency. -/
theorem weightedLapMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → R) {i j : V} (hij : i ≠ j) :
    weightedLapMatrix G w i j = if G.Adj i j then -w i j else 0 := by
  rw [weightedLapMatrix_def]; simp [hij]
/-- Entry of `weightedLapMatrix G w` at an adjacent pair `(i, j)`. -/
theorem weightedLapMatrix_apply_of_adj (G : SimpleGraph V) (w : V → V → R) {i j : V}
    (h : G.Adj i j) : weightedLapMatrix G w i j = -w i j := by
  classical rw [weightedLapMatrix_apply_of_ne G w h.ne]; simp [h]
/-- Entry of `weightedLapMatrix G w` at a non-adjacent distinct pair `(i, j)`. -/
theorem weightedLapMatrix_apply_of_not_adj (G : SimpleGraph V) (w : V → V → R) {i j : V}
    (hij : i ≠ j) (h : ¬G.Adj i j) : weightedLapMatrix G w i j = 0 := by
  classical rw [weightedLapMatrix_apply_of_ne G w hij]; simp [h]
/-- `weightedLapMatrix G w` is symmetric whenever `w` is symmetric. -/
theorem isSymm_weightedLapMatrix (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) : (weightedLapMatrix G w).IsSymm := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ext i j; rw [transpose_apply]; by_cases h : i = j
  · subst h; rfl
  · rw [weightedLapMatrix_apply_of_ne G w (Ne.symm h), weightedLapMatrix_apply_of_ne G w h]
    by_cases hadj : G.Adj i j
    · simp [hadj, hadj.symm, hw]
    · simp [hadj, show ¬G.Adj j i from fun h' ↦ hadj h'.symm]
/-- Every column of `weightedLapMatrix G w` sums to `0`. -/
theorem sum_col_weightedLapMatrix_eq_zero (G : SimpleGraph V) (w : V → V → R) (j : V) :
    ∑ i : V, weightedLapMatrix G w i j = 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), weightedLapMatrix_apply_same]
  have hdiag : (∑ k : V, if G.Adj k j then w k j else 0) =
      ∑ k ∈ Finset.univ.erase j, if G.Adj k j then w k j else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      show (if G.Adj j j then w j j else 0) = 0 by simp, zero_add]
  have hoff : (∑ i ∈ Finset.univ.erase j, weightedLapMatrix G w i j) =
      ∑ i ∈ Finset.univ.erase j, -(if G.Adj i j then w i j else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [weightedLapMatrix_apply_of_ne G w (Finset.ne_of_mem_erase hi)]; split_ifs <;> simp
  rw [hdiag, hoff, Finset.sum_neg_distrib, add_neg_cancel]
/-- Every row of `weightedLapMatrix G w` sums to `0` when `w` is symmetric. -/
theorem sum_row_weightedLapMatrix_eq_zero (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (i : V) : ∑ j : V, weightedLapMatrix G w i j = 0 := by
  have hsymm := isSymm_weightedLapMatrix G hw
  rw [Finset.sum_congr rfl fun j _ ↦ by
    simpa [transpose_apply] using congrFun (congrFun hsymm.eq j) i]
  exact sum_col_weightedLapMatrix_eq_zero G w i

/-- Weighted grounded (pinned) Laplacian `weightedLapMatrix G w + Matrix.diagonal d`. -/
noncomputable def groundedLapMatrix (G : SimpleGraph V) (w : V → V → R) (d : V → R) :
    Matrix V V R := weightedLapMatrix G w + Matrix.diagonal d
/-- Definitional expansion of `SimpleGraph.groundedLapMatrix`. -/
theorem groundedLapMatrix_def (G : SimpleGraph V) (w : V → V → R) (d : V → R) :
    groundedLapMatrix G w d = weightedLapMatrix G w + Matrix.diagonal d := rfl
@[simp, grind =] theorem groundedLapMatrix_apply_same_eq (G : SimpleGraph V) (w : V → V → R)
    (d : V → R) (i : V) : groundedLapMatrix G w d i i = weightedLapMatrix G w i i + d i := by
  simp [groundedLapMatrix_def]
/-- Diagonal entry of `groundedLapMatrix G w d` with explicit decidable adjacency. -/
theorem groundedLapMatrix_apply_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → R) (d : V → R) (i : V) :
    groundedLapMatrix G w d i i = (∑ k : V, if G.Adj k i then w k i else 0) + d i := by
  rw [groundedLapMatrix_apply_same_eq, weightedLapMatrix_apply_same]
/-- Off-diagonal entry of `groundedLapMatrix G w d` coincides with `weightedLapMatrix G w`. -/
theorem groundedLapMatrix_apply_of_ne (G : SimpleGraph V) (w : V → V → R) (d : V → R)
    {i j : V} (hij : i ≠ j) : groundedLapMatrix G w d i j = weightedLapMatrix G w i j := by
  simp [groundedLapMatrix_def, Matrix.diagonal_apply_ne _ hij]
/-- `groundedLapMatrix G w d` is symmetric whenever `w` is symmetric. -/
theorem isSymm_groundedLapMatrix (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (d : V → R) : (groundedLapMatrix G w d).IsSymm :=
  (isSymm_weightedLapMatrix G hw).add (isSymm_diagonal d)
/-- Every column `j` of `groundedLapMatrix G w d` sums to `d j`. -/
theorem sum_col_groundedLapMatrix_eq (G : SimpleGraph V) (w : V → V → R) (d : V → R) (j : V) :
    ∑ i : V, groundedLapMatrix G w d i j = d j := by
  simp only [groundedLapMatrix_def, Matrix.add_apply, Finset.sum_add_distrib,
    sum_col_weightedLapMatrix_eq_zero, zero_add]
  rw [Finset.sum_eq_single j (fun _ _ hij ↦ Matrix.diagonal_apply_ne d hij)
    (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.diagonal_apply_eq]
/-- Every row `i` of `groundedLapMatrix G w d` sums to `d i` when `w` is symmetric. -/
theorem sum_row_groundedLapMatrix_eq (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (d : V → R) (i : V) :
    ∑ j : V, groundedLapMatrix G w d i j = d i := by
  have hsymm := isSymm_groundedLapMatrix G hw d
  rw [Finset.sum_congr rfl fun j _ ↦ by
    simpa [transpose_apply] using congrFun (congrFun hsymm.eq j) i]
  exact sum_col_groundedLapMatrix_eq G w d i
/-- Any `G`-supported matrix `M` decomposes as `groundedLapMatrix G (-M) (colSums M)`. -/
theorem eq_groundedLapMatrix_of_support (G : SimpleGraph V) {M : Matrix V V R}
    (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → M i j = 0) :
    M = groundedLapMatrix G (fun i j ↦ -M i j) (fun j ↦ ∑ i : V, M i j) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ext i j; by_cases hij : i = j
  · subst hij; rw [groundedLapMatrix_apply_same, ← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; by_cases hadj : G.Adj k i <;> simp [hadj, hsupp k i hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [groundedLapMatrix_apply_of_ne G _ _ hij, weightedLapMatrix_apply_of_ne G _ hij]
    by_cases hadj : G.Adj i j <;> simp [hadj, hsupp i j hij]
/-- The `Option.some`-submatrix of `weightedLapMatrix (coneGraph G) (coneWeight w d)` equals
`groundedLapMatrix G w d`. -/
theorem submatrix_weightedLapMatrix_coneGraph_some (G : SimpleGraph V) (w : V → V → R)
    (d : V → R) :
    (weightedLapMatrix (coneGraph G) (coneWeight w d)).submatrix Option.some Option.some =
      groundedLapMatrix G w d := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel (coneGraph G).Adj := Classical.decRel (coneGraph G).Adj
  ext i j; rw [submatrix_apply]; by_cases hij : i = j
  · subst hij; rw [weightedLapMatrix_apply_same, groundedLapMatrix_apply_same, Fintype.sum_option,
      show (if (coneGraph G).Adj none (some i) then coneWeight w d none (some i) else 0) = d i by
        simp [coneGraph_adj_none_some], add_comm]
    exact congrArg (· + d i) (Finset.sum_congr rfl fun k _ ↦ by simp [coneGraph_adj_some_some])
  · have hs : (some i : Option V) ≠ some j := fun h ↦ hij (Option.some.inj h)
    rw [weightedLapMatrix_apply_of_ne _ _ hs, groundedLapMatrix_apply_of_ne G _ _ hij,
      weightedLapMatrix_apply_of_ne G _ hij]; simp [coneGraph_adj_some_some]
end LaplacianDefs

/-! ### Private Cauchy–Binet, Incidence Matrix, and Integer Unimodularity -/

section IncidenceCore

private lemma det_mul_diag_mul_t {ι m R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] [CommRing R] (A B : Matrix ι m R) (w : m → R) :
    (A * Matrix.diagonal w * Bᵀ).det =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card ι),
        if hs : s.card = Fintype.card ι then
          let φ : ι ≃ s := Fintype.equivOfCardEq (by simp [hs])
          (∏ x ∈ s, w x) *
            ((A.submatrix id (fun i ↦ (φ i).val)).det * (B.submatrix id (fun i ↦ (φ i).val)).det)
        else 0 := by
  classical
  rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix,
    ← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ) fun f _ hf ↦ by
      have hni : ¬Function.Injective f := by simpa using hf
      simp only [Function.Injective, not_forall] at hni; obtain ⟨i, j, hfeq, hij⟩ := hni
      rw [det_zero_of_row_eq hij (by ext k; simp [hfeq]), mul_zero]]
  have hmaps : ∀ f ∈ Finset.univ.filter (Function.Injective : (ι → m) → Prop),
      Finset.univ.image f ∈ (Finset.univ : Finset m).powersetCard (Fintype.card ι) := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hscard : s.card = Fintype.card ι := (Finset.mem_powersetCard.mp hs).2
  simp only [hscard, ↓reduceDIte]
  let φ : ι ≃ s := Fintype.equivOfCardEq (by simp [hscard])
  let e : ι → m := fun i ↦ (φ i).val
  have hsum_eq : (∑ f ∈ (Finset.univ.filter (Function.Injective : (ι → m) → Prop)).filter
        (fun f ↦ Finset.univ.image f = s),
          (∏ i : ι, (A * Matrix.diagonal w) i (f i)) * (Bᵀ.submatrix f id).det) =
      ∑ σ : Equiv.Perm ι,
        (∏ i : ι, (A * Matrix.diagonal w) i (e (σ i))) * (Bᵀ.submatrix (e ∘ σ) id).det := by
    symm; refine Finset.sum_bij (fun σ _ ↦ e ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro σ _; rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, (Subtype.val_injective.comp φ.injective).comp σ.injective⟩, ?_⟩
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, e]
      exact ⟨by rintro ⟨i, rfl⟩; exact (φ (σ i)).property,
        fun hx ↦ ⟨σ.symm (φ.symm ⟨x, hx⟩), by simp⟩⟩
    · intro σ₁ _ σ₂ _ h; ext i; exact φ.injective (Subtype.ext (congrFun h i))
    · intro f hf; rw [Finset.mem_filter, Finset.mem_filter] at hf
      let g : ι → ι := fun i ↦ φ.symm ⟨f i, hf.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hginj : Function.Injective g :=
        fun i j h ↦ hf.1.2 (congrArg Subtype.val (φ.symm.injective h))
      exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), Finset.mem_univ _,
        funext fun i ↦ by simp [e, g]⟩
  rw [hsum_eq]
  have hterm : ∀ σ : Equiv.Perm ι,
      (∏ i : ι, (A * Matrix.diagonal w) i (e (σ i))) * (Bᵀ.submatrix (e ∘ σ) id).det =
        (∏ x ∈ s, w x) * (B.submatrix id e).det *
          (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : ι, A i (e (σ i))) := fun σ ↦ by
    simp_rw [Matrix.mul_diagonal, Finset.prod_mul_distrib]
    have hw : (∏ i : ι, w (e (σ i))) = ∏ x ∈ s, w x := by
      rw [Equiv.prod_comp σ (fun i ↦ w (e i)), Equiv.prod_comp φ (fun x : s ↦ w x.val),
        Finset.prod_coe_sort]
    have hdetB : (Bᵀ.submatrix (e ∘ σ) id).det =
        ((Equiv.Perm.sign σ : ℤ) : R) * (B.submatrix id e).det := by
      rw [show Bᵀ.submatrix (e ∘ σ) id = (B.submatrix id e)ᵀ.submatrix σ id from rfl,
        det_permute σ (B.submatrix id e)ᵀ, det_transpose]
    rw [hw, hdetB]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hdetA : (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : ι, A i (e (σ i))) =
      (A.submatrix id e).det := by
    rw [← det_transpose, det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hdetA]; ring

private lemma det_col_single {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (y : V) (hcol : ∀ i, M i y = if i = y then 1 else 0) :
    M.det = (M.submatrix (Subtype.val : {i : V // i ≠ y} → V) Subtype.val).det := by
  rw [Matrix.det_apply, Matrix.det_apply,
    ← Finset.sum_subset (Finset.filter_subset (fun τ : Equiv.Perm V ↦ τ y = y) Finset.univ)
      fun τ _ hτ ↦ by
        have hne : τ y ≠ y := by simpa using hτ
        rw [Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hcol, hne]), smul_zero]]
  symm; refine Finset.sum_bij (fun τ _ ↦ Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
  · intro τ _; simp [Equiv.Perm.ofSubtype_apply_of_not_mem]
  · intro _ _ _ _ h; ext ⟨i, hi⟩
    have h1 := congrFun (congrArg DFunLike.coe h) i
    simpa [Equiv.Perm.ofSubtype_apply_of_mem, hi] using h1
  · intro τ hτ; have hty : τ y = y := (Finset.mem_filter.mp hτ).2
    refine ⟨τ.subtypePerm fun i ↦
      not_congr ⟨fun h ↦ τ.injective (h.trans hty.symm), fun h ↦ h ▸ hty⟩, Finset.mem_univ _, ?_⟩
    ext i; by_cases hi : i = y
    · subst hi; simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hty]
    · simp [Equiv.Perm.ofSubtype_apply_of_mem, hi]
  · intro τ _; rw [Equiv.Perm.sign_ofSubtype]; congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y),
      show M (Equiv.Perm.ofSubtype τ y) y = 1 by simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hcol],
      one_mul, Finset.prod_subtype (p := (· ≠ y)) (Finset.univ.erase y) (by simp)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp [Equiv.Perm.ofSubtype_apply_of_mem, show i.val ≠ y from i.property]

variable {V : Type*}

private noncomputable def deltaVec (u : Option V) : V → ℤ := by
  classical exact match u with | none => 0 | some x => Pi.single x 1
private lemma deltaVec_none (i : V) : deltaVec (none : Option V) i = 0 := rfl
private lemma deltaVec_some [DecidableEq V] (x i : V) :
    deltaVec (some x) i = if i = x then 1 else 0 := by classical simp [deltaVec, Pi.single_apply]

private noncomputable def incCol (e : Sym2 (Option V)) (i : V) : ℤ :=
  deltaVec e.out.1 i - deltaVec e.out.2 i
private noncomputable def incMat (V R : Type*) [CommRing R] : Matrix V (Sym2 (Option V)) R :=
  Matrix.of fun i e ↦ (incCol e i : R)
private noncomputable def coneEW {R : Type*} [Zero R] (G : SimpleGraph V) (w : V → V → R)
    (d : V → R) (e : Sym2 (Option V)) : R := by
  classical exact if e ∈ (coneGraph G).edgeSet then sym2Weight (coneWeight w d) e else 0

private lemma incCol_mk_cases (u v : Option V) :
    (incCol s(u, v) = fun i ↦ deltaVec u i - deltaVec v i) ∨
      (incCol s(u, v) = fun i ↦ deltaVec v i - deltaVec u i) := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [left; right] <;> (ext i; simp [incCol, h1, h2])

private lemma incCol_mul_mk (u v : Option V) (i j : V) :
    incCol s(u, v) i * incCol s(u, v) j =
      (deltaVec u i - deltaVec v i) * (deltaVec u j - deltaVec v j) := by
  rcases incCol_mk_cases u v with h | h
  · rw [h]
  · rw [h]; ring

private lemma incCol_apex_pm (x : V) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i : V, incCol s(some x, none) i = s * deltaVec (some x) i := by
  rcases incCol_mk_cases (some x) none with h | h
  · exact ⟨1, Or.inl rfl, fun i ↦ by rw [h]; simp [deltaVec_none]⟩
  · exact ⟨-1, Or.inr rfl, fun i ↦ by rw [h]; simp [deltaVec_none]⟩

private noncomputable def edgeSign (a b : Option V) : ℤ := by
  classical exact if (s(a, b) : Sym2 (Option V)).out = (b, a) then 1 else -1

private lemma edgeSign_mul_incCol (a b : Option V) (i : V) :
    edgeSign a b * incCol s(a, b) i = deltaVec b i - deltaVec a i := by
  classical
  have hout := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a, b))
  simp only [edgeSign, incCol]; split_ifs with h
  · rw [h]; simp
  · rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; ring
    · exact absurd (Prod.ext h1 h2) h

private noncomputable def walkVec {H : SimpleGraph (Option V)} {ι : Type*} [DecidableEq ι]
    (φ : ι ≃ H.edgeSet) : ∀ {u v : Option V}, H.Walk u v → (ι → ℤ)
  | _, _, .nil => 0
  | a, _, .cons (v := b) h w => edgeSign a b • Pi.single (φ.symm ⟨s(a, b), h⟩) 1 + walkVec φ w

private lemma sum_walkVec_mul_incCol {H : SimpleGraph (Option V)} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (φ : ι ≃ H.edgeSet) {u v : Option V}
    (w : H.Walk u v) (i : V) :
    ∑ j : ι, walkVec φ w j * incCol (φ j).val i = deltaVec v i - deltaVec u i := by
  induction w with
  | nil => simp [walkVec]
  | @cons a b c h w ih =>
    simp only [walkVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [ih, show (∑ j : ι,
        (edgeSign a b * ((Pi.single (φ.symm ⟨s(a, b), h⟩) (1 : ℤ) : ι → ℤ) j)) *
          incCol (φ j).val i) = edgeSign a b * incCol s(a, b) i by
      rw [Finset.sum_eq_single (φ.symm ⟨s(a, b), h⟩)
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp, edgeSign_mul_incCol]; ring

variable [Fintype V]

private lemma fromEdgeSet_eq_of_sub (G : SimpleGraph V) (S : Finset (Sym2 (Option V)))
    (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical) :
    (fromEdgeSet (S : Set (Sym2 (Option V)))).edgeSet = (S : Set (Sym2 (Option V))) := by
  ext e; simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨And.left, fun h ↦ ⟨h,
    (coneGraph G).not_isDiag_of_mem_edgeSet ((mem_edgeFinsetClassical _ _).mp (hSsub h))⟩⟩

variable [DecidableEq V]

private lemma insert_apex_sub (G : SimpleGraph V) (S : Finset (Sym2 (Option V)))
    (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical) (y : V) :
    insert s(some y, (none : Option V)) S ⊆ (coneGraph G).edgeFinsetClassical := fun e he ↦ by
  rcases Finset.mem_insert.mp he with rfl | heS
  · exact (mem_edgeFinsetClassical _ _).mpr (coneGraph_adj_some_none G y)
  · exact hSsub heS

private lemma edgeFinset_insert_apex (G : SimpleGraph V) (S : Finset (Sym2 (Option V)))
    (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical) (y : V) :
    (fromEdgeSet ((insert s(some y, (none : Option V)) S : Finset _) :
      Set (Sym2 (Option V)))).edgeFinsetClassical = insert s(some y, none) S := by
  rw [← Finset.coe_inj, coe_edgeFinsetClassical]
  exact fromEdgeSet_eq_of_sub G _ (insert_apex_sub G S hSsub y)

private lemma le_of_insert_apex {G : SimpleGraph V} (S : Finset (Sym2 (Option V)))
    (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical) (y : V) :
    fromEdgeSet ((insert s(some y, (none : Option V)) S : Finset _) :
      Set (Sym2 (Option V))) ≤ coneGraph G :=
  fun _ _ huv ↦ (mem_edgeFinsetClassical _ _).mp (insert_apex_sub G S hSsub y huv.1)

private lemma det_inc_sq_one {H : SimpleGraph (Option V)} (hconn : H.Connected)
    (φ : V ≃ H.edgeSet) : (Matrix.of fun i j ↦ incCol (φ j).val i).det ^ 2 = 1 := by
  let M : Matrix V V ℤ := Matrix.of fun i j ↦ incCol (φ j).val i
  let Q : Matrix V V ℤ := Matrix.of fun x j ↦ walkVec φ (hconn none (some x)).some j
  have hQM : Q * Mᵀ = 1 := by
    ext x i; rw [Matrix.mul_apply]
    simpa [Q, M, deltaVec_some, deltaVec_none, Matrix.one_apply, eq_comm] using
      sum_walkVec_mul_incCol φ (hconn none (some x)).some i
  have hdet : Q.det * M.det = 1 := by
    have h := congrArg Matrix.det hQM
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv'.mpr ⟨Q.det, hdet⟩) with h1 | h1 <;> simp [M, h1]

private lemma det_inc_zero {H : SimpleGraph (Option V)} (hnc : ¬H.Connected)
    (φ : V ≃ H.edgeSet) : (Matrix.of fun i j ↦ incCol (φ j).val i).det = 0 := by
  classical
  let M : Matrix V V ℤ := Matrix.of fun i j ↦ incCol (φ j).val i
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Option V, ¬H.Reachable none v₀ := by
    by_contra hall; push Not at hall; exact hnc ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩
  cases v₀ with
  | none => exact absurd Reachable.rfl hv₀
  | some x₀ =>
    let C : Finset V := Finset.univ.filter fun i ↦ H.Reachable (some i) (some x₀)
    let c : V → ℤ := fun i ↦ if i ∈ C then 1 else 0
    have hsum0 : (∑ i : V, (c i) • M i) = 0 := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hpair : H.Adj (φ j).val.out.1 (φ j).val.out.2 := by
        have hmem : (φ j).val ∈ H.edgeSet :=
            (φ j).property; rwa [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
      have hreach : H.Reachable (φ j).val.out.1 (some x₀) ↔ H.Reachable (φ j).val.out.2 (some x₀) :=
        ⟨fun h ↦ hpair.symm.reachable.trans h, fun h ↦ hpair.reachable.trans h⟩
      have hsum_d : ∀ u : Option V,
          (∑ i : V, c i * deltaVec u i) = if H.Reachable u (some x₀) then 1 else 0 := fun u ↦ by
        cases u with
        | none => simp [hv₀, deltaVec_none]
        | some a =>
          rw [Finset.sum_eq_single a (fun _ _ hia ↦ by simp [deltaVec_some, hia])
            (fun hm ↦ absurd (Finset.mem_univ a) hm)]; simp [c, C, deltaVec_some]
      calc ∑ i : V, c i * M i j = (∑ i : V, c i * deltaVec (φ j).val.out.1 i) -
              (∑ i : V, c i * deltaVec (φ j).val.out.2 i) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [M, incCol, mul_sub]
        _ = 0 := by rw [hsum_d, hsum_d]; simp [hreach]
    have hdet := Matrix.det_updateRow_sum M x₀ c
    rw [hsum0, Matrix.det_eq_zero_of_row_eq_zero x₀ fun _ ↦ by simp] at hdet
    simpa [c, C, M] using hdet.symm

private lemma det_inc_tree_dichotomy (G : SimpleGraph V) (S : Finset (Sym2 (Option V)))
    (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical) (hScard : S.card = Fintype.card V)
    (φ : V ≃ S) :
    ((fromEdgeSet (S : Set (Sym2 (Option V)))).IsTree →
      (Matrix.of fun i j ↦ incCol (φ j).val i).det ^ 2 = 1) ∧
    (¬(fromEdgeSet (S : Set (Sym2 (Option V)))).IsTree →
      (Matrix.of fun i j ↦ incCol (φ j).val i).det = 0) := by
  have hedge := fromEdgeSet_eq_of_sub G S hSsub
  refine ⟨fun hT ↦ det_inc_sq_one hT.connected (φ.trans (Set.equivOfEq hedge.symm)), fun hnT ↦ ?_⟩
  have hnc : ¬(fromEdgeSet (S : Set (Sym2 (Option V)))).Connected := fun hconn ↦ by
    apply hnT; rw [isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
    have hcard : Nat.card (fromEdgeSet (S : Set (Sym2 (Option V)))).edgeSet = S.card := by
      rw [hedge, Nat.card_coe_set_eq]; simp
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_option, hScard]
  exact det_inc_zero hnc (φ.trans (Set.equivOfEq hedge.symm))

private lemma groundedLapMatrix_factor {R : Type*} [CommRing R] (G : SimpleGraph V)
    {w : V → V → R} (hw : ∀ i j, w i j = w j i) (d : V → R) :
    groundedLapMatrix G w d = incMat V R * Matrix.diagonal (coneEW G w d) * (incMat V R)ᵀ := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hpart : (coneGraph G).edgeFinsetClassical =
      G.edgeFinsetClassical.image (Sym2.map Option.some) ∪
      Finset.univ.image (fun i : V ↦ s(some i, (none : Option V))) := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinsetClassical, mem_edgeSet, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases u <;> cases v
      · exact ⟨fun h ↦ absurd h (coneGraph_adj_none_none G), by
          rintro (⟨e', _, h⟩ | ⟨_, h⟩)
          · induction e' using Sym2.ind with | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1⟩
      · rename_i b; exact ⟨fun _ ↦ Or.inr ⟨b, Sym2.eq_swap⟩, fun _ ↦ coneGraph_adj_none_some G b⟩
      · rename_i a; exact ⟨fun _ ↦ Or.inr ⟨a, rfl⟩, fun _ ↦ coneGraph_adj_some_none G a⟩
      · rename_i a b; constructor
        · intro h; exact Or.inl ⟨s(a, b), (coneGraph_adj_some_some G a b).mp h, rfl⟩
        · rintro (⟨e', he', heq⟩ | ⟨k, heq⟩)
          · induction e' using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq_iff, Option.some.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (coneGraph_adj_some_some G _ _).mpr he'
              · exact (coneGraph_adj_some_some G _ _).mpr he'.symm
          · simp only [Sym2.eq_iff] at heq; rcases heq with ⟨_, h1⟩ | ⟨_, h1⟩ <;> cases h1
  have hdisj : Disjoint (G.edgeFinsetClassical.image (Sym2.map Option.some))
      (Finset.univ.image (fun i : V ↦ s(some i, (none : Option V)))) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e', _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
    induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  ext i j; rw [Matrix.mul_apply]
  have hrow : (∑ e : Sym2 (Option V), (incMat V R * Matrix.diagonal (coneEW G w d)) i e *
        (incMat V R)ᵀ e j) =
      ∑ e ∈ (coneGraph G).edgeFinsetClassical,
        sym2Weight (coneWeight w d) e * ((incCol e i * incCol e j : ℤ) : R) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hm : e ∈ (coneGraph G).edgeSet := (mem_edgeFinsetClassical _ _).mp he
      rw [Matrix.mul_diagonal, transpose_apply]
      simp only [incMat, coneEW, of_apply, hm, ↓reduceIte, Int.cast_mul]; ring
    · intro e _ hnot; rw [Matrix.mul_diagonal]
      simp [coneEW,
        show e ∉ (coneGraph G).edgeSet from fun h ↦ hnot ((mem_edgeFinsetClassical _ _).mpr h)]
  rw [hrow, hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective (Option.some_injective V) h),
    Finset.sum_image (fun a _ b _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Option.some.inj h1; cases h1])]
  have hapex : (∑ k : V, sym2Weight (coneWeight w d) s(some k, none) *
      ((incCol s(some k, none) i * incCol s(some k, none) j : ℤ) : R)) = Matrix.diagonal d i j := by
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single i]
      · rw [sym2Weight_mk_of_symm (coneWeight_symm hw d), coneWeight_some_none, incCol_mul_mk]
        simp [deltaVec_some, deltaVec_none]
      · intro k _ hki; rw [incCol_mul_mk]; simp [deltaVec_some, deltaVec_none, Ne.symm hki]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · rw [Matrix.diagonal_apply_ne d hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [incCol_mul_mk]; by_cases hi : i = k
      · subst hi; simp [deltaVec_some, deltaVec_none, Ne.symm hij]
      · simp [deltaVec_some, deltaVec_none, hi]
  rw [hapex, groundedLapMatrix_def, Matrix.add_apply]; congr 1
  by_cases hij : i = j
  · subst hij; rw [weightedLapMatrix_apply_same]
    have hbase : ∀ e ∈ G.edgeFinsetClassical,
        sym2Weight (coneWeight w d) (Sym2.map Option.some e) *
          ((incCol (Sym2.map Option.some e) i * incCol (Sym2.map Option.some e) i : ℤ) : R) =
        if i ∈ e then sym2Weight w e else 0 := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
        have hab : a ≠ b := ((mem_edgeFinsetClassical G _).mp he).ne
        rw [Sym2.map_mk, sym2Weight_mk_of_symm (coneWeight_symm hw d), coneWeight_some_some,
          sym2Weight_mk_of_symm hw, incCol_mul_mk]
        by_cases ha : i = a
        · subst ha; simp [deltaVec_some, hab, Sym2.mem_iff]
        · by_cases hb : i = b
          · subst hb; simp [deltaVec_some, hab.symm, Sym2.mem_iff]
          · simp [deltaVec_some, ha, hb, Sym2.mem_iff]
    rw [Finset.sum_congr rfl hbase, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ s(k, i)) ?_ ?_ ?_
      (fun k _ ↦ (sym2Weight_mk_of_symm hw k i).symm)
    · intro k hk; rw [Finset.mem_filter, mem_edgeFinsetClassical]
      exact ⟨(Finset.mem_filter.mp hk).2, by simp⟩
    · intro _ _ _ _ heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩ <;>
        [exact h1; exact h1.trans h2]
    · intro e he; rw [Finset.mem_filter, mem_edgeFinsetClassical] at he
      induction e using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1.symm⟩, Sym2.eq_swap⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩, rfl⟩
  · rw [weightedLapMatrix_apply_of_ne G w hij]
    have hbase : ∀ e ∈ G.edgeFinsetClassical,
        sym2Weight (coneWeight w d) (Sym2.map Option.some e) *
          ((incCol (Sym2.map Option.some e) i * incCol (Sym2.map Option.some e) j : ℤ) : R) =
        if e = s(i, j) then -w i j else 0 := fun e _ ↦ by
      induction e using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk, sym2Weight_mk_of_symm (coneWeight_symm hw d), coneWeight_some_some,
          incCol_mul_mk]
        by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [deltaVec_some, hij, Ne.symm hij, hw i j, Sym2.eq_swap]
        · have hne : s(a, b) ≠ s(i, j) := by
            rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact h1 (Or.inl ⟨rfl, rfl⟩)
            · exact h1 (Or.inr ⟨rfl, rfl⟩)
          have hz : (deltaVec (some a) i - deltaVec (some b) i) *
              (deltaVec (some a) j - deltaVec (some b) j) = 0 := by
            by_cases hia : i = a <;> by_cases hib : i = b <;>
              by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all [deltaVec_some]
          simp [hne, hz]
    rw [Finset.sum_congr rfl hbase, Finset.sum_ite_eq']; simp [mem_edgeFinsetClassical]
end IncidenceCore

/-! ### Kirchhoff's Weighted Matrix-Tree Theorem over `[CommRing R]` -/

section MatrixTree
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- **Kirchhoff's Weighted Matrix-Tree Theorem (cone-edge form)**: over any commutative ring `R`,
`(groundedLapMatrix G w d).det` equals the sum over spanning trees `T` of `coneGraph G` of the
product of `coneWeight w d` over all edges of `T`. -/
theorem det_groundedLapMatrix_eq_sum_spanningTree_cone (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (d : V → R) :
    (groundedLapMatrix G w d).det =
      ∑ T : (coneGraph G).SpanningTree,
        ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight (coneWeight w d) e := by
  classical
  rw [groundedLapMatrix_factor G hw d,
    det_mul_diag_mul_t (incMat V R) (incMat V R) (coneEW G w d),
    ← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ _))]
  · have hstep :
        (∑ S ∈ (coneGraph G).edgeFinsetClassical.powersetCard (Fintype.card V),
          if hs : S.card = Fintype.card V then
            let φ : V ≃ S := Fintype.equivOfCardEq (by simp [hs])
            (∏ x ∈ S, coneEW G w d x) *
              (((incMat V R).submatrix id (fun i ↦ (φ i).val)).det *
                ((incMat V R).submatrix id (fun i ↦ (φ i).val)).det)
          else 0) =
        ∑ S ∈ ((coneGraph G).edgeFinsetClassical.powersetCard (Fintype.card V)).filter
            (fun S : Finset (Sym2 (Option V)) ↦
              (fromEdgeSet (S : Set (Sym2 (Option V)))).IsTree),
          ∏ e ∈ S, sym2Weight (coneWeight w d) e := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS; simp only [hScard, ↓reduceDIte]
      let φ : V ≃ S := Fintype.equivOfCardEq (by simp [hScard])
      let Mℤ : Matrix V V ℤ := Matrix.of fun i j ↦ incCol (φ j).val i
      have hMR : (incMat V R).submatrix id (fun i ↦ (φ i).val) = Mℤ.map (fun x : ℤ ↦ (x : R)) := by
        ext i j; simp [incMat, Mℤ]
      have hprod : (∏ e ∈ S, coneEW G w d e) = ∏ e ∈ S, sym2Weight (coneWeight w d) e :=
        Finset.prod_congr rfl fun e he ↦ by
          simp [coneEW, (mem_edgeFinsetClassical _ _).mp (hSsub he)]
      rw [hprod, hMR, ← Int.cast_det, ← sq, ← Int.cast_pow]
      by_cases hT : (fromEdgeSet (S : Set (Sym2 (Option V)))).IsTree
      · rw [(det_inc_tree_dichotomy G S hSsub hScard φ).1 hT]; simp [hT]
      · rw [(det_inc_tree_dichotomy G S hSsub hScard φ).2 hT]; simp [hT]
    rw [hstep]
    refine Finset.sum_bij
      (fun S hS ↦ ⟨fromEdgeSet (S : Set (Sym2 (Option V))),
        fun u v huv ↦ (coneGraph G).mem_edgeSet.mp ((mem_edgeFinsetClassical _ _).mp
          ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1 huv.1)),
        (Finset.mem_filter.mp hS).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := fromEdgeSet_eq_of_sub G S₁
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
      have h2 := fromEdgeSet_eq_of_sub G S₂
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
      have hset := congrArg (fun T : (coneGraph G).SpanningTree ↦ T.toSimpleGraph.edgeSet) hEq
      rw [h1, h2] at hset; exact Finset.coe_inj.mp hset
    · intro T _
      refine ⟨T.toSimpleGraph.edgeFinsetClassical, ?_, SpanningTree.ext (by simp)⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      have hcard := card_edgeFinsetClassical_spanningTree T; rw [Fintype.card_option] at hcard
      refine ⟨⟨fun e he ↦ (mem_edgeFinsetClassical _ _).mpr
          (edgeSet_mono T.le ((mem_edgeFinsetClassical _ _).mp he)), by omega⟩,
        by simpa using T.isTree⟩
    · intro S hS
      rw [show (fromEdgeSet (S : Set (Sym2 (Option V)))).edgeFinsetClassical = S by
        rw [← Finset.coe_inj, coe_edgeFinsetClassical]
        exact fromEdgeSet_eq_of_sub G S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1]
  · intro S hS hnot
    have hcard : S.card = Fintype.card V := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨e, heS, heG⟩ := Finset.not_subset.mp
      (fun h ↦ hnot (Finset.mem_powersetCard.mpr ⟨h, hcard⟩))
    have he0 : coneEW G w d e = 0 := by
      simp [coneEW,
        show e ∉ (coneGraph G).edgeSet from fun h ↦ heG ((mem_edgeFinsetClassical _ _).mpr h)]
    simp only [hcard, ↓reduceDIte, Finset.prod_eq_zero heS he0, zero_mul]

/-- **Kirchhoff's Weighted Matrix-Tree Theorem (rooted forest form)**: over any commutative ring
`R`, `(groundedLapMatrix G w d).det` equals the sum over spanning trees `T` of `coneGraph G` of
`(∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) * (∏ i ∈ coneRoots T, d i)`. -/
theorem det_groundedLapMatrix_eq_sum_spanningTree (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (d : V → R) :
    (groundedLapMatrix G w d).det =
      ∑ T : (coneGraph G).SpanningTree,
        (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) *
          (∏ i ∈ coneRoots T, d i) := by
  classical
  rw [det_groundedLapMatrix_eq_sum_spanningTree_cone G hw d]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [edgeFinsetClassical_eq_edgeFinset, prod_edgeFinset_coneTree_eq T (coneWeight_symm hw d),
    edgeFinsetClassical_eq_edgeFinset]; rfl

/-- **Kirchhoff's Matrix-Tree Theorem for symmetric `G`-supported matrices**. -/
theorem det_eq_sum_spanningTree_of_isSymm (G : SimpleGraph V) {M : Matrix V V R}
    (hM : M.IsSymm) (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → M i j = 0) :
    M.det =
      ∑ T : (coneGraph G).SpanningTree,
        (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight (fun i j ↦ -M i j) e) *
          (∏ j ∈ coneRoots T, ∑ i : V, M i j) := by
  have hw : ∀ i j, (-M i j) = (-M j i) := fun i j ↦
    congrArg Neg.neg (by simpa [transpose_apply] using congrFun (congrFun hM.eq j) i)
  conv_lhs => rw [eq_groundedLapMatrix_of_support G hsupp]
  exact det_groundedLapMatrix_eq_sum_spanningTree G hw (fun j ↦ ∑ i : V, M i j)

/-- The determinant of an unpinned weighted Laplacian on a nonempty finite vertex type is `0`. -/
theorem det_weightedLapMatrix_eq_zero [Nonempty V] (G : SimpleGraph V) (w : V → V → R) :
    (weightedLapMatrix G w).det = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum : ∑ i : V, (1 : R) • (weightedLapMatrix G w) i = 0 := by
    ext j; rw [Finset.sum_apply]; simpa using sum_col_weightedLapMatrix_eq_zero G w j
  have hdet := Matrix.det_updateRow_sum (weightedLapMatrix G w) v₀ (fun _ ↦ (1 : R))
  rw [hsum, Matrix.det_eq_zero_of_row_eq_zero v₀ fun _ ↦ by simp, one_smul] at hdet
  exact hdet.symm
end MatrixTree

/-! ### Chaiken–Abdesselam Single-Cofactor Identity over `[CommRing R]` -/

section SingleCofactor
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma det_single_zero_of_mem (S : Finset (Sym2 (Option V))) (z y : V)
    (ψ : {j : V // j ≠ y} ≃ S) (hmem : s(some z, (none : Option V)) ∈ S) :
    (Matrix.of fun i j ↦
      if hj : j = y then deltaVec (some z) i else incCol (ψ ⟨j, hj⟩).val i).det = 0 := by
  let M : Matrix V V ℤ := Matrix.of fun i j ↦
    if hj : j = y then deltaVec (some z) i else incCol (ψ ⟨j, hj⟩).val i
  let j₀ : {j : V // j ≠ y} := ψ.symm ⟨s(some z, none), hmem⟩
  obtain ⟨s, -, hs⟩ := incCol_apex_pm z
  have hcol : ∀ i, M i j₀.val = s * M i y := fun i ↦ by
    simp only [M, of_apply, j₀.property, ↓reduceDIte]
    exact (congrArg (fun e ↦ incCol e i) (congrArg Subtype.val (ψ.apply_symm_apply _))).trans (hs i)
  let c : V → ℤ := fun j ↦ if j = j₀.val then 1 else if j = y then -s else 0
  have hzero : ∀ i, ∑ j : V, (c j) • M i j = 0 := fun i ↦ by
    have hc : ∀ j : V, (c j) • M i j =
        (if j = j₀.val then M i j else 0) + (if j = y then (-s) * M i j else 0) := fun j ↦ by
      have hne : j₀.val ≠ y := j₀.property
      by_cases h1 : j = j₀.val
      · subst h1; simp [c, hne]
      · by_cases h2 : j = y
        · subst h2; simp [c, h1]
        · simp [c, h1, h2]
    simp_rw [hc, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]; rw [hcol i]; ring
  have hdet := Matrix.det_updateCol_sum M j₀.val c
  have hupd : M.updateCol j₀.val (fun i ↦ ∑ j : V, (c j) • M i j) = M.updateCol j₀.val 0 := by
    ext i j; by_cases h : j = j₀.val
    · subst h; simp only [updateCol_self, Pi.zero_apply]; exact hzero i
    · simp [updateCol_ne h]
  rw [hupd, show (M.updateCol j₀.val 0).det = 0 by
    rw [← det_transpose, ← updateRow_transpose]
    exact Matrix.det_eq_zero_of_row_eq_zero j₀.val fun _ ↦ by simp] at hdet
  simpa [c, M] using hdet.symm

private lemma det_single_dichotomy (G : SimpleGraph V) (S : Finset (Sym2 (Option V)))
    (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical) (z y : V)
    (ψ : {j : V // j ≠ y} ≃ S) (hnot : s(some z, (none : Option V)) ∉ S) :
    let Sz : Finset (Sym2 (Option V)) := insert s(some z, none) S
    let M : Matrix V V ℤ := Matrix.of fun i j ↦
      if hj : j = y then deltaVec (some z) i else incCol (ψ ⟨j, hj⟩).val i
    ((fromEdgeSet (Sz : Set (Sym2 (Option V)))).IsTree → M.det ^ 2 = 1) ∧
    (¬(fromEdgeSet (Sz : Set (Sym2 (Option V)))).IsTree → M.det = 0) := by
  intro Sz M
  let ez : Sym2 (Option V) := s(some z, none)
  have hScard : S.card = Fintype.card V - 1 := by
    have h1 := Fintype.card_congr ψ; rw [Fintype.card_subtype_compl, Fintype.card_coe] at h1
    have h2 : Fintype.card {j : V // j = y} = 1 := by simp
    omega
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
  have hSzCard : Sz.card = Fintype.card V := by
    rw [Finset.card_insert_of_notMem hnot, hScard]; omega
  let φ : V ≃ Sz :=
    { toFun := fun j ↦ if hj : j = y then ⟨ez, Finset.mem_insert_self _ _⟩
        else ⟨(ψ ⟨j, hj⟩).val, Finset.mem_insert_of_mem (ψ ⟨j, hj⟩).property⟩
      invFun := fun e ↦ if he : e.val = ez then y
        else (ψ.symm ⟨e.val, (Finset.mem_insert.mp e.property).resolve_left he⟩).val
      left_inv := fun j ↦ by
        by_cases hj : j = y
        · simp [hj]
        · have hne : (ψ ⟨j, hj⟩).val ≠ ez := fun hc ↦ by
            have hm := (ψ ⟨j, hj⟩).property; rw [hc] at hm; exact hnot hm
          simp [hj, hne]
      right_inv := fun e ↦ by
        by_cases he : e.val = ez
        · exact Subtype.ext (by simp [he])
        · have hmem := (Finset.mem_insert.mp e.property).resolve_left he
          exact Subtype.ext (by simp [he, (ψ.symm ⟨e.val, hmem⟩).property]) }
  obtain ⟨sgn, hsgn, hcol⟩ := incCol_apex_pm z
  let Minc : Matrix V V ℤ := Matrix.of fun i j ↦ incCol (φ j).val i
  have hdet : Minc.det = sgn * M.det := by
    have hMinc : Minc = M.updateCol y (fun i ↦ sgn * M i y) := by
      ext i j; by_cases hj : j = y
      · subst hj; simp [Minc, M, φ, ez, hcol i]
      · simp [Minc, M, φ, hj]
    rw [hMinc, ← det_transpose, ← updateRow_transpose,
      show (fun i ↦ sgn * M i y) = sgn • Mᵀ y from rfl,
      det_updateRow_smul, updateRow_eq_self, det_transpose]
  have hd := det_inc_tree_dichotomy G Sz (insert_apex_sub G S hSsub z) hSzCard φ
  refine ⟨fun hT ↦ ?_, fun hnT ↦ ?_⟩
  · have h1 := hd.1 hT
    rw [show (Matrix.of fun i j ↦ incCol (φ j).val i).det = sgn * M.det from hdet, mul_pow] at h1
    rcases hsgn with rfl | rfl <;> simpa using h1
  · have h0 := hd.2 hnT
    rw [show (Matrix.of fun i j ↦ incCol (φ j).val i).det = sgn * M.det from hdet] at h0
    rcases hsgn with rfl | rfl <;> simpa using h0

private lemma lift_walk_avoid_none {G : SimpleGraph V} (T : (coneGraph G).SpanningTree)
    (y : V) {a b : Option V} (q : T.toSimpleGraph.Walk a b) (hq : none ∉ q.support) :
    (fromEdgeSet ((T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) :
      Finset (Sym2 (Option V))) : Set (Sym2 (Option V)))).Reachable a b := by
  induction q with
  | nil => exact Reachable.rfl
  | @cons a b c hab q ih =>
    have ha : a ≠ none := fun h ↦ hq (by simp [h])
    have hb : b ≠ none := fun h ↦ hq (by
      rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ q.start_mem_support))
    have hne : s(a, b) ≠ s(some y, none) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact hb h; exact ha h]
    have hadj : (fromEdgeSet ((T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) :
        Finset (Sym2 (Option V))) : Set (Sym2 (Option V)))).Adj a b :=
      ⟨Finset.mem_erase.mpr ⟨hne, (mem_edgeFinsetClassical _ _).mpr hab⟩, hab.ne⟩
    exact hadj.reachable.trans (ih fun hm ↦
      hq (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm))

private lemma not_reach_erase_apex {G : SimpleGraph V} (T : (coneGraph G).SpanningTree)
    (y : V) (hy : y ∈ coneRoots T) :
    ¬(fromEdgeSet ((T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) :
        Finset (Sym2 (Option V))) : Set (Sym2 (Option V)))).Reachable (some y) none := by
  intro ⟨w⟩
  let H := fromEdgeSet ((T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) :
    Finset (Sym2 (Option V))) : Set (Sym2 (Option V)))
  have hle : H ≤ T.toSimpleGraph := fun _ _ huv ↦
    (mem_edgeFinsetClassical _ _).mp (Finset.mem_of_mem_erase huv.1)
  have heq := (T.isTree.existsUnique_path (some y) none).unique
    (w.bypass_isPath.map Function.injective_id : (w.bypass.map (Hom.ofLE hle)).IsPath)
    (Walk.IsPath.cons Walk.IsPath.nil (by simp) :
      (Walk.cons ((mem_coneRoots T y).mp hy) Walk.nil).IsPath)
  have hmem : s(some y, (none : Option V)) ∈ (w.bypass.map (Hom.ofLE hle)).edges := by
    rw [heq]; simp
  rw [Walk.edges_map, List.mem_map] at hmem
  rcases hmem with ⟨e, he, heq'⟩
  have h1 : e ∈ H.edgeSet := Walk.edges_subset_edgeSet _ he
  rw [show e = s(some y, none) by simpa using heq', edgeSet_fromEdgeSet] at h1
  exact (Finset.notMem_erase _ _) h1.1

private lemma forestConn_of_trees {G : SimpleGraph V} (S : Finset (Sym2 (Option V)))
    (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical) (x y : V)
    (hny : s(some y, (none : Option V)) ∉ S)
    (hTy : (fromEdgeSet ((insert s(some y, none) S : Finset (Sym2 (Option V))) :
      Set (Sym2 (Option V)))).IsTree)
    (hTx : (fromEdgeSet ((insert s(some x, none) S : Finset (Sym2 (Option V))) :
      Set (Sym2 (Option V)))).IsTree) :
    (⟨fromEdgeSet ((insert s(some y, none) S : Finset (Sym2 (Option V))) :
      Set (Sym2 (Option V))), le_of_insert_apex S hSsub y, hTy⟩ : (coneGraph G).SpanningTree) ∈
      forestConnectedRootTrees G x y := by
  let T : (coneGraph G).SpanningTree :=
    ⟨fromEdgeSet ((insert s(some y, none) S : Finset (Sym2 (Option V))) : Set (Sym2 (Option V))),
      le_of_insert_apex S hSsub y, hTy⟩
  rw [mem_forestConnectedRootTrees_iff_coneRoot_eq]; set r := coneRoot T x; by_contra hne
  have hS_eq : T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) = S := by
    rw [edgeFinset_insert_apex G S hSsub y, Finset.erase_insert hny]
  let Hs := fromEdgeSet (S : Set (Sym2 (Option V)))
  obtain ⟨p, hp⟩ :=
    (isForestConnected_iff_exists_walk_notMem_none T x r).mp (reachable_coneRoot T x)
  have hxr : Hs.Reachable (some x) none := by
    have hsr : s(some r, (none : Option V)) ∈ S := by
      rw [← hS_eq]; refine Finset.mem_erase.mpr ⟨?_,
        (mem_edgeFinsetClassical _ _).mpr ((mem_coneRoots T r).mp (coneRoot_mem_coneRoots T x))⟩
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hne (Option.some.inj h1)
      · cases h1
    have hadj : Hs.Adj (some r) none := ⟨hsr, Option.some_ne_none r⟩
    exact (hS_eq ▸ lift_walk_avoid_none T y p hp).trans hadj.reachable
  have hHx : ∀ {a b : Option V}
      (q : (fromEdgeSet ((insert s(some x, none) S : Finset (Sym2 (Option V))) :
        Set (Sym2 (Option V)))).Walk a b),
      Hs.Reachable a b := fun q ↦ by
    induction q with
    | nil => exact Reachable.rfl
    | @cons a b c hab q ih =>
      rcases Finset.mem_insert.mp hab.1 with heq | heS
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxr.trans ih
        · exact hxr.symm.trans ih
      · have hadj : Hs.Adj a b := ⟨heS, hab.ne⟩; exact hadj.reachable.trans ih
  exact not_reach_erase_apex T y
    ((mem_coneRoots T y).mpr ⟨Finset.mem_insert_self _ _, Option.some_ne_none y⟩)
    (hS_eq.symm ▸ hHx (hTx.connected (some y) none).some)

private lemma prod_erase_apex_coneTree {R : Type*} [CommRing R] {G : SimpleGraph V}
    (T : (coneGraph G).SpanningTree) {w : V → V → R} (hw : ∀ i j, w i j = w j i)
    (d : V → R) (y : V) :
    ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none),
      sym2Weight (coneWeight w d) e =
      (∏ j ∈ (coneRoots T).erase y, d j) *
        (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) := by
  classical
  have hpart : T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) =
      (coneForest T).edgeFinsetClassical.image (Sym2.map Option.some) ∪
      ((coneRoots T).erase y).image (fun i : V ↦ s(some i, (none : Option V))) := by
    rw [edgeFinsetClassical_eq_edgeFinset, edgeFinsetClassical_eq_edgeFinset,
      edgeFinset_coneTree_eq_image_union T]
    ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hne, (⟨e', he', rfl⟩ | ⟨i, hi, rfl⟩)⟩
      · exact Or.inl ⟨e', he', rfl⟩
      · exact Or.inr ⟨i, ⟨fun h ↦ hne (congrArg (fun u ↦ s(some u, none)) h), hi⟩, rfl⟩
    · rintro (⟨e', he', rfl⟩ | ⟨i, ⟨hne, hi'⟩, rfl⟩)
      · refine ⟨?_, Or.inl ⟨e', he', rfl⟩⟩
        induction e' using Sym2.ind with | _ a b =>
          simp only [Sym2.map_mk, ne_eq, Sym2.eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      · refine ⟨?_, Or.inr ⟨i, hi', rfl⟩⟩
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hne (Option.some.inj h); cases h]
  have hdisj : Disjoint ((coneForest T).edgeFinsetClassical.image (Sym2.map Option.some))
      (((coneRoots T).erase y).image (fun i : V ↦ s(some i, (none : Option V)))) := by
    rw [edgeFinsetClassical_eq_edgeFinset]
    exact (disjoint_image_coneForest_coneRoots T).mono_right
      (Finset.image_subset_image (Finset.erase_subset y _))
  rw [hpart, Finset.prod_union hdisj, mul_comm,
    Finset.prod_image (fun _ _ _ _ h ↦ Sym2.map.injective (Option.some_injective V) h),
    Finset.prod_image (fun a _ b _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Option.some.inj h1; cases h1])]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [sym2Weight_mk_of_symm (coneWeight_symm hw d), coneWeight_some_none]
  · exact Finset.prod_congr rfl fun e _ ↦ sym2Weight_map_some (coneWeight_symm hw d) e

/-- **Chaiken–Abdesselam Single-Cofactor Identity (grounded Laplacian form)**: over any
commutative ring `R`, `(groundedLapMatrix G w d).adjugate x y` equals the sum over
`T ∈ forestConnectedRootTrees G x y` (where `coneRoot T x = y`) of
`(∏ j ∈ (coneRoots T).erase y, d j) * ∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e`. -/
theorem adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees
    {R : Type*} [CommRing R] (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (d : V → R) (x y : V) :
    (groundedLapMatrix G w d).adjugate x y =
      ∑ T ∈ forestConnectedRootTrees G x y,
        (∏ j ∈ (coneRoots T).erase y, d j) *
          (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) := by
  classical
  let σ : Equiv.Perm V := Equiv.swap x y
  have hσ_sq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  let M := groundedLapMatrix G w d
  let Msub : Matrix {i : V // i ≠ y} {i : V // i ≠ y} R := M.submatrix Subtype.val (fun j ↦ σ j.val)
  have hMsub_det : Msub.det = ((Equiv.Perm.sign σ : ℤ) : R) * M.adjugate x y := by
    have hupd : (M.submatrix id σ).updateRow y (Pi.single y 1) =
        (M.updateRow y (Pi.single x 1)).submatrix id σ := by
      ext i j; by_cases hi : i = y
      · simp only [hi, updateRow_self, submatrix_apply, id_eq, Pi.single_apply]
        have : j = y ↔ σ j = x :=
          ⟨fun h ↦ h ▸ Equiv.swap_apply_right x y,
            fun h ↦ σ.injective (h.trans (Equiv.swap_apply_right x y).symm)⟩
        simp [this]
      · simp [updateRow_ne hi]
    have hrow := det_col_single ((M.submatrix id σ).updateRow y (Pi.single y 1))ᵀ
      y (fun i ↦ by simp [Pi.single_apply])
    rw [det_transpose] at hrow
    have hsub_eq : (((M.submatrix id σ).updateRow y (Pi.single y 1))ᵀ.submatrix
        (Subtype.val : {i : V // i ≠ y} → V) Subtype.val) = Msubᵀ := by
      ext i j; simp [Msub, updateRow_ne j.property]
    rw [hsub_eq, det_transpose, hupd] at hrow
    rw [← hrow, Matrix.adjugate_apply, ← det_transpose, transpose_submatrix,
      det_permute σ (M.updateRow y (Pi.single x 1))ᵀ, det_transpose]
  have hMsub_fac : Msub = ((incMat V R).submatrix Subtype.val id) * Matrix.diagonal (coneEW G w d) *
      ((incMat V R).submatrix (fun j : {i : V // i ≠ y} ↦ σ j.val) id)ᵀ := by
    have hfac := groundedLapMatrix_factor G hw d
    ext i j; change groundedLapMatrix G w d i.val (σ j.val) = _; rw [hfac]; simp [Matrix.mul_apply]
  have hcard_sub : Fintype.card {i : V // i ≠ y} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl]; have : Fintype.card {i : V // i = y} = 1 := by simp
    omega
  have hCB := det_mul_diag_mul_t ((incMat V R).submatrix Subtype.val id)
    ((incMat V R).submatrix (fun j : {i : V // i ≠ y} ↦ σ j.val) id) (coneEW G w d)
  rw [← hMsub_fac, hMsub_det] at hCB
  let P := fun S : Finset (Sym2 (Option V)) ↦
    s(some y, (none : Option V)) ∉ S ∧ s(some x, (none : Option V)) ∉ S ∧
    (fromEdgeSet ((insert s(some y, (none : Option V)) S : Finset _) :
      Set (Sym2 (Option V)))).IsTree ∧
    (fromEdgeSet ((insert s(some x, (none : Option V)) S : Finset _) :
      Set (Sym2 (Option V)))).IsTree
  have hpair : ∀ (S : Finset (Sym2 (Option V))) (hSsub : S ⊆ (coneGraph G).edgeFinsetClassical)
      (ψ : {j : V // j ≠ y} ≃ S),
      let Cy : Matrix V V ℤ := Matrix.of fun i j ↦
        if hj : j = y then deltaVec (some y) i else incCol (ψ ⟨j, hj⟩).val i
      let Cx : Matrix V V ℤ := Matrix.of fun i j ↦
        if hj : j = y then deltaVec (some x) i else incCol (ψ ⟨j, hj⟩).val i
      (P S → Cy.det * Cx.det = 1) ∧ (¬P S → Cy.det * Cx.det = 0) := by
    intro S hSsub ψ Cy Cx; refine ⟨fun ⟨hny, _, hTy, hTx⟩ ↦ ?_, fun hnc ↦ ?_⟩
    · let T : (coneGraph G).SpanningTree :=
        ⟨fromEdgeSet ((insert s(some y, (none : Option V)) S : Finset _) :
          Set (Sym2 (Option V))), le_of_insert_apex S hSsub y, hTy⟩
      have hTmem := forestConn_of_trees S hSsub x y hny hTy hTx
      have hS_eq : T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) = S := by
        rw [edgeFinset_insert_apex G S hSsub y, Finset.erase_insert hny]
      obtain ⟨q, hq⟩ := (isForestConnected_iff_exists_walk_notMem_none T y x).mp
        ((mem_forestConnectedRootTrees G x y T).mp hTmem).2.symm
      let Hs := fromEdgeSet (S : Set (Sym2 (Option V)))
      have hreach : Hs.Reachable (some y) (some x) := by
        have h := lift_walk_avoid_none T y q hq; rw [hS_eq] at h; exact h
      obtain ⟨p⟩ := hreach
      let ψ' : {j : V // j ≠ y} ≃ Hs.edgeSet :=
        ψ.trans (Set.equivOfEq (fromEdgeSet_eq_of_sub G S hSsub).symm)
      let c : V → ℤ := fun j ↦ if hj : j = y then 1 else walkVec ψ' p ⟨j, hj⟩
      have hupd : Cy.updateCol y (fun i ↦ ∑ j : V, (c j) • Cy i j) = Cx := by
        ext i j; by_cases hj : j = y
        · simp only [hj, updateCol_self]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
          have h1 : (c y) • Cy i y = deltaVec (some y) i := by simp [c, Cy]
          have h2 : (∑ k ∈ Finset.univ.erase y, (c k) • Cy i k) =
              ∑ k : {j : V // j ≠ y}, walkVec ψ' p k * incCol (ψ' k).val i := by
            rw [Finset.sum_subtype (p := (· ≠ y)) (Finset.univ.erase y) (by simp)]
            exact Finset.sum_congr rfl fun k _ ↦ by
              simp only [c, Cy, k.property, ↓reduceDIte, of_apply, smul_eq_mul]; rfl
          rw [h1, h2, sum_walkVec_mul_incCol ψ' p i]; simp [Cx]
        · rw [updateCol_ne hj]; simp [Cy, Cx, hj]
      have hCyCx : Cx.det = Cy.det := by
        have h := Matrix.det_updateCol_sum Cy y c; rw [hupd] at h; simpa [c] using h
      rw [hCyCx, ← sq]; exact (det_single_dichotomy G S hSsub y y ψ hny).1 hTy
    · by_cases hny : s(some y, (none : Option V)) ∈ S
      · rw [det_single_zero_of_mem S y y ψ hny, zero_mul]
      · by_cases hnx : s(some x, (none : Option V)) ∈ S
        · rw [det_single_zero_of_mem S x y ψ hnx, mul_zero]
        · by_cases hTy :
              (fromEdgeSet ((insert s(some y, (none : Option V)) S : Finset _) :
                Set (Sym2 (Option V)))).IsTree
          · rw [(det_single_dichotomy G S hSsub x y ψ hnx).2 (fun hTx ↦ hnc ⟨hny, hnx, hTy, hTx⟩),
              mul_zero]
          · rw [(det_single_dichotomy G S hSsub y y ψ hny).2 hTy, zero_mul]
  have hmain : M.adjugate x y =
      ∑ S ∈ ((coneGraph G).edgeFinsetClassical.powersetCard (Fintype.card V - 1)).filter P,
        ∏ e ∈ S, sym2Weight (coneWeight w d) e := by
    have h1 := congrArg (((Equiv.Perm.sign σ : ℤ) : R) * ·) hCB
    rw [← mul_assoc, hσ_sq, one_mul] at h1; rw [h1, Finset.mul_sum,
      ← Finset.sum_subset (Finset.powersetCard_mono (s := (coneGraph G).edgeFinsetClassical)
        (Finset.subset_univ _))]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr (by rw [hcard_sub]) fun S hS ↦ ?_
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hSc : S.card = Fintype.card {i : V // i ≠ y} := hScard.trans hcard_sub.symm
      simp only [hSc, ↓reduceDIte]
      let ψ : {i : V // i ≠ y} ≃ S := Fintype.equivOfCardEq (by simp [hSc])
      let Cy : Matrix V V ℤ := Matrix.of fun i j ↦
        if hj : j = y then deltaVec (some y) i else incCol (ψ ⟨j, hj⟩).val i
      let Cx : Matrix V V ℤ := Matrix.of fun i j ↦
        if hj : j = y then deltaVec (some x) i else incCol (ψ ⟨j, hj⟩).val i
      have hBy : (((incMat V R).submatrix (Subtype.val : {i : V // i ≠ y} → V) id).submatrix id
          (fun i ↦ (ψ i).val)).det = (Cy.det : R) := by
        have ha := det_col_single Cy y (fun i ↦ by simp [Cy, deltaVec_some])
        have hb : ((incMat V R).submatrix (Subtype.val : {i : V // i ≠ y} → V) id).submatrix id
            (fun i ↦ (ψ i).val) =
            (Cy.submatrix (Subtype.val : {i : V // i ≠ y} → V) Subtype.val).map
              (fun a : ℤ ↦ (a : R)) := by
          ext i j; simp [incMat, Cy, j.property]
        rw [hb, ← Int.cast_det, ← ha]
      have hBx : (((incMat V R).submatrix (fun j : {i : V // i ≠ y} ↦ σ j.val) id).submatrix id
          (fun i ↦ (ψ i).val)).det = ((Equiv.Perm.sign σ : ℤ) : R) * (Cx.det : R) := by
        have hcol : ∀ i, (Cx.submatrix σ id) i y = if i = y then 1 else 0 := fun i ↦ by
          simp only [submatrix_apply, id_eq, Cx, of_apply, dite_true, deltaVec_some]
          have : σ i = x ↔ i = y :=
            ⟨fun h ↦ σ.injective (h.trans (Equiv.swap_apply_right x y).symm),
              fun h ↦ h ▸ Equiv.swap_apply_right x y⟩
          simp [this]
        have ha := det_col_single (Cx.submatrix σ id) y hcol
        have hb : ((incMat V R).submatrix (fun j : {i : V // i ≠ y} ↦ σ j.val) id).submatrix id
            (fun i ↦ (ψ i).val) =
            ((Cx.submatrix σ id).submatrix Subtype.val Subtype.val).map (fun a : ℤ ↦ (a : R)) := by
          ext i j; simp [incMat, Cx, j.property]
        rw [hb, ← Int.cast_det, ← ha, det_permute σ Cx]; simp
      have hprod : (∏ e ∈ S, coneEW G w d e) = ∏ e ∈ S, sym2Weight (coneWeight w d) e :=
        Finset.prod_congr rfl fun e he ↦ by
          simp [coneEW, (mem_edgeFinsetClassical _ _).mp (hSsub he)]
      rw [hprod, hBy, hBx, show ((Equiv.Perm.sign σ : ℤ) : R) *
          ((∏ e ∈ S, sym2Weight (coneWeight w d) e) *
            ((Cy.det : R) * (((Equiv.Perm.sign σ : ℤ) : R) * (Cx.det : R)))) =
          (∏ e ∈ S, sym2Weight (coneWeight w d) e) * ((Cy.det * Cx.det : ℤ) : R) by
        rw [Int.cast_mul, show ((Equiv.Perm.sign σ : ℤ) : R) *
            ((∏ e ∈ S, sym2Weight (coneWeight w d) e) *
              ((Cy.det : R) * (((Equiv.Perm.sign σ : ℤ) : R) * (Cx.det : R)))) =
            (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) *
              ((∏ e ∈ S, sym2Weight (coneWeight w d) e) * ((Cy.det : R) * (Cx.det : R))) by ring,
          hσ_sq, one_mul]]
      by_cases hP : P S
      · rw [(hpair S hSsub ψ).1 hP, Int.cast_one, mul_one]
        exact (ite_eq_left_iff.mpr fun hn ↦ absurd hP hn).symm
      · rw [(hpair S hSsub ψ).2 hP, Int.cast_zero, mul_zero]
        exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp hP).symm
    · intro S hS hnot
      have hcard : S.card = Fintype.card {i : V // i ≠ y} := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨e, heS, heG⟩ := Finset.not_subset.mp
        (fun h ↦ hnot (Finset.mem_powersetCard.mpr ⟨h, hcard⟩))
      have he0 : coneEW G w d e = 0 := by
        simp [coneEW,
          show e ∉ (coneGraph G).edgeSet from fun h ↦ heG ((mem_edgeFinsetClassical _ _).mpr h)]
      simp only [hcard, ↓reduceDIte, Finset.prod_eq_zero heS he0, zero_mul, mul_zero]
  rw [hmain]; symm
  refine Finset.sum_bij (fun T _ ↦ T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none))
    ?_ ?_ ?_ (fun T _ ↦ (prod_erase_apex_coneTree T hw d y).symm)
  · intro T hT
    have hy_mem : s(some y, (none : Option V)) ∈ T.toSimpleGraph.edgeFinsetClassical :=
      (mem_edgeFinsetClassical _ _).mpr
        ((mem_coneRoots T y).mp ((mem_forestConnectedRootTrees G x y T).mp hT).1)
    have hcardT := card_edgeFinsetClassical_spanningTree T; rw [Fintype.card_option] at hcardT
    have hnotx : s(some x, (none : Option V)) ∉
        T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none) := fun hxS ↦ by
      have hxy : x ≠ y := fun h ↦ Finset.notMem_erase _ _ (h ▸ hxS)
      have hx_r : x ∈ coneRoots T :=
        (mem_coneRoots T x).mpr ((mem_edgeFinsetClassical _ _).mp (Finset.mem_of_mem_erase hxS))
      exact hxy ((coneRoot_eq_self_of_mem ((mem_coneRoots T x).mp hx_r)).symm.trans
        ((mem_forestConnectedRootTrees_iff_coneRoot_eq G x y T).mp hT))
    let S := T.toSimpleGraph.edgeFinsetClassical.erase s(some y, none)
    have hSsub : S ⊆ (coneGraph G).edgeFinsetClassical := fun e he ↦
      (mem_edgeFinsetClassical _ _).mpr
        (edgeSet_mono T.le ((mem_edgeFinsetClassical _ _).mp (Finset.mem_of_mem_erase he)))
    have hconn_x : (fromEdgeSet ((insert s(some x, (none : Option V)) S : Finset _) :
        Set (Sym2 (Option V)))).Connected := by
      let Hx := fromEdgeSet ((insert s(some x, (none : Option V)) S : Finset _) :
        Set (Sym2 (Option V)))
      have hle : fromEdgeSet (S : Set (Sym2 (Option V))) ≤ Hx :=
        fun _ _ hab ↦ ⟨Finset.mem_insert_of_mem hab.1, hab.2⟩
      obtain ⟨p, hp⟩ := (isForestConnected_iff_exists_walk_notMem_none T x y).mp
        ((mem_forestConnectedRootTrees G x y T).mp hT).2
      have hxn : Hx.Adj (some x) none := ⟨Finset.mem_insert_self _ _, Option.some_ne_none x⟩
      have hyn : Hx.Reachable (some y) none :=
        ((lift_walk_avoid_none T y p hp).mono hle).symm.trans hxn.reachable
      refine ⟨fun u v ↦ ?_⟩
      have hr : ∀ {a b : Option V} (q : T.toSimpleGraph.Walk a b), Hx.Reachable a b := fun q ↦ by
        induction q with
        | nil => exact Reachable.rfl
        | @cons a b c hab q ih =>
          by_cases hne : s(a, b) = s(some y, none)
          · rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hyn.trans ih
            · exact hyn.symm.trans ih
          · have hadj : (fromEdgeSet (S : Set (Sym2 (Option V)))).Adj a b :=
              ⟨Finset.mem_erase.mpr ⟨hne, (mem_edgeFinsetClassical _ _).mpr hab⟩, hab.ne⟩
            exact (hle hadj).reachable.trans ih
      exact hr (T.isTree.connected u v).some
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨hSsub, by rw [Finset.card_erase_of_mem hy_mem]; omega⟩, Finset.notMem_erase _ _, hnotx,
      ?_, ?_⟩
    · rw [Finset.insert_erase hy_mem, coe_edgeFinsetClassical, fromEdgeSet_edgeSet]; exact T.isTree
    · rw [isTree_iff_connected_and_card]; refine ⟨hconn_x, ?_⟩
      have hedge := fromEdgeSet_eq_of_sub G _ (insert_apex_sub G S hSsub x)
      have hposT : 0 < T.toSimpleGraph.edgeFinsetClassical.card :=
        Finset.card_pos.mpr ⟨s(some y, none), hy_mem⟩
      rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnotx,
        show S.card = T.toSimpleGraph.edgeFinsetClassical.card - 1 from
          Finset.card_erase_of_mem hy_mem,
        Nat.card_eq_fintype_card, Fintype.card_option]
      omega
  · intro T₁ hT₁ T₂ hT₂ heq
    have hy₁ : s(some y, (none : Option V)) ∈ T₁.toSimpleGraph.edgeFinsetClassical :=
      (mem_edgeFinsetClassical _ _).mpr
        ((mem_coneRoots T₁ y).mp ((mem_forestConnectedRootTrees G x y T₁).mp hT₁).1)
    have hy₂ : s(some y, (none : Option V)) ∈ T₂.toSimpleGraph.edgeFinsetClassical :=
      (mem_edgeFinsetClassical _ _).mpr
        ((mem_coneRoots T₂ y).mp ((mem_forestConnectedRootTrees G x y T₂).mp hT₂).1)
    have hE : T₁.toSimpleGraph.edgeFinsetClassical = T₂.toSimpleGraph.edgeFinsetClassical := by
      rw [← Finset.insert_erase hy₁, ← Finset.insert_erase hy₂, heq]
    refine SpanningTree.ext (edgeSet_injective ?_)
    rw [← coe_edgeFinsetClassical, ← coe_edgeFinsetClassical, hE]
  · intro S hS
    obtain ⟨hSp, hny, -, hTy, hTx⟩ := Finset.mem_filter.mp hS
    have hSsub := (Finset.mem_powersetCard.mp hSp).1
    refine ⟨⟨fromEdgeSet ((insert s(some y, (none : Option V)) S : Finset _) :
      Set (Sym2 (Option V))), le_of_insert_apex S hSsub y, hTy⟩,
      forestConn_of_trees S hSsub x y hny hTy hTx, ?_⟩
    rw [edgeFinset_insert_apex G S hSsub y, Finset.erase_insert hny]

/-- Swapped form of `adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees`: sums over
`T ∈ forestConnectedRootTrees G y x` (`coneRoot T y = x`, erasing root `x`). -/
theorem adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees_swap
    {R : Type*} [CommRing R] (G : SimpleGraph V) {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (d : V → R) (x y : V) :
    (groundedLapMatrix G w d).adjugate x y =
      ∑ T ∈ forestConnectedRootTrees G y x,
        (∏ j ∈ (coneRoots T).erase x, d j) *
          (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e) := by
  have hsymm := (isSymm_groundedLapMatrix G hw d).adjugate
  rw [show (groundedLapMatrix G w d).adjugate x y = (groundedLapMatrix G w d).adjugate y x from
    by simpa [transpose_apply] using congrFun (congrFun hsymm.eq y) x]
  exact adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees G hw d y x

/-- **Chaiken–Abdesselam Single-Cofactor Identity for symmetric `G`-supported matrices**. -/
theorem adjugate_eq_sum_forestConnectedRootTrees {R : Type*} [CommRing R] (G : SimpleGraph V)
    {M : Matrix V V R} (hM : M.IsSymm) (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → M i j = 0)
    (x y : V) :
    M.adjugate x y =
      ∑ T ∈ forestConnectedRootTrees G x y,
        (∏ j ∈ (coneRoots T).erase y, ∑ i : V, M i j) *
          (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight (fun i j ↦ -M i j) e) := by
  have hw : ∀ i j, (-M i j) = (-M j i) := fun i j ↦
    congrArg Neg.neg (by simpa [transpose_apply] using congrFun (congrFun hM.eq j) i)
  conv_lhs => rw [eq_groundedLapMatrix_of_support G hsupp]
  exact adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees G hw (fun j ↦ ∑ i : V, M i j) x y

/-- **Swapped Chaiken–Abdesselam Single-Cofactor Identity** (`forestConnectedRootTrees G y x`). -/
theorem adjugate_eq_sum_forestConnectedRootTrees_swap {R : Type*} [CommRing R] (G : SimpleGraph V)
    {M : Matrix V V R} (hM : M.IsSymm) (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → M i j = 0)
    (x y : V) :
    M.adjugate x y =
      ∑ T ∈ forestConnectedRootTrees G y x,
        (∏ j ∈ (coneRoots T).erase x, ∑ i : V, M i j) *
          (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight (fun i j ↦ -M i j) e) := by
  rw [show M.adjugate x y = M.adjugate y x from
    by simpa [transpose_apply] using congrFun (congrFun hM.adjugate.eq y) x]
  exact adjugate_eq_sum_forestConnectedRootTrees G hM hsupp y x

/-- **Classical Unpinned Kirchhoff Matrix-Tree Theorem**: over any commutative ring `R`, every
cofactor `(weightedLapMatrix G w).adjugate x y` equals the spanning-tree sum of `G`. -/
theorem adjugate_weightedLapMatrix_eq_sum_spanningTree {R : Type*} [CommRing R]
    (G : SimpleGraph V) {w : V → V → R} (hw : ∀ i j, w i j = w j i) (x y : V) :
    (weightedLapMatrix G w).adjugate x y =
      ∑ F : G.SpanningTree, ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, sym2Weight w e := by
  classical
  have hzero : weightedLapMatrix G w = groundedLapMatrix G w 0 := by simp [groundedLapMatrix_def]
  rw [hzero, adjugate_groundedLapMatrix_eq_sum_forestConnectedRootTrees G hw 0 x y]
  have hfilter :
      (∑ T ∈ forestConnectedRootTrees G x y,
        (∏ j ∈ (coneRoots T).erase y, (0 : V → R) j) *
          (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e)) =
      ∑ T ∈ (forestConnectedRootTrees G x y).filter (fun T ↦ coneRootSet T = {y}),
        ∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight w e := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hy : y ∈ coneRoots T := ((mem_forestConnectedRootTrees G x y T).mp hT).1
    by_cases heq : coneRootSet T = {y}
    · have hempty : (coneRoots T).erase y = ∅ := by
        rw [Finset.erase_eq_empty_iff]; right; ext j
        rw [Finset.mem_singleton, mem_coneRoots, ← mem_coneRootSet, heq, Set.mem_singleton_iff]
      simp [heq, hempty]
    · have hne : ((coneRoots T).erase y).Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        apply heq; ext j; rw [Set.mem_singleton_iff, mem_coneRootSet, ← mem_coneRoots]
        exact ⟨fun hj ↦ by_contra fun hjy ↦
          Finset.notMem_empty j (h ▸ Finset.mem_erase.mpr ⟨hjy, hj⟩), fun h ↦ h ▸ hy⟩
      obtain ⟨j₀, hj₀⟩ := hne
      simp only [heq, ↓reduceIte, Pi.zero_apply]; rw [Finset.prod_eq_zero hj₀ rfl, zero_mul]
  rw [hfilter]
  refine Finset.sum_bij
    (fun T hT ↦ coneSingleRootEquivSpanningTree G y ⟨T, (Finset.mem_filter.mp hT).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ by simp [coneSingleRootEquivSpanningTree_apply])
  · intro _ _ _ _ heq
    exact congrArg Subtype.val ((coneSingleRootEquivSpanningTree G y).injective heq)
  · intro F _; let T := (coneSingleRootEquivSpanningTree G y).symm F
    refine ⟨T.val, ?_, (coneSingleRootEquivSpanningTree G y).apply_symm_apply F⟩
    rw [Finset.mem_filter, mem_forestConnectedRootTrees_iff_coneRoot_eq]
    have hr := coneRoot_mem_coneRootSet T.val x; rw [T.property, Set.mem_singleton_iff] at hr
    exact ⟨hr, T.property⟩
end SingleCofactor

/-! ### Order-Preserving Deleted Minor Signs (`ordRank`, `eraseOrderEmb`) -/

section DeletedMinors
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The 0-based position (rank) of `x` in a finite linearly ordered type `V`. -/
def ordRank (x : V) : ℕ := (Finset.univ.filter (· < x)).card
/-- Definitional expansion of `SimpleGraph.ordRank`. -/
theorem ordRank_def (x : V) : ordRank x = (Finset.univ.filter (· < x)).card := rfl
/-- `ordRank x` is strictly less than `Fintype.card V`. -/
theorem ordRank_lt_card (x : V) : ordRank x < Fintype.card V := by
  rw [ordRank_def, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
    have hm : x ∈ Finset.univ.filter (· < x) := by rw [h]; exact Finset.mem_univ x
    exact lt_irrefl x (Finset.mem_filter.mp hm).2⟩)
/-- On `Fin n`, `ordRank x` equals `x.val`. -/
@[simp] theorem ordRank_fin {n : ℕ} (x : Fin n) : ordRank x = x.val := by
  rw [ordRank_def, show Finset.univ.filter (· < x) = Finset.Iio x by ext a; simp, Fin.card_Iio]
/-- `ordRank x` equals the value of `x` under `Fintype.orderIsoFinOfCardEq`. -/
theorem ordRank_eq_orderIsoFin {n : ℕ} (hn : Fintype.card V = n) (x : V) :
    ordRank x = ((Fintype.orderIsoFinOfCardEq V hn).symm x).val := by
  let e : Fin n ≃o V := Fintype.orderIsoFinOfCardEq V hn
  rw [ordRank_def, ← Fin.card_Iio]
  refine Finset.card_bij (fun a _ ↦ e.symm a) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro a ha; rw [Finset.mem_Iio]; exact e.symm.strictMono (Finset.mem_filter.mp ha).2
  · intro b hb; refine ⟨e b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply b⟩
    exact (e.apply_symm_apply x) ▸ e.strictMono (Finset.mem_Iio.mp hb)

/-- The unique order embedding `Fin (Fintype.card V - 1) ↪o V` omitting `x : V`. -/
def eraseOrderEmb (x : V) : Fin (Fintype.card V - 1) ↪o V :=
  (Finset.univ.erase x).orderEmbOfFin (by simp)
/-- Definitional expansion of `SimpleGraph.eraseOrderEmb`. -/
theorem eraseOrderEmb_def (x : V) :
    eraseOrderEmb x = (Finset.univ.erase x).orderEmbOfFin (by simp) := rfl
/-- `eraseOrderEmb x` never hits `x`. -/
theorem eraseOrderEmb_ne (x : V) (k : Fin (Fintype.card V - 1)) : eraseOrderEmb x k ≠ x :=
  (Finset.mem_erase.mp (Finset.orderEmbOfFin_mem _ _ k)).1
/-- The image of `eraseOrderEmb x` is `Finset.univ.erase x`. -/
@[simp] theorem image_eraseOrderEmb (x : V) :
    Finset.univ.image (eraseOrderEmb x) = Finset.univ.erase x := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, eraseOrderEmb_def]
  constructor
  · rintro ⟨k, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ k
  · intro hv
    have hr := Finset.range_orderEmbOfFin (Finset.univ.erase x)
      (by simp : (Finset.univ.erase x).card = Fintype.card V - 1)
    exact Set.mem_range.mp (hr.symm ▸ Finset.mem_coe.mpr hv)

/-- **Deleted-minor sign identity**: over any commutative ring `R`, the determinant of the minor
deleting row `y` and column `x` equals `(-1)^(ordRank x + ordRank y) * M.adjugate x y`. -/
theorem det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate {R : Type*} [CommRing R]
    (M : Matrix V V R) (x y : V) :
    (M.submatrix (eraseOrderEmb y) (eraseOrderEmb x)).det =
      (-1 : R) ^ (ordRank x + ordRank y) * M.adjugate x y := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  let k := Fintype.card V - 1; have hk : Fintype.card V = k + 1 := by omega
  let e : Fin (k + 1) ≃o V := Fintype.orderIsoFinOfCardEq V hk
  have hemb : ∀ z : V, (eraseOrderEmb z : Fin k → V) = e ∘ (e.symm z).succAbove := fun z ↦ by
    have huniq := Finset.orderEmbOfFin_unique' (s := Finset.univ.erase z) (k := k) (by simp [k])
      (f := (e.symm z).succAboveOrderEmb.trans e.toOrderEmbedding)
    exact congrArg DFunLike.coe (huniq fun i ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ Fin.succAbove_ne (e.symm z) i (e.injective (h.trans (e.apply_symm_apply z).symm)),
        Finset.mem_univ _⟩).symm
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) R := M.submatrix e e
  have hadj : M.adjugate x y = A.adjugate (e.symm x) (e.symm y) := by
    have h := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self e.toEquiv M)
      (e.symm x)) (e.symm y)
    simpa [A] using h.symm
  have hsub : M.submatrix (eraseOrderEmb y) (eraseOrderEmb x) =
      A.submatrix (e.symm y).succAbove (e.symm x).succAbove := by
    ext i j; simp [A, hemb y, hemb x]
  rw [hsub, hadj, ordRank_eq_orderIsoFin hk x, ordRank_eq_orderIsoFin hk y]
  have hlap : A.adjugate (e.symm x) (e.symm y) =
      (-1 : R) ^ ((e.symm y).val + (e.symm x).val) *
        (A.submatrix (e.symm y).succAbove (e.symm x).succAbove).det := by
    rw [Matrix.adjugate_apply, Matrix.det_succ_row _ (e.symm y),
      Finset.sum_eq_single (e.symm x)]
    · rw [updateRow_self, Pi.single_eq_same, mul_one]; congr 2; ext i j
      exact congrFun (updateRow_ne (Fin.succAbove_ne (e.symm y) i)) ((e.symm x).succAbove j)
    · intro j _ hj; rw [updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hlap, add_comm (e.symm y).val (e.symm x).val, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **Signed deleted-minor form of the Chaiken–Abdesselam single-cofactor identity**. -/
theorem det_submatrix_eraseOrderEmb_symm {R : Type*} [CommRing R] (G : SimpleGraph V)
    {M : Matrix V V R} (hM : M.IsSymm) (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → M i j = 0)
    (x y : V) :
    (M.submatrix (eraseOrderEmb y) (eraseOrderEmb x)).det =
      (-1 : R) ^ (ordRank x + ordRank y) *
        ∑ T ∈ forestConnectedRootTrees G x y,
          (∏ j ∈ (coneRoots T).erase y, ∑ i : V, M i j) *
            (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight (fun i j ↦ -M i j) e) := by
  rw [det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    adjugate_eq_sum_forestConnectedRootTrees G hM hsupp x y]

/-- **Swapped signed deleted-minor form** (`forestConnectedRootTrees G y x`, erasing root `x`). -/
theorem det_submatrix_eraseOrderEmb_symm_swap {R : Type*} [CommRing R] (G : SimpleGraph V)
    {M : Matrix V V R} (hM : M.IsSymm) (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → M i j = 0)
    (x y : V) :
    (M.submatrix (eraseOrderEmb y) (eraseOrderEmb x)).det =
      (-1 : R) ^ (ordRank x + ordRank y) *
        ∑ T ∈ forestConnectedRootTrees G y x,
          (∏ j ∈ (coneRoots T).erase x, ∑ i : V, M i j) *
            (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight (fun i j ↦ -M i j) e) := by
  rw [det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    adjugate_eq_sum_forestConnectedRootTrees_swap G hM hsupp x y]
end DeletedMinors

/-! ### Non-Vacuity and Concrete Verification Witnesses -/

section Witnesses

/-- Concrete `Fin 2` complete-graph (`⊤`) witness over `ℤ`. -/
theorem witness_laplacian_fin_two_int (a d₀ d₁ : ℤ) :
    let w : Fin 2 → Fin 2 → ℤ := fun _ _ ↦ a
    let M := groundedLapMatrix (⊤ : SimpleGraph (Fin 2)) w ![d₀, d₁]
    M.det = d₀ * d₁ + a * d₀ + a * d₁ ∧ M.adjugate 0 1 = a ∧ M.adjugate 0 0 = d₁ + a ∧
    (M.submatrix (eraseOrderEmb (1 : Fin 2)) (eraseOrderEmb (0 : Fin 2))).det = -a ∧
    (∑ T ∈ forestConnectedRootTrees (⊤ : SimpleGraph (Fin 2)) 0 1,
      (∏ j ∈ (coneRoots T).erase 1, ∑ i : Fin 2, M i j) *
        (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight (fun i j ↦ -M i j) e)) = a := by
  intro w M
  have hM : M = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then d₀ + a else d₁ + a) else -a := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, groundedLapMatrix_def, weightedLapMatrix_def, w, Fin.sum_univ_two, add_comm]
  have hdet : M.det = d₀ * d₁ + a * d₀ + a * d₁ := by rw [hM, Matrix.det_fin_two]; simp; ring
  have hadj01 : M.adjugate 0 1 = a := by rw [hM, Matrix.adjugate_fin_two]; simp
  have hadj00 : M.adjugate 0 0 = d₁ + a := by rw [hM, Matrix.adjugate_fin_two]; simp
  have hminor : (M.submatrix (eraseOrderEmb (1 : Fin 2)) (eraseOrderEmb (0 : Fin 2))).det = -a := by
    rw [det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate, ordRank_fin, ordRank_fin, hadj01]; simp
  exact ⟨hdet, hadj01, hadj00, hminor, (adjugate_eq_sum_forestConnectedRootTrees
    (⊤ : SimpleGraph (Fin 2)) (isSymm_groundedLapMatrix _ (w := w) (fun _ _ ↦ rfl) ![d₀, d₁])
    (fun _ _ hij h ↦ absurd hij h) 0 1).symm.trans hadj01⟩

/-- Concrete `Fin 2` empty-graph (`⊥`) negative witness over `ℤ`. -/
theorem witness_laplacian_fin_two_bot_int (a d₀ d₁ : ℤ) :
    let M := groundedLapMatrix (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ a) ![d₀, d₁]
    M.det = d₀ * d₁ ∧ M.adjugate 0 1 = 0 ∧
    (weightedLapMatrix (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ a)).adjugate 0 1 = 0 := by
  intro M
  have hM : M = Matrix.diagonal ![d₀, d₁] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, groundedLapMatrix_def, weightedLapMatrix_def]
  have hL : weightedLapMatrix (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ a) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weightedLapMatrix_def]
  exact ⟨by rw [hM, Matrix.det_fin_two]; simp, by rw [hM, Matrix.adjugate_fin_two]; simp,
    by rw [hL]; simp⟩

/-- Concrete `Fin 2` complete-graph witness over `ℝ` (`w = 3`, `d = ![2, 5]`). -/
theorem witness_laplacian_fin_two_real :
    let M := groundedLapMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (3 : ℝ)) ![(2 : ℝ), 5]
    M.det = 31 ∧ M.adjugate 0 1 = 3 ∧
    (M.submatrix (eraseOrderEmb (1 : Fin 2)) (eraseOrderEmb (0 : Fin 2))).det = -3 := by
  intro M
  have hM : M = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (5 : ℝ) else 8) else -3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, groundedLapMatrix_def, weightedLapMatrix_def, Fin.sum_univ_two] <;> norm_num
  have hadj : M.adjugate 0 1 = 3 := by rw [hM, Matrix.adjugate_fin_two]; simp
  refine ⟨by rw [hM, Matrix.det_fin_two]; simp; norm_num, hadj, ?_⟩
  rw [det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate, ordRank_fin, ordRank_fin, hadj]; simp

/-- Concrete `Fin 3` path graph $P_3$ (`0 — 1 — 2`) witness over `ℤ`. -/
theorem witness_laplacian_fin_three_path_int (w₀₁ w₁₂ d₀ d₁ d₂ : ℤ) :
    let P3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
    let w : Fin 3 → Fin 3 → ℤ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then w₀₁
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then w₁₂ else 0
    let M := groundedLapMatrix P3 w ![d₀, d₁, d₂]
    M.adjugate 0 2 = w₀₁ * w₁₂ ∧
    (M.submatrix (eraseOrderEmb (2 : Fin 3)) (eraseOrderEmb (0 : Fin 3))).det = w₀₁ * w₁₂ ∧
    (∑ T ∈ forestConnectedRootTrees P3 0 2,
      (∏ j ∈ (coneRoots T).erase 2, ∑ i : Fin 3, M i j) *
        (∏ e ∈ (coneForest T).edgeFinsetClassical, sym2Weight (fun i j ↦ -M i j) e)) =
      w₀₁ * w₁₂ := by
  intro P3 w M
  have hM : ∀ i j : Fin 3, M i j =
      if i = 0 ∧ j = 0 then d₀ + w₀₁ else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -w₀₁
      else if i = 1 ∧ j = 1 then d₁ + w₀₁ + w₁₂
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -w₁₂
      else if i = 2 ∧ j = 2 then d₂ + w₁₂ else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [M, P3, w, groundedLapMatrix_def, weightedLapMatrix_def, Fin.sum_univ_three] <;> ring
  have hw : ∀ i j, w i j = w j i := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w]
  have hadj02 : M.adjugate 0 2 = w₀₁ * w₁₂ := by
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, hM]
  have hsupp : ∀ i j : Fin 3, i ≠ j → ¬P3.Adj i j → M i j = 0 := fun i j hij h ↦ by
    change groundedLapMatrix P3 w ![d₀, d₁, d₂] i j = 0
    rw [groundedLapMatrix_apply_of_ne P3 _ _ hij, weightedLapMatrix_apply_of_not_adj P3 _ hij h]
  have hsum := (adjugate_eq_sum_forestConnectedRootTrees P3
    (isSymm_groundedLapMatrix P3 hw _) hsupp 0 2).symm.trans hadj02
  refine ⟨hadj02, ?_, hsum⟩
  rw [det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate, ordRank_fin, ordRank_fin, hadj02]; simp

/-- Concrete `Fin 3` complete-graph (`⊤`) witness over `ℝ`. -/
theorem witness_laplacian_fin_three_top_real :
    let L := weightedLapMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ (1 : ℝ))
    let M := groundedLapMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ (1 : ℝ)) ![(1 : ℝ), 1, 1]
    L.det = 0 ∧ L.adjugate 0 1 = 3 ∧ M.det = 16 ∧ M.adjugate 0 1 = 4 ∧
    (M.submatrix (eraseOrderEmb (1 : Fin 3)) (eraseOrderEmb (0 : Fin 3))).det = -4 := by
  intro L M
  have hL : ∀ i j : Fin 3, L i j = if i = j then (2 : ℝ) else -1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [L, weightedLapMatrix_def, Fin.sum_univ_three] <;> norm_num
  have hM : ∀ i j : Fin 3, M i j = if i = j then (3 : ℝ) else -1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [M, groundedLapMatrix_def, weightedLapMatrix_def, Fin.sum_univ_three] <;> norm_num
  have hMadj : M.adjugate 0 1 = 4 := by
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, hM]; norm_num
  refine ⟨det_weightedLapMatrix_eq_zero _ _, by
    rw [Matrix.adjugate_apply, Matrix.det_fin_three]; simp [Matrix.updateRow_apply, hL]; norm_num,
    by rw [Matrix.det_fin_three]; simp [hM]; norm_num, hMadj, ?_⟩
  rw [det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate, ordRank_fin, ordRank_fin, hMadj]; simp
end Witnesses
end SimpleGraph
