module

public import PaperLib.Combinatorics.SimpleGraph.PositiveDiscrepancy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Discrepancy Matrix and Degree–Matching Lower Bounds for Positive Discrepancy

This module defines the discrepancy matrix $M(G)$ of a finite simple graph `G` with zero
diagonal and off-diagonal entries $A(G)_{uv} - p(G)$, proves its symmetry, quadratic-form
evaluations on indicator vectors, and upper bounds on $[0, 1]^V$ and $[-1, 1]^V$ in terms of
`SimpleGraph.positiveDiscrepancy`, and derives quantitative lower bounds on
`SimpleGraph.positiveDiscrepancy` via degree deviations and maximal edge matchings, all under
standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.discrepancyMatrix`: the zero-diagonal discrepancy matrix
  $M(G)_{uv} = \mathbf{1}_{u \ne v}(\mathbf{1}_{uv \in E} - p(G))$.

## Main results

- **Matrix API**: `PaperLib.SimpleGraph.discrepancyMatrix_apply`,
  `PaperLib.SimpleGraph.discrepancyMatrix_apply_self`,
  `PaperLib.SimpleGraph.discrepancyMatrix_apply_ne`,
  `PaperLib.SimpleGraph.discrepancyMatrix_transpose`,
  `PaperLib.SimpleGraph.isSymm_discrepancyMatrix`,
  `PaperLib.SimpleGraph.isHermitian_discrepancyMatrix`,
  `PaperLib.SimpleGraph.discrepancyMatrix_diag`,
  `PaperLib.SimpleGraph.abs_discrepancyMatrix_apply_le_one`,
  `PaperLib.SimpleGraph.discrepancyMatrix_ge_neg_globalEdgeDensity`,
  `PaperLib.SimpleGraph.discrepancyMatrix_eq_adjMatrix_sub`.
- **Quadratic forms**: `PaperLib.SimpleGraph.discrepancyMatrix_mulVec_one`,
  `PaperLib.SimpleGraph.one_dotProduct_discrepancyMatrix_mulVec_one`,
  `PaperLib.SimpleGraph.indicator_dotProduct_discrepancyMatrix_mulVec_indicator`,
  `PaperLib.SimpleGraph.dotProduct_discrepancyMatrix_mulVec_le_of_mem_Icc`,
  `PaperLib.SimpleGraph.dotProduct_discrepancyMatrix_mulVec_le_of_abs_le_one`.
- **Lower bounds**: `PaperLib.SimpleGraph.sum_abs_degree_sub_averageDegree_le`,
  `PaperLib.SimpleGraph.high_degree_set_discrepancy_lower`,
  `PaperLib.SimpleGraph.exists_maximal_edge_matching_cover`,
  `PaperLib.SimpleGraph.positiveDiscrepancy_lower_of_bounded_averageDegree`.

## References

* P. Erdős and J. Spencer, *Probabilistic Methods in Combinatorics*, Academic Press, New York
  (1974), Chapter 2.
* E. Räty, B. Sudakov, and I. Tomon, *Positive discrepancy, MaxCut, and eigenvalues of graphs*,
  Trans. Amer. Math. Soc. 379 (2026), 2111–2140.
* Leyou Xu, Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, arXiv:2610.02681
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

variable {V : Type u}

/-! ### 1. Discrepancy Matrix and Basic Properties -/

/-- The *discrepancy matrix* $M(G)$ of a finite simple graph `G` on `V`, with `0` on the
diagonal and `(if G.Adj u v then 1 else 0) - G.globalEdgeDensity` off the diagonal. -/
noncomputable def discrepancyMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = v then 0 else (if G.Adj u v then 1 else 0) - G.globalEdgeDensity

/-- Entrywise evaluation of `PaperLib.SimpleGraph.discrepancyMatrix`. -/
theorem discrepancyMatrix_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    discrepancyMatrix G u v =
      if u = v then 0 else (if G.Adj u v then 1 else 0) - G.globalEdgeDensity := by rfl

/-- Every diagonal entry of `PaperLib.SimpleGraph.discrepancyMatrix` is `0`. -/
@[simp]
theorem discrepancyMatrix_apply_self [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : discrepancyMatrix G v v = 0 := by simp [discrepancyMatrix_apply]

/-- Off-diagonal entrywise evaluation of `PaperLib.SimpleGraph.discrepancyMatrix`. -/
theorem discrepancyMatrix_apply_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : u ≠ v) :
    discrepancyMatrix G u v = (if G.Adj u v then 1 else 0) - G.globalEdgeDensity := by
  simp [discrepancyMatrix_apply, h]

/-- The discrepancy matrix `discrepancyMatrix G` equals its transpose. -/
@[simp]
theorem discrepancyMatrix_transpose [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (discrepancyMatrix G)ᵀ = discrepancyMatrix G := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp [discrepancyMatrix_apply, h, ne_comm.mp h, adj_comm]

/-- The discrepancy matrix `discrepancyMatrix G` is symmetric. -/
theorem isSymm_discrepancyMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (discrepancyMatrix G).IsSymm := discrepancyMatrix_transpose G

/-- The discrepancy matrix `discrepancyMatrix G` is Hermitian. -/
theorem isHermitian_discrepancyMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (discrepancyMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_discrepancyMatrix G)

/-- The diagonal vector of `discrepancyMatrix G` vanishes identically. -/
@[simp]
theorem discrepancyMatrix_diag [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (discrepancyMatrix G).diag = 0 := by ext v; simp

/-- Every entry of `discrepancyMatrix G` has absolute value at most `1`. -/
theorem abs_discrepancyMatrix_apply_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : |discrepancyMatrix G u v| ≤ 1 := by
  have hp0 := G.globalEdgeDensity_nonneg; have hp1 := G.globalEdgeDensity_le_one
  by_cases huv : u = v
  · simp [huv]
  · rw [discrepancyMatrix_apply_ne G huv]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hadj, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hp0]; exact hp1

/-- Every entry of `discrepancyMatrix G` is bounded below by `-G.globalEdgeDensity`. -/
theorem discrepancyMatrix_ge_neg_globalEdgeDensity [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    -G.globalEdgeDensity ≤ discrepancyMatrix G u v := by
  by_cases huv : u = v
  · simp [huv, G.globalEdgeDensity_nonneg]
  · rw [discrepancyMatrix_apply_ne G huv]; by_cases hadj : G.Adj u v <;> simp [hadj]

/-- Decomposition of `discrepancyMatrix G` as
`G.adjMatrix ℝ - G.globalEdgeDensity • (⊤ : SimpleGraph V).adjMatrix ℝ`. -/
theorem discrepancyMatrix_eq_adjMatrix_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    discrepancyMatrix G =
      G.adjMatrix ℝ - G.globalEdgeDensity • (⊤ : SimpleGraph V).adjMatrix ℝ := by
  ext u v; by_cases huv : u = v <;> simp [discrepancyMatrix_apply, huv]

/-! ### 2. Quadratic Forms on Indicators and Hypercubes -/

private lemma indicator_dotProduct_adjMatrix_mulVec_indicator [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    (fun v ↦ if v ∈ U then (1 : ℝ) else 0) ⬝ᵥ
        (H.adjMatrix ℝ *ᵥ fun v ↦ if v ∈ U then 1 else 0) =
      2 * (#(H.induce (U : Set V)).edgeFinset : ℝ) := by
  simp only [dotProduct, adjMatrix_mulVec_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrow (i : (U : Set V)) : #(H.neighborFinset i.val ∩ U) =
      (H.induce (U : Set V)).degree i := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩)
      (fun _ hw ↦ ((H.induce (U : Set V)).mem_neighborFinset i _).mpr
        ((H.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.val, Finset.mem_inter.mpr
        ⟨(H.mem_neighborFinset _ _).mpr (((H.induce (U : Set V)).mem_neighborFinset i w).mp hw),
          w.property⟩, Subtype.ext rfl⟩)
  rw [← Nat.cast_sum, ← Finset.sum_coe_sort U (fun i : V ↦ #(H.neighborFinset i ∩ U))]
  exact_mod_cast (Finset.sum_congr rfl fun (i : U) _ ↦ hrow i).trans
    (H.induce (U : Set V)).sum_degrees_eq_twice_card_edges

/-- When `2 ≤ Fintype.card V`, multiplying `discrepancyMatrix G` by the all-ones vector gives
`(G.degree v : ℝ) - G.averageDegree` at every vertex `v`. -/
theorem discrepancyMatrix_mulVec_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (v : V) :
    (discrepancyMatrix G *ᵥ fun _ ↦ (1 : ℝ)) v = (G.degree v : ℝ) - G.averageDegree := by
  rw [discrepancyMatrix_eq_adjMatrix_sub G, Matrix.sub_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adjMatrix_mulVec_apply, Finset.sum_const,
    nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
    Finset.card_singleton]
  rw [Nat.cast_sub (by omega), Nat.cast_one, G.averageDegree_eq_globalEdgeDensity_mul_sub_one hV]

/-- Evaluating the quadratic form of `discrepancyMatrix G` on the indicator vector of `U` equals
`2 * G.setDiscrepancy U`. -/
theorem indicator_dotProduct_discrepancyMatrix_mulVec_indicator [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (fun v ↦ if v ∈ U then (1 : ℝ) else 0) ⬝ᵥ
        (discrepancyMatrix G *ᵥ fun v ↦ if v ∈ U then 1 else 0) =
      2 * G.setDiscrepancy U := by
  rw [discrepancyMatrix_eq_adjMatrix_sub G, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, indicator_dotProduct_adjMatrix_mulVec_indicator G U,
    indicator_dotProduct_adjMatrix_mulVec_indicator (⊤ : SimpleGraph V) U]
  let isoTop : (⊤ : SimpleGraph V).induce (U : Set V) ≃g (⊤ : SimpleGraph (U : Set V)) :=
    { toEquiv := Equiv.refl _, map_rel_iff' := Subtype.ext_iff.not }
  have htop : #((⊤ : SimpleGraph V).induce (U : Set V)).edgeFinset = (#U).choose 2 := by
    rw [isoTop.card_edgeFinset_eq, card_edgeFinset_top_eq_card_choose_two]; simp
  rw [htop, G.setDiscrepancy_def]; ring

/-- The quadratic form of `discrepancyMatrix G` vanishes on the all-ones vector
unconditionally. -/
theorem one_dotProduct_discrepancyMatrix_mulVec_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (discrepancyMatrix G *ᵥ fun _ ↦ 1) = 0 := by
  simpa using indicator_dotProduct_discrepancyMatrix_mulVec_indicator G Finset.univ

private lemma dotProduct_discrepancyMatrix_mulVec_update [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) (t : ℝ) :
    Function.update x v t ⬝ᵥ (discrepancyMatrix G *ᵥ Function.update x v t) =
      (1 - t) * (Function.update x v 0 ⬝ᵥ (discrepancyMatrix G *ᵥ Function.update x v 0)) +
        t * (Function.update x v 1 ⬝ᵥ (discrepancyMatrix G *ᵥ Function.update x v 1)) := by
  let x₀ := Function.update x v 0; let e : V → ℝ := Pi.single v 1
  have hxt : Function.update x v t = x₀ + t • e := by
    ext u; by_cases huv : u = v <;> simp [x₀, e, huv]
  have hx1 : Function.update x v 1 = x₀ + e := by ext u; by_cases huv : u = v <;> simp [x₀, e, huv]
  have he : e ⬝ᵥ (discrepancyMatrix G *ᵥ e) = 0 := by
    change Pi.single v (1 : ℝ) ⬝ᵥ (discrepancyMatrix G *ᵥ Pi.single v 1) = 0
    rw [Matrix.mulVec_single_one]
    exact Finset.sum_eq_zero fun u _ ↦ by
      by_cases huv : u = v <;> simp [discrepancyMatrix_apply, huv]
  rw [hxt, hx1]
  simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, he, mul_zero, add_zero]; ring

private lemma dotProduct_discrepancyMatrix_mulVec_le_of_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    ∀ x : V → ℝ, (∀ v ∈ s, x v ∈ Set.Icc (0 : ℝ) 1) → (∀ v ∉ s, x v = 0 ∨ x v = 1) →
      x ⬝ᵥ (discrepancyMatrix G *ᵥ x) ≤ 2 * G.positiveDiscrepancy := by
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hx01
    let U : Finset V := Finset.univ.filter fun v ↦ x v = 1
    have hx_eq : x = fun v ↦ if v ∈ U then (1 : ℝ) else 0 := by
      ext v; by_cases hv : x v = 1
      · simp [U, hv]
      · rcases hx01 v (Finset.notMem_empty v) with h0 | h1 <;> [simp [U, h0]; exact absurd h1 hv]
    rw [hx_eq, indicator_dotProduct_discrepancyMatrix_mulVec_indicator G]
    exact mul_le_mul_of_nonneg_left (G.setDiscrepancy_le_positiveDiscrepancy U) (by norm_num)
  | @insert v s hv ih =>
    intro x hxIcc hx01
    have hv_mem : x v ∈ Set.Icc (0 : ℝ) 1 := hxIcc v (Finset.mem_insert_self v s)
    have hupd : ∀ t : ℝ, (t = 0 ∨ t = 1) →
        Function.update x v t ⬝ᵥ (discrepancyMatrix G *ᵥ Function.update x v t) ≤
          2 * G.positiveDiscrepancy := fun t ht ↦ ih (Function.update x v t)
      (fun u hu ↦ by
        rw [Function.update_of_ne (by rintro rfl; exact hv hu)]
        exact hxIcc u (Finset.mem_insert_of_mem hu))
      (fun u hu ↦ by
        by_cases huv : u = v
        · subst huv; simpa using ht
        · rw [Function.update_of_ne huv]
          exact hx01 u (fun hm ↦ hu ((Finset.mem_insert.mp hm).resolve_left huv)))
    have hcalc : Function.update x v (x v) ⬝ᵥ
        (discrepancyMatrix G *ᵥ Function.update x v (x v)) ≤ 2 * G.positiveDiscrepancy := by
      rw [dotProduct_discrepancyMatrix_mulVec_update]
      calc (1 - x v) * _ + x v * _
          ≤ (1 - x v) * (2 * G.positiveDiscrepancy) + x v * (2 * G.positiveDiscrepancy) :=
            add_le_add (mul_le_mul_of_nonneg_left (hupd 0 (Or.inl rfl)) (sub_nonneg.mpr hv_mem.2))
              (mul_le_mul_of_nonneg_left (hupd 1 (Or.inr rfl)) hv_mem.1)
        _ = 2 * G.positiveDiscrepancy := by ring
    simpa [Function.update_eq_self] using hcalc

/-- Upper bound on the discrepancy quadratic form for `[0, 1]`-valued vertex weights:
`x ⬝ᵥ (discrepancyMatrix G *ᵥ x) ≤ 2 * G.positiveDiscrepancy`. -/
theorem dotProduct_discrepancyMatrix_mulVec_le_of_mem_Icc [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1) :
    x ⬝ᵥ (discrepancyMatrix G *ᵥ x) ≤ 2 * G.positiveDiscrepancy :=
  dotProduct_discrepancyMatrix_mulVec_le_of_subset G Finset.univ x (fun v _ ↦ hx v)
    (fun v hv ↦ absurd (Finset.mem_univ v) hv)

/-- Upper bound on the discrepancy quadratic form for `[-1, 1]`-valued vertex weights:
`σ ⬝ᵥ (discrepancyMatrix G *ᵥ σ) ≤ 8 * G.positiveDiscrepancy`. -/
theorem dotProduct_discrepancyMatrix_mulVec_le_of_abs_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : ∀ v, σ v ∈ Set.Icc (-1 : ℝ) 1) :
    σ ⬝ᵥ (discrepancyMatrix G *ᵥ σ) ≤ 8 * G.positiveDiscrepancy := by
  let x : V → ℝ := fun v ↦ (1 + σ v) / 2; let y : V → ℝ := fun v ↦ (1 - σ v) / 2
  have hx : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦ by
    dsimp [x]; exact ⟨by linarith [(hσ v).1], by linarith [(hσ v).2]⟩
  have hy : ∀ v, y v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦ by
    dsimp [y]; exact ⟨by linarith [(hσ v).2], by linarith [(hσ v).1]⟩
  have hadd : x + y = fun _ ↦ (1 : ℝ) := by ext v; simp [x, y]; ring
  have hsub : x - y = σ := by ext v; simp [x, y]; ring
  have hpar : (x + y) ⬝ᵥ (discrepancyMatrix G *ᵥ (x + y)) + (x - y) ⬝ᵥ
      (discrepancyMatrix G *ᵥ (x - y)) =
        2 * (x ⬝ᵥ (discrepancyMatrix G *ᵥ x) + y ⬝ᵥ (discrepancyMatrix G *ᵥ y)) := by
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      Matrix.mulVec_add, Matrix.mulVec_sub]; ring
  rw [hadd, hsub, one_dotProduct_discrepancyMatrix_mulVec_one G, zero_add] at hpar
  linarith [dotProduct_discrepancyMatrix_mulVec_le_of_mem_Icc G hx,
    dotProduct_discrepancyMatrix_mulVec_le_of_mem_Icc G hy]

/-! ### 3. Degree Deviation and High-Degree Subset Bounds -/

private lemma indicator_dotProduct_discrepancyMatrix_mulVec_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (S : Finset V) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ (discrepancyMatrix G *ᵥ fun _ ↦ 1) =
      (∑ v ∈ S, (G.degree v : ℝ)) - (S.card : ℝ) * G.averageDegree := by
  simp only [dotProduct, ite_mul, one_mul, zero_mul, discrepancyMatrix_mulVec_one G hV,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

private lemma indicator_dotProduct_discrepancyMatrix_mulVec_indicator_eq_sum [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ⬝ᵥ
        (discrepancyMatrix G *ᵥ fun v ↦ if v ∈ S then 1 else 0) =
      ∑ u ∈ S, ∑ v ∈ S, discrepancyMatrix G u v := by
  simp only [dotProduct, Matrix.mulVec, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- The $\ell_1$-deviation of vertex degrees from the average degree is controlled by
`G.positiveDiscrepancy`:
`∑ v, |(G.degree v : ℝ) - G.averageDegree| ≤ 2 * |V| * Real.sqrt (2 * G.positiveDiscrepancy)`. -/
theorem sum_abs_degree_sub_averageDegree_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ∑ v : V, |(G.degree v : ℝ) - G.averageDegree| ≤
      2 * (Fintype.card V : ℝ) * Real.sqrt (2 * G.positiveDiscrepancy) := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  let Δ : ℝ := ∑ v : V, |(G.degree v : ℝ) - G.averageDegree|
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hΔ_nonneg : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let f : V → ℝ := fun v ↦ (G.degree v : ℝ) - G.averageDegree
  have havg_le_n : G.averageDegree ≤ n := by
    rw [G.averageDegree_eq_globalEdgeDensity_mul_sub_one hV]
    have hV2r : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hV
    linarith only [mul_le_mul_of_nonneg_right G.globalEdgeDensity_le_one (by linarith only [hV2r] :
      0 ≤ n - 1)]
  have hΔ_le : Δ ≤ n ^ 2 := (Finset.sum_le_sum fun v _ ↦ (abs_le.mpr
    ⟨by linarith only [show (0 : ℝ) ≤ (G.degree v : ℝ) from Nat.cast_nonneg _, havg_le_n],
     by have : (G.degree v : ℝ) ≤ n := Nat.cast_le.mpr (G.degree_lt_card_verts v).le
        linarith only [this, G.averageDegree_nonneg]⟩ :
      |(G.degree v : ℝ) - G.averageDegree| ≤ n)).trans_eq (by simp [n, sq])
  let Z : Finset V := Finset.univ.filter fun v ↦ (G.degree v : ℝ) < G.averageDegree
  let indZ : V → ℝ := fun v ↦ if v ∈ Z then 1 else 0
  let ones : V → ℝ := fun _ ↦ 1
  have hsum_zero : ∑ v : V, f v = 0 := by
    have hrow : discrepancyMatrix G *ᵥ ones = f := funext (discrepancyMatrix_mulVec_one G hV)
    simpa [ones, hrow, dotProduct] using one_dotProduct_discrepancyMatrix_mulVec_one G
  have hΔ_split : Δ = 2 * (- ∑ v ∈ Z, f v) := by
    have hsplit_abs : Δ = (∑ v ∈ Z, -f v) + (∑ v ∈ Zᶜ, f v) := by
      change ∑ v : V, |f v| = _
      rw [← Finset.sum_add_sum_compl Z (fun v ↦ |f v|)]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun v hv ↦ abs_of_neg (sub_neg.mpr (Finset.mem_filter.mp hv).2))
        (Finset.sum_congr rfl fun v hv ↦ abs_of_nonneg (sub_nonneg.mpr (not_lt.mp fun hlt ↦
          (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))))
    linarith only [hsplit_abs, hsum_zero, Finset.sum_add_sum_compl Z f,
      Finset.sum_neg_distrib (s := Z) f]
  have hZ_dot : indZ ⬝ᵥ (discrepancyMatrix G *ᵥ ones) = -(Δ / 2) := by
    rw [indicator_dotProduct_discrepancyMatrix_mulVec_one G hV Z]
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hΔ_split
    linarith only [hΔ_split]
  have hones_Z := ((isSymm_discrepancyMatrix G).dotProduct_mulVec_comm).trans hZ_dot
  have hZZ : -n ^ 2 ≤ indZ ⬝ᵥ (discrepancyMatrix G *ᵥ indZ) := by
    rw [indicator_dotProduct_discrepancyMatrix_mulVec_indicator_eq_sum]
    have hle := Finset.sum_le_sum fun u (_ : u ∈ Z) ↦ Finset.sum_le_sum fun v (_ : v ∈ Z) ↦
      (abs_le.mp (abs_discrepancyMatrix_apply_le_one G u v)).1
    have hZ_le_n : (Z.card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_univ Z)
    have hsq : (Z.card : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_le_n 2
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    linarith only [hle, hsq, show (Z.card : ℝ) * ((Z.card : ℝ) * -1) = -((Z.card : ℝ) ^ 2) by ring]
  let t : ℝ := Δ / (2 * n ^ 2)
  have ht0 : 0 ≤ t := by positivity
  have ht_half : t ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [hΔ_le]
  let x : V → ℝ := fun v ↦ 1 - t * indZ v
  have hx_mem : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦ by
    dsimp [x, indZ]
    split_ifs <;> [exact ⟨by linarith only [ht_half], by linarith only [ht0]⟩; simp]
  have hquad_eval : x ⬝ᵥ (discrepancyMatrix G *ᵥ x) =
      t * Δ + t ^ 2 * (indZ ⬝ᵥ (discrepancyMatrix G *ᵥ indZ)) := by
    change (ones - t • indZ) ⬝ᵥ (discrepancyMatrix G *ᵥ (ones - t • indZ)) = _
    simp only [sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [show ones ⬝ᵥ (discrepancyMatrix G *ᵥ ones) = 0 from
      one_dotProduct_discrepancyMatrix_mulVec_one G, hZ_dot, hones_Z]; ring
  have hquad_lower : Δ ^ 2 / (4 * n ^ 2) ≤ x ⬝ᵥ (discrepancyMatrix G *ᵥ x) := by
    rw [hquad_eval]
    linarith only [mul_le_mul_of_nonneg_left hZZ (sq_nonneg t), show t * Δ + t ^ 2 * (-n ^ 2) =
      Δ ^ 2 / (4 * n ^ 2) by simp only [t]; field_simp [hn_pos.ne']; ring]
  have hmul : Δ ^ 2 ≤ 4 * n ^ 2 * (2 * G.positiveDiscrepancy) :=
    ((div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hn_pos))).mp
      (hquad_lower.trans (dotProduct_discrepancyMatrix_mulVec_le_of_mem_Icc G hx_mem))).trans_eq
        (mul_comm _ _)
  have hsqrt_sq : (2 * n * Real.sqrt (2 * G.positiveDiscrepancy)) ^ 2 =
      4 * n ^ 2 * (2 * G.positiveDiscrepancy) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [G.positiveDiscrepancy_nonneg])]; ring
  exact (sq_le_sq₀ hΔ_nonneg (by positivity)).mp (hmul.trans_eq hsqrt_sq.symm)

/-- Lower bound on `G.positiveDiscrepancy` from the excess degree sum of any vertex subset
`S : Finset V`. -/
theorem high_degree_set_discrepancy_lower [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (S : Finset V) :
    ((1 / 2 : ℝ) * (∑ v ∈ S, (G.degree v : ℝ) - (S.card : ℝ) * G.averageDegree) -
        (1 / 4 : ℝ) * G.globalEdgeDensity * (S.card : ℝ) ^ 2) / 2 ≤
      G.positiveDiscrepancy := by
  classical
  let ones : V → ℝ := fun _ ↦ 1
  let indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  let x : V → ℝ := fun v ↦ if v ∈ S then 1 else 1 / 2
  have hx_mem : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦ by dsimp [x]; split_ifs <;> norm_num
  have hx_eq : x = (1 / 2 : ℝ) • (ones + indS) := by
    ext v; change (if v ∈ S then (1 : ℝ) else 1 / 2) = (1 / 2 : ℝ) * (1 + if v ∈ S then 1 else 0)
    split_ifs <;> norm_num
  have hS_dot := indicator_dotProduct_discrepancyMatrix_mulVec_one G hV S
  have hones_S := ((isSymm_discrepancyMatrix G).dotProduct_mulVec_comm).trans hS_dot
  have hSS : -G.globalEdgeDensity * (S.card : ℝ) ^ 2 ≤ indS ⬝ᵥ (discrepancyMatrix G *ᵥ indS) := by
    rw [indicator_dotProduct_discrepancyMatrix_mulVec_indicator_eq_sum]
    have hle := Finset.sum_le_sum fun u (_ : u ∈ S) ↦ Finset.sum_le_sum fun v (_ : v ∈ S) ↦
      discrepancyMatrix_ge_neg_globalEdgeDensity G u v
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    linarith only [hle, show (S.card : ℝ) * ((S.card : ℝ) * -G.globalEdgeDensity) =
      -G.globalEdgeDensity * (S.card : ℝ) ^ 2 by ring]
  have hquad_eval : x ⬝ᵥ (discrepancyMatrix G *ᵥ x) =
      (1 / 2 : ℝ) * ((∑ v ∈ S, (G.degree v : ℝ)) - (S.card : ℝ) * G.averageDegree) +
        (1 / 4 : ℝ) * (indS ⬝ᵥ (discrepancyMatrix G *ᵥ indS)) := by
    rw [hx_eq]
    simp only [smul_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_add, Matrix.mulVec_smul,
      Matrix.mulVec_add, smul_eq_mul]
    rw [show ones ⬝ᵥ (discrepancyMatrix G *ᵥ ones) = 0 from
      one_dotProduct_discrepancyMatrix_mulVec_one G, hS_dot, hones_S]; ring
  linarith only [hquad_eval, hSS, dotProduct_discrepancyMatrix_mulVec_le_of_mem_Icc G hx_mem]

/-! ### 4. Maximal Matchings and Bounded-Average-Degree Lower Bound -/

/-- Every finite simple graph admits a maximal matching whose endpoints have degree sum at least
the total number of edges `G.edgeFinset.card`. -/
theorem exists_maximal_edge_matching_cover [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ T : Finset (Finset V),
      (∀ e ∈ T, e.card = 2 ∧ ∃ u v, u ≠ v ∧ G.Adj u v ∧ e = {u, v}) ∧
      (T : Set (Finset V)).PairwiseDisjoint id ∧
      G.edgeFinset.card ≤ ∑ v ∈ T.biUnion id, G.degree v := by
  classical
  let valid : Finset (Finset V) → Prop := fun T ↦
    (∀ e ∈ T, e.card = 2 ∧ ∃ u v, u ≠ v ∧ G.Adj u v ∧ e = {u, v}) ∧
      (T : Set (Finset V)).PairwiseDisjoint id
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image (Finset.univ.filter valid) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      by simp [Set.pairwiseDisjoint_empty]⟩⟩⟩
  have hT_valid : valid T := (Finset.mem_filter.mp hT_mem).2
  refine ⟨T, hT_valid.1, hT_valid.2, ?_⟩
  let S : Finset V := T.biUnion id
  have hhit : ∀ e ∈ G.edgeFinset, ∃ v ∈ S, e ∈ G.incidenceFinset v := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      by_cases hu : u ∈ S
      · exact ⟨u, hu, G.mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left u v⟩⟩
      · by_cases hv : v ∈ S
        · exact ⟨v, hv, G.mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_right u v⟩⟩
        · exfalso; let eSet : Finset V := {u, v}
          have heSet_not : eSet ∉ T := fun h ↦ hu (Finset.mem_biUnion.mpr ⟨eSet, h, by simp [eSet]⟩)
          have heSet_disj : ∀ f ∈ T, Disjoint eSet f := fun f hf ↦
            Finset.disjoint_left.mpr fun w hw hwf ↦ by
              have hwS : w ∈ S := Finset.mem_biUnion.mpr ⟨f, hf, hwf⟩
              rcases Finset.mem_insert.mp hw with rfl | hwv
              · exact hu hwS
              · exact hv (Finset.mem_singleton.mp hwv ▸ hwS)
          have hcard := hT_max (insert eSet T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨fun f hf ↦ (Finset.mem_insert.mp hf).elim
              (fun h ↦ h ▸ ⟨Finset.card_pair hadj.ne, u, v, hadj.ne, hadj, rfl⟩) (hT_valid.1 f),
             Finset.coe_insert eSet T ▸
               Set.pairwiseDisjoint_insert.mpr ⟨hT_valid.2, fun f hf _ ↦ heSet_disj f hf⟩⟩⟩)
          rw [Finset.card_insert_of_notMem heSet_not] at hcard; omega
  have hsub : G.edgeFinset ⊆ S.biUnion (fun v ↦ G.incidenceFinset v) := fun e he ↦
    let ⟨v, hv, hev⟩ := hhit e he; Finset.mem_biUnion.mpr ⟨v, hv, hev⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans_eq (by simp_rw [card_incidenceFinset_eq_degree]; rfl))

private lemma card_biUnion_pair [DecidableEq V] {T : Finset (Finset V)}
    (h2 : ∀ e ∈ T, e.card = 2) (hdisj : (T : Set (Finset V)).PairwiseDisjoint id) :
    (T.biUnion id).card = 2 * T.card := by
  rw [Finset.card_biUnion (fun _ ha _ hb hab ↦ hdisj ha hb hab)]
  exact (Finset.sum_congr rfl fun e he ↦ h2 e he).trans (by simp [mul_comm])

private lemma positiveDiscrepancy_lower_small_matching [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d₀ : ℝ} (hd₀ : 4 ≤ d₀) (hV : 32 * d₀ ≤ (Fintype.card V : ℝ))
    (hV2 : 2 ≤ Fintype.card V) (hd1 : 1 ≤ G.averageDegree) (S : Finset V)
    (hS_lt : (S.card : ℝ) < (Fintype.card V : ℝ) / 8)
    (hdeg : (#G.edgeFinset : ℝ) ≤ ∑ v ∈ S, (G.degree v : ℝ)) :
    (1 / (16 * d₀ * Real.sqrt d₀)) * Real.sqrt G.averageDegree * (Fintype.card V : ℝ) ≤
      G.positiveDiscrepancy := by
  let n : ℝ := (Fintype.card V : ℝ)
  change 32 * d₀ ≤ n at hV; change (S.card : ℝ) < n / 8 at hS_lt
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by linarith only [hd₀, hV]
  have hd_pos : 0 < G.averageDegree := by linarith only [hd1]
  have hp_eq := G.averageDegree_eq_globalEdgeDensity_mul_sub_one hV2
  have hdeg_sum : (n * G.averageDegree) / 2 ≤ ∑ v ∈ S, (G.degree v : ℝ) := by
    have h : G.averageDegree * n = _ := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
    linarith only [h, hdeg]
  have hS_sq : G.globalEdgeDensity * (S.card : ℝ) ^ 2 ≤ G.averageDegree * n / 32 := by
    have h1 : (S.card : ℝ) ^ 2 ≤ (n - 1) * (n / 32) := by
      linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hS_lt.le 2,
        mul_nonneg hn_pos.le (by linarith only [hd₀, hV] : 0 ≤ n - 2),
        show (n - 1) * (n / 32) - (n / 8) ^ 2 = n * (n - 2) / 64 by ring]
    linarith only [mul_le_mul_of_nonneg_left h1 G.globalEdgeDensity_nonneg, show G.globalEdgeDensity
      * ((n - 1) * (n / 32)) = G.averageDegree * n / 32 by rw [hp_eq]; dsimp [n]; ring]
  have hdisc_lower : (23 / 256 : ℝ) * G.averageDegree * n ≤ G.positiveDiscrepancy := by
    linarith only [high_degree_set_discrepancy_lower G hV2 S, hdeg_sum, hS_sq,
      mul_le_mul_of_nonneg_right hS_lt.le hd_pos.le]
  have hsqrt_d : Real.sqrt G.averageDegree ≤ G.averageDegree :=
    Real.sqrt_le_iff.mpr ⟨hd_pos.le, by linarith only [mul_le_mul_of_nonneg_left hd1 hd_pos.le]⟩
  have hsqrt_d0 : (2 : ℝ) ≤ Real.sqrt d₀ := (show (2 : ℝ) = Real.sqrt (2 ^ 2) by
    rw [Real.sqrt_sq (by norm_num)]) ▸ Real.sqrt_le_sqrt (by linarith only [hd₀])
  have hinv : 1 / (16 * d₀ * Real.sqrt d₀) ≤ (1 / 128 : ℝ) := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith only [mul_le_mul (by linarith only [hd₀] : (64 : ℝ) ≤ 16 * d₀) hsqrt_d0
      (by norm_num) (by linarith only [hd₀])]
  linarith only [hdisc_lower, mul_nonneg hd_pos.le hn_pos.le, mul_le_mul_of_nonneg_right
    (mul_le_mul hinv hsqrt_d (Real.sqrt_nonneg _) (by norm_num)) hn_pos.le]

private lemma positiveDiscrepancy_lower_large_matching [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d₀ : ℝ} (hd₀ : 4 ≤ d₀)
    (hV : 32 * d₀ ≤ (Fintype.card V : ℝ)) (hV2 : 2 ≤ Fintype.card V) (hd2 : G.averageDegree ≤ d₀)
    {T : Finset (Finset V)} (hT_edges : ∀ e ∈ T, e.card = 2 ∧ ∃ u v, u ≠ v ∧ G.Adj u v ∧ e = {u, v})
    (hT_disj : (T : Set (Finset V)).PairwiseDisjoint id)
    (hT_ge : (Fintype.card V : ℝ) / 16 ≤ (T.card : ℝ)) :
    (1 / (16 * d₀ * Real.sqrt d₀)) * Real.sqrt G.averageDegree * (Fintype.card V : ℝ) ≤
      G.positiveDiscrepancy := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  change 32 * d₀ ≤ n at hV; change n / 16 ≤ (T.card : ℝ) at hT_ge
  have hn_pos : 0 < n := by linarith only [hd₀, hV]
  have hd0_pos : 0 < d₀ := by linarith only [hd₀]
  have hsqrt_d0_pos : 0 < Real.sqrt d₀ := Real.sqrt_pos.mpr hd0_pos
  have hp_eq := G.averageDegree_eq_globalEdgeDensity_mul_sub_one hV2
  let k : ℕ := Nat.floor ((n - 1) / (4 * d₀))
  have hk_le_real : (k : ℝ) ≤ (n - 1) / (4 * d₀) :=
    Nat.floor_le (div_nonneg (by linarith only [hd₀, hV]) (by positivity))
  have hk_le_T : k ≤ T.card := Nat.cast_le.mp ((hk_le_real.trans
    (div_le_div_of_nonneg_right (sub_le_self n zero_le_one) (by positivity))).trans
    ((div_le_div_of_nonneg_left hn_pos.le (by norm_num) (by linarith only [hd₀])).trans hT_ge))
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hk_le_T
  let U : Finset V := T₀.biUnion id
  have hU_card : U.card = 2 * k := (card_biUnion_pair (fun e he ↦
    (hT_edges e (hT₀_sub he)).1) (hT_disj.subset hT₀_sub)).trans (by rw [hT₀_card])
  have hU_edges : k ≤ #(G.induce (U : Set V)).edgeFinset := by
    have hT₀_sub_img : T₀ ⊆ (G.induce (U : Set V)).edgeFinset.image
        (fun e : Sym2 (U : Set V) ↦ (e.map Subtype.val).toFinset) := fun s hs ↦ by
      obtain ⟨_, u, v, _, hadj, rfl⟩ := hT_edges s (hT₀_sub hs)
      exact Finset.mem_image.mpr ⟨s(⟨u, Finset.mem_biUnion.mpr ⟨{u, v}, hs, by simp⟩⟩,
        ⟨v, Finset.mem_biUnion.mpr ⟨{u, v}, hs, by simp⟩⟩),
        (G.induce (U : Set V)).mem_edgeFinset.mpr hadj, by simp [Sym2.toFinset_mk_eq]⟩
    exact (hT₀_card ▸ Finset.card_le_card hT₀_sub_img).trans Finset.card_image_le
  have hchoose : ((#U).choose 2 : ℝ) = (k : ℝ) * (2 * (k : ℝ) - 1) := by
    rw [hU_card, Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    by_cases hk0 : k = 0
    · simp [hk0]
    · have h2k : 1 ≤ 2 * k := by omega
      rw [Nat.cast_mul, Nat.cast_sub h2k]; push_cast; ring
  have hdisc_U : (k : ℝ) * (1 - 2 * G.globalEdgeDensity * (k : ℝ)) ≤ G.setDiscrepancy U := by
    rw [G.setDiscrepancy_def, hchoose]
    have hp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith : (2 * (k : ℝ) - 1) ≤ 2 * (k : ℝ)) (Nat.cast_nonneg k))
      G.globalEdgeDensity_nonneg
    linarith only [(Nat.cast_le.mpr hU_edges : (k : ℝ) ≤ _), hp, show (k : ℝ) *
      (1 - 2 * G.globalEdgeDensity * (k : ℝ)) =
        (k : ℝ) - G.globalEdgeDensity * ((k : ℝ) * (2 * (k : ℝ))) by ring]
  have hpk_le : 2 * G.globalEdgeDensity * (k : ℝ) ≤ 1 / 2 := by
    have h1 : 2 * G.globalEdgeDensity * (k : ℝ) ≤ G.averageDegree / (2 * d₀) :=
      (mul_le_mul_of_nonneg_left hk_le_real (mul_nonneg (by norm_num)
        G.globalEdgeDensity_nonneg)).trans_eq (by rw [hp_eq]; dsimp [n]; ring)
    linarith only [h1, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by linarith only [hd2] : G.averageDegree * 2 ≤ 1 * (2 * d₀))]
  have hk_lower : n / (8 * d₀) ≤ (k : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right (by linarith only [hd₀, hV] : n + 8 * d₀ ≤ 2 * (n - 1))
      (by positivity : (0 : ℝ) ≤ 8 * d₀)
    rw [show (n + 8 * d₀) / (8 * d₀) = n / (8 * d₀) + 1 by field_simp [hd0_pos.ne'], show
      (2 * (n - 1)) / (8 * d₀) = (n - 1) / (4 * d₀) by field_simp [hd0_pos.ne']; ring] at hdiv
    linarith only [hdiv, Nat.lt_floor_add_one ((n - 1) / (4 * d₀))]
  have hset_lower : n / (16 * d₀) ≤ G.setDiscrepancy U := by
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hpk_le] : (1 / 2 : ℝ) ≤ 1 - 2 *
      G.globalEdgeDensity * (k : ℝ)) (Nat.cast_nonneg (α := ℝ) k), hk_lower, hdisc_U,
      show n / (16 * d₀) = (1 / 2 : ℝ) * (n / (8 * d₀)) by ring]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd2)
    (by positivity)) hn_pos.le).trans_eq (by field_simp [hd0_pos.ne', hsqrt_d0_pos.ne'])).trans
    (hset_lower.trans (G.setDiscrepancy_le_positiveDiscrepancy U))

/-- Quantitative positive-discrepancy lower bound for finite graphs of bounded average degree:
if `4 ≤ d₀`, `32 * d₀ ≤ |V|`, and `1 ≤ G.averageDegree ≤ d₀`, then
`G.positiveDiscrepancy ≥ (1 / (16 * d₀ * Real.sqrt d₀)) * Real.sqrt G.averageDegree * |V|`. -/
theorem positiveDiscrepancy_lower_of_bounded_averageDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d₀ : ℝ} (hd₀ : 4 ≤ d₀)
    (hV : 32 * d₀ ≤ (Fintype.card V : ℝ)) (hd1 : 1 ≤ G.averageDegree)
    (hd2 : G.averageDegree ≤ d₀) :
    (1 / (16 * d₀ * Real.sqrt d₀)) * Real.sqrt G.averageDegree * (Fintype.card V : ℝ) ≤
      G.positiveDiscrepancy := by
  classical
  have hV2 : 2 ≤ Fintype.card V := Nat.cast_le.mp (by linarith only [hd₀, hV] : (2 : ℝ) ≤ _)
  obtain ⟨T, hT_edges, hT_disj, hT_deg⟩ := exists_maximal_edge_matching_cover G
  by_cases hT_small : (T.card : ℝ) < (Fintype.card V : ℝ) / 16
  · have hS_card : ((T.biUnion id).card : ℝ) = 2 * (T.card : ℝ) := by
      rw [card_biUnion_pair (fun e he ↦ (hT_edges e he).1) hT_disj, Nat.cast_mul, Nat.cast_ofNat]
    exact positiveDiscrepancy_lower_small_matching G hd₀ hV hV2 hd1 (T.biUnion id)
      (by linarith only [hS_card, hT_small]) (by exact_mod_cast hT_deg)
  · exact positiveDiscrepancy_lower_large_matching G hd₀ hV hV2 hd2 hT_edges hT_disj
      (le_of_not_gt hT_small)

end PaperLib.SimpleGraph
