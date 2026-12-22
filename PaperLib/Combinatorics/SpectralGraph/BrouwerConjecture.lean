/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
public import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Laplacian Eigenvalue Partial Sums, Upper Bounds, and Brouwer's Conjecture

This module develops spectral infrastructure for combinatorial graph Laplacian eigenvalue partial
sums $S_k(G) = \sum_{i < k} \mu_i(G)$ (where $\mu_0(G) \ge \mu_1(G) \ge \dots \ge \mu_{n-1}(G) = 0$
are the decreasingly sorted eigenvalues `G.lapEigenvalues` of `G.lapMatrix ℝ`) and establishes the
canonical `Prop` statement of Brouwer's Laplacian eigenvalue sum conjecture together with
unconditional base cases and sharpness witnesses:

1. **All-ones matrix spectrum (`Matrix`)**: symmetry, Hermitianness, positive semidefiniteness,
   rank at most `1`, trace `Fintype.card V`, and exact sorted spectrum `|V|, 0, ..., 0` for
   `Matrix.of (fun _ _ : V ↦ (1 : ℝ))`.
2. **Edge-count upper bound on `SimpleGraph.largestLapEigenvalue`**: proves
   `SimpleGraph.largestLapEigenvalue_le_card_edgeFinset_add_one` ($\mu_0(G) \le |E(G)| + 1$) by
   restricting a maximum Laplacian eigenvector to a connected component, applying
   `SimpleGraph.lapEigenvalues_le_card` from
   `PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds`, and invoking the spanning-tree
   lower bound $|C| \le |E(G[C])| + 1$.
3. **Laplacian eigenvalue partial sums (`SimpleGraph.laplacianEigenvalueSum`)**: defines
   `SimpleGraph.laplacianEigenvalueSum` classically over `SimpleGraph.lapEigenvalues` so consumers
   need no `[DecidableEq V]` or `[DecidableRel G.Adj]` on the definition, proves its `Fin k` sum
   formula, base evaluations at `0` and `1`, nonnegativity, monotonicity, full-trace and
   `(n - 1)`-partial-sum identities $S_k(G) = 2 |E(G)|$ for $k \ge n - 1$, exact evaluations on
   `⊥` and `⊤` (via Weyl's additive inequalities applied to `L(K_n) + J = n • I`), and graph
   isomorphism invariance.
4. **Canonical Brouwer's Conjecture predicates, unconditional base cases, and witnesses**:
   defines `SimpleGraph.SatisfiesBrouwerBound`, `SimpleGraph.SatisfiesBrouwerConjecture`, and
   `SimpleGraph.BrouwerConjecture` (A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
   Springer, New York, 2012) under standard Lean axioms, establishes isomorphism invariance,
   universe-polymorphic `Fintype` equivalence, unconditional proofs for
   $k \in \{0, 1, |V| - 1, |V|\}$, $|V| \le 3$, edgeless graphs `⊥`, and complete graphs `⊤`, plus
   concrete `[Nontrivial]` and sharpness witnesses (`K₂` tight equality and `\binom{k}{2}` failure,
   `K₄`, `P₃`, and `C₄`).

## Main declarations

- **All-ones matrix spectrum**: `Matrix.isSymm_of_one`, `Matrix.isHermitian_of_one`,
  `Matrix.posSemidef_of_one_real`, `Matrix.rank_of_one_le_one`, `Matrix.trace_of_one`,
  `Matrix.eigenvalues₀_of_one_of_pos`, `Matrix.eigenvalues₀_of_one_zero`.
- **Edge-count maximum Laplacian eigenvalue bound**:
  `SimpleGraph.largestLapEigenvalue_le_card_edgeFinset_add_one` (reusing
  `SimpleGraph.lapEigenvalues_le_card` from `ConnectivityBounds`).
- **Laplacian eigenvalue partial sums**: `SimpleGraph.laplacianEigenvalueSum`,
  `SimpleGraph.laplacianEigenvalueSum_def`, `SimpleGraph.laplacianEigenvalueSum_eq_sum_fin`,
  `SimpleGraph.laplacianEigenvalueSum_isEmpty`, `SimpleGraph.laplacianEigenvalueSum_zero`,
  `SimpleGraph.laplacianEigenvalueSum_one`, `SimpleGraph.laplacianEigenvalueSum_nonneg`,
  `SimpleGraph.laplacianEigenvalueSum_mono`, `SimpleGraph.laplacianEigenvalueSum_of_card_le`,
  `SimpleGraph.laplacianEigenvalueSum_card`, `SimpleGraph.laplacianEigenvalueSum_card_sub_one`,
  `SimpleGraph.laplacianEigenvalueSum_bot`, `SimpleGraph.laplacianEigenvalueSum_top`,
  `SimpleGraph.Iso.laplacianEigenvalueSum_eq`.
- **Brouwer's Conjecture predicates & transfer**: `SimpleGraph.SatisfiesBrouwerBound`,
  `SimpleGraph.satisfiesBrouwerBound_def`, `SimpleGraph.satisfiesBrouwerBound_iff`,
  `SimpleGraph.SatisfiesBrouwerConjecture`, `SimpleGraph.satisfiesBrouwerConjecture_def`,
  `SimpleGraph.satisfiesBrouwerConjecture_iff`, `SimpleGraph.BrouwerConjecture`,
  `SimpleGraph.brouwerConjecture_def`, `SimpleGraph.brouwerConjecture_iff`,
  `SimpleGraph.Iso.satisfiesBrouwerBound_iff`,
  `SimpleGraph.Iso.satisfiesBrouwerConjecture_iff`,
  `SimpleGraph.brouwerConjecture_iff_forall_fintype`,
  `SimpleGraph.satisfiesBrouwerConjecture_of_brouwerConjecture`,
  `SimpleGraph.brouwerBound_of_brouwerConjecture`.
- **Unconditional base cases & witnesses**: `SimpleGraph.satisfiesBrouwerBound_zero`,
  `SimpleGraph.satisfiesBrouwerBound_one`, `SimpleGraph.satisfiesBrouwerBound_card_sub_one`,
  `SimpleGraph.satisfiesBrouwerBound_card`,
  `SimpleGraph.satisfiesBrouwerConjecture_of_card_le_three`,
  `SimpleGraph.satisfiesBrouwerConjecture_bot`, `SimpleGraph.satisfiesBrouwerConjecture_top`,
  `SimpleGraph.laplacianEigenvalueSum_top_fin_two_one`,
  `SimpleGraph.not_le_card_edgeFinset_add_choose_two_top_fin_two`,
  `SimpleGraph.satisfiesBrouwerConjecture_top_fin_four`,
  `SimpleGraph.satisfiesBrouwerConjecture_pathGraph_three`,
  `SimpleGraph.satisfiesBrouwerConjecture_cycleGraph_four`.

## References

* Slobodan Filipovski, *A partial proof of the Brouwer's conjecture*, arXiv:2412.12952 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

/-! ### 1. Spectrum of the All-Ones Matrix -/

namespace Matrix

section AllOnesSpectrum

/-- The all-ones real matrix `Matrix.of (fun _ _ : V ↦ (1 : ℝ))` is symmetric. -/
theorem isSymm_of_one (V : Type*) : (Matrix.of fun _ _ : V ↦ (1 : ℝ)).IsSymm := by
  ext _ _; rfl

/-- The all-ones real matrix `Matrix.of (fun _ _ : V ↦ (1 : ℝ))` is Hermitian. -/
theorem isHermitian_of_one (V : Type*) : (Matrix.of fun _ _ : V ↦ (1 : ℝ)).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_of_one V)

/-- The real all-ones matrix `Matrix.of (fun _ _ : V ↦ (1 : ℝ))` on a finite type is positive
semidefinite. -/
theorem posSemidef_of_one_real (V : Type*) [Finite V] :
    (Matrix.of fun _ _ : V ↦ (1 : ℝ)).PosSemidef := by
  let _ := Fintype.ofFinite V
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_one V) fun x ↦ ?_
  have hquad : star x ⬝ᵥ ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ x) = (∑ i : V, x i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, of_apply, one_mul, ← Finset.sum_mul, sq]
  rw [hquad]
  exact sq_nonneg _

/-- The all-ones real matrix `Matrix.of (fun _ _ : V ↦ (1 : ℝ))` has rank at most `1`. -/
theorem rank_of_one_le_one (V : Type*) [Finite V] :
    (Matrix.of fun _ _ : V ↦ (1 : ℝ)).rank ≤ 1 := by
  rw [show (Matrix.of fun _ _ : V ↦ (1 : ℝ)) =
      Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) (fun _ : V ↦ (1 : ℝ)) from
        by ext _ _; simp [Matrix.vecMulVec_apply]]
  exact Matrix.rank_vecMulVec_le _ _

/-- The trace of `Matrix.of (fun _ _ : V ↦ (1 : ℝ))` equals `Fintype.card V`. -/
theorem trace_of_one (V : Type*) [Fintype V] :
    (Matrix.of fun _ _ : V ↦ (1 : ℝ)).trace = (Fintype.card V : ℝ) := by
  simp [Matrix.trace]

/-- Every sorted eigenvalue of the all-ones matrix `Matrix.of (fun _ _ : V ↦ (1 : ℝ))` at index
`1 ≤ (i : ℕ)` equals `0`. -/
theorem eigenvalues₀_of_one_of_pos (V : Type*) [Fintype V] [DecidableEq V]
    {i : Fin (Fintype.card V)} (hi : 1 ≤ (i : ℕ)) :
    (Matrix.isHermitian_of_one V).eigenvalues₀ i = 0 :=
  (posSemidef_of_one_real V).eigenvalues₀_eq_zero_of_rank_le (rank_of_one_le_one V) i hi

/-- On any nonempty finite type `V`, the largest sorted eigenvalue of the all-ones matrix
`Matrix.of (fun _ _ : V ↦ (1 : ℝ))` equals `(Fintype.card V : ℝ)`. -/
theorem eigenvalues₀_of_one_zero (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (Matrix.isHermitian_of_one V).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (Fintype.card V : ℝ) := by
  let hJ := Matrix.isHermitian_of_one V
  have htr : (Fintype.card V : ℝ) = ∑ i : Fin (Fintype.card V), hJ.eigenvalues₀ i := by
    rw [← trace_of_one V, hJ.trace_eq_sum_eigenvalues]
    symm
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
      hJ.eigenvalues₀ hJ.eigenvalues fun i ↦ (hJ.eigenvalues_apply_equivOfCardEq i).symm
  have hsplit : ∑ i : Fin (Fintype.card V), hJ.eigenvalues₀ i =
      hJ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ +
        ∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, hJ.eigenvalues₀ i :=
    (Finset.add_sum_erase Finset.univ hJ.eigenvalues₀ (Finset.mem_univ _)).symm
  have htail : ∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, hJ.eigenvalues₀ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ eigenvalues₀_of_one_of_pos V (by
      have hne : i ≠ ⟨0, Fintype.card_pos⟩ := (Finset.mem_erase.mp hi).1
      exact Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
  linarith

end AllOnesSpectrum

end Matrix

/-! ### 2. Edge-Count Upper Bound on `SimpleGraph.largestLapEigenvalue` -/

namespace SimpleGraph

section MaxLapBounds

private lemma lapMatrix_toSimpleGraph_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c]
    [DecidableEq c] [DecidableRel c.toSimpleGraph.Adj] (u : V → ℝ) (x : c) :
    (c.toSimpleGraph.lapMatrix ℝ *ᵥ (fun y : c ↦ u y.val)) x = (G.lapMatrix ℝ *ᵥ u) x.val := by
  classical
  rw [lapMatrix_mulVec_apply', lapMatrix_mulVec_apply']
  symm
  refine Finset.sum_nbij' (fun y ↦ if h : y ∈ c then ⟨y, h⟩ else x) (fun y ↦ y.val)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have hadj : G.Adj x.val y := (G.mem_neighborFinset x.val y).mp hy
    have hyc : y ∈ c := c.mem_supp_of_adj_mem_supp x.property hadj
    simp only [hyc, ↓reduceDIte]
    exact (c.toSimpleGraph.mem_neighborFinset x ⟨y, hyc⟩).mpr hadj
  · intro y hy
    exact (G.mem_neighborFinset x.val y.val).mpr ((c.toSimpleGraph.mem_neighborFinset x y).mp hy)
  · intro y hy
    have hadj : G.Adj x.val y := (G.mem_neighborFinset x.val y).mp hy
    have hyc : y ∈ c := c.mem_supp_of_adj_mem_supp x.property hadj
    simp [hyc]
  · intro y _
    simp [y.property]
  · intro y hy
    have hadj : G.Adj x.val y := (G.mem_neighborFinset x.val y).mp hy
    have hyc : y ∈ c := c.mem_supp_of_adj_mem_supp x.property hadj
    simp [hyc]

/-- Edge-count upper bound: for every finite simple graph `G` on a nonempty vertex type,
`G.largestLapEigenvalue ≤ (#G.edgeFinset : ℝ) + 1`. -/
theorem largestLapEigenvalue_le_card_edgeFinset_add_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.largestLapEigenvalue ≤ (#G.edgeFinset : ℝ) + 1 := by
  have hedge_card : Nat.card G.edgeSet = #G.edgeFinset := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let hH := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, hpos⟩
  let u : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hu_ne : u ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i₀)
  have hu_eig : G.lapMatrix ℝ *ᵥ u = G.largestLapEigenvalue • u := by
    have heig := hH.mulVec_eigenvectorBasis i₀
    have hval : hH.eigenvalues i₀ = G.largestLapEigenvalue := by
      rw [largestLapEigenvalue_def, lapEigenvalues_def]
      exact hH.eigenvalues_apply_equivOfCardEq ⟨0, hpos⟩
    rwa [hval] at heig
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu_ne
  let c : G.ConnectedComponent := G.connectedComponentMk v₀
  have : Nonempty c := ⟨⟨v₀, rfl⟩⟩
  let _ : Fintype c := Fintype.ofFinite c
  let _ : DecidableRel c.toSimpleGraph.Adj := Classical.decRel _
  let v : c → ℝ := fun y ↦ u y.val
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨⟨v₀, rfl⟩, hv₀⟩
  have hv_eig : c.toSimpleGraph.lapMatrix ℝ *ᵥ v = G.largestLapEigenvalue • v := by
    ext y
    rw [lapMatrix_toSimpleGraph_mulVec G c u y, hu_eig]
    rfl
  have hle_comp : G.largestLapEigenvalue ≤ c.toSimpleGraph.largestLapEigenvalue :=
    le_largestLapEigenvalue_of_eigenvector c.toSimpleGraph hv_ne hv_eig
  have hcomp_card : c.toSimpleGraph.largestLapEigenvalue ≤ (Fintype.card c : ℝ) := by
    rw [largestLapEigenvalue_def]
    exact c.toSimpleGraph.lapEigenvalues_le_card _
  have hedge_le : Nat.card c.toSimpleGraph.edgeSet ≤ Nat.card G.edgeSet := by
    refine Nat.card_le_card_of_injective
      (fun e ↦ ⟨Sym2.map Subtype.val e.val, ?_⟩) ?_
    · rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ x y => exact hs
    · intro e₁ e₂ heq
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))
  have hcard_le : Fintype.card c ≤ #G.edgeFinset + 1 := by
    rw [← Nat.card_eq_fintype_card, ← hedge_card]
    exact c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one.trans
      (Nat.add_le_add_right hedge_le 1)
  have hcard_real : (Fintype.card c : ℝ) ≤ (#G.edgeFinset : ℝ) + 1 := by
    exact_mod_cast hcard_le
  exact hle_comp.trans (hcomp_card.trans hcard_real)

end MaxLapBounds

/-! ### 3. Laplacian Eigenvalue Partial Sums `S_k(G)` -/

section LapEigenvalueSum

variable {V : Type*} [Fintype V]

/-- The sum $S_k(G)$ of the $k$ largest eigenvalues (counted with multiplicity) of the
combinatorial graph Laplacian `G.lapMatrix ℝ`, truncated at `Fintype.card V`. Defined using
classical decidability so callers need no `[DecidableEq V]` or `[DecidableRel G.Adj]`. -/
noncomputable def laplacianEigenvalueSum (G : SimpleGraph V) (k : ℕ) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k), G.lapEigenvalues i

/-- Definitional unfolding of `SimpleGraph.laplacianEigenvalueSum`. -/
lemma laplacianEigenvalueSum_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    G.laplacianEigenvalueSum k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k),
        G.lapEigenvalues i := by
  unfold laplacianEigenvalueSum
  congr!

/-- Reindexing `G.laplacianEigenvalueSum k` over `Fin k` whenever `k ≤ Fintype.card V`. -/
theorem laplacianEigenvalueSum_eq_sum_fin [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    G.laplacianEigenvalueSum k =
      ∑ i : Fin k, G.lapEigenvalues (Fin.castLE hk i) := by
  rw [laplacianEigenvalueSum_def]
  symm
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hk i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- On an empty vertex type, `SimpleGraph.laplacianEigenvalueSum` vanishes identically. -/
theorem laplacianEigenvalueSum_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.laplacianEigenvalueSum k = 0 := by
  classical
  rw [laplacianEigenvalueSum_def]
  simp

/-- The zero partial sum `G.laplacianEigenvalueSum 0` equals `0`. -/
@[simp, grind =]
theorem laplacianEigenvalueSum_zero (G : SimpleGraph V) : G.laplacianEigenvalueSum 0 = 0 := by
  classical
  rw [laplacianEigenvalueSum_def]
  simp

/-- On any nonempty vertex type, `G.laplacianEigenvalueSum 1` equals `G.largestLapEigenvalue`. -/
theorem laplacianEigenvalueSum_one [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.laplacianEigenvalueSum 1 = G.largestLapEigenvalue := by
  rw [laplacianEigenvalueSum_def, largestLapEigenvalue_def]
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < 1) =
      {⟨0, Fintype.card_pos⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_singleton]

/-- Every Laplacian eigenvalue partial sum `G.laplacianEigenvalueSum k` is nonnegative. -/
theorem laplacianEigenvalueSum_nonneg (G : SimpleGraph V) (k : ℕ) :
    0 ≤ G.laplacianEigenvalueSum k := by
  classical
  rw [laplacianEigenvalueSum_def]
  exact Finset.sum_nonneg fun i _ ↦ G.lapEigenvalues_nonneg i

/-- The partial sums `k ↦ G.laplacianEigenvalueSum k` are monotone nondecreasing. -/
theorem laplacianEigenvalueSum_mono (G : SimpleGraph V) : Monotone G.laplacianEigenvalueSum := by
  classical
  intro a b hab
  rw [laplacianEigenvalueSum_def, laplacianEigenvalueSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
    (fun i _ _ ↦ G.lapEigenvalues_nonneg i)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩

/-- Whenever `Fintype.card V ≤ k`, `G.laplacianEigenvalueSum k = 2 * (#G.edgeFinset : ℝ)`. -/
theorem laplacianEigenvalueSum_of_card_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : Fintype.card V ≤ k) :
    G.laplacianEigenvalueSum k = 2 * (#G.edgeFinset : ℝ) := by
  classical
  rw [laplacianEigenvalueSum_def]
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ lt_of_lt_of_le i.isLt hk
  rw [hfilt, G.sum_lapEigenvalues]

/-- The full Laplacian eigenvalue sum `G.laplacianEigenvalueSum (Fintype.card V)` equals
`2 * (#G.edgeFinset : ℝ)`. -/
theorem laplacianEigenvalueSum_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.laplacianEigenvalueSum (Fintype.card V) = 2 * (#G.edgeFinset : ℝ) :=
  G.laplacianEigenvalueSum_of_card_le le_rfl

/-- On any nonempty finite vertex set, `G.laplacianEigenvalueSum (Fintype.card V - 1)` equals
`2 * (#G.edgeFinset : ℝ)`, since the smallest Laplacian eigenvalue vanishes. -/
theorem laplacianEigenvalueSum_card_sub_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.laplacianEigenvalueSum (Fintype.card V - 1) = 2 * (#G.edgeFinset : ℝ) := by
  classical
  let iLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hzero : G.lapEigenvalues iLast = 0 :=
    G.lapEigenvalues_eq_zero_of_add_one_eq (Nat.sub_add_cancel Fintype.card_pos)
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < Fintype.card V - 1) =
      Finset.univ.erase iLast := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff, iLast]
    exact ⟨ne_of_lt, fun h ↦ lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) h⟩
  have hfull : G.laplacianEigenvalueSum (Fintype.card V) =
      G.lapEigenvalues iLast + G.laplacianEigenvalueSum (Fintype.card V - 1) := by
    rw [laplacianEigenvalueSum_def, laplacianEigenvalueSum_def, hfilt,
      Finset.filter_true_of_mem fun i _ ↦ i.isLt]
    exact (Finset.add_sum_erase Finset.univ G.lapEigenvalues (Finset.mem_univ iLast)).symm
  rw [hzero, zero_add] at hfull
  rw [← hfull, G.laplacianEigenvalueSum_card]

/-- For the edgeless graph `⊥`, every Laplacian eigenvalue partial sum equals `0`. -/
theorem laplacianEigenvalueSum_bot (k : ℕ) :
    (⊥ : SimpleGraph V).laplacianEigenvalueSum k = 0 := by
  classical
  have hle : (⊥ : SimpleGraph V).laplacianEigenvalueSum k ≤
      (⊥ : SimpleGraph V).laplacianEigenvalueSum (max k (Fintype.card V)) :=
    (⊥ : SimpleGraph V).laplacianEigenvalueSum_mono (le_max_left _ _)
  rw [(⊥ : SimpleGraph V).laplacianEigenvalueSum_of_card_le (le_max_right _ _)] at hle
  have h0 : ∀ inst : Fintype (⊥ : SimpleGraph V).edgeSet,
      (@edgeFinset V (⊥) inst).card = 0 := fun inst ↦ by
    rw [Finset.card_eq_zero, edgeFinset_eq_empty]
  rw [h0 _, Nat.cast_zero, mul_zero] at hle
  exact le_antisymm hle ((⊥ : SimpleGraph V).laplacianEigenvalueSum_nonneg k)

/-- For the complete graph `⊤` on `V`, the `k`-th partial Laplacian eigenvalue sum with
`k < Fintype.card V` equals `k * Fintype.card V`. -/
theorem laplacianEigenvalueSum_top {k : ℕ} (hk : k < Fintype.card V) :
    (⊤ : SimpleGraph V).laplacianEigenvalueSum k = (k : ℝ) * (Fintype.card V : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  classical
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := by omega
  let L : Matrix V V ℝ := (⊤ : SimpleGraph V).lapMatrix ℝ
  let J : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
  let M : Matrix V V ℝ := (n : ℝ) • (1 : Matrix V V ℝ)
  have hLJ : L + J = M := by
    ext u v
    by_cases huv : u = v <;> simp [L, J, M, n, lapMatrix_top, Matrix.natCast_apply, huv]
  let hL := (⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ
  let hJ := Matrix.isHermitian_of_one V
  have hM_eig : ∀ j : Fin n, (hL.add hJ).eigenvalues₀ j = (n : ℝ) := fun j ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin n)
    let v : V → ℝ := ⇑((hL.add hJ).eigenvectorBasis (e j))
    have hmul : (L + J) *ᵥ v = (n : ℝ) • v := by
      have hcon : (L + J) *ᵥ v = M *ᵥ v := congrArg (· *ᵥ v) hLJ
      rw [hcon, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hdot : v ⬝ᵥ v = 1 := by
      have hsq := congrArg (· ^ 2) ((hL.add hJ).eigenvectorBasis.orthonormal.1 (e j))
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, sq, v, Real.norm_eq_abs, sq_abs] using hsq
    rw [← (hL.add hJ).eigenvalues_apply_equivOfCardEq j, (hL.add hJ).eigenvalues_eq]
    simp only [RCLike.re_to_real, star_trivial]
    change v ⬝ᵥ ((L + J) *ᵥ v) = (n : ℝ)
    rw [hmul, dotProduct_smul, smul_eq_mul, hdot, mul_one]
  have hL_eig : ∀ i : Fin n, (i : ℕ) < n - 1 → hL.eigenvalues₀ i = (n : ℝ) := fun i hi ↦ by
    have hk_up : (i : ℕ) + Fintype.card V ≤
        (i : ℕ) + (⟨n - 1, by omega⟩ : Fin n).val + 1 := by
      dsimp; omega
    have hupper := hL.le_eigenvalues₀_add hJ (i := i) (j := ⟨n - 1, by omega⟩) (k := i) hk_up
    rw [Matrix.eigenvalues₀_of_one_of_pos V (by dsimp; omega), add_zero, hM_eig i] at hupper
    have hk_lo : (⟨(i : ℕ) + 1, by omega⟩ : Fin n).val ≤
        (i : ℕ) + (⟨1, by omega⟩ : Fin n).val := by
      dsimp; omega
    have hlower := hL.eigenvalues₀_add_le hJ (i := i) (j := ⟨1, by omega⟩)
      (k := ⟨(i : ℕ) + 1, by omega⟩) hk_lo
    rw [Matrix.eigenvalues₀_of_one_of_pos V le_rfl, add_zero, hM_eig ⟨(i : ℕ) + 1, _⟩] at hlower
    exact le_antisymm hupper hlower
  rw [laplacianEigenvalueSum_eq_sum_fin _ hk.le]
  calc
    ∑ i : Fin k, (⊤ : SimpleGraph V).lapEigenvalues (Fin.castLE hk.le i)
        = ∑ _i : Fin k, (n : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [lapEigenvalues_def]
            exact hL_eig (Fin.castLE hk.le i) (by simp only [Fin.val_castLE]; omega)
    _ = (k : ℝ) * (n : ℝ) := by simp

/-- Graph isomorphisms preserve `SimpleGraph.laplacianEigenvalueSum`. -/
theorem Iso.laplacianEigenvalueSum_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.laplacianEigenvalueSum k = H.laplacianEigenvalueSum k := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  let eqF : Fin (Fintype.card V) ≃ Fin (Fintype.card W) := finCongr hcard
  have hlist :
      List.ofFn G.lapEigenvalues = List.ofFn H.lapEigenvalues := by
    rw [G.lapEigenvalues_def, H.lapEigenvalues_def,
      ← (G.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_lapMatrix_eq]
  have heig : ∀ i : Fin (Fintype.card V), G.lapEigenvalues i = H.lapEigenvalues (eqF i) :=
    fun i ↦ by
      have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
      have hiW : i.val < Fintype.card W := hcard ▸ i.isLt
      simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
      exact hget.trans (congrArg H.lapEigenvalues (Fin.ext rfl))
  rw [laplacianEigenvalueSum_def, laplacianEigenvalueSum_def]
  refine Finset.sum_bij (fun i _ ↦ eqF i)
    (fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eqF] using (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ eqF.injective h)
    (fun j hj ↦ ⟨eqF.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [eqF] using (Finset.mem_filter.mp hj).2⟩, eqF.apply_symm_apply j⟩)
    (fun i _ ↦ heig i)

end LapEigenvalueSum

/-! ### 4. Brouwer's Conjecture: Canonical `Prop` Predicates, Base Cases, and Witnesses -/

section BrouwerConjecture

/-- Predicate asserting Brouwer's `k`-th Laplacian eigenvalue sum inequality for a finite simple
graph `G`: $S_k(G) \le |E(G)| + \binom{k + 1}{2}$. -/
def SatisfiesBrouwerBound {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  let _ := Classical.decRel G.Adj
  G.laplacianEigenvalueSum k ≤ (#G.edgeFinset : ℝ) + ((k + 1).choose 2 : ℝ)

/-- Definitional unfolding of `SimpleGraph.SatisfiesBrouwerBound`. -/
lemma satisfiesBrouwerBound_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.SatisfiesBrouwerBound k =
      (let _ := Classical.decRel G.Adj
      G.laplacianEigenvalueSum k ≤ (#G.edgeFinset : ℝ) + ((k + 1).choose 2 : ℝ)) :=
  rfl

/-- Characterization of `SimpleGraph.SatisfiesBrouwerBound` with respect to an explicit
`DecidableRel G.Adj` instance. -/
@[simp, grind =]
lemma satisfiesBrouwerBound_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.SatisfiesBrouwerBound k ↔
      G.laplacianEigenvalueSum k ≤ (#G.edgeFinset : ℝ) + ((k + 1).choose 2 : ℝ) := by
  rw [satisfiesBrouwerBound_def]
  congr!

/-- Predicate asserting that a finite simple graph `G` satisfies Brouwer's Laplacian eigenvalue sum
bound for every index `1 ≤ k ≤ Fintype.card V`. -/
def SatisfiesBrouwerConjecture {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → G.SatisfiesBrouwerBound k

/-- Definitional unfolding of `SimpleGraph.SatisfiesBrouwerConjecture`. -/
lemma satisfiesBrouwerConjecture_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.SatisfiesBrouwerConjecture =
      (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → G.SatisfiesBrouwerBound k) :=
  rfl

/-- Unfolding characterization of `SimpleGraph.SatisfiesBrouwerConjecture`. -/
@[simp, grind =]
lemma satisfiesBrouwerConjecture_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.SatisfiesBrouwerConjecture ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → G.SatisfiesBrouwerBound k :=
  Iff.rfl

/-- **Brouwer's Conjecture** (A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext,
Springer, New York, 2012, Section 3.1.1; open): for every finite simple graph `G` on `n` vertices
and every `1 ≤ k ≤ n`, the sum of the `k` largest Laplacian eigenvalues satisfies
$S_k(G) \le |E(G)| + \binom{k + 1}{2}$. -/
def BrouwerConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.SatisfiesBrouwerConjecture

/-- Definitional unfolding of `SimpleGraph.BrouwerConjecture`. -/
lemma brouwerConjecture_def :
    BrouwerConjecture = ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.SatisfiesBrouwerConjecture :=
  rfl

/-- Unfolding characterization of `SimpleGraph.BrouwerConjecture`. -/
lemma brouwerConjecture_iff :
    BrouwerConjecture ↔ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.SatisfiesBrouwerConjecture :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesBrouwerBound`. -/
theorem Iso.satisfiesBrouwerBound_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.SatisfiesBrouwerBound k ↔ H.SatisfiesBrouwerBound k := by
  classical
  rw [G.satisfiesBrouwerBound_iff, H.satisfiesBrouwerBound_iff, e.laplacianEigenvalueSum_eq k,
    e.card_edgeFinset_eq]

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesBrouwerConjecture`. -/
theorem Iso.satisfiesBrouwerConjecture_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.SatisfiesBrouwerConjecture ↔ H.SatisfiesBrouwerConjecture := by
  rw [G.satisfiesBrouwerConjecture_iff, H.satisfiesBrouwerConjecture_iff,
    Fintype.card_congr e.toEquiv]
  simp only [e.satisfiesBrouwerBound_iff]

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

/-- `SimpleGraph.BrouwerConjecture` holds if and only if every finite simple graph on an arbitrary
`[Fintype V]` vertex carrier satisfies `SimpleGraph.SatisfiesBrouwerConjecture`. -/
theorem brouwerConjecture_iff_forall_fintype.{u} :
    BrouwerConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.SatisfiesBrouwerConjecture :=
  ⟨fun h V _ G ↦ by
      classical
      exact ((isoMapEquiv G (Fintype.equivFin V)).satisfiesBrouwerConjecture_iff).mpr
        (h (Fintype.card V) _),
    fun h n G ↦ by
      classical
      exact ((isoMapEquiv G (Equiv.ulift.{u}.symm)).satisfiesBrouwerConjecture_iff).mpr (h _)⟩

/-- Conditional extraction: assuming `SimpleGraph.BrouwerConjecture`, every finite simple graph
`G` on an arbitrary `[Fintype V]` satisfies `G.SatisfiesBrouwerConjecture`. -/
theorem satisfiesBrouwerConjecture_of_brouwerConjecture (h : BrouwerConjecture)
    {V : Type*} [Fintype V] (G : SimpleGraph V) : G.SatisfiesBrouwerConjecture :=
  brouwerConjecture_iff_forall_fintype.mp h G

/-- Conditional extraction of the explicit Brouwer inequality for any finite simple graph `G` and
index `1 ≤ k ≤ Fintype.card V`. -/
theorem brouwerBound_of_brouwerConjecture (h : BrouwerConjecture) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    G.laplacianEigenvalueSum k ≤ (#G.edgeFinset : ℝ) + ((k + 1).choose 2 : ℝ) :=
  (satisfiesBrouwerBound_iff G k).mp (satisfiesBrouwerConjecture_of_brouwerConjecture h G k hk1 hkn)

/-- Every finite simple graph satisfies Brouwer's bound at `k = 0`. -/
theorem satisfiesBrouwerBound_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.SatisfiesBrouwerBound 0 := by
  classical
  rw [satisfiesBrouwerBound_iff, laplacianEigenvalueSum_zero]
  positivity

/-- Every finite simple graph satisfies Brouwer's bound at `k = 1`. -/
theorem satisfiesBrouwerBound_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.SatisfiesBrouwerBound 1 := by
  classical
  rw [satisfiesBrouwerBound_iff]
  have hchoose : ((1 + 1).choose 2 : ℝ) = 1 := by norm_num
  rw [hchoose]
  by_cases hne : Nonempty V
  · rw [laplacianEigenvalueSum_one]
    exact G.largestLapEigenvalue_le_card_edgeFinset_add_one
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [laplacianEigenvalueSum_isEmpty]
    positivity

/-- Every finite simple graph satisfies Brouwer's bound at `k = Fintype.card V - 1`. -/
theorem satisfiesBrouwerBound_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.SatisfiesBrouwerBound (Fintype.card V - 1) := by
  by_cases hne : Nonempty V
  · classical
    rw [satisfiesBrouwerBound_iff, G.laplacianEigenvalueSum_card_sub_one]
    have hsub : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
    rw [hsub]
    have hle : (#G.edgeFinset : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
      exact_mod_cast G.card_edgeFinset_le_card_choose_two
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [Fintype.card_eq_zero]
    exact G.satisfiesBrouwerBound_zero

/-- Every finite simple graph satisfies Brouwer's bound at `k = Fintype.card V`. -/
theorem satisfiesBrouwerBound_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.SatisfiesBrouwerBound (Fintype.card V) := by
  classical
  rw [satisfiesBrouwerBound_iff, G.laplacianEigenvalueSum_card]
  have hle1 : #G.edgeFinset ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
  have hle2 : (Fintype.card V).choose 2 ≤ (Fintype.card V + 1).choose 2 :=
    Nat.choose_le_choose 2 (Nat.le_succ _)
  have hle : (#G.edgeFinset : ℝ) ≤ ((Fintype.card V + 1).choose 2 : ℝ) := by
    exact_mod_cast hle1.trans hle2
  linarith

/-- Unconditional verification of Brouwer's conjecture for all finite simple graphs on at most
`3` vertices. -/
theorem satisfiesBrouwerConjecture_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 3) : G.SatisfiesBrouwerConjecture := by
  intro k hk1 hkn
  have hcases : k = 1 ∨ k = Fintype.card V - 1 ∨ k = Fintype.card V := by omega
  rcases hcases with rfl | rfl | rfl
  · exact G.satisfiesBrouwerBound_one
  · exact G.satisfiesBrouwerBound_card_sub_one
  · exact G.satisfiesBrouwerBound_card

/-- Unconditional verification of Brouwer's conjecture for every edgeless graph `⊥`. -/
theorem satisfiesBrouwerConjecture_bot (V : Type*) [Fintype V] :
    (⊥ : SimpleGraph V).SatisfiesBrouwerConjecture := by
  classical
  intro k _ _
  rw [satisfiesBrouwerBound_iff, laplacianEigenvalueSum_bot]
  positivity

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hm : m * (m - 1) + 2 * m = (m + 1) * m := by
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hch, Nat.mul_add, ih, hm, Nat.add_sub_cancel]

/-- Unconditional verification of Brouwer's conjecture for every finite complete graph `⊤`. -/
theorem satisfiesBrouwerConjecture_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).SatisfiesBrouwerConjecture := by
  classical
  intro k hk1 hkn
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · exact (⊤ : SimpleGraph V).satisfiesBrouwerBound_card
  · rw [satisfiesBrouwerBound_iff, laplacianEigenvalueSum_top hlt,
      card_edgeFinset_top_eq_card_choose_two]
    set n := Fintype.card V
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
    have hn1 : n - 1 = k + d := by omega
    have hnat : 2 * (k * n) ≤ 2 * (n.choose 2 + (k + 1).choose 2) := by
      rw [Nat.mul_add, two_mul_choose_two n, two_mul_choose_two (k + 1),
        Nat.add_sub_cancel, hn1, hd]
      nlinarith
    have hle : k * n ≤ n.choose 2 + (k + 1).choose 2 := by omega
    exact_mod_cast hle

/-- Tightness witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`): `S₁(K₂) = 2`, achieving exact
equality in Brouwer's bound `2 = 1 + (1 + 1).choose 2`. -/
theorem laplacianEigenvalueSum_top_fin_two_one :
    (⊤ : SimpleGraph (Fin 2)).laplacianEigenvalueSum 1 = 2 := by
  rw [laplacianEigenvalueSum_top (by decide : 1 < Fintype.card (Fin 2))]
  norm_num

/-- Sharpness witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`): weakening `\binom{k + 1}{2}` to
`\binom{k}{2}` fails at `k = 1`, where `S₁(K₂) = 2 > 1 + 0 = |E(K₂)| + \binom{1}{2}`. -/
theorem not_le_card_edgeFinset_add_choose_two_top_fin_two :
    ¬ ((⊤ : SimpleGraph (Fin 2)).laplacianEigenvalueSum 1 ≤
      (#(⊤ : SimpleGraph (Fin 2)).edgeFinset : ℝ) + ((1 : ℕ).choose 2 : ℝ)) := by
  rw [laplacianEigenvalueSum_top_fin_two_one, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]
  norm_num

/-- Concrete `[Nontrivial]` positive witness on `K₄` (`n = 4`, including `k = 2`). -/
theorem satisfiesBrouwerConjecture_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).SatisfiesBrouwerConjecture :=
  satisfiesBrouwerConjecture_top (Fin 4)

/-- Concrete `[Nontrivial]` positive witness on the `3`-vertex path graph `P₃`. -/
theorem satisfiesBrouwerConjecture_pathGraph_three :
    (pathGraph 3).SatisfiesBrouwerConjecture :=
  satisfiesBrouwerConjecture_of_card_le_three (pathGraph 3) (by simp)

/-- Concrete `[Nontrivial]` non-complete `4`-vertex witness on the `4`-cycle `C₄`: verifies
Brouwer's bound at `k = 2` via `S₂(C₄) = S₃(C₄) - a(C₄) = 8 - 2 = 6 ≤ 4 + 3`. -/
theorem satisfiesBrouwerConjecture_cycleGraph_four :
    (cycleGraph 4).SatisfiesBrouwerConjecture := by
  intro k hk1 hkn
  rw [Fintype.card_fin] at hkn
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (cycleGraph 4).satisfiesBrouwerBound_one
  · rw [satisfiesBrouwerBound_iff]
    have hedge : #(cycleGraph 4).edgeFinset = 4 := by decide
    have halg : (cycleGraph 4).algebraicConnectivity = 2 := by
      rw [algebraicConnectivity_cycleGraph (by decide)]
      rw [show (2 * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two]
      norm_num
    have hsplit : (cycleGraph 4).laplacianEigenvalueSum 3 =
        (cycleGraph 4).laplacianEigenvalueSum 2 +
          (cycleGraph 4).lapEigenvalues ⟨2, by decide⟩ := by
      have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦ (i : ℕ) < 3) =
          insert ⟨2, by decide⟩
            (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦ (i : ℕ) < 2) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnmem : (⟨2, by decide⟩ : Fin (Fintype.card (Fin 4))) ∉
          Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ (i : ℕ) < 2) := by
        simp
      rw [laplacianEigenvalueSum_def, laplacianEigenvalueSum_def, hfilt,
        Finset.sum_insert hnmem, add_comm]
    have heig2 : (cycleGraph 4).lapEigenvalues ⟨2, by decide⟩ = 2 := by
      have h2 := (cycleGraph 4).algebraicConnectivity_of_two_le (by decide)
      rw [halg] at h2
      exact h2.symm
    have hsum3 : (cycleGraph 4).laplacianEigenvalueSum 3 = 8 := by
      rw [show (3 : ℕ) = Fintype.card (Fin 4) - 1 from rfl,
        (cycleGraph 4).laplacianEigenvalueSum_card_sub_one, hedge]
      norm_num
    have hsum2 : (cycleGraph 4).laplacianEigenvalueSum 2 = 6 := by linarith
    rw [hsum2, hedge]
    norm_num
  · exact (cycleGraph 4).satisfiesBrouwerBound_card_sub_one
  · exact (cycleGraph 4).satisfiesBrouwerBound_card

end BrouwerConjecture

end SimpleGraph
