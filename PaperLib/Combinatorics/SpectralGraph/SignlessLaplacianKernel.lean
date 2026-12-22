/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components

/-!
# Signless Laplacian Kernel, Minimum Eigenvalue, and Bipartite Characterization

This module develops the kernel and minimum-eigenvalue theory of the signless Laplacian matrix
`SimpleGraph.signlessLapMatrix` (`Q(G) = D(G) + A(G)`, from
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic`) of a finite simple graph, proving
the Cvetković–Rowlinson–Simić (2007) bipartite simplicity criterion and zero-root multiplicity
formulas on top of `TauCeti`'s `SimpleGraph.signlessLapMatrix_mulVec_eq_zero_iff` and
`TauCeti.Combinatorics.SimpleGraph.Bipartite.Components`:

1. **Quadratic-form vanishing and kernel characterization**: over any strictly ordered ring `R`,
   `x ⬝ᵥ (G.signlessLapMatrix R *ᵥ x) = 0` holds if and only if `x i + x j = 0` for every
   adjacent pair `G.Adj i j`, and over `ℝ` this characterizes
   `x ∈ LinearMap.ker (G.signlessLapMatrix ℝ).toLin'` as well as alternating propagation along
   walks `x v = (-1) ^ p.length * x u`.
2. **Minimum signless Laplacian eigenvalue API**: defines `SimpleGraph.minSignlessLapEigenvalue`
   (guarded to `0` on empty vertex types), establishes nonnegativity, comparison with
   `SimpleGraph.signlessLapEigenvalues`, Rayleigh lower bounds, eigenvector attainment, the
   zero-eigenvalue characterization, isomorphism invariance, and the spectral-multiplicity identity
   `((G.signlessLapMatrix ℝ).charpoly.roots.count 0) = Module.finrank ℝ (ker toLin')`.
3. **Cvetković–Rowlinson–Simić (2007) bipartite characterization**: for any `c : G.Coloring Bool`,
   the alternating `±1` vector `fun v ↦ if c v then 1 else -1` lies in `ker Q(G)`. When `G` is
   connected, `ker Q(G)` is the `1`-dimensional span of this vector if `G` is bipartite and `⊥`
   otherwise; equivalently, `G` is bipartite if and only if `G.minSignlessLapEigenvalue = 0` (or
   `0 ∈ spectrum ℝ (G.signlessLapMatrix ℝ)`), in which case `0` is a simple eigenvalue
   (`charpoly.roots.count 0 = 1`).
4. **General bipartite-component multiplicity formulas**: derives the algebraic zero-root
   multiplicity formula and the bipartite nullity specialization from `TauCeti`'s
   `SimpleGraph.finrank_ker_signlessLapMatrix`.
5. **Concrete `[Nontrivial]` and sharpness witnesses**: verifies `pathGraph 2`, `cycleGraph 4`
   (connected bipartite: `minSignlessLapEigenvalue = 0`, `finrank ker = 1`, `roots.count 0 = 1`),
   `completeGraph (Fin 3)` (connected non-bipartite: `0 < minSignlessLapEigenvalue`,
   `finrank ker = 0`, `roots.count 0 = 0`), and `pathGraph 2 ⊕g pathGraph 2` (disconnected bipartite
   with `2` components: `finrank ker = 2`, showing connectedness is essential for simplicity).

## Main declarations

- **Kernel & quadratic-form characterizations (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_signlessLapMatrix_mulVec_eq_zero_iff_forall_adj`,
  `SimpleGraph.mem_ker_toLin'_signlessLapMatrix_iff_forall_adj`,
  `SimpleGraph.signlessLapMatrix_mulVec_eq_zero_iff_forall_walk`.
- **Minimum signless Laplacian eigenvalue & zero-root multiplicity (`SimpleGraph`)**:
  `SimpleGraph.minSignlessLapEigenvalue`, `SimpleGraph.minSignlessLapEigenvalue_def`,
  `SimpleGraph.minSignlessLapEigenvalue_isEmpty`, `SimpleGraph.minSignlessLapEigenvalue_bot`,
  `SimpleGraph.minSignlessLapEigenvalue_eq_minEigenvalue`,
  `SimpleGraph.minSignlessLapEigenvalue_nonneg`,
  `SimpleGraph.minSignlessLapEigenvalue_le_signlessLapEigenvalues`,
  `SimpleGraph.minSignlessLapEigenvalue_le_eigenvalues`,
  `SimpleGraph.minSignlessLapEigenvalue_mul_dotProduct_le`,
  `SimpleGraph.le_minSignlessLapEigenvalue_of_dotProduct_mulVec`,
  `SimpleGraph.minSignlessLapEigenvalue_le_of_eigenvector`,
  `SimpleGraph.exists_unit_eigenvector_minSignlessLapEigenvalue`,
  `SimpleGraph.minSignlessLapEigenvalue_eq_zero_iff_exists_ne_zero`,
  `SimpleGraph.zero_mem_spectrum_signlessLapMatrix_iff_exists_ne_zero`,
  `SimpleGraph.minSignlessLapEigenvalue_eq_zero_iff_zero_mem_spectrum`,
  `SimpleGraph.Iso.charpoly_signlessLapMatrix_eq`,
  `SimpleGraph.Iso.minSignlessLapEigenvalue_eq`,
  `SimpleGraph.signlessLapCharpoly_root_zero_count_eq_finrank_ker`.
- **Cvetković–Rowlinson–Simić bipartite characterization (`SimpleGraph`)**:
  `SimpleGraph.Coloring.signlessLapMatrix_mulVec_sign`,
  `SimpleGraph.Coloring.sign_mem_ker_toLin'_signlessLapMatrix`,
  `SimpleGraph.IsBipartite.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero`,
  `SimpleGraph.IsBipartite.minSignlessLapEigenvalue_eq_zero`,
  `SimpleGraph.Connected.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff_isBipartite`,
  `SimpleGraph.Connected.ker_toLin'_signlessLapMatrix_eq_span`,
  `SimpleGraph.Connected.finrank_ker_toLin'_signlessLapMatrix_of_isBipartite`,
  `SimpleGraph.Connected.ker_toLin'_signlessLapMatrix_eq_bot_of_not_isBipartite`,
  `SimpleGraph.Connected.finrank_ker_toLin'_signlessLapMatrix_of_not_isBipartite`,
  `SimpleGraph.Connected.finrank_ker_toLin'_signlessLapMatrix_eq_ite`,
  `SimpleGraph.Connected.zero_mem_spectrum_signlessLapMatrix_iff_isBipartite`,
  `SimpleGraph.Connected.IsBipartite.signlessLapCharpoly_root_zero_count_eq_one`,
  `SimpleGraph.Connected.signlessLapCharpoly_root_zero_count_eq_zero_of_not_isBipartite`,
  `SimpleGraph.Connected.signlessLapCharpoly_root_zero_count_eq_ite`,
  `SimpleGraph.Connected.minSignlessLapEigenvalue_eq_zero_iff_isBipartite`,
  `SimpleGraph.Connected.minSignlessLapEigenvalue_pos_iff_not_isBipartite`.
- **Bipartite-component multiplicity corollaries (`SimpleGraph`)**:
  `SimpleGraph.card_bipartite_connectedComponent_eq_finrank_ker_toLin'_signlessLapMatrix`,
  `SimpleGraph.signlessLapCharpoly_root_zero_count_eq_card_bipartite_connectedComponent`,
  `SimpleGraph.IsBipartite.finrank_ker_toLin'_signlessLapMatrix_eq_card_connectedComponent`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.signlessLapKernel_pathGraph_two_witness`,
  `SimpleGraph.signlessLapKernel_cycleGraph_four_witness`,
  `SimpleGraph.signlessLapKernel_completeGraph_fin_three_witness`,
  `SimpleGraph.signlessLapKernel_sum_pathGraph_two_witness`.

## References

* Jean-Guy Caputo, Leonardo de Lima, Arnaud Knippel, *Graph transformations and eigenvectors of
  the Laplacian, signless Laplacian and Adjacency matrices*, arXiv:2610.09599 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Quadratic-Form Vanishing and Kernel Characterizations -/

section KernelCharacterizations

variable {V : Type*}

/-- Over any strictly ordered ring `R`, the signless Laplacian quadratic form
`x ⬝ᵥ (G.signlessLapMatrix R *ᵥ x)` vanishes if and only if `x i + x j = 0` for every adjacent
pair `G.Adj i j`. -/
theorem dotProduct_signlessLapMatrix_mulVec_eq_zero_iff_forall_adj {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → R) :
    x ⬝ᵥ (G.signlessLapMatrix R *ᵥ x) = 0 ↔ ∀ i j : V, G.Adj i j → x i + x j = 0 := by
  rw [G.dotProduct_mulVec_signlessLapMatrix_self,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => rw [Sym2.lift_mk]; exact sq_nonneg _]
  refine ⟨fun h i j hij ↦ ?_, fun h e he ↦ ?_⟩
  · simpa using h s(i, j) (mem_edgeFinset.mpr hij)
  · induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at he
      simpa using h u v he

/-- Linear-map kernel membership for the real signless Laplacian:
`x ∈ LinearMap.ker (G.signlessLapMatrix ℝ).toLin'` if and only if `x i + x j = 0` for every
adjacent pair `G.Adj i j`. -/
theorem mem_ker_toLin'_signlessLapMatrix_iff_forall_adj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} :
    x ∈ LinearMap.ker (G.signlessLapMatrix ℝ).toLin' ↔
      ∀ i j : V, G.Adj i j → x i + x j = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    G.signlessLapMatrix_mulVec_eq_zero_iff]

/-- Walk-propagation characterization of the signless Laplacian kernel:
`G.signlessLapMatrix ℝ *ᵥ x = 0` iff `x` alternates sign along every walk `p : G.Walk u v`,
namely `x v = (-1 : ℝ) ^ p.length * x u`. -/
theorem signlessLapMatrix_mulVec_eq_zero_iff_forall_walk [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} :
    G.signlessLapMatrix ℝ *ᵥ x = 0 ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), x v = (-1 : ℝ) ^ p.length * x u := by
  rw [G.signlessLapMatrix_mulVec_eq_zero_iff]
  refine ⟨fun h u v p ↦ ?_, fun h i j hij ↦ ?_⟩
  · induction p with
    | nil => simp
    | @cons u w v hadj q ih =>
      have hxw : x w = -x u := eq_neg_of_add_eq_zero_right (h hadj)
      rw [ih, hxw, Walk.length_cons, pow_succ]
      ring
  · have hwalk := h (Walk.cons hij Walk.nil)
    rw [Walk.length_cons, Walk.length_nil, zero_add, pow_one, neg_one_mul] at hwalk
    linarith

end KernelCharacterizations

/-! ### 2. Minimum Signless Laplacian Eigenvalue and Zero-Root Multiplicity -/

section MinSignlessLapEigenvalue

variable {V : Type*} [Fintype V]

/-- The minimum eigenvalue of the real signless Laplacian matrix `G.signlessLapMatrix ℝ` on a
finite vertex type `V` (evaluating to `0` when `V` is empty). -/
noncomputable def minSignlessLapEigenvalue (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  if h : 0 < Fintype.card V then
    (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩
  else 0

/-- Definitional unfolding of `SimpleGraph.minSignlessLapEigenvalue` for any `[DecidableEq V]` and
`[DecidableRel G.Adj]`. -/
theorem minSignlessLapEigenvalue_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minSignlessLapEigenvalue =
      if h : 0 < Fintype.card V then
        (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩
      else 0 := by
  unfold minSignlessLapEigenvalue
  congr!

/-- On an empty vertex type, `SimpleGraph.minSignlessLapEigenvalue` equals `0`. -/
@[simp]
theorem minSignlessLapEigenvalue_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.minSignlessLapEigenvalue = 0 := by
  classical
  rw [minSignlessLapEigenvalue_def]
  simp [Fintype.card_eq_zero]

/-- On a nonempty finite vertex type, `G.minSignlessLapEigenvalue` coincides with
`(G.isSymm_signlessLapMatrix ℝ).minEigenvalue`. -/
theorem minSignlessLapEigenvalue_eq_minEigenvalue [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minSignlessLapEigenvalue = (G.isSymm_signlessLapMatrix ℝ).minEigenvalue := by
  rw [minSignlessLapEigenvalue_def]
  simp only [Fintype.card_pos, ↓reduceDIte]
  rw [(G.isSymm_signlessLapMatrix ℝ).minEigenvalue_def]
  have hH : (G.signlessLapMatrix ℝ).IsHermitian := G.isHermitian_signlessLapMatrix ℝ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hleast : IsLeast (Set.range hH.eigenvalues) (hH.eigenvalues₀ k) := by
    refine ⟨⟨e k, ?_⟩, ?_⟩
    · simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, e]
    · rintro _ ⟨i, rfl⟩
      exact hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)
  rw [← hleast.csInf_eq]
  congr!

/-- Nonnegativity of `SimpleGraph.minSignlessLapEigenvalue`. -/
theorem minSignlessLapEigenvalue_nonneg (G : SimpleGraph V) : 0 ≤ G.minSignlessLapEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [minSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    exact (G.posSemidef_signlessLapMatrix ℝ).eigenvalues₀_nonneg _

/-- Every sorted signless Laplacian eigenvalue `G.signlessLapEigenvalues i` is at least
`G.minSignlessLapEigenvalue`. -/
theorem minSignlessLapEigenvalue_le_signlessLapEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.minSignlessLapEigenvalue ≤ G.signlessLapEigenvalues i := by
  have hpos : 0 < Fintype.card V := i.pos
  rw [minSignlessLapEigenvalue_def, G.signlessLapEigenvalues_def]
  simp only [hpos, ↓reduceDIte]
  exact (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.isLt)

/-- Every eigenvalue of `G.signlessLapMatrix ℝ` is at least `G.minSignlessLapEigenvalue`. -/
theorem minSignlessLapEigenvalue_le_eigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    G.minSignlessLapEigenvalue ≤ (G.isHermitian_signlessLapMatrix ℝ).eigenvalues i := by
  have : Nonempty V := ⟨i⟩
  rw [minSignlessLapEigenvalue_def]
  simp only [Fintype.card_pos, ↓reduceDIte]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  exact (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_antitone
    (Nat.le_sub_one_of_lt (e.symm i).isLt)

/-- Rayleigh lower bound for the signless Laplacian:
`G.minSignlessLapEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)`. -/
theorem minSignlessLapEigenvalue_mul_dotProduct_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    G.minSignlessLapEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [G.minSignlessLapEigenvalue_eq_minEigenvalue]
    exact (G.isSymm_signlessLapMatrix ℝ).minEigenvalue_mul_dotProduct_le x

/-- Uniform Rayleigh lower bound criterion on a nonempty finite vertex type: if
`r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)` for all `x : V → ℝ`, then
`r ≤ G.minSignlessLapEigenvalue`. -/
theorem le_minSignlessLapEigenvalue_of_dotProduct_mulVec [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ}
    (hr : ∀ x : V → ℝ, r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)) :
    r ≤ G.minSignlessLapEigenvalue := by
  rw [G.minSignlessLapEigenvalue_eq_minEigenvalue]
  exact (G.isSymm_signlessLapMatrix ℝ).le_minEigenvalue_of_forall_dotProduct_le hr

/-- Any eigenvalue `r` of `G.signlessLapMatrix ℝ` with a nonzero eigenvector `x` bounds
`G.minSignlessLapEigenvalue` from above (`G.minSignlessLapEigenvalue ≤ r`). -/
theorem minSignlessLapEigenvalue_le_of_eigenvector [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = r • x) :
    G.minSignlessLapEigenvalue ≤ r := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  have hle := G.minSignlessLapEigenvalue_mul_dotProduct_le x
  rw [heig, dotProduct_smul, smul_eq_mul] at hle
  exact le_of_mul_le_mul_right hle hx_pos

/-- The edgeless graph `⊥` on any finite vertex type has minimum signless Laplacian eigenvalue `0`.
-/
@[simp]
theorem minSignlessLapEigenvalue_bot : (⊥ : SimpleGraph V).minSignlessLapEigenvalue = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp
  · exact le_antisymm
      ((⊥ : SimpleGraph V).minSignlessLapEigenvalue_le_of_eigenvector (x := 1)
        (fun h ↦ one_ne_zero (congrFun h v₀))
        (by simp [signlessLapMatrix_bot]))
      (⊥ : SimpleGraph V).minSignlessLapEigenvalue_nonneg

/-- Attainment of `G.minSignlessLapEigenvalue` by a Euclidean unit eigenvector on any nonempty
finite vertex type. -/
theorem exists_unit_eigenvector_minSignlessLapEigenvalue [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ G.signlessLapMatrix ℝ *ᵥ x = G.minSignlessLapEigenvalue • x := by
  rw [G.minSignlessLapEigenvalue_eq_minEigenvalue]
  exact (G.isSymm_signlessLapMatrix ℝ).exists_unit_eigenvector_minEigenvalue

/-- On a nonempty finite vertex type, `G.minSignlessLapEigenvalue = 0` if and only if
`G.signlessLapMatrix ℝ` has a nonzero vector in its kernel. -/
theorem minSignlessLapEigenvalue_eq_zero_iff_exists_ne_zero [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minSignlessLapEigenvalue = 0 ↔ ∃ x : V → ℝ, x ≠ 0 ∧ G.signlessLapMatrix ℝ *ᵥ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨x, hx, hQx⟩ ↦ ?_⟩
  · obtain ⟨x, hx1, heig⟩ := G.exists_unit_eigenvector_minSignlessLapEigenvalue
    have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx1
    refine ⟨x, hx_ne, ?_⟩
    simpa [h0] using heig
  · exact le_antisymm
      (G.minSignlessLapEigenvalue_le_of_eigenvector hx (by simpa using hQx))
      G.minSignlessLapEigenvalue_nonneg

/-- `0` lies in the real spectrum of `G.signlessLapMatrix ℝ` if and only if `G.signlessLapMatrix ℝ`
admits a nonzero kernel vector. -/
theorem zero_mem_spectrum_signlessLapMatrix_iff_exists_ne_zero [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (0 : ℝ) ∈ spectrum ℝ (G.signlessLapMatrix ℝ) ↔
      ∃ x : V → ℝ, x ≠ 0 ∧ G.signlessLapMatrix ℝ *ᵥ x = 0 := by
  let hH := G.isHermitian_signlessLapMatrix ℝ
  constructor
  · intro hmem
    rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    let x : V → ℝ := ⇑(hH.eigenvectorBasis i)
    have hx_ne : x ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
    refine ⟨x, hx_ne, ?_⟩
    simpa [x, hi] using hH.mulVec_eigenvectorBasis i
  · rintro ⟨x, hx_ne, hQx⟩
    rw [← Matrix.spectrum_mulVecLin]
    exact (Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.mulVecLin_apply] using hQx),
        hx_ne⟩).mem_spectrum

/-- On a nonempty finite vertex type, `G.minSignlessLapEigenvalue = 0` if and only if
`0 ∈ spectrum ℝ (G.signlessLapMatrix ℝ)`. -/
theorem minSignlessLapEigenvalue_eq_zero_iff_zero_mem_spectrum [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minSignlessLapEigenvalue = 0 ↔ (0 : ℝ) ∈ spectrum ℝ (G.signlessLapMatrix ℝ) :=
  G.minSignlessLapEigenvalue_eq_zero_iff_exists_ne_zero.trans
    G.zero_mem_spectrum_signlessLapMatrix_iff_exists_ne_zero.symm

/-- Isomorphic finite simple graphs have equal signless Laplacian characteristic polynomials over
any commutative ring `R`. -/
theorem Iso.charpoly_signlessLapMatrix_eq {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.signlessLapMatrix R).charpoly = (H.signlessLapMatrix R).charpoly := by
  rw [← e.reindex_signlessLapMatrix, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal minimum signless Laplacian eigenvalues. -/
theorem Iso.minSignlessLapEigenvalue_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.minSignlessLapEigenvalue = H.minSignlessLapEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [minSignlessLapEigenvalue_isEmpty, minSignlessLapEigenvalue_isEmpty]
  · have : Nonempty W := hV.map e
    have hlist :
        List.ofFn (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ =
          List.ofFn (H.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ := by
      rw [← (G.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
        ← (H.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
        e.charpoly_signlessLapMatrix_eq ℝ]
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
    have hget := congrArg (fun l : List ℝ ↦ l[Fintype.card V - 1]?) hlist
    have hltV : Fintype.card V - 1 < Fintype.card V := Nat.sub_lt Fintype.card_pos Nat.one_pos
    have hltW : Fintype.card V - 1 < Fintype.card W := hcard ▸ hltV
    simp only [List.getElem?_ofFn, hltV, hltW, ↓reduceDIte, Option.some.injEq] at hget
    rw [minSignlessLapEigenvalue_def, minSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    rw [hget]
    exact congrArg (H.isHermitian_signlessLapMatrix ℝ).eigenvalues₀
      (Fin.ext (by dsimp; rw [hcard]))

/-- For any finite simple graph `G`, the algebraic multiplicity of `0` as a root of
`(G.signlessLapMatrix ℝ).charpoly` equals the geometric nullity
`Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin')`. -/
theorem signlessLapCharpoly_root_zero_count_eq_finrank_ker [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((G.signlessLapMatrix ℝ).charpoly.roots.count 0) =
      Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') := by
  let hH := G.isHermitian_signlessLapMatrix ℝ
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.signlessLapMatrix ℝ).toLin'
  have hrank :
      Module.finrank ℝ (LinearMap.range (G.signlessLapMatrix ℝ).toLin') =
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hH.eigenvalues₀ i ≠ 0).card := by
    rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin,
      hH.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  rw [hrank, Module.finrank_pi] at hrn
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    (p := fun i ↦ hH.eigenvalues₀ i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hcard_eq :
      Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') =
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hH.eigenvalues₀ i = 0).card := by
    have hfilt :
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hH.eigenvalues₀ i ≠ 0) =
          (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ¬ hH.eigenvalues₀ i = 0) :=
      rfl
    rw [hfilt] at hrn
    omega
  rw [hcard_eq, hH.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

end MinSignlessLapEigenvalue

/-! ### 3. Cvetković–Rowlinson–Simić Bipartite Kernel and Simplicity Characterization -/

section BipartiteKernel

namespace Coloring

variable {V : Type*} {G : SimpleGraph V}

private lemma bool_sign_of_adj {R : Type*} [NonAssocRing R] (c : G.Coloring Bool) {u v : V}
    (h : G.Adj u v) :
    (if c v then (1 : R) else -1) = -(if c u then (1 : R) else -1) := by
  have hne := c.valid h
  cases hu : c u <;> cases hv : c v <;> simp_all

/-- For any `Bool`-coloring `c : G.Coloring Bool` of a finite simple graph `G` and any
non-associative ring `R`, the alternating `±1` vector `fun v ↦ if c v then (1 : R) else -1` lies
in the kernel of `G.signlessLapMatrix R`. -/
theorem signlessLapMatrix_mulVec_sign {R : Type*} [NonAssocRing R] [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (c : G.Coloring Bool) :
    G.signlessLapMatrix R *ᵥ (fun v : V ↦ if c v then (1 : R) else -1) = 0 := by
  ext i
  rw [G.signlessLapMatrix_mulVec_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [bool_sign_of_adj c ((mem_neighborFinset G i j).mp hj), add_neg_cancel]

/-- Membership form of `Coloring.signlessLapMatrix_mulVec_sign` over `ℝ`. -/
theorem sign_mem_ker_toLin'_signlessLapMatrix [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (c : G.Coloring Bool) :
    (fun v : V ↦ if c v then (1 : ℝ) else -1) ∈ LinearMap.ker (G.signlessLapMatrix ℝ).toLin' := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  exact c.signlessLapMatrix_mulVec_sign

private lemma walk_length_bool_sign (c : G.Coloring Bool) :
    ∀ ⦃u v : V⦄ (p : G.Walk u v),
      (-1 : ℝ) ^ p.length = (if c u then (1 : ℝ) else -1) * (if c v then (1 : ℝ) else -1)
  | u, _, .nil => by cases c u <;> norm_num
  | u, v, .cons hadj q => by
    rw [Walk.length_cons, pow_succ, walk_length_bool_sign c q, bool_sign_of_adj c hadj]
    ring

end Coloring

section PreconnectedAndBipartite

variable {V : Type*}

/-- Every bipartite finite simple graph on a nonempty vertex type has a nonzero vector in the
kernel of `G.signlessLapMatrix ℝ`. -/
theorem IsBipartite.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    ∃ x : V → ℝ, x ≠ 0 ∧ G.signlessLapMatrix ℝ *ᵥ x = 0 := by
  obtain ⟨c₀⟩ := hG
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c₀
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hc_ne : (fun v : V ↦ if c v then (1 : ℝ) else -1) ≠ 0 :=
    Function.ne_iff.mpr ⟨v₀, by cases c v₀ <;> norm_num⟩
  exact ⟨fun v ↦ if c v then 1 else -1, hc_ne, c.signlessLapMatrix_mulVec_sign⟩

/-- Every bipartite finite simple graph on a nonempty vertex type satisfies
`G.minSignlessLapEigenvalue = 0`. -/
theorem IsBipartite.minSignlessLapEigenvalue_eq_zero [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.minSignlessLapEigenvalue = 0 := by
  classical
  exact G.minSignlessLapEigenvalue_eq_zero_iff_exists_ne_zero.mpr
    hG.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero

end PreconnectedAndBipartite

section ConnectedCRS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cvetković–Rowlinson–Simić kernel characterization**: a connected finite simple graph `G`
admits a nonzero vector in the kernel of `G.signlessLapMatrix ℝ` if and only if `G` is bipartite.
-/
theorem Connected.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff_isBipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (∃ x : V → ℝ, x ≠ 0 ∧ G.signlessLapMatrix ℝ *ᵥ x = 0) ↔ G.IsBipartite := by
  rw [G.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff]
  have : Nonempty V := hG.nonempty
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hbip ↦ ?_⟩
  · have hsupp : c.supp = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨w, hw⟩ := c.nonempty_supp
      rw [← hw]
      exact ConnectedComponent.sound (hG.preconnected v w)
    obtain ⟨col⟩ := hc
    exact ⟨Coloring.mk (fun v ↦ col ⟨v, hsupp.symm ▸ Set.mem_univ v⟩)
      fun {u v} huv ↦ col.valid huv⟩
  · obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨G.connectedComponentMk v₀,
      (colorable_iff_forall_connectedComponent.mp hbip) (G.connectedComponentMk v₀)⟩

/-- For a connected finite simple graph `G` equipped with a `Bool`-coloring `c : G.Coloring Bool`,
the kernel of `(G.signlessLapMatrix ℝ).toLin'` is the `1`-dimensional subspace spanned by the
alternating sign vector `fun v ↦ if c v then (1 : ℝ) else -1`. -/
theorem Connected.ker_toLin'_signlessLapMatrix_eq_span {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (c : G.Coloring Bool) :
    LinearMap.ker (G.signlessLapMatrix ℝ).toLin' =
      Submodule.span ℝ {fun v : V ↦ if c v then (1 : ℝ) else -1} := by
  refine le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr c.sign_mem_ker_toLin'_signlessLapMatrix)
  intro x hx
  have hwalk := G.signlessLapMatrix_mulVec_eq_zero_iff_forall_walk.mp
    (by simpa [LinearMap.mem_ker] using hx)
  obtain ⟨u⟩ := hG.nonempty
  have hvec :
      x = ((if c u then (1 : ℝ) else -1) * x u) • (fun v : V ↦ if c v then (1 : ℝ) else -1) := by
    ext v
    obtain ⟨p⟩ := hG.preconnected u v
    rw [Pi.smul_apply, smul_eq_mul, hwalk p, c.walk_length_bool_sign p]
    ring
  rw [hvec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- For a connected bipartite finite simple graph `G`, the kernel of
`(G.signlessLapMatrix ℝ).toLin'` has dimension `1`. -/
theorem Connected.finrank_ker_toLin'_signlessLapMatrix_of_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hbip : G.IsBipartite) :
    Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') = 1 := by
  obtain ⟨c₀⟩ := hbip
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c₀
  obtain ⟨v₀⟩ := hG.nonempty
  have hc_ne : (fun v : V ↦ if c v then (1 : ℝ) else -1) ≠ 0 :=
    Function.ne_iff.mpr ⟨v₀, by cases c v₀ <;> norm_num⟩
  rw [hG.ker_toLin'_signlessLapMatrix_eq_span c, finrank_span_singleton hc_ne]

/-- For a connected non-bipartite finite simple graph `G`, the kernel of
`(G.signlessLapMatrix ℝ).toLin'` is trivial (`⊥`). -/
theorem Connected.ker_toLin'_signlessLapMatrix_eq_bot_of_not_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite) :
    LinearMap.ker (G.signlessLapMatrix ℝ).toLin' = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  exact hnb (hG.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff_isBipartite.mp
    ⟨x, hx0, by simpa [LinearMap.mem_ker] using hx⟩)

/-- For a connected non-bipartite finite simple graph `G`, the kernel of
`(G.signlessLapMatrix ℝ).toLin'` has dimension `0`. -/
theorem Connected.finrank_ker_toLin'_signlessLapMatrix_of_not_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite) :
    Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') = 0 := by
  rw [hG.ker_toLin'_signlessLapMatrix_eq_bot_of_not_isBipartite hnb, finrank_bot]

/-- Kernel dimension dichotomy for a connected finite simple graph `G`:
`finrank ker Q(G) = if G.IsBipartite then 1 else 0`. -/
theorem Connected.finrank_ker_toLin'_signlessLapMatrix_eq_ite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) [Decidable G.IsBipartite] :
    Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') =
      if G.IsBipartite then 1 else 0 := by
  by_cases hbip : G.IsBipartite
  · simp only [hbip, ↓reduceIte]
    exact hG.finrank_ker_toLin'_signlessLapMatrix_of_isBipartite hbip
  · simp only [hbip, ↓reduceIte]
    exact hG.finrank_ker_toLin'_signlessLapMatrix_of_not_isBipartite hbip

/-- For a connected finite simple graph `G`, `0 ∈ spectrum ℝ (G.signlessLapMatrix ℝ)` if and only
if `G` is bipartite. -/
theorem Connected.zero_mem_spectrum_signlessLapMatrix_iff_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (0 : ℝ) ∈ spectrum ℝ (G.signlessLapMatrix ℝ) ↔ G.IsBipartite :=
  G.zero_mem_spectrum_signlessLapMatrix_iff_exists_ne_zero.trans
    hG.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff_isBipartite

/-- **Simplicity of eigenvalue `0` for connected bipartite graphs**: if `G` is connected and
bipartite, then `0` has algebraic multiplicity `1` as a root of `(G.signlessLapMatrix ℝ).charpoly`.
-/
theorem Connected.IsBipartite.signlessLapCharpoly_root_zero_count_eq_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hbip : G.IsBipartite) :
    ((G.signlessLapMatrix ℝ).charpoly.roots.count 0) = 1 := by
  rw [G.signlessLapCharpoly_root_zero_count_eq_finrank_ker,
    hG.finrank_ker_toLin'_signlessLapMatrix_of_isBipartite hbip]

/-- For a connected non-bipartite finite simple graph `G`, `0` is not a root of
`(G.signlessLapMatrix ℝ).charpoly` (`roots.count 0 = 0`). -/
theorem Connected.signlessLapCharpoly_root_zero_count_eq_zero_of_not_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite) :
    ((G.signlessLapMatrix ℝ).charpoly.roots.count 0) = 0 := by
  rw [G.signlessLapCharpoly_root_zero_count_eq_finrank_ker,
    hG.finrank_ker_toLin'_signlessLapMatrix_of_not_isBipartite hnb]

/-- Multiplicity of `0` as a root of `(G.signlessLapMatrix ℝ).charpoly` for a connected finite
simple graph `G`: `if G.IsBipartite then 1 else 0`. -/
theorem Connected.signlessLapCharpoly_root_zero_count_eq_ite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) [Decidable G.IsBipartite] :
    ((G.signlessLapMatrix ℝ).charpoly.roots.count 0) = if G.IsBipartite then 1 else 0 := by
  rw [G.signlessLapCharpoly_root_zero_count_eq_finrank_ker,
    hG.finrank_ker_toLin'_signlessLapMatrix_eq_ite]

end ConnectedCRS

section ConnectedMinSignless

variable {V : Type*} [Fintype V]

/-- **Cvetković–Rowlinson–Simić eigenvalue characterization**: for a connected finite simple graph
`G`, `G.minSignlessLapEigenvalue = 0` if and only if `G` is bipartite. -/
theorem Connected.minSignlessLapEigenvalue_eq_zero_iff_isBipartite {G : SimpleGraph V}
    (hG : G.Connected) :
    G.minSignlessLapEigenvalue = 0 ↔ G.IsBipartite := by
  classical
  have : Nonempty V := hG.nonempty
  rw [G.minSignlessLapEigenvalue_eq_zero_iff_exists_ne_zero,
    hG.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff_isBipartite]

/-- For a connected finite simple graph `G`, `0 < G.minSignlessLapEigenvalue` if and only if `G` is
not bipartite. -/
theorem Connected.minSignlessLapEigenvalue_pos_iff_not_isBipartite {G : SimpleGraph V}
    (hG : G.Connected) :
    0 < G.minSignlessLapEigenvalue ↔ ¬ G.IsBipartite := by
  rw [← hG.minSignlessLapEigenvalue_eq_zero_iff_isBipartite]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne G.minSignlessLapEigenvalue_nonneg (Ne.symm h)⟩

end ConnectedMinSignless

end BipartiteKernel

/-! ### 4. General Bipartite-Component Kernel Dimension Formula -/

section BipartiteComponentFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General bipartite-component kernel dimension formula**: for every finite simple graph `G`,
the number of bipartite connected components equals
`Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin')`. -/
theorem card_bipartite_connectedComponent_eq_finrank_ker_toLin'_signlessLapMatrix
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype { c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite }] :
    Fintype.card { c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite } =
      Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') := by
  have hr (c : G.ConnectedComponent) : c.nonempty_supp.some ∈ c.supp := c.nonempty_supp.some_mem
  have hker (u : V → ℝ) : u ∈ LinearMap.ker (G.signlessLapMatrix ℝ).toLin' ↔
      ∀ ⦃x y⦄, G.Adj x y → u x + u y = 0 := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      G.signlessLapMatrix_mulVec_eq_zero_iff]
  let F : LinearMap.ker (G.signlessLapMatrix ℝ).toLin' →ₗ[ℝ]
      ({ c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite } → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun c ↦ c.val.nonempty_supp.some) ∘ₗ Submodule.subtype _
  have hFapply (u) (c) : F u c = u.val c.val.nonempty_supp.some := rfl
  have hF_inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu0
    exact Subtype.ext (eq_zero_of_forall_adj_add_eq_zero_of_forall_isBipartite
      ((hker u).1 u.property) (fun c _ ↦ hr c) fun c hc ↦ by
        simpa only [hFapply, Pi.zero_apply] using congrFun hu0 ⟨c, hc⟩)
  have hF_surj : Function.Surjective F := by
    classical
    intro a
    obtain ⟨u, hu, hua⟩ := G.exists_forall_adj_add_eq_zero_and_forall_apply_eq
      (fun c _ ↦ hr c) fun c ↦ if h : c.toSimpleGraph.IsBipartite then a ⟨c, h⟩ else 0
    exact ⟨⟨u, (hker u).2 hu⟩,
      funext fun c ↦ (hua c.val c.property).trans (dite_eq_left c.property)⟩
  rw [(LinearEquiv.ofBijective F ⟨hF_inj, hF_surj⟩).finrank_eq, Module.finrank_pi]

/-- For every finite simple graph `G`, the algebraic multiplicity of `0` as a root of
`(G.signlessLapMatrix ℝ).charpoly` equals the number of bipartite connected components of `G`. -/
theorem signlessLapCharpoly_root_zero_count_eq_card_bipartite_connectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype { c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite }] :
    ((G.signlessLapMatrix ℝ).charpoly.roots.count 0) =
      Fintype.card { c : G.ConnectedComponent // c.toSimpleGraph.IsBipartite } := by
  rw [G.signlessLapCharpoly_root_zero_count_eq_finrank_ker,
    G.card_bipartite_connectedComponent_eq_finrank_ker_toLin'_signlessLapMatrix]

/-- For every bipartite finite simple graph `G`, the kernel dimension of `G.signlessLapMatrix ℝ`
equals the total number of connected components `Fintype.card G.ConnectedComponent`. -/
theorem IsBipartite.finrank_ker_toLin'_signlessLapMatrix_eq_card_connectedComponent
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') =
      Fintype.card G.ConnectedComponent := by
  classical
  have hall : ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsBipartite :=
    colorable_iff_forall_connectedComponent.mp hbip
  rw [← G.card_bipartite_connectedComponent_eq_finrank_ker_toLin'_signlessLapMatrix]
  exact Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun c ↦ ⟨c, hall c⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end BipartiteComponentFormula

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Connected bipartite witness on `Fin 2`: `pathGraph 2` (`K₂`) satisfies
`minSignlessLapEigenvalue = 0`, `finrank ker = 1`, and `charpoly.roots.count 0 = 1`. -/
theorem signlessLapKernel_pathGraph_two_witness :
    (pathGraph 2).minSignlessLapEigenvalue = 0 ∧
      Module.finrank ℝ (LinearMap.ker ((pathGraph 2).signlessLapMatrix ℝ).toLin') = 1 ∧
      ((pathGraph 2).signlessLapMatrix ℝ).charpoly.roots.count 0 = 1 := by
  have hconn : (pathGraph 2).Connected := connected_pathGraph_add_one 1
  have hbip : (pathGraph 2).IsBipartite := IsBipartite.pathGraph 2
  exact ⟨hconn.minSignlessLapEigenvalue_eq_zero_iff_isBipartite.mpr hbip,
    hconn.finrank_ker_toLin'_signlessLapMatrix_of_isBipartite hbip,
    Connected.IsBipartite.signlessLapCharpoly_root_zero_count_eq_one hconn hbip⟩

/-- Connected bipartite witness on `Fin 4`: `cycleGraph 4` (`C₄`) satisfies
`minSignlessLapEigenvalue = 0`, `finrank ker = 1`, and `charpoly.roots.count 0 = 1`. -/
theorem signlessLapKernel_cycleGraph_four_witness :
    (cycleGraph 4).minSignlessLapEigenvalue = 0 ∧
      Module.finrank ℝ (LinearMap.ker ((cycleGraph 4).signlessLapMatrix ℝ).toLin') = 1 ∧
      ((cycleGraph 4).signlessLapMatrix ℝ).charpoly.roots.count 0 = 1 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even (by decide)
  exact ⟨hconn.minSignlessLapEigenvalue_eq_zero_iff_isBipartite.mpr hbip,
    hconn.finrank_ker_toLin'_signlessLapMatrix_of_isBipartite hbip,
    Connected.IsBipartite.signlessLapCharpoly_root_zero_count_eq_one hconn hbip⟩

/-- Connected non-bipartite witness on `Fin 3`: `completeGraph (Fin 3)` (`K₃`) satisfies
`0 < minSignlessLapEigenvalue`, `finrank ker = 0`, and `charpoly.roots.count 0 = 0`. -/
theorem signlessLapKernel_completeGraph_fin_three_witness :
    0 < (completeGraph (Fin 3)).minSignlessLapEigenvalue ∧
      Module.finrank ℝ (LinearMap.ker ((completeGraph (Fin 3)).signlessLapMatrix ℝ).toLin') = 0 ∧
      ((completeGraph (Fin 3)).signlessLapMatrix ℝ).charpoly.roots.count 0 = 0 := by
  have hconn : (completeGraph (Fin 3)).Connected := connected_top
  have hnb : ¬ (completeGraph (Fin 3)).IsBipartite := by
    rintro ⟨c⟩
    have h01 := c.valid (by decide : (completeGraph (Fin 3)).Adj 0 1)
    have h12 := c.valid (by decide : (completeGraph (Fin 3)).Adj 1 2)
    have h02 := c.valid (by decide : (completeGraph (Fin 3)).Adj 0 2)
    omega
  exact ⟨hconn.minSignlessLapEigenvalue_pos_iff_not_isBipartite.mpr hnb,
    hconn.finrank_ker_toLin'_signlessLapMatrix_of_not_isBipartite hnb,
    hconn.signlessLapCharpoly_root_zero_count_eq_zero_of_not_isBipartite hnb⟩

/-- Disconnected bipartite sharpness witness on `Fin 2 ⊕ Fin 2`: `pathGraph 2 ⊕g pathGraph 2` is
disconnected and bipartite with `2` connected components, giving `minSignlessLapEigenvalue = 0`,
`finrank ker = 2`, and `charpoly.roots.count 0 = 2`, showing that connectedness is required for
simplicity (`= 1`). -/
theorem signlessLapKernel_sum_pathGraph_two_witness
    [DecidableRel (pathGraph 2 ⊕g pathGraph 2).Adj] :
    ¬ (pathGraph 2 ⊕g pathGraph 2).Connected ∧
      (pathGraph 2 ⊕g pathGraph 2).IsBipartite ∧
      (pathGraph 2 ⊕g pathGraph 2).minSignlessLapEigenvalue = 0 ∧
      Module.finrank ℝ
          (LinearMap.ker ((pathGraph 2 ⊕g pathGraph 2).signlessLapMatrix ℝ).toLin') = 2 ∧
      ((pathGraph 2 ⊕g pathGraph 2).signlessLapMatrix ℝ).charpoly.roots.count 0 = 2 := by
  let G := pathGraph 2 ⊕g pathGraph 2
  have hnotconn : ¬ G.Connected := not_connected_sum
  have hbip : G.IsBipartite :=
    colorable_sum.mpr ⟨IsBipartite.pathGraph 2, IsBipartite.pathGraph 2⟩
  have hcard : Fintype.card G.ConnectedComponent = 2 := by
    let e : Fin 2 ≃ G.ConnectedComponent :=
      { toFun := fun i ↦ if i = 0 then G.connectedComponentMk (.inl 0)
          else G.connectedComponentMk (.inr 0)
        invFun := Quot.lift (fun x : Fin 2 ⊕ Fin 2 ↦ match x with
            | .inl _ => (0 : Fin 2)
            | .inr _ => (1 : Fin 2))
          (fun x y hxy ↦ by
            rcases x with u | u <;> rcases y with v | v
            · rfl
            · exact False.elim (not_reachable_sum_inl_inr u v hxy)
            · exact False.elim (not_reachable_sum_inl_inr v u hxy.symm)
            · rfl)
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun c ↦ by
          refine c.ind fun x ↦ ?_
          rcases x with u | u
          · change (if (0 : Fin 2) = 0 then G.connectedComponentMk (.inl 0)
                else G.connectedComponentMk (.inr 0)) = G.connectedComponentMk (.inl u)
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
            exact ConnectedComponent.sound
              (((preconnected_pathGraph 2) 0 u).map Embedding.sumInl.toHom)
          · change (if (1 : Fin 2) = 0 then G.connectedComponentMk (.inl 0)
                else G.connectedComponentMk (.inr 0)) = G.connectedComponentMk (.inr u)
            rw [ite_eq_right_iff.mpr fun h ↦ by cases h]
            exact ConnectedComponent.sound
              (((preconnected_pathGraph 2) 0 u).map Embedding.sumInr.toHom) }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hker : Module.finrank ℝ (LinearMap.ker (G.signlessLapMatrix ℝ).toLin') = 2 := by
    rw [hbip.finrank_ker_toLin'_signlessLapMatrix_eq_card_connectedComponent, hcard]
  have hcount : (G.signlessLapMatrix ℝ).charpoly.roots.count 0 = 2 := by
    rw [G.signlessLapCharpoly_root_zero_count_eq_finrank_ker, hker]
  exact ⟨hnotconn, hbip, hbip.minSignlessLapEigenvalue_eq_zero, hker, hcount⟩

end Witnesses

end SimpleGraph
