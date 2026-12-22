module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.IncMatrix
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Spectrum

/-!
# Spectra and Energy of Line Graphs and Iterated Line Graphs

This module develops the spectral theory of line graphs `SimpleGraph.lineGraph` and iterated line
graphs `SimpleGraph.iteratedLineGraph` of simple graphs (Sachs 1967; Cvetković–Doob–Sachs 1980;
Ramane–Walikar 2004), building on `TauCeti.Combinatorics.SimpleGraph.IncMatrix`
(`SimpleGraph.unsignedIncMatrix`), `TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic`,
`TauCeti.Combinatorics.SimpleGraph.Spectrum`, and `PaperLib.Combinatorics.SimpleGraph.Energy`:

1. **Decidability and combinatorics**: decidability of adjacency in `G.lineGraph` from
   `[DecidableEq V]`, the edge degree formula `G.degree u + G.degree w - 2`,
   `(2 * r - 2)`-regularity, and edge count `G.edgeFinset.card * (r - 1)` for `r`-regular graphs.
2. **Sachs' theorem, minimum eigenvalue `-2`, and single-step line graph energy**: universal lower
   bound `-2 ≤ G.lineGraph.adjEigenvalues i` for arbitrary finite simple graphs, Sachs' polynomial
   identity `(X + 2) ^ |V| * χ(L(G); X) = (X + 2) ^ |E(G)| * χ(G; X + 2 - r)` for all `r : ℕ`,
   the cancelled and real-factored forms for `2 ≤ r`, the energy formula
   `G.lineGraph.energy = 2 * |V| * (r - 2)` when `2 ≤ r` and `2 - r ≤ G.adjEigenvalues i`, and
   cospectrality equivalence across `G ↦ G.lineGraph` for `r`-regular graphs of equal order.
3. **Iterated line graphs and the Ramane–Walikar theorem**: `SimpleGraph.IteratedLineVerts`,
   `SimpleGraph.iteratedLineGraph`, `SimpleGraph.iteratedLineDegree`, canonical graph isomorphisms,
   preservation of regularity, vertex counts, and cospectrality/non-cospectrality for all `k : ℕ`,
   spectral and energy invariance for `2`-regular graphs, and the Ramane–Walikar theorem that
   `(G₁.iteratedLineGraph k).energy = (G₂.iteratedLineGraph k).energy` for all `2 ≤ k` whenever
   `G₁` and `G₂` are `r`-regular (`3 ≤ r`) on the same number of vertices.
4. **Concrete witnesses**: `L(K₃)` has energy `4`, `L(K₄)` has energy `8` via the single-step
   formula, and `L(K₃,₃)` has characteristic polynomial `(X + 2) ^ 4 * (X - 1) ^ 4 * (X - 4)` and
   energy `16 ≠ 12`, demonstrating sharpness of the `2 - r ≤ λ_i(G)` threshold at `k = 1`.

## Main declarations

- **Line graph decidability & combinatorics**: `SimpleGraph.instDecidableRelLineGraphAdj`,
  `SimpleGraph.degree_lineGraph`, 
  `SimpleGraph.card_edgeFinset_lineGraph_of_isRegularOfDegree`.
- **Sachs' theorem, `-2` bound & single-step energy**:
  
  `SimpleGraph.IsRegularOfDegree.X_add_two_pow_mul_charpoly_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.charpoly_lineGraph_of_two_le`,
  `SimpleGraph.IsRegularOfDegree.charpoly_lineGraph_real`,
  `SimpleGraph.IsRegularOfDegree.energy_lineGraph_of_two_sub_le`,
  `SimpleGraph.not_exists_nonCospectral_of_isRegularOfDegree_le_one`,
  `SimpleGraph.areCospectral_lineGraph_iff_of_isRegularOfDegree`.
- **Iterated line graphs & Ramane–Walikar theorem**: `SimpleGraph.IteratedLineVerts`,
  `SimpleGraph.iteratedLineGraph`, `SimpleGraph.iteratedLineGraphZeroIso`,
  `SimpleGraph.iteratedLineGraphSuccIso`, `SimpleGraph.Iso.iteratedLineGraph`,
  `SimpleGraph.iteratedLineDegree`, `SimpleGraph.IsRegularOfDegree.iteratedLineGraph`,
  `SimpleGraph.card_iteratedLineVerts_eq_of_isRegularOfDegree`,
  `SimpleGraph.areCospectral_iteratedLineGraph_iff_of_isRegularOfDegree`,
  `SimpleGraph.not_areCospectral_iteratedLineGraph_of_isRegularOfDegree`,
  `SimpleGraph.isEmpty_iso_iteratedLineGraph_of_isRegularOfDegree`,
  `SimpleGraph.charpoly_iteratedLineGraph_of_isRegularOfDegree_two`,
  `SimpleGraph.energy_iteratedLineGraph_of_isRegularOfDegree_two`,
  `SimpleGraph.energy_iteratedLineGraph_of_three_le_of_two_le`,
  `SimpleGraph.energy_iteratedLineGraph_eq_of_isRegularOfDegree`.
- **Concrete witnesses**: `SimpleGraph.energy_lineGraph_completeGraph_fin_three`,
  `SimpleGraph.energy_lineGraph_completeGraph_fin_four`,
  `SimpleGraph.charpoly_lineGraph_completeBipartiteGraph_three_three`,
  `SimpleGraph.energy_lineGraph_completeBipartiteGraph_three_three`.

## References

* T K Jahfar, A V Chithra, *Construction of equienergetic and Randic' equienergetic graphs*,
  arXiv:2105.06819 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Decidability and Line Graph Combinatorics -/

section LineGraphGramAndBasic

variable {V : Type*}

/-- Decidability of adjacency in `G.lineGraph` from decidable vertex equality on `V`. -/
scoped instance instDecidableRelLineGraphAdj (G : SimpleGraph V) [DecidableEq V] :
    DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦ by
  let shareBool : Bool :=
    Sym2.lift
      ⟨fun u w ↦ decide (u ∈ (e₂ : Sym2 V) ∨ w ∈ (e₂ : Sym2 V)),
        fun u w ↦ by simp only [or_comm]⟩
      (e₁ : Sym2 V)
  refine decidable_of_iff (e₁ ≠ e₂ ∧ shareBool = true) ?_
  rw [lineGraph_adj_iff_exists]
  refine and_congr_right' ?_
  rcases e₁ with ⟨s₁, hs₁⟩
  induction s₁ using Sym2.ind with
  | _ u w =>
    simp only [shareBool, Sym2.lift_mk, decide_eq_true_eq]
    constructor
    · rintro (hu | hw)
      · exact ⟨u, Sym2.mem_mk_left u w, hu⟩
      · exact ⟨w, Sym2.mem_mk_right u w, hw⟩
    · rintro ⟨v, hv₁, hv₂⟩
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact Or.inl hv₂
      · exact Or.inr hv₂

private lemma transpose_mul_unsignedIncMatrix_aux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] (R : Type*) [NonAssocSemiring R] :
    (G.unsignedIncMatrix R)ᵀ * G.unsignedIncMatrix R =
      G.lineGraph.adjMatrix R + (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) := by
  ext e f
  by_cases hef : e = f
  · subst hef
    have h := G.incMatrix_transpose_mul_diag (R := R) (e := (e : Sym2 V))
    simp only [e.prop, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply,
      unsignedIncMatrix_apply_eq_incMatrix] at h ⊢
    simp [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unsignedIncMatrix_apply,
    ite_zero_mul_ite_zero, mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    adjMatrix_apply]
  rw [Finset.sum_boole]
  simp only [hef, ↓reduceIte, smul_zero, add_zero, lineGraph_adj_iff_exists, ne_eq,
    not_false_eq_true, true_and]
  split_ifs with h
  · obtain ⟨v, hve, hvf⟩ := h
    have h1 : (Finset.univ.filter fun w ↦ w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V)) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ ⟨hve, hvf⟩⟩
      by_contra hwv
      exact hef (Subtype.ext (((Sym2.mem_and_mem_iff hwv).1 ⟨hw.1, hve⟩).trans
        ((Sym2.mem_and_mem_iff hwv).1 ⟨hw.2, hvf⟩).symm))
    rw [h1, Finset.card_singleton, Nat.cast_one]
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ hw ↦ h ⟨w, hw⟩), Nat.cast_zero]

private lemma sum_unsignedIncMatrix_row_nat [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∑ e : G.edgeSet, G.unsignedIncMatrix ℕ v e = G.degree v := by
  have hUT : (G.unsignedIncMatrix ℕ)ᵀ *ᵥ (fun _ ↦ (1 : ℕ)) = fun _ ↦ 2 := by
    ext e
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one,
      unsignedIncMatrix_apply_eq_incMatrix] using
      G.sum_incMatrix_apply_of_mem_edgeSet (R := ℕ) e.prop
  have hQ := congrFun (G.signlessLapMatrix_mulVec_one (R := ℕ)) v
  rw [← unsignedIncMatrix_mul_transpose, ← Matrix.mulVec_mulVec, hUT] at hQ
  simp only [Matrix.mulVec, dotProduct, Nat.cast_id] at hQ
  have hmul : ∑ e : G.edgeSet, G.unsignedIncMatrix ℕ v e * 2 =
      2 * ∑ e : G.edgeSet, G.unsignedIncMatrix ℕ v e := by
    rw [← Finset.sum_mul, mul_comm]
  rw [hmul] at hQ
  exact Nat.mul_left_cancel two_pos hQ

/-- For any edge `s(u, w)` of `G` (`G.Adj u w`), its degree in `G.lineGraph` equals
`G.degree u + G.degree w - 2`. -/
theorem degree_lineGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] {u w : V} (h : G.Adj u w) :
    G.lineGraph.degree ⟨s(u, w), G.mem_edgeSet.mpr h⟩ = G.degree u + G.degree w - 2 := by
  classical
  let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr h⟩
  have hgram := congrArg (fun M : Matrix G.edgeSet G.edgeSet ℕ ↦ ∑ e' : G.edgeSet, M e e')
    (transpose_mul_unsignedIncMatrix_aux G ℕ)
  have hrhs : (∑ e' : G.edgeSet, (G.lineGraph.adjMatrix ℕ + (2 : ℕ) • 1) e e') =
      G.lineGraph.degree e + 2 := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hrow : ∑ e' : G.edgeSet, G.lineGraph.adjMatrix ℕ e e' = G.lineGraph.degree e := by
      have h1 := G.lineGraph.adjMatrix_mulVec_apply (α := ℕ) e (fun _ ↦ (1 : ℕ))
      simpa [Matrix.mulVec, dotProduct] using h1
    rw [hrow]
  have hlhs : (∑ e' : G.edgeSet, ((G.unsignedIncMatrix ℕ)ᵀ * G.unsignedIncMatrix ℕ) e e') =
      G.degree u + G.degree w := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        (∑ e' : G.edgeSet, G.unsignedIncMatrix ℕ v e * G.unsignedIncMatrix ℕ v e') =
          if v ∈ s(u, w) then G.degree v else 0 := by
      intro v
      rw [← Finset.mul_sum, sum_unsignedIncMatrix_row_nat G v]
      simp [e, unsignedIncMatrix_apply]
    simp_rw [hinner]
    have hfilter : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
      ext v; simp
    rw [← Finset.sum_filter, hfilter, Finset.sum_pair h.ne]
  rw [hlhs, hrhs] at hgram
  dsimp only [e] at hgram
  omega

/-- If `G` is `r`-regular, then `G.lineGraph` has `G.edgeFinset.card * (r - 1)` edges. -/
theorem card_edgeFinset_lineGraph_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.lineGraph.edgeFinset.card = G.edgeFinset.card * (r - 1) := by
  have hshake := (hG.lineGraph G).two_mul_card_edgeFinset
  rw [G.card_edgeSet] at hshake
  have hr2 : 2 * r - 2 = 2 * (r - 1) := by omega
  rw [hr2, ← mul_assoc, mul_comm G.edgeFinset.card 2, mul_assoc] at hshake
  exact Nat.mul_left_cancel two_pos hshake

end LineGraphGramAndBasic

/-! ### 2. Sachs' Theorem, Minimum Eigenvalue `-2`, and Single-Step Line Graph Energy -/

section SachsAndLineGraphEnergy

private lemma charpoly_comp_of_charmatrix_map {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (A : Matrix m m R) (p : R[X]) :
    A.charpoly.comp p = (p • (1 : Matrix m m R[X]) - A.map Polynomial.C).det := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C p
  have hcomp : A.charpoly.comp p = φ A.charpoly := rfl
  rw [hcomp, Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [φ, Matrix.charmatrix_apply_eq]
  · simp [φ, Matrix.charmatrix_apply_ne, hij]

private lemma charpoly_add_smul_one {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (c : R) :
    (A + c • (1 : Matrix m m R)).charpoly = A.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  rw [charpoly_comp_of_charmatrix_map, Matrix.charpoly]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]; ring
  · simp [Matrix.charmatrix_apply_ne, hij]

private lemma unsignedIncMatrix_mul_transpose_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (R : Type*) [Semiring R] :
    G.unsignedIncMatrix R * (G.unsignedIncMatrix R)ᵀ =
      G.adjMatrix R + (r : R) • (1 : Matrix V V R) := by
  rw [G.unsignedIncMatrix_mul_transpose R, G.signlessLapMatrix_def R, hG.degMatrix_eq R G,
    add_comm]
  congr 1
  rw [← nsmul_one, Nat.cast_smul_eq_nsmul]

private lemma energy_eq_sum_map_abs_adjSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy = (G.adjSpectrum.map abs).sum := by
  rw [G.energy_def, G.adjSpectrum_def, Multiset.map_map]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sachs' polynomial identity** (Sachs 1967, unrestricted degree `r : ℕ`): for any `r`-regular
finite simple graph `G` and commutative ring `R`,
`(X + 2) ^ |V| * χ(L(G); X) = (X + 2) ^ |E(G)| * χ(G; X + 2 - r)`. -/
theorem IsRegularOfDegree.X_add_two_pow_mul_charpoly_lineGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    (R : Type*) [CommRing R] :
    (Polynomial.X + 2) ^ Fintype.card V * (G.lineGraph.adjMatrix R).charpoly =
      (Polynomial.X + 2) ^ Fintype.card G.edgeSet *
        ((G.adjMatrix R).charpoly).comp (Polynomial.X + 2 - Polynomial.C (r : R)) := by
  have hcomm := Matrix.charpoly_mul_comm' (G.unsignedIncMatrix R)ᵀ (G.unsignedIncMatrix R)
  rw [transpose_mul_unsignedIncMatrix_aux G R,
    unsignedIncMatrix_mul_transpose_of_isRegularOfDegree hG R, charpoly_add_smul_one,
    charpoly_add_smul_one] at hcomm
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (Polynomial.X + 2)) hcomm
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.comp_assoc] at hcomp
  have hx2 : (Polynomial.X - Polynomial.C (2 : R)).comp (Polynomial.X + 2) = Polynomial.X := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [map_ofNat]
    ring
  have hxr : (Polynomial.X - Polynomial.C (r : R)).comp (Polynomial.X + 2) =
      Polynomial.X + 2 - Polynomial.C (r : R) := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hx2, Polynomial.comp_X, hxr] at hcomp
  exact hcomp

/-- **Sachs' Theorem** (Sachs 1967): for any `r`-regular finite simple graph `G` with `2 ≤ r` and
commutative ring `R`,
`χ(L(G); X) = (X + 2) ^ (|E(G)| - |V|) * χ(G; X + 2 - r)`. -/
theorem IsRegularOfDegree.charpoly_lineGraph_of_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) (R : Type*)
    [CommRing R] :
    (G.lineGraph.adjMatrix R).charpoly =
      (Polynomial.X + 2) ^ (Fintype.card G.edgeSet - Fintype.card V) *
        ((G.adjMatrix R).charpoly).comp (Polynomial.X + 2 - Polynomial.C (r : R)) := by
  have hle : Fintype.card V ≤ Fintype.card G.edgeSet := by
    rw [G.card_edgeSet]
    exact hG.card_le_card_edgeFinset hr
  have hcomm :=
    Matrix.charpoly_mul_comm_of_le (G.unsignedIncMatrix R)ᵀ (G.unsignedIncMatrix R) hle
  rw [transpose_mul_unsignedIncMatrix_aux G R,
    unsignedIncMatrix_mul_transpose_of_isRegularOfDegree hG R, charpoly_add_smul_one,
    charpoly_add_smul_one] at hcomm
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (Polynomial.X + 2)) hcomm
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.comp_assoc] at hcomp
  have hx2 : (Polynomial.X - Polynomial.C (2 : R)).comp (Polynomial.X + 2) = Polynomial.X := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [map_ofNat]
    ring
  have hxr : (Polynomial.X - Polynomial.C (r : R)).comp (Polynomial.X + 2) =
      Polynomial.X + 2 - Polynomial.C (r : R) := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hx2, Polynomial.comp_X, hxr] at hcomp
  exact hcomp

/-- Factored real characteristic polynomial of `G.lineGraph` for an `r`-regular graph `G` with
`2 ≤ r` (Sachs 1967). -/
theorem IsRegularOfDegree.charpoly_lineGraph_real {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    (G.lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) ^ (Fintype.card G.edgeSet - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2)) := by
  rw [hG.charpoly_lineGraph_of_two_le hr ℝ, G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_add,
    map_ofNat]
  ring

/-- **Single-step regular line graph energy** (Ramane–Walikar 2004): if `G` is `r`-regular with
`2 ≤ r` and every eigenvalue of `G` satisfies `2 - r ≤ G.adjEigenvalues i`, then
`G.lineGraph.energy = 2 * |V| * (r - 2)`. -/
theorem IsRegularOfDegree.energy_lineGraph_of_two_sub_le {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hle : ∀ i : Fin (Fintype.card V), (2 : ℝ) - (r : ℝ) ≤ G.adjEigenvalues i) :
    G.lineGraph.energy = 2 * (Fintype.card V : ℝ) * ((r : ℝ) - 2) := by
  have hpq : Fintype.card V ≤ Fintype.card G.edgeSet := by
    rw [G.card_edgeSet]
    exact hG.card_le_card_edgeFinset hr
  have h2q : (2 : ℝ) * (Fintype.card G.edgeSet : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    have h := hG.two_mul_card_edgeFinset
    rw [← G.card_edgeSet] at h
    exact_mod_cast h
  have hC2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X + Polynomial.C (2 : ℝ) := by
    rw [map_ofNat]
  have hmon₁ : ((Polynomial.X + 2 : ℝ[X]) ^ (Fintype.card G.edgeSet - Fintype.card V)).Monic := by
    rw [hC2]
    exact (Polynomial.monic_X_add_C (2 : ℝ)).pow _
  have hmon₂ : (∏ i : Fin (Fintype.card V),
      (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  rw [energy_eq_sum_map_abs_adjSpectrum, adjSpectrum_eq_roots_charpoly,
    hG.charpoly_lineGraph_real hr,
    Polynomial.roots_mul (mul_ne_zero hmon₁.ne_zero hmon₂.ne_zero),
    Multiset.map_add, Multiset.sum_add]
  have hpart₁ :
      (((Polynomial.X + 2 : ℝ[X]) ^
        (Fintype.card G.edgeSet - Fintype.card V)).roots.map abs).sum =
      2 * ((Fintype.card G.edgeSet : ℝ) - (Fintype.card V : ℝ)) := by
    rw [hC2, Polynomial.roots_pow, Polynomial.roots_X_add_C, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul,
      Nat.cast_sub hpq]
    norm_num
    ring
  have hpart₂ :
      ((∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2))).roots.map abs).sum =
      (Fintype.card V : ℝ) * ((r : ℝ) - 2) := by
    rw [Polynomial.roots_prod _ _ hmon₂.ne_zero]
    simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [Multiset.map_map]
    change ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i + (r : ℝ) - 2| = _
    have hterms : ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i + (r : ℝ) - 2| =
        ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i + ((r : ℝ) - 2)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_nonneg (by linarith [hle i])]
      ring
    rw [hterms, Finset.sum_add_distrib, G.sum_adjEigenvalues, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hpart₁, hpart₂]
  linarith

end SachsAndLineGraphEnergy

/-! ### 3. Low-Degree Regular Cospectrality and Line-Graph Cospectrality Equivalence -/

section LowDegreeAndCospectralEquiv

private lemma charpoly_of_isRegularOfDegree_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 0) :
    (G.adjMatrix ℝ).charpoly = Polynomial.X ^ Fintype.card V := by
  have hbot : G = ⊥ := by
    ext u w
    simp only [bot_adj, iff_false]
    intro hadj
    have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
    have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨w, hmem⟩
    have h0 : (G.neighborFinset u).card = 0 := hG.degree_eq u
    omega
  subst hbot
  rw [show (⊥ : SimpleGraph V).adjMatrix ℝ = 0 by ext u v; simp, Matrix.charpoly_zero]

private lemma adjMatrix_sq_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) :
    (G.adjMatrix ℝ) ^ 2 = 1 := by
  ext u w
  rw [sq]
  by_cases huw : u = w
  · subst huw
    rw [G.adjMatrix_mul_self_apply_self u, hG.degree_eq u]
    simp
  · simp only [Matrix.mul_apply, adjMatrix_apply, Matrix.one_apply, huw, ite_false]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · by_cases hvw : G.Adj v w
      · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hG.degree_eq v)
        have hu : u = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset v u).mpr huv.symm)
        have hw : w = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset v w).mpr hvw)
        exact (huw (hu.trans hw.symm)).elim
      · simp [hvw]
    · simp [huv]

private lemma adjEigenvalues_eq_one_or_neg_one_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i = 1 ∨ G.adjEigenvalues i = -1 := by
  set μ := G.adjEigenvalues i
  have heval := G.eval_charpoly_adjMatrix_adjEigenvalues i
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have hscalar : Matrix.scalar V μ *ᵥ x = μ • x := by
    ext v; simp [Matrix.scalar_apply]
  rw [Matrix.sub_mulVec, hscalar, sub_eq_zero] at hx0
  have hAx : G.adjMatrix ℝ *ᵥ x = μ • x := hx0.symm
  have hA2x : ((G.adjMatrix ℝ) ^ 2) *ᵥ x = (μ ^ 2) • x := by
    rw [sq, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, hAx, smul_smul, sq]
  rw [adjMatrix_sq_of_isRegularOfDegree_one hG, Matrix.one_mulVec] at hA2x
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx_ne
  have hv_eq : x v = μ ^ 2 * x v := by simpa using congrFun hA2x v
  have hsq : μ ^ 2 = 1 := mul_right_cancel₀ hv (by linarith)
  exact sq_eq_one_iff.mp hsq

private lemma charpoly_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) :
    (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) ^ (Fintype.card V / 2) * (Polynomial.X + 1) ^ (Fintype.card V / 2) := by
  let Spos := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = 1
  let Sneg := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = -1
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext i
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact adjEigenvalues_eq_one_or_neg_one_of_isRegularOfDegree_one hG i
  have hcard_sum : Spos.card + Sneg.card = Fintype.card V := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    omega
  have htr : (Spos.card : ℝ) - (Sneg.card : ℝ) = 0 := by
    have h0 := G.sum_adjEigenvalues
    rw [← hunion, Finset.sum_union hdisj] at h0
    have hsum₁ : ∑ i ∈ Spos, G.adjEigenvalues i = Spos.card := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hsum₂ : ∑ i ∈ Sneg, G.adjEigenvalues i = -(Sneg.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul, mul_neg, mul_one]
    linarith
  have hcards_eq : Spos.card = Sneg.card := by
    have : (Spos.card : ℝ) = (Sneg.card : ℝ) := by linarith
    exact_mod_cast this
  have hcard₁ : Spos.card = Fintype.card V / 2 := by omega
  have hcard₂ : Sneg.card = Fintype.card V / 2 := by omega
  rw [G.charpoly_adjMatrix_real_eq_prod, ← hunion, Finset.prod_union hdisj]
  have hp₁ : (∏ i ∈ Spos, (Polynomial.X - Polynomial.C (G.adjEigenvalues i))) =
      (Polynomial.X - 1) ^ Spos.card := by
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, map_one]]
    exact Finset.prod_const _
  have hp₂ : (∏ i ∈ Sneg, (Polynomial.X - Polynomial.C (G.adjEigenvalues i))) =
      (Polynomial.X + 1) ^ Sneg.card := by
    rw [Finset.prod_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, map_neg, map_one, sub_neg_eq_add]]
    exact Finset.prod_const _
  rw [hp₁, hp₂, hcard₁, hcard₂]

private lemma adjSpectrum_eq_iff_charpoly_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    G₁.adjSpectrum = G₂.adjSpectrum ↔ (G₁.adjMatrix ℝ).charpoly = (G₂.adjMatrix ℝ).charpoly := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [G₁.charpoly_adjMatrix_eq_prod, G₂.charpoly_adjMatrix_eq_prod, h]
  · rw [G₁.adjSpectrum_eq_roots_charpoly, G₂.adjSpectrum_eq_roots_charpoly, h]

/-- Every pair of `r`-regular finite simple graphs with `r ≤ 1` on the same number of vertices are
cospectral. -/
theorem not_exists_nonCospectral_of_isRegularOfDegree_le_one {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hr : r ≤ 1) (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) : G₁.adjSpectrum = G₂.adjSpectrum := by
  rw [adjSpectrum_eq_iff_charpoly_eq]
  interval_cases r
  · rw [charpoly_of_isRegularOfDegree_zero hG₁, charpoly_of_isRegularOfDegree_zero hG₂, hcard]
  · rw [charpoly_of_isRegularOfDegree_one hG₁, charpoly_of_isRegularOfDegree_one hG₂, hcard]

/-- For `r`-regular finite simple graphs `G₁` and `G₂` on the same number of vertices (for any
`r : ℕ`), `G₁.lineGraph` and `G₂.lineGraph` are cospectral if and only if `G₁` and `G₂` are
cospectral. -/
theorem areCospectral_lineGraph_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel G₁.lineGraph.Adj] [DecidableRel G₂.lineGraph.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    G₁.lineGraph.adjSpectrum = G₂.lineGraph.adjSpectrum ↔ G₁.adjSpectrum = G₂.adjSpectrum := by
  have h2q₁ := hG₁.two_mul_card_edgeFinset
  have h2q₂ := hG₂.two_mul_card_edgeFinset
  rw [← G₁.card_edgeSet] at h2q₁
  rw [← G₂.card_edgeSet] at h2q₂
  have hq : Fintype.card G₁.edgeSet = Fintype.card G₂.edgeSet := by
    rw [hcard] at h2q₁
    omega
  by_cases hr : r ≤ 1
  · have hdeg0 : 2 * r - 2 ≤ 1 := by omega
    exact iff_of_true
      (not_exists_nonCospectral_of_isRegularOfDegree_le_one hdeg0 (hG₁.lineGraph G₁)
        (hG₂.lineGraph G₂) hq)
      (not_exists_nonCospectral_of_isRegularOfDegree_le_one hr hG₁ hG₂ hcard)
  · have hr2 : 2 ≤ r := by omega
    rw [adjSpectrum_eq_iff_charpoly_eq, adjSpectrum_eq_iff_charpoly_eq,
      hG₁.charpoly_lineGraph_of_two_le hr2 ℝ, hG₂.charpoly_lineGraph_of_two_le hr2 ℝ, hq, hcard]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hC2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X + Polynomial.C (2 : ℝ) := by
      rw [map_ofNat]
    have hmon : ((Polynomial.X + 2 : ℝ[X]) ^
        (Fintype.card G₂.edgeSet - Fintype.card V₂)).Monic := by
      rw [hC2]
      exact (Polynomial.monic_X_add_C (2 : ℝ)).pow _
    have hcancel := mul_left_cancel₀ hmon.ne_zero h
    have hcomp := congrArg
      (fun p : ℝ[X] ↦ p.comp (Polynomial.X - 2 + Polynomial.C (r : ℝ))) hcancel
    have hid : (Polynomial.X + 2 - Polynomial.C (r : ℝ)).comp
        (Polynomial.X - 2 + Polynomial.C (r : ℝ)) = Polynomial.X := by
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        Polynomial.ofNat_comp]
      ring
    simpa only [Polynomial.comp_assoc, hid, Polynomial.comp_X] using hcomp

end LowDegreeAndCospectralEquiv

/-! ### 4. Iterated Line Graphs and the Ramane–Walikar Theorem -/

section IteratedLineGraph

universe u

/-- Recursive sigma pair packing the vertex type and graph structure of `L^k(G)`. -/
@[expose] def iteratedLinePair {V : Type u} (G : SimpleGraph V) :
    ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | k + 1 => ⟨(iteratedLinePair G k).2.edgeSet, (iteratedLinePair G k).2.lineGraph⟩

/-- Vertex type of the `k`-th iterated line graph `L^k(G)` of a simple graph `G`. -/
@[expose] def IteratedLineVerts {V : Type u} (k : ℕ) (G : SimpleGraph V) : Type u :=
  (iteratedLinePair G k).1

/-- The `k`-th iterated line graph `L^k(G)` of a simple graph `G`, defined recursively by
`L^0(G) = G` and `L^(k+1)(G) = L(L^k(G))`. -/
@[expose] def iteratedLineGraph {V : Type u} (k : ℕ) (G : SimpleGraph V) :
    SimpleGraph (G.IteratedLineVerts k) :=
  (iteratedLinePair G k).2

/-- Canonical isomorphism `G.iteratedLineGraph 0 ≃g G`. -/
def iteratedLineGraphZeroIso {V : Type*} (G : SimpleGraph V) :
    G.iteratedLineGraph 0 ≃g G :=
  Iso.refl

/-- Canonical isomorphism `G.iteratedLineGraph (k + 1) ≃g (G.iteratedLineGraph k).lineGraph`. -/
def iteratedLineGraphSuccIso {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    G.iteratedLineGraph (k + 1) ≃g (G.iteratedLineGraph k).lineGraph :=
  Iso.refl

/-- A graph isomorphism `G ≃g H` induces an isomorphism `G.iteratedLineGraph k ≃g
H.iteratedLineGraph k` for every `k : ℕ`. -/
def Iso.iteratedLineGraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    ∀ k : ℕ, G.iteratedLineGraph k ≃g H.iteratedLineGraph k
  | 0 => (iteratedLineGraphZeroIso G).trans (φ.trans (iteratedLineGraphZeroIso H).symm)
  | k + 1 =>
    (iteratedLineGraphSuccIso k G).trans
      (((φ.iteratedLineGraph k).lineGraph).trans (iteratedLineGraphSuccIso k H).symm)

/-- Degree sequence `r_k(r)` of the `k`-th iterated line graph of an `r`-regular graph:
`r_0(r) = r` and `r_{k+1}(r) = 2 * r_k(r) - 2`. -/
@[expose] def iteratedLineDegree : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => 2 * iteratedLineDegree k r - 2

@[simp, grind =]
theorem iteratedLineDegree_zero (r : ℕ) : iteratedLineDegree 0 r = r := rfl

@[simp, grind =]
theorem iteratedLineDegree_succ (k r : ℕ) :
    iteratedLineDegree (k + 1) r = 2 * iteratedLineDegree k r - 2 := rfl

/-- Decidable equality on the vertices of `G.iteratedLineGraph k`. -/
instance instDecidableEqIteratedLineVerts {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableEq V] : DecidableEq (G.IteratedLineVerts k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq V)
  | k + 1 =>
    @Subtype.instDecidableEq _ _ (@Sym2.instDecidableEq _ (instDecidableEqIteratedLineVerts k G))

/-- Decidable adjacency in `G.iteratedLineGraph k`. -/
instance instDecidableRelIteratedLineGraphAdj {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (G.iteratedLineGraph k).Adj :=
  match k with
  | 0 => inferInstanceAs (DecidableRel G.Adj)
  | k + 1 =>
    @instDecidableRelLineGraphAdj _ (G.iteratedLineGraph k)
      (instDecidableEqIteratedLineVerts k G)

/-- Finiteness of the vertex type `G.IteratedLineVerts k` for a finite simple graph `G`. -/
instance instFintypeIteratedLineVerts {V : Type*} :
    ∀ (k : ℕ) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
      Fintype (G.IteratedLineVerts k)
  | 0, _G, _, _, _ => inferInstanceAs (Fintype V)
  | k + 1, G, _, _, _ =>
    let instF : Fintype (G.IteratedLineVerts k) := instFintypeIteratedLineVerts k G
    let instA : DecidableRel (G.iteratedLineGraph k).Adj :=
      instDecidableRelIteratedLineGraphAdj k G
    @SimpleGraph.fintypeEdgeSet (G.IteratedLineVerts k) (G.iteratedLineGraph k)
      (@Sym2.instFintype _ instF) instA

private lemma isRegularOfDegree_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : G ≃g H) {d : ℕ} (hH : H.IsRegularOfDegree d) :
    G.IsRegularOfDegree d := by
  intro v
  rw [← hH (φ v)]
  exact (φ.degree_eq v).symm

/-- If `G` is `r`-regular, then `G.iteratedLineGraph k` is `(iteratedLineDegree k r)`-regular for
every `k : ℕ`. -/
theorem IsRegularOfDegree.iteratedLineGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (k : ℕ) :
    (G.iteratedLineGraph k).IsRegularOfDegree (iteratedLineDegree k r) := by
  induction k with
  | zero =>
    rw [iteratedLineDegree_zero]
    exact isRegularOfDegree_of_iso (iteratedLineGraphZeroIso G) hG
  | succ k ih =>
    rw [iteratedLineDegree_succ]
    exact isRegularOfDegree_of_iso (iteratedLineGraphSuccIso k G) (ih.lineGraph _)

@[simp]
theorem card_iteratedLineVerts_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    Fintype.card (G.IteratedLineVerts 0) = Fintype.card V :=
  Fintype.card_congr (iteratedLineGraphZeroIso G).toEquiv

@[simp]
theorem card_iteratedLineVerts_succ {V : Type*} (k : ℕ) (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    Fintype.card (G.IteratedLineVerts (k + 1)) = Fintype.card (G.iteratedLineGraph k).edgeSet :=
  Fintype.card_congr (iteratedLineGraphSuccIso k G).toEquiv

/-- If `G₁` and `G₂` are `r`-regular finite simple graphs on the same number of vertices, then
their `k`-th iterated line graphs have equal vertex counts for every `k : ℕ`. -/
theorem card_iteratedLineVerts_eq_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (k : ℕ) :
    Fintype.card (G₁.IteratedLineVerts k) = Fintype.card (G₂.IteratedLineVerts k) := by
  induction k with
  | zero =>
    rw [card_iteratedLineVerts_zero, card_iteratedLineVerts_zero, hcard]
  | succ k ih =>
    rw [card_iteratedLineVerts_succ, card_iteratedLineVerts_succ]
    have h₁ := (hG₁.iteratedLineGraph k).two_mul_card_edgeFinset
    have h₂ := (hG₂.iteratedLineGraph k).two_mul_card_edgeFinset
    rw [← (G₁.iteratedLineGraph k).card_edgeSet, ih] at h₁
    rw [← (G₂.iteratedLineGraph k).card_edgeSet] at h₂
    omega

/-- For `r`-regular finite simple graphs `G₁` and `G₂` on the same number of vertices, their `k`-th
iterated line graphs are cospectral if and only if `G₁` and `G₂` are cospectral. -/
theorem areCospectral_iteratedLineGraph_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (k : ℕ) :
    (G₁.iteratedLineGraph k).adjSpectrum = (G₂.iteratedLineGraph k).adjSpectrum ↔
      G₁.adjSpectrum = G₂.adjSpectrum := by
  induction k with
  | zero =>
    rw [(iteratedLineGraphZeroIso G₁).adjSpectrum_eq,
      (iteratedLineGraphZeroIso G₂).adjSpectrum_eq]
  | succ k ih =>
    rw [(iteratedLineGraphSuccIso k G₁).adjSpectrum_eq,
      (iteratedLineGraphSuccIso k G₂).adjSpectrum_eq,
      areCospectral_lineGraph_iff_of_isRegularOfDegree (hG₁.iteratedLineGraph k)
        (hG₂.iteratedLineGraph k) (card_iteratedLineVerts_eq_of_isRegularOfDegree hG₁ hG₂ hcard k),
      ih]

/-- Non-cospectral `r`-regular finite simple graphs on the same number of vertices remain
non-cospectral after any number `k : ℕ` of line-graph iterations (Ramane–Walikar 2004). -/
theorem not_areCospectral_iteratedLineGraph_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hncos : G₁.adjSpectrum ≠ G₂.adjSpectrum) (k : ℕ) :
    (G₁.iteratedLineGraph k).adjSpectrum ≠ (G₂.iteratedLineGraph k).adjSpectrum :=
  mt (areCospectral_iteratedLineGraph_iff_of_isRegularOfDegree hG₁ hG₂ hcard k).mp hncos

/-- Non-cospectral `r`-regular finite simple graphs on the same number of vertices have
non-isomorphic `k`-th iterated line graphs for every `k : ℕ`. -/
theorem isEmpty_iso_iteratedLineGraph_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hncos : G₁.adjSpectrum ≠ G₂.adjSpectrum) (k : ℕ) :
    IsEmpty (G₁.iteratedLineGraph k ≃g G₂.iteratedLineGraph k) :=
  ⟨fun φ ↦ not_areCospectral_iteratedLineGraph_of_isRegularOfDegree hG₁ hG₂ hcard hncos k
    φ.adjSpectrum_eq⟩

private lemma iteratedLineDegree_two (k : ℕ) : iteratedLineDegree k 2 = 2 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

private lemma charpoly_lineGraph_of_isRegularOfDegree_two {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    (hG : G.IsRegularOfDegree 2) :
    (G.lineGraph.adjMatrix R).charpoly = (G.adjMatrix R).charpoly := by
  have h2q := hG.two_mul_card_edgeFinset
  rw [← G.card_edgeSet] at h2q
  have hsub : Fintype.card G.edgeSet - Fintype.card V = 0 := by omega
  rw [hG.charpoly_lineGraph_of_two_le (le_refl 2) R, hsub, pow_zero, one_mul]
  have hx : Polynomial.X + 2 - Polynomial.C ((2 : ℕ) : R) = Polynomial.X := by
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  rw [hx, Polynomial.comp_X]

/-- For a `2`-regular finite simple graph `G`, every iterated line graph `G.iteratedLineGraph k`
has the same characteristic polynomial as `G` over any commutative ring `R`. -/
theorem charpoly_iteratedLineGraph_of_isRegularOfDegree_two {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 2) (k : ℕ) :
    ((G.iteratedLineGraph k).adjMatrix R).charpoly = (G.adjMatrix R).charpoly := by
  induction k with
  | zero =>
    exact (iteratedLineGraphZeroIso G).charpoly_adjMatrix_eq R
  | succ k ih =>
    have hreg : (G.iteratedLineGraph k).IsRegularOfDegree 2 := by
      simpa [iteratedLineDegree_two k] using hG.iteratedLineGraph k
    rw [(iteratedLineGraphSuccIso k G).charpoly_adjMatrix_eq R,
      charpoly_lineGraph_of_isRegularOfDegree_two hreg, ih]

/-- For a `2`-regular finite simple graph `G`, every iterated line graph `G.iteratedLineGraph k`
has the same energy as `G`. -/
theorem energy_iteratedLineGraph_of_isRegularOfDegree_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 2) (k : ℕ) :
    (G.iteratedLineGraph k).energy = G.energy := by
  rw [energy_eq_sum_map_abs_adjSpectrum, energy_eq_sum_map_abs_adjSpectrum,
    adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly,
    charpoly_iteratedLineGraph_of_isRegularOfDegree_two hG k]

private lemma four_le_iteratedLineDegree_succ {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    4 ≤ iteratedLineDegree (n + 1) r := by
  induction n with
  | zero =>
    rw [zero_add, iteratedLineDegree_succ, iteratedLineDegree_zero]
    omega
  | succ n ih =>
    rw [iteratedLineDegree_succ]
    exact le_trans (by decide) (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 ih) 2)

/-- Explicit energy of `G.iteratedLineGraph k` for an `r`-regular finite simple graph `G` with
`3 ≤ r` and `2 ≤ k` (Ramane–Walikar 2004). -/
theorem energy_iteratedLineGraph_of_three_le_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 3 ≤ r) (hk : 2 ≤ k) :
    (G.iteratedLineGraph k).energy =
      2 * (Fintype.card (G.IteratedLineVerts (k - 1)) : ℝ) *
        ((iteratedLineDegree (k - 1) r : ℝ) - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hsub : n + 2 - 1 = n + 1 := by omega
  have henergy_eq : (G.iteratedLineGraph (n + 2)).energy =
      (G.iteratedLineGraph (n + 1)).lineGraph.energy := by
    rw [energy_eq_sum_map_abs_adjSpectrum, energy_eq_sum_map_abs_adjSpectrum,
      (iteratedLineGraphSuccIso (n + 1) G).adjSpectrum_eq]
  rw [hsub, henergy_eq]
  have hd4 : 4 ≤ iteratedLineDegree (n + 1) r := four_le_iteratedLineDegree_succ hr n
  have hd2 : 2 ≤ iteratedLineDegree (n + 1) r := by omega
  refine (hG.iteratedLineGraph (n + 1)).energy_lineGraph_of_two_sub_le hd2 fun i ↦ ?_
  have hmem : (G.iteratedLineGraph (n + 1)).adjEigenvalues i ∈
      (G.iteratedLineGraph n).lineGraph.adjSpectrum := by
    rw [← (iteratedLineGraphSuccIso n G).adjSpectrum_eq, adjSpectrum_def]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rw [adjSpectrum_def, Multiset.mem_map] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  have hneg2 := neg_two_le_adjEigenvalues_lineGraph (G.iteratedLineGraph n) j
  have hd4_real : (4 : ℝ) ≤ (iteratedLineDegree (n + 1) r : ℝ) := by exact_mod_cast hd4
  linarith

/-- **Ramane–Walikar Theorem** (2004): if `G₁` and `G₂` are `r`-regular finite simple graphs with
`3 ≤ r` on the same number of vertices, then for every `2 ≤ k`, their `k`-th iterated line graphs
have equal energy: `(G₁.iteratedLineGraph k).energy = (G₂.iteratedLineGraph k).energy`. -/
theorem energy_iteratedLineGraph_eq_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r k : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hr : 3 ≤ r) (hcard : Fintype.card V₁ = Fintype.card V₂) (hk : 2 ≤ k) :
    (G₁.iteratedLineGraph k).energy = (G₂.iteratedLineGraph k).energy := by
  rw [energy_iteratedLineGraph_of_three_le_of_two_le hG₁ hr hk,
    energy_iteratedLineGraph_of_three_le_of_two_le hG₂ hr hk,
    card_iteratedLineVerts_eq_of_isRegularOfDegree hG₁ hG₂ hcard (k - 1)]

end IteratedLineGraph

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses (`L(K₃)`, `L(K₄)`, `L(K₃,₃)`) -/

section ConcreteWitnesses

/-- The line graph of `completeGraph (Fin 3)` (`K₃`) has energy `4`. -/
theorem energy_lineGraph_completeGraph_fin_three :
    (completeGraph (Fin 3)).lineGraph.energy = 4 := by
  have hreg : (completeGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using IsRegularOfDegree.top (V := Fin 3)
  have heq : (completeGraph (Fin 3)).lineGraph.energy = (completeGraph (Fin 3)).energy := by
    rw [energy_eq_sum_map_abs_adjSpectrum, energy_eq_sum_map_abs_adjSpectrum,
      adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly,
      charpoly_lineGraph_of_isRegularOfDegree_two hreg]
  rw [heq, SimpleGraph.energy_def]
  have h0 : (completeGraph (Fin 3)).adjEigenvalues ⟨0, by simp⟩ = 2 := by
    have h := largestEigenvalue_top (V := Fin 3)
    rw [largestEigenvalue_def] at h
    have h' : (completeGraph (Fin 3)).adjEigenvalues ⟨0, by simp⟩ = (3 : ℝ) - 1 := by
      simpa [completeGraph] using h
    linarith
  have h1 : (completeGraph (Fin 3)).adjEigenvalues ⟨1, by simp⟩ = -1 :=
    adjEigenvalues_top_of_ne_zero (V := Fin 3) (by decide)
  have h2 : (completeGraph (Fin 3)).adjEigenvalues ⟨2, by simp⟩ = -1 :=
    adjEigenvalues_top_of_ne_zero (V := Fin 3) (by decide)
  have hsum : (∑ i : Fin (Fintype.card (Fin 3)), |(completeGraph (Fin 3)).adjEigenvalues i|) =
      |(completeGraph (Fin 3)).adjEigenvalues ⟨0, by simp⟩| +
        |(completeGraph (Fin 3)).adjEigenvalues ⟨1, by simp⟩| +
        |(completeGraph (Fin 3)).adjEigenvalues ⟨2, by simp⟩| := by
    let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three]
    rfl
  rw [hsum, h0, h1, h2]
  norm_num

/-- The line graph of `completeGraph (Fin 4)` (`K₄`) has energy `8`, witnessing
`IsRegularOfDegree.energy_lineGraph_of_two_sub_le` at `r = 3` (`λ_i(K₄) ∈ {3, -1} ⊆ [-1, ∞)`). -/
theorem energy_lineGraph_completeGraph_fin_four :
    (completeGraph (Fin 4)).lineGraph.energy = 8 := by
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using IsRegularOfDegree.top (V := Fin 4)
  have hle : ∀ i : Fin (Fintype.card (Fin 4)),
      (2 : ℝ) - (3 : ℕ) ≤ (completeGraph (Fin 4)).adjEigenvalues i := by
    intro i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hi
      rw [hi0, ← largestEigenvalue_def]
      have h' : (completeGraph (Fin 4)).largestEigenvalue = (4 : ℝ) - 1 := by
        simp [completeGraph]
      rw [h']
      norm_num
    · rw [adjEigenvalues_top_of_ne_zero (V := Fin 4) hi]
      norm_num
  rw [hreg.energy_lineGraph_of_two_sub_le (by omega) hle, Fintype.card_fin]
  norm_num

private lemma isRegularOfDegree_completeBipartiteGraph_three_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
  rintro (i | j)
  · have h := (completeBipartiteGraph (Fin 3) (Fin 3)).degree_eq_sum_if_adj (R := ℕ) (.inl i)
    rw [Nat.cast_id, Fintype.sum_sum_type] at h
    simpa [completeBipartiteGraph] using h
  · have h := (completeBipartiteGraph (Fin 3) (Fin 3)).degree_eq_sum_if_adj (R := ℕ) (.inr j)
    rw [Nat.cast_id, Fintype.sum_sum_type] at h
    simpa [completeBipartiteGraph] using h

/-- Real characteristic polynomial of the line graph of `K₃,₃`:
`(X + 2) ^ 4 * (X - 1) ^ 4 * (X - 4)`. -/
theorem charpoly_lineGraph_completeBipartiteGraph_three_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) ^ 4 * (Polynomial.X - 1) ^ 4 * (Polynomial.X - 4) := by
  have hreg : (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 :=
    isRegularOfDegree_completeBipartiteGraph_three_three
  have hcardV : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  have h2q := hreg.two_mul_card_edgeFinset
  rw [← (completeBipartiteGraph (Fin 3) (Fin 3)).card_edgeSet] at h2q
  have hcardE : Fintype.card (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet = 9 := by omega
  have hcharG : ((completeBipartiteGraph (Fin 3) (Fin 3)).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 9) := by
    have hadj : (completeBipartiteGraph (Fin 3) (Fin 3)).adjMatrix ℝ =
        ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))).adjMatrix ℝ := by
      ext x y
      simp only [adjMatrix_apply]
      rcases x with x | x <;> rcases y with y | y <;>
        simp [completeBipartiteGraph, SimpleGraph.join]
    rw [hadj, charpoly_adjMatrix_join_bot_bot ℝ]
    simp only [Fintype.card_fin]
    norm_num
  rw [hreg.charpoly_lineGraph_of_two_le (by omega) ℝ, hcardE, hcardV, hcharG]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.ofNat_comp, Nat.cast_ofNat, map_ofNat]
  ring

/-- The line graph of `K₃,₃` (`3`-regular on `6` vertices, minimum eigenvalue `-3 < 2 - 3 = -1`)
has energy `16 ≠ 12 = 2 * 6 * (3 - 2)`, witnessing sharpness of the eigenvalue lower-bound
hypothesis in `IsRegularOfDegree.energy_lineGraph_of_two_sub_le`. -/
theorem energy_lineGraph_completeBipartiteGraph_three_three
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] :
    (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.energy = 16 := by
  have hC2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X + Polynomial.C (2 : ℝ) := by rw [map_ofNat]
  have hC1 : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C (1 : ℝ) := by rw [map_one]
  have hC4 : (Polynomial.X - 4 : ℝ[X]) = Polynomial.X - Polynomial.C (4 : ℝ) := by rw [map_ofNat]
  have hp1 : ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ 4).Monic :=
    (Polynomial.monic_X_add_C (2 : ℝ)).pow 4
  have hp2 : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ 4).Monic :=
    (Polynomial.monic_X_sub_C (1 : ℝ)).pow 4
  have hp3 : (Polynomial.X - Polynomial.C (4 : ℝ)).Monic := Polynomial.monic_X_sub_C (4 : ℝ)
  have hcp : ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.adjMatrix ℝ).charpoly =
      ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ 4 * (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 4) *
        (Polynomial.X - Polynomial.C (4 : ℝ)) := by
    rw [charpoly_lineGraph_completeBipartiteGraph_three_three, hC2, hC1, hC4]
  rw [energy_eq_sum_map_abs_adjSpectrum, adjSpectrum_eq_roots_charpoly, hcp,
    Polynomial.roots_mul (mul_ne_zero (hp1.mul hp2).ne_zero hp3.ne_zero),
    Polynomial.roots_mul (mul_ne_zero hp1.ne_zero hp2.ne_zero),
    Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_add_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
  norm_num

end ConcreteWitnesses

end SimpleGraph
