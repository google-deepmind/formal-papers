module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.IncMatrix
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# Line-Graph Spectra, Vertex-Edge Incidence Identities, and Regular Graph Eigenvalues

This module develops the spectral theory of line graphs on top of
`TauCeti.Combinatorics.SimpleGraph.Spectrum`, `TauCeti.Combinatorics.SimpleGraph.IncMatrix`,
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues`, and Mathlib's `SimpleGraph.lineGraph`
(see Cvetković–Rowlinson–Simić, *An Introduction to the Theory of Graph Spectra*, 2009;
Godsil–Royle, *Algebraic Graph Theory*, 2001):

1. **Scaled Weinstein–Aronszajn / Sylvester determinant identity**:
   `Matrix.pow_mul_det_smul_one_sub_mul_comm` gives
   $a^{|m|} \det(a I_n - B A) = a^{|n|} \det(a I_m - A B)$ over any commutative ring.
2. **Computable line-graph adjacency decidability and unsigned incidence identities**:
   `SimpleGraph.LineGraphSpectrum.instDecidableRelLineGraphAdj` provides a computable scoped
   `DecidableRel G.lineGraph.Adj` instance from `[DecidableEq V]`. Over `TauCeti`'s
   `SimpleGraph.unsignedIncMatrix`, row and column sums equal `G.degree v` and `2`, and for an
   $r$-regular graph $G$, $U U^T = A(G) + r I = 2 r I - L(G)$.
3. **General line-graph degrees**: for every edge $e \in E(G)$ of any finite simple graph $G$,
   $\deg_{\mathcal{L}(G)}(e) + 2 = \sum_{v \in e} \deg_G(v)$.
4. **Characteristic polynomial and spectrum of $\mathcal{L}(G)$**: for any $r$-regular graph $G$,
   we establish the real determinant factorization of $a I - b(A(\mathcal{L}(G)) + 2 I)$, the
   unconditional polynomial identity
   $(X + 2)^{|V|} \chi_{A(\mathcal{L}(G))}(X) = (X + 2)^{|E(G)|} \chi_{A(G) + (r - 2) I}(X)$
   over any commutative ring $R$, and for $|V| \le |E(G)|$ the full characteristic polynomial and
   real adjacency/Laplacian spectrum formulas over `SimpleGraph.adjSpectrum` and
   `SimpleGraph.lapSpectrum`.
5. **Concrete witnesses**: spectral computations for $\mathcal{L}(K_3)$, $\mathcal{L}(C_4)$,
   and $\mathcal{L}(K_4)$.

## Main declarations

- **Matrix identity**: `Matrix.pow_mul_det_smul_one_sub_mul_comm`.
- **Line-graph decidability and unsigned incidence calculus**:
  `SimpleGraph.LineGraphSpectrum.instDecidableRelLineGraphAdj`,
  `SimpleGraph.sum_unsignedIncMatrix_row`, `SimpleGraph.sum_unsignedIncMatrix_col`,
  `SimpleGraph.IsRegularOfDegree.unsignedIncMatrix_mul_transpose_eq_adjMatrix_add`,
  `SimpleGraph.IsRegularOfDegree.unsignedIncMatrix_mul_transpose_eq_two_mul_sub_lapMatrix`.
- **General line-graph degrees**: `SimpleGraph.card_lineGraph_neighborFinset_eq`.
- **Line-graph spectra of regular graphs**:
  `SimpleGraph.IsRegularOfDegree.det_smul_one_sub_smul_add_two_adjMatrix_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.pow_mul_charpoly_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.charpoly_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.adjSpectrum_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.adjSpectrum_lineGraph_lapMatrix`,
  `SimpleGraph.IsRegularOfDegree.adjSpectrum_lineGraph_eq_map_lapSpectrum`.
- **Concrete witnesses**: `SimpleGraph.lineGraph_degree_completeGraph_fin_three`,
  `SimpleGraph.charpoly_adjMatrix_lineGraph_completeGraph_fin_three`,
  `SimpleGraph.adjSpectrum_lineGraph_completeGraph_fin_three`,
  `SimpleGraph.lineGraph_degree_cycleGraph_four`,
  `SimpleGraph.charpoly_adjMatrix_lineGraph_cycleGraph_four`,
  `SimpleGraph.adjSpectrum_lineGraph_cycleGraph_four`,
  `SimpleGraph.lineGraph_degree_completeGraph_fin_four`,
  `SimpleGraph.charpoly_adjMatrix_lineGraph_completeGraph_fin_four`,
  `SimpleGraph.adjSpectrum_lineGraph_completeGraph_fin_four`.

## References

* Indranil Mukherjee, Suvra Kanti Chakraborty, Arpita Das, *Spectra of T-vertex and T-edge
  neighbourhood corona of Two Graphs*, arXiv:2509.12342 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Polynomial

namespace Matrix

/-- **Scaled Weinstein–Aronszajn / Sylvester determinant identity**: for rectangular matrices
`A : Matrix m n S` and `B : Matrix n m S` over any commutative ring `S` and any scalar `a : S`,
`a ^ card m * det (a • 1 - B * A) = a ^ card n * det (a • 1 - A * B)`. -/
theorem pow_mul_det_smul_one_sub_mul_comm {m n S : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing S] (A : Matrix m n S) (B : Matrix n m S) (a : S) :
    a ^ Fintype.card m * (a • (1 : Matrix n n S) - B * A).det =
      a ^ Fintype.card n * (a • (1 : Matrix m m S) - A * B).det := by
  have hmul :
      Matrix.fromBlocks (1 : Matrix m m S) 0 (-B) (a • (1 : Matrix n n S)) *
          Matrix.fromBlocks (a • (1 : Matrix m m S)) A B (1 : Matrix n n S) =
        Matrix.fromBlocks (a • (1 : Matrix m m S)) A 0 (a • (1 : Matrix n n S) - B * A) := by
    rw [Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  have hdet := congrArg Matrix.det hmul
  simpa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_one₂₂] using hdet.symm

end Matrix

namespace SimpleGraph

private lemma matrix_scalar_eq_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (x : R) :
    Matrix.scalar n x = x • (1 : Matrix n n R) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma eval_charpoly_eq_det_sub {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) :
    M.charpoly.eval x = (x • (1 : Matrix n n R) - M).det := by
  rw [← matrix_scalar_eq_smul_one, Matrix.eval_charpoly]

private lemma det_sub_adjMatrix_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det =
      ∏ i : Fin (Fintype.card V), (x - G.adjEigenvalues i) := by
  rw [← eval_charpoly_eq_det_sub, G.charpoly_adjMatrix_eq_prod, G.adjSpectrum_def,
    Multiset.map_map, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp [Finset.prod_eq_multiset_prod]

namespace LineGraphSpectrum

/-- Scoped decidability of adjacency in the line graph `G.lineGraph` whenever vertex equality on
`V` is decidable. -/
scoped instance instDecidableRelLineGraphAdj
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦
  let d : Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) :=
    Quot.recOnSubsingleton
      (motive := fun s ↦ Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ s ∧ v ∈ (e₂ : Sym2 V)))
      (e₁ : Sym2 V)
      fun ⟨a, b⟩ ↦ decidable_of_iff (e₁ ≠ e₂ ∧ (a ∈ (e₂ : Sym2 V) ∨ b ∈ (e₂ : Sym2 V)))
        (and_congr_right' ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Sym2.mem_mk_left a b, ha⟩)
            (fun hb ↦ ⟨b, Sym2.mem_mk_right a b, hb⟩),
          fun ⟨_, hv₁, hv₂⟩ ↦ (Sym2.mem_iff.mp hv₁).elim (fun h ↦ h ▸ Or.inl hv₂)
            (fun h ↦ h ▸ Or.inr hv₂)⟩)
  @decidable_of_iff _ _ lineGraph_adj_iff_exists.symm d

end LineGraphSpectrum

section IncidenceGram

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row sum of `G.unsignedIncMatrix R`: at each vertex `v`, `∑ e, U(G)_{v,e} = deg_G(v)`. -/
theorem sum_unsignedIncMatrix_row (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [NonAssocSemiring R] (v : V) :
    ∑ e : G.edgeSet, G.unsignedIncMatrix R v e = (G.degree v : R) := by
  simp only [unsignedIncMatrix_apply, Finset.sum_boole]
  congr 1
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ (e : Sym2 V))
    (fun e he ↦ G.mem_incidenceFinset.mpr ⟨e.property, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ?_)
  obtain ⟨hs₁, hs₂⟩ := G.mem_incidenceFinset.mp hs
  exact ⟨⟨s, hs₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂⟩, rfl⟩

/-- Column sum of `G.unsignedIncMatrix R`: at each edge `e`, `∑ v, U(G)_{v,e} = 2`. -/
theorem sum_unsignedIncMatrix_col (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [NonAssocSemiring R] (e : G.edgeSet) :
    ∑ v : V, G.unsignedIncMatrix R v e = 2 := by
  simpa only [unsignedIncMatrix_apply_eq_incMatrix] using
    G.sum_incMatrix_apply_of_mem_edgeSet (R := R) e.property

/-- For an `r`-regular finite simple graph `G`, $U(G) U(G)^T = A(G) + r I_n$. -/
theorem IsRegularOfDegree.unsignedIncMatrix_mul_transpose_eq_adjMatrix_add {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    (R : Type*) [NonAssocSemiring R] :
    G.unsignedIncMatrix R * (G.unsignedIncMatrix R)ᵀ = G.adjMatrix R + (r : R) • 1 := by
  rw [G.unsignedIncMatrix_mul_transpose R, G.signlessLapMatrix_def R, add_comm]
  congr 1
  ext u v
  by_cases huv : u = v
  · subst huv; simp [degMatrix, hG.degree_eq u]
  · simp [degMatrix, huv]

/-- For an `r`-regular finite simple graph `G` over a ring `R`,
$U(G) U(G)^T = 2 r I_n - L(G)$. -/
theorem IsRegularOfDegree.unsignedIncMatrix_mul_transpose_eq_two_mul_sub_lapMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (R : Type*) [Ring R] :
    G.unsignedIncMatrix R * (G.unsignedIncMatrix R)ᵀ = (2 * (r : R)) • 1 - G.lapMatrix R := by
  rw [hG.unsignedIncMatrix_mul_transpose_eq_adjMatrix_add R, SimpleGraph.lapMatrix]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
      hG.degree_eq u, smul_eq_mul, mul_one, two_mul, zero_add, sub_zero, add_sub_cancel_right]
  · simp [degMatrix, huv]

private lemma transpose_mul_unsignedIncMatrix_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] (R : Type*) [NonAssocSemiring R] :
    (G.unsignedIncMatrix R)ᵀ * G.unsignedIncMatrix R =
      (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) + G.lineGraph.adjMatrix R := by
  ext e f
  by_cases hef : e = f
  · subst hef
    have hsq :
        ((G.unsignedIncMatrix R)ᵀ * G.unsignedIncMatrix R) e e =
          ∑ v : V, G.unsignedIncMatrix R v e := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, unsignedIncMatrix_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : v ∈ (e : Sym2 V) <;> simp [h]
    rw [hsq, G.sum_unsignedIncMatrix_col R e]
    simp [SimpleGraph.irrefl]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, unsignedIncMatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, adjMatrix_apply, hef, ↓reduceIte,
      smul_zero, zero_add]
    by_cases hadj : G.lineGraph.Adj e f
    · simp only [hadj, ↓reduceIte]
      obtain ⟨_, v₀, hv₀e, hv₀f⟩ := lineGraph_adj_iff_exists.mp hadj
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀e, hv₀f]
      · intro v _ hvv₀
        by_cases hve : v ∈ (e : Sym2 V)
        · by_cases hvf : v ∈ (f : Sym2 V)
          · have he' : (e : Sym2 V) = s(v, v₀) := (Sym2.mem_and_mem_iff hvv₀).mp ⟨hve, hv₀e⟩
            have hf' : (f : Sym2 V) = s(v, v₀) := (Sym2.mem_and_mem_iff hvv₀).mp ⟨hvf, hv₀f⟩
            exact absurd (Subtype.ext (he'.trans hf'.symm)) hef
          · simp [hve, hvf]
        · simp [hve]
      · intro h0; exact absurd (Finset.mem_univ v₀) h0
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hve : v ∈ (e : Sym2 V)
      · by_cases hvf : v ∈ (f : Sym2 V)
        · exact absurd (lineGraph_adj_iff_exists.mpr ⟨hef, v, hve, hvf⟩) hadj
        · simp [hve, hvf]
      · simp [hve]

end IncidenceGram

section LineGraphDegrees

private lemma card_subtype_adj_ne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    Fintype.card {w : V // G.Adj a w ∧ w ≠ b} + 1 = G.degree a := by
  rw [← card_neighborSet_eq_degree]
  let g : G.neighborSet a ≃ Option {w : V // G.Adj a w ∧ w ≠ b} :=
    { toFun := fun ⟨w, hw⟩ ↦ if hwb : w = b then none else some ⟨w, hw, hwb⟩
      invFun := fun
        | none => ⟨b, hab⟩
        | some ⟨w, hw, _⟩ => ⟨w, hw⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only
        split_ifs with hwb
        · subst hwb; rfl
        · rfl
      right_inv := fun x ↦ by
        rcases x with _ | ⟨w, hw, hwb⟩
        · simp
        · simp [hwb] }
  rw [Fintype.card_congr g, Fintype.card_option]

variable {V : Type*} [Fintype V]

/-- Degree of an edge `e` in `G.lineGraph`: `G.lineGraph.degree e + 2 = ∑ v ∈ e, G.degree v`. -/
theorem card_lineGraph_neighborFinset_eq [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] (e : G.edgeSet) :
    G.lineGraph.degree e + 2 = ∑ v ∈ (e : Sym2 V).toFinset, G.degree v := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hne : a ≠ b := G.ne_of_adj hs
  have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := Sym2.toFinset_mk_eq
  rw [hto, Finset.sum_pair hne]
  let e₀ : G.edgeSet := ⟨s(a, b), hs⟩
  let f : G.lineGraph.neighborSet e₀ ≃
      ({w : V // G.Adj a w ∧ w ≠ b} ⊕ {w : V // G.Adj b w ∧ w ≠ a}) :=
    { toFun := fun ⟨e', he'⟩ ↦
        let hadj := lineGraph_adj_iff_exists.1 he'
        have hmem : a ∈ (e' : Sym2 V) ∨ b ∈ (e' : Sym2 V) := by
          obtain ⟨v, hv1, hv2⟩ := hadj.2
          rcases Sym2.mem_iff.1 hv1 with rfl | rfl <;> [exact Or.inl hv2; exact Or.inr hv2]
        if ha : a ∈ (e' : Sym2 V) then
          let w := Sym2.Mem.other' ha
          have hw_adj : G.Adj a w := by
            have hspec : s(a, w) = (e' : Sym2 V) := Sym2.other_spec' ha
            rw [← mem_edgeSet, hspec]
            exact e'.property
          have hw_ne : w ≠ b := by
            intro hwb
            apply hadj.1
            apply Subtype.ext
            have hspec : s(a, w) = (e' : Sym2 V) := Sym2.other_spec' ha
            rw [← hspec, hwb]
          Sum.inl ⟨w, hw_adj, hw_ne⟩
        else
          have hb : b ∈ (e' : Sym2 V) := hmem.resolve_left ha
          let w := Sym2.Mem.other' hb
          have hw_adj : G.Adj b w := by
            have hspec : s(b, w) = (e' : Sym2 V) := Sym2.other_spec' hb
            rw [← mem_edgeSet, hspec]
            exact e'.property
          have hw_ne : w ≠ a := by
            intro hwa
            apply ha
            have hspec : s(b, w) = (e' : Sym2 V) := Sym2.other_spec' hb
            rw [← hspec, hwa]
            exact Sym2.mem_mk_right b a
          Sum.inr ⟨w, hw_adj, hw_ne⟩
      invFun := fun
        | Sum.inl ⟨w, haw, hwb⟩ =>
          ⟨⟨s(a, w), haw⟩, lineGraph_adj_iff_exists.2
            ⟨fun heq ↦ by
              have hs' : s(a, b) = s(a, w) := congrArg Subtype.val heq
              rw [Sym2.eq_iff] at hs'
              rcases hs' with ⟨_, h⟩ | ⟨_, h⟩
              · exact hwb h.symm
              · exact hne h.symm,
              a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a w⟩⟩
        | Sum.inr ⟨w, hbw, hwa⟩ =>
          ⟨⟨s(b, w), hbw⟩, lineGraph_adj_iff_exists.2
            ⟨fun heq ↦ by
              have hs' : s(a, b) = s(b, w) := congrArg Subtype.val heq
              rw [Sym2.eq_iff] at hs'
              rcases hs' with ⟨h, _⟩ | ⟨h1, _⟩
              · exact hne h
              · exact hwa h1.symm,
              b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b w⟩⟩
      left_inv := fun ⟨⟨e', he'⟩, hadj⟩ ↦ by
        dsimp only
        split_ifs with ha
        · apply Subtype.ext; apply Subtype.ext
          exact Sym2.other_spec' ha
        · apply Subtype.ext; apply Subtype.ext
          exact Sym2.other_spec' _
      right_inv := fun x ↦ by
        rcases x with ⟨w, haw, hwb⟩ | ⟨w, hbw, hwa⟩
        · have ha : a ∈ (s(a, w) : Sym2 V) := Sym2.mem_mk_left a w
          simp only [ha, ↓reduceDIte]
          apply congrArg Sum.inl
          apply Subtype.ext
          have hspec := Sym2.other_spec' ha
          rw [Sym2.eq_iff] at hspec
          rcases hspec with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact False.elim (haw.ne h1)
        · have ha : a ∉ (s(b, w) : Sym2 V) := by
            simp [Sym2.mem_iff, hne, hwa.symm]
          simp only [ha, ↓reduceDIte]
          apply congrArg Sum.inr
          apply Subtype.ext
          have hb : b ∈ (s(b, w) : Sym2 V) := Sym2.mem_mk_left b w
          have hspec := Sym2.other_spec' hb
          rw [Sym2.eq_iff] at hspec
          rcases hspec with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact False.elim (hbw.ne h1) }
  have hcard1 : Fintype.card {w : V // G.Adj a w ∧ w ≠ b} + 1 = G.degree a :=
    card_subtype_adj_ne G hs
  have hcard2 : Fintype.card {w : V // G.Adj b w ∧ w ≠ a} + 1 = G.degree b :=
    card_subtype_adj_ne G hs.symm
  rw [← card_neighborSet_eq_degree, Fintype.card_congr f, Fintype.card_sum]
  omega

end LineGraphDegrees

section LineGraphSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real determinant factorization of `a • I_m - b • (A(L(G)) + 2 • I_m)` for an `r`-regular
graph `G` when `a ≠ 0`, valid for arbitrary vertex and edge counts via integer-exponent scaling
`a ^ (|E(G)| - |V|)`. -/
theorem IsRegularOfDegree.det_smul_one_sub_smul_add_two_adjMatrix_lineGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a • (1 : Matrix G.edgeSet G.edgeSet ℝ) -
        b • (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1)).det =
      a ^ ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ)) *
        ∏ i : Fin (Fintype.card V), (a - b * (G.adjEigenvalues i + (r : ℝ))) := by
  have hgram :
      G.lineGraph.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) =
        (G.unsignedIncMatrix ℝ)ᵀ * G.unsignedIncMatrix ℝ := by
    rw [G.transpose_mul_unsignedIncMatrix_aux ℝ, add_comm]
  rw [hgram]
  have hsylv :=
    Matrix.pow_mul_det_smul_one_sub_mul_comm (b • G.unsignedIncMatrix ℝ) (G.unsignedIncMatrix ℝ)ᵀ a
  simp only [Matrix.mul_smul, Matrix.smul_mul] at hsylv
  have hrhs :
      (a • (1 : Matrix V V ℝ) - b • (G.unsignedIncMatrix ℝ * (G.unsignedIncMatrix ℝ)ᵀ)).det =
        ∏ i : Fin (Fintype.card V), (a - b * (G.adjEigenvalues i + (r : ℝ))) := by
    rw [hG.unsignedIncMatrix_mul_transpose_eq_adjMatrix_add ℝ]
    by_cases hb : b = 0
    · subst hb; simp
    · have hmat :
          a • (1 : Matrix V V ℝ) - b • (G.adjMatrix ℝ + (r : ℝ) • (1 : Matrix V V ℝ)) =
            b • ((a / b - (r : ℝ)) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) := by
        ext u v
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        field_simp [hb]
        ring
      rw [hmat, Matrix.det_smul, det_sub_adjMatrix_eq_prod]
      have hpow : b ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), b := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hb]
      ring
  rw [hrhs] at hsylv
  have haV : a ^ Fintype.card V ≠ 0 := pow_ne_zero _ ha
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, eq_div_iff haV, mul_comm]
  exact hsylv

/-- Unconditional polynomial relation between the adjacency characteristic polynomial of the line
graph `G.lineGraph` and that of `A(G) + (r - 2) • 1` for an `r`-regular graph `G` over any
commutative ring `R`:
`(X + 2) ^ card V * χ(A(L(G))) = (X + 2) ^ card E(G) * χ(A(G) + (r - 2) • 1)`. -/
theorem IsRegularOfDegree.pow_mul_charpoly_lineGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (R : Type*) [CommRing R] :
    (Polynomial.X + Polynomial.C (2 : R)) ^ Fintype.card V *
        (G.lineGraph.adjMatrix R).charpoly =
      (Polynomial.X + Polynomial.C (2 : R)) ^ Fintype.card G.edgeSet *
        (G.adjMatrix R + ((r : R) - 2) • (1 : Matrix V V R)).charpoly := by
  let A : Matrix V G.edgeSet R[X] := (G.unsignedIncMatrix R).map Polynomial.C
  let B : Matrix G.edgeSet V R[X] := ((G.unsignedIncMatrix R)ᵀ).map Polynomial.C
  have hsylv := Matrix.pow_mul_det_smul_one_sub_mul_comm A B (Polynomial.X + Polynomial.C (2 : R))
  have hBA :
      (Polynomial.X + Polynomial.C (2 : R)) • (1 : Matrix G.edgeSet G.edgeSet R[X]) - B * A =
        (G.lineGraph.adjMatrix R).charmatrix := by
    have hmul : B * A = ((G.unsignedIncMatrix R)ᵀ * G.unsignedIncMatrix R).map Polynomial.C := by
      refine Matrix.ext fun e₁ e₂ ↦ ?_
      simp only [A, B, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
    rw [hmul, G.transpose_mul_unsignedIncMatrix_aux R]
    refine Matrix.ext fun e₁ e₂ ↦ ?_
    by_cases he : e₁ = e₂
    · subst he
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne, he]
  have hAB :
      (Polynomial.X + Polynomial.C (2 : R)) • (1 : Matrix V V R[X]) - A * B =
        (G.adjMatrix R + ((r : R) - 2) • (1 : Matrix V V R)).charmatrix := by
    have hmul : A * B = (G.unsignedIncMatrix R * (G.unsignedIncMatrix R)ᵀ).map Polynomial.C := by
      refine Matrix.ext fun u v ↦ ?_
      simp only [A, B, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
    rw [hmul, hG.unsignedIncMatrix_mul_transpose_eq_adjMatrix_add R]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.map_apply,
        Matrix.add_apply, Matrix.charmatrix_apply_eq, smul_eq_mul, mul_one, map_add, map_sub,
        map_natCast, map_ofNat]
      ring
    · simp [Matrix.charmatrix_apply_ne, huv]
  rw [hBA, hAB] at hsylv
  simpa only [Matrix.charpoly] using hsylv

/-- Characteristic polynomial of `G.lineGraph` for an `r`-regular graph `G` with
`card V ≤ card E(G)` over any commutative ring `R`. -/
theorem IsRegularOfDegree.charpoly_lineGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (R : Type*) [CommRing R] (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    (G.lineGraph.adjMatrix R).charpoly =
      (G.adjMatrix R + ((r : R) - 2) • (1 : Matrix V V R)).charpoly *
        (Polynomial.X + Polynomial.C (2 : R)) ^ (Fintype.card G.edgeSet - Fintype.card V) := by
  have hpow := hG.pow_mul_charpoly_lineGraph R
  rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc] at hpow
  have hreg := ((Polynomial.monic_X_add_C (2 : R)).pow (Fintype.card V)).isRegular.left hpow
  rw [hreg, mul_comm]

/-- Adjacency spectrum multiset of the line graph of an `r`-regular graph `G` with
`card V ≤ card E(G)` in terms of the characteristic roots of `A(G) + (r - 2) • 1` and `-2` with
multiplicity `card E(G) - card V`. -/
theorem IsRegularOfDegree.adjSpectrum_lineGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.adjSpectrum =
      (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)).charpoly.roots +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  have hne₁ : (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hne₂ :
      (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card G.edgeSet - Fintype.card V) ≠ 0 :=
    ((Polynomial.monic_X_add_C (2 : ℝ)).pow _).ne_zero
  have hX2 : Polynomial.X + Polynomial.C (2 : ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
    simp [sub_neg_eq_add]
  rw [adjSpectrum_eq_roots_charpoly, hG.charpoly_lineGraph ℝ hle,
    Polynomial.roots_mul (mul_ne_zero hne₁ hne₂), hX2, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Adjacency spectrum multiset of the line graph of an `r`-regular graph `G` with
`card V ≤ card E(G)` in terms of the characteristic roots of `2 * (r - 1) • 1 - L(G)` and `-2`
with multiplicity `card E(G) - card V`. -/
theorem IsRegularOfDegree.adjSpectrum_lineGraph_lapMatrix {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.adjSpectrum =
      ((2 * ((r : ℝ) - 1)) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).charpoly.roots +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  have hmat :
      G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ) =
        (2 * ((r : ℝ) - 1)) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply,
        SimpleGraph.irrefl, ↓reduceIte, hG.degree_eq u, smul_eq_mul, mul_one]
      ring
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv]
  rw [hG.adjSpectrum_lineGraph hle, hmat]

/-- Adjacency spectrum multiset of the line graph of an `r`-regular graph `G` with
`card V ≤ card E(G)` expressed directly in terms of `G.lapSpectrum` via `μ ↦ 2 * (r - 1) - μ`. -/
theorem IsRegularOfDegree.adjSpectrum_lineGraph_eq_map_lapSpectrum
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.adjSpectrum =
      G.lapSpectrum.map (fun μ : ℝ ↦ 2 * ((r : ℝ) - 1) - μ) +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  have hchar :
      (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)).charpoly =
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2)) := by
    refine Polynomial.funext fun x ↦ ?_
    rw [eval_charpoly_eq_det_sub, Polynomial.eval_prod]
    have hshift :
        x • (1 : Matrix V V ℝ) - (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)) =
          (x - ((r : ℝ) - 2)) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hshift, det_sub_adjMatrix_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hG.adjSpectrum_lineGraph hle, hchar,
    Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  congr 1
  rw [G.lapSpectrum_eq_map_lapEigenvalues, Multiset.map_map]
  have hrev :
      (Finset.univ : Finset (Fin (Fintype.card V))).val =
        Finset.univ.val.map Fin.revPerm := by
    have h := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := Fintype.card V)))
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using h.symm
  conv_lhs => rw [hrev]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, (hG.lapEigenvalues_eq G i).1]
  ring

end LineGraphSpectrum

section Witnesses

open scoped LineGraphSpectrum

private def cycleFourIsoK22 : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
      invFun := fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [completeBipartiteGraph_adj] <;> decide

private lemma completeGraph_fin_three_reg : (completeGraph (Fin 3)).IsRegularOfDegree 2 :=
  fun v ↦ by fin_cases v <;> decide

private lemma card_edgeSet_completeGraph_fin_three :
    Fintype.card (completeGraph (Fin 3)).edgeSet = 3 := by
  rw [← SimpleGraph.edgeFinset_card]
  decide

private lemma cycleGraph_four_reg : (cycleGraph 4).IsRegularOfDegree 2 :=
  fun v ↦ by fin_cases v <;> decide

private lemma card_edgeSet_cycleGraph_four :
    Fintype.card (cycleGraph 4).edgeSet = 4 := by
  rw [← SimpleGraph.edgeFinset_card]
  decide

private lemma completeGraph_fin_four_reg : (completeGraph (Fin 4)).IsRegularOfDegree 3 :=
  fun v ↦ by fin_cases v <;> decide

private lemma card_edgeSet_completeGraph_fin_four :
    Fintype.card (completeGraph (Fin 4)).edgeSet = 6 := by
  rw [← SimpleGraph.edgeFinset_card]
  decide

private lemma lineGraph_degree_of_regular_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (e : G.edgeSet) :
    G.lineGraph.degree e + 2 = 2 * r := by
  classical
  have hsum := G.card_lineGraph_neighborFinset_eq e
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hne : a ≠ b := G.ne_of_adj hs
  have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := Sym2.toFinset_mk_eq
  rw [hto, Finset.sum_pair hne, hG a, hG b] at hsum
  omega

private lemma iso_charpoly_adjMatrix_eq_aux {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (R : Type*) [CommRing R] (e : G ≃g H) :
    (G.adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  have hreidx : (G.adjMatrix R).reindex e.toEquiv e.toEquiv = H.adjMatrix R := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply]
    exact if_congr (e.symm.map_rel_iff) rfl rfl
  rw [← hreidx, Matrix.charpoly_reindex]

/-- Every edge in `K_3` (`completeGraph (Fin 3)`) has degree `2` in
`(completeGraph (Fin 3)).lineGraph`. -/
theorem lineGraph_degree_completeGraph_fin_three
    (e : (completeGraph (Fin 3)).edgeSet) :
    (completeGraph (Fin 3)).lineGraph.degree e = 2 := by
  have h := lineGraph_degree_of_regular_aux completeGraph_fin_three_reg e
  omega

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `L(K_3)` is
`(X - 2) * (X + 1) ^ 2`. -/
theorem charpoly_adjMatrix_lineGraph_completeGraph_fin_three
    (R : Type*) [CommRing R] :
    ((completeGraph (Fin 3)).lineGraph.adjMatrix R).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (completeGraph (Fin 3)).edgeSet := by
    rw [Fintype.card_fin, card_edgeSet_completeGraph_fin_three]
  rw [completeGraph_fin_three_reg.charpoly_lineGraph R hle, card_edgeSet_completeGraph_fin_three,
    Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  have h22 : (((2 : ℕ) : R) - 2) = 0 := by norm_num
  rw [h22, zero_smul, add_zero, Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix]
  ring

/-- The real adjacency spectrum multiset of `L(K_3)` is `{2, -1, -1}`. -/
theorem adjSpectrum_lineGraph_completeGraph_fin_three :
    (completeGraph (Fin 3)).lineGraph.adjSpectrum = {2, -1, -1} := by
  have hpoly :
      ((completeGraph (Fin 3)).lineGraph.adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) := by
    rw [charpoly_adjMatrix_lineGraph_completeGraph_fin_three ℝ]
    simp only [map_ofNat, map_neg, map_one]
    ring
  rw [adjSpectrum_eq_roots_charpoly, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- Every edge in `C_4` (`cycleGraph 4`) has degree `2` in `(cycleGraph 4).lineGraph`. -/
theorem lineGraph_degree_cycleGraph_four
    (e : (cycleGraph 4).edgeSet) :
    (cycleGraph 4).lineGraph.degree e = 2 := by
  have h := lineGraph_degree_of_regular_aux cycleGraph_four_reg e
  omega

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `L(C_4)` is
`(X - 2) * X ^ 2 * (X + 2)`. -/
theorem charpoly_adjMatrix_lineGraph_cycleGraph_four
    (R : Type*) [CommRing R] :
    ((cycleGraph 4).lineGraph.adjMatrix R).charpoly =
      (Polynomial.X - 2) * Polynomial.X ^ 2 * (Polynomial.X + 2) := by
  classical
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (cycleGraph 4).edgeSet := by
    rw [Fintype.card_fin, card_edgeSet_cycleGraph_four]
  rw [cycleGraph_four_reg.charpoly_lineGraph R hle, card_edgeSet_cycleGraph_four,
    Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  norm_num
  rw [iso_charpoly_adjMatrix_eq_aux R cycleFourIsoK22]
  let J : Matrix (Fin 2) (Fin 2) R[X] := Matrix.of fun _ _ ↦ 1
  have hchar :
      ((completeBipartiteGraph (Fin 2) (Fin 2)).adjMatrix R).charmatrix =
        Matrix.fromBlocks ((Polynomial.X : R[X]) • (1 : Matrix (Fin 2) (Fin 2) R[X]))
          (-J) (-J) ((Polynomial.X : R[X]) • (1 : Matrix (Fin 2) (Fin 2) R[X])) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hij]
    · simp [J, Matrix.charmatrix_apply_ne]
    · simp [J, Matrix.charmatrix_apply_ne]
    · by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hij]
  rw [Matrix.charpoly, hchar, Matrix.det_fromBlocks_eq_det_add_mul_det_sub,
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp [J]
  ring

/-- The real adjacency spectrum multiset of `L(C_4)` is `{2, 0, 0, -2}`. -/
theorem adjSpectrum_lineGraph_cycleGraph_four :
    (cycleGraph 4).lineGraph.adjSpectrum = {2, 0, 0, -2} := by
  have hpoly :
      ((cycleGraph 4).lineGraph.adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          ((Polynomial.X * Polynomial.X) * (Polynomial.X - Polynomial.C (-2 : ℝ))) := by
    rw [charpoly_adjMatrix_lineGraph_cycleGraph_four ℝ]
    simp only [map_ofNat, map_neg]
    ring
  rw [adjSpectrum_eq_roots_charpoly, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero)
        (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero),
    Polynomial.roots_X_sub_C, Polynomial.roots_X, Polynomial.roots_X_sub_C]
  rfl

/-- Every edge in `K_4` (`completeGraph (Fin 4)`) has degree `4` in
`(completeGraph (Fin 4)).lineGraph`. -/
theorem lineGraph_degree_completeGraph_fin_four
    (e : (completeGraph (Fin 4)).edgeSet) :
    (completeGraph (Fin 4)).lineGraph.degree e = 4 := by
  have h := lineGraph_degree_of_regular_aux completeGraph_fin_four_reg e
  omega

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `L(K_4)` is
`(X - 4) * X ^ 3 * (X + 2) ^ 2`. -/
theorem charpoly_adjMatrix_lineGraph_completeGraph_fin_four
    (R : Type*) [CommRing R] :
    ((completeGraph (Fin 4)).lineGraph.adjMatrix R).charpoly =
      (Polynomial.X - 4) * Polynomial.X ^ 3 * (Polynomial.X + 2) ^ 2 := by
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (completeGraph (Fin 4)).edgeSet := by
    rw [Fintype.card_fin, card_edgeSet_completeGraph_fin_four]
    norm_num
  rw [completeGraph_fin_four_reg.charpoly_lineGraph R hle, card_edgeSet_completeGraph_fin_four,
    Fintype.card_fin]
  have h32 : (((3 : ℕ) : R) - 2) = 1 := by norm_num
  have hJ :
      (completeGraph (Fin 4)).adjMatrix R + (1 : Matrix (Fin 4) (Fin 4) R) =
        Matrix.of fun _ _ ↦ (1 : R) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hcharJ :
      (Matrix.of fun (_ _ : Fin 4) ↦ (1 : R)).charpoly =
        Polynomial.X ^ 3 * (Polynomial.X - 4) := by
    let A : Matrix (Fin 4) Unit R[X] := Matrix.of fun _ _ ↦ 1
    let B : Matrix Unit (Fin 4) R[X] := Matrix.of fun _ _ ↦ 1
    have hsylv := Matrix.pow_mul_det_smul_one_sub_mul_comm A B Polynomial.X
    have hAB :
        (Polynomial.X : R[X]) • (1 : Matrix (Fin 4) (Fin 4) R[X]) - A * B =
          (Matrix.of fun (_ _ : Fin 4) ↦ (1 : R)).charmatrix := by
      ext i j
      have hmul : (A * B) i j = 1 := by simp [A, B, Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij; simp [hmul, Matrix.charmatrix_apply_eq]
      · simp [hmul, Matrix.charmatrix_apply_ne, hij]
    have hBA :
        (Polynomial.X : R[X]) • (1 : Matrix Unit Unit R[X]) - B * A =
          Matrix.of fun _ _ ↦ (Polynomial.X - 4 : R[X]) := by
      ext ⟨⟩ ⟨⟩
      have hmul : (B * A) () () = (4 : R[X]) := by
        simp [A, B, Matrix.mul_apply]
      simp [hmul]
    rw [hAB, hBA, Fintype.card_fin, Fintype.card_unit, pow_one, Matrix.det_unique] at hsylv
    change Polynomial.X ^ 4 * (Polynomial.X - 4) =
        Polynomial.X * (Matrix.of fun (_ _ : Fin 4) ↦ (1 : R)).charpoly at hsylv
    rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, mul_assoc] at hsylv
    exact ((Polynomial.monic_X (R := R)).isRegular.left hsylv).symm
  rw [h32, one_smul, hJ, hcharJ]
  simp only [map_ofNat]
  ring

/-- The real adjacency spectrum multiset of `L(K_4)` is `{4, 0, 0, 0, -2, -2}`. -/
theorem adjSpectrum_lineGraph_completeGraph_fin_four :
    (completeGraph (Fin 4)).lineGraph.adjSpectrum = {4, 0, 0, 0, -2, -2} := by
  have hpoly :
      ((completeGraph (Fin 4)).lineGraph.adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (4 : ℝ)) *
          ((Polynomial.X ^ 3) * (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 2) := by
    rw [charpoly_adjMatrix_lineGraph_completeGraph_fin_four ℝ]
    simp only [map_ofNat, map_neg]
    ring
  rw [adjSpectrum_eq_roots_charpoly, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero)
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)))),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  rfl

end Witnesses

end SimpleGraph
