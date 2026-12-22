/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SchurMajorization
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Kirchhoff Spanning-Tree Bridge, Trace Formulas, and Complement Laplacian Spectra

This module bridges Mathlib's combinatorial graph Laplacian `SimpleGraph.lapMatrix` with the
weighted Laplacian `SimpleGraph.weightedLapMatrix` (`PaperLib.Combinatorics.MatrixTree.Laplacian`),
Schur diagonal majorization and singular PSD adjugate cofactor products
(`PaperLib.Analysis.Matrix.SchurMajorization`), and TauCeti's sorted Laplacian spectrum
`SimpleGraph.lapEigenvalues` (`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues`),
and derives the spectral theory of graph complements `Gᶜ`. All results are proved unconditionally
under standard Lean axioms:

1. **Kirchhoff & trace bridge**: identifies `G.lapMatrix R` with
   `G.weightedLapMatrix (fun _ _ ↦ 1)` over any `[AddCommGroupWithOne R]`, establishes ring-general
   trace and squared-trace degree formulas (`PaperLib.SimpleGraph.trace_lapMatrix`,
   `PaperLib.SimpleGraph.trace_lapMatrix_mul_self`, generalizing the real identities
   `trace_lapMatrix_eq_sum_degree` and `trace_lapMatrix_sq_eq_sum_degree_sq_add_degree` of
   `PaperLib.Combinatorics.SpectralGraph.LaplacianMoments` without duplicating them), proves
   Kirchhoff's unpinned cofactor and adjugate-trace spanning-tree formulas over `[CommRing R]`,
   proves Schur majorization of vertex degrees by `G.lapEigenvalues`, and derives Kirchhoff's
   spectral product/quotient formulas for `Fintype.card G.SpanningTree`.
2. **Complement Laplacian & spectrum (`Gᶜ`)**: proves `(⊤ : SimpleGraph V).lapMatrix R =
   |V| • 1 - 1 ⊗ 1`, establishes the complement eigenvalue pairing
   `Gᶜ.lapEigenvalues i = |V| - G.lapEigenvalues j` for `i + j + 2 = |V|` via orthogonal
   eigenbasis decomposition on `(ℝ ∙ ones)ᗮ ⊕ ℝ ∙ ones`, and evaluates the Laplacian spectra of
   `⊥` and `⊤`.
3. **Concrete `Fin 3` checks**: private non-vacuity checks for `⊤ : SimpleGraph (Fin 3)`,
   `pathGraph 3`, and `(pathGraph 3)ᶜ`.

## Main results

- **Kirchhoff & trace bridge**:
  `PaperLib.SimpleGraph.lapMatrix_eq_weightedLapMatrix_one`,
  `PaperLib.SimpleGraph.trace_lapMatrix`, `PaperLib.SimpleGraph.trace_lapMatrix_mul_self`,
  `PaperLib.SimpleGraph.adjugate_lapMatrix_eq_card_spanningTree`,
  `PaperLib.SimpleGraph.trace_adjugate_lapMatrix_eq_card_mul_spanningTree`,
  `PaperLib.SimpleGraph.deg_majorizedBy_lapEigenvalues`,
  `PaperLib.SimpleGraph.deg_majorizedBy_lapEigenvalues_fin`,
  `PaperLib.SimpleGraph.sum_lapEigenvalues_eq_sum_degree`,
  `PaperLib.SimpleGraph.sum_sq_lapEigenvalues_eq_sum_degree_sq_add_degree`,
  `PaperLib.SimpleGraph.card_spanningTree_mul_card_eq_prod_lapEigenvalues`,
  `PaperLib.SimpleGraph.card_spanningTree_eq_prod_lapEigenvalues_div`.
- **Complement Laplacian & spectrum**:
  `PaperLib.SimpleGraph.lapMatrix_top_eq_smul_one_sub_vecMulVec`,
  `PaperLib.SimpleGraph.lapEigenvalues_compl`, `PaperLib.SimpleGraph.lapEigenvalues_bot`,
  `PaperLib.SimpleGraph.lapEigenvalues_top`.

## References

* G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. **72** (1847), no. 12,
  497–508, doi:10.1002/andp.18471481202.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics **207**,
  Springer-Verlag, New York, 2001, Chapter 13, ISBN 0-387-95241-1,
  doi:10.1007/978-1-4613-0163-9.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2012,
  Chapters 1 and 13, ISBN 978-1-4614-1938-9, doi:10.1007/978-1-4614-1939-6.
* A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer Series in Statistics, Springer, New York, 2011, Chapter 9,
  ISBN 978-0-387-40087-7, doi:10.1007/978-0-387-68276-1.
* K. V. Chelpanov, *Alternative proof of upper bound for spanning trees in a graph*,
  arXiv:2103.00310 (2021) (source licensed under CC BY 4.0).

## Tags

spectral graph theory, graph Laplacian, Kirchhoff matrix-tree theorem, Schur majorization,
graph complement
-/

public section

open _root_.SimpleGraph
open scoped Matrix InnerProductSpace

namespace PaperLib.SimpleGraph

/-! ### 1. Kirchhoff Spanning-Tree and Trace Bridge -/

section KirchhoffTraceBridge

private lemma lapMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [AddGroupWithOne R]
    {i j : V} (hij : i ≠ j) :
    G.lapMatrix R i j = if G.Adj i j then -1 else 0 := by
  by_cases hadj : G.Adj i j <;> simp [G.lapMatrix_apply_of_ne hij, adjMatrix_apply, hadj]

/-- Over any `AddCommGroupWithOne R`, the combinatorial Laplacian `G.lapMatrix R` coincides with
the unit-weight Laplacian `G.weightedLapMatrix (fun _ _ ↦ 1)`. -/
theorem lapMatrix_eq_weightedLapMatrix_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [AddCommGroupWithOne R] :
    G.lapMatrix R = G.weightedLapMatrix (fun _ _ ↦ (1 : R)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [G.lapMatrix_apply_self, G.weightedLapMatrix_apply_same (fun _ _ ↦ (1 : R)) i,
      G.degree_eq_sum_if_adj (R := R) i]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [G.adj_comm]
  · rw [lapMatrix_apply_of_ne G R hij, G.weightedLapMatrix_apply_of_ne (fun _ _ ↦ (1 : R)) hij]

/-- Over any `AddCommGroupWithOne R`, the trace of `G.lapMatrix R` equals the sum of vertex
degrees `∑ v : V, (G.degree v : R)`. -/
theorem trace_lapMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [AddCommGroupWithOne R] :
    (G.lapMatrix R).trace = ∑ v : V, (G.degree v : R) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.diag_apply, G.lapMatrix_apply_self]

/-- Over any ring `R`, the trace of `G.lapMatrix R * G.lapMatrix R` equals
`∑ v : V, ((G.degree v : R) ^ 2 + (G.degree v : R))`. -/
theorem trace_lapMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    (G.lapMatrix R * G.lapMatrix R).trace =
      ∑ v : V, ((G.degree v : R) ^ 2 + (G.degree v : R)) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    G.lapMatrix_apply_self, ← sq]
  congr 1
  have hoff :
      ∑ w ∈ Finset.univ.erase v, G.lapMatrix R v w * G.lapMatrix R w v =
        ∑ w ∈ Finset.univ.erase v, if G.Adj v w then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : w ≠ v := Finset.ne_of_mem_erase hw
    rw [lapMatrix_apply_of_ne G R hne.symm, lapMatrix_apply_of_ne G R hne]
    by_cases hadj : G.Adj v w
    · simp [hadj, hadj.symm]
    · have hadj' : ¬G.Adj w v := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  rw [hoff]
  have hsum :
      (∑ w ∈ Finset.univ.erase v, if G.Adj v w then (1 : R) else 0) =
        ∑ w : V, if G.Adj v w then (1 : R) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ if G.Adj v w then (1 : R) else 0)
      (Finset.mem_univ v)]
    simp
  rw [hsum, ← G.degree_eq_sum_if_adj (R := R) v]

/-- **Kirchhoff's Matrix-Tree Theorem (cofactor form)**: over any commutative ring `R`, every entry
`(G.lapMatrix R).adjugate x y` equals `(Fintype.card G.SpanningTree : R)`. -/
theorem adjugate_lapMatrix_eq_card_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] (x y : V) :
    (G.lapMatrix R).adjugate x y = (Fintype.card G.SpanningTree : R) := by
  rw [lapMatrix_eq_weightedLapMatrix_one G R,
    G.adjugate_weightedLapMatrix_eq_sum_spanningTree (fun _ _ ↦ rfl) x y]
  have hone : ∀ e : Sym2 V, sym2Weight (fun _ _ ↦ (1 : R)) e = 1 := fun e ↦ by
    rw [sym2Weight_def]
  simp only [hone, Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

/-- Over any commutative ring `R`, the trace of `(G.lapMatrix R).adjugate` equals
`(Fintype.card V : R) * (Fintype.card G.SpanningTree : R)`. -/
theorem trace_adjugate_lapMatrix_eq_card_mul_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (G.lapMatrix R).adjugate.trace =
      (Fintype.card V : R) * (Fintype.card G.SpanningTree : R) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, adjugate_lapMatrix_eq_card_spanningTree G R]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Schur majorization for vertex degrees**: for any indexing equivalence
`e : Fin (Fintype.card V) ≃ V`, the degree tuple `i ↦ (G.degree (e i) : ℝ)` is majorized
(`TauCeti.MajorizedBy`) by `G.lapEigenvalues`. -/
theorem deg_majorizedBy_lapEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V) :
    TauCeti.MajorizedBy (fun i ↦ (G.degree (e i) : ℝ)) G.lapEigenvalues := by
  have h := (G.isHermitian_lapMatrix ℝ).diag_majorizedBy_eigenvalues₀ e
  rw [← G.lapEigenvalues_def] at h
  simpa only [G.lapMatrix_apply_self] using h

/-- **Schur majorization for vertex degrees (`Fin n` form)**: on `Fin n`, `i ↦ (G.degree i : ℝ)`
is majorized by `G.lapEigenvalues ∘ finCongr (Fintype.card_fin n).symm`. -/
theorem deg_majorizedBy_lapEigenvalues_fin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    TauCeti.MajorizedBy (fun i : Fin n ↦ (G.degree i : ℝ))
      (G.lapEigenvalues ∘ finCongr (Fintype.card_fin n).symm) := by
  have h := (G.isHermitian_lapMatrix ℝ).diag_majorizedBy_eigenvalues₀_fin
  rw [← G.lapEigenvalues_def] at h
  simpa only [G.lapMatrix_apply_self] using h

/-- The sum of the Laplacian eigenvalues of `G` equals `∑ v : V, (G.degree v : ℝ)`. -/
theorem sum_lapEigenvalues_eq_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ k : Fin (Fintype.card V), G.lapEigenvalues k = ∑ v : V, (G.degree v : ℝ) := by
  rw [G.lapEigenvalues_def, (G.isHermitian_lapMatrix ℝ).sum_eigenvalues₀_eq_re_trace,
    RCLike.re_to_real, trace_lapMatrix G ℝ]

/-- The sum of squares of the Laplacian eigenvalues of `G` equals
`∑ v : V, ((G.degree v : ℝ) ^ 2 + (G.degree v : ℝ))`. -/
theorem sum_sq_lapEigenvalues_eq_sum_degree_sq_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ k : Fin (Fintype.card V), G.lapEigenvalues k ^ 2 =
      ∑ v : V, ((G.degree v : ℝ) ^ 2 + (G.degree v : ℝ)) := by
  have h := (G.isHermitian_lapMatrix ℝ).sum_sq_eigenvaluesInc_eq_trace_mul_self
  rw [trace_lapMatrix_mul_self G ℝ] at h
  rw [← h, G.lapEigenvalues_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp [Matrix.IsHermitian.eigenvaluesInc_def]

/-- **Kirchhoff's spectral spanning-tree formula (product form)**: on any nonempty finite vertex
type `V`, `(Fintype.card G.SpanningTree : ℝ) * (Fintype.card V : ℝ)` equals the product of the
`|V| - 1` largest Laplacian eigenvalues. -/
theorem card_spanningTree_mul_card_eq_prod_lapEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card G.SpanningTree : ℝ) * (Fintype.card V : ℝ) =
      ∏ k : Fin (Fintype.card V - 1), G.lapEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ := by
  have htr := trace_adjugate_lapMatrix_eq_card_mul_spanningTree G ℝ
  have hspec := (G.posSemidef_lapMatrix ℝ).adjugate_trace_eq_prod_of_det_eq_zero
    (G.det_lapMatrix_eq_zero ℝ)
  rw [htr, mul_comm] at hspec
  rw [hspec]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
  rw [Matrix.IsHermitian.eigenvaluesInc_def, G.lapEigenvalues_def]
  congr 1
  ext
  simp only [Fin.val_rev, Fin.revPerm_apply]
  omega

/-- **Kirchhoff's spectral spanning-tree formula (quotient form)**: on any nonempty finite vertex
type `V`, `(Fintype.card G.SpanningTree : ℝ)` equals the product of the `|V| - 1` largest
Laplacian eigenvalues divided by `(Fintype.card V : ℝ)`. -/
theorem card_spanningTree_eq_prod_lapEigenvalues_div {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card G.SpanningTree : ℝ) =
      (∏ k : Fin (Fintype.card V - 1),
        G.lapEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) / (Fintype.card V : ℝ) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact eq_div_of_mul_eq hne (card_spanningTree_mul_card_eq_prod_lapEigenvalues G)

end KirchhoffTraceBridge

/-! ### 2. Complement Laplacian and Spectrum (`Gᶜ`) -/

section ComplementSpectrum

/-- Over any ring `R`, the combinatorial Laplacian of `(⊤ : SimpleGraph V)` equals
`|V| • 1 - 1 ⊗ 1`. -/
theorem lapMatrix_top_eq_smul_one_sub_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    (R : Type*) [Ring R] :
    (⊤ : SimpleGraph V).lapMatrix R =
      (Fintype.card V : R) • (1 : Matrix V V R) -
        Matrix.vecMulVec (fun _ ↦ (1 : R)) (fun _ ↦ 1) := by
  rw [SimpleGraph.lapMatrix_top R]
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply, Matrix.natCast_apply]

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB : ∀ k, T (B.toBasis k) = (lam k : ℝ) • B.toBasis k := fun k ↦ by
    apply PiLp.ext
    intro x
    simpa [T, Matrix.toLpLin_apply] using congr_fun (hBeig k) x
  exact hT_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace B.toBasis hlam hTB

private lemma posSemidef_eigenvalue_nonneg {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {u : EuclideanSpace ℝ V} (hu : ‖u‖ = 1)
    {μ : ℝ} (heig : A *ᵥ ⇑u = μ • ⇑u) : 0 ≤ μ := by
  have hpsd := hA.dotProduct_mulVec_nonneg ⇑u
  have hu1 : ⇑u ⬝ᵥ ⇑u = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hnorm
  simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd

private noncomputable def extendOrthogonalBasis {V : Type*} [Fintype V] [Nonempty V]
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  let n : ℕ := Fintype.card V
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (b ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp b.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      have horth : ⟪(b ⟨i.val, hi⟩ : EuclideanSpace ℝ V), ones⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨i.val, hi⟩).property
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right]
      rw [horth, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (b ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b ⟨j.val, hj⟩).property
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
  OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge

private lemma extendOrthogonalBasis_apply_lt {V : Type*} [Fintype V] [Nonempty V]
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ)
    {k : Fin (Fintype.card V)} (hk : k.val < Fintype.card V - 1) :
    extendOrthogonalBasis b k = (b ⟨k.val, hk⟩ : EuclideanSpace ℝ V) := by
  dsimp [extendOrthogonalBasis]
  rw [OrthonormalBasis.coe_mk]
  simp [hk]

private lemma extendOrthogonalBasis_apply_last {V : Type*} [Fintype V] [Nonempty V]
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ)
    {k : Fin (Fintype.card V)} (hk : ¬k.val < Fintype.card V - 1) :
    extendOrthogonalBasis b k =
      (1 / Real.sqrt (Fintype.card V : ℝ)) • WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := by
  dsimp [extendOrthogonalBasis]
  rw [OrthonormalBasis.coe_mk]
  simp [hk]

private lemma top_lapMatrix_mulVec_of_mem_orth_ones {V : Type*} [Fintype V] [DecidableEq V]
    {v : EuclideanSpace ℝ V}
    (hv : v ∈ (ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))ᗮ) :
    (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ ⇑v = (Fintype.card V : ℝ) • ⇑v := by
  have hsum0 : ∑ x : V, (v : V → ℝ) x = 0 := by
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv
    rw [PiLp.inner_apply] at horth
    simpa using horth
  ext i
  rw [lapMatrix_top_eq_smul_one_sub_vecMulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp [Matrix.vecMulVec_apply, hsum0]

private lemma eigenvalues₀_extendOrthogonalBasis {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
      (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ)
    (lam : Fin (Fintype.card V - 1) → ℝ)
    (hanti : Antitone lam) (hnn : ∀ j, 0 ≤ lam j)
    (heig : ∀ j, H.lapMatrix ℝ *ᵥ ⇑(b j : EuclideanSpace ℝ V) =
      lam j • ⇑(b j : EuclideanSpace ℝ V)) :
    (H.isHermitian_lapMatrix ℝ).eigenvalues₀ =
      fun r : Fin (Fintype.card V) ↦
        if hr : r.val < Fintype.card V - 1 then lam ⟨r.val, hr⟩ else 0 := by
  let n := Fintype.card V
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let B := extendOrthogonalBasis b
  let lamExt : Fin n → ℝ := fun r ↦ if hr : r.val < n - 1 then lam ⟨r.val, hr⟩ else 0
  have hlam_anti : Antitone lamExt := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lamExt, hi, hj, ↓reduceDIte]
      exact hanti hij
    · by_cases hi : i.val < n - 1
      · simp only [lamExt, hi, hj, ↓reduceDIte]
        exact hnn ⟨i.val, hi⟩
      · simp only [lamExt, hi, hj, ↓reduceDIte, le_rfl]
  have hB_eig : ∀ r : Fin n, H.lapMatrix ℝ *ᵥ ⇑(B r) = lamExt r • ⇑(B r) := fun r ↦ by
    by_cases hr : r.val < n - 1
    · have hB : B r = (b ⟨r.val, hr⟩ : EuclideanSpace ℝ V) :=
        extendOrthogonalBasis_apply_lt b hr
      simp only [lamExt, hr, ↓reduceDIte, hB]
      exact heig ⟨r.val, hr⟩
    · have hB : B r = (1 / Real.sqrt (n : ℝ)) • ones :=
        extendOrthogonalBasis_apply_last b hr
      simp only [lamExt, hr, ↓reduceDIte, hB, zero_smul]
      rw [show (⇑((1 / Real.sqrt (n : ℝ)) • ones) : V → ℝ) =
        (1 / Real.sqrt (n : ℝ)) • (1 : V → ℝ) from rfl, Matrix.mulVec_smul,
        H.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
  exact eigenvalues₀_eq_of_orthonormalBasis_antitone (H.isHermitian_lapMatrix ℝ) B lamExt
    hlam_anti hB_eig

/-- **Complement Laplacian spectrum**: on any finite vertex type `V`, for indices
`i, j : Fin (Fintype.card V)` with `i + j + 2 = |V|`, the `i`-th Laplacian eigenvalue of `Gᶜ`
equals `|V|` minus the `j`-th Laplacian eigenvalue of `G`. -/
theorem lapEigenvalues_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : Fin (Fintype.card V)}
    (h : (i : ℕ) + j + 2 = Fintype.card V) :
    Gᶜ.lapEigenvalues i = (Fintype.card V : ℝ) - G.lapEigenvalues j := by
  -- Step 1: Restrict `G.lapMatrix ℝ` to the `(n - 1)`-dimensional invariant subspace `(ℝ ∙ 1)ᗮ`.
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀
    simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd
    omega
  -- Step 2: Diagonalize `LW` on `W` and lift eigenvectors to both `G` and `Gᶜ`.
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  have hbW_G : ∀ j : Fin (n - 1),
      G.lapMatrix ℝ *ᵥ ⇑(bW j : EuclideanSpace ℝ V) = lamW j • ⇑(bW j : EuclideanSpace ℝ V) :=
    fun j ↦ congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
  have hGc_sub : Gᶜ.lapMatrix ℝ = (⊤ : SimpleGraph V).lapMatrix ℝ - G.lapMatrix ℝ := by
    rw [SimpleGraph.lapMatrix_top ℝ]
    exact eq_sub_of_add_eq' (SimpleGraph.lapMatrix_add_lapMatrix_compl ℝ G)
  have hbW_Gc : ∀ j : Fin (n - 1),
      Gᶜ.lapMatrix ℝ *ᵥ ⇑(bW j : EuclideanSpace ℝ V) =
        ((n : ℝ) - lamW j) • ⇑(bW j : EuclideanSpace ℝ V) := fun j ↦ by
    rw [hGc_sub, Matrix.sub_mulVec, top_lapMatrix_mulVec_of_mem_orth_ones (bW j).property, hbW_G j,
      sub_smul]
  have hbW_norm : ∀ j : Fin (n - 1), ‖(bW j : EuclideanSpace ℝ V)‖ = 1 := fun j ↦ by
    change ‖(bW j : W)‖ = 1
    exact bW.orthonormal.1 j
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦
    posSemidef_eigenvalue_nonneg (G.posSemidef_lapMatrix ℝ) (hbW_norm j) (hbW_G j)
  have hlamGc_nn : ∀ j : Fin (n - 1), 0 ≤ (n : ℝ) - lamW j := fun j ↦
    posSemidef_eigenvalue_nonneg (Gᶜ.posSemidef_lapMatrix ℝ) (hbW_norm j) (hbW_Gc j)
  -- Step 3: Identify `eigenvalues₀` of `G` and `Gᶜ` by extending with `(1 / √n) • 1`.
  have heigG := eigenvalues₀_extendOrthogonalBasis G bW lamW
    (hLW_symm.eigenvalues_antitone hm) hlamW_nn hbW_G
  have heigGc := eigenvalues₀_extendOrthogonalBasis Gᶜ (bW.reindex Fin.revPerm)
    (fun j ↦ (n : ℝ) - lamW (Fin.revPerm j))
    (fun i j hij ↦ sub_le_sub_left
      (hLW_symm.eigenvalues_antitone hm (Fin.rev_le_rev.mpr hij)) (n : ℝ))
    (fun j ↦ hlamGc_nn (Fin.revPerm j))
    (fun j ↦ by
      simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm]
      exact hbW_Gc (Fin.revPerm j))
  -- Step 4: Match reversed indices between `Gᶜ` and `G`.
  rw [Gᶜ.lapEigenvalues_def, G.lapEigenvalues_def, heigGc, heigG]
  have hi : i.val < Fintype.card V - 1 := by omega
  have hj : j.val < Fintype.card V - 1 := by omega
  simp only [hi, hj, ↓reduceDIte]
  have hidx : Fin.revPerm ⟨i.val, hi⟩ = ⟨j.val, hj⟩ := by
    ext
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  exact congrArg (fun x ↦ (n : ℝ) - lamW x) hidx

/-- Every Laplacian eigenvalue of the edgeless graph `(⊥ : SimpleGraph V)` is `0`. -/
@[simp]
theorem lapEigenvalues_bot {V : Type*} [Fintype V] [DecidableEq V]
    (i : Fin (Fintype.card V)) :
    (⊥ : SimpleGraph V).lapEigenvalues i = 0 := by
  rw [SimpleGraph.lapEigenvalues_def]
  have hL0 : (⊥ : SimpleGraph V).lapMatrix ℝ = 0 := lapMatrix_bot ℝ
  have heig : ((⊥ : SimpleGraph V).isHermitian_lapMatrix ℝ).eigenvalues = 0 :=
    ((⊥ : SimpleGraph V).isHermitian_lapMatrix ℝ).eigenvalues_eq_zero_iff.mpr hL0
  have h := congrFun heig (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i)
  simpa [Matrix.IsHermitian.eigenvalues] using h

/-- On any finite vertex type `V`, the Laplacian eigenvalues of the complete graph
`(⊤ : SimpleGraph V)` are `0` at the last index `|V| - 1` and `(Fintype.card V : ℝ)` at all
earlier indices. -/
theorem lapEigenvalues_top {V : Type*} [Fintype V] [DecidableEq V]
    (i : Fin (Fintype.card V)) :
    (⊤ : SimpleGraph V).lapEigenvalues i =
      if i.val + 1 = Fintype.card V then 0 else (Fintype.card V : ℝ) := by
  by_cases hi : i.val + 1 = Fintype.card V
  · simp only [hi, ↓reduceIte]
    exact SimpleGraph.lapEigenvalues_eq_zero_of_add_one_eq ⊤ hi
  · simp only [hi, ↓reduceIte]
    have hj_lt : Fintype.card V - 2 - i.val < Fintype.card V := by omega
    have hcomp := lapEigenvalues_compl (⊥ : SimpleGraph V) (i := i)
      (j := ⟨Fintype.card V - 2 - i.val, hj_lt⟩) (by dsimp; omega)
    rw [lapEigenvalues_bot, sub_zero] at hcomp
    rw [← hcomp]
    congr! 1
    exact compl_bot.symm

end ComplementSpectrum

/-! ### 3. Concrete `Fin 3` Non-Vacuity Witnesses -/

section Witnesses

private lemma prod_fin_three_sub_one (f : Fin (Fintype.card (Fin 3)) → ℝ) :
    (∏ k : Fin (Fintype.card (Fin 3) - 1), f ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) =
      f ⟨0, by decide⟩ * f ⟨1, by decide⟩ := by
  have hcard : Fintype.card (Fin 3) - 1 = 2 := by simp
  calc
    (∏ k : Fin (Fintype.card (Fin 3) - 1), f ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩)
        = ∏ j : Fin 2, f ⟨j.val, by omega⟩ :=
          Fintype.prod_equiv (finCongr hcard) _ _ (fun _ ↦ rfl)
    _ = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ := by
          rw [Fin.prod_univ_two]
          rfl

-- Concrete `Fin 3` complete-graph (`K₃`) non-vacuity check for
-- `card_spanningTree_eq_prod_lapEigenvalues_div`.
private theorem spanningTree_top_fin_three_witness :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    Fintype.card K₃.SpanningTree = 3 ∧
      ∏ k : Fin (Fintype.card (Fin 3) - 1),
        K₃.lapEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ = 9 ∧
      (Fintype.card K₃.SpanningTree : ℝ) =
        (∏ k : Fin (Fintype.card (Fin 3) - 1),
          K₃.lapEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) /
          (Fintype.card (Fin 3) : ℝ) := by
  intro K₃
  have hprod :
      ∏ k : Fin (Fintype.card (Fin 3) - 1),
          K₃.lapEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ = 9 := by
    rw [prod_fin_three_sub_one K₃.lapEigenvalues]
    have h0 : K₃.lapEigenvalues ⟨0, by decide⟩ = 3 := by
      rw [lapEigenvalues_top]; norm_num
    have h1 : K₃.lapEigenvalues ⟨1, by decide⟩ = 3 := by
      rw [lapEigenvalues_top]; norm_num
    rw [h0, h1]
    norm_num
  have hdiv := card_spanningTree_eq_prod_lapEigenvalues_div K₃
  have hreal : (Fintype.card K₃.SpanningTree : ℝ) = 3 := by
    rw [hdiv, hprod, Fintype.card_fin]
    norm_num
  exact ⟨by exact_mod_cast hreal, hprod, hdiv⟩

-- Concrete `Fin 3` path-graph (`P₃`) and complement non-vacuity check for `lapEigenvalues_compl`.
private theorem pathGraph_three_laplacian_witness :
    let P₃ : SimpleGraph (Fin 3) := pathGraph 3
    P₃.lapEigenvalues ⟨0, by decide⟩ = 3 ∧
      P₃.lapEigenvalues ⟨1, by decide⟩ = 1 ∧
      P₃.lapEigenvalues ⟨2, by decide⟩ = 0 ∧
      Fintype.card P₃.SpanningTree = 1 ∧
      ((P₃.lapMatrix ℝ * P₃.lapMatrix ℝ).trace =
        ∑ v : Fin 3, ((P₃.degree v : ℝ) ^ 2 + (P₃.degree v : ℝ))) ∧
      (P₃.lapMatrix ℝ * P₃.lapMatrix ℝ).trace = 10 ∧
      P₃ᶜ.lapEigenvalues ⟨0, by decide⟩ = 2 ∧
      P₃ᶜ.lapEigenvalues ⟨1, by decide⟩ = 0 ∧
      P₃ᶜ.lapEigenvalues ⟨2, by decide⟩ = 0 ∧
      Fintype.card P₃ᶜ.SpanningTree = 0 := by
  intro P₃
  -- Step 1: Construct an explicit orthonormal eigenbasis of `P₃.lapMatrix ℝ`.
  let v₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun | 0 => 1 / Real.sqrt 6 | 1 => -2 / Real.sqrt 6 | 2 => 1 / Real.sqrt 6
  let v₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun | 0 => 1 / Real.sqrt 2 | 1 => 0 | 2 => -1 / Real.sqrt 2
  let v₂ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun | 0 => 1 / Real.sqrt 3 | 1 => 1 / Real.sqrt 3 | 2 => 1 / Real.sqrt 3
  let bvec : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun | 0 => v₀ | 1 => v₁ | 2 => v₂
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hb_orth : Orthonormal ℝ bvec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [bvec, v₀, v₁, v₂, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, Fin.isValue, ↓reduceIte]
    · field_simp; rw [hs6]; norm_num
    · split_ifs with h <;> [exact absurd h (by decide); ring]
    · split_ifs with h <;> [exact absurd h (by decide); ring]
    · split_ifs with h <;> [exact absurd h (by decide); ring]
    · field_simp; rw [hs2]; norm_num
    · split_ifs with h <;> [exact absurd h (by decide); ring]
    · split_ifs with h <;> [exact absurd h (by decide); ring]
    · split_ifs with h <;> [exact absurd h (by decide); ring]
    · field_simp; rw [hs3]; norm_num
  let B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    OrthonormalBasis.mk hb_orth
      (hb_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let lam : Fin 3 → ℝ := fun | 0 => 3 | 1 => 1 | 2 => 0
  have hlam : Antitone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hdeg : ∀ v : Fin 3, (pathGraph 3).degree v = ![1, 2, 1] v := fun v ↦ by
    fin_cases v <;> decide
  have hL : ∀ i j : Fin 3, P₃.lapMatrix ℝ i j =
      if i = 0 ∧ j = 0 then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
      else if i = 1 ∧ j = 1 then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
      else if i = 2 ∧ j = 2 then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [P₃, lapMatrix, degMatrix, adjMatrix_apply, pathGraph_adj, hdeg]
  have hBeig : ∀ j : Fin 3, P₃.lapMatrix ℝ *ᵥ ⇑(B j) = lam j • ⇑(B j) := fun j ↦ by
    ext x
    dsimp [B]
    rw [OrthonormalBasis.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hL x 0, hL x 1, hL x 2]
    fin_cases j <;> fin_cases x <;>
      simp [bvec, v₀, v₁, v₂, lam] <;>
      ring
  -- Step 2: Identify the descending Laplacian spectrum of `P₃` as `![3, 1, 0]`.
  let B' := B.reindex (finCongr (Fintype.card_fin 3)).symm
  have hB'eig : ∀ k : Fin (Fintype.card (Fin 3)),
      P₃.lapMatrix ℝ *ᵥ ⇑(B' k) = (lam (finCongr (Fintype.card_fin 3) k)) • ⇑(B' k) :=
    fun k ↦ by
      simpa [B'] using hBeig (finCongr (Fintype.card_fin 3) k)
  have hlam'_anti : Antitone (fun k ↦ lam (finCongr (Fintype.card_fin 3) k)) := fun _ _ hij ↦
    hlam hij
  have heig : (P₃.isHermitian_lapMatrix ℝ).eigenvalues₀ =
      fun k ↦ lam (finCongr (Fintype.card_fin 3) k) :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (P₃.isHermitian_lapMatrix ℝ) B' _ hlam'_anti
      hB'eig
  have hl0 : P₃.lapEigenvalues ⟨0, by decide⟩ = 3 := by
    rw [P₃.lapEigenvalues_def, heig]; rfl
  have hl1 : P₃.lapEigenvalues ⟨1, by decide⟩ = 1 := by
    rw [P₃.lapEigenvalues_def, heig]; rfl
  have hl2 : P₃.lapEigenvalues ⟨2, by decide⟩ = 0 := by
    rw [P₃.lapEigenvalues_def, heig]; rfl
  -- Step 3: Evaluate spanning trees and the squared-trace degree sum of `P₃`.
  have htree : Fintype.card P₃.SpanningTree = 1 := by
    have hprod :
        ∏ k : Fin (Fintype.card (Fin 3) - 1),
            P₃.lapEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ = 3 := by
      rw [prod_fin_three_sub_one P₃.lapEigenvalues, hl0, hl1]
      norm_num
    have hreal : (Fintype.card P₃.SpanningTree : ℝ) = 1 := by
      rw [card_spanningTree_eq_prod_lapEigenvalues_div P₃, hprod, Fintype.card_fin]
      norm_num
    exact_mod_cast hreal
  have htr_sym : (P₃.lapMatrix ℝ * P₃.lapMatrix ℝ).trace =
      ∑ v : Fin 3, ((P₃.degree v : ℝ) ^ 2 + (P₃.degree v : ℝ)) :=
    trace_lapMatrix_mul_self P₃ ℝ
  have htr_val : (P₃.lapMatrix ℝ * P₃.lapMatrix ℝ).trace = 10 := by
    rw [htr_sym, Fin.sum_univ_three, hdeg 0, hdeg 1, hdeg 2]
    norm_num
  -- Step 4: Evaluate the complement spectrum `![2, 0, 0]` and `0` spanning trees of `P₃ᶜ`.
  have hc0 : P₃ᶜ.lapEigenvalues ⟨0, by decide⟩ = 2 := by
    have h : P₃ᶜ.lapEigenvalues ⟨0, by decide⟩ =
        (3 : ℝ) - P₃.lapEigenvalues ⟨1, by decide⟩ := by
      simpa using lapEigenvalues_compl P₃ (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
    rw [h, hl1]
    norm_num
  have hc1 : P₃ᶜ.lapEigenvalues ⟨1, by decide⟩ = 0 := by
    have h : P₃ᶜ.lapEigenvalues ⟨1, by decide⟩ =
        (3 : ℝ) - P₃.lapEigenvalues ⟨0, by decide⟩ := by
      simpa using lapEigenvalues_compl P₃ (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (by decide)
    rw [h, hl0]
    norm_num
  have hc2 : P₃ᶜ.lapEigenvalues ⟨2, by decide⟩ = 0 :=
    SimpleGraph.lapEigenvalues_eq_zero_of_add_one_eq P₃ᶜ (by decide)
  have hctree : Fintype.card P₃ᶜ.SpanningTree = 0 := by
    have hprod :
        ∏ k : Fin (Fintype.card (Fin 3) - 1),
            P₃ᶜ.lapEigenvalues ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ = 0 := by
      rw [prod_fin_three_sub_one P₃ᶜ.lapEigenvalues, hc1, mul_zero]
    have hreal : (Fintype.card P₃ᶜ.SpanningTree : ℝ) = 0 := by
      rw [card_spanningTree_eq_prod_lapEigenvalues_div P₃ᶜ, hprod, zero_div]
    exact_mod_cast hreal
  exact ⟨hl0, hl1, hl2, htree, htr_sym, htr_val, hc0, hc1, hc2, hctree⟩

end Witnesses

end PaperLib.SimpleGraph
