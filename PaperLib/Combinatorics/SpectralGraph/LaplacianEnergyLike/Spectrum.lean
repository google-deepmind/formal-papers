module

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Combinatorial Laplacian Spectrum, Nuclear-Norm Identity, and Edge-Deletion Bounds

This module defines the descending real combinatorial Laplacian spectrum
`PaperLib.SimpleGraph.lapMatrixEigenvalues` and the Laplacian-energy-like invariant
`PaperLib.SimpleGraph.laplacianEnergyLike` ($\mathrm{LEL}(G) = \sum_i \sqrt{\mu_i(G)}$),
identifies $\mathrm{LEL}(G)$ with the Ky Fan / nuclear norm of any oriented incidence matrix of $G$,
and establishes subgraph edge-deletion triangle inequalities for both $\mathrm{LEL}$ and Gutman's
graph energy.

## Main declarations

- `PaperLib.SimpleGraph.lapMatrixEigenvalues`,
  `PaperLib.SimpleGraph.sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset`,
  `PaperLib.SimpleGraph.last_lapEigenvalue_eq_zero`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.lapMatrixEigenvalues_eq_sub_adjEigenvalues_rev`.
- `PaperLib.SimpleGraph.laplacianEnergyLike`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_eq_sum_init`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_eq_zero_iff_eq_bot`,
  `PaperLib.Digraph.IsOrientationOf.singularValues_incMatrix_transpose_eq`,
  `PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike`,
  `PaperLib.Digraph.IsOrientationOf.nuclear_incMatrix_eq_laplacianEnergyLike`.
- `PaperLib.SimpleGraph.laplacianEnergyLike_le_add_sdiff`,
  `PaperLib.SimpleGraph.laplacianEnergyLike_sdiff_le_add`,
  `PaperLib.SimpleGraph.abs_laplacianEnergyLike_sub_le_sdiff`,
  `PaperLib.SimpleGraph.energy_sdiff_le_add`,
  `PaperLib.SimpleGraph.abs_energy_sub_energy_le_sdiff`.
-/

public section

noncomputable section

open Module Matrix
open scoped InnerProductSpace Matrix Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Combinatorial Laplacian Eigenvalues and Biggs' Regular-Graph Shift -/

section LapEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real combinatorial Laplacian eigenvalues $\mu_0(G) \ge \mu_1(G) \ge \dots \ge
\mu_{|V|-1}(G)$ of a finite simple graph `G`, indexed in descending order by
`Fin (Fintype.card V)`. -/
def lapMatrixEigenvalues (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀

/-- Definitional expansion of `PaperLib.SimpleGraph.lapMatrixEigenvalues`. -/
theorem lapMatrixEigenvalues_def (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    lapMatrixEigenvalues G = (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ := by
  rfl

/-- `PaperLib.SimpleGraph.lapMatrixEigenvalues` is antitone (ordered from largest to smallest). -/
theorem lapMatrixEigenvalues_antitone (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (lapMatrixEigenvalues G) :=
  (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀_antitone

/-- Every combinatorial Laplacian eigenvalue of `G` is nonnegative. -/
theorem lapMatrixEigenvalues_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : 0 ≤ lapMatrixEigenvalues G i := by
  let hpsd : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix (R := ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heq : lapMatrixEigenvalues G i = hpsd.1.eigenvalues (e i) := by
    simp [lapMatrixEigenvalues, Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact hpsd.eigenvalues_nonneg (e i)

/-- The trace of `G.lapMatrix ℝ` equals `2 * card E(G)`. -/
theorem trace_lapMatrix_real_eq_two_mul_card_edgeFinset (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
  rw [_root_.SimpleGraph.lapMatrix, Matrix.trace_sub, _root_.SimpleGraph.degMatrix,
    Matrix.trace_diagonal]
  have hadj : (G.adjMatrix ℝ).trace = 0 := by
    simp [Matrix.trace, _root_.SimpleGraph.adjMatrix_apply]
  rw [hadj, sub_zero, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul,
    Nat.cast_ofNat]

/-- The sum of all Laplacian eigenvalues of `G` equals `2 * card E(G)`. -/
theorem sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i = 2 * (G.edgeFinset.card : ℝ) := by
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  have htr : (G.lapMatrix ℝ).trace = ∑ v : V, hH.eigenvalues v := by
    have h := hH.trace_eq_sum_eigenvalues
    simpa using h
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hsum : ∑ i : Fin (Fintype.card V), lapMatrixEigenvalues G i = ∑ v : V, hH.eigenvalues v :=
    Fintype.sum_equiv e _ _ fun i ↦ by
      simp [lapMatrixEigenvalues, Matrix.IsHermitian.eigenvalues, e]
  rw [hsum, ← htr, trace_lapMatrix_real_eq_two_mul_card_edgeFinset G]

/-- On any nonempty finite vertex type `V`, the smallest Laplacian eigenvalue
`lapMatrixEigenvalues G ⟨card V - 1, _⟩` vanishes. -/
theorem last_lapEigenvalue_eq_zero [Nonempty V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    lapMatrixEigenvalues G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 := by
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hnn : 0 ≤ lapMatrixEigenvalues G lastIdx := lapMatrixEigenvalues_nonneg G lastIdx
  suffices hle : lapMatrixEigenvalues G lastIdx ≤ 0 from le_antisymm hle hnn
  by_contra! hpos
  have hall_pos : ∀ i : Fin (Fintype.card V), 0 < lapMatrixEigenvalues G i := fun i ↦ by
    have hil : i ≤ lastIdx := Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
    exact hpos.trans_le (lapMatrixEigenvalues_antitone G hil)
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hdet_ne : (G.lapMatrix ℝ).det ≠ 0 := by
    rw [hH.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    have hv : hH.eigenvalues v = lapMatrixEigenvalues G (e.symm v) := by
      simp [lapMatrixEigenvalues, Matrix.IsHermitian.eigenvalues, e]
    rw [hv]
    exact (hall_pos (e.symm v)).ne'
  exact hdet_ne (G.det_lapMatrix_eq_zero (R := ℝ))

/-- Graph isomorphism preserves `PaperLib.SimpleGraph.lapMatrixEigenvalues`. -/
theorem Iso.lapMatrixEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) :
    lapMatrixEigenvalues G =
      lapMatrixEigenvalues H ∘ finCongr (Fintype.card_congr f.toEquiv) := by
  have hmat : Matrix.reindex f.toEquiv f.toEquiv (G.lapMatrix ℝ) = H.lapMatrix ℝ := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.sub_apply, _root_.SimpleGraph.lapMatrix,
      _root_.SimpleGraph.degMatrix, Matrix.diagonal_apply, Matrix.submatrix_apply,
      _root_.SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v
    · subst huv
      have hdeg : G.degree (f.toEquiv.symm u) = H.degree u := f.symm.degree_eq u
      simp [_root_.SimpleGraph.irrefl, hdeg]
    · have hne : f.toEquiv.symm u ≠ f.toEquiv.symm v := f.toEquiv.symm.injective.ne huv
      have hadj : G.Adj (f.toEquiv.symm u) (f.toEquiv.symm v) ↔ H.Adj u v := f.symm.map_adj_iff
      simp only [hne, huv, ↓reduceIte, hadj]
  have hchar : (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly := by
    rw [← hmat, Matrix.charpoly_reindex]
  have hlist :
      List.ofFn (lapMatrixEigenvalues G) = List.ofFn (lapMatrixEigenvalues H) := by
    rw [lapMatrixEigenvalues_def, lapMatrixEigenvalues_def,
      ← (G.isHermitian_lapMatrix (R := ℝ)).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_lapMatrix (R := ℝ)).sort_roots_charpoly_eq_eigenvalues₀,
      hchar]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr f.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (lapMatrixEigenvalues H) (Fin.ext rfl))

/-- **Biggs' regular-graph spectrum relation**: for an `r`-regular graph `G`, the `i`-th largest
Laplacian eigenvalue equals `r - λ_{|V|-1-i}(G)`, where `G.adjEigenvalues` are the adjacency
eigenvalues in descending order. -/
theorem IsRegularOfDegree.lapMatrixEigenvalues_eq_sub_adjEigenvalues_rev
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) :
    lapMatrixEigenvalues G i = (r : ℝ) - G.adjEigenvalues i.rev := by
  have hlap_eq : G.lapMatrix ℝ = (r : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [_root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix, hreg u]
    · simp [_root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix, huv]
  have hchar_eval (x : ℝ) :
      Polynomial.eval x (G.lapMatrix ℝ).charpoly =
        (-1 : ℝ) ^ Fintype.card V * Polynomial.eval ((r : ℝ) - x) (G.adjMatrix ℝ).charpoly := by
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hlap_eq]
    have hmat :
        Matrix.scalar V x - ((r : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) =
          -(Matrix.scalar V ((r : ℝ) - x) - G.adjMatrix ℝ) := by
      refine Matrix.ext fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
    rw [hmat, Matrix.det_neg]
  have hpoly :
      (G.lapMatrix ℝ).charpoly =
        ∏ k : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C ((r : ℝ) - G.adjEigenvalues k)) := by
    refine Polynomial.funext fun x ↦ ?_
    rw [hchar_eval x, G.charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod,
      Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hsign :
        (-1 : ℝ) ^ Fintype.card V *
            ∏ k : Fin (Fintype.card V), ((r : ℝ) - x - G.adjEigenvalues k) =
          ∏ k : Fin (Fintype.card V), ((-1 : ℝ) * ((r : ℝ) - x - G.adjEigenvalues k)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsign]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  have hroots :
      Multiset.map (lapMatrixEigenvalues G) Finset.univ.val =
        Multiset.map (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k.rev)
          Finset.univ.val := by
    have h1 := (G.isHermitian_lapMatrix (R := ℝ)).roots_charpoly_eq_eigenvalues₀
    change (G.lapMatrix ℝ).charpoly.roots =
      Multiset.map (lapMatrixEigenvalues G) Finset.univ.val at h1
    rw [← h1, hpoly, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      have hrev :
          Multiset.map (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k.rev)
              Finset.univ.val =
            Multiset.map (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k)
              Finset.univ.val := by
        have hcomp :
            (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k.rev) =
              (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k) ∘ Fin.revPerm := rfl
        rw [hcomp, ← Multiset.map_map, Multiset.map_univ_val_equiv Fin.revPerm]
      rw [hrev]
      simp [Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _
  have hanti : Antitone (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k.rev) :=
    fun a b hab ↦ sub_le_sub_left (G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hab)) _
  have hperm :
      List.Perm (List.ofFn (lapMatrixEigenvalues G))
        (List.ofFn (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k.rev)) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map, hroots]
  have hlist_eq :
      List.ofFn (lapMatrixEigenvalues G) =
        List.ofFn (fun k : Fin (Fintype.card V) ↦ (r : ℝ) - G.adjEigenvalues k.rev) :=
    hperm.eq_of_sortedGE (List.sortedGE_ofFn_iff.mpr (lapMatrixEigenvalues_antitone G))
      (List.sortedGE_ofFn_iff.mpr hanti)
  have hi := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist_eq
  simpa using hi

/-- If `(G.lapMatrix ℝ).rank ≤ r`, then `lapMatrixEigenvalues G k = 0` for every index `k` with
`r ≤ k.val`. -/
theorem lapMatrixEigenvalues_eq_zero_of_rank_le (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : (G.lapMatrix ℝ).rank ≤ r) {k : Fin (Fintype.card V)} (hk : r ≤ k.val) :
    lapMatrixEigenvalues G k = 0 := by
  by_contra hnez
  have hpos : 0 < lapMatrixEigenvalues G k :=
    lt_of_le_of_ne (lapMatrixEigenvalues_nonneg G k) (Ne.symm hnez)
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  let b := hH.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx : Fin (r + 1) → Fin (Fintype.card V) := fun s ↦ ⟨s.val, by omega⟩
  have hinj : Function.Injective idx := fun s₁ s₂ hs ↦
    Fin.ext (by simpa [idx] using congrArg (fun x : Fin (Fintype.card V) ↦ x.val) hs)
  have hpos_idx (s : Fin (r + 1)) : 0 < lapMatrixEigenvalues G (idx s) :=
    hpos.trans_le (lapMatrixEigenvalues_antitone G (Fin.le_def.mpr (by dsimp [idx]; omega)))
  let vec : Fin (r + 1) → LinearMap.range (Matrix.toLin' (G.lapMatrix ℝ)) := fun s ↦
    ⟨Matrix.toLin' (G.lapMatrix ℝ) (b (e (idx s)) : V → ℝ),
      LinearMap.mem_range_self _ _⟩
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s₀
    have hc_val : ∑ s : Fin (r + 1), c s • (vec s : V → ℝ) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hc
    have hmul (s : Fin (r + 1)) :
        (vec s : V → ℝ) = lapMatrixEigenvalues G (idx s) • (b (e (idx s)) : V → ℝ) := by
      change (G.lapMatrix ℝ) *ᵥ (b (e (idx s)) : V → ℝ) = _
      rw [hH.mulVec_eigenvectorBasis]
      congr 1
      simp [lapMatrixEigenvalues, Matrix.IsHermitian.eigenvalues, e]
    have hlin_b : LinearIndependent ℝ (fun s : Fin (r + 1) ↦ (b (e (idx s)) : V → ℝ)) := by
      have hb_li := b.orthonormal.linearIndependent.comp (e ∘ idx) (e.injective.comp hinj)
      exact hb_li.map' (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap
        (LinearEquiv.ker _)
    have hc' : ∑ s : Fin (r + 1),
        (c s * lapMatrixEigenvalues G (idx s)) • (b (e (idx s)) : V → ℝ) = 0 := by
      simpa [hmul, mul_smul] using hc_val
    have hzero := Fintype.linearIndependent_iff.mp hlin_b _ hc' s₀
    exact (mul_eq_zero.mp hzero).resolve_right (ne_of_gt (hpos_idx s₀))
  have hcard_le := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard_le
  have hrk : finrank ℝ (LinearMap.range (Matrix.toLin' (G.lapMatrix ℝ))) ≤ r := by
    rwa [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]
  omega
end LapEigenvalues

/-! ### 2. The Laplacian-Energy-Like Invariant `LEL(G)` and Incidence Nuclear Norm -/

section LaplacianEnergyLikeDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Laplacian-energy-like invariant** $\mathrm{LEL}(G) = \sum_{i=0}^{|V|-1} \sqrt{\mu_i(G)}$
of a finite simple graph `G`. Since $\mu_{|V|-1}(G) = 0$ on nonempty graphs, this coincides with
$\sum_{i=0}^{|V|-2} \sqrt{\mu_i(G)}$. -/
def laplacianEnergyLike (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin (Fintype.card V), √(lapMatrixEigenvalues G i)

/-- Definitional expansion of `PaperLib.SimpleGraph.laplacianEnergyLike`. -/
theorem laplacianEnergyLike_def (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    laplacianEnergyLike G = ∑ i : Fin (Fintype.card V), √(lapMatrixEigenvalues G i) := by
  rfl

/-- On any nonempty finite graph `G`, `laplacianEnergyLike G` equals the sum over the first
`card V - 1` largest Laplacian eigenvalues $\sum_{i=0}^{|V|-2} \sqrt{\mu_i(G)}$. -/
theorem laplacianEnergyLike_eq_sum_init [Nonempty V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    laplacianEnergyLike G =
      ∑ j : Fin (Fintype.card V - 1),
        √(lapMatrixEigenvalues G ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩) := by
  let m := Fintype.card V - 1
  have hm : Fintype.card V = m + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  rw [laplacianEnergyLike_def, ← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_castSucc]
  have hlast : lapMatrixEigenvalues G ((finCongr hm).symm (Fin.last m)) = 0 := by
    convert last_lapEigenvalue_eq_zero G using 2
    ext
    simp [m]
  rw [hlast, Real.sqrt_zero, add_zero]
  rfl

/-- `PaperLib.SimpleGraph.laplacianEnergyLike` is nonnegative. -/
theorem laplacianEnergyLike_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ laplacianEnergyLike G :=
  Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (lapMatrixEigenvalues G i)

/-- The edgeless graph `⊥` has Laplacian-energy-like invariant `0`. -/
@[simp]
theorem laplacianEnergyLike_bot [DecidableRel (⊥ : _root_.SimpleGraph V).Adj] :
    laplacianEnergyLike (⊥ : _root_.SimpleGraph V) = 0 := by
  have hsum := sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset (⊥ : _root_.SimpleGraph V)
  rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (by simp)),
    Nat.cast_zero, mul_zero] at hsum
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    lapMatrixEigenvalues_nonneg (⊥ : _root_.SimpleGraph V) i)).mp hsum
  rw [laplacianEnergyLike_def]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hall i hi, Real.sqrt_zero]

/-- `laplacianEnergyLike G = 0` if and only if `G = ⊥`. -/
theorem laplacianEnergyLike_eq_zero_iff_eq_bot (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    laplacianEnergyLike G = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    rw [laplacianEnergyLike_def] at h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.sqrt_nonneg _).mp h0
    have hall_mu : ∀ i : Fin (Fintype.card V), lapMatrixEigenvalues G i = 0 := fun i ↦
      (Real.sqrt_eq_zero (lapMatrixEigenvalues_nonneg G i)).mp (hall i (Finset.mem_univ i))
    have hsum := sum_lapMatrixEigenvalues_eq_two_mul_card_edgeFinset G
    rw [Finset.sum_eq_zero fun i _ ↦ hall_mu i] at hsum
    have hcard0 : G.edgeFinset.card = 0 := by
      have : (G.edgeFinset.card : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp this
    exact edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hcard0)
  · rintro rfl
    exact laplacianEnergyLike_bot

/-- `0 < laplacianEnergyLike G` if and only if `G ≠ ⊥`. -/
theorem laplacianEnergyLike_pos_iff_ne_bot (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    0 < laplacianEnergyLike G ↔ G ≠ ⊥ :=
  ⟨fun h h0 ↦ h.ne' ((laplacianEnergyLike_eq_zero_iff_eq_bot G).mpr h0),
    fun h ↦ lt_of_le_of_ne (laplacianEnergyLike_nonneg G)
      (Ne.symm ((laplacianEnergyLike_eq_zero_iff_eq_bot G).not.mpr h))⟩

/-- Graph isomorphism preserves `PaperLib.SimpleGraph.laplacianEnergyLike`. -/
theorem Iso.laplacianEnergyLike_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) : laplacianEnergyLike G = laplacianEnergyLike H := by
  rw [laplacianEnergyLike_def, laplacianEnergyLike_def, Iso.lapMatrixEigenvalues_eq f]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr f.toEquiv)) _ _ fun _ ↦ rfl

end LaplacianEnergyLikeDef

end PaperLib.SimpleGraph

namespace PaperLib.Digraph

open _root_.Digraph _root_.SimpleGraph
open PaperLib.SimpleGraph

section IncidenceNuclearBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma isSymmetric_eigenvalues_congr
    {A B : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V} (hAB : A = B)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hfin : finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V) :
    hA.eigenvalues hfin = hB.eigenvalues hfin := by
  subst hAB
  rfl

/-- For any orientation `D` of a finite simple graph `G`, the `i`-th singular value of
`((D.incMatrix ℝ)ᵀ).toEuclideanLin` equals `√(lapMatrixEigenvalues G i)`. -/
theorem IsOrientationOf.singularValues_incMatrix_transpose_eq {D : _root_.Digraph V}
    {G : _root_.SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) (i : Fin (Fintype.card V)) :
    (((D.incMatrix ℝ)ᵀ).toEuclideanLin).singularValues i = √(lapMatrixEigenvalues G i) := by
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ (V × V) := ((D.incMatrix ℝ)ᵀ).toEuclideanLin
  have hcomp : LinearMap.adjoint T ∘ₗ T = (G.lapMatrix ℝ).toEuclideanLin := by
    dsimp only [T]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    dsimp only [Matrix.toEuclideanLin]
    rw [← Matrix.toLpLin_mul_same, hD.incMatrix_mul_transpose_eq_lapMatrix ℝ]
  have hfin : finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  rw [T.singularValues_fin hfin i]
  congr 1
  have heig := isSymmetric_eigenvalues_congr hcomp T.isSymmetric_adjoint_comp_self
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix (R := ℝ))) hfin
  exact congrFun heig i

/-- For any orientation `D` of `G`, the Ky Fan `(card V)`-sum of
`((D.incMatrix ℝ)ᵀ).toEuclideanLin` equals `laplacianEnergyLike G`. -/
theorem IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike {D : _root_.Digraph V}
    {G : _root_.SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) :
    (((D.incMatrix ℝ)ᵀ).toEuclideanLin).kyFanSum (Fintype.card V) = laplacianEnergyLike G := by
  rw [LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range, laplacianEnergyLike_def]
  exact Finset.sum_congr rfl fun i _ ↦ IsOrientationOf.singularValues_incMatrix_transpose_eq hD i

/-- For any orientation `D` of `G`, the nuclear seminorm of `((D.incMatrix ℝ)ᵀ).toEuclideanLin`
equals `laplacianEnergyLike G`. -/
theorem IsOrientationOf.nuclear_incMatrix_eq_laplacianEnergyLike {D : _root_.Digraph V}
    {G : _root_.SimpleGraph V} [DecidableRel D.Adj] [DecidableRel G.Adj]
    (hD : D.IsOrientationOf G) :
    TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ (V × V))
        (((D.incMatrix ℝ)ᵀ).toEuclideanLin) =
      laplacianEnergyLike G := by
  rw [← LinearMap.kyFanSum_eq_nuclear _
      ((LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace),
    IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike hD]

end IncidenceNuclearBridge

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 3. Edge-Deletion Bounds for Graph Energy and `LEL` -/

section EdgeDeletionBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private def enumOrientation (e : V ≃ Fin (Fintype.card V)) (G : _root_.SimpleGraph V) :
    _root_.Digraph V where
  Adj u v := G.Adj u v ∧ e u < e v

private instance instDecidableRelEnumOrientation (e : V ≃ Fin (Fintype.card V))
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (enumOrientation e G).Adj := fun u v ↦ by
  change Decidable (G.Adj u v ∧ e u < e v)
  infer_instance

omit [DecidableEq V] in
private lemma isOrientationOf_enumOrientation (e : V ≃ Fin (Fintype.card V))
    (G : _root_.SimpleGraph V) :
    (enumOrientation e G).IsOrientationOf G := by
  refine ⟨fun u v h1 h2 ↦ lt_asymm h1.2 h2.2, ?_⟩
  ext u v
  simp only [_root_.Digraph.toSimpleGraphInclusive, _root_.SimpleGraph.fromRel_adj, enumOrientation]
  constructor
  · rintro ⟨_, (h | h)⟩
    · exact h.1
    · exact h.1.symm
  · intro hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    refine ⟨hne, ?_⟩
    rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
    · exact Or.inl ⟨hadj, hlt⟩
    · exact absurd (e.injective heq) hne
    · exact Or.inr ⟨hadj.symm, hgt⟩

private lemma enumOrientation_incMatrix_add_sdiff {G H : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G \ H).Adj] (hle : H ≤ G) :
    let e := Fintype.equivFin V
    (enumOrientation e G).incMatrix ℝ =
      (enumOrientation e H).incMatrix ℝ + (enumOrientation e (G \ H)).incMatrix ℝ := by
  intro e
  refine Matrix.ext fun w uv ↦ ?_
  rw [_root_.Digraph.incMatrix_apply, Matrix.add_apply, _root_.Digraph.incMatrix_apply,
    _root_.Digraph.incMatrix_apply]
  simp only [enumOrientation, sdiff_adj]
  by_cases hH_adj : H.Adj uv.1 uv.2
  · simp [hH_adj, hle hH_adj]
  · by_cases hG_adj : G.Adj uv.1 uv.2 <;> simp [hH_adj, hG_adj]

/-- **Subadditivity of `LEL` across an edge decomposition**: for any subgraph `H ≤ G`,
`laplacianEnergyLike G ≤ laplacianEnergyLike H + laplacianEnergyLike (G \ H)`. -/
theorem laplacianEnergyLike_le_add_sdiff {G H : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G \ H).Adj] (hle : H ≤ G) :
    laplacianEnergyLike G ≤ laplacianEnergyLike H + laplacianEnergyLike (G \ H) := by
  let e := Fintype.equivFin V
  have hG := PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
    (isOrientationOf_enumOrientation e G)
  have hH := PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
    (isOrientationOf_enumOrientation e H)
  have hR := PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
    (isOrientationOf_enumOrientation e (G \ H))
  have hlin : (((enumOrientation e G).incMatrix ℝ)ᵀ).toEuclideanLin =
      (((enumOrientation e H).incMatrix ℝ)ᵀ).toEuclideanLin +
        (((enumOrientation e (G \ H)).incMatrix ℝ)ᵀ).toEuclideanLin := by
    rw [enumOrientation_incMatrix_add_sdiff hle, Matrix.transpose_add, map_add]
  rw [← hG, ← hH, ← hR, hlin]
  exact LinearMap.kyFanSum_add_le _ _ _

/-- **Upper edge-deletion bound for `LEL`**: for any subgraph `H ≤ G`,
`laplacianEnergyLike (G \ H) ≤ laplacianEnergyLike G + laplacianEnergyLike H`. -/
theorem laplacianEnergyLike_sdiff_le_add {G H : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G \ H).Adj] (hle : H ≤ G) :
    laplacianEnergyLike (G \ H) ≤ laplacianEnergyLike G + laplacianEnergyLike H := by
  let e := Fintype.equivFin V
  let LG := (((enumOrientation e G).incMatrix ℝ)ᵀ).toEuclideanLin
  let LH := (((enumOrientation e H).incMatrix ℝ)ᵀ).toEuclideanLin
  let LR := (((enumOrientation e (G \ H)).incMatrix ℝ)ᵀ).toEuclideanLin
  have hlin : LR = LG + (-1 : ℝ) • LH := by
    dsimp only [LG, LH, LR]
    change LR = (((enumOrientation (Fintype.equivFin V) G).incMatrix ℝ)ᵀ).toEuclideanLin +
      (-1 : ℝ) • LH
    rw [enumOrientation_incMatrix_add_sdiff hle, Matrix.transpose_add, map_add, neg_one_smul]
    abel
  have hsub := LinearMap.kyFanSum_add_le LG ((-1 : ℝ) • LH) (Fintype.card V)
  rw [← hlin, LinearMap.kyFanSum_smul, norm_neg, norm_one, one_mul,
    PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
      (isOrientationOf_enumOrientation e (G \ H)),
    PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
      (isOrientationOf_enumOrientation e G),
    PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
      (isOrientationOf_enumOrientation e H)] at hsub
  exact hsub

/-- **Two-sided `LEL` edge-deletion inequality**: for any subgraph `H ≤ G`,
`|laplacianEnergyLike G - laplacianEnergyLike H| ≤ laplacianEnergyLike (G \ H)`. -/
theorem abs_laplacianEnergyLike_sub_le_sdiff {G H : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G \ H).Adj] (hle : H ≤ G) :
    |laplacianEnergyLike G - laplacianEnergyLike H| ≤ laplacianEnergyLike (G \ H) := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [laplacianEnergyLike_le_add_sdiff hle], ?_⟩
  let e := Fintype.equivFin V
  let LG := (((enumOrientation e G).incMatrix ℝ)ᵀ).toEuclideanLin
  let LH := (((enumOrientation e H).incMatrix ℝ)ᵀ).toEuclideanLin
  let LR := (((enumOrientation e (G \ H)).incMatrix ℝ)ᵀ).toEuclideanLin
  have hlin : LH = LG + (-1 : ℝ) • LR := by
    dsimp only [LG, LH, LR]
    change LH = (((enumOrientation (Fintype.equivFin V) G).incMatrix ℝ)ᵀ).toEuclideanLin +
      (-1 : ℝ) • LR
    rw [enumOrientation_incMatrix_add_sdiff hle, Matrix.transpose_add, map_add, neg_one_smul]
    abel
  have hsub := LinearMap.kyFanSum_add_le LG ((-1 : ℝ) • LR) (Fintype.card V)
  rw [← hlin, LinearMap.kyFanSum_smul, norm_neg, norm_one, one_mul,
    PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
      (isOrientationOf_enumOrientation e H),
    PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
      (isOrientationOf_enumOrientation e G),
    PaperLib.Digraph.IsOrientationOf.kyFanSum_incMatrix_eq_laplacianEnergyLike
      (isOrientationOf_enumOrientation e (G \ H))] at hsub
  linarith

private lemma kyFanSum_adjMatrix_eq_energy (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ).toEuclideanLin).kyFanSum (Fintype.card V) = G.energy := by
  let hH := G.isHermitian_adjMatrix_real
  let T := (G.adjMatrix ℝ).toEuclideanLin
  have hfin : finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hsym.eigenvectorBasis hfin
  let μ : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
  have hdiag : LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal μ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, hsym.apply_eigenvectorBasis hfin j,
      map_smul, ← b.coe_toBasis, b.toBasis.repr_self, Finsupp.smul_single', mul_one]
    by_cases hij : i = j
    · subst hij
      simp [μ, adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
    · simp [hij]
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sortDesc (fun k ↦ ‖μ k‖)
  have hanti : Antitone (fun i : Fin (Fintype.card V) ↦ ‖μ (σ i)‖) :=
    Tuple.antitone_sortDesc (fun k ↦ ‖μ k‖)
  have hT_eq : T = Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal μ) := by
    rw [← hdiag, Matrix.toLin_toMatrix]
  have hσ (i : Fin (Fintype.card V)) : T.singularValues i = |μ (σ i)| := by
    have hd := Matrix.singularValues_toLin_diagonal b μ σ hanti i
    rw [← hT_eq] at hd
    simpa [Real.norm_eq_abs] using hd
  rw [LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range, G.energy_def]
  rw [show (∑ i : Fin (Fintype.card V), T.singularValues i) =
      ∑ i : Fin (Fintype.card V), |μ (σ i)| from Finset.sum_congr rfl fun i _ ↦ hσ i]
  exact Equiv.sum_comp σ (fun k ↦ |G.adjEigenvalues k|)

/-- **Day--So upper edge-deletion bound for graph energy**: for any subgraph `H ≤ G`,
`(G \ H).energy ≤ G.energy + H.energy`. -/
theorem energy_sdiff_le_add {G H : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G \ H).Adj] (hle : H ≤ G) :
    (G \ H).energy ≤ G.energy + H.energy := by
  have hmat : (G \ H).adjMatrix ℝ = G.adjMatrix ℝ + (-1 : ℝ) • H.adjMatrix ℝ := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [_root_.SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      neg_one_mul, sdiff_adj]
    by_cases hH : H.Adj u v
    · simp [hH, hle hH]
    · by_cases hG : G.Adj u v <;> simp [hH, hG]
  have hlin : ((G \ H).adjMatrix ℝ).toEuclideanLin =
      (G.adjMatrix ℝ).toEuclideanLin + (-1 : ℝ) • (H.adjMatrix ℝ).toEuclideanLin := by
    rw [hmat, map_add, map_smul]
  have hsub := LinearMap.kyFanSum_add_le ((G.adjMatrix ℝ).toEuclideanLin)
    ((-1 : ℝ) • (H.adjMatrix ℝ).toEuclideanLin) (Fintype.card V)
  rw [← hlin, LinearMap.kyFanSum_smul, norm_neg, norm_one, one_mul,
    kyFanSum_adjMatrix_eq_energy, kyFanSum_adjMatrix_eq_energy,
    kyFanSum_adjMatrix_eq_energy] at hsub
  exact hsub

/-- **Day--So two-sided edge-deletion bound for graph energy**: for any subgraph `H ≤ G`,
`|G.energy - H.energy| ≤ (G \ H).energy`. -/
theorem abs_energy_sub_energy_le_sdiff {G H : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G \ H).Adj] (hle : H ≤ G) :
    |G.energy - H.energy| ≤ (G \ H).energy := by
  rw [abs_sub_le_iff]
  constructor
  · have hmat : G.adjMatrix ℝ = H.adjMatrix ℝ + (G \ H).adjMatrix ℝ := by
      refine Matrix.ext fun u v ↦ ?_
      simp only [_root_.SimpleGraph.adjMatrix_apply, Matrix.add_apply, sdiff_adj]
      by_cases hH : H.Adj u v
      · simp [hH, hle hH]
      · by_cases hG : G.Adj u v <;> simp [hH, hG]
    have hlin : (G.adjMatrix ℝ).toEuclideanLin =
        (H.adjMatrix ℝ).toEuclideanLin + ((G \ H).adjMatrix ℝ).toEuclideanLin := by
      rw [hmat, map_add]
    have hsub := LinearMap.kyFanSum_add_le ((H.adjMatrix ℝ).toEuclideanLin)
      (((G \ H).adjMatrix ℝ).toEuclideanLin) (Fintype.card V)
    rw [← hlin, kyFanSum_adjMatrix_eq_energy, kyFanSum_adjMatrix_eq_energy,
      kyFanSum_adjMatrix_eq_energy] at hsub
    linarith
  · have hmat : H.adjMatrix ℝ = G.adjMatrix ℝ + (-1 : ℝ) • (G \ H).adjMatrix ℝ := by
      refine Matrix.ext fun u v ↦ ?_
      simp only [_root_.SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, neg_one_mul, sdiff_adj]
      by_cases hH : H.Adj u v
      · simp [hH, hle hH]
      · by_cases hG : G.Adj u v <;> simp [hH, hG]
    have hlin : (H.adjMatrix ℝ).toEuclideanLin =
        (G.adjMatrix ℝ).toEuclideanLin + (-1 : ℝ) • ((G \ H).adjMatrix ℝ).toEuclideanLin := by
      rw [hmat, map_add, map_smul]
    have hsub := LinearMap.kyFanSum_add_le ((G.adjMatrix ℝ).toEuclideanLin)
      ((-1 : ℝ) • ((G \ H).adjMatrix ℝ).toEuclideanLin) (Fintype.card V)
    rw [← hlin, LinearMap.kyFanSum_smul, norm_neg, norm_one, one_mul,
      kyFanSum_adjMatrix_eq_energy, kyFanSum_adjMatrix_eq_energy,
      kyFanSum_adjMatrix_eq_energy] at hsub
    linarith

/-- **Day--So induced-subgraph energy deletion bounds**: for any subset `s : Set V` with induced
subgraph `H = G.induce s` and spanning embedding `H' = H.map (Function.Embedding.subtype s) ≤ G`,
`|G.energy - H.energy| ≤ (G \ H').energy ≤ G.energy + H.energy`. -/
theorem energy_induce_sdiff_bounds (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] :
    let H' : _root_.SimpleGraph V := (G.induce s).map (Function.Embedding.subtype (· ∈ s))
    |G.energy - (G.induce s).energy| ≤ (by classical exact (G \ H').energy) ∧
      (by classical exact (G \ H').energy) ≤ G.energy + (G.induce s).energy := by
  classical
  intro H'
  have hle : H' ≤ G := by
    intro u v huv
    rw [map_adj] at huv
    rcases huv with ⟨a, b, hab, rfl, rfl⟩
    exact hab
  have heq_energy : H'.energy = (G.induce s).energy := by
    let e : s ⊕ (sᶜ : Set V) ≃ V := Equiv.sumCompl (· ∈ s)
    have hmat :
        Matrix.reindex e.symm e.symm (H'.adjMatrix ℝ) =
          Matrix.fromBlocks ((G.induce s).adjMatrix ℝ) 0 0 0 := by
      refine Matrix.ext fun x y ↦ ?_
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          have hiff : H'.Adj (e (Sum.inl a)) (e (Sum.inl b)) ↔ G.Adj a.val b.val := by
            rw [map_adj]
            refine ⟨fun ⟨a', b', h, ha, hb⟩ ↦ ?_, fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩
            have ha' : a'.val = a.val := ha
            have hb' : b'.val = b.val := hb
            have hg : G.Adj a'.val b'.val := h
            rwa [ha', hb'] at hg
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₁, _root_.SimpleGraph.adjMatrix_apply, induce_adj]
          by_cases hab : G.Adj a.val b.val <;> simp [hiff, hab]
        | inr b =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, _root_.SimpleGraph.adjMatrix_apply, H',
            map_adj, e, ite_eq_right_iff]
          rintro ⟨_, b', _, _, hb⟩
          have hval : (b' : V) = (b : V) := hb
          exact absurd (hval ▸ b'.property) b.property
      | inr a =>
        cases y <;>
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            _root_.SimpleGraph.adjMatrix_apply, H', map_adj, e, ite_eq_right_iff]
          rintro ⟨a', _, _, ha, _⟩
          have hval : (a' : V) = (a : V) := ha
          exact absurd (hval ▸ a'.property) a.property
    have hchar :
        (H'.adjMatrix ℝ).charpoly =
          ((G.induce s).adjMatrix ℝ).charpoly *
            (Polynomial.X : ℝ[X]) ^ Fintype.card (sᶜ : Set V) := by
      rw [← Matrix.charpoly_reindex e.symm, hmat, Matrix.charpoly_fromBlocks_zero₁₂,
        Matrix.charpoly_zero]
    have hr1 := H'.roots_charpoly_adjMatrix_real
    have hr2 := (G.induce s).roots_charpoly_adjMatrix_real
    have hne1 : ((G.induce s).adjMatrix ℝ).charpoly ≠ 0 :=
      ((G.induce s).adjMatrix ℝ).charpoly_monic.ne_zero
    have hne2 : (Polynomial.X : ℝ[X]) ^ Fintype.card (sᶜ : Set V) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have hroots :
        Multiset.map H'.adjEigenvalues Finset.univ.val =
          Multiset.map (G.induce s).adjEigenvalues Finset.univ.val +
            Multiset.replicate (Fintype.card (sᶜ : Set V)) 0 := by
      rw [← hr1, ← hr2, hchar, Polynomial.roots_mul (mul_ne_zero hne1 hne2),
        Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton]
    have hsum1 : H'.energy =
        (Multiset.map (fun x ↦ |x|) (Multiset.map H'.adjEigenvalues Finset.univ.val)).sum := by
      rw [_root_.SimpleGraph.energy_def, Multiset.map_map]; rfl
    have hsum2 : (G.induce s).energy =
        (Multiset.map (fun x ↦ |x|)
          (Multiset.map (G.induce s).adjEigenvalues Finset.univ.val)).sum := by
      rw [_root_.SimpleGraph.energy_def, Multiset.map_map]; rfl
    rw [hsum1, hsum2, hroots, Multiset.map_add, Multiset.sum_add,
      Multiset.map_replicate, abs_zero, Multiset.sum_replicate, nsmul_zero, add_zero]
  rw [← heq_energy]
  exact ⟨abs_energy_sub_energy_le_sdiff hle, energy_sdiff_le_add hle⟩

end EdgeDeletionBounds

end PaperLib.SimpleGraph

end
