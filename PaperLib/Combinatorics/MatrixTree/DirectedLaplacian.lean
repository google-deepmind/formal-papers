/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Directed Outgoing Laplacians and Tutte's Directed Matrix-Tree Theorem

Develops weighted outgoing Laplacians (`outLaplacianMatrix`, `outLaplacianLin`) of a finite
directed multigraph over an arbitrary commutative ring `R`, Tutte / Chaiken–Kleitman's Directed
Matrix-Tree Theorem in principal-minor
(`det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum`), adjugate
(`adjugate_outLaplacianMatrix`), and signed order-preserving deleted-minor
(`det_submatrix_eraseOrderEmb_outLaplacianMatrix`) forms, the linear coefficient of the Laplacian
characteristic polynomial (`coeff_one_det_X_smul_one_add_outLaplacianMatrix`,
`coeff_one_charpoly_outLaplacianMatrix`, `coeff_one_det_X_smul_one_add_outLaplacianMatrix_one`),
and the universal arborescence generating polynomial (`arborescencePoly`).

## Main declarations

- `DirectedMultigraph.outLaplacianMatrix`, `DirectedMultigraph.outLaplacianLin`,
  `DirectedMultigraph.toLin'_outLaplacianMatrix`, `DirectedMultigraph.sum_row_outLaplacianMatrix`,
  `DirectedMultigraph.outLaplacianLin_const`, `DirectedMultigraph.det_outLaplacianMatrix_eq_zero`,
  `DirectedMultigraph.outLaplacianMatrix_map`, `DirectedMultigraph.outLaplacianMatrix_update_loop`
- `DirectedMultigraph.arborescenceWeightSum`, `DirectedMultigraph.arborescenceWeightSum_def`,
  `DirectedMultigraph.arborescenceWeightSum_map`, `DirectedMultigraph.arborescenceWeightSum_one`,
  `DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum`,
  `DirectedMultigraph.adjugate_outLaplacianMatrix`,
  `DirectedMultigraph.det_submatrix_eraseOrderEmb_outLaplacianMatrix`
- `DirectedMultigraph.monic_det_X_smul_one_add_outLaplacianMatrix`,
  `DirectedMultigraph.natDegree_det_X_smul_one_add_outLaplacianMatrix`,
  `DirectedMultigraph.coeff_zero_det_X_smul_one_add_outLaplacianMatrix`,
  `DirectedMultigraph.coeff_one_det_X_smul_one_add_outLaplacianMatrix`,
  `DirectedMultigraph.coeff_one_charpoly_outLaplacianMatrix`,
  `DirectedMultigraph.coeff_one_det_X_smul_one_add_outLaplacianMatrix_one`
- `DirectedMultigraph.arborescencePoly`, `DirectedMultigraph.arborescencePoly_def`,
  `DirectedMultigraph.arborescencePoly_map`, `DirectedMultigraph.eval₂_arborescencePoly`,
  `DirectedMultigraph.coeff_arborescencePoly_eq_ite`,
  `DirectedMultigraph.coeff_arborescencePoly_nonneg`,
  `DirectedMultigraph.arborescencePoly_ne_zero_iff`
- Non-vacuity and sharpness witnesses on `Fin 2` (`witness_two_cycle_arborescence`,
  `witness_edgeless_no_arborescence`, `witness_loop_parallel_arborescence`)

## References

* Robin Houston, Adam P. Goucher, Nathaniel Johnston, *A New Formula for the Determinant and
  Bounds on Its Tensor and Waring Ranks*, arXiv:2301.06586 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

/-! ### Weighted Outgoing Laplacian and Directed Matrix-Tree Theorem -/

section Laplacian

variable {V E R : Type*}

/-- Weighted outgoing Laplacian matrix of `G` with edge weights `w : E → R`. -/
def outLaplacianMatrix [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) : Matrix V V R :=
  Matrix.of fun u v ↦
    (if u = v then ∑ e ∈ G.outEdges u, w e else 0) -
      ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e

/-- Definitional expansion of `DirectedMultigraph.outLaplacianMatrix`. -/
theorem outLaplacianMatrix_def [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    G.outLaplacianMatrix w = Matrix.of fun u v ↦
      (if u = v then ∑ e ∈ G.outEdges u, w e else 0) -
        ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e := rfl

@[simp, grind =]
theorem outLaplacianMatrix_apply [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (u v : V) :
    G.outLaplacianMatrix w u v =
      (if u = v then ∑ e ∈ G.outEdges u, w e else 0) -
        ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e := rfl

/-- Weighted outgoing Laplacian linear operator `(V → R) →ₗ[R] (V → R)`. -/
def outLaplacianLin [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) : (V → R) →ₗ[R] (V → R) where
  toFun a u := ∑ e ∈ G.outEdges u, w e * (a u - a (G.tgt e))
  map_add' a b := funext fun u ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  map_smul' c a := funext fun u ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring

@[simp, grind =]
theorem outLaplacianLin_apply [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (a : V → R) (u : V) :
    G.outLaplacianLin w a u = ∑ e ∈ G.outEdges u, w e * (a u - a (G.tgt e)) := rfl

/-- The linear map `Matrix.toLin' (G.outLaplacianMatrix w)` coincides with
`G.outLaplacianLin w`. -/
theorem toLin'_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    Matrix.toLin' (G.outLaplacianMatrix w) = G.outLaplacianLin w := by
  refine LinearMap.ext fun a ↦ funext fun u ↦ ?_
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, outLaplacianLin_apply]
  simp only [dotProduct, outLaplacianMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ v : V, (if u = v then ∑ e ∈ G.outEdges u, w e else 0) * a v) =
      ∑ e ∈ G.outEdges u, w e * a u := by simp [Finset.sum_mul]
  have h2 : (∑ v : V, (∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e) * a v) =
      ∑ e ∈ G.outEdges u, w e * a (G.tgt e) := by
    calc ∑ v : V, (∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e) * a v
        = ∑ v : V, ∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e * a (G.tgt e) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
      _ = ∑ e ∈ G.outEdges u, w e * a (G.tgt e) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Every row of `G.outLaplacianMatrix w` sums to `0`. -/
theorem sum_row_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (u : V) :
    ∑ v : V, G.outLaplacianMatrix w u v = 0 := by
  have h := congrFun (DFunLike.congr_fun (G.toLin'_outLaplacianMatrix w) (fun _ ↦ (1 : R))) u
  simpa [Matrix.mulVec, dotProduct] using h

/-- Constant functions lie in the kernel of `G.outLaplacianLin w`. -/
theorem outLaplacianLin_const [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (c : R) :
    G.outLaplacianLin w (fun _ ↦ c) = 0 :=
  funext fun u ↦ by simp

/-- On a nonempty vertex type, the outgoing Laplacian has determinant `0`. -/
theorem det_outLaplacianMatrix_eq_zero [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    [Nonempty V] (G : DirectedMultigraph V E) (w : E → R) :
    (G.outLaplacianMatrix w).det = 0 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hdet := Matrix.det_updateCol_sum (G.outLaplacianMatrix w) u₀ (fun _ ↦ (1 : R))
  have hzero : Matrix.updateCol (G.outLaplacianMatrix w) u₀
      (fun k ↦ ∑ i : V, (1 : R) • G.outLaplacianMatrix w k i) =
      Matrix.updateCol (G.outLaplacianMatrix w) u₀ 0 := by
    ext i j
    by_cases hj : j = u₀
    · subst hj
      simp only [Matrix.updateCol_self, Pi.zero_apply, one_smul]
      exact G.sum_row_outLaplacianMatrix w i
    · simp [hj]
  rw [hzero, Matrix.det_eq_zero_of_column_eq_zero u₀ (fun _ ↦ by simp)] at hdet
  simpa using hdet.symm

/-- `outLaplacianMatrix` commutes with ring homomorphisms applied to edge weights. -/
theorem outLaplacianMatrix_map [Fintype E] [DecidableEq V] [CommRing R]
    {S : Type*} [CommRing S] (G : DirectedMultigraph V E) (w : E → R) (φ : R →+* S) :
    (G.outLaplacianMatrix w).map φ = G.outLaplacianMatrix (φ ∘ w) := by
  ext u v
  simp only [Matrix.map_apply, outLaplacianMatrix_apply, map_sub, map_sum]
  congr 1; split_ifs <;> simp

private theorem outLaplacianMatrix_apply_eq_sum_outEdges [Fintype E] [DecidableEq V]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (u v : V) :
    G.outLaplacianMatrix w u v =
      ∑ e ∈ G.outEdges u,
        w e * ((if G.src e = v then 1 else 0) - if G.tgt e = v then 1 else 0) := by
  rw [outLaplacianMatrix_apply]
  have h1 : (if u = v then ∑ e ∈ G.outEdges u, w e else 0) =
      ∑ e ∈ G.outEdges u, w e * (if G.src e = v then (1 : R) else 0) := by
    by_cases huv : u = v
    · subst huv
      simp only [ite_true]
      exact Finset.sum_congr rfl fun e he ↦ by simp [(G.mem_outEdges u e).mp he]
    · simp only [huv, ite_false]
      refine (Finset.sum_eq_zero fun e he ↦ ?_).symm
      simp [show G.src e ≠ v from fun h ↦ huv (((G.mem_outEdges u e).mp he).symm.trans h)]
  have h2 : (∑ e ∈ (G.outEdges u).filter (fun e ↦ G.tgt e = v), w e) =
      ∑ e ∈ G.outEdges u, w e * (if G.tgt e = v then (1 : R) else 0) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Modifying the weight of a loop leaves `G.outLaplacianMatrix w` unchanged. -/
theorem outLaplacianMatrix_update_loop [Fintype E] [DecidableEq V] [DecidableEq E]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) {e : E} (he : G.IsLoop e) (c : R) :
    G.outLaplacianMatrix (Function.update w e c) = G.outLaplacianMatrix w := by
  ext u v
  simp only [outLaplacianMatrix_apply_eq_sum_outEdges]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases hee' : e' = e
  · subst hee'
    have hst : G.src e' = G.tgt e' := he
    rw [hst, sub_self, mul_zero, mul_zero]
  · rw [Function.update_of_ne hee']

/-- Sum of edge-weight products over all `r`-rooted in-arborescences of `G`. -/
noncomputable def arborescenceWeightSum [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (r : V) : R :=
  ∑ T ∈ @Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ,
    ∏ e ∈ T, w e

/-- Definitional expansion of `DirectedMultigraph.arborescenceWeightSum`. -/
theorem arborescenceWeightSum_def [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (r : V) :
    G.arborescenceWeightSum w r =
      ∑ T ∈ @Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ,
        ∏ e ∈ T, w e := rfl

/-- `arborescenceWeightSum` commutes with ring homomorphisms applied to edge weights. -/
theorem arborescenceWeightSum_map [Fintype E] [CommRing R]
    {S : Type*} [CommRing S] (G : DirectedMultigraph V E) (w : E → R) (r : V) (φ : R →+* S) :
    φ (G.arborescenceWeightSum w r) = G.arborescenceWeightSum (φ ∘ w) r := by
  classical
  simp only [arborescenceWeightSum, map_sum, map_prod, Function.comp_apply]

/-- Over `ℤ` with unit weights `1`, `G.arborescenceWeightSum` counts the `r`-rooted
in-arborescences of `G`. -/
theorem arborescenceWeightSum_one [Fintype E]
    (G : DirectedMultigraph V E) (r : V) :
    G.arborescenceWeightSum (fun _ ↦ (1 : ℤ)) r =
      ((@Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ).card : ℤ) := by
  classical
  rw [arborescenceWeightSum_def, Finset.sum_congr rfl (fun _ _ ↦ Finset.prod_const_one)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem det_eq_one_of_rank_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R' : Type*) [CommRing R'] (M : Matrix ι ι R') (rank : ι → ℕ) (hdiag : ∀ i, M i i = 1)
    (hoff : ∀ i j, i ≠ j → M i j ≠ 0 → rank j < rank i) : M.det = 1 := by
  let b : ι → ℕᵒᵈ := fun i ↦ OrderDual.toDual (rank i)
  have htri : M.BlockTriangular b := fun i j hij ↦ by
    have hlt : rank i < rank j := hij
    by_contra hne
    exact absurd (hoff i j (by rintro rfl; exact lt_irrefl _ hlt) hne) (not_lt.mpr hlt.le)
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have hblock : M.toSquareBlock b a = (1 : Matrix {i : ι // b i = a} {i : ι // b i = a} R') := by
    ext u v
    rcases eq_or_ne u v with rfl | huv
    · simp [hdiag]
    · simp only [Matrix.toSquareBlock_def, Matrix.one_apply, huv, ↓reduceIte]
      by_contra hne
      have hlt : rank v.val < rank u.val := hoff u.val v.val (fun h ↦ huv (Subtype.ext h)) hne
      have heq : rank u.val = rank v.val :=
          congrArg OrderDual.ofDual (u.property.trans v.property.symm)
      omega
  rw [hblock, Matrix.det_one]

private def edgeIncRow [DecidableEq V] (R' : Type*) [CommRing R'] (G : DirectedMultigraph V E)
    (r : V) (e : E) (v : {x : V // x ≠ r}) : R' :=
  (if G.src e = v.val then 1 else 0) - (if G.tgt e = v.val then 1 else 0)

private theorem det_edgeIncRow_eq_zero_of_not_acyclic [Fintype V] [DecidableEq V]
    (R' : Type*) [CommRing R'] (G : DirectedMultigraph V E) (r : V) {φ : {v : V // v ≠ r} → E}
    (hsrc : ∀ u, G.src (φ u) = u.val) (hnot : ¬ G.IsAcyclicChoice r φ) :
    (Matrix.of fun u v : {x : V // x ≠ r} ↦ edgeIncRow R' G r (φ u) v).det = 0 := by
  classical
  let V' := {x : V // x ≠ r}
  let M : Matrix V' V' R' := Matrix.of fun u v ↦ edgeIncRow R' G r (φ u) v
  let step : V → V → Prop := fun x y ↦ ∃ hv : x ≠ r, G.tgt (φ ⟨x, hv⟩) = y
  have hex_u₀ : ∃ u₀ : V', ¬ Relation.ReflTransGen step u₀.val r := by
    by_contra h
    push Not at h
    exact hnot ⟨hsrc, h⟩
  obtain ⟨u₀, hu₀⟩ := hex_u₀
  let next : V → V := fun x ↦ if hx : x = r then r else G.tgt (φ ⟨x, hx⟩)
  have hinv : ∀ n, next^[n] u₀.val ≠ r ∧ Relation.ReflTransGen step u₀.val (next^[n] u₀.val) := by
    intro n
    induction n with
    | zero => exact ⟨u₀.property, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      have hne := ih.1
      have hnext : next^[n + 1] u₀.val = G.tgt (φ ⟨next^[n] u₀.val, hne⟩) := by
        rw [Function.iterate_succ_apply']; simp [next, hne]
      have hreach : Relation.ReflTransGen step u₀.val (next^[n + 1] u₀.val) :=
        ih.2.tail ⟨hne, hnext.symm⟩
      refine ⟨fun hr ↦ hu₀ ?_, hreach⟩
      rw [hr] at hreach
      exact hreach
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card V + 1) ↦ next^[i.val] u₀.val) (by simp)
  have hex_per : ∃ a : ℕ, ∃ k : ℕ, 0 < k ∧ next^[k] (next^[a] u₀.val) = next^[a] u₀.val := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · refine ⟨i.val, j.val - i.val, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
    · refine ⟨j.val, i.val - j.val, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
  obtain ⟨a, k₀, hk₀_pos, hk₀_eq⟩ := hex_per
  let x₀ := next^[a] u₀.val
  have hex_k : ∃ k, 0 < k ∧ next^[k] x₀ = x₀ := ⟨k₀, hk₀_pos, hk₀_eq⟩
  let k := Nat.find hex_k
  have hk_spec : 0 < k ∧ next^[k] x₀ = x₀ := Nat.find_spec hex_k
  have hk_min : ∀ m, 0 < m → m < k → next^[m] x₀ ≠ x₀ :=
    fun m hm1 hm2 h ↦ Nat.find_min hex_k hm2 ⟨hm1, h⟩
  have hx_ne : ∀ m, next^[m] x₀ ≠ r := fun m ↦ by
    dsimp only [x₀]; rw [← Function.iterate_add_apply]; exact (hinv (m + a)).1
  have hinj : Set.InjOn (fun i : ℕ ↦ (⟨next^[i] x₀, hx_ne i⟩ : V')) (Finset.range k) := by
    intro i hi j hj hEq
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    have hEq' : next^[i] x₀ = next^[j] x₀ := congrArg Subtype.val hEq
    by_contra hij'
    have hshift_bad : ∀ {p q : ℕ}, p < q → q < k → next^[p] x₀ = next^[q] x₀ → False := by
      intro p q hpq hqk hpq_eq
      have hshift : next^[p + (k - q)] x₀ = x₀ := by
        calc next^[p + (k - q)] x₀ = next^[k - q] (next^[p] x₀) := by
              rw [add_comm, Function.iterate_add_apply]
          _ = next^[k - q] (next^[q] x₀) := by rw [hpq_eq]
          _ = next^[k] x₀ := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hqk.le]
          _ = x₀ := hk_spec.2
      exact hk_min (p + (k - q)) (by omega) (by omega) hshift
    rcases lt_or_gt_of_ne hij' with hlt | hlt
    · exact hshift_bad hlt hj hEq'
    · exact hshift_bad hlt hi hEq'.symm
  let f : ℕ → V' := fun i ↦ ⟨next^[i] x₀, hx_ne i⟩
  let C : Finset V' := (Finset.range k).image f
  let c₀ : V' := f 0
  have hc₀ : c₀ ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_spec.1, rfl⟩
  let wt : V' → R' := fun u ↦ if u ∈ C then 1 else 0
  have hdet := Matrix.det_updateRow_sum M c₀ wt
  have hzero : M.updateRow c₀ (∑ u : V', wt u • M u) = M.updateRow c₀ 0 := by
    ext u v
    by_cases hu : u = c₀
    · subst hu
      simp only [Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      have hwt : (∑ w : V', wt w * M w v) = ∑ w ∈ C, M w v := by simp [wt]
      rw [hwt, Finset.sum_image hinj]
      have hterm : ∀ i ∈ Finset.range k, M (f i) v =
          (if next^[i] x₀ = v.val then (1 : R') else 0) -
            (if next^[i + 1] x₀ = v.val then 1 else 0) := fun i _ ↦ by
        simp only [M, Matrix.of_apply, edgeIncRow, hsrc]
        have hstep : G.tgt (φ (f i)) = next^[i + 1] x₀ := by
          rw [Function.iterate_succ_apply']; simp [next, hx_ne i, f]
        rw [hstep]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun i ↦ if next^[i] x₀ = v.val then
        (1 : R') else 0) k, Function.iterate_zero_apply, hk_spec.2, sub_self]
    · simp [hu]
  rw [hzero, Matrix.det_eq_zero_of_row_eq_zero c₀ (fun _ ↦ by simp)] at hdet
  simpa [wt, hc₀] using hdet.symm

private theorem iterate_eq_of_reflTransGen [DecidableEq V] (G : DirectedMultigraph V E) {r : V}
    {φ : {v : V // v ≠ r} → E} {x : V}
    (h : Relation.ReflTransGen (fun a b ↦ ∃ hv : a ≠ r, G.tgt (φ ⟨a, hv⟩) = b) x r) :
    ∃ n : ℕ, (fun y ↦ if hy : y = r then r else G.tgt (φ ⟨y, hy⟩))^[n] x = r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨ha, rfl⟩ := hab
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    simpa [ha] using hn

private theorem det_edgeIncRow_eq_one_of_acyclic [Fintype V] [DecidableEq V]
    (R' : Type*) [CommRing R'] (G : DirectedMultigraph V E) (r : V) {φ : {v : V // v ≠ r} → E}
    (hacyc : G.IsAcyclicChoice r φ) :
    (Matrix.of fun u v : {x : V // x ≠ r} ↦ edgeIncRow R' G r (φ u) v).det = 1 := by
  classical
  let V' := {x : V // x ≠ r}
  let M : Matrix V' V' R' := Matrix.of fun u v ↦ edgeIncRow R' G r (φ u) v
  let next : V → V := fun x ↦ if hx : x = r then r else G.tgt (φ ⟨x, hx⟩)
  have hex_r : ∀ u : V', ∃ n : ℕ, next^[n] u.val = r :=
    fun u ↦ iterate_eq_of_reflTransGen G (hacyc.2 u)
  let rank : V' → ℕ := fun u ↦ Nat.find (hex_r u)
  refine det_eq_one_of_rank_lt R' M rank ?_ ?_
  · intro u
    have hne : G.tgt (φ u) ≠ u.val := by
      intro heq
      have hfix : ∀ n, next^[n] u.val = u.val := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [next, u.property, heq]
      exact u.property ((hfix (rank u)).symm.trans (Nat.find_spec (hex_r u)))
    simp [M, edgeIncRow, hacyc.1 u, hne]
  · intro u v huv hne
    have huv' : u.val ≠ v.val := fun h ↦ huv (Subtype.ext h)
    simp only [M, Matrix.of_apply, edgeIncRow, hacyc.1 u, huv', ite_false, zero_sub,
      neg_ne_zero] at hne
    have htv : G.tgt (φ u) = v.val := by
      by_contra hne'; simp [hne'] at hne
    have hnext_u : next u.val = v.val := by simp [next, u.property, htv]
    have hpos : 0 < rank u := by
      by_contra hz
      have h0 : rank u = 0 := Nat.eq_zero_of_not_pos hz
      have hspec : next^[rank u] u.val = r := Nat.find_spec (hex_r u)
      rw [h0, Function.iterate_zero_apply] at hspec
      exact u.property hspec
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hspec : next^[rank u] u.val = r := Nat.find_spec (hex_r u)
    rw [hm, Function.iterate_succ_apply, hnext_u] at hspec
    have hle : rank v ≤ m := Nat.find_le hspec
    omega

/-- **Directed Matrix-Tree Theorem (Tutte / Chaiken–Kleitman)**: over any commutative ring `R`,
the principal `(r, r)`-cofactor of `G.outLaplacianMatrix w` equals the sum of edge-weight
products over all `r`-rooted in-arborescences of `G`. -/
theorem det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum [Fintype V] [Fintype E]
    [DecidableEq V] [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (r : V) :
    ((G.outLaplacianMatrix w).submatrix (fun x : {v : V // v ≠ r} ↦ x.val)
      (fun x : {v : V // v ≠ r} ↦ x.val)).det = G.arborescenceWeightSum w r := by
  classical
  let V' := {v : V // v ≠ r}
  let Lr : Matrix V' V' R := (G.outLaplacianMatrix w).submatrix Subtype.val Subtype.val
  have hrow : ∀ u : V', Lr u = ∑ e ∈ G.outEdges u.val, w e • edgeIncRow R G r e := fun u ↦ by
    ext v
    simp only [Lr, Matrix.submatrix_apply, outLaplacianMatrix_apply_eq_sum_outEdges,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeIncRow]
  have hdet : Lr.det = ∑ φ ∈ Fintype.piFinset (fun u : V' ↦ G.outEdges u.val),
      (∏ u : V', w (φ u)) * (Matrix.of fun u v : V' ↦ edgeIncRow R G r (φ u) v).det := by
    have hfun : (Lr : V' → V' → R) =
        fun u : V' ↦ ∑ e ∈ G.outEdges u.val, w e • edgeIncRow R G r e := funext hrow
    change (Matrix.detRowAlternating : (V' → R) [⋀^V']→ₗ[R] R).toMultilinearMap
      (Lr : V' → V' → R) = _
    rw [hfun, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [hdet]
  have hfilter : Fintype.piFinset (fun u : V' ↦ G.outEdges u.val) =
      Finset.univ.filter (fun φ : V' → E ↦ ∀ u, G.src (φ u) = u.val) := by ext φ; simp
  rw [hfilter, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun φ : V' → E ↦ ∀ u, G.src (φ u) = u.val)) (G.IsAcyclicChoice r)]
  have hzero : (∑ φ ∈ (Finset.univ.filter (fun φ : V' → E ↦ ∀ u, G.src (φ u) = u.val)).filter
      (fun φ ↦ ¬ G.IsAcyclicChoice r φ),
      (∏ u : V', w (φ u)) * (Matrix.of fun u v : V' ↦ edgeIncRow R G r (φ u) v).det) = 0 :=
    Finset.sum_eq_zero fun φ hφ ↦ by
      have h := Finset.mem_filter.mp hφ
      rw [det_edgeIncRow_eq_zero_of_not_acyclic R G r (Finset.mem_filter.mp h.1).2 h.2, mul_zero]
  have hfilt_eq : (Finset.univ.filter (fun φ : V' → E ↦ ∀ u, G.src (φ u) = u.val)).filter
      (G.IsAcyclicChoice r) = Finset.univ.filter (G.IsAcyclicChoice r) := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  rw [hzero, add_zero, hfilt_eq]
  have hone : (∑ φ ∈ Finset.univ.filter (G.IsAcyclicChoice r),
      (∏ u : V', w (φ u)) * (Matrix.of fun u v : V' ↦ edgeIncRow R G r (φ u) v).det) =
      ∑ φ ∈ Finset.univ.filter (G.IsAcyclicChoice r), ∏ u : V', w (φ u) :=
    Finset.sum_congr rfl fun φ hφ ↦ by
      rw [det_edgeIncRow_eq_one_of_acyclic R G r (Finset.mem_filter.mp hφ).2, mul_one]
  rw [hone, arborescenceWeightSum_def]
  refine Finset.sum_bij (fun φ hφ ↦ ((G.inArborescenceEquivAcyclicChoice r).symm
      ⟨φ, (Finset.mem_filter.mp hφ).2⟩).val)
    (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((G.inArborescenceEquivAcyclicChoice r).symm ⟨φ, (Finset.mem_filter.mp hφ).2⟩).property⟩)
    (fun φ₁ hφ₁ φ₂ hφ₂ heq ↦ ?_) (fun T hT ↦ ?_) (fun φ hφ ↦ ?_)
  · have hsub : (G.inArborescenceEquivAcyclicChoice r).symm ⟨φ₁, (Finset.mem_filter.mp hφ₁).2⟩ =
        (G.inArborescenceEquivAcyclicChoice r).symm ⟨φ₂, (Finset.mem_filter.mp hφ₂).2⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((G.inArborescenceEquivAcyclicChoice r).symm.injective hsub)
  · let φ₀ := (G.inArborescenceEquivAcyclicChoice r) ⟨T, (Finset.mem_filter.mp hT).2⟩
    refine ⟨φ₀.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ₀.property⟩, ?_⟩
    exact congrArg Subtype.val ((G.inArborescenceEquivAcyclicChoice r).symm_apply_apply
      ⟨T, (Finset.mem_filter.mp hT).2⟩)
  · rw [inArborescenceEquivAcyclicChoice_symm_coe]
    have hinj : Set.InjOn φ (Finset.univ : Finset V') := fun u _ v _ huv ↦
      Subtype.ext (((Finset.mem_filter.mp hφ).2.1 u).symm.trans
        ((congrArg G.src huv).trans ((Finset.mem_filter.mp hφ).2.1 v)))
    exact (Finset.prod_image hinj).symm

/-- **Directed Matrix-Tree Theorem (adjugate form)**: over any commutative ring `R`, the `(v, r)`
entry of `(G.outLaplacianMatrix w).adjugate` is independent of `v` and equals
`G.arborescenceWeightSum w r`. -/
theorem adjugate_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (v r : V) :
    (G.outLaplacianMatrix w).adjugate v r = G.arborescenceWeightSum w r := by
  classical
  let M := G.outLaplacianMatrix w
  have hrr : M.adjugate r r = G.arborescenceWeightSum w r := by
    let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let A : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) R :=
      M.submatrix eFin.symm eFin.symm
    have hadj : M.adjugate r r = A.adjugate (eFin r) (eFin r) := by
      have h := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eFin.symm M)
        (eFin r)) (eFin r)
      simp [A]
    have hminor := SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate A (eFin r) (eFin r)
    have hsign : (-1 : R) ^ (SimpleGraph.ordRank (eFin r) + SimpleGraph.ordRank (eFin r)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul] at hminor
    let φ : Fin (Fintype.card (Fin (Fintype.card V)) - 1) ≃ {x : V // x ≠ r} := by
      refine Equiv.ofBijective (fun k ↦ ⟨eFin.symm (SimpleGraph.eraseOrderEmb (eFin r) k),
        fun h ↦ SimpleGraph.eraseOrderEmb_ne (eFin r) k (eFin.symm_apply_eq.mp h)⟩) ⟨?_, ?_⟩
      · intro k₁ k₂ h
        exact (SimpleGraph.eraseOrderEmb (eFin r)).injective
          (eFin.symm.injective (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        have hmem : eFin x ∈ Finset.univ.erase (eFin r) :=
          Finset.mem_erase.mpr ⟨eFin.injective.ne hx, Finset.mem_univ _⟩
        rw [← SimpleGraph.image_eraseOrderEmb (eFin r), Finset.mem_image] at hmem
        obtain ⟨k, _, hk⟩ := hmem
        exact ⟨k, Subtype.ext (by simp [hk])⟩
    have hsub : A.submatrix (SimpleGraph.eraseOrderEmb (eFin r))
        (SimpleGraph.eraseOrderEmb (eFin r)) =
        (M.submatrix Subtype.val Subtype.val).submatrix φ φ := by
      ext i j; rfl
    rw [hadj, ← hminor, hsub, Matrix.det_submatrix_equiv_self φ,
      G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w r]
  have hdiff : (M.updateRow r (Pi.single v (1 : R) - Pi.single r (1 : R))).det = 0 := by
    let N := M.updateRow r (Pi.single v (1 : R) - Pi.single r (1 : R))
    have hdet := Matrix.det_updateCol_sum N r (fun _ ↦ (1 : R))
    have hrow0 : ∀ i : V, ∑ j : V, N i j = 0 := fun i ↦ by
      by_cases hi : i = r
      · subst hi
        simp [N, Matrix.updateRow_self, Finset.sum_sub_distrib, Pi.single_apply]
      · simp only [N, Matrix.updateRow_ne hi]
        exact G.sum_row_outLaplacianMatrix w i
    have hzero : N.updateCol r (fun i ↦ ∑ j : V, (1 : R) • N i j) = N.updateCol r 0 := by
      ext i j
      by_cases hj : j = r
      · subst hj; simp only [Matrix.updateCol_self, Pi.zero_apply, one_smul]; exact hrow0 i
      · simp [hj]
    rw [hzero, Matrix.det_eq_zero_of_column_eq_zero r (fun _ ↦ by simp)] at hdet
    simpa [N] using hdet.symm
  have hadd := Matrix.det_updateRow_add M r (Pi.single v (1 : R) - Pi.single r 1) (Pi.single r 1)
  rw [sub_add_cancel, hdiff, zero_add] at hadd
  rw [Matrix.adjugate_apply, hadd, ← Matrix.adjugate_apply, hrr]

/-- **Directed Matrix-Tree Theorem (signed deleted-minor form)**: over any commutative ring `R`
and finite linearly ordered vertex type `V`, deleting row `r` and column `v` of
`G.outLaplacianMatrix w` gives `(-1)^(ordRank v + ordRank r) * G.arborescenceWeightSum w r`. -/
theorem det_submatrix_eraseOrderEmb_outLaplacianMatrix [Fintype V] [LinearOrder V] [Fintype E]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) (v r : V) :
    ((G.outLaplacianMatrix w).submatrix (SimpleGraph.eraseOrderEmb r)
      (SimpleGraph.eraseOrderEmb v)).det =
      (-1 : R) ^ (SimpleGraph.ordRank v + SimpleGraph.ordRank r) *
        G.arborescenceWeightSum w r := by
  rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    G.adjugate_outLaplacianMatrix w v r]

end Laplacian

/-! ### Characteristic Polynomial Linear Coefficient -/

section Charpoly

variable {V E R : Type*} [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]

private theorem charpoly_neg_outLaplacianMatrix (G : DirectedMultigraph V E) (w : E → R) :
    (-G.outLaplacianMatrix w).charpoly =
      ((Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) +
        (G.outLaplacianMatrix w).map Polynomial.C).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [sub_eq_add_neg]
  · simp [hij]

/-- `det (X • 1 + (G.outLaplacianMatrix w).map C)` is a monic polynomial. -/
theorem monic_det_X_smul_one_add_outLaplacianMatrix (G : DirectedMultigraph V E) (w : E → R) :
    ((Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) +
      (G.outLaplacianMatrix w).map Polynomial.C).det.Monic := by
  rw [← charpoly_neg_outLaplacianMatrix]
  exact Matrix.charpoly_monic _

/-- Over a nontrivial ring `R`, `det (X • 1 + (G.outLaplacianMatrix w).map C)` has natural degree
`Fintype.card V`. -/
theorem natDegree_det_X_smul_one_add_outLaplacianMatrix [Nontrivial R]
    (G : DirectedMultigraph V E) (w : E → R) :
    ((Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) +
      (G.outLaplacianMatrix w).map Polynomial.C).det.natDegree = Fintype.card V := by
  rw [← charpoly_neg_outLaplacianMatrix]
  exact Matrix.charpoly_natDegree_eq_dim _

/-- On a nonempty vertex type, the constant term of
`det (X • 1 + (G.outLaplacianMatrix w).map C)` is `0`. -/
theorem coeff_zero_det_X_smul_one_add_outLaplacianMatrix [Nonempty V]
    (G : DirectedMultigraph V E) (w : E → R) :
    ((Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) +
      (G.outLaplacianMatrix w).map Polynomial.C).det.coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmap : (Polynomial.evalRingHom 0).mapMatrix
      ((Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) +
        (G.outLaplacianMatrix w).map Polynomial.C) = G.outLaplacianMatrix w := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    by_cases hij : i = j <;> simp [hij]
  rw [hmap, G.det_outLaplacianMatrix_eq_zero w]

private theorem sum_powersetCard_det_submatrix_outLaplacianMatrix [Nonempty V]
    (G : DirectedMultigraph V E) (w : E → R) :
    ∑ s ∈ Finset.univ.powersetCard (Fintype.card V - 1),
      ((G.outLaplacianMatrix w).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ r : V, G.arborescenceWeightSum w r := by
  refine (Finset.sum_bij (fun r _ ↦ Finset.univ.erase r)
    (fun r _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
    (fun r₁ _ r₂ _ heq ↦ by
      by_contra hne
      have hr1 : r₁ ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← heq] at hr1
      exact (Finset.mem_erase.mp hr1).1 rfl)
    (fun s hs ↦ by
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      have hcomp : (Finset.univ \ s).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
        rw [Finset.card_univ] at this
        omega
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcomp
      refine ⟨r, Finset.mem_univ _, ?_⟩
      ext v
      have hv_mem : v ∈ Finset.univ \ s ↔ v = r := by rw [hr, Finset.mem_singleton]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff, true_and] at *
      tauto)
    (fun r _ ↦ ?_)).symm
  let e : {v : V // v ∈ Finset.univ.erase r} ≃ {v : V // v ≠ r} :=
    { toFun := fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
      invFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : ((G.outLaplacianMatrix w).submatrix
        (Subtype.val : Finset.univ.erase r → V)
        (Subtype.val : Finset.univ.erase r → V)) =
      ((G.outLaplacianMatrix w).submatrix (fun x : {v : V // v ≠ r} ↦ x.val)
        (fun x : {v : V // v ≠ r} ↦ x.val)).submatrix e e := by ext i j; rfl
  rw [hsub, Matrix.det_submatrix_equiv_self e,
    G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w r]

/-- The linear coefficient (`coeff 1`) of `det (X • 1 + (G.outLaplacianMatrix w).map C)` equals
the sum over all roots `r : V` of `G.arborescenceWeightSum w r`. -/
theorem coeff_one_det_X_smul_one_add_outLaplacianMatrix (G : DirectedMultigraph V E)
    (w : E → R) :
    ((Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) +
      (G.outLaplacianMatrix w).map Polynomial.C).det.coeff 1 =
      ∑ r : V, G.arborescenceWeightSum w r := by
  cases isEmpty_or_nonempty V
  · simp [Matrix.det_isEmpty, Polynomial.coeff_one]
  · rw [← charpoly_neg_outLaplacianMatrix]
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have h1 : 1 = Fintype.card V - (Fintype.card V - 1) := by omega
    rw [h1, Matrix.charpoly_coeff_eq_sum_minors _ (Fintype.card V - 1) (Nat.sub_le _ _)]
    have hterm : ∀ s ∈ Finset.univ.powersetCard (Fintype.card V - 1),
        ((-G.outLaplacianMatrix w).submatrix (Subtype.val : s → V)
          (Subtype.val : s → V)).det =
        (-1 : R) ^ (Fintype.card V - 1) *
          ((G.outLaplacianMatrix w).submatrix (Subtype.val : s → V)
            (Subtype.val : s → V)).det := fun s hs ↦ by
      have hcard : Fintype.card s = Fintype.card V - 1 := by
        simpa using (Finset.mem_powersetCard.mp hs).2
      have hsub_neg : (-G.outLaplacianMatrix w).submatrix (Subtype.val : s → V)
          (Subtype.val : s → V) =
          -((G.outLaplacianMatrix w).submatrix (Subtype.val : s → V)
            (Subtype.val : s → V)) := rfl
      rw [hsub_neg, Matrix.det_neg, hcard]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]
    exact G.sum_powersetCard_det_submatrix_outLaplacianMatrix w

/-- On a nonempty vertex type, the linear coefficient (`coeff 1`) of the characteristic polynomial
`(G.outLaplacianMatrix w).charpoly` equals
`(-1) ^ (Fintype.card V - 1) * ∑ r : V, G.arborescenceWeightSum w r`. -/
theorem coeff_one_charpoly_outLaplacianMatrix [Nonempty V] (G : DirectedMultigraph V E)
    (w : E → R) :
    (G.outLaplacianMatrix w).charpoly.coeff 1 =
      (-1 : R) ^ (Fintype.card V - 1) * ∑ r : V, G.arborescenceWeightSum w r := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have h1 : 1 = Fintype.card V - (Fintype.card V - 1) := by omega
  conv_lhs => rw [h1]
  rw [Matrix.charpoly_coeff_eq_sum_minors _ (Fintype.card V - 1) (Nat.sub_le _ _),
    G.sum_powersetCard_det_submatrix_outLaplacianMatrix w]

/-- Over `ℤ` with unit edge weights, the linear coefficient (`coeff 1`) of
`det (X • 1 + (G.outLaplacianMatrix (fun _ ↦ 1)).map C)` equals the total number of rooted
in-arborescences of `G`. -/
theorem coeff_one_det_X_smul_one_add_outLaplacianMatrix_one (G : DirectedMultigraph V E) :
    ((Polynomial.X : Polynomial ℤ) • (1 : Matrix V V (Polynomial ℤ)) +
      (G.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).map Polynomial.C).det.coeff 1 =
      ∑ r : V, ((@Finset.filter _ (G.IsInArborescence r)
        (Classical.decPred _) Finset.univ).card : ℤ) := by
  rw [G.coeff_one_det_X_smul_one_add_outLaplacianMatrix]
  exact Finset.sum_congr rfl fun r _ ↦ G.arborescenceWeightSum_one r

end Charpoly

/-! ### Arborescence Generating Polynomial -/

section ArborescencePoly

variable {V E : Type*}

/-- Universal arborescence generating polynomial in `MvPolynomial E R` rooted at `r`. -/
noncomputable def arborescencePoly [Fintype E] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] (r : V) : MvPolynomial E R :=
  G.arborescenceWeightSum (MvPolynomial.X (R := R)) r

/-- Definitional expansion of `DirectedMultigraph.arborescencePoly`. -/
theorem arborescencePoly_def [Fintype E] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] (r : V) :
    G.arborescencePoly R r = G.arborescenceWeightSum (MvPolynomial.X (R := R)) r := rfl

/-- `arborescencePoly` commutes with coefficient ring homomorphisms `MvPolynomial.map φ`. -/
theorem arborescencePoly_map [Fintype E] (G : DirectedMultigraph V E)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : V) :
    MvPolynomial.map φ (G.arborescencePoly R r) = G.arborescencePoly S r := by
  have h := G.arborescenceWeightSum_map (MvPolynomial.X (R := R)) r (MvPolynomial.map φ)
  have hcomp : (MvPolynomial.map φ : MvPolynomial E R →+* MvPolynomial E S) ∘
      MvPolynomial.X = MvPolynomial.X := funext fun e ↦ MvPolynomial.map_X φ e
  simpa [arborescencePoly, hcomp] using h

/-- Evaluating `G.arborescencePoly R r` along `φ : R →+* S` and weights `w : E → S` yields
`G.arborescenceWeightSum w r`. -/
theorem eval₂_arborescencePoly [Fintype E] (G : DirectedMultigraph V E)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : E → S) (r : V) :
    MvPolynomial.eval₂ φ w (G.arborescencePoly R r) = G.arborescenceWeightSum w r := by
  have h := G.arborescenceWeightSum_map (MvPolynomial.X (R := R)) r (MvPolynomial.eval₂Hom φ w)
  have hcomp : (MvPolynomial.eval₂Hom φ w : MvPolynomial E R →+* S) ∘ MvPolynomial.X = w :=
    funext fun e ↦ MvPolynomial.eval₂Hom_X' φ w e
  rw [arborescencePoly_def, ← MvPolynomial.coe_eval₂Hom, h, hcomp]

private theorem prod_X_eq_monomial {R : Type*} [CommRing R] (T : Finset E) :
    (∏ e ∈ T, (MvPolynomial.X e : MvPolynomial E R)) =
      MvPolynomial.monomial (∑ e ∈ T, Finsupp.single e 1) (1 : R) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem sum_single_eq_sum_single_iff {T₁ T₂ : Finset E} :
    (∑ e ∈ T₁, Finsupp.single e 1) = (∑ e ∈ T₂, Finsupp.single e 1) ↔ T₁ = T₂ := by
  classical
  refine ⟨fun h ↦ Finset.ext fun e ↦ ?_, fun h ↦ h ▸ rfl⟩
  have he := congrArg (fun f : E →₀ ℕ ↦ f e) h
  have hval : ∀ T : Finset E, (∑ a ∈ T, Finsupp.single a 1) e = if e ∈ T then 1 else 0 := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
      by_cases hae : a = e
      · subst hae; simp [ha]
      · simp [Ne.symm hae]
  rw [hval T₁, hval T₂] at he
  by_cases h1 : e ∈ T₁ <;> by_cases h2 : e ∈ T₂ <;> simp_all

/-- Each monomial coefficient of `G.arborescencePoly R r` is `1` if the exponent vector is the
indicator of an `r`-rooted in-arborescence, and `0` otherwise. -/
theorem coeff_arborescencePoly_eq_ite [Fintype E] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] (r : V) (α : E →₀ ℕ) :
    (G.arborescencePoly R r).coeff α =
      @ite R (∃ T : Finset E, G.IsInArborescence r T ∧ α = ∑ e ∈ T, Finsupp.single e 1)
        (Classical.propDecidable _) 1 0 := by
  classical
  rw [arborescencePoly_def, arborescenceWeightSum_def, MvPolynomial.coeff_sum]
  simp_rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hex : ∃ T : Finset E, G.IsInArborescence r T ∧ α = ∑ e ∈ T, Finsupp.single e 1
  · simp only [hex, ↓reduceIte]
    obtain ⟨T₀, hT₀, rfl⟩ := hex
    rw [Finset.sum_eq_single T₀]
    · simp
    · intro T _ hne
      rw [ite_eq_right_iff]
      intro hEq
      exact absurd (sum_single_eq_sum_single_iff.mp hEq.symm) hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩) hnot
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [ite_eq_right_iff]
    intro hEq
    exact absurd ⟨T, (Finset.mem_filter.mp hT).2, hEq⟩ hex

/-- Every coefficient of `G.arborescencePoly ℤ r` is nonnegative. -/
theorem coeff_arborescencePoly_nonneg [Fintype E] (G : DirectedMultigraph V E)
    (r : V) (α : E →₀ ℕ) :
    0 ≤ (G.arborescencePoly ℤ r).coeff α := by
  rw [coeff_arborescencePoly_eq_ite]
  split_ifs <;> norm_num

/-- Over any nontrivial commutative ring `R`, `G.arborescencePoly R r ≠ 0` if and only if `G`
admits at least one `r`-rooted in-arborescence. -/
theorem arborescencePoly_ne_zero_iff [Fintype E] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] [Nontrivial R] (r : V) :
    G.arborescencePoly R r ≠ 0 ↔ ∃ T : Finset E, G.IsInArborescence r T := by
  constructor
  · intro hne
    by_contra hno
    apply hne
    ext α
    rw [coeff_arborescencePoly_eq_ite, AddMonoidAlgebra.coeff_zero]
    simp [show ¬ ∃ T : Finset E, G.IsInArborescence r T ∧ α = ∑ e ∈ T, Finsupp.single e 1 from
      fun ⟨T, hT, _⟩ ↦ hno ⟨T, hT⟩]
  · rintro ⟨T, hT⟩ hzero
    have hcoeff := congrArg (fun p : MvPolynomial E R ↦ p.coeff (∑ e ∈ T, Finsupp.single e 1)) hzero
    rw [coeff_arborescencePoly_eq_ite, AddMonoidAlgebra.coeff_zero] at hcoeff
    simp only [show ∃ T' : Finset E, G.IsInArborescence r T' ∧
      ∑ e ∈ T, Finsupp.single e 1 = ∑ e ∈ T', Finsupp.single e 1 from ⟨T, hT, rfl⟩,
      ↓reduceIte] at hcoeff
    exact one_ne_zero hcoeff

end ArborescencePoly

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: the 2-cycle (`0 → 1` via edge `0`, `1 → 0` via edge `1`) has
unique `0`-rooted in-arborescence `{1}`, nonzero `arborescencePoly`, `(0, 0)`-cofactor `w 1`,
adjugate entries `(v, 0) ↦ w 1` and `(v, 1) ↦ w 0`, and characteristic polynomial linear
coefficient `w 0 + w 1`. -/
theorem witness_two_cycle_arborescence (R : Type*) [CommRing R] [Nontrivial R]
    (w : Fin 2 → R) :
    let G : DirectedMultigraph (Fin 2) (Fin 2) := ⟨id, fun e ↦ 1 - e⟩
    G.IsInArborescence 0 {1} ∧
    G.arborescencePoly R 0 ≠ 0 ∧
    G.arborescencePoly R 0 = MvPolynomial.X 1 ∧
    ((G.outLaplacianMatrix w).submatrix (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)).det = w 1 ∧
    (∀ v : Fin 2, (G.outLaplacianMatrix w).adjugate v 0 = w 1) ∧
    (∀ v : Fin 2, (G.outLaplacianMatrix w).adjugate v 1 = w 0) ∧
    ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) +
      (G.outLaplacianMatrix w).map Polynomial.C).det.coeff 1 = w 0 + w 1 := by
  intro G
  have h1 : G.IsInArborescence 0 {1} := by
    refine ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · have hv1 : v = 1 := by fin_cases v <;> simp_all
      subst hv1
      exact ⟨1, ⟨Finset.mem_singleton_self 1, rfl⟩, fun e ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
    · fin_cases v
      · exact ReachesIn.refl G {1} 0
      · exact ReachesIn.single (G := G) (Finset.mem_singleton_self 1)
  have h0 : G.IsInArborescence 1 {0} := by
    refine ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · have hv0 : v = 0 := by fin_cases v <;> simp_all
      subst hv0
      exact ⟨0, ⟨Finset.mem_singleton_self 0, rfl⟩, fun e ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
    · fin_cases v
      · exact ReachesIn.single (G := G) (Finset.mem_singleton_self 0)
      · exact ReachesIn.refl G {0} 1
  have hsum0 : ∀ {S : Type _} [CommRing S] (u : Fin 2 → S),
      G.arborescenceWeightSum u 0 = u 1 := fun {S} _ u ↦ by
    classical
    rw [arborescenceWeightSum_def, Finset.sum_eq_single ({1} : Finset (Fin 2))]
    · simp
    · intro T hT hne; exfalso; apply hne
      obtain ⟨e, ⟨he, hsrc⟩, _⟩ := (Finset.mem_filter.mp hT).2.2.1 1 (by decide)
      have he1 : e = 1 := hsrc; subst he1
      ext a; fin_cases a
      · exact iff_of_false (fun ha ↦ (Finset.mem_filter.mp hT).2.1 0 ha rfl) (by decide)
      · simp [he]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) hnot
  have hsum1 : G.arborescenceWeightSum w 1 = w 0 := by
    classical
    rw [arborescenceWeightSum_def, Finset.sum_eq_single ({0} : Finset (Fin 2))]
    · simp
    · intro T hT hne; exfalso; apply hne
      obtain ⟨e, ⟨he, hsrc⟩, _⟩ := (Finset.mem_filter.mp hT).2.2.1 0 (by decide)
      have he0 : e = 0 := hsrc; subst he0
      ext a; fin_cases a
      · simp [he]
      · exact iff_of_false (fun ha ↦ (Finset.mem_filter.mp hT).2.1 1 ha rfl) (by decide)
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩) hnot
  have hsum0_w : G.arborescenceWeightSum w 0 = w 1 := hsum0 w
  have hsum0_mv : G.arborescencePoly R 0 = MvPolynomial.X 1 :=
    hsum0 (MvPolynomial.X (R := R))
  have hcoeff := G.coeff_one_det_X_smul_one_add_outLaplacianMatrix w
  rw [Fin.sum_univ_two, hsum0_w, hsum1, add_comm (w 1) (w 0)] at hcoeff
  exact ⟨h1, (G.arborescencePoly_ne_zero_iff R 0).mpr ⟨{1}, h1⟩, hsum0_mv,
    (G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w 0).trans hsum0_w,
    fun v ↦ (G.adjugate_outLaplacianMatrix w v 0).trans hsum0_w,
    fun v ↦ (G.adjugate_outLaplacianMatrix w v 1).trans hsum1,
    hcoeff⟩

/-- Negative witness on `Fin 2`: the edgeless directed multigraph has no in-arborescences and
vanishing arborescence polynomial. -/
theorem witness_edgeless_no_arborescence (R : Type*) [CommRing R] (r : Fin 2) :
    let G : DirectedMultigraph (Fin 2) Empty := ⟨Empty.elim, Empty.elim⟩
    (¬ ∃ T : Finset Empty, G.IsInArborescence r T) ∧
    G.arborescencePoly R r = 0 := by
  intro G
  have hno : ¬ ∃ T : Finset Empty, G.IsInArborescence r T := by
    rintro ⟨T, hT⟩
    obtain ⟨e, -, -⟩ := hT.2.1 (1 - r) (by fin_cases r <;> decide)
    exact e.elim
  refine ⟨hno, ?_⟩
  classical
  rw [arborescencePoly_def, arborescenceWeightSum_def]
  exact Finset.sum_eq_zero fun T hT ↦ absurd ⟨T, (Finset.mem_filter.mp hT).2⟩ hno

/-- Loop and parallel-edge witness on `Fin 2`: parallel edges `0, 1 : 1 → 0` sum while loop
`2 : 1 → 1` contributes nothing and cancels from the outgoing Laplacian. -/
theorem witness_loop_parallel_arborescence (R : Type*) [CommRing R] (w : Fin 3 → R) (c : R) :
    let G : DirectedMultigraph (Fin 2) (Fin 3) := ⟨![1, 1, 1], ![0, 0, 1]⟩
    G.IsLoop 2 ∧
    G.IsInArborescence 0 {0} ∧
    G.IsInArborescence 0 {1} ∧
    ¬ G.IsInArborescence 0 {2} ∧
    G.arborescencePoly R 0 = MvPolynomial.X 0 + MvPolynomial.X 1 ∧
    ((G.outLaplacianMatrix w).submatrix (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)).det = w 0 + w 1 ∧
    G.outLaplacianMatrix (Function.update w 2 c) = G.outLaplacianMatrix w := by
  intro G
  have mk_arb : ∀ e : Fin 3, G.src e = 1 → G.tgt e = 0 → G.IsInArborescence 0 {e} :=
    fun e hs ht ↦ ⟨fun e' he' ↦ by rw [Finset.mem_singleton.mp he', hs]; decide, fun v hv ↦ by
      have hv1 : v = 1 := by fin_cases v <;> simp_all
      subst hv1
      exact ⟨e, ⟨Finset.mem_singleton_self e, hs⟩, fun e' ⟨he', _⟩ ↦ Finset.mem_singleton.mp he'⟩,
      fun v ↦ by
        fin_cases v
        · exact ReachesIn.refl G {e} 0
        · have hre := ReachesIn.single (G := G) (Finset.mem_singleton_self e)
          rw [hs, ht] at hre; exact hre⟩
  have h0 : G.IsInArborescence 0 {0} := mk_arb 0 rfl rfl
  have h1 : G.IsInArborescence 0 {1} := mk_arb 1 rfl rfl
  have hn2 : ¬ G.IsInArborescence 0 {2} := fun hT ↦ by
    have hfix : ∀ x, G.ReachesIn {2} 1 x → x = 1 := fun x hx ↦ by
      induction hx with
      | refl => rfl
      | @tail _ _ _ hbc _ =>
        rcases hbc with ⟨e, he, _, ht⟩; rw [Finset.mem_singleton.mp he] at ht; exact ht.symm
    exact absurd (hfix 0 (hT.2.2 1)) (by decide)
  have hsum : ∀ {S : Type _} [CommRing S] (u : Fin 3 → S),
      G.arborescenceWeightSum u 0 = u 0 + u 1 := fun {S} _ u ↦ by
    classical
    rw [arborescenceWeightSum_def]
    have hfilt : @Finset.filter _ (G.IsInArborescence 0) (Classical.decPred _) Finset.univ =
        ({({0} : Finset (Fin 3)), {1}} : Finset (Finset (Fin 3))) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hT ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact h0; exact h1]⟩
      have hcard : T.card = 1 := by have := hT.card_eq_card_sub_one; simp at this; omega
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      fin_cases e <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hT hn2]
    rw [hfilt, Finset.sum_pair (by decide)]
    simp
  have hloop : G.IsLoop 2 := by rw [isLoop_iff]; decide
  have hsum_w : G.arborescenceWeightSum w 0 = w 0 + w 1 := hsum w
  have hsum_mv : G.arborescencePoly R 0 = MvPolynomial.X 0 + MvPolynomial.X 1 :=
    hsum (MvPolynomial.X (R := R))
  exact ⟨hloop, h0, h1, hn2, hsum_mv,
    (G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w 0).trans hsum_w,
    G.outLaplacianMatrix_update_loop w hloop c⟩

end Witnesses

end DirectedMultigraph
