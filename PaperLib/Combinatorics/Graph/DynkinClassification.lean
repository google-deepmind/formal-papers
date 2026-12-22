/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.PositiveSemidefinite
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.SimpleGraph

import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Recognition

/-!
# Dynkin and Affine Dynkin Classification of Finite Loopless Multigraphs

Classification of finite connected loopless multigraphs whose Cartan matrix `2I - A` is positive
definite or singular positive semidefinite, directly on a symmetric, zero-diagonal, nonnegative
integer matrix `A : Matrix V V ℤ`, reusing `TauCeti`'s finite-type classification
(`SimpleGraph.posDef_graphCartanMatrix_iff`), affine recognition theorem
(`SimpleGraph.Connected.posSemidef_and_det_eq_zero_iff_existsUnique_affineDynkinType_iso`), and
`AffineDynkinType`.

## Main declarations

* Support & Cartan matrix: `Matrix.adjSupportGraph`, `Matrix.cartanOfAdj`.
* Determinant tests (using positivity transfer from
  `PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup`):
  `Matrix.PosSemidef.posDef_iff_det_ne_zero_int`,
  `Matrix.PosSemidef.not_posDef_iff_det_eq_zero_int`.
* Edge-multiplicity bounds & rigidity: `Matrix.le_one_of_posDef_cartanOfAdj`,
  `Matrix.eq_adjMatrix_supportGraph_of_posDef_cartanOfAdj`,
  `Matrix.le_two_of_posSemidef_cartanOfAdj`, `Matrix.exists_equiv_affineAOne_of_eq_two`,
  `SimpleGraph.exists_iso_of_copy_of_posSemidef`, `SimpleGraph.posDef_submatrix_of_posSemidef`,
  `SimpleGraph.exists_iso_of_copy_affineDynkinType`.
* Classification: `SimpleGraph.posDef_graphCartanMatrix_int_iff`, `Matrix.posDef_cartanOfAdj_iff`,
  `Matrix.posDef_map_cartanOfAdj_real_iff`, `Matrix.posSemidef_and_not_posDef_cartanOfAdj_iff`,
  `Matrix.posSemidef_real_and_not_posDef_cartanOfAdj_iff`,
  `Matrix.posSemidef_and_det_eq_zero_cartanOfAdj_iff`, `Matrix.posSemidef_cartanOfAdj_iff`.
* Exact determinants: `TauCeti.DynkinType.det_cartanMatrix_pos_of_isSimplyLaced`,
  `TauCeti.AffineDynkinType.det_cartanMatrix`.
* Witnesses: `Matrix.dynkinAOneAdj`, `Matrix.dynkinATwoAdj`, `Matrix.bananaAdj`,
  `Matrix.affineD4Adj`, `Matrix.completeFourAdj`.
-/

public section

open Finset Matrix SimpleGraph TauCeti

private lemma eq_submatrix_of_submatrix_symm {V W α : Type*} {M : Matrix V V α}
    {N : Matrix W W α} (e : V ≃ W) (he : M.submatrix e.symm e.symm = N) :
    M = N.submatrix e e := by
  ext u v; simpa using congrFun (congrFun he (e u)) (e v)

private lemma not_posDef_realCartanMatrix {t : AffineDynkinType} (ht : t.Valid) :
    ¬ t.realCartanMatrix.PosDef := fun hpd ↦ by
  have hxne : (fun i : Fin t.nodes ↦ (t.marks i : ℝ)) ≠ 0 := fun h0 ↦
    (AffineDynkinType.cast_marks_pos ⟨0, t.nodes_pos⟩).ne' (congrFun h0 ⟨0, t.nodes_pos⟩)
  have hpos := hpd.dotProduct_mulVec_pos hxne
  rw [star_trivial, AffineDynkinType.realCartanMatrix_mulVec_cast_marks_eq_zero ht,
    dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ## Section 1: Support graph and Cartan matrix of a multigraph adjacency matrix -/
namespace Matrix
section SupportAndCartan
variable {V : Type*}

/-- Support simple graph of `A : Matrix V V ℤ`, joining distinct `u, v` iff
`0 < A u v ∨ 0 < A v u`. -/
def adjSupportGraph (A : Matrix V V ℤ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v ↦ u ≠ v ∧ 0 < A u v

theorem supportGraph_def (A : Matrix V V ℤ) :
    A.adjSupportGraph = SimpleGraph.fromRel fun u v ↦ u ≠ v ∧ 0 < A u v := (rfl)

@[simp, grind =] theorem supportGraph_adj (A : Matrix V V ℤ) {u v : V} :
    A.adjSupportGraph.Adj u v ↔ u ≠ v ∧ (0 < A u v ∨ 0 < A v u) := by
  rw [adjSupportGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨h, c⟩ ↦ ⟨h, by tauto⟩,
    fun ⟨h, c⟩ ↦ ⟨h, by rcases c with c | c <;> simp_all [h.symm]⟩⟩

instance instDecidableRelSupportGraphAdj [DecidableEq V] (A : Matrix V V ℤ) :
    DecidableRel A.adjSupportGraph.Adj := fun _ _ ↦ decidable_of_iff _ (supportGraph_adj A).symm

/-- For a symmetric integer matrix, adjacency in `A.adjSupportGraph` is `u ≠ v ∧ 0 < A u v`. -/
theorem supportGraph_adj_of_isSymm {A : Matrix V V ℤ} (hSymm : A.IsSymm) {u v : V} :
    A.adjSupportGraph.Adj u v ↔ u ≠ v ∧ 0 < A u v := by
  rw [supportGraph_adj, hSymm.apply u v, or_self]

@[simp] theorem supportGraph_adjMatrix_eq_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).adjSupportGraph = G := by
  ext u v; rw [supportGraph_adj_of_isSymm (isSymm_adjMatrix G)]; simp only [adjMatrix_apply]
  split_ifs with h
  · simp [h, h.ne]
  · simp [h]

/-- Generalized Cartan matrix `2I - A` associated to an integer adjacency matrix `A`. -/
def cartanOfAdj [DecidableEq V] (A : Matrix V V ℤ) : Matrix V V ℤ :=
  Matrix.diagonal (fun _ ↦ (2 : ℤ)) - A

theorem cartanOfAdj_def [DecidableEq V] (A : Matrix V V ℤ) :
    A.cartanOfAdj = Matrix.diagonal (fun _ ↦ (2 : ℤ)) - A := (rfl)

theorem cartanOfAdj_eq_two_smul_one_sub [DecidableEq V] (A : Matrix V V ℤ) :
    A.cartanOfAdj = (2 : ℤ) • (1 : Matrix V V ℤ) - A := by
  rw [cartanOfAdj_def, Matrix.smul_one_eq_diagonal]

@[simp, grind =] theorem cartanOfAdj_apply [DecidableEq V] (A : Matrix V V ℤ) (u v : V) :
    A.cartanOfAdj u v = (if u = v then (2 : ℤ) else 0) - A u v := by
  simp [cartanOfAdj_def, Matrix.diagonal_apply]

/-- Diagonal entries of `A.cartanOfAdj` equal `2` when `A` has zero diagonal. -/
theorem cartanOfAdj_apply_same [DecidableEq V] {A : Matrix V V ℤ} (hDiag : ∀ v, A v v = 0)
    (v : V) : A.cartanOfAdj v v = 2 := by simp [hDiag v]

/-- Off-diagonal entries of `A.cartanOfAdj` are the negations of entries of `A`. -/
theorem cartanOfAdj_apply_of_ne [DecidableEq V] (A : Matrix V V ℤ) {u v : V} (h : u ≠ v) :
    A.cartanOfAdj u v = -A u v := by simp [h]

/-- `A.cartanOfAdj` is symmetric whenever `A` is symmetric. -/
theorem isSymm_cartanOfAdj [DecidableEq V] {A : Matrix V V ℤ} (hSymm : A.IsSymm) :
    A.cartanOfAdj.IsSymm := (Matrix.isSymm_diagonal _).sub hSymm

@[simp] theorem cartanOfAdj_adjMatrix_eq_graphCartanMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.adjMatrix ℤ).cartanOfAdj = G.graphCartanMatrix ℤ := by
  rw [cartanOfAdj_eq_two_smul_one_sub, graphCartanMatrix_eq_two_smul_one_sub_adjMatrix]

/-- If `A` is symmetric, zero-diagonal, nonneg, and `≤ 1`, `A = A.adjSupportGraph.adjMatrix ℤ`. -/
theorem eq_adjMatrix_supportGraph_of_le_one [DecidableEq V] {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hle : ∀ u v, A u v ≤ 1) :
    A = A.adjSupportGraph.adjMatrix ℤ := by
  ext u v; simp only [adjMatrix_apply]
  rcases eq_or_ne u v with rfl | hne
  · simp [hDiag u]
  · have := hNonneg u v; have := hle u v
    split_ifs with h <;> rw [supportGraph_adj_of_isSymm hSymm] at h
    · omega
    · by_contra hc; exact h ⟨hne, by omega⟩

/-- Under `eq_adjMatrix_supportGraph_of_le_one`, `A.cartanOfAdj` equals `graphCartanMatrix ℤ`. -/
theorem cartanOfAdj_eq_graphCartanMatrix_of_le_one [DecidableEq V] {A : Matrix V V ℤ}
    (hSymm : A.IsSymm) (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v)
    (hle : ∀ u v, A u v ≤ 1) : A.cartanOfAdj = A.adjSupportGraph.graphCartanMatrix ℤ := by
  conv_lhs => rw [eq_adjMatrix_supportGraph_of_le_one hSymm hDiag hNonneg hle]
  exact cartanOfAdj_adjMatrix_eq_graphCartanMatrix A.adjSupportGraph
end SupportAndCartan

/-! ## Section 2: Positivity determinant criteria via `CofactorCriticalGroup` transfer -/
section PosTransfer
variable {n : Type*}

/-- A positive semidefinite integer matrix is positive definite iff its determinant is nonzero. -/
theorem PosSemidef.posDef_iff_det_ne_zero_int [Fintype n] [DecidableEq n] {M : Matrix n n ℤ}
    (hM : M.PosSemidef) : M.PosDef ↔ M.det ≠ 0 := by
  have hR : (M.map (Int.cast : ℤ → ℝ)).PosSemidef := posSemidef_map_intCast_real_iff.mp hM
  have hdet : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det M).symm
  rw [posDef_map_intCast_field_iff (K := ℝ), hR.posDef_iff_det_ne_zero, hdet, ne_eq,
    Int.cast_eq_zero]

/-- A positive semidefinite integer matrix fails to be positive definite iff `det = 0`. -/
theorem PosSemidef.not_posDef_iff_det_eq_zero_int [Fintype n] [DecidableEq n] {M : Matrix n n ℤ}
    (hM : M.PosSemidef) : ¬ M.PosDef ↔ M.det = 0 := by
  rw [hM.posDef_iff_det_ne_zero_int, not_not]
end PosTransfer

/-! ## Section 3: Multigraph edge-multiplicity bounds and the banana graph `C₂` -/
section MultiplicityBounds
variable {V : Type*} [DecidableEq V]
private lemma quad_submatrix_pair {A : Matrix V V ℤ} (hSymm : A.IsSymm) (hDiag : ∀ v, A v v = 0)
    {u v : V} (huv : u ≠ v) :
    star (![(1 : ℤ), 1]) ⬝ᵥ (A.cartanOfAdj.submatrix ![u, v] ![u, v]) *ᵥ ![(1 : ℤ), 1] =
      4 - 2 * A u v := by
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, cartanOfAdj_apply_same hDiag,
    cartanOfAdj_apply_of_ne A huv, cartanOfAdj_apply_of_ne A huv.symm, hSymm.apply u v]; ring

/-- If `2I - A` is positive definite for a symmetric loopless multigraph `A`, then `A u v ≤ 1`. -/
theorem le_one_of_posDef_cartanOfAdj {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hpd : A.cartanOfAdj.PosDef) (u v : V) : A u v ≤ 1 := by
  rcases eq_or_ne u v with rfl | huv
  · rw [hDiag u]; omega
  · have hf : Function.Injective (![u, v] : Fin 2 → V) := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [huv.symm]
    have hpos := (hpd.submatrix hf).dotProduct_mulVec_pos (x := ![(1 : ℤ), 1]) (by decide)
    rw [quad_submatrix_pair hSymm hDiag huv] at hpos; omega

/-- A symmetric loopless nonneg matrix with PD `2I - A` equals `A.adjSupportGraph.adjMatrix ℤ`. -/
theorem eq_adjMatrix_supportGraph_of_posDef_cartanOfAdj {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hpd : A.cartanOfAdj.PosDef) :
    A = A.adjSupportGraph.adjMatrix ℤ :=
  eq_adjMatrix_supportGraph_of_le_one hSymm hDiag hNonneg
    (le_one_of_posDef_cartanOfAdj hSymm hDiag hpd)

/-- If `2I - A` is PSD for a symmetric loopless multigraph `A`, then `A u v ≤ 2`. -/
theorem le_two_of_posSemidef_cartanOfAdj {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hpsd : A.cartanOfAdj.PosSemidef) (u v : V) : A u v ≤ 2 := by
  rcases eq_or_ne u v with rfl | huv
  · rw [hDiag u]; omega
  · have hnn := (hpsd.submatrix (![u, v] : Fin 2 → V)).dotProduct_mulVec_nonneg ![(1 : ℤ), 1]
    rw [quad_submatrix_pair hSymm hDiag huv] at hnn; omega

/-- **Double-edge rigidity (banana graph `C₂` / affine `Ã₁`).** A connected symmetric loopless
nonnegative PSD matrix with an entry `2` has `card V = 2` and relabels to affine `Ã₁`. -/
theorem exists_equiv_affineAOne_of_eq_two [Fintype V] {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected)
    (hpsd : A.cartanOfAdj.PosSemidef) (h2 : ∃ u v, A u v = 2) :
    Fintype.card V = 2 ∧ ∃ e : V ≃ Fin 2,
      A.cartanOfAdj.submatrix e.symm e.symm = (AffineDynkinType.A 1).cartanMatrix := by
  obtain ⟨u, v, huv2⟩ := h2
  have huv : u ≠ v := fun h ↦ by subst h; rw [hDiag u] at huv2; omega
  have hvu2 : A v u = 2 := (hSymm.apply u v).trans huv2
  set x : V → ℝ := fun w ↦ (if w = u then 1 else 0) + (if w = v then 1 else 0)
  have hmulVec (w : V) : ((A.cartanOfAdj.map (Int.cast : ℤ → ℝ)) *ᵥ x) w =
      (A.cartanOfAdj w u : ℝ) + (A.cartanOfAdj w v : ℝ) := by
    simp only [mulVec, dotProduct, map_apply, x, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hquad : star x ⬝ᵥ (A.cartanOfAdj.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 := by
    rw [star_trivial, dotProduct]; simp_rw [hmulVec]
    simp only [x, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, cartanOfAdj_apply_same hDiag,
      cartanOfAdj_apply_of_ne A huv, cartanOfAdj_apply_of_ne A huv.symm, huv2, hvu2]; norm_num
  have hnull := (posSemidef_map_intCast_real_iff.mp hpsd).dotProduct_mulVec_zero_iff.mp hquad
  have hno_ext (w : V) (hwu : w ≠ u) (hwv : w ≠ v) : A w u = 0 ∧ A w v = 0 := by
    have hw := congrFun hnull w
    rw [hmulVec, Pi.zero_apply, cartanOfAdj_apply_of_ne A hwu, cartanOfAdj_apply_of_ne A hwv] at hw
    have : -(A w u) + -(A w v) = 0 := by exact_mod_cast hw
    have := hNonneg w u; have := hNonneg w v; omega
  have hwalk {a b : V} (p : A.adjSupportGraph.Walk a b) (ha : a = u ∨ a = v) : b = u ∨ b = v := by
    induction p with
    | nil => exact ha
    | @cons a c _ hab _ ih =>
      apply ih; by_contra hne; push Not at hne
      have := hno_ext c hne.1 hne.2; rw [supportGraph_adj_of_isSymm hSymm] at hab
      have := hSymm.apply a c; rcases ha with rfl | rfl <;> omega
  have hall (w : V) : w = u ∨ w = v := hwalk (hConn.preconnected u w).some (Or.inl rfl)
  let e : V ≃ Fin 2 :=
    { toFun := fun w ↦ if w = u then 0 else 1, invFun := fun i ↦ if i = 0 then u else v
      left_inv := fun w ↦ by rcases hall w with rfl | rfl <;> simp [huv.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [huv.symm] }
  refine ⟨by rw [Fintype.card_congr e, Fintype.card_fin], e, Matrix.ext fun i j ↦ ?_⟩
  rw [submatrix_apply, AffineDynkinType.cartanMatrix_A_one_apply i j]
  fin_cases i <;> fin_cases j <;> simp [e, cartanOfAdj_apply, huv, huv.symm, hDiag, huv2, hvu2]
end MultiplicityBounds
end Matrix

/-! ## Section 4: Subgraph rigidity and positive definite classification -/

namespace SimpleGraph

private theorem submatrix_graphCartanMatrix_of_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
    (φ : G ≃g H) : (G.graphCartanMatrix ℤ).submatrix φ.toEquiv.symm φ.toEquiv.symm =
      H.graphCartanMatrix ℤ := by
  ext i j; rw [submatrix_apply, graphCartanMatrix_apply, graphCartanMatrix_apply]
  have hadj : G.Adj (φ.symm i) (φ.symm j) ↔ H.Adj i j := by
    simpa using φ.symm.map_rel_iff (a := i) (b := j)
  change (if φ.symm i = φ.symm j then (2 : ℤ)
    else if G.Adj (φ.symm i) (φ.symm j) then -1 else 0) = _
  simp only [φ.symm.injective.eq_iff, hadj]

section Rigidity

/-- **Subgraph rigidity under positive semidefiniteness.** If a finite connected simple graph `G`
has PSD `2I - A_G`, and `f : H.Copy G` carries a nonzero nonnegative `x` with
`xᵀ (2I - A_H) x ≤ 0`, then `f` is bijective and reflects adjacency (hence `H ≃g G`). -/
theorem exists_iso_of_copy_of_posSemidef {V W : Type*} [Finite V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hConn : G.Connected)
    (hpsd : (G.graphCartanMatrix ℝ).PosSemidef) (f : H.Copy G) {x : W → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hxne : x ≠ 0)
    (hquad : x ⬝ᵥ H.graphCartanMatrix ℝ *ᵥ x ≤ 0) :
    Function.Bijective f ∧ ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let fFn : W → V := f; let y : V → ℝ := Function.extend fFn x (0 : V → ℝ)
  have hy_apply (w : W) : y (fFn w) = x w := f.injective.extend_apply x (0 : V → ℝ) w
  have hy_out {v : V} (hv : v ∉ Set.range fFn) : y v = 0 :=
    Function.extend_apply' x (0 : V → ℝ) v hv
  have hy0 : 0 ≤ y := fun v ↦ (em (v ∈ Set.range fFn)).elim
    (fun ⟨w, hw⟩ ↦ hw ▸ by simpa [hy_apply] using hx0 w) (fun hv ↦ by simp [hy_out hv])
  have hyne : y ≠ 0 := fun h0 ↦
    hxne (funext fun w ↦ by simpa [hy_apply] using congrFun h0 (fFn w))
  have hsum_range (g : V → ℝ) (hg : ∀ v, v ∉ Set.range fFn → g v = 0) :
      ∑ v : V, g v = ∑ w : W, g (fFn w) :=
    ((Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦
      hg v fun ⟨w, hw⟩ ↦ hv (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩)).symm).trans
      (Finset.sum_image fun _ _ _ _ h ↦ f.injective h)
  let diff (i j : W) : ℝ := H.graphCartanMatrix ℝ i j - G.graphCartanMatrix ℝ (fFn i) (fFn j)
  have hdn (i j : W) : 0 ≤ x i * diff i j * x j := by
    have hle : G.graphCartanMatrix ℝ (fFn i) (fFn j) ≤ H.graphCartanMatrix ℝ i j := by
      rcases eq_or_ne i j with rfl | hij
      · simp [graphCartanMatrix_apply]
      · have hfne : fFn i ≠ fFn j := f.injective.ne hij
        simp only [graphCartanMatrix_apply, hij, hfne, ↓reduceIte]
        by_cases hH : H.Adj i j
        · have hG : G.Adj (fFn i) (fFn j) := f.toHom.map_adj hH; simp [hH, hG]
        · split_ifs <;> norm_num
    have := sub_nonneg.mpr hle; have := hx0 i; have := hx0 j; positivity
  set S := ∑ i : W, ∑ j : W, x i * diff i j * x j
  have hS_eq : S = x ⬝ᵥ H.graphCartanMatrix ℝ *ᵥ x -
      y ⬝ᵥ G.graphCartanMatrix ℝ *ᵥ y := by
    have hqy : y ⬝ᵥ G.graphCartanMatrix ℝ *ᵥ y =
        ∑ i : W, ∑ j : W, x i * G.graphCartanMatrix ℝ (fFn i) (fFn j) * x j := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [hsum_range _ fun u hu ↦ Finset.sum_eq_zero fun _ _ ↦ by rw [hy_out hu, zero_mul]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_range _ fun v hv ↦ by rw [hy_out hv, mul_zero, mul_zero]]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_apply, hy_apply]; ring
    rw [hqy]; simp only [S, diff, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hy_nn : 0 ≤ y ⬝ᵥ G.graphCartanMatrix ℝ *ᵥ y := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hdn i j
  have hS_zero : S = 0 := by linarith
  have hnull : G.graphCartanMatrix ℝ *ᵥ y = 0 := hpsd.dotProduct_mulVec_zero_iff.mp
    (by simpa [star_trivial] using (by linarith : y ⬝ᵥ G.graphCartanMatrix ℝ *ᵥ y = 0))
  have hy_pos (v : V) : 0 < y v :=
    hConn.preconnected.pos_of_graphCartanMatrix_mulVec_nonneg hy0 (by rw [hnull]) hyne v
  refine ⟨⟨f.injective, fun v ↦ by
      by_contra hnv; have := hy_pos v; rw [hy_out hnv] at this; linarith⟩,
    fun i j ↦ ⟨fun hadj ↦ ?_, fun h ↦ f.toHom.map_adj h⟩⟩
  by_contra hnot
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ hdn a b).mp hS_zero i (Finset.mem_univ i)
  have hterm : x i * diff i j * x j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hdn i b).mp hrow j (Finset.mem_univ j)
  have hne : i ≠ j := fun h ↦ by subst h; exact G.loopless.irrefl _ hadj
  have hfne : fFn i ≠ fFn j := f.injective.ne hne
  have hdiff_one : diff i j = 1 := by
    simp only [diff, graphCartanMatrix_apply, hne, hfne, ↓reduceIte, hnot,
      show G.Adj (fFn i) (fFn j) from hadj]; norm_num
  rw [hdiff_one, mul_one] at hterm
  have := hy_apply i ▸ hy_pos (fFn i); have := hy_apply j ▸ hy_pos (fFn j); nlinarith

/-- **Every proper principal submatrix of a connected PSD graph Cartan matrix is positive
definite.** -/
theorem posDef_submatrix_of_posSemidef {V W : Type*} [Finite V] [DecidableEq V] [Finite W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hpsd : (G.graphCartanMatrix ℝ).PosSemidef) {f : W → V} (hf : Function.Injective f)
    (hnsurj : ¬ Function.Surjective f) : ((G.graphCartanMatrix ℝ).submatrix f f).PosDef := by
  classical
  have : Fintype W := Fintype.ofFinite W
  by_contra hnpd
  let H : SimpleGraph W := G.comap f
  have hsub : (G.graphCartanMatrix ℝ).submatrix f f = H.graphCartanMatrix ℝ := by
    ext i j; simp [graphCartanMatrix_apply, H, hf.eq_iff]
  obtain ⟨δ, hδ0, hδne, hδle⟩ := exists_nonneg_two_mul_le_sum_of_not_posDef (hsub ▸ hnpd)
  have hquad : δ ⬝ᵥ H.graphCartanMatrix ℝ *ᵥ δ ≤ 0 := Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hδ0 i)
      (by rw [graphCartanMatrix_mulVec_apply]; linarith [hδle i])
  exact hnsurj (exists_iso_of_copy_of_posSemidef hConn hpsd ⟨⟨f, fun h ↦ h⟩, hf⟩
    hδ0 hδne hquad).1.2

/-- If a finite connected PSD simple graph `G` contains a copy of `t.graph` for a valid graphical
affine Dynkin type `t`, then `G ≃g t.graph`. -/
theorem exists_iso_of_copy_affineDynkinType {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hpsd : (G.graphCartanMatrix ℝ).PosSemidef) {t : AffineDynkinType} (ht : t.Valid)
    (hg : t.IsGraphical) (hcopy : t.graph ⊑ G) : Nonempty (G ≃g t.graph) := by
  obtain ⟨f⟩ := hcopy
  let x : Fin t.nodes → ℝ := fun i ↦ (t.marks i : ℝ)
  have hxne : x ≠ 0 := fun h0 ↦
    (AffineDynkinType.cast_marks_pos ⟨0, t.nodes_pos⟩).ne' (congrFun h0 ⟨0, t.nodes_pos⟩)
  have hquad : x ⬝ᵥ t.graph.graphCartanMatrix ℝ *ᵥ x ≤ 0 := by
    rw [← AffineDynkinType.realCartanMatrix_eq_graphCartanMatrix hg,
      AffineDynkinType.realCartanMatrix_mulVec_cast_marks_eq_zero ht, dotProduct_zero]
  have h := exists_iso_of_copy_of_posSemidef hConn hpsd f
    (fun i ↦ (AffineDynkinType.cast_marks_pos i).le) hxne hquad
  exact ⟨RelIso.symm { toEquiv := Equiv.ofBijective f h.1, map_rel_iff' := h.2 _ _ }⟩
end Rigidity

/-- For a connected finite simple graph `G`, `G.graphCartanMatrix ℤ` is positive definite iff `G`
is isomorphic to the diagram of a valid simply-laced Dynkin type. -/
theorem posDef_graphCartanMatrix_int_iff {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.graphCartanMatrix ℤ).PosDef ↔
      ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
        Nonempty (G ≃g diagramGraph t.cartanMatrix) := by
  have hmap : (G.graphCartanMatrix ℤ).map (Int.cast : ℤ → ℚ) = G.graphCartanMatrix ℚ :=
    graphCartanMatrix_map G (Int.castRingHom ℚ)
  rw [← TauCeti.Matrix.posDef_map_intCast_iff, hmap]; exact posDef_graphCartanMatrix_iff hG
end SimpleGraph

namespace Matrix
section PosDefClassification
variable {V : Type*} [Finite V] [DecidableEq V]

/-- **Positive definite classification of connected finite loopless multigraphs (`A₁` included).**
For a symmetric, zero-diagonal, entrywise nonnegative integer matrix `A` with connected support
graph, `2I - A` is positive definite iff it relabels to the Cartan matrix of a valid simply-laced
Dynkin type (`A_n` for `n ≥ 1`, `D_n` for `n ≥ 4`, `E_6`, `E_7`, `E_8`). -/
theorem posDef_cartanOfAdj_iff {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) :
    A.cartanOfAdj.PosDef ↔
      ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
        ∃ e : V ≃ Fin t.rank, A.cartanOfAdj.submatrix e.symm e.symm = t.cartanMatrix := by
  constructor
  · intro hpd
    have hEq : A.cartanOfAdj = A.adjSupportGraph.graphCartanMatrix ℤ :=
      cartanOfAdj_eq_graphCartanMatrix_of_le_one hSymm hDiag hNonneg
        (le_one_of_posDef_cartanOfAdj hSymm hDiag hpd)
    obtain ⟨t, ht, hsl, ⟨φ⟩⟩ := (posDef_graphCartanMatrix_int_iff hConn).mp (hEq ▸ hpd)
    exact ⟨t, ht, hsl, φ.toEquiv, by rw [hEq, SimpleGraph.submatrix_graphCartanMatrix_of_iso φ,
      graphCartanMatrix_diagramGraph_cartanMatrix
        ((DynkinType.isSimplyLaced_cartanMatrix_iff_of_valid ht).mpr hsl)]⟩
  · rintro ⟨t, -, hsl, e, he⟩
    exact eq_submatrix_of_submatrix_symm e he ▸
      (TauCeti.Matrix.posDef_map_intCast_iff.mp hsl.posDef_map_intCast_cartanMatrix).submatrix
        e.injective

/-- Real-valued formulation of `Matrix.posDef_cartanOfAdj_iff`. -/
theorem posDef_map_cartanOfAdj_real_iff {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) :
    (A.cartanOfAdj.map (Int.cast : ℤ → ℝ)).PosDef ↔
      ∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
        ∃ e : V ≃ Fin t.rank, A.cartanOfAdj.submatrix e.symm e.symm = t.cartanMatrix := by
  rw [← posDef_map_intCast_field_iff (K := ℝ), posDef_cartanOfAdj_iff hSymm hDiag hNonneg hConn]
end PosDefClassification
end Matrix

/-! ## Section 5: Singular positive semidefinite (affine Dynkin) classification -/

namespace Matrix
section AffineClassification
variable {V : Type*} [Finite V] [DecidableEq V]

/-- **Singular positive semidefinite classification of connected finite loopless multigraphs
(`ℤ`-level).** For a symmetric, zero-diagonal, nonnegative integer matrix `A` with connected
support graph, `2I - A` is PSD and not PD iff it relabels to a valid affine simply-laced Dynkin
Cartan matrix (`Ã_n` for `n ≥ 1`, `D̃_n` for `n ≥ 4`, `Ẽ_6`, `Ẽ_7`, `Ẽ_8`). -/
theorem posSemidef_and_not_posDef_cartanOfAdj_iff {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) :
    (A.cartanOfAdj.PosSemidef ∧ ¬ A.cartanOfAdj.PosDef) ↔
      ∃ t : AffineDynkinType, t.Valid ∧
        ∃ e : V ≃ Fin t.nodes, A.cartanOfAdj.submatrix e.symm e.symm = t.cartanMatrix := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨hpsd, hnpd⟩
    by_cases h2 : ∃ u v, A u v = 2
    · obtain ⟨-, e, he⟩ := exists_equiv_affineAOne_of_eq_two hSymm hDiag hNonneg hConn hpsd h2
      exact ⟨.A 1, by simp, e, he⟩
    push Not at h2
    have hle1 (u v : V) : A u v ≤ 1 := by
      have := le_two_of_posSemidef_cartanOfAdj hSymm hDiag hpsd u v; have := h2 u v; omega
    have hEq := cartanOfAdj_eq_graphCartanMatrix_of_le_one hSymm hDiag hNonneg hle1
    have hpsdR : (A.adjSupportGraph.graphCartanMatrix ℝ).PosSemidef := by
      rw [← graphCartanMatrix_map A.adjSupportGraph (Int.castRingHom ℝ), ← hEq]
      exact posSemidef_map_intCast_real_iff.mp hpsd
    have hdetR : (A.adjSupportGraph.graphCartanMatrix ℝ).det = 0 := by
      have hdet : (A.cartanOfAdj.map (Int.cast : ℤ → ℝ)).det = (A.cartanOfAdj.det : ℝ) :=
        ((Int.castRingHom ℝ).map_det A.cartanOfAdj).symm
      rw [← graphCartanMatrix_map A.adjSupportGraph (Int.castRingHom ℝ), ← hEq]
      change (A.cartanOfAdj.map (Int.cast : ℤ → ℝ)).det = 0
      rw [hdet, hpsd.not_posDef_iff_det_eq_zero_int.mp hnpd, Int.cast_zero]
    obtain ⟨t, ⟨ht, hg, ⟨φ⟩⟩, -⟩ :=
      (hConn.posSemidef_and_det_eq_zero_iff_existsUnique_affineDynkinType_iso ℝ).mp ⟨hpsdR, hdetR⟩
    exact ⟨t, ht, φ.toEquiv, by rw [hEq, AffineDynkinType.cartanMatrix_eq_graphCartanMatrix hg,
      SimpleGraph.submatrix_graphCartanMatrix_of_iso φ]⟩
  · rintro ⟨t, ht, e, he⟩
    have hpsdT : t.cartanMatrix.PosSemidef := by
      rw [posSemidef_map_intCast_real_iff, ← AffineDynkinType.realCartanMatrix_eq_map]
      exact AffineDynkinType.posSemidef_realCartanMatrix ht
    refine ⟨eq_submatrix_of_submatrix_symm e he ▸ hpsdT.submatrix e, fun hpd ↦
      not_posDef_realCartanMatrix ht ?_⟩
    rw [AffineDynkinType.realCartanMatrix_eq_map]
    exact (posDef_map_intCast_field_iff (K := ℝ)).mp (he ▸ hpd.submatrix e.symm.injective)

/-- Real-valued formulation of `Matrix.posSemidef_and_not_posDef_cartanOfAdj_iff`. -/
theorem posSemidef_real_and_not_posDef_cartanOfAdj_iff {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) :
    ((A.cartanOfAdj.map (Int.cast : ℤ → ℝ)).PosSemidef ∧ ¬ A.cartanOfAdj.PosDef) ↔
      ∃ t : AffineDynkinType, t.Valid ∧
        ∃ e : V ≃ Fin t.nodes, A.cartanOfAdj.submatrix e.symm e.symm = t.cartanMatrix := by
  rw [← posSemidef_map_intCast_real_iff,
    posSemidef_and_not_posDef_cartanOfAdj_iff hSymm hDiag hNonneg hConn]

omit [Finite V] in
/-- Determinant-zero formulation of `Matrix.posSemidef_and_not_posDef_cartanOfAdj_iff`. -/
theorem posSemidef_and_det_eq_zero_cartanOfAdj_iff [Fintype V] {A : Matrix V V ℤ}
    (hSymm : A.IsSymm) (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v)
    (hConn : A.adjSupportGraph.Connected) :
    (A.cartanOfAdj.PosSemidef ∧ A.cartanOfAdj.det = 0) ↔
      ∃ t : AffineDynkinType, t.Valid ∧
        ∃ e : V ≃ Fin t.nodes, A.cartanOfAdj.submatrix e.symm e.symm = t.cartanMatrix := by
  rw [← posSemidef_and_not_posDef_cartanOfAdj_iff hSymm hDiag hNonneg hConn]
  exact ⟨fun ⟨h, hd⟩ ↦ ⟨h, h.not_posDef_iff_det_eq_zero_int.mpr hd⟩,
    fun ⟨h, hnpd⟩ ↦ ⟨h, h.not_posDef_iff_det_eq_zero_int.mp hnpd⟩⟩

/-- **Combined positive semidefinite dichotomy.** For a connected finite loopless multigraph `A`,
`2I - A` is PSD iff it relabels either to a valid simply-laced finite Dynkin Cartan matrix (`PD`)
or to a valid affine simply-laced Dynkin Cartan matrix. -/
theorem posSemidef_cartanOfAdj_iff {A : Matrix V V ℤ} (hSymm : A.IsSymm)
    (hDiag : ∀ v, A v v = 0) (hNonneg : ∀ u v, 0 ≤ A u v) (hConn : A.adjSupportGraph.Connected) :
    A.cartanOfAdj.PosSemidef ↔
      (∃ t : DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
          ∃ e : V ≃ Fin t.rank, A.cartanOfAdj.submatrix e.symm e.symm = t.cartanMatrix) ∨
        (∃ t : AffineDynkinType, t.Valid ∧
          ∃ e : V ≃ Fin t.nodes, A.cartanOfAdj.submatrix e.symm e.symm = t.cartanMatrix) := by
  rw [← posDef_cartanOfAdj_iff hSymm hDiag hNonneg hConn,
    ← posSemidef_and_not_posDef_cartanOfAdj_iff hSymm hDiag hNonneg hConn]
  exact ⟨fun hpsd ↦ (em A.cartanOfAdj.PosDef).elim Or.inl fun h ↦ Or.inr ⟨hpsd, h⟩,
    fun h ↦ h.elim PosDef.posSemidef And.left⟩
end AffineClassification
end Matrix

/-! ## Section 6: Exact Cartan determinants -/
namespace TauCeti
namespace DynkinType
/-- Every valid simply-laced finite Dynkin type has strictly positive Cartan determinant. -/
theorem det_cartanMatrix_pos_of_isSimplyLaced {t : DynkinType} (ht : t.Valid)
    (hsl : t.IsSimplyLaced) : 0 < t.cartanMatrix.det := by
  cases t with
  | A n =>
    rw [DynkinType.cartanMatrix_A]; change 0 < (CartanMatrix.A n).det
    rw [CartanMatrix.A_det]; positivity
  | D n =>
    rw [DynkinType.cartanMatrix_D]; change 0 < (CartanMatrix.D n).det
    rw [CartanMatrix.D_det (by simp only [valid_D] at ht; omega)]; norm_num
  | E6 =>
    rw [DynkinType.cartanMatrix_E6]; change 0 < (CartanMatrix.E 6).det
    rw [CartanMatrix.E₆_det]; norm_num
  | E7 =>
    rw [DynkinType.cartanMatrix_E7]; change 0 < (CartanMatrix.E 7).det
    rw [CartanMatrix.E₇_det]; norm_num
  | E8 =>
    rw [DynkinType.cartanMatrix_E8]; change 0 < (CartanMatrix.E 8).det
    rw [CartanMatrix.E₈_det]; norm_num
  | B _ | C _ | F4 | G2 => simp at hsl
end DynkinType
namespace AffineDynkinType
/-- Every valid affine simply-laced Dynkin type has Cartan determinant `0`. -/
theorem det_cartanMatrix {t : AffineDynkinType} (ht : t.Valid) : t.cartanMatrix.det = 0 := by
  have hcast : (t.cartanMatrix.det : ℝ) = t.realCartanMatrix.det := by
    rw [realCartanMatrix_eq_map]; exact (Int.castRingHom ℝ).map_det t.cartanMatrix
  suffices h : t.realCartanMatrix.det = 0 by exact_mod_cast hcast.trans h
  by_contra hne
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hne (realCartanMatrix_mulVec_cast_marks_eq_zero ht)
  exact (cast_marks_pos ⟨0, t.nodes_pos⟩).ne' (congrFun hzero ⟨0, t.nodes_pos⟩)
end AffineDynkinType
end TauCeti

/-! ## Section 7: Nontrivial positive and negative witnesses -/
namespace Matrix
section Witnesses
private lemma connected_fin2_of_adj01 {G : SimpleGraph (Fin 2)} (h : G.Adj 0 1) : G.Connected :=
  ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;>
    first | exact ⟨.nil⟩ | exact h.reachable | exact h.symm.reachable⟩

private lemma isSymm_constOffDiag {n : ℕ} (c : ℤ) :
    (Matrix.of fun i j : Fin n ↦ if i = j then (0 : ℤ) else c).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp [eq_comm]

private lemma posDef_cartan_A (n : ℕ) : (DynkinType.A n).cartanMatrix.PosDef := by
  rw [DynkinType.cartanMatrix_A]
  exact TauCeti.Matrix.posDef_map_intCast_iff.mp (posDef_map_intCast_cartanMatrix_A n)

/-- Adjacency matrix of the single-vertex diagram `A₁` (`n = 1`). -/
def dynkinAOneAdj : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 0

theorem dynkinAOneAdj_def : dynkinAOneAdj = Matrix.of fun _ _ ↦ (0 : ℤ) := (rfl)

@[simp, grind =] theorem dynkinAOneAdj_apply (i j : Fin 1) : dynkinAOneAdj i j = 0 := (rfl)

/-- `A₁` (`n = 1`) witness: connected, `cartanOfAdj = A₁`, PD, `det = 2`. -/
theorem dynkinAOneAdj_spec :
    dynkinAOneAdj.adjSupportGraph.Connected ∧
      dynkinAOneAdj.cartanOfAdj = (DynkinType.A 1).cartanMatrix ∧
      dynkinAOneAdj.cartanOfAdj.PosDef ∧ dynkinAOneAdj.cartanOfAdj.det = 2 := by
  have heq : dynkinAOneAdj.cartanOfAdj = (DynkinType.A 1).cartanMatrix := by
    ext i j; fin_cases i; fin_cases j; simp [DynkinType.cartanMatrix_A, CartanMatrix.A]
  exact ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩, heq, heq ▸ posDef_cartan_A 1, by simp⟩

/-- Adjacency matrix of the nontrivial single-edge diagram `A₂` on `Fin 2`. -/
def dynkinATwoAdj : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1

theorem dynkinATwoAdj_def :
    dynkinATwoAdj = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℤ) else 1 := (rfl)

@[simp, grind =] theorem dynkinATwoAdj_apply (i j : Fin 2) :
    dynkinATwoAdj i j = if i = j then 0 else 1 := (rfl)

/-- Nontrivial PD witness (`A₂` on `Fin 2`): symmetric, zero-diag, nonneg, connected, PD,
`det = 3`. -/
theorem dynkinATwoAdj_spec :
    dynkinATwoAdj.IsSymm ∧ (∀ v, dynkinATwoAdj v v = 0) ∧
      (∀ u v, 0 ≤ dynkinATwoAdj u v) ∧ dynkinATwoAdj.adjSupportGraph.Connected ∧
      dynkinATwoAdj.cartanOfAdj = (DynkinType.A 2).cartanMatrix ∧
      dynkinATwoAdj.cartanOfAdj.PosDef ∧ dynkinATwoAdj.cartanOfAdj.det = 3 := by
  have hSymm : dynkinATwoAdj.IsSymm := isSymm_constOffDiag 1
  have heq : dynkinATwoAdj.cartanOfAdj = (DynkinType.A 2).cartanMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [DynkinType.cartanMatrix_A, CartanMatrix.A]
  exact ⟨hSymm, fun _ ↦ by simp, fun u v ↦ by fin_cases u <;> fin_cases v <;> decide,
    connected_fin2_of_adj01 (by rw [supportGraph_adj_of_isSymm hSymm]; decide), heq,
    heq ▸ posDef_cartan_A 2, by simp [Matrix.det_fin_two]⟩

/-- Adjacency matrix of the two-vertex banana multigraph `C₂` (`Ã₁`) with a double edge. -/
def bananaAdj : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 2

theorem bananaAdj_def :
    bananaAdj = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℤ) else 2 := (rfl)

@[simp, grind =] theorem bananaAdj_apply (i j : Fin 2) :
    bananaAdj i j = if i = j then 0 else 2 := (rfl)

/-- `C₂` witness (`Ã₁`): symmetric, zero-diag, nonneg, connected, PSD, not PD, `det = 0`. -/
theorem bananaAdj_spec :
    bananaAdj.IsSymm ∧ (∀ v, bananaAdj v v = 0) ∧ (∀ u v, 0 ≤ bananaAdj u v) ∧
      bananaAdj.adjSupportGraph.Connected ∧
      bananaAdj.cartanOfAdj = (AffineDynkinType.A 1).cartanMatrix ∧
      bananaAdj.cartanOfAdj.PosSemidef ∧ ¬ bananaAdj.cartanOfAdj.PosDef ∧
      bananaAdj.cartanOfAdj.det = 0 := by
  have hSymm : bananaAdj.IsSymm := isSymm_constOffDiag 2
  have hConn := connected_fin2_of_adj01 (by rw [supportGraph_adj_of_isSymm hSymm]; decide)
  have heq : bananaAdj.cartanOfAdj = (AffineDynkinType.A 1).cartanMatrix := by
    ext i j; rw [AffineDynkinType.cartanMatrix_A_one_apply i j]
    fin_cases i <;> fin_cases j <;> simp
  have h := (posSemidef_and_not_posDef_cartanOfAdj_iff hSymm (fun _ ↦ by simp)
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> decide) hConn).mpr
    ⟨.A 1, by simp, Equiv.refl _, heq⟩
  exact ⟨hSymm, fun _ ↦ by simp, fun u v ↦ by fin_cases u <;> fin_cases v <;> decide,
    hConn, heq, h.1, h.2, h.1.not_posDef_iff_det_eq_zero_int.mp h.2⟩

/-- Adjacency matrix of the four-leaf star `K_{1,4}` (`D̃₄`) on `Fin 5`. -/
def affineD4Adj :
    Matrix (Fin (AffineDynkinType.D 4).nodes) (Fin (AffineDynkinType.D 4).nodes) ℤ :=
  (AffineDynkinType.D 4).graph.adjMatrix ℤ

theorem affineD4Adj_def : affineD4Adj = (AffineDynkinType.D 4).graph.adjMatrix ℤ := (rfl)

@[simp, grind =] theorem affineD4Adj_apply (i j : Fin (AffineDynkinType.D 4).nodes) :
    affineD4Adj i j =
      if (i : ℕ) = 1 ∧ (j : ℕ) ≠ 1 ∨ (j : ℕ) = 1 ∧ (i : ℕ) ≠ 1 then 1 else 0 := by
  rw [affineD4Adj_def, adjMatrix_apply]; fin_cases i <;> fin_cases j <;> simp

/-- `D̃₄` (`K_{1,4}`): symmetric, zero-diag, nonneg, connected, PSD, not PD, `det = 0`. -/
theorem affineD4Adj_spec :
    affineD4Adj.IsSymm ∧ (∀ v, affineD4Adj v v = 0) ∧ (∀ u v, 0 ≤ affineD4Adj u v) ∧
      affineD4Adj.adjSupportGraph.Connected ∧
      affineD4Adj.cartanOfAdj = (AffineDynkinType.D 4).cartanMatrix ∧
      affineD4Adj.cartanOfAdj.PosSemidef ∧ ¬ affineD4Adj.cartanOfAdj.PosDef ∧
      affineD4Adj.cartanOfAdj.det = 0 := by
  have hSymm : affineD4Adj.IsSymm := isSymm_adjMatrix _
  have hDiag v : affineD4Adj v v = 0 := by rw [affineD4Adj_def, adjMatrix_apply]; simp
  have hNonneg u v : 0 ≤ affineD4Adj u v := by rw [affineD4Adj_apply]; split_ifs <;> norm_num
  have hConn : affineD4Adj.adjSupportGraph.Connected := by
    rw [affineD4Adj_def, supportGraph_adjMatrix_eq_self]
    exact AffineDynkinType.graph_connected (by simp)
  have heq : affineD4Adj.cartanOfAdj = (AffineDynkinType.D 4).cartanMatrix := by
    rw [affineD4Adj_def, cartanOfAdj_adjMatrix_eq_graphCartanMatrix,
      ← AffineDynkinType.cartanMatrix_eq_graphCartanMatrix (by simp)]
  have h := (posSemidef_and_not_posDef_cartanOfAdj_iff hSymm hDiag hNonneg hConn).mpr
    ⟨.D 4, by simp, Equiv.refl _, heq⟩
  exact ⟨hSymm, hDiag, hNonneg, hConn, heq, h.1, h.2, h.1.not_posDef_iff_det_eq_zero_int.mp h.2⟩

/-- Adjacency matrix of the complete graph `K₄` on `Fin 4`. -/
def completeFourAdj : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ if i = j then 0 else 1

theorem completeFourAdj_def :
    completeFourAdj = Matrix.of fun i j : Fin 4 ↦ if i = j then (0 : ℤ) else 1 := (rfl)

@[simp, grind =] theorem completeFourAdj_apply (i j : Fin 4) :
    completeFourAdj i j = if i = j then 0 else 1 := (rfl)

/-- Negative witness (`K₄`): connected, symmetric, zero-diag, nonneg, yet `2I - A` is not PSD
(the all-ones vector gives `-4 < 0`). -/
theorem completeFourAdj_spec :
    completeFourAdj.IsSymm ∧ (∀ v, completeFourAdj v v = 0) ∧
      (∀ u v, 0 ≤ completeFourAdj u v) ∧ completeFourAdj.adjSupportGraph.Connected ∧
      ¬ completeFourAdj.cartanOfAdj.PosSemidef := by
  have hSymm : completeFourAdj.IsSymm := isSymm_constOffDiag 1
  have hConn : completeFourAdj.adjSupportGraph.Connected := ⟨fun u v ↦
    (eq_or_ne u v).elim (fun h ↦ h ▸ ⟨.nil⟩) fun huv ↦
      ((supportGraph_adj_of_isSymm hSymm).mpr ⟨huv, by simp [huv]⟩).reachable⟩
  refine ⟨hSymm, fun _ ↦ by simp, fun _ _ ↦ by simp; split_ifs <;> norm_num, hConn, ?_⟩
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 4 ↦ (1 : ℤ))
  have hval : star (fun _ : Fin 4 ↦ (1 : ℤ)) ⬝ᵥ
      completeFourAdj.cartanOfAdj *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ)) = -4 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, completeFourAdj_apply,
      cartanOfAdj_apply]; decide
  omega
end Witnesses
end Matrix
