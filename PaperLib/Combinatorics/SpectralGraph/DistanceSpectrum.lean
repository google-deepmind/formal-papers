/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Distance Spectral Radius, Perron Vector, and Equitable Partitions

This module develops the real distance spectral radius `SimpleGraph.distanceSpecRadius` (factored
onto the canonical `PaperLib.SimpleGraph.distSpectralRadius` from
`PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius`) and the canonical strictly
positive unit Perron eigenvector `SimpleGraph.Connected.distancePerronVec` of the distance matrix
`G.distanceMatrix ℝ` (`PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian`) for finite
simple graphs under standard Lean axioms:

1. **Distance spectral radius and Rayleigh bounds**: nonnegativity, empty/subsingleton vanishing,
   symmetric `maxEigenvalue` bridge, isomorphism invariance, Rayleigh upper and lower bounds, and
   Rayleigh equality eigenvector criterion.
2. **Average transmission / distance-sum lower bound**: `(∑ u, ∑ v, d_G(u, v)) / |V| ≤ λ₁(D(G))`
   and `(∑ u, Tr_G(u)) / |V| ≤ λ₁(D(G))` via the unit all-ones Rayleigh vector.
3. **Connected Perron–Frobenius theory and strict edge-addition monotonicity**: existence and
   uniqueness of the strictly positive unit Perron eigenvector `hG.distancePerronVec`, isomorphism
   and automorphism invariance (`hG.distancePerronVec (φ v) = hG.distancePerronVec v`), strict
   positivity `0 < G.distanceSpecRadius` when `2 ≤ |V|`, and strict decrease
   `H.distanceSpecRadius < G.distanceSpecRadius` upon adding at least one edge to a
   connected graph (`G ≤ H`, `G ≠ H`).
4. **Equitable partitions of distance matrices**: `G.distanceSpecRadius` is the greatest real
   root of the quotient matrix characteristic polynomial.
5. **Concrete `[Nontrivial]` witnesses**: exact distance spectral radii of complete graphs `K_n`
   and edgeless graphs.

## Main declarations

- `SimpleGraph.distanceSpecRadius`, `SimpleGraph.distanceSpecRadius_def`,
  `SimpleGraph.distanceSpecRadius_nonneg`, `SimpleGraph.distanceSpecRadius_isEmpty`,
  `SimpleGraph.distanceSpecRadius_subsingleton`,
  `SimpleGraph.distanceSpecRadius_eq_maxEigenvalue`,
  `SimpleGraph.Iso.distanceSpecRadius_eq`,
  `SimpleGraph.distanceSpecRadius_dotProduct_mulVec_le`,
  `SimpleGraph.le_distanceSpecRadius_of_dotProduct_mulVec`,
  `SimpleGraph.mulVec_eq_distanceSpecRadius_smul_of_dotProduct`.
- `SimpleGraph.sum_dist_div_card_le_distanceSpecRadius`,
  `SimpleGraph.sum_transmission_div_card_le_distanceSpecRadius`.
- `SimpleGraph.Connected.existsUnique_pos_unit_eigenvector_distanceSpecRadius`,
  `SimpleGraph.Connected.distancePerronVec`, `SimpleGraph.Connected.distancePerronVec_pos`,
  `SimpleGraph.Connected.distancePerronVec_dotProduct_self`,
  `SimpleGraph.Connected.distanceMatrix_mulVec_distancePerronVec`,
  `SimpleGraph.Connected.distanceSpecRadius_mul_distancePerronVec`,
  `SimpleGraph.Connected.eq_distancePerronVec`,
  `SimpleGraph.Connected.distancePerronVec_comp_iso`,
  `SimpleGraph.Connected.distancePerronVec_comp_aut`,
  `SimpleGraph.Connected.distanceSpecRadius_pos`,
  `SimpleGraph.Connected.distanceSpecRadius_lt_of_lt`,
  `SimpleGraph.Connected.distanceSpecRadius_eq_iff_eq_of_le`.
- `SimpleGraph.isGreatest_isRoot_charpoly_distanceSpecRadius`,
  `SimpleGraph.distanceSpecRadius_eq_csSup_charpoly`.
- `SimpleGraph.distanceSpecRadius_top`, `SimpleGraph.distanceSpecRadius_bot_fin_two`.

## References

* R. B. Bapat, *Graphs and Matrices*, Springer, 2010, doi:10.1007/978-1-4471-6569-9.
* A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  doi:10.1007/978-3-642-74341-2.
* M. Aouchiche and P. Hansen, *Distance spectra of graphs: a survey*, Linear Algebra Appl.
  **458** (2014), 301–386, doi:10.1016/j.laa.2014.06.010.
* D. M. Cardoso, C. Delorme, and P. Rama, *Laplacian eigenvectors and eigenvalues and almost
  equitable partitions*, European J. Combin. **28** (2006), no. 3, 665–673,
  doi:10.1016/j.ejc.2005.03.006.
* Yuke Zhang, Huiqiu Lin, *Perfect matching and distance spectral radius in graphs and bipartite
  graphs*, arXiv:2101.04324 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Distance Spectral Radius and Rayleigh Variational Bounds -/

section DistanceSpectralRadius

variable {V W : Type*}

/-- The **distance spectral radius** `λ₁(D(G))` of a finite simple graph `G`, defined as the real
spectral radius of its real all-pairs distance matrix `G.distanceMatrix ℝ` (factored onto
`PaperLib.SimpleGraph.distSpectralRadius`). -/
noncomputable def distanceSpecRadius [Fintype V] (G : SimpleGraph V) : ℝ :=
  PaperLib.SimpleGraph.distSpectralRadius G

/-- Definitional expansion of `SimpleGraph.distanceSpecRadius`. -/
theorem distanceSpecRadius_def [Fintype V] (G : SimpleGraph V) :
    G.distanceSpecRadius = (G.distanceMatrix ℝ).realSpectralRadius :=
  PaperLib.SimpleGraph.distSpectralRadius_def G

/-- The distance spectral radius of any finite simple graph is nonnegative. -/
theorem distanceSpecRadius_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.distanceSpecRadius :=
  PaperLib.SimpleGraph.distSpectralRadius_nonneg G

/-- On an empty vertex type, the distance spectral radius is `0`. -/
@[simp]
theorem distanceSpecRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.distanceSpecRadius = 0 :=
  PaperLib.SimpleGraph.distSpectralRadius_isEmpty G

/-- On a subsingleton vertex type, the distance spectral radius is `0`. -/
@[simp]
theorem distanceSpecRadius_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    G.distanceSpecRadius = 0 :=
  PaperLib.SimpleGraph.distSpectralRadius_of_subsingleton G

/-- On a nonempty finite vertex type, `G.distanceSpecRadius` equals the largest real
eigenvalue of `G.distanceMatrix ℝ`. -/
theorem distanceSpecRadius_eq_maxEigenvalue [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.distanceSpecRadius = (G.isSymm_distanceMatrix ℝ).maxEigenvalue :=
  PaperLib.SimpleGraph.distSpectralRadius_eq_maxEigenvalue G

/-- Rayleigh quotient upper bound for the distance spectral radius on a nonempty finite vertex
type. -/
theorem distanceSpecRadius_dotProduct_mulVec_le [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (v : V → ℝ) :
    v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) ≤ G.distanceSpecRadius * (v ⬝ᵥ v) := by
  rw [G.distanceSpecRadius_eq_maxEigenvalue]
  exact (G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul v

/-- Rayleigh quotient lower bound for the distance spectral radius on a nonempty finite vertex
type. -/
theorem le_distanceSpecRadius_of_dotProduct_mulVec [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {v : V → ℝ} (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) ≤ G.distanceSpecRadius := by
  simpa [hv] using G.distanceSpecRadius_dotProduct_mulVec_le v

/-- Any vector achieving equality in the Rayleigh upper bound for `G.distanceSpecRadius` is
an eigenvector of `G.distanceMatrix ℝ` with eigenvalue `G.distanceSpecRadius`. -/
theorem mulVec_eq_distanceSpecRadius_smul_of_dotProduct [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {v : V → ℝ}
    (hv : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = G.distanceSpecRadius * (v ⬝ᵥ v)) :
    G.distanceMatrix ℝ *ᵥ v = G.distanceSpecRadius • v := by
  rw [G.distanceSpecRadius_eq_maxEigenvalue] at hv ⊢
  exact (G.isSymm_distanceMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hv

/-- Isomorphic finite simple graphs have equal distance spectral radii. -/
theorem Iso.distanceSpecRadius_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.distanceSpecRadius = H.distanceSpecRadius :=
  PaperLib.SimpleGraph.Iso.distSpectralRadius_eq e

end DistanceSpectralRadius

/-! ### 2. Average Distance-Sum and Transmission Lower Bounds -/

section AverageTransmissionBound

variable {V : Type*} [Fintype V]

/-- **All-ones Rayleigh lower bound**: for every finite simple graph `G` on a nonempty vertex type,
`(∑ u, ∑ v, d_G(u, v)) / |V| ≤ λ₁(D(G))`. -/
theorem sum_dist_div_card_le_distanceSpecRadius [Nonempty V] (G : SimpleGraph V) :
    (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) / (Fintype.card V : ℝ) ≤ G.distanceSpecRadius := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let u : V → ℝ := fun _ ↦ (Real.sqrt n)⁻¹
  have hu_norm : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hray := G.le_distanceSpecRadius_of_dotProduct_mulVec hu_norm
  have hval : u ⬝ᵥ (G.distanceMatrix ℝ *ᵥ u) = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) / n := by
    simp only [u, dotProduct, Matrix.mulVec, distanceMatrix_apply]
    calc
      ∑ x : V, (Real.sqrt n)⁻¹ * ∑ y : V, (G.dist x y : ℝ) * (Real.sqrt n)⁻¹
          = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) * n⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
      _ = (∑ x : V, ∑ y : V, (G.dist x y : ℝ)) / n := by
            rw [div_eq_mul_inv]
  rwa [hval] at hray

/-- **Average transmission lower bound**: for every finite simple graph `G` on a nonempty vertex
type, `(∑ u, Tr_G(u)) / |V| ≤ λ₁(D(G))`. -/
theorem sum_transmission_div_card_le_distanceSpecRadius [Nonempty V] (G : SimpleGraph V) :
    (∑ u : V, (G.transmission u : ℝ)) / (Fintype.card V : ℝ) ≤ G.distanceSpecRadius := by
  have heq : (∑ u : V, (G.transmission u : ℝ)) = ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.transmission_def u, Nat.cast_sum]
  rw [heq]
  exact G.sum_dist_div_card_le_distanceSpecRadius

end AverageTransmissionBound

/-! ### 3. Connected Perron–Frobenius Theory and Strict Edge-Addition Monotonicity -/

section ConnectedPerronFrobenius

variable {V : Type*} [Fintype V]

/-- **Existence and uniqueness of the positive unit Perron eigenvector of `D(G)`**: every connected
finite simple graph `G` admits a unique strictly positive unit vector `x : V → ℝ` satisfying
`G.distanceMatrix ℝ *ᵥ x = G.distanceSpecRadius • x`. -/
theorem Connected.existsUnique_pos_unit_eigenvector_distanceSpecRadius {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ v : V, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.distanceMatrix ℝ *ᵥ x = G.distanceSpecRadius • x := by
  classical
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · let _ : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, by simp [dotProduct], ?_⟩, ?_⟩
    · ext v
      rw [distanceSpecRadius_subsingleton, zero_smul, Pi.zero_apply]
      simp [Matrix.mulVec, dotProduct, Subsingleton.elim _ v]
    · rintro y ⟨hy_pos, hy1, -⟩
      have hv₀ : y default * y default = 1 := by simpa [dotProduct] using hy1
      have hy0 : y default = 1 := by nlinarith [hy_pos default]
      ext v; rw [Subsingleton.elim v default, hy0]
  · obtain ⟨x, hx_pos, hx1, hx_eig⟩ :=
      PaperLib.SimpleGraph.Connected.exists_pos_unit_eigenvector_distSpectralRadius hG
    refine ⟨x, ⟨hx_pos, hx1, hx_eig⟩, ?_⟩
    rintro y ⟨hy_pos, hy1, hy_eig⟩
    have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos hG.nonempty.some).ne' (congrFun h0 _)
    have hirr := PaperLib.SimpleGraph.Connected.isIrreducible_distanceMatrix hG
    obtain ⟨c, hc_pos, rfl⟩ :=
      hirr.exists_pos_eq_smul_of_mulVec_eq_smul hx_pos hx_eig
        (fun v ↦ (hy_pos v).le) hy_ne hy_eig
    have hc_sq : c * c = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hx1,
        mul_one] at hy1
      exact hy1
    have hc1 : c = 1 := by nlinarith
    rw [hc1, one_smul]

/-- The unique strictly positive unit Perron eigenvector of `G.distanceMatrix ℝ` corresponding to
`G.distanceSpecRadius` for a connected finite simple graph `G`. -/
noncomputable def Connected.distancePerronVec {G : SimpleGraph V} (hG : G.Connected) : V → ℝ :=
  Classical.choose hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius

/-- Every coordinate of `hG.distancePerronVec` is strictly positive. -/
theorem Connected.distancePerronVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < hG.distancePerronVec v :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).1.1 v

/-- `hG.distancePerronVec` is a unit vector in `ℝ^V`. -/
theorem Connected.distancePerronVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected) :
    hG.distancePerronVec ⬝ᵥ hG.distancePerronVec = 1 :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).1.2.1

/-- `hG.distancePerronVec` satisfies the eigenvalue equation
`G.distanceMatrix ℝ *ᵥ hG.distancePerronVec = G.distanceSpecRadius • hG.distancePerronVec`. -/
theorem Connected.distanceMatrix_mulVec_distancePerronVec {G : SimpleGraph V} (hG : G.Connected) :
    G.distanceMatrix ℝ *ᵥ hG.distancePerronVec =
      G.distanceSpecRadius • hG.distancePerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).1.2.2

/-- Coordinate form of the distance Perron eigenvalue equation:
`λ₁(D(G)) * x v = ∑ u, d_G(v, u) * x u`. -/
theorem Connected.distanceSpecRadius_mul_distancePerronVec {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    G.distanceSpecRadius * hG.distancePerronVec v =
      ∑ u : V, (G.dist v u : ℝ) * hG.distancePerronVec u := by
  have hrow := congrFun hG.distanceMatrix_mulVec_distancePerronVec v
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow
  exact hrow.symm

/-- Uniqueness characterization of `hG.distancePerronVec`: any strictly positive unit eigenvector
of `G.distanceMatrix ℝ` for `G.distanceSpecRadius` equals `hG.distancePerronVec`. -/
theorem Connected.eq_distancePerronVec {G : SimpleGraph V} (hG : G.Connected) {y : V → ℝ}
    (hy_pos : ∀ v, 0 < y v) (hy1 : y ⬝ᵥ y = 1)
    (heig : G.distanceMatrix ℝ *ᵥ y = G.distanceSpecRadius • y) :
    y = hG.distancePerronVec :=
  (Classical.choose_spec hG.existsUnique_pos_unit_eigenvector_distanceSpecRadius).2 y
    ⟨hy_pos, hy1, heig⟩

/-- Isomorphism invariance of `distancePerronVec`: for any graph isomorphism `e : G ≃g H` between
connected finite simple graphs, `hH.distancePerronVec (e v) = hG.distancePerronVec v`. -/
theorem Connected.distancePerronVec_comp_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) (v : V) :
    hH.distancePerronVec (e v) = hG.distancePerronVec v := by
  let y : V → ℝ := fun u ↦ hH.distancePerronVec (e u)
  have hy_pos : ∀ u, 0 < y u := fun u ↦ hH.distancePerronVec_pos (e u)
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa only [dotProduct, y] using
      (Fintype.sum_equiv e.toEquiv
        (fun u ↦ hH.distancePerronVec (e u) * hH.distancePerronVec (e u))
        (fun w ↦ hH.distancePerronVec w * hH.distancePerronVec w) fun _ ↦ rfl).trans
        hH.distancePerronVec_dotProduct_self
  have hy_eig : G.distanceMatrix ℝ *ᵥ y = G.distanceSpecRadius • y := by
    ext u
    simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, Pi.smul_apply, smul_eq_mul, y,
      e.distanceSpecRadius_eq, hH.distanceSpecRadius_mul_distancePerronVec (e u)]
    refine Fintype.sum_equiv e.toEquiv _ _ fun a ↦ ?_
    change (G.dist u a : ℝ) * hH.distancePerronVec (e a) =
      (H.dist (e u) (e a) : ℝ) * hH.distancePerronVec (e a)
    rw [e.dist_eq]
  exact congrFun (hG.eq_distancePerronVec hy_pos hy1 hy_eig) v

/-- Automorphism invariance of `distancePerronVec`: for every automorphism `φ : G ≃g G` of a
connected finite simple graph `G`, `hG.distancePerronVec (φ v) = hG.distancePerronVec v`. -/
theorem Connected.distancePerronVec_comp_aut {G : SimpleGraph V} (hG : G.Connected)
    (φ : G ≃g G) (v : V) :
    hG.distancePerronVec (φ v) = hG.distancePerronVec v :=
  hG.distancePerronVec_comp_iso hG φ v

/-- For a connected finite simple graph `G` with `2 ≤ |V|`, `0 < G.distanceSpecRadius`. -/
theorem Connected.distanceSpecRadius_pos {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < G.distanceSpecRadius := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact PaperLib.SimpleGraph.Connected.distSpectralRadius_pos hG

/-- **Strict edge-addition monotonicity of distance spectral radius**: if `G` is connected and
`H` is obtained from `G` by adding at least one edge (`G ≤ H`, `G ≠ H`), then
`H.distanceSpecRadius < G.distanceSpecRadius`. -/
theorem Connected.distanceSpecRadius_lt_of_lt {G H : SimpleGraph V} (hG : G.Connected)
    (hle : G ≤ H) (hne : G ≠ H) :
    H.distanceSpecRadius < G.distanceSpecRadius := by
  have hneV : Nonempty V := hG.nonempty
  have hH : H.Connected := hG.mono hle
  let x := hH.distancePerronVec
  have hx_pos : ∀ v : V, 0 < x v := hH.distancePerronVec_pos
  have hx_norm : x ⬝ᵥ x = 1 := hH.distancePerronVec_dotProduct_self
  have hHx : H.distanceMatrix ℝ *ᵥ x = H.distanceSpecRadius • x :=
    hH.distanceMatrix_mulVec_distancePerronVec
  have hdist_le : ∀ u v : V, H.dist u v ≤ G.dist u v := fun u v ↦ by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    rw [← hp]
    simpa using SimpleGraph.dist_le (p.map (Hom.ofLE hle))
  have hex_edge : ∃ u₀ v₀ : V, H.Adj u₀ v₀ ∧ ¬ G.Adj u₀ v₀ := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hle fun u v huv ↦ hall u v huv)
  obtain ⟨u₀, v₀, hH_adj, hG_nadj⟩ := hex_edge
  have hdist_lt : H.dist u₀ v₀ < G.dist u₀ v₀ := by
    have hH1 : H.dist u₀ v₀ = 1 := dist_eq_one_iff_adj.mpr hH_adj
    have hG_ne0 : G.dist u₀ v₀ ≠ 0 := by
      rw [ne_eq, hG.dist_eq_zero_iff]
      exact hH_adj.ne
    have hG_ne1 : G.dist u₀ v₀ ≠ 1 := fun h1 ↦
      hG_nadj (dist_eq_one_iff_adj.mp h1)
    omega
  have hrayG : x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) ≤ G.distanceSpecRadius :=
    G.le_distanceSpecRadius_of_dotProduct_mulVec hx_norm
  have hrayH : x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) = H.distanceSpecRadius := by
    rw [hHx, dotProduct_smul, hx_norm, smul_eq_mul, mul_one]
  have hdiff_pos : 0 < x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) - x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) := by
    have hrew : x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) - x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) =
        ∑ p : V × V, x p.1 * (G.distanceMatrix ℝ p.1 p.2 - H.distanceMatrix ℝ p.1 p.2) * x p.2 := by
      dsimp only [dotProduct, Matrix.mulVec]
      rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hrew]
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨(u₀, v₀), Finset.mem_univ _, ?_⟩
    · refine mul_nonneg (mul_nonneg (hx_pos p.1).le ?_) (hx_pos p.2).le
      exact sub_nonneg.mpr (Nat.cast_le.mpr (hdist_le p.1 p.2))
    · refine mul_pos (mul_pos (hx_pos u₀) ?_) (hx_pos v₀)
      exact sub_pos.mpr (Nat.cast_lt.mpr hdist_lt)
  have hlt_ray : x ⬝ᵥ (H.distanceMatrix ℝ *ᵥ x) < x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) :=
    sub_pos.mp hdiff_pos
  rw [hrayH] at hlt_ray
  exact lt_of_lt_of_le hlt_ray hrayG

/-- For a connected finite simple graph `G` and supergraph `G ≤ H`, equality of distance spectral
radii holds if and only if `G = H`. -/
theorem Connected.distanceSpecRadius_eq_iff_eq_of_le {G H : SimpleGraph V} (hG : G.Connected)
    (hle : G ≤ H) :
    H.distanceSpecRadius = G.distanceSpecRadius ↔ G = H := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  by_contra hne
  exact (hG.distanceSpecRadius_lt_of_lt hle hne).ne heq

end ConnectedPerronFrobenius

/-! ### 4. Equitable Partitions of Distance Matrices -/

section EquitablePartition

variable {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]

/-- If `π : V → k` is a surjective equitable partition of `G.distanceMatrix ℝ` with quotient
matrix `M`, then `G.distanceSpecRadius` is the greatest real root of `M.charpoly`. -/
theorem isGreatest_isRoot_charpoly_distanceSpecRadius [Nonempty V] (G : SimpleGraph V)
    {π : V → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ}
    (heq : Matrix.IsEquitablePartition π M (G.distanceMatrix ℝ)) :
    IsGreatest {μ : ℝ | M.charpoly.IsRoot μ} G.distanceSpecRadius := by
  rw [G.distanceSpecRadius_eq_maxEigenvalue]
  exact heq.isGreatest_isRoot_charpoly_maxEigenvalue hπ (G.isHermitian_distanceMatrix ℝ)
    G.distanceMatrix_nonneg

/-- Supremum characterization of `G.distanceSpecRadius` via the quotient characteristic
polynomial of a surjective equitable partition. -/
theorem distanceSpecRadius_eq_csSup_charpoly [Nonempty V] (G : SimpleGraph V)
    {π : V → k} (hπ : Function.Surjective π) {M : Matrix k k ℝ}
    (heq : Matrix.IsEquitablePartition π M (G.distanceMatrix ℝ)) :
    G.distanceSpecRadius = sSup {μ : ℝ | M.charpoly.IsRoot μ} :=
  (G.isGreatest_isRoot_charpoly_distanceSpecRadius hπ heq).csSup_eq.symm

end EquitablePartition

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- The distance spectral radius of the complete graph `⊤ : SimpleGraph V` on any nonempty finite
vertex type is `Fintype.card V - 1`. -/
theorem distanceSpecRadius_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).distanceSpecRadius = (Fintype.card V : ℝ) - 1 := by
  change PaperLib.SimpleGraph.distSpectralRadius (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) - 1
  rw [PaperLib.SimpleGraph.distSpectralRadius_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- The distance spectral radius of the edgeless graph on `Fin 2` is `0`. -/
theorem distanceSpecRadius_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).distanceSpecRadius = 0 :=
  PaperLib.SimpleGraph.distSpectralRadius_bot

end Witnesses

end SimpleGraph
