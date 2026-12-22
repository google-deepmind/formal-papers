module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Multigraph Laplacian Spectra, Algebraic Connectivity, and Heat-Kernel Theta Series

Real spectral theory of the combinatorial Laplacian `Graph.lapMatrix` on finite multigraphs
`G : Graph α β`:

1. **Multigraph combinatorial Laplacian (`Graph.lapMatrix`)**: unit-weight specialization of
   `Graph.weightedLaplacian`, symmetry/Hermitianness, entrywise formulas (`lapMatrix_apply_self`,
   `lapMatrix_apply_of_ne`), vertex-difference action `lapMatrix_mulVec_apply`, edge-energy
   quadratic form `dotProduct_lapMatrix_mulVec_eq`, positive semidefiniteness
   `posSemidef_lapMatrix`, constant nullvector `lapMatrix_mulVec_one`, connectedness kernel
   rigidity `lapMatrix_mulVec_eq_zero_iff_const`, and isomorphism invariance
   `Graph.Iso.charpoly_lapMatrix_eq`.
2. **Laplacian polynomial and isospectrality (`Graph.laplacianPoly`, `Graph.Isospectral`)**:
   `G.laplacianPoly = det (G.lapMatrix.map C - X • 1)` without `[DecidableEq V(G)]`, sign relation
   `laplacianPoly_eq_neg_one_pow_mul_charpoly`, `natDegree_laplacianPoly`, and equivalence-relation
   and isomorphism laws (`Graph.Iso.isospectral`).
3. **Ascending eigenvalues and algebraic connectivity (`Graph.ascLapEigenvalue`,
   `Graph.algebraicConnectivity`)**: ascending ordering `0 = μ₀ ≤ μ₁ ≤ ... ≤ μ_{n-1}`,
   nonnegativity, vanishing of `μ₀`, Fiedler positivity on connected graphs, spectral invariance,
   and eigenbasis evaluation `algebraicConnectivity_eq_of_orthonormalBasis`.
4. **Heat-kernel theta function, spectral uniqueness, and Kronecker sums (`Graph.thetaSeries`,
   `Graph.isospectral_iff_thetaSeries_eq`)**: $\Theta_G(t) = \sum_{i=0}^{n-1} e^{-\mu_i t}$,
   spectral uniqueness `isospectral_iff_thetaSeries_eq`, Kronecker-sum laws
   (`Matrix.charpoly_kronecker_one_add_one_kronecker`, `Graph.charpoly_eq_prod_add_of_kronSum`,
   `Graph.thetaSeries_eq_mul_of_kronSum`, `Graph.algebraicConnectivity_eq_min_of_kronSum`), and
   examples on $K_2$, the two-edge digon $C_2$, and $K_2 \mathbin{\square} K_2$.

## Main declarations

- `Graph.lapMatrix`, `Graph.lapMatrix_def`, `Graph.isSymm_lapMatrix`, `Graph.isHermitian_lapMatrix`,
  `Graph.lapMatrix_apply_self`, `Graph.lapMatrix_apply_self_of_loopless`,
  `Graph.lapMatrix_apply_of_ne`, `Graph.lapMatrix_mulVec_apply`,
  `Graph.dotProduct_lapMatrix_mulVec_eq`, `Graph.dotProduct_lapMatrix_mulVec_eq_sum_pairs`,
  `Graph.posSemidef_lapMatrix`, `Graph.lapMatrix_mulVec_one`,
  `Graph.lapMatrix_mulVec_eq_zero_iff_const`, `Graph.Iso.lapMatrix_apply`,
  `Graph.Iso.reindex_lapMatrix`, `Graph.Iso.charpoly_lapMatrix_eq`, `Graph.Iso.lapMatrix_conj`.
- `Graph.laplacianPoly`, `Graph.laplacianPoly_def`,
  `Graph.laplacianPoly_eq_neg_one_pow_mul_charpoly`,
  `Graph.charpoly_lapMatrix_eq_neg_one_pow_mul_laplacianPoly`, `Graph.natDegree_laplacianPoly`,
  `Graph.Iso.laplacianPoly_eq`, `Graph.Isospectral`, `Graph.isospectral_def`,
  `Graph.isospectral_iff_charpoly_eq`, `Graph.Isospectral.card_vertexSet_eq`,
  `Graph.Isospectral.refl`, `Graph.Isospectral.symm`, `Graph.Isospectral.trans`,
  `Graph.Iso.isospectral`.
- `Graph.ascLapEigenvalue`, `Graph.ascLapEigenvalue_def`,
  `Graph.ascLapEigenvalue_eq_eigenvalues₀_rev`, `Graph.ascLapEigenvalue_mono`,
  `Graph.ascLapEigenvalue_nonneg`, `Graph.ascLapEigenvalue_zero`,
  `Graph.ascLapEigenvalue_pos_of_connected`, `Graph.charpoly_lapMatrix_eq_prod_ascLapEigenvalue`,
  `Graph.Isospectral.ascLapEigenvalue_eq`, `Graph.algebraicConnectivity`,
  `Graph.algebraicConnectivity_def`, `Graph.algebraicConnectivity_nonneg`,
  `Graph.algebraicConnectivity_pos_of_connected`, `Graph.Isospectral.algebraicConnectivity_eq`,
  `Graph.Iso.algebraicConnectivity_eq`, `Graph.charpoly_lapMatrix_eq_prod_of_orthonormalBasis`,
  `Graph.algebraicConnectivity_eq_of_orthonormalBasis_of_nonneg`,
  `Graph.algebraicConnectivity_eq_of_orthonormalBasis`.
- `Graph.thetaSeries`, `Graph.thetaSeries_def`, `Graph.thetaSeries_zero`, `Graph.thetaSeries_pos`,
  `Graph.thetaSeries_eq_sum_of_orthonormalBasis`, `Graph.isospectral_iff_thetaSeries_eq`,
  `Matrix.charpoly_kronecker_one_add_one_kronecker`, `Graph.charpoly_eq_prod_add_of_kronSum`,
  `Graph.thetaSeries_eq_mul_of_kronSum`, `Graph.algebraicConnectivity_eq_min_of_kronSum`,
  `Graph.ofSimpleGraph_boxProd_thetaSeries`, `Graph.ofSimpleGraph_boxProd_algebraicConnectivity`.
- `Graph.algebraicConnectivity_ofSimpleGraph_top_fin_two`,
  `Graph.thetaSeries_ofSimpleGraph_top_fin_two`, `Graph.algebraicConnectivity_banana_fin_two`,
  `Graph.thetaSeries_banana_fin_two`, `Graph.not_isospectral_ofSimpleGraph_top_fin_two_banana`,
  `Graph.algebraicConnectivity_ofSimpleGraph_boxProd_top_fin_two`,
  `Graph.thetaSeries_ofSimpleGraph_boxProd_top_fin_two`.

## References

* A. D. Mednykh, I. A. Mednykh, G. K. Sokolova, *One can hear a discrete rectangular torus*,
  arXiv:2411.18120 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial InnerProductSpace Kronecker

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace Graph

/-! ### 1. Combinatorial Laplacian Matrix of a Multigraph -/

section LaplacianMatrix

variable {α : Type u} {β : Type v}

/-- The combinatorial graph Laplacian `G.lapMatrix` of a multigraph `G : Graph α β` over `ℝ`,
obtained by specializing `Graph.weightedLaplacian` to unit edge weights. -/
noncomputable def lapMatrix (G : Graph α β) : Matrix V(G) V(G) ℝ :=
  G.weightedLaplacian (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `Graph.lapMatrix`. -/
theorem lapMatrix_def (G : Graph α β) :
    G.lapMatrix = G.weightedLaplacian (fun _ ↦ (1 : ℝ)) := rfl

/-- The combinatorial graph Laplacian `G.lapMatrix` is symmetric. -/
theorem isSymm_lapMatrix (G : Graph α β) : G.lapMatrix.IsSymm := by
  ext x y; exact G.weightedLaplacian_symm (fun _ ↦ (1 : ℝ)) y x

/-- The combinatorial graph Laplacian `G.lapMatrix` is Hermitian. -/
theorem isHermitian_lapMatrix (G : Graph α β) : G.lapMatrix.IsHermitian :=
  G.isSymm_lapMatrix

private lemma finsum_edge_indicator_ite_one (G : Graph α β) (P : β → Prop) :
    (∑ᶠ e : β, E(G).indicator (fun e ↦ @ite ℝ (P e) (Classical.propDecidable _) 1 0) e) =
      ({e ∈ E(G) | P e}.ncard : ℝ) := by
  let S : Set β := {e ∈ E(G) | P e}
  have hfn :
      (fun e : β ↦ E(G).indicator (fun e ↦ @ite ℝ (P e) (Classical.propDecidable _) 1 0) e) =
        S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext e; by_cases he : e ∈ E(G) <;> by_cases hp : P e <;> simp [S, he, hp]
  rw [hfn]
  by_cases hS : S.Finite
  · rw [← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, nsmul_eq_mul,
      mul_one, Set.ncard_eq_toFinset_card S hS]
  · rw [Set.Infinite.ncard hS, Nat.cast_zero]
    apply finsum_of_infinite_support
    have hsupp : Function.support (S.indicator fun _ : β ↦ (1 : ℝ)) = S := by
      ext e; simp [Function.mem_support]
    simpa [hsupp] using hS

/-- Each diagonal entry `G.lapMatrix x x` equals the number of nonloop edges incident with `x`. -/
@[simp, grind =]
theorem lapMatrix_apply_self (G : Graph α β) (x : V(G)) :
    G.lapMatrix x x = (G.nonloopIncidenceCount x.val : ℝ) := by
  rw [lapMatrix_def, G.weightedLaplacian_apply_self, finsum_mem_def, finsum_edge_indicator_ite_one]
  have hset : {e ∈ E(G) | G.IsNonloopAt e x.val} = G.incidenceSet x.val \ G.loopSet x.val := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_incidenceSet, mem_loopSet]
    refine ⟨fun ⟨_, y, hyx, h⟩ ↦ ⟨h.inc_left, fun hl ↦ hyx (h.right_unique hl)⟩, ?_⟩
    rintro ⟨⟨y, h⟩, hnl⟩; exact ⟨h.edge_mem, y, fun hyx ↦ hnl (hyx ▸ h), h⟩
  rw [hset, ← G.nonloopIncidenceCount_def x.val]

/-- On a loopless multigraph, each diagonal entry `G.lapMatrix x x` equals `G.incidenceCount x.1`.
-/
theorem lapMatrix_apply_self_of_loopless (G : Graph α β) [G.Loopless] (x : V(G)) :
    G.lapMatrix x x = (G.incidenceCount x.val : ℝ) := by
  rw [lapMatrix_apply_self, nonloopIncidenceCount_eq_incidenceCount]

/-- Each off-diagonal entry `G.lapMatrix x y` (`x ≠ y`) equals minus the number of edges linking
`x` and `y`. -/
theorem lapMatrix_apply_of_ne (G : Graph α β) {x y : V(G)} (hxy : x ≠ y) :
    G.lapMatrix x y = -({e | G.IsLink e x.val y.val}.ncard : ℝ) := by
  rw [lapMatrix_def, G.weightedLaplacian_apply_of_ne _ hxy, finsum_mem_def,
    finsum_edge_indicator_ite_one]
  congr 3; exact Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩

/-- Action of `G.lapMatrix` on a vertex vector `x : V(G) → ℝ`: at each vertex `v`,
`(G.lapMatrix *ᵥ x) v` sums `edgeMultiplicity * (x v - x u)` over all `u : V(G)`. -/
theorem lapMatrix_mulVec_apply (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (x : V(G) → ℝ) (v : V(G)) :
    (G.lapMatrix *ᵥ x) v =
      ∑ u : V(G), ({e | G.IsLink e v.val u.val}.ncard : ℝ) * (x v - x u) := by
  rw [lapMatrix_def, ← G.resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian _
      (fun _ _ ↦ zero_le_one) x v, ElectricalNetwork.ResistorNetwork.netCurrent_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hvu : v = u
  · subst hvu; simp
  · rw [G.resistorNetwork_conductance_of_ne _ _ hvu, finsum_mem_def,
      finsum_edge_indicator_ite_one]
    congr 3; exact Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩

/-- Vertex-pair form of the Laplacian quadratic form:
`x ⬝ᵥ (G.lapMatrix *ᵥ x) = (1 / 2 : ℝ) * ∑ u : V(G), ∑ v : V(G), m(u, v) * (x u - x v) ^ 2`. -/
theorem dotProduct_lapMatrix_mulVec_eq_sum_pairs (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (x : V(G) → ℝ) :
    x ⬝ᵥ (G.lapMatrix *ᵥ x) =
      (1 / 2 : ℝ) *
        ∑ u : V(G), ∑ v : V(G), ({e | G.IsLink e u.val v.val}.ncard : ℝ) * (x u - x v) ^ 2 := by
  let m : V(G) → V(G) → ℝ := fun u v ↦ ({e | G.IsLink e u.val v.val}.ncard : ℝ)
  have hm_symm : ∀ u v : V(G), m u v = m v u := fun u v ↦ by
    dsimp [m]; congr 2; ext e; exact G.isLink_comm
  have h1 : x ⬝ᵥ (G.lapMatrix *ᵥ x) = ∑ u : V(G), ∑ v : V(G), m u v * (x u ^ 2 - x u * x v) := by
    rw [dotProduct]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.lapMatrix_mulVec_apply x u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by dsimp [m]; ring
  have h2 : ∑ u : V(G), ∑ v : V(G), m u v * (x v ^ 2 - x v * x u) =
      ∑ u : V(G), ∑ v : V(G), m u v * (x u ^ 2 - x u * x v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [hm_symm v u]
  have hsum :
      (∑ u : V(G), ∑ v : V(G), m u v * (x u ^ 2 - x u * x v)) +
        (∑ u : V(G), ∑ v : V(G), m u v * (x v ^ 2 - x v * x u)) =
      ∑ u : V(G), ∑ v : V(G), m u v * (x u - x v) ^ 2 := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- Quadratic form of `G.lapMatrix`: `x ⬝ᵥ (G.lapMatrix *ᵥ x)` equals the sum of squared endpoint
differences `(x u - x v) ^ 2` over all edges `e : E(G)`. -/
theorem dotProduct_lapMatrix_mulVec_eq (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (x : V(G) → ℝ) :
    x ⬝ᵥ (G.lapMatrix *ᵥ x) =
      ∑ᶠ e : E(G), (G.edgeEnds e).lift
        ⟨fun u v : V(G) ↦ (x u - x v) ^ 2, fun u v ↦ by ring⟩ := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let f : E(G) → ℝ := fun e ↦
    (G.edgeEnds e).lift ⟨fun u v : V(G) ↦ (x u - x v) ^ 2, fun u v ↦ by ring⟩
  rw [finsum_eq_sum_of_fintype, G.dotProduct_lapMatrix_mulVec_eq_sum_pairs]
  have hcard : ∀ u v : V(G), ({e | G.IsLink e u.val v.val}.ncard : ℝ) * (x u - x v) ^ 2 =
      ∑ e : E(G), if G.IsLink e.val u.val v.val then f e else 0 := fun u v ↦ by
    have hterm : ∀ e : E(G), (if G.IsLink e.val u.val v.val then f e else 0) =
        (if G.IsLink e.val u.val v.val then (1 : ℝ) else 0) * (x u - x v) ^ 2 := fun e ↦ by
      by_cases hlk : G.IsLink e.val u.val v.val
      · simp [f, hlk, (G.edgeEnds_eq_iff_isLink e u v).2 hlk]
      · simp [hlk]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_boole]; congr 2
    let S : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.IsLink e.val u.val v.val
    change {e | G.IsLink e u.val v.val}.ncard = (S.card : ℕ); rw [← Set.ncard_coe_finset S]
    exact Set.ncard_congr (fun e he ↦ ⟨e, he.edge_mem⟩)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2, Subtype.eta e e.property⟩)
  have hswap : ∀ e : E(G),
      (∑ u : V(G), ∑ v : V(G), if G.IsLink e.val u.val v.val then f e else 0) = 2 * f e :=
          fun e ↦ by
    induction h : G.edgeEnds e using Sym2.ind with
    | _ a b =>
      have hab : G.IsLink e.val a.val b.val := (G.edgeEnds_eq_iff_isLink e a b).1 h
      have hfe : f e = (x a - x b) ^ 2 := by simp [f, h]
      by_cases hloop : a = b
      · subst hloop; simp [hfe]
      · have hiff : ∀ u v : V(G), G.IsLink e.val u.val v.val ↔
          (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
          intro u v; simp only [Subtype.ext_iff]
          exact ⟨fun hl ↦ hl.eq_and_eq_or_eq_and_eq hab,
            by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> [exact hab; exact hab.symm]⟩
        rw [(Fintype.sum_prod_type fun p : V(G) × V(G) ↦
          if G.IsLink e.val p.1.val p.2.val then f e else 0).symm]
        let P : Finset (V(G) × V(G)) :=
          Finset.univ.filter fun p : V(G) × V(G) ↦ G.IsLink e.val p.1.val p.2.val
        have hP : P = {(a, b), (b, a)} := by ext ⟨u, v⟩; simp [P, hiff]
        rw [show (∑ p : V(G) × V(G), if G.IsLink e.val p.1.val p.2.val then f e else 0) =
          ∑ _p ∈ P, f e from (Finset.sum_filter _ _).symm, hP,
          Finset.sum_pair (fun h ↦ hloop (congrArg Prod.fst h))]; ring
  have hcomm1 :
      (∑ u : V(G), ∑ v : V(G), ∑ e : E(G), if G.IsLink e.val u.val v.val then f e else 0) =
        ∑ u : V(G), ∑ e : E(G), ∑ v : V(G), if G.IsLink e.val u.val v.val then f e else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [hcard]; rw [hcomm1, Finset.sum_comm]; simp_rw [hswap, ← Finset.mul_sum]; ring

/-- The combinatorial graph Laplacian `G.lapMatrix` of any finite multigraph is positive
semidefinite. -/
theorem posSemidef_lapMatrix (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    G.lapMatrix.PosSemidef := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg G.isHermitian_lapMatrix fun x ↦ ?_
  rw [star_trivial, G.dotProduct_lapMatrix_mulVec_eq_sum_pairs]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
    positivity)

/-- The constant vector `1 : V(G) → ℝ` lies in the kernel of `G.lapMatrix`. -/
@[simp]
theorem lapMatrix_mulVec_one (G : Graph α β) [Fintype V(G)] [Finite E(G)] :
    G.lapMatrix *ᵥ (1 : V(G) → ℝ) = 0 := by
  ext v; rw [G.lapMatrix_mulVec_apply]; simp

/-- On a finite connected multigraph `G`, a vector `x : V(G) → ℝ` satisfies `G.lapMatrix *ᵥ x = 0`
if and only if `x` is constant across all vertices of `G`. -/
theorem lapMatrix_mulVec_eq_zero_iff_const (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) (x : V(G) → ℝ) :
    G.lapMatrix *ᵥ x = 0 ↔ ∀ u v : V(G), x u = x v := by
  let N := G.resistorNetwork (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  have hN_conn : N.Connected :=
    (G.resistorNetwork_connected_iff_of_pos (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)).2 hG
  rw [funext_iff]
  simp_rw [Pi.zero_apply, lapMatrix_def,
    ← G.resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian _ (fun _ _ ↦ zero_le_one) x]
  rw [N.netCurrent_eq_zero_iff_const_of_connected hN_conn]
  refine ⟨fun ⟨c, hc⟩ u v ↦ by rw [hc u, hc v], fun hconst ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := hG.nonempty
  exact ⟨x ⟨v₀, hv₀⟩, fun v ↦ hconst v ⟨v₀, hv₀⟩⟩

end LaplacianMatrix

/-! ### 2. Isomorphism Invariance, Laplacian Polynomial, and Isospectrality -/

section LaplacianPolyAndIsospectral

/-- A multigraph isomorphism `φ : G₁.Iso G₂` preserves every entry of the combinatorial Laplacian
matrix. -/
theorem Iso.lapMatrix_apply {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (φ : G₁.Iso G₂) (x y : V(G₁)) :
    G₂.lapMatrix (φ.vertexEquiv x) (φ.vertexEquiv y) = G₁.lapMatrix x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [lapMatrix_apply_self, lapMatrix_apply_self, nonloopIncidenceCount_def,
      nonloopIncidenceCount_def]; congr 1
    refine Set.ncard_congr
      (fun e (he : e ∈ G₂.incidenceSet (φ.vertexEquiv x).val \ G₂.loopSet (φ.vertexEquiv x).val) ↦
        (φ.edgeEquiv.symm ⟨e, he.1.edge_mem⟩).val)
      (fun e ⟨⟨z, hz⟩, hnloop⟩ ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (φ.edgeEquiv.symm.injective (Subtype.ext h)))
      (fun e ⟨⟨z, hz⟩, hnloop⟩ ↦ ?_)
    · have hz' : G₁.IsLink (φ.edgeEquiv.symm ⟨e, hz.edge_mem⟩).val x.val
          (φ.vertexEquiv.symm ⟨z, hz.right_mem⟩).val := by
        simpa using (φ.symm.map_isLink_iff ⟨e, hz.edge_mem⟩ (φ.vertexEquiv x)
          ⟨z, hz.right_mem⟩).2 hz
      refine ⟨hz'.inc_left, fun hloop ↦ hnloop ?_⟩
      change G₂.IsLink e (φ.vertexEquiv x).val (φ.vertexEquiv x).val
      simpa using (φ.map_isLink_iff (φ.edgeEquiv.symm ⟨e, hz.edge_mem⟩) x x).2 hloop
    · have hz' : G₂.IsLink (φ.edgeEquiv ⟨e, hz.edge_mem⟩).val (φ.vertexEquiv x).val
          (φ.vertexEquiv ⟨z, hz.right_mem⟩).val :=
        (φ.map_isLink_iff ⟨e, hz.edge_mem⟩ x ⟨z, hz.right_mem⟩).2 hz
      refine ⟨(φ.edgeEquiv ⟨e, hz.edge_mem⟩).val, ⟨hz'.inc_left, fun hloop ↦ hnloop ?_⟩, by simp⟩
      change G₁.IsLink e x.val x.val; exact (φ.map_isLink_iff ⟨e, hz.edge_mem⟩ x x).1 hloop
  · have hxy' : φ.vertexEquiv x ≠ φ.vertexEquiv y := φ.vertexEquiv.injective.ne hxy
    rw [lapMatrix_apply_of_ne G₂ hxy', lapMatrix_apply_of_ne G₁ hxy]; congr 2
    refine Set.ncard_congr
      (fun e (he : e ∈ {e | G₂.IsLink e (φ.vertexEquiv x).val (φ.vertexEquiv y).val}) ↦
        (φ.edgeEquiv.symm ⟨e, he.edge_mem⟩).val)
      (fun e he ↦ by
        simpa using (φ.symm.map_isLink_iff ⟨e, he.edge_mem⟩ (φ.vertexEquiv x)
          (φ.vertexEquiv y)).2 he)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (φ.edgeEquiv.symm.injective (Subtype.ext h)))
      (fun e he ↦ ⟨(φ.edgeEquiv ⟨e, he.edge_mem⟩).val,
        (φ.map_isLink_iff ⟨e, he.edge_mem⟩ x y).2 he, by simp⟩)

/-- Conjugating `G₁.lapMatrix` by the vertex equivalence of `φ : G₁.Iso G₂` yields `G₂.lapMatrix`.
-/
theorem Iso.reindex_lapMatrix {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (φ : G₁.Iso G₂) :
    G₁.lapMatrix.reindex φ.vertexEquiv φ.vertexEquiv = G₂.lapMatrix := by
  ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h := φ.lapMatrix_apply (φ.vertexEquiv.symm x) (φ.vertexEquiv.symm y); simpa using h.symm

/-- Isomorphic finite multigraphs have equal Laplacian characteristic polynomials. -/
theorem Iso.charpoly_lapMatrix_eq {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [Fintype V(G₁)] [DecidableEq V(G₁)] [Fintype V(G₂)] [DecidableEq V(G₂)]
    (φ : G₁.Iso G₂) :
    G₁.lapMatrix.charpoly = G₂.lapMatrix.charpoly := by
  rw [← φ.reindex_lapMatrix, Matrix.charpoly_reindex]

/-- Compatibility alias for `Graph.Iso.charpoly_lapMatrix_eq`. -/
theorem Iso.lapMatrix_conj {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [Fintype V(G₁)] [DecidableEq V(G₁)] [Fintype V(G₂)] [DecidableEq V(G₂)]
    (φ : G₁.Iso G₂) :
    G₁.lapMatrix.charpoly = G₂.lapMatrix.charpoly :=
  φ.charpoly_lapMatrix_eq

variable {α : Type u} {β : Type v}

/-- The signed Laplacian characteristic polynomial
`det (G.lapMatrix.map Polynomial.C - Polynomial.X • 1)` of a finite multigraph `G`, defined without
requiring a `DecidableEq V(G)` typeclass binder. -/
noncomputable def laplacianPoly (G : Graph α β) [Fintype V(G)] : ℝ[X] :=
  @Matrix.det V(G) (Classical.decEq V(G)) _ ℝ[X] _
    (G.lapMatrix.map Polynomial.C -
      @Matrix.scalar ℝ[X] _ V(G) (Classical.decEq V(G)) _ Polynomial.X)

/-- Definitional unfolding of `Graph.laplacianPoly`. -/
theorem laplacianPoly_def (G : Graph α β) [Fintype V(G)] :
    G.laplacianPoly =
      @Matrix.det V(G) (Classical.decEq V(G)) _ ℝ[X] _
        (G.lapMatrix.map Polynomial.C -
          @Matrix.scalar ℝ[X] _ V(G) (Classical.decEq V(G)) _ Polynomial.X) := rfl

/-- Over any `DecidableEq V(G)` instance, `G.laplacianPoly` differs from `G.lapMatrix.charpoly`
by the sign `(-1 : ℝ[X]) ^ Fintype.card V(G)`. -/
theorem laplacianPoly_eq_neg_one_pow_mul_charpoly (G : Graph α β) [Fintype V(G)]
    [DecidableEq V(G)] :
    G.laplacianPoly = (-1 : ℝ[X]) ^ Fintype.card V(G) * G.lapMatrix.charpoly := by
  have hdec : (Classical.decEq V(G)) = ‹DecidableEq V(G)› := Subsingleton.elim _ _
  have hmat :
      G.lapMatrix.map Polynomial.C - Matrix.scalar V(G) (Polynomial.X : ℝ[X]) =
        -G.lapMatrix.charmatrix := by
    rw [Matrix.charmatrix]
    exact (neg_sub _ _).symm
  rw [laplacianPoly_def, hdec, hmat, Matrix.det_neg, Matrix.charpoly]

/-- Inverse sign relation expressing `G.lapMatrix.charpoly` in terms of `G.laplacianPoly`. -/
theorem charpoly_lapMatrix_eq_neg_one_pow_mul_laplacianPoly (G : Graph α β) [Fintype V(G)]
    [DecidableEq V(G)] :
    G.lapMatrix.charpoly = (-1 : ℝ[X]) ^ Fintype.card V(G) * G.laplacianPoly := by
  rw [laplacianPoly_eq_neg_one_pow_mul_charpoly, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- The degree of `G.laplacianPoly` equals `Fintype.card V(G)`. -/
theorem natDegree_laplacianPoly (G : Graph α β) [Fintype V(G)] :
    G.laplacianPoly.natDegree = Fintype.card V(G) := by
  classical
  rw [laplacianPoly_eq_neg_one_pow_mul_charpoly]
  have hneg : (-1 : ℝ[X]) ^ Fintype.card V(G) = Polynomial.C ((-1 : ℝ) ^ Fintype.card V(G)) := by
    simp
  rw [hneg, Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num)),
    Matrix.charpoly_natDegree_eq_dim]

/-- Isomorphic finite multigraphs have equal Laplacian polynomials. -/
theorem Iso.laplacianPoly_eq {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} [Fintype V(G₁)] [Fintype V(G₂)] (φ : G₁.Iso G₂) :
    G₁.laplacianPoly = G₂.laplacianPoly := by
  classical
  rw [laplacianPoly_eq_neg_one_pow_mul_charpoly, laplacianPoly_eq_neg_one_pow_mul_charpoly,
    Fintype.card_congr φ.vertexEquiv, φ.charpoly_lapMatrix_eq]

/-- Two finite multigraphs `G₁` and `G₂` are **isospectral** (`Graph.Isospectral`) when their
Laplacian polynomials coincide. -/
def Isospectral {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (G₁ : Graph α₁ β₁) [Fintype V(G₁)] (G₂ : Graph α₂ β₂) [Fintype V(G₂)] : Prop :=
  G₁.laplacianPoly = G₂.laplacianPoly

/-- Definitional unfolding of `Graph.Isospectral`. -/
theorem isospectral_def {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (G₁ : Graph α₁ β₁) [Fintype V(G₁)] (G₂ : Graph α₂ β₂) [Fintype V(G₂)] :
    G₁.Isospectral G₂ ↔ G₁.laplacianPoly = G₂.laplacianPoly := Iff.rfl

/-- Isospectral finite multigraphs have the same number of vertices. -/
theorem Isospectral.card_vertexSet_eq {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    (h : G₁.Isospectral G₂) :
    Fintype.card V(G₁) = Fintype.card V(G₂) := by
  rw [← G₁.natDegree_laplacianPoly, ← G₂.natDegree_laplacianPoly, (G₁.isospectral_def G₂).mp h]

/-- Over any `DecidableEq` instances, two finite multigraphs are isospectral if and only if their
Laplacian characteristic polynomials coincide. -/
theorem isospectral_iff_charpoly_eq {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (G₁ : Graph α₁ β₁) [Fintype V(G₁)] [DecidableEq V(G₁)]
    (G₂ : Graph α₂ β₂) [Fintype V(G₂)] [DecidableEq V(G₂)] :
    G₁.Isospectral G₂ ↔ G₁.lapMatrix.charpoly = G₂.lapMatrix.charpoly := by
  constructor
  · intro h
    rw [charpoly_lapMatrix_eq_neg_one_pow_mul_laplacianPoly,
      charpoly_lapMatrix_eq_neg_one_pow_mul_laplacianPoly, h.card_vertexSet_eq,
      (G₁.isospectral_def G₂).mp h]
  · intro h
    have hcard : Fintype.card V(G₁) = Fintype.card V(G₂) := by
      simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h
    rw [isospectral_def, laplacianPoly_eq_neg_one_pow_mul_charpoly,
      laplacianPoly_eq_neg_one_pow_mul_charpoly, hcard, h]

/-- Reflexivity of `Graph.Isospectral`. -/
theorem Isospectral.refl (G : Graph α β) [Fintype V(G)] : G.Isospectral G := rfl

/-- Symmetry of `Graph.Isospectral`. -/
@[symm]
theorem Isospectral.symm {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    (h : G₁.Isospectral G₂) : G₂.Isospectral G₁ :=
  Eq.symm h

/-- Transitivity of `Graph.Isospectral`. -/
@[trans]
theorem Isospectral.trans {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {α₃ : Type u₃} {β₃ : Type v₃}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    {G₃ : Graph α₃ β₃} [Fintype V(G₃)]
    (h₁₂ : G₁.Isospectral G₂) (h₂₃ : G₂.Isospectral G₃) : G₁.Isospectral G₃ :=
  Eq.trans h₁₂ h₂₃

/-- Isomorphic finite multigraphs are isospectral. -/
theorem Iso.isospectral {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    (φ : G₁.Iso G₂) : G₁.Isospectral G₂ :=
  φ.laplacianPoly_eq

end LaplacianPolyAndIsospectral

/-! ### 3. Ascending Laplacian Eigenvalues and Algebraic Connectivity -/

section AscendingSpectrum

variable {α : Type u} {β : Type v}

/-- The `i`-th ascending eigenvalue `0 = μ₀ ≤ μ₁ ≤ ... ≤ μ_{n-1}` of the combinatorial Laplacian
`G.lapMatrix` of a finite multigraph `G`. -/
noncomputable def ascLapEigenvalue (G : Graph α β) [Fintype V(G)]
    (i : Fin (Fintype.card V(G))) : ℝ :=
  let _ := Classical.decEq V(G)
  G.isHermitian_lapMatrix.eigenvalues₀ i.rev

/-- Definitional unfolding of `Graph.ascLapEigenvalue`. -/
theorem ascLapEigenvalue_def (G : Graph α β) [Fintype V(G)]
    (i : Fin (Fintype.card V(G))) :
    G.ascLapEigenvalue i =
      let _ := Classical.decEq V(G)
      G.isHermitian_lapMatrix.eigenvalues₀ i.rev := rfl

/-- Over any `DecidableEq V(G)` instance, `G.ascLapEigenvalue i` equals
`G.isHermitian_lapMatrix.eigenvalues₀ i.rev`. -/
theorem ascLapEigenvalue_eq_eigenvalues₀_rev (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)]
    (i : Fin (Fintype.card V(G))) :
    G.ascLapEigenvalue i = G.isHermitian_lapMatrix.eigenvalues₀ i.rev := by
  have hdec : (Classical.decEq V(G)) = ‹DecidableEq V(G)› := Subsingleton.elim _ _
  rw [ascLapEigenvalue_def]; dsimp only; rw [hdec]

/-- The ascending Laplacian eigenvalues `G.ascLapEigenvalue` are monotone (`Monotone`). -/
theorem ascLapEigenvalue_mono (G : Graph α β) [Fintype V(G)] :
    Monotone G.ascLapEigenvalue := by
  classical
  intro i j hij
  rw [ascLapEigenvalue_eq_eigenvalues₀_rev, ascLapEigenvalue_eq_eigenvalues₀_rev]
  exact G.isHermitian_lapMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ascending Laplacian eigenvalue of a finite multigraph is nonnegative. -/
theorem ascLapEigenvalue_nonneg (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (i : Fin (Fintype.card V(G))) :
    0 ≤ G.ascLapEigenvalue i := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))
  have hmem : G.ascLapEigenvalue i = G.isHermitian_lapMatrix.eigenvalues (e i.rev) := by
    simp [ascLapEigenvalue_eq_eigenvalues₀_rev, Matrix.IsHermitian.eigenvalues, e]
  rw [hmem]; exact G.posSemidef_lapMatrix.eigenvalues_nonneg (e i.rev)

/-- On any finite multigraph with nonempty vertex set, the smallest Laplacian eigenvalue is `0`. -/
theorem ascLapEigenvalue_zero (G : Graph α β) [Fintype V(G)] [Finite E(G)] [Nonempty V(G)] :
    G.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  let hL := G.isHermitian_lapMatrix
  have hnonneg := G.ascLapEigenvalue_nonneg ⟨0, Fintype.card_pos⟩
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V(G))
  have hdet0 : G.lapMatrix.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := v₀)
      G.lapMatrix_mulVec_one (mem_nonZeroDivisors_of_ne_zero one_ne_zero)
  rw [hL.det_eq_prod_eigenvalues] at hdet0
  obtain ⟨v, _, hv0⟩ := Finset.prod_eq_zero_iff.mp hdet0
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))).symm v
  have hk0 : G.ascLapEigenvalue k.rev = 0 := by
    rw [ascLapEigenvalue_eq_eigenvalues₀_rev, Fin.rev_rev]; exact hv0
  have hle : G.ascLapEigenvalue ⟨0, Fintype.card_pos⟩ ≤ G.ascLapEigenvalue k.rev :=
    G.ascLapEigenvalue_mono (by simp)
  linarith

/-- On a finite connected multigraph `G`, every ascending Laplacian eigenvalue
`G.ascLapEigenvalue i` with `0 < i.val` is strictly positive. -/
theorem ascLapEigenvalue_pos_of_connected (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) {i : Fin (Fintype.card V(G))} (hi : 0 < i.val) :
    0 < G.ascLapEigenvalue i := by
  classical
  have hnonneg := G.ascLapEigenvalue_nonneg i
  by_contra hnp
  have hi0 : G.ascLapEigenvalue i = 0 := le_antisymm (not_lt.mp hnp) hnonneg
  let i₀ : Fin (Fintype.card V(G)) := ⟨0, lt_trans hi i.isLt⟩
  obtain ⟨v₀, hv₀⟩ := hG.nonempty
  let w₀ : V(G) := ⟨v₀, hv₀⟩
  have hi₀0 : G.ascLapEigenvalue i₀ = 0 := @ascLapEigenvalue_zero _ _ G _ _ ⟨w₀⟩
  let hL := G.isHermitian_lapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))
  let B := hL.eigenvectorBasis
  have hu_const : ∀ j : Fin (Fintype.card V(G)), G.ascLapEigenvalue j = 0 →
      ∀ u v : V(G), B (e j.rev) u = B (e j.rev) v := fun j hj0 ↦ by
    refine (G.lapMatrix_mulVec_eq_zero_iff_const hG ⇑(B (e j.rev))).mp ?_
    have h := hL.mulVec_eigenvectorBasis (e j.rev)
    have hlam : hL.eigenvalues (e j.rev) = 0 := by
      simpa [Matrix.IsHermitian.eigenvalues, e, ← ascLapEigenvalue_eq_eigenvalues₀_rev] using hj0
    rwa [hlam, zero_smul] at h
  have hne_idx : e i₀.rev ≠ e i.rev := fun h ↦ by
    have hval := congrArg Fin.val (Fin.rev_inj.mp (e.injective h))
    simp [i₀] at hval; omega
  have horth : ⟪B (e i₀.rev), B (e i.rev)⟫_ℝ = 0 := B.orthonormal.2 hne_idx
  rw [PiLp.inner_apply] at horth
  have hsum_orth : (Fintype.card V(G) : ℝ) * (B (e i.rev) w₀ * B (e i₀.rev) w₀) = 0 := by
    simp only [RCLike.inner_apply, conj_trivial] at horth
    have h1 : (∑ _x : V(G), B (e i.rev) w₀ * B (e i₀.rev) w₀) =
        (Fintype.card V(G) : ℝ) * (B (e i.rev) w₀ * B (e i₀.rev) w₀) := by simp
    rw [← h1, ← horth]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [hu_const i₀ hi₀0 x w₀, hu_const i hi0 x w₀]
  have hcard_ne : (Fintype.card V(G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero_absurd : ∀ j : Fin (Fintype.card V(G)), (∀ x : V(G), B (e j.rev) x = 0) → False :=
    fun j hj ↦ by
      have hnorm : ⟪B (e j.rev), B (e j.rev)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, B.orthonormal.1 (e j.rev), one_pow]
      rw [PiLp.inner_apply] at hnorm
      have hz : (∑ x : V(G), ⟪B (e j.rev) x, B (e j.rev) x⟫_ℝ) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hj x, inner_zero_left]
      linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsum_orth).resolve_left hcard_ne) with hc | hc
  · exact hzero_absurd i fun x ↦ (hu_const i hi0 x w₀).trans hc
  · exact hzero_absurd i₀ fun x ↦ (hu_const i₀ hi₀0 x w₀).trans hc

/-- Factorization of `G.lapMatrix.charpoly` into linear factors over `G.ascLapEigenvalue`. -/
theorem charpoly_lapMatrix_eq_prod_ascLapEigenvalue (G : Graph α β)
    [Fintype V(G)] [DecidableEq V(G)] :
    G.lapMatrix.charpoly =
      ∏ i : Fin (Fintype.card V(G)), (Polynomial.X - Polynomial.C (G.ascLapEigenvalue i)) := by
  let hL := G.isHermitian_lapMatrix; rw [hL.charpoly_eq]
  let e : Fin (Fintype.card V(G)) ≃ V(G) :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G))))
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  simp only [RCLike.ofReal_real_eq_id, id_eq, e, Equiv.trans_apply,
    Fin.revPerm_apply, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply,
    ascLapEigenvalue_eq_eigenvalues₀_rev]

/-- Isospectral finite multigraphs have identical ascending Laplacian eigenvalues at every index. -/
theorem Isospectral.ascLapEigenvalue_eq {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    (h : G₁.Isospectral G₂) {k : ℕ}
    (hk₁ : k < Fintype.card V(G₁)) (hk₂ : k < Fintype.card V(G₂)) :
    G₁.ascLapEigenvalue ⟨k, hk₁⟩ = G₂.ascLapEigenvalue ⟨k, hk₂⟩ := by
  classical
  have hcard : Fintype.card V(G₁) = Fintype.card V(G₂) := h.card_vertexSet_eq
  have hlist :
      List.ofFn G₁.isHermitian_lapMatrix.eigenvalues₀ =
        List.ofFn G₂.isHermitian_lapMatrix.eigenvalues₀ := by
    rw [← G₁.isHermitian_lapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      ← G₂.isHermitian_lapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      (isospectral_iff_charpoly_eq G₁ G₂).mp h]
  set m : ℕ := Fintype.card V(G₁) - 1 - k
  have hm₁ : m < Fintype.card V(G₁) := by omega
  have hm₂ : m < Fintype.card V(G₂) := by omega
  rw [ascLapEigenvalue_eq_eigenvalues₀_rev, ascLapEigenvalue_eq_eigenvalues₀_rev,
    show (⟨k, hk₁⟩ : Fin (Fintype.card V(G₁))).rev = ⟨m, hm₁⟩ from
      Fin.ext (by simp [m]; omega),
    show (⟨k, hk₂⟩ : Fin (Fintype.card V(G₂))).rev = ⟨m, hm₂⟩ from
      Fin.ext (by simp [m, hcard]; omega),
    ← List.getElem_ofFn (f := G₁.isHermitian_lapMatrix.eigenvalues₀) (i := m)
      (by rw [List.length_ofFn]; exact hm₁),
    ← List.getElem_ofFn (f := G₂.isHermitian_lapMatrix.eigenvalues₀) (i := m)
      (by rw [List.length_ofFn]; exact hm₂)]
  congr 1

/-- The algebraic connectivity (Fiedler value) of a finite multigraph `G`, defined as the second
smallest Laplacian eigenvalue `G.ascLapEigenvalue ⟨1, h⟩` when `1 < Fintype.card V(G)` and `0`
otherwise. -/
noncomputable def algebraicConnectivity (G : Graph α β) [Fintype V(G)] : ℝ :=
  if h : 1 < Fintype.card V(G) then G.ascLapEigenvalue ⟨1, h⟩ else 0

/-- Definitional unfolding of `Graph.algebraicConnectivity`. -/
theorem algebraicConnectivity_def (G : Graph α β) [Fintype V(G)] :
    G.algebraicConnectivity =
      if h : 1 < Fintype.card V(G) then G.ascLapEigenvalue ⟨1, h⟩ else 0 := rfl

/-- The algebraic connectivity of any finite multigraph is nonnegative. -/
theorem algebraicConnectivity_nonneg (G : Graph α β) [Fintype V(G)] [Finite E(G)] :
    0 ≤ G.algebraicConnectivity := by
  rw [algebraicConnectivity_def]; split_ifs
  · exact G.ascLapEigenvalue_nonneg _
  · exact le_rfl

/-- On any finite connected multigraph with at least two vertices, `G.algebraicConnectivity` is
strictly positive. -/
theorem algebraicConnectivity_pos_of_connected (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V(G)) :
    0 < G.algebraicConnectivity := by
  rw [algebraicConnectivity_def]; split_ifs with h1
  · exact G.ascLapEigenvalue_pos_of_connected hG (by simp)
  · omega

/-- Isospectral finite multigraphs have equal algebraic connectivity. -/
theorem Isospectral.algebraicConnectivity_eq {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    (h : G₁.Isospectral G₂) :
    G₁.algebraicConnectivity = G₂.algebraicConnectivity := by
  have hcard := h.card_vertexSet_eq
  rw [algebraicConnectivity_def, algebraicConnectivity_def]
  split_ifs with h1 h2 h2
  · exact h.ascLapEigenvalue_eq h1 h2
  · omega
  · omega
  · rfl

/-- Isomorphic finite multigraphs have equal algebraic connectivity. -/
theorem Iso.algebraicConnectivity_eq {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    (φ : G₁.Iso G₂) :
    G₁.algebraicConnectivity = G₂.algebraicConnectivity :=
  φ.isospectral.algebraicConnectivity_eq

private lemma charpoly_matrix_eq_prod_of_orthonormalBasis
    {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A : Matrix n n ℝ) (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ n))
    (lam : ι → ℝ) (hBeig : ∀ i : ι, A *ᵥ ⇑(B i) = lam i • ⇑(B i)) :
    A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) := by
  have hcard : Fintype.card ι = Fintype.card n := by
    simpa using (Module.finrank_eq_card_basis B.toBasis).symm
  let e := Fintype.equivOfCardEq hcard; let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ n) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
        (EuclideanSpace.basisFun n ℝ).toBasis T = A := by
    ext x y; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]; exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  rw [show A.charpoly = T.charpoly from by rw [← hT_std, LinearMap.charpoly_toMatrix],
    show T.charpoly = (Matrix.diagonal (lam ∘ e.symm)).charpoly from by
      rw [← hT_B', LinearMap.charpoly_toMatrix], Matrix.charpoly_diagonal]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

private lemma roots_prod_X_sub_C {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (f i))).roots = Multiset.map f Finset.univ.val := by
  rw [Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Given an orthonormal basis `B` of eigenvectors of `G.lapMatrix` with eigenvalues `lam : ι → ℝ`,
the characteristic polynomial `G.lapMatrix.charpoly` factors as `∏ i, (X - C (lam i))`. -/
theorem charpoly_lapMatrix_eq_prod_of_orthonormalBasis
    {ι : Type*} (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)] [Fintype ι]
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V(G))) (lam : ι → ℝ)
    (hBeig : ∀ i : ι, G.lapMatrix *ᵥ ⇑(B i) = lam i • ⇑(B i)) :
    G.lapMatrix.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) :=
  charpoly_matrix_eq_prod_of_orthonormalBasis G.lapMatrix B lam hBeig

/-- Spectral evaluation of `G.algebraicConnectivity` from any orthonormal eigenbasis `B` whose
eigenvalue at `i₀` is `0` and whose remaining eigenvalues are bounded below by `μ ≥ 0` and attain
`μ` at some `i₁ ≠ i₀`. -/
theorem algebraicConnectivity_eq_of_orthonormalBasis_of_nonneg
    {ι : Type*} (G : Graph α β) [Fintype V(G)] [Fintype ι]
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V(G))) (lam : ι → ℝ)
    (i₀ : ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (hBeig : ∀ i : ι, G.lapMatrix *ᵥ ⇑(B i) = lam i • ⇑(B i))
    (hi₀ : lam i₀ = 0)
    (hmin : ∀ i : ι, i ≠ i₀ → μ ≤ lam i)
    (hatt : ∃ i₁ : ι, i₁ ≠ i₀ ∧ lam i₁ = μ) :
    G.algebraicConnectivity = μ := by
  classical
  obtain ⟨i₁, hi₁_ne, hi₁_lam⟩ := hatt
  have hcard_eq : Fintype.card ι = Fintype.card V(G) := by
    simpa using (Module.finrank_eq_card_basis B.toBasis).symm
  have hcard_lt : 1 < Fintype.card V(G) :=
    hcard_eq ▸ Fintype.one_lt_card_iff.mpr ⟨i₁, i₀, hi₁_ne⟩
  rw [algebraicConnectivity_def]; split_ifs
  have hroots :
      Multiset.map G.ascLapEigenvalue Finset.univ.val = Multiset.map lam Finset.univ.val := by
    rw [← roots_prod_X_sub_C G.ascLapEigenvalue, ← roots_prod_X_sub_C lam,
      (G.charpoly_lapMatrix_eq_prod_ascLapEigenvalue).symm.trans
        (G.charpoly_lapMatrix_eq_prod_of_orthonormalBasis B lam hBeig)]
  have hcount : ∀ p : ℝ → Bool,
      (Finset.univ.filter fun j : Fin (Fintype.card V(G)) ↦ p (G.ascLapEigenvalue j)).card =
        (Finset.univ.filter fun i : ι ↦ p (lam i)).card := fun p ↦ by
    simp only [Finset.card_def, Finset.filter_val]
    simpa only [Multiset.countP_map, Function.comp_def] using
      congrArg (Multiset.countP (fun x : ℝ ↦ p x = true)) hroots
  have hle : G.ascLapEigenvalue ⟨1, hcard_lt⟩ ≤ μ := by
    have hge2 : 2 ≤ (Finset.univ.filter fun j : Fin (Fintype.card V(G)) ↦
        decide (G.ascLapEigenvalue j ≤ μ)).card :=
      (hcount (fun x ↦ decide (x ≤ μ))).symm ▸ by
        have hsub : {i₀, i₁} ⊆ Finset.univ.filter fun i : ι ↦ decide (lam i ≤ μ) := fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp [hi₀, hμ]
          · rw [Finset.mem_singleton.mp hi']; simp [hi₁_lam]
        simpa [Finset.card_pair hi₁_ne.symm] using Finset.card_le_card hsub
    by_contra hlt
    have hgt : μ < G.ascLapEigenvalue ⟨1, hcard_lt⟩ := not_le.mp hlt
    have hsub : (Finset.univ.filter fun j : Fin (Fintype.card V(G)) ↦
        decide (G.ascLapEigenvalue j ≤ μ)) ⊆ {⟨0, Nat.zero_lt_of_lt hcard_lt⟩} := fun j hj ↦ by
      rw [Finset.mem_singleton, Fin.ext_iff]; by_contra hj0
      have h1j : (⟨1, hcard_lt⟩ : Fin (Fintype.card V(G))) ≤ j :=
        Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr hj0)
      linarith [G.ascLapEigenvalue_mono h1j, show G.ascLapEigenvalue j ≤ μ from by
        simpa using (Finset.mem_filter.mp hj).2]
    have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  have hge : μ ≤ G.ascLapEigenvalue ⟨1, hcard_lt⟩ := by
    have hle1 : (Finset.univ.filter fun j : Fin (Fintype.card V(G)) ↦
        decide (G.ascLapEigenvalue j < μ)).card ≤ 1 :=
      (hcount (fun x ↦ decide (x < μ))).symm ▸ by
        have hsub : (Finset.univ.filter fun i : ι ↦ decide (lam i < μ)) ⊆ {i₀} := fun i hi ↦ by
          rw [Finset.mem_singleton]; by_contra hne
          linarith [hmin i hne, show lam i < μ from by simpa using (Finset.mem_filter.mp hi).2]
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    by_contra hlt
    have h1lt : G.ascLapEigenvalue ⟨1, hcard_lt⟩ < μ := not_le.mp hlt
    let j₀ : Fin (Fintype.card V(G)) := ⟨0, Nat.zero_lt_of_lt hcard_lt⟩
    let j₁ : Fin (Fintype.card V(G)) := ⟨1, hcard_lt⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [j₀, j₁] at hv
    have hj₀_lt : G.ascLapEigenvalue j₀ < μ :=
      lt_of_le_of_lt (G.ascLapEigenvalue_mono (by simp [Fin.le_def, j₀])) h1lt
    have hsub : {j₀, j₁} ⊆ Finset.univ.filter fun j : Fin (Fintype.card V(G)) ↦
        decide (G.ascLapEigenvalue j < μ) := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · simp [hj₀_lt]
      · rw [Finset.mem_singleton.mp hj']; simp [j₁, h1lt]
    have hge2 : 2 ≤ (Finset.univ.filter fun j : Fin (Fintype.card V(G)) ↦
        decide (G.ascLapEigenvalue j < μ)).card := by
      simpa [Finset.card_pair hj_ne] using Finset.card_le_card hsub
    omega
  exact le_antisymm hle hge

/-- Spectral evaluation of `G.algebraicConnectivity` on a finite-edge multigraph `G` from any
orthonormal eigenbasis `B` whose eigenvalue at `i₀` is `0` and whose remaining eigenvalues attain
their minimum `μ` at some `i₁ ≠ i₀`. -/
theorem algebraicConnectivity_eq_of_orthonormalBasis
    {ι : Type*} (G : Graph α β) [Fintype V(G)] [Finite E(G)] [Fintype ι]
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V(G))) (lam : ι → ℝ)
    (i₀ : ι) (μ : ℝ)
    (hBeig : ∀ i : ι, G.lapMatrix *ᵥ ⇑(B i) = lam i • ⇑(B i))
    (hi₀ : lam i₀ = 0)
    (hmin : ∀ i : ι, i ≠ i₀ → μ ≤ lam i)
    (hatt : ∃ i₁ : ι, i₁ ≠ i₀ ∧ lam i₁ = μ) :
    G.algebraicConnectivity = μ := by
  obtain ⟨i₁, hi₁_ne, rfl⟩ := hatt
  have hnonneg : 0 ≤ lam i₁ := by
    have hpsd := G.posSemidef_lapMatrix.re_dotProduct_nonneg ⇑(B i₁)
    rw [star_trivial, hBeig i₁, dotProduct_smul, smul_eq_mul] at hpsd
    have hnorm : (⇑(B i₁) : V(G) → ℝ) ⬝ᵥ ⇑(B i₁) = 1 := by
      have hsq : ‖B i₁‖ ^ 2 = 1 := by rw [B.orthonormal.1 i₁, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [dotProduct, sq] using hsq
    rwa [hnorm, mul_one] at hpsd
  exact G.algebraicConnectivity_eq_of_orthonormalBasis_of_nonneg B lam i₀ (lam i₁) hnonneg
    hBeig hi₀ hmin ⟨i₁, hi₁_ne, rfl⟩

end AscendingSpectrum

/-! ### 4. Graph Theta Function, Spectral Uniqueness, Kronecker Sums, and Examples -/

section ThetaAndKronecker

variable {α : Type u} {β : Type v}

/-- The heat-kernel theta function `G.thetaSeries t = ∑ i, Real.exp (-(G.ascLapEigenvalue i) * t)`
of a finite multigraph `G`. -/
noncomputable def thetaSeries (G : Graph α β) [Fintype V(G)] (t : ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card V(G)), Real.exp (-(G.ascLapEigenvalue i) * t)

/-- Definitional unfolding of `Graph.thetaSeries`. -/
theorem thetaSeries_def (G : Graph α β) [Fintype V(G)] (t : ℝ) :
    G.thetaSeries t =
      ∑ i : Fin (Fintype.card V(G)), Real.exp (-(G.ascLapEigenvalue i) * t) := rfl

/-- Evaluating `G.thetaSeries` at `0` returns the number of vertices `Fintype.card V(G)`. -/
@[simp]
theorem thetaSeries_zero (G : Graph α β) [Fintype V(G)] :
    G.thetaSeries 0 = (Fintype.card V(G) : ℝ) := by
  simp [thetaSeries_def]

/-- On any finite multigraph with nonempty vertex set, `G.thetaSeries t > 0` for all `t : ℝ`. -/
theorem thetaSeries_pos (G : Graph α β) [Fintype V(G)] [Nonempty V(G)] (t : ℝ) :
    0 < G.thetaSeries t := by
  rw [thetaSeries_def]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩

/-- Evaluating `G.thetaSeries t` using any orthonormal eigenbasis `(B, lam)` of `G.lapMatrix`. -/
theorem thetaSeries_eq_sum_of_orthonormalBasis
    {ι : Type*} (G : Graph α β) [Fintype V(G)] [Fintype ι]
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V(G))) (lam : ι → ℝ)
    (hBeig : ∀ i : ι, G.lapMatrix *ᵥ ⇑(B i) = lam i • ⇑(B i)) (t : ℝ) :
    G.thetaSeries t = ∑ i : ι, Real.exp (-lam i * t) := by
  classical
  have hroots :
      Multiset.map G.ascLapEigenvalue Finset.univ.val = Multiset.map lam Finset.univ.val := by
    rw [← roots_prod_X_sub_C G.ascLapEigenvalue, ← roots_prod_X_sub_C lam,
      (G.charpoly_lapMatrix_eq_prod_ascLapEigenvalue).symm.trans
        (G.charpoly_lapMatrix_eq_prod_of_orthonormalBasis B lam hBeig)]
  have hmap :=
    congrArg (fun s : Multiset ℝ ↦ (s.map fun μ : ℝ ↦ Real.exp (-μ * t)).sum) hroots
  simp only [Multiset.map_map, Function.comp_def] at hmap; exact hmap

private lemma tendsto_sum_finset {ι γ : Type*} {l : Filter γ} (s : Finset ι)
    {f : ι → γ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma monotone_lt_absurd_of_sum_exp_eq {n : ℕ} {μ₁ μ₂ : Fin n → ℝ}
    (h₂ : Monotone μ₂)
    (heq : ∀ t : ℝ, ∑ i : Fin n, Real.exp (-μ₁ i * t) = ∑ i : Fin n, Real.exp (-μ₂ i * t))
    (k : ℕ) (hk : k < n) (hmin : ∀ j < k, ∀ hj : j < n, μ₁ ⟨j, hj⟩ = μ₂ ⟨j, hj⟩)
    (hlt : μ₁ ⟨k, hk⟩ < μ₂ ⟨k, hk⟩) : False := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ i.val
  let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k
  have hS_eq : ∀ t : ℝ,
      ∑ i ∈ S, Real.exp (-μ₁ i * t) = ∑ i ∈ S, Real.exp (-μ₂ i * t) := fun t ↦ by
    have hsplit : ∀ μ : Fin n → ℝ, ∑ i : Fin n, Real.exp (-μ i * t) =
        (∑ i ∈ L, Real.exp (-μ i * t)) + ∑ i ∈ S, Real.exp (-μ i * t) := fun μ ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)
        (fun i ↦ Real.exp (-μ i * t))]
      congr 1; exact Finset.sum_congr (by ext i; simp [S]) fun _ _ ↦ rfl
    have hlt_eq : ∑ i ∈ L, Real.exp (-μ₁ i * t) = ∑ i ∈ L, Real.exp (-μ₂ i * t) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hmin i.val (Finset.mem_filter.mp hi).2 i.isLt]
    have htot := heq t; rw [hsplit μ₁, hsplit μ₂, hlt_eq] at htot; exact add_left_cancel htot
  set c : ℝ := μ₁ ⟨k, hk⟩
  have hshift : ∀ t : ℝ,
      ∑ i ∈ S, Real.exp ((c - μ₁ i) * t) = ∑ i ∈ S, Real.exp ((c - μ₂ i) * t) := fun t ↦ by
    have hmul := congrArg (Real.exp (c * t) * ·) (hS_eq t)
    simp_rw [Finset.mul_sum, ← Real.exp_add] at hmul
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans
      (hmul.trans (Finset.sum_congr rfl fun i _ ↦ ?_)) <;> · congr 1; ring
  have hge_one : ∀ t : ℝ, (1 : ℝ) ≤ ∑ i ∈ S, Real.exp ((c - μ₂ i) * t) := fun t ↦ by
    rw [← hshift t]
    calc (1 : ℝ) = Real.exp ((c - μ₁ ⟨k, hk⟩) * t) := by simp [c]
      _ ≤ ∑ i ∈ S, Real.exp ((c - μ₁ i) * t) :=
        Finset.single_le_sum (f := fun i : Fin n ↦ Real.exp ((c - μ₁ i) * t))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  have htend : Filter.Tendsto (fun t : ℝ ↦ ∑ i ∈ S, Real.exp ((c - μ₂ i) * t))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ S, (0 : ℝ) from by simp]
    refine tendsto_sum_finset S fun i hi ↦ ?_
    have hpos : 0 < μ₂ i - c :=
      lt_of_lt_of_le (sub_pos.mpr hlt) (sub_le_sub_right (h₂ (Finset.mem_filter.mp hi).2) c)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hpos Filter.tendsto_id)).congr
      fun t ↦ congrArg Real.exp (by dsimp; ring)
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge_one)
  norm_num at h10

private lemma monotone_eq_of_sum_exp_eq {n : ℕ} {μ₁ μ₂ : Fin n → ℝ}
    (h₁ : Monotone μ₁) (h₂ : Monotone μ₂)
    (heq : ∀ t : ℝ, ∑ i : Fin n, Real.exp (-μ₁ i * t) = ∑ i : Fin n, Real.exp (-μ₂ i * t)) :
    μ₁ = μ₂ := by
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < n, μ₁ ⟨k, hk⟩ ≠ μ₂ ⟨k, hk⟩ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; exact ⟨i.val, i.isLt, hi⟩
  classical
  obtain ⟨hk, hne_k⟩ := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ∀ hj : j < n, μ₁ ⟨j, hj⟩ = μ₂ ⟨j, hj⟩ := fun j hj hj_lt ↦ by
    by_contra hne_j; exact Nat.find_min hex hj ⟨hj_lt, hne_j⟩
  rcases lt_or_gt_of_ne hne_k with hlt | hgt
  · exact monotone_lt_absurd_of_sum_exp_eq h₂ heq (Nat.find hex) hk hmin hlt
  · exact monotone_lt_absurd_of_sum_exp_eq h₁ (fun t ↦ (heq t).symm)
      (Nat.find hex) hk (fun j hj hj_lt ↦ (hmin j hj hj_lt).symm) hgt

/-- **Spectral uniqueness of the heat-kernel theta function**: two finite multigraphs `G₁` and
`G₂` are isospectral if and only if `G₁.thetaSeries t = G₂.thetaSeries t` for all `t : ℝ`. -/
theorem isospectral_iff_thetaSeries_eq {α₁ : Type u₁} {β₁ : Type v₁}
    {α₂ : Type u₂} {β₂ : Type v₂}
    (G₁ : Graph α₁ β₁) [Fintype V(G₁)] (G₂ : Graph α₂ β₂) [Fintype V(G₂)] :
    G₁.Isospectral G₂ ↔ ∀ t : ℝ, G₁.thetaSeries t = G₂.thetaSeries t := by
  constructor
  · intro h t; rw [thetaSeries_def, thetaSeries_def]
    let e : Fin (Fintype.card V(G₁)) ≃ Fin (Fintype.card V(G₂)) :=
      Fin.castOrderIso h.card_vertexSet_eq
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [h.ascLapEigenvalue_eq i.isLt (e i).isLt]; rfl
  · intro ht
    have hcard : Fintype.card V(G₁) = Fintype.card V(G₂) := by
      have h0 := ht 0; rw [thetaSeries_zero, thetaSeries_zero] at h0; exact Nat.cast_injective h0
    let e : Fin (Fintype.card V(G₁)) ≃ Fin (Fintype.card V(G₂)) := Fin.castOrderIso hcard
    let μ₁ : Fin (Fintype.card V(G₁)) → ℝ := G₁.ascLapEigenvalue
    let μ₂ : Fin (Fintype.card V(G₁)) → ℝ := fun i ↦ G₂.ascLapEigenvalue (e i)
    have heq : ∀ t : ℝ,
        ∑ i : Fin (Fintype.card V(G₁)), Real.exp (-μ₁ i * t) =
          ∑ i : Fin (Fintype.card V(G₁)), Real.exp (-μ₂ i * t) := fun t ↦ by
      have htt := ht t; rw [thetaSeries_def, thetaSeries_def] at htt
      have hsum2 :
          (∑ i : Fin (Fintype.card V(G₁)), Real.exp (-μ₂ i * t)) =
            ∑ j : Fin (Fintype.card V(G₂)), Real.exp (-(G₂.ascLapEigenvalue j) * t) :=
        Fintype.sum_equiv e (fun i ↦ Real.exp (-μ₂ i * t))
          (fun j ↦ Real.exp (-(G₂.ascLapEigenvalue j) * t)) fun _ ↦ rfl
      exact htt.trans hsum2.symm
    have hμ : μ₁ = μ₂ :=
      monotone_eq_of_sum_exp_eq G₁.ascLapEigenvalue_mono
        (fun _ _ hij ↦ G₂.ascLapEigenvalue_mono hij) heq
    classical
    rw [isospectral_iff_charpoly_eq, G₁.charpoly_lapMatrix_eq_prod_ascLapEigenvalue,
      G₂.charpoly_lapMatrix_eq_prod_ascLapEigenvalue]
    refine Fintype.prod_equiv e _ _ fun i ↦ ?_
    have hi := congr_fun hμ i; dsimp [μ₁, μ₂] at hi; rw [hi]

private noncomputable def kronBasis {V V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    (e : V ≃ V₁ × V₂)
    (B₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁))
    (B₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) :
    OrthonormalBasis (ι₁ × ι₂) ℝ (EuclideanSpace ℝ V) := by
  classical
  let vec : ι₁ × ι₂ → EuclideanSpace ℝ V :=
    fun p ↦ WithLp.toLp 2 fun v : V ↦ B₁ p.1 (e v).1 * B₂ p.2 (e v).2
  have horth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]; intro p q; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, vec]
    rw [← Equiv.sum_comp e.symm
      (fun v ↦ (B₁ q.1 (e v).1 * B₂ q.2 (e v).2) * (B₁ p.1 (e v).1 * B₂ p.2 (e v).2))]
    simp only [Equiv.apply_symm_apply]; rw [Fintype.sum_prod_type]
    have h1 : (∑ x₁ : V₁, B₁ q.1 x₁ * B₁ p.1 x₁) = if p.1 = q.1 then 1 else 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
        (orthonormal_iff_ite.mp B₁.orthonormal) p.1 q.1
    have h2 : (∑ x₂ : V₂, B₂ q.2 x₂ * B₂ p.2 x₂) = if p.2 = q.2 then 1 else 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
        (orthonormal_iff_ite.mp B₂.orthonormal) p.2 q.2
    have hprod :
        (∑ x₁ : V₁, ∑ x₂ : V₂, (B₁ q.1 x₁ * B₂ q.2 x₂) * (B₁ p.1 x₁ * B₂ p.2 x₂)) =
          (∑ x₁ : V₁, B₁ q.1 x₁ * B₁ p.1 x₁) * (∑ x₂ : V₂, B₂ q.2 x₂ * B₂ p.2 x₂) := by
      rw [Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
    rw [hprod, h1, h2]
    by_cases hpq1 : p.1 = q.1 <;> by_cases hpq2 : p.2 = q.2
    · simp [Prod.ext hpq1 hpq2]
    · simp [hpq1, hpq2, show p ≠ q from fun h ↦ hpq2 (congrArg Prod.snd h)]
    · simp [hpq1, hpq2, show p ≠ q from fun h ↦ hpq1 (congrArg Prod.fst h)]
    · simp [hpq1, hpq2, show p ≠ q from fun h ↦ hpq1 (congrArg Prod.fst h)]
  exact OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    have h1 : Fintype.card ι₁ = Fintype.card V₁ := by
      simpa using (Module.finrank_eq_card_basis B₁.toBasis).symm
    have h2 : Fintype.card ι₂ = Fintype.card V₂ := by
      simpa using (Module.finrank_eq_card_basis B₂.toBasis).symm
    rw [finrank_euclideanSpace, Fintype.card_prod, h1, h2, ← Fintype.card_prod,
      Fintype.card_congr e])).ge

private lemma mulVec_kronBasis {V V₁ V₂ ι₁ ι₂ : Type*}
    [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype ι₁] [Fintype ι₂]
    (L : Matrix V V ℝ) (L₁ : Matrix V₁ V₁ ℝ) (L₂ : Matrix V₂ V₂ ℝ) (e : V ≃ V₁ × V₂)
    (hkron : ∀ (u : V₁ → ℝ) (w : V₂ → ℝ) (x₁ : V₁) (x₂ : V₂),
      (L *ᵥ (fun v ↦ u (e v).1 * w (e v).2)) (e.symm (x₁, x₂)) =
        (L₁ *ᵥ u) x₁ * w x₂ + u x₁ * (L₂ *ᵥ w) x₂)
    (B₁ : OrthonormalBasis ι₁ ℝ (EuclideanSpace ℝ V₁)) (lam₁ : ι₁ → ℝ)
    (hB₁ : ∀ i₁ : ι₁, L₁ *ᵥ ⇑(B₁ i₁) = lam₁ i₁ • ⇑(B₁ i₁))
    (B₂ : OrthonormalBasis ι₂ ℝ (EuclideanSpace ℝ V₂)) (lam₂ : ι₂ → ℝ)
    (hB₂ : ∀ i₂ : ι₂, L₂ *ᵥ ⇑(B₂ i₂) = lam₂ i₂ • ⇑(B₂ i₂)) (p : ι₁ × ι₂) :
    L *ᵥ ⇑(kronBasis e B₁ B₂ p) = (lam₁ p.1 + lam₂ p.2) • ⇑(kronBasis e B₁ B₂ p) := by
  ext v
  have hcoe : (⇑(kronBasis e B₁ B₂ p) : V → ℝ) = fun z : V ↦ B₁ p.1 (e z).1 * B₂ p.2 (e z).2 := by
    dsimp [kronBasis]; rw [OrthonormalBasis.coe_mk]
  rw [hcoe]; conv_lhs => rw [← e.symm_apply_apply v]
  rw [hkron ⇑(B₁ p.1) ⇑(B₂ p.2) (e v).1 (e v).2, hB₁ p.1, hB₂ p.2]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

end ThetaAndKronecker
end Graph

/-- **Kronecker-sum matrix spectral theorem**: for any real Hermitian matrices `A` and `B`, the
characteristic polynomial of the Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` factors over all eigenvalue sums
`λ₁ i + λ₂ j`. -/
theorem Matrix.charpoly_kronecker_one_add_one_kronecker
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B).charpoly =
      ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 + hB.eigenvalues p.2)) := by
  let B₁ := hA.eigenvectorBasis; let B₂ := hB.eigenvectorBasis
  let L := A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B
  have hkron : ∀ (u : m → ℝ) (w : n → ℝ) (x₁ : m) (x₂ : n),
      (L *ᵥ (fun v : m × n ↦ u v.1 * w v.2)) (x₁, x₂) =
        (A *ᵥ u) x₁ * w x₂ + u x₁ * (B *ᵥ w) x₂ := fun u w x₁ x₂ ↦ by
    simp only [L, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hleft :
        (∑ y₁ : m, ∑ y₂ : n, (A x₁ y₁ * if x₂ = y₂ then (1 : ℝ) else 0) * (u y₁ * w y₂)) =
          (∑ y₁ : m, A x₁ y₁ * u y₁) * w x₂ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.sum_eq_single x₂ (fun y₂ _ hy₂ ↦ by simp [hy₂.symm]) (by simp)]; simp; ring
    have hright :
        (∑ y₁ : m, ∑ y₂ : n, ((if x₁ = y₁ then (1 : ℝ) else 0) * B x₂ y₂) * (u y₁ * w y₂)) =
          u x₁ * (∑ y₂ : n, B x₂ y₂ * w y₂) := by
      rw [Finset.sum_eq_single x₁
        (fun y₁ _ hy₁ ↦ Finset.sum_eq_zero fun y₂ _ ↦ by simp [hy₁.symm]) (by simp),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_; simp; ring
    simp_rw [add_mul, Finset.sum_add_distrib]; rw [hleft, hright]
  exact Graph.charpoly_matrix_eq_prod_of_orthonormalBasis L
    (Graph.kronBasis (Equiv.refl (m × n)) B₁ B₂)
    (fun p : m × n ↦ hA.eigenvalues p.1 + hB.eigenvalues p.2)
    (Graph.mulVec_kronBasis L A B (Equiv.refl (m × n)) hkron
      B₁ hA.eigenvalues hA.mulVec_eigenvectorBasis B₂ hB.eigenvalues hB.mulVec_eigenvectorBasis)

namespace Graph
section ThetaAndKronecker
variable {α : Type u} {β : Type v}

/-- **Kronecker-sum characteristic polynomial factorization**: if `G.lapMatrix` acts as the
Kronecker sum of `G₁.lapMatrix` and `G₂.lapMatrix` along `e : V(G) ≃ V(G₁) × V(G₂)`, then
`G.lapMatrix.charpoly` factors into linear factors over all pairwise eigenvalue sums. -/
theorem charpoly_eq_prod_add_of_kronSum
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α β} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [Fintype V(G)] [DecidableEq V(G)]
    [Fintype V(G₁)] [DecidableEq V(G₁)]
    [Fintype V(G₂)] [DecidableEq V(G₂)]
    (e : V(G) ≃ V(G₁) × V(G₂))
    (hkron : ∀ (u : V(G₁) → ℝ) (w : V(G₂) → ℝ) (x₁ : V(G₁)) (x₂ : V(G₂)),
      (G.lapMatrix *ᵥ (fun v ↦ u (e v).1 * w (e v).2)) (e.symm (x₁, x₂)) =
        (G₁.lapMatrix *ᵥ u) x₁ * w x₂ + u x₁ * (G₂.lapMatrix *ᵥ w) x₂) :
    G.lapMatrix.charpoly =
      ∏ p : V(G₁) × V(G₂),
        (Polynomial.X - Polynomial.C
          (G₁.isHermitian_lapMatrix.eigenvalues p.1 +
            G₂.isHermitian_lapMatrix.eigenvalues p.2)) := by
  let hL₁ := G₁.isHermitian_lapMatrix; let hL₂ := G₂.isHermitian_lapMatrix
  exact G.charpoly_lapMatrix_eq_prod_of_orthonormalBasis
    (kronBasis e hL₁.eigenvectorBasis hL₂.eigenvectorBasis)
    (fun p : V(G₁) × V(G₂) ↦ hL₁.eigenvalues p.1 + hL₂.eigenvalues p.2)
    (mulVec_kronBasis G.lapMatrix G₁.lapMatrix G₂.lapMatrix e hkron
      hL₁.eigenvectorBasis hL₁.eigenvalues hL₁.mulVec_eigenvectorBasis
      hL₂.eigenvectorBasis hL₂.eigenvalues hL₂.mulVec_eigenvectorBasis)

/-- **Kronecker-sum multiplicativity of `Graph.thetaSeries`**: if `G.lapMatrix` acts as the
Kronecker sum of `G₁.lapMatrix` and `G₂.lapMatrix` along `e : V(G) ≃ V(G₁) × V(G₂)`, then
`G.thetaSeries t = G₁.thetaSeries t * G₂.thetaSeries t`. -/
theorem thetaSeries_eq_mul_of_kronSum
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α β} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [Fintype V(G)] [Fintype V(G₁)] [Fintype V(G₂)]
    (e : V(G) ≃ V(G₁) × V(G₂))
    (hkron : ∀ (u : V(G₁) → ℝ) (w : V(G₂) → ℝ) (x₁ : V(G₁)) (x₂ : V(G₂)),
      (G.lapMatrix *ᵥ (fun v ↦ u (e v).1 * w (e v).2)) (e.symm (x₁, x₂)) =
        (G₁.lapMatrix *ᵥ u) x₁ * w x₂ + u x₁ * (G₂.lapMatrix *ᵥ w) x₂)
    (t : ℝ) :
    G.thetaSeries t = G₁.thetaSeries t * G₂.thetaSeries t := by
  classical
  let hL₁ := G₁.isHermitian_lapMatrix; let hL₂ := G₂.isHermitian_lapMatrix
  let B₁ := hL₁.eigenvectorBasis; let B₂ := hL₂.eigenvectorBasis
  rw [G.thetaSeries_eq_sum_of_orthonormalBasis (kronBasis e B₁ B₂)
      (fun p : V(G₁) × V(G₂) ↦ hL₁.eigenvalues p.1 + hL₂.eigenvalues p.2)
      (mulVec_kronBasis G.lapMatrix G₁.lapMatrix G₂.lapMatrix e hkron
        B₁ hL₁.eigenvalues hL₁.mulVec_eigenvectorBasis
        B₂ hL₂.eigenvalues hL₂.mulVec_eigenvectorBasis) t,
    G₁.thetaSeries_eq_sum_of_orthonormalBasis B₁ hL₁.eigenvalues hL₁.mulVec_eigenvectorBasis t,
    G₂.thetaSeries_eq_sum_of_orthonormalBasis B₂ hL₂.eigenvalues hL₂.mulVec_eigenvectorBasis t,
    Fintype.sum_prod_type, Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by
    rw [← Real.exp_add]; congr 1; ring

private noncomputable def ascEigenBasis (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)] :
    OrthonormalBasis (Fin (Fintype.card V(G))) ℝ (EuclideanSpace ℝ V(G)) :=
  G.isHermitian_lapMatrix.eigenvectorBasis.reindex
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))).symm.trans Fin.revPerm)

private lemma mulVec_ascEigenBasis (G : Graph α β) [Fintype V(G)] [DecidableEq V(G)]
    (i : Fin (Fintype.card V(G))) :
    G.lapMatrix *ᵥ ⇑(ascEigenBasis G i) = G.ascLapEigenvalue i • ⇑(ascEigenBasis G i) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))
  have h := G.isHermitian_lapMatrix.mulVec_eigenvectorBasis (e i.rev)
  have hlam : G.isHermitian_lapMatrix.eigenvalues (e i.rev) = G.ascLapEigenvalue i := by
    simp [Matrix.IsHermitian.eigenvalues, e, ascLapEigenvalue_eq_eigenvalues₀_rev]
  simpa [ascEigenBasis, e, hlam] using h

/-- **Fiedler's Kronecker-sum algebraic connectivity theorem**: if `G.lapMatrix` acts as the
Kronecker sum of `G₁.lapMatrix` and `G₂.lapMatrix` along `e : V(G) ≃ V(G₁) × V(G₂)` and both
factors have at least two vertices, then
`G.algebraicConnectivity = min G₁.algebraicConnectivity G₂.algebraicConnectivity`. -/
theorem algebraicConnectivity_eq_min_of_kronSum
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α β} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [Fintype V(G)] [Fintype V(G₁)] [Finite E(G₁)] [Fintype V(G₂)] [Finite E(G₂)]
    (e : V(G) ≃ V(G₁) × V(G₂))
    (hkron : ∀ (u : V(G₁) → ℝ) (w : V(G₂) → ℝ) (x₁ : V(G₁)) (x₂ : V(G₂)),
      (G.lapMatrix *ᵥ (fun v ↦ u (e v).1 * w (e v).2)) (e.symm (x₁, x₂)) =
        (G₁.lapMatrix *ᵥ u) x₁ * w x₂ + u x₁ * (G₂.lapMatrix *ᵥ w) x₂)
    (hcard₁ : 2 ≤ Fintype.card V(G₁)) (hcard₂ : 2 ≤ Fintype.card V(G₂)) :
    G.algebraicConnectivity = min G₁.algebraicConnectivity G₂.algebraicConnectivity := by
  classical
  have h1 : 1 < Fintype.card V(G₁) := by omega
  have h2 : 1 < Fintype.card V(G₂) := by omega
  let B₁ := ascEigenBasis G₁; let B₂ := ascEigenBasis G₂; let B := kronBasis e B₁ B₂
  let lam : Fin (Fintype.card V(G₁)) × Fin (Fintype.card V(G₂)) → ℝ :=
    fun p ↦ G₁.ascLapEigenvalue p.1 + G₂.ascLapEigenvalue p.2
  have hBeig : ∀ p, G.lapMatrix *ᵥ ⇑(B p) = lam p • ⇑(B p) :=
    mulVec_kronBasis G.lapMatrix G₁.lapMatrix G₂.lapMatrix e hkron
      B₁ G₁.ascLapEigenvalue (mulVec_ascEigenBasis G₁)
      B₂ G₂.ascLapEigenvalue (mulVec_ascEigenBasis G₂)
  let z₁ : Fin (Fintype.card V(G₁)) := ⟨0, by omega⟩
  let z₂ : Fin (Fintype.card V(G₂)) := ⟨0, by omega⟩
  let o₁ : Fin (Fintype.card V(G₁)) := ⟨1, h1⟩
  let o₂ : Fin (Fintype.card V(G₂)) := ⟨1, h2⟩
  let i₀ : Fin (Fintype.card V(G₁)) × Fin (Fintype.card V(G₂)) := (z₁, z₂)
  have hne₁ : Nonempty V(G₁) := Fintype.card_pos_iff.mp (by omega)
  have hne₂ : Nonempty V(G₂) := Fintype.card_pos_iff.mp (by omega)
  have hz₁ : G₁.ascLapEigenvalue z₁ = 0 := @ascLapEigenvalue_zero _ _ G₁ _ _ hne₁
  have hz₂ : G₂.ascLapEigenvalue z₂ = 0 := @ascLapEigenvalue_zero _ _ G₂ _ _ hne₂
  have ha₁ : G₁.algebraicConnectivity = G₁.ascLapEigenvalue o₁ := by
    rw [algebraicConnectivity_def]; split_ifs; rfl
  have ha₂ : G₂.algebraicConnectivity = G₂.ascLapEigenvalue o₂ := by
    rw [algebraicConnectivity_def]; split_ifs; rfl
  set μ : ℝ := min G₁.algebraicConnectivity G₂.algebraicConnectivity
  have hμ_nn : 0 ≤ μ := le_min G₁.algebraicConnectivity_nonneg G₂.algebraicConnectivity_nonneg
  have hi₀_lam : lam i₀ = 0 := by simp [lam, i₀, hz₁, hz₂]
  have hmin : ∀ p : Fin (Fintype.card V(G₁)) × Fin (Fintype.card V(G₂)),
      p ≠ i₀ → μ ≤ lam p := by
    rintro ⟨p₁, p₂⟩ hp
    by_cases hp₁ : p₁ = z₁
    · have hp₂ : p₂ ≠ z₂ := fun h ↦ hp (Prod.ext hp₁ h)
      have ho₂p₂ : o₂ ≤ p₂ :=
        Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr fun h ↦ hp₂ (Fin.ext h))
      have hle2 : G₂.algebraicConnectivity ≤ G₂.ascLapEigenvalue p₂ :=
        ha₂ ▸ G₂.ascLapEigenvalue_mono ho₂p₂
      dsimp [lam]; linarith [G₁.ascLapEigenvalue_nonneg p₁,
        min_le_right G₁.algebraicConnectivity G₂.algebraicConnectivity]
    · have ho₁p₁ : o₁ ≤ p₁ :=
        Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr fun h ↦ hp₁ (Fin.ext h))
      have hle1 : G₁.algebraicConnectivity ≤ G₁.ascLapEigenvalue p₁ :=
        ha₁ ▸ G₁.ascLapEigenvalue_mono ho₁p₁
      dsimp [lam]; linarith [G₂.ascLapEigenvalue_nonneg p₂,
        min_le_left G₁.algebraicConnectivity G₂.algebraicConnectivity]
  have hatt : ∃ p₁ : Fin (Fintype.card V(G₁)) × Fin (Fintype.card V(G₂)),
      p₁ ≠ i₀ ∧ lam p₁ = μ := by
    rcases le_total G₁.algebraicConnectivity G₂.algebraicConnectivity with hle | hle
    · refine ⟨(o₁, z₂), fun h ↦ ?_, ?_⟩
      · have hv := congrArg Prod.fst h; simp [o₁, i₀, z₁, Fin.ext_iff] at hv
      · dsimp [lam, μ]; rw [← ha₁, hz₂, add_zero, min_eq_left hle]
    · refine ⟨(z₁, o₂), fun h ↦ ?_, ?_⟩
      · have hv := congrArg Prod.snd h; simp [o₂, i₀, z₂, Fin.ext_iff] at hv
      · dsimp [lam, μ]; rw [hz₁, ← ha₂, zero_add, min_eq_right hle]
  exact G.algebraicConnectivity_eq_of_orthonormalBasis_of_nonneg B lam i₀ μ hμ_nn hBeig
    hi₀_lam hmin hatt

/-- Scoped vertex `Fintype` instance for `Graph.ofSimpleGraph H` from `[Fintype V]`. -/
scoped instance instFintypeVertexSetOfSimpleGraph {V : Type*} [Fintype V]
    (H : SimpleGraph V) : Fintype V(Graph.ofSimpleGraph H) :=
  Fintype.ofEquiv V
    { toFun := fun v ↦ ⟨v, Set.mem_univ v⟩, invFun := fun v ↦ v.val,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Scoped vertex `Fintype` instance for `Graph.banana a b F` from `[DecidableEq V]`. -/
scoped instance instFintypeVertexSetBanana {V E : Type*} [DecidableEq V] (a b : V) (F : Set E) :
    Fintype V(Graph.banana a b F) :=
  Fintype.ofEquiv ({a, b} : Set V)
    { toFun := fun x ↦ ⟨x.val, x.property⟩, invFun := fun x ↦ ⟨x.val, x.property⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma ofSimpleGraph_lapMatrix_mulVec_apply {W : Type*} [Fintype W]
    (H : SimpleGraph W) (x : V(Graph.ofSimpleGraph H) → ℝ) (v : V(Graph.ofSimpleGraph H)) :
    ((Graph.ofSimpleGraph H).lapMatrix *ᵥ x) v =
      ∑ y : W, @ite ℝ (H.Adj v.val y) (Classical.propDecidable _) 1 0 *
        (x v - x ⟨y, Set.mem_univ _⟩) := by
  classical
  rw [(Graph.ofSimpleGraph H).lapMatrix_mulVec_apply]
  let eW : V(Graph.ofSimpleGraph H) ≃ W :=
    { toFun := fun z ↦ z.val, invFun := fun y ↦ ⟨y, Set.mem_univ _⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp eW.symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : H.Adj v.val y
  · have hset : {s : Sym2 W | (Graph.ofSimpleGraph H).IsLink s v.val (eW.symm y).val} =
        {s(v.val, y)} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eW, ofSimpleGraph_isLink]
      refine ⟨fun h ↦ h.1, ?_⟩; rintro rfl; exact ⟨rfl, by simpa using hadj⟩
    rw [hset, Set.ncard_singleton, Nat.cast_one]; simp [eW, hadj]
  · have hset : {s : Sym2 W | (Graph.ofSimpleGraph H).IsLink s v.val (eW.symm y).val} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, eW, ofSimpleGraph_isLink]
      rintro ⟨rfl, hs⟩; exact hadj (by simpa using hs)
    rw [hset, Set.ncard_empty, Nat.cast_zero]; simp [eW, hadj]

private def boxProdVertexEquiv {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) :
    V(Graph.ofSimpleGraph (H₁ □ H₂)) ≃
      V(Graph.ofSimpleGraph H₁) × V(Graph.ofSimpleGraph H₂) where
  toFun v := (⟨v.val.1, Set.mem_univ _⟩, ⟨v.val.2, Set.mem_univ _⟩)
  invFun p := ⟨(p.1.val, p.2.val), Set.mem_univ _⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private lemma ofSimpleGraph_boxProd_kronSum
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V(Graph.ofSimpleGraph H₁) → ℝ) (w : V(Graph.ofSimpleGraph H₂) → ℝ)
    (x₁ : V(Graph.ofSimpleGraph H₁)) (x₂ : V(Graph.ofSimpleGraph H₂)) :
    ((Graph.ofSimpleGraph (H₁ □ H₂)).lapMatrix *ᵥ
        (fun v ↦ u (boxProdVertexEquiv H₁ H₂ v).1 * w (boxProdVertexEquiv H₁ H₂ v).2))
        ((boxProdVertexEquiv H₁ H₂).symm (x₁, x₂)) =
      ((Graph.ofSimpleGraph H₁).lapMatrix *ᵥ u) x₁ * w x₂ +
        u x₁ * ((Graph.ofSimpleGraph H₂).lapMatrix *ᵥ w) x₂ := by
  classical
  rw [ofSimpleGraph_lapMatrix_mulVec_apply (H₁ □ H₂), ofSimpleGraph_lapMatrix_mulVec_apply H₁,
    ofSimpleGraph_lapMatrix_mulVec_apply H₂, Fintype.sum_prod_type]
  let d : V₁ → V₂ → ℝ :=
    fun y₁ y₂ ↦ u x₁ * w x₂ - u ⟨y₁, Set.mem_univ _⟩ * w ⟨y₂, Set.mem_univ _⟩
  have hsplit :
      (∑ y₁ : V₁, ∑ y₂ : V₂,
          (if (H₁ □ H₂).Adj (x₁.val, x₂.val) (y₁, y₂) then (1 : ℝ) else 0) * d y₁ y₂) =
        (∑ y₁ : V₁, ∑ y₂ : V₂,
          (if H₁.Adj x₁.val y₁ ∧ x₂.val = y₂ then (1 : ℝ) else 0) * d y₁ y₂) +
        (∑ y₁ : V₁, ∑ y₂ : V₂,
          (if x₁.val = y₁ ∧ H₂.Adj x₂.val y₂ then (1 : ℝ) else 0) * d y₁ y₂) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [SimpleGraph.boxProd_adj]
    by_cases hA : H₁.Adj x₁.val y₁ ∧ x₂.val = y₂ <;> by_cases hB : x₁.val = y₁ ∧ H₂.Adj x₂.val y₂
    · exact False.elim (H₁.ne_of_adj hA.1 hB.1)
    · simp [hA]
    · simp [hB]
    · rw [ite_eq_right (by tauto), ite_eq_right hA, ite_eq_right hB]; ring
  change (∑ y₁ : V₁, ∑ y₂ : V₂,
      (if (H₁ □ H₂).Adj (x₁.val, x₂.val) (y₁, y₂) then (1 : ℝ) else 0) * d y₁ y₂) = _
  rw [hsplit]; congr 1
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_eq_single x₂.val (fun y₂ _ hy₂ ↦ by simp [hy₂.symm]) (by simp)]
    by_cases hA : H₁.Adj x₁.val y₁
    · simp only [hA, true_and, ↓reduceIte, d]; ring
    · simp [hA]
  · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [Finset.sum_eq_single x₁.val (fun y₁ _ hy₁ ↦ by simp [hy₁.symm]) (by simp)]
    by_cases hB : H₂.Adj x₂.val y₂
    · simp only [hB, true_and, ↓reduceIte, d]; ring
    · simp [hB]

/-- Heat-kernel theta series of the Cartesian box product `H₁ □ H₂` of two finite simple graphs
factorizes multiplicatively:
`(Graph.ofSimpleGraph (H₁ □ H₂)).thetaSeries t =
  (Graph.ofSimpleGraph H₁).thetaSeries t * (Graph.ofSimpleGraph H₂).thetaSeries t`. -/
theorem ofSimpleGraph_boxProd_thetaSeries
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (t : ℝ) :
    (Graph.ofSimpleGraph (H₁ □ H₂)).thetaSeries t =
      (Graph.ofSimpleGraph H₁).thetaSeries t * (Graph.ofSimpleGraph H₂).thetaSeries t :=
  thetaSeries_eq_mul_of_kronSum (boxProdVertexEquiv H₁ H₂) (ofSimpleGraph_boxProd_kronSum H₁ H₂) t

/-- Algebraic connectivity of the Cartesian box product `H₁ □ H₂` of two finite simple graphs with
at least two vertices each equals
`min (Graph.ofSimpleGraph H₁).algebraicConnectivity
  (Graph.ofSimpleGraph H₂).algebraicConnectivity`. -/
theorem ofSimpleGraph_boxProd_algebraicConnectivity
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (h₁ : 2 ≤ Fintype.card V₁) (h₂ : 2 ≤ Fintype.card V₂) :
    (Graph.ofSimpleGraph (H₁ □ H₂)).algebraicConnectivity =
      min (Graph.ofSimpleGraph H₁).algebraicConnectivity
        (Graph.ofSimpleGraph H₂).algebraicConnectivity := by
  have hc₁ : 2 ≤ Fintype.card V(Graph.ofSimpleGraph H₁) := by
    simpa [Fintype.card_coe] using h₁
  have hc₂ : 2 ≤ Fintype.card V(Graph.ofSimpleGraph H₂) := by
    simpa [Fintype.card_coe] using h₂
  exact algebraicConnectivity_eq_min_of_kronSum
    (boxProdVertexEquiv H₁ H₂) (ofSimpleGraph_boxProd_kronSum H₁ H₂) hc₁ hc₂

private lemma twoVertexLaplacianSpec
    (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (v₀ v₁ : V(G)) (hne : v₀ ≠ v₁) (hcov : ∀ x : V(G), x = v₀ ∨ x = v₁)
    (d : ℝ)
    (h00 : G.lapMatrix v₀ v₀ = d) (h11 : G.lapMatrix v₁ v₁ = d)
    (h01 : G.lapMatrix v₀ v₁ = -d) (h10 : G.lapMatrix v₁ v₀ = -d) :
    G.algebraicConnectivity = 2 * d ∧
      ∀ t : ℝ, G.thetaSeries t = 1 + Real.exp (-(2 * d) * t) := by
  classical
  let eV : V(G) ≃ Fin 2 :=
    { toFun := fun x ↦ if x = v₀ then 0 else 1, invFun := fun i ↦ if i = 0 then v₀ else v₁,
      left_inv := fun x ↦ by rcases hcov x with hx | hx <;> rw [hx] <;> simp [hne.symm],
      right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm] }
  have hsumV : ∀ f : V(G) → ℝ, (∑ x : V(G), f x) = f v₀ + f v₁ := fun f ↦ by
    rw [← Equiv.sum_comp eV.symm f, Fin.sum_univ_two]; simp [eV]
  let c : ℝ := 1 / Real.sqrt 2
  have hc2 : c * c = 1 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne0 : Real.sqrt 2 ≠ 0 := by positivity
    dsimp [c]; field_simp; linarith
  let vec : Fin 2 → EuclideanSpace ℝ V(G) := fun k ↦
    if k = 0 then WithLp.toLp 2 fun _ : V(G) ↦ c
    else WithLp.toLp 2 fun x : V(G) ↦ if x = v₀ then c else -c
  have horth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]; rw [hsumV]
    fin_cases i <;> fin_cases j <;> simp [vec, hne.symm] <;> linarith
  let B : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ V(G)) :=
    OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace, Fintype.card_congr eV, Fintype.card_fin])).ge
  let lam : Fin 2 → ℝ := ![0, 2 * d]
  have hBeig : ∀ k : Fin 2, G.lapMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    have hcoe : (⇑(B k) : V(G) → ℝ) = ⇑(vec k) := by dsimp [B]; rw [OrthonormalBasis.coe_mk]
    rw [hcoe]; ext x; rw [Matrix.mulVec, dotProduct, hsumV, Pi.smul_apply, smul_eq_mul]
    fin_cases k
    · dsimp [vec, lam]; rcases hcov x with hx | hx <;> rw [hx]
      · change G.lapMatrix v₀ v₀ * c + G.lapMatrix v₀ v₁ * c = 0 * c; rw [h00, h01]; ring
      · change G.lapMatrix v₁ v₀ * c + G.lapMatrix v₁ v₁ * c = 0 * c; rw [h10, h11]; ring
    · dsimp [vec, lam]; rw [ite_eq_left rfl, ite_eq_right hne.symm]
      rcases hcov x with hx | hx <;> rw [hx]
      · rw [ite_eq_left rfl]
        change G.lapMatrix v₀ v₀ * c + G.lapMatrix v₀ v₁ * -c = (2 * d) * c; rw [h00, h01]; ring
      · rw [ite_eq_right hne.symm]
        change G.lapMatrix v₁ v₀ * c + G.lapMatrix v₁ v₁ * -c = (2 * d) * -c; rw [h10, h11]; ring
  refine ⟨G.algebraicConnectivity_eq_of_orthonormalBasis B lam (0 : Fin 2) (2 * d) hBeig
    (by simp [lam]) (fun k hk ↦ by fin_cases k <;> [exact False.elim (hk rfl); simp [lam]])
    ⟨1, by decide, by simp [lam]⟩, fun t ↦ ?_⟩
  rw [G.thetaSeries_eq_sum_of_orthonormalBasis B lam hBeig t, Fin.sum_univ_two]; simp [lam]

private lemma ofSimpleGraph_top_fin_two_spec :
    let K₂ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    K₂.algebraicConnectivity = 2 ∧
      ∀ t : ℝ, K₂.thetaSeries t = 1 + Real.exp (-2 * t) := by
  intro K₂
  let v₀ : V(K₂) := ⟨0, Set.mem_univ 0⟩; let v₁ : V(K₂) := ⟨1, Set.mem_univ 1⟩
  have hne : v₀ ≠ v₁ := by decide
  have hcov : ∀ x : V(K₂), x = v₀ ∨ x = v₁ := fun ⟨x, _⟩ ↦ by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hdiag : ∀ a b : Fin 2, a ≠ b →
      K₂.lapMatrix ⟨a, Set.mem_univ a⟩ ⟨a, Set.mem_univ a⟩ = 1 := fun a b hab ↦ by
    rw [lapMatrix_apply_self, nonloopIncidenceCount_def]
    have hset : K₂.incidenceSet a \ K₂.loopSet a = {s(a, b)} := by
      ext e
      simp only [Set.mem_sdiff, mem_incidenceSet, mem_loopSet, Set.mem_singleton_iff,
        K₂, Inc, IsLoopAt, ofSimpleGraph_isLink]
      constructor
      · rintro ⟨⟨y, rfl, hy⟩, _⟩
        have hay : a ≠ y := by simpa using hy
        fin_cases a <;> fin_cases b <;> fin_cases y <;> simp_all
      · rintro rfl
        refine ⟨⟨b, rfl, by simpa using hab⟩, ?_⟩
        rintro ⟨hdiag_eq, _⟩
        exact hab ((Sym2.eq_iff.mp hdiag_eq).elim (fun h ↦ h.2.symm) (fun h ↦ h.2.symm))
    rw [hset, Set.ncard_singleton, Nat.cast_one]
  have hoff : ∀ a b : Fin 2, a ≠ b →
      K₂.lapMatrix ⟨a, Set.mem_univ a⟩ ⟨b, Set.mem_univ b⟩ = -1 := fun a b hab ↦ by
    rw [lapMatrix_apply_of_ne K₂ (fun h ↦ hab (congrArg Subtype.val h))]
    have hset : {e | K₂.IsLink e a b} = {s(a, b)} := by
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, K₂, ofSimpleGraph_isLink]
      refine ⟨fun h ↦ h.1, ?_⟩; rintro rfl; exact ⟨rfl, by simpa using hab⟩
    rw [hset, Set.ncard_singleton, Nat.cast_one]
  have hspec := twoVertexLaplacianSpec K₂ v₀ v₁ hne hcov 1
    (hdiag 0 1 (by decide)) (hdiag 1 0 (by decide))
    (hoff 0 1 (by decide)) (hoff 1 0 (by decide))
  exact ⟨by linarith [hspec.1], fun t ↦ by simpa using hspec.2 t⟩

/-- Concrete witness on `K₂` (`Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))`):
its algebraic connectivity equals `2`. -/
theorem algebraicConnectivity_ofSimpleGraph_top_fin_two :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity = 2 :=
  ofSimpleGraph_top_fin_two_spec.1

/-- Concrete witness on `K₂` (`Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))`):
its heat-kernel theta series equals `1 + Real.exp (-2 * t)`. -/
theorem thetaSeries_ofSimpleGraph_top_fin_two (t : ℝ) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).thetaSeries t = 1 + Real.exp (-2 * t) :=
  ofSimpleGraph_top_fin_two_spec.2 t

private lemma banana_fin_two_spec :
    let C₂ := Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)
    C₂.algebraicConnectivity = 4 ∧
      ∀ t : ℝ, C₂.thetaSeries t = 1 + Real.exp (-4 * t) := by
  intro C₂
  let v₀ : V(C₂) := ⟨0, by simp [C₂]⟩; let v₁ : V(C₂) := ⟨1, by simp [C₂]⟩
  have hne : v₀ ≠ v₁ := by decide
  have hcov : ∀ x : V(C₂), x = v₀ ∨ x = v₁ := fun ⟨x, _⟩ ↦ by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h00 : C₂.lapMatrix v₀ v₀ = 2 := by
    rw [lapMatrix_apply_self, nonloopIncidenceCount_banana_left 0 1 Set.univ (by decide)]
    norm_num
  have h11 : C₂.lapMatrix v₁ v₁ = 2 := by
    have hcomm : ∀ x : Fin 2, C₂.nonloopIncidenceCount x =
        (Graph.banana (1 : Fin 2) 0 (Set.univ : Set Bool)).nonloopIncidenceCount x := fun x ↦ by
      dsimp [C₂]; rw [banana_comm 0 1 Set.univ]
    rw [lapMatrix_apply_self, hcomm 1, nonloopIncidenceCount_banana_left 1 0 Set.univ (by decide)]
    norm_num
  have h01 : C₂.lapMatrix v₀ v₁ = -2 := by
    rw [lapMatrix_apply_of_ne C₂ hne,
      show {e : Bool | C₂.IsLink e v₀.val v₁.val} = Set.univ from by
        ext e; simp [C₂, v₀, v₁, banana_isLink]]
    norm_num
  have h10 : C₂.lapMatrix v₁ v₀ = -2 :=
    (C₂.isSymm_lapMatrix.apply v₁ v₀).symm.trans h01
  have hspec := twoVertexLaplacianSpec C₂ v₀ v₁ hne hcov 2 h00 h11 h01 h10
  refine ⟨by linarith [hspec.1], fun t ↦ ?_⟩; rw [hspec.2 t]; norm_num

/-- Concrete witness on the two-edge digon `C₂` (`Graph.banana (0 : Fin 2) 1 Set.univ`):
its algebraic connectivity equals `4`. -/
theorem algebraicConnectivity_banana_fin_two :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)).algebraicConnectivity = 4 :=
  banana_fin_two_spec.1

/-- Concrete witness on the two-edge digon `C₂` (`Graph.banana (0 : Fin 2) 1 Set.univ`):
its heat-kernel theta series equals `1 + Real.exp (-4 * t)`. -/
theorem thetaSeries_banana_fin_two (t : ℝ) :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)).thetaSeries t = 1 + Real.exp (-4 * t) :=
  banana_fin_two_spec.2 t

/-- Concrete non-isospectrality witness: `K₂` (`Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))`) and
the two-edge digon `C₂` (`Graph.banana (0 : Fin 2) 1 Set.univ`) are not isospectral. -/
theorem not_isospectral_ofSimpleGraph_top_fin_two_banana :
    ¬ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).Isospectral
        (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)) := by
  intro h; have halg := h.algebraicConnectivity_eq
  rw [algebraicConnectivity_ofSimpleGraph_top_fin_two, algebraicConnectivity_banana_fin_two] at halg
  norm_num at halg

/-- Concrete Kronecker-sum witness on `K₂ □ K₂` (`C₄`): its algebraic connectivity equals
`min 2 2 = 2`. -/
theorem algebraicConnectivity_ofSimpleGraph_boxProd_top_fin_two :
    (Graph.ofSimpleGraph
        ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2)))).algebraicConnectivity =
      2 := by
  rw [ofSimpleGraph_boxProd_algebraicConnectivity (⊤ : SimpleGraph (Fin 2))
      (⊤ : SimpleGraph (Fin 2)) (by simp) (by simp),
    algebraicConnectivity_ofSimpleGraph_top_fin_two, min_self]

/-- Concrete Kronecker-sum witness on `K₂ □ K₂` (`C₄`): its heat-kernel theta series equals
`(1 + Real.exp (-2 * t)) ^ 2`. -/
theorem thetaSeries_ofSimpleGraph_boxProd_top_fin_two (t : ℝ) :
    (Graph.ofSimpleGraph ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2)))).thetaSeries t =
      (1 + Real.exp (-2 * t)) ^ 2 := by
  rw [ofSimpleGraph_boxProd_thetaSeries, thetaSeries_ofSimpleGraph_top_fin_two, sq]

end ThetaAndKronecker

end Graph
