module

public import PaperLib.Combinatorics.Hypergraph.Linear
public import PaperLib.Combinatorics.Hypergraph.LinearTuran
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius

import PaperLib.Combinatorics.Hypergraph.LinearShadowSpectral

/-!
# Linear Hypergraph Spectral Bounds and Gao–Chang–Hou Extremal Theorem

This module develops spectral hypergraph inequalities for uniform and linear uniform hypergraphs
on canonical `Hypergraph V` and `TauCeti.UniformHypergraph r V` carriers under standard Lean axioms,
and proves the Gao–Chang–Hou (2022) spectral Turán theorem for $K_{r+1}^+$-free linear
$r$-uniform hypergraphs together with its general-vertex-type and edge-count corollaries:

1. **Cooper–Dutle degree bounds and spectral monotonicity (standard Lean axioms)**:
   - `Hypergraph.spectralRadius_eq_zero_of_edgeSet_empty`: `1 ≤ r` and `E(H) = ∅` imply
     `H.spectralRadius r = 0`.
   - `Hypergraph.mul_size_div_card_le_spectralRadius`, `Hypergraph.spectralRadius_le_maxDegree`,
     and `Hypergraph.cooper_dutle_spectralRadius_bounds`: Cooper–Dutle's sandwich
     `r * H.size / |V| ≤ H.spectralRadius r ≤ H.maxDegree` for `2 ≤ r` on nonempty finite `V`.
   - `Hypergraph.spectralRadius_mono_of_isSubhypergraph`: monotonicity under `IsSubhypergraph`.
   - `Hypergraph.spectralRadius_two_eq_primalGraph`: for `2`-uniform hypergraphs,
     `H.spectralRadius 2 = H.primalGraph.adjSpectralRadius`.
2. **Uniform hypergraph spectral invariance (standard Lean axioms)**:
   - `TauCeti.UniformHypergraph.spectralRadius_eq_zero_of_edges_empty`,
     `TauCeti.UniformHypergraph.spectralRadius_le_of_embeds`,
     `TauCeti.UniformHypergraph.spectralRadius_mapEquiv`, and
     `TauCeti.UniformHypergraph.spectralRadius_activeCore`.
3. **2-Uniform Mantel/Nosal bound and sharpness witnesses (standard Lean axioms)**:
   - `Hypergraph.nosal_mantel_linear_two_uniform` and
     `Hypergraph.nosal_mantel_four_mul_card_edges_le`: for $K_3^+$-free `2`-uniform hypergraphs
     `H`, `H.toHypergraph.spectralRadius 2 ≤ |V| / 2` and `4 * #H.edges ≤ |V| ^ 2`.
   - `Hypergraph.fano_cooper_dutle_witness`,
     `Hypergraph.complete_three_fin_four_cooper_dutle_witness`,
     `Hypergraph.complete_two_fin_three_spectral_sharpness`, and
     `Hypergraph.exists_not_isLinear_expansion_top_free_spectralRadius_gt`: concrete Cooper–Dutle
     evaluations on the Fano plane and $K_4^{(3)}$, $K_3$ sharpness for $K_3^+$-freeness at
     `r = 2`, and `3`-uniform star witnesses on every `n ≥ 4` showing that `H.IsLinear` cannot be
     dropped.
4. **Gao–Chang–Hou theorem and corollaries (standard Lean axioms)**:
   - `Hypergraph.gao_chang_hou_linear_spectral_radius`: Gao, Chang, and Hou (2022),
     *SIAM J. Discrete Math.* 36(2):1000–1011, Theorem 1.1, proved unconditionally via the primal
     shadow spectral Turán theorem (`PaperLib.Combinatorics.Hypergraph.LinearShadowSpectral`).
   - `Hypergraph.isLinear_expansion_top_free_spectralRadius_le` and
     `Hypergraph.isLinear_expansion_top_free_sq_mul_card_edges_le`: unified bound for all `2 ≤ r`
     and arbitrary finite vertex types `V`, plus the asymptotic Mantel/Turán edge bound
     `r ^ 2 * #H.edges ≤ |V| ^ 2`.

## Main declarations

- `Hypergraph.spectralRadius_eq_zero_of_edgeSet_empty`,
  `Hypergraph.mul_size_div_card_le_spectralRadius`, `Hypergraph.spectralRadius_le_maxDegree`,
  `Hypergraph.cooper_dutle_spectralRadius_bounds`,
  `Hypergraph.spectralRadius_mono_of_isSubhypergraph`,
  `Hypergraph.spectralRadius_two_eq_primalGraph`,
  `Hypergraph.nosal_mantel_linear_two_uniform`, `Hypergraph.nosal_mantel_four_mul_card_edges_le`
- `TauCeti.UniformHypergraph.spectralRadius_eq_zero_of_edges_empty`,
  `TauCeti.UniformHypergraph.spectralRadius_le_of_embeds`,
  `TauCeti.UniformHypergraph.spectralRadius_mapEquiv`,
  `TauCeti.UniformHypergraph.spectralRadius_activeCore`
- `Hypergraph.fano_cooper_dutle_witness`,
  `Hypergraph.complete_three_fin_four_cooper_dutle_witness`,
  `Hypergraph.complete_two_fin_three_spectral_sharpness`,
  `Hypergraph.exists_not_isLinear_expansion_top_free_spectralRadius_gt`
- `Hypergraph.gao_chang_hou_linear_spectral_radius`,
  `Hypergraph.isLinear_expansion_top_free_spectralRadius_le`,
  `Hypergraph.isLinear_expansion_top_free_sq_mul_card_edges_le`

## References

* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace Hypergraph

private lemma spectralRadius_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (r : ℕ) (H : Hypergraph V) : H.spectralRadius r = 0 := by
  rw [spectralRadius_def, Hypermatrix.spectralRadius_def]
  have hempty : { t : ℝ | ∃ μ : ℂ,
      Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex (H.adjTensor r)) μ ∧
        t = ‖μ‖ } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, ⟨z, hz⟩, _⟩ ↦ hz.1 (Subsingleton.elim z 0)
  rw [hempty, Real.sSup_empty]

/-! ### Section 1: Cooper–Dutle degree bounds and 2-uniform graph correspondence -/

section CooperDutleAndMonotonicity

/-- An edgeless hypergraph on a finite vertex type has order-`r` spectral radius `0` (`1 ≤ r`). -/
theorem spectralRadius_eq_zero_of_edgeSet_empty {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    {H : Hypergraph V} (hE : E(H) = ∅) : H.spectralRadius r = 0 := by
  refine le_antisymm ?_ (H.spectralRadius_nonneg r)
  rw [H.spectralRadius_def, Hypermatrix.spectralRadius_def]
  refine Real.sSup_nonpos ?_
  rintro _ ⟨μ, ⟨z, hz⟩, rfl⟩
  have hle := Hypermatrix.norm_le_sum_abs_of_isEigenvector_toComplex hr hz
  have hsum0 : (∑ m : Fin r → V, |H.adjTensor r m|) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by classical simp [adjTensor_apply, hE]
  calc ‖μ‖ ≤ ∑ m : Fin r → V, |H.adjTensor r m| := by
        simpa [Hypermatrix.toComplex_apply] using hle
    _ = 0 := hsum0

/-- **Cooper–Dutle (2012) average-degree lower bound**: for `2 ≤ r` and an `r`-uniform hypergraph
`H` on a nonempty finite vertex type `V`, `r * H.size / |V| ≤ H.spectralRadius r`. -/
theorem mul_size_div_card_le_spectralRadius {V : Type*} [Fintype V] [Nonempty V] {r : ℕ}
    (hr : 2 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r) :
    (r : ℝ) * (H.size : ℝ) / (Fintype.card V : ℝ) ≤ H.spectralRadius r := by
  have heval := H.eval_adjTensor_uniformVec (by omega) hU
  have hsum : (∑ i : V, (H.degree i : ℝ)) = (r : ℝ) * (H.size : ℝ) := by
    exact_mod_cast hU.sum_degree_eq_mul_size_univ
  rw [hsum, one_div_mul_eq_div] at heval
  rw [← heval, H.spectralRadius_def]
  exact Hypermatrix.eval_le_spectralRadius hr (H.isSymmetric_adjTensor r)
    (H.isNonneg_adjTensor r) (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))

/-- **Cooper–Dutle (2012) maximum-degree upper bound**: for `2 ≤ r` and an `r`-uniform hypergraph
`H` on a nonempty finite vertex type `V`, `H.spectralRadius r ≤ H.maxDegree`. -/
theorem spectralRadius_le_maxDegree {V : Type*} [Fintype V] [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hU : H.IsUniform r) :
    H.spectralRadius r ≤ (H.maxDegree : ℝ) := by
  let x := Hypermatrix.principalEigenvector hr (H.adjTensor r)
  have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r V :=
    Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr (H.adjTensor r)
  have heig : (H.adjTensor r).IsEigenvector (H.spectralRadius r) x := by
    rw [H.spectralRadius_def]
    exact Hypermatrix.isEigenvector_principalEigenvector hr (H.isSymmetric_adjTensor r)
      (H.isNonneg_adjTensor r)
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) x Finset.univ_nonempty
  have hi₀_pos : 0 < x i₀ := by
    have hx_ne : x ≠ 0 := heig.1
    obtain ⟨i₁, hi₁⟩ : ∃ i : V, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    have hi₁_pos : 0 < x i₁ := lt_of_le_of_ne (hx_sph.1 i₁) hi₁.symm
    exact lt_of_lt_of_le hi₁_pos (hmax i₁ (Finset.mem_univ i₁))
  have hpow_pos : 0 < x i₀ ^ (r - 1) := pow_pos hi₀_pos (r - 1)
  have hcontract_eq : Hypermatrix.contract (H.adjTensor r) x i₀ =
      H.spectralRadius r * x i₀ ^ (r - 1) := by
    simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using congrFun heig.2 i₀
  have hcontract_le : Hypermatrix.contract (H.adjTensor r) x i₀ ≤
      (H.degree i₀ : ℝ) * x i₀ ^ (r - 1) := by
    classical
    rw [H.contract_adjTensor_apply (by omega) hU x i₀]
    calc (∑ e ∈ H.incEdgeFinset i₀, ∏ v ∈ e.erase i₀, x v)
        ≤ ∑ e ∈ H.incEdgeFinset i₀, x i₀ ^ (r - 1) := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            rcases mem_incEdgeFinset.mp he with ⟨heE, hi₀e⟩
            have hcard_e : #e = r := hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)
            have hcard_erase : #(e.erase i₀) = r - 1 := by
              rw [Finset.card_erase_of_mem hi₀e, hcard_e]
            calc (∏ v ∈ e.erase i₀, x v)
                ≤ ∏ _v ∈ e.erase i₀, x i₀ :=
                  Finset.prod_le_prod₀ (fun v _ ↦ hx_sph.1 v)
                    (fun v _ ↦ hmax v (Finset.mem_univ v))
              _ = x i₀ ^ (r - 1) := by
                  rw [Finset.prod_const, hcard_erase]
      _ = (H.degree i₀ : ℝ) * x i₀ ^ (r - 1) := by
            rw [Finset.sum_const, H.card_incEdgeFinset i₀, nsmul_eq_mul]
  have hdeg_le : (H.degree i₀ : ℝ) ≤ (H.maxDegree : ℝ) := by
    exact_mod_cast (by
      by_cases hi₀V : i₀ ∈ V(H)
      · exact H.degree_le_maxDegree (Set.toFinite V(H)) hi₀V
      · rw [H.degree_eq_zero_of_notMem hi₀V]; exact Nat.zero_le _ : H.degree i₀ ≤ H.maxDegree)
  have hmul : H.spectralRadius r * x i₀ ^ (r - 1) ≤ (H.maxDegree : ℝ) * x i₀ ^ (r - 1) :=
    hcontract_eq ▸ hcontract_le.trans (mul_le_mul_of_nonneg_right hdeg_le hpow_pos.le)
  exact le_of_mul_le_mul_right hmul hpow_pos

/-- **Cooper–Dutle (2012, Theorem 3.8) degree sandwich**: for `2 ≤ r` and an `r`-uniform
hypergraph `H` on a nonempty finite vertex type `V`,
`r * H.size / |V| ≤ H.spectralRadius r ≤ H.maxDegree`. -/
theorem cooper_dutle_spectralRadius_bounds {V : Type*} [Fintype V] [Nonempty V] {r : ℕ}
    (hr : 2 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r) :
    (r : ℝ) * (H.size : ℝ) / (Fintype.card V : ℝ) ≤ H.spectralRadius r ∧
      H.spectralRadius r ≤ (H.maxDegree : ℝ) :=
  ⟨mul_size_div_card_le_spectralRadius hr hU, spectralRadius_le_maxDegree hr hU⟩

/-- Monotonicity of `Hypergraph.spectralRadius r` (`2 ≤ r`) under subhypergraph inclusion. -/
theorem spectralRadius_mono_of_isSubhypergraph {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r)
    {H₁ H₂ : Hypergraph V} (hsub : H₁.IsSubhypergraph H₂) :
    H₁.spectralRadius r ≤ H₂.spectralRadius r := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [spectralRadius_eq_zero_of_isEmpty, spectralRadius_eq_zero_of_isEmpty]
  · rw [H₁.spectralRadius_def, H₂.spectralRadius_def]
    refine Hypermatrix.spectralRadius_mono hr (H₁.isSymmetric_adjTensor r)
      (H₁.isNonneg_adjTensor r) (H₂.isSymmetric_adjTensor r) fun m ↦ ?_
    classical
    rw [adjTensor_apply, adjTensor_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsub.2 h1) h2
    · positivity
    · exact le_rfl

private lemma adjTensor_two_apply_eq_primalGraph_adjMatrix {V : Type*} {H : Hypergraph V}
    (hU : H.IsUniform 2) [DecidableRel H.primalGraph.Adj] (u v : V) :
    H.adjTensor 2 ![u, v] = H.primalGraph.adjMatrix ℝ u v := by
  classical
  have hiff : Set.range (![u, v] : Fin 2 → V) ∈ E(H) ↔ H.primalGraph.Adj u v := by
    have hrange : Set.range (![u, v] : Fin 2 → V) = ({u, v} : Set V) := by
      ext w
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hrange, primalGraph_adj, Adj, and_self_left]
    constructor
    · intro hE
      have hcard : ({u, v} : Set V).ncard = 2 := hU.ncard_eq hE
      have huv : u ≠ v := by
        intro h
        subst h
        simp at hcard
      exact ⟨huv, {u, v}, hE, Set.mem_insert u {v}, Set.mem_insert_of_mem u (Set.mem_singleton v)⟩
    · rintro ⟨huv, e, heE, hue, hve⟩
      have hfin : e.Finite := hU.finite_of_mem heE
      have hsub : ({u, v} : Set V) ⊆ e :=
        Set.insert_subset hue (Set.singleton_subset_iff.mpr hve)
      have hcard_le : e.ncard ≤ ({u, v} : Set V).ncard := by
        rw [hU.ncard_eq heE, Set.ncard_pair huv]
      have heq : ({u, v} : Set V) = e := Set.eq_of_subset_of_ncard_le hsub hcard_le hfin
      exact heq ▸ heE
  rw [adjTensor_apply, SimpleGraph.adjMatrix_apply]
  by_cases hadj : H.primalGraph.Adj u v
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mpr hadj)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim)]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hadj (hiff.mp h)).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hadj h).elim)]

private lemma eval_adjTensor_two_eq_dotProduct_adjMatrix {V : Type*} [Fintype V]
    {H : Hypergraph V} (hU : H.IsUniform 2) [DecidableRel H.primalGraph.Adj] (x : V → ℝ) :
    Hypermatrix.eval (H.adjTensor 2) x = x ⬝ᵥ (H.primalGraph.adjMatrix ℝ *ᵥ x) := by
  let e : (V × V) ≃ (Fin 2 → V) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun m ↦ (m 0, m 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun m ↦ funext fun j ↦ by fin_cases j <;> rfl }
  rw [Hypermatrix.eval_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, e, Equiv.coe_fn_mk,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    adjTensor_two_apply_eq_primalGraph_adjMatrix hU]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- **2-uniform spectral equivalence**: for every `2`-uniform hypergraph `H` on a finite vertex
type `V`, the hypergraph tensor spectral radius `H.spectralRadius 2` agrees with the graph
adjacency spectral radius `H.primalGraph.adjSpectralRadius`. -/
theorem spectralRadius_two_eq_primalGraph {V : Type*} [Fintype V] {H : Hypergraph V}
    (hU : H.IsUniform 2) [DecidableRel H.primalGraph.Adj] :
    H.spectralRadius 2 = H.primalGraph.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [spectralRadius_eq_zero_of_isEmpty, SimpleGraph.adjSpectralRadius_isEmpty]
  · refine le_antisymm ?_ ?_
    · let x := Hypermatrix.principalEigenvector (by decide : 2 ≤ 2) (H.adjTensor 2)
      have hx_sph : x ∈ Hypermatrix.unitSphereNonneg 2 V :=
        Hypermatrix.principalEigenvector_mem_unitSphereNonneg (by decide : 2 ≤ 2) (H.adjTensor 2)
      have hdot : x ⬝ᵥ x = 1 := by simpa [dotProduct, sq] using hx_sph.2
      rw [H.spectralRadius_def, Hypermatrix.spectralRadius_eq_eval_principalEigenvector
        (by decide : 2 ≤ 2) (H.isSymmetric_adjTensor 2) (H.isNonneg_adjTensor 2),
        eval_adjTensor_two_eq_dotProduct_adjMatrix hU]
      simpa [hdot] using H.primalGraph.adjSpectralRadius_dotProduct_mulVec_le x
    · obtain ⟨v, hv_nn, hv_unit, hv_eig⟩ :=
        H.primalGraph.exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hv_sph : v ∈ Hypermatrix.unitSphereNonneg 2 V :=
        ⟨hv_nn, by simpa [dotProduct, sq] using hv_unit⟩
      have hρ : H.primalGraph.adjSpectralRadius =
          v ⬝ᵥ (H.primalGraph.adjMatrix ℝ *ᵥ v) := by
        rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
      rw [hρ, ← eval_adjTensor_two_eq_dotProduct_adjMatrix hU, H.spectralRadius_def]
      exact Hypermatrix.eval_le_spectralRadius (by decide : 2 ≤ 2) (H.isSymmetric_adjTensor 2)
        (H.isNonneg_adjTensor 2) hv_sph

end CooperDutleAndMonotonicity

end Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### Section 2: Uniform hypergraph spectral monotonicity, relabeling, and active core -/

section SpectralInvariance

/-- An edgeless `r`-uniform hypergraph on a finite vertex type has spectral radius `0` (`1 ≤ r`). -/
theorem spectralRadius_eq_zero_of_edges_empty {r : ℕ} {V : Type*} [Fintype V]
    (H : UniformHypergraph r V) (hr : 1 ≤ r) (hE : H.edges = ∅) :
    H.toHypergraph.spectralRadius r = 0 := by
  refine Hypergraph.spectralRadius_eq_zero_of_edgeSet_empty hr ?_
  ext e
  simp [toHypergraph_edgeSet, hE]

/-- **Embedding monotonicity of spectral radius**: if `F` embeds into `H` (`2 ≤ r`), then
`F.toHypergraph.spectralRadius r ≤ H.toHypergraph.spectralRadius r`. -/
theorem spectralRadius_le_of_embeds {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) {H : UniformHypergraph r V} (hr : 2 ≤ r) (h : F.Embeds H) :
    F.toHypergraph.spectralRadius r ≤ H.toHypergraph.spectralRadius r := by
  rcases isEmpty_or_nonempty U with _ | ⟨⟨u₀⟩⟩
  · rw [Hypergraph.spectralRadius_eq_zero_of_isEmpty]
    exact H.toHypergraph.spectralRadius_nonneg r
  · rcases embeds_iff.mp h with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    have : Nonempty U := ⟨u₀⟩
    have : Nonempty V := ⟨f u₀⟩
    let x := Hypermatrix.principalEigenvector hr (F.toHypergraph.adjTensor r)
    have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r U :=
      Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr (F.toHypergraph.adjTensor r)
    let y : V → ℝ := fun v ↦ ∑ u : U, if f u = v then x u else 0
    have hy_app : ∀ u₀ : U, y (f u₀) = x u₀ := fun u₀ ↦ by
      refine (Finset.sum_eq_single u₀ ?_ ?_).trans (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
      · intro u _ hu
        exact ite_eq_right_iff.mpr fun heq ↦ (hu (hinj heq)).elim
      · intro hnot
        exact absurd (Finset.mem_univ u₀) hnot
    have hy_zero : ∀ v : V, v ∉ Finset.univ.image f → y v = 0 := fun v hv ↦ by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : f u ≠ v := fun heq ↦ hv (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq⟩)
      simp [hne]
    have hy_sph : y ∈ Hypermatrix.unitSphereNonneg r V := by
      refine ⟨fun v ↦ Finset.sum_nonneg fun u _ ↦ by
          split_ifs
          · exact hx_sph.1 u
          · exact le_rfl, ?_⟩
      calc (∑ v : V, y v ^ r)
          = ∑ v ∈ Finset.univ.image f, y v ^ r := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
              intro v _ hv
              simp [hy_zero v hv, zero_pow (by omega : r ≠ 0)]
        _ = ∑ u : U, y (f u) ^ r := Finset.sum_image fun a _ b _ hab ↦ hinj hab
        _ = ∑ u : U, x u ^ r := Finset.sum_congr rfl fun u _ ↦ by rw [hy_app u]
        _ = 1 := hx_sph.2
    have heval_le : Hypermatrix.eval (F.toHypergraph.adjTensor r) x ≤
        Hypermatrix.eval (H.toHypergraph.adjTensor r) y := by
      classical
      rw [F.toHypergraph.eval_adjTensor (by omega) F.isUniform_toHypergraph x,
        H.toHypergraph.eval_adjTensor (by omega) H.isUniform_toHypergraph y]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
      have hsub_img : F.toHypergraph.edgeFinset.image (Finset.image f) ⊆
          H.toHypergraph.edgeFinset := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
        rw [Hypergraph.mem_edgeFinset, coe_mem_toHypergraph_edgeSet] at he ⊢
        exact hhom.image_mem he
      have hprod_eq :
          (∑ e ∈ F.toHypergraph.edgeFinset, ∏ u ∈ e, x u) =
            ∑ s ∈ F.toHypergraph.edgeFinset.image (Finset.image f), ∏ v ∈ s, y v := by
        rw [Finset.sum_image fun e₁ _ e₂ _ heq ↦ Finset.image_injective hinj heq]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.prod_image fun a _ b _ hab ↦ hinj hab]
        exact Finset.prod_congr rfl fun u _ ↦ (hy_app u).symm
      rw [hprod_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun s _ _ ↦
        Finset.prod_nonneg fun v _ ↦ hy_sph.1 v
    rw [F.toHypergraph.spectralRadius_def,
      Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
        (F.toHypergraph.isSymmetric_adjTensor r) (F.toHypergraph.isNonneg_adjTensor r)]
    exact heval_le.trans (by
      rw [H.toHypergraph.spectralRadius_def]
      exact Hypermatrix.eval_le_spectralRadius hr (H.toHypergraph.isSymmetric_adjTensor r)
        (H.toHypergraph.isNonneg_adjTensor r) hy_sph)

/-- **Relabeling invariance of spectral radius**: pushing forward along a vertex bijection
`φ : U ≃ V` preserves `H.toHypergraph.spectralRadius r` (`2 ≤ r`). -/
theorem spectralRadius_mapEquiv {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (H : UniformHypergraph r U) (hr : 2 ≤ r) (φ : U ≃ V) :
    (H.mapEquiv φ).toHypergraph.spectralRadius r = H.toHypergraph.spectralRadius r := by
  classical
  exact le_antisymm
    ((H.mapEquiv φ).spectralRadius_le_of_embeds hr
      (H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.embeds)
    (H.spectralRadius_le_of_embeds hr (H.isoMapEquiv φ).isInducedEmbed.isEmbed.embeds)

/-- **Active-core spectral invariance**: deleting isolated vertices preserves the order-`r`
spectral radius (`2 ≤ r`). -/
theorem spectralRadius_activeCore {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hr : 2 ≤ r) :
    H.activeCore.toHypergraph.spectralRadius r = H.toHypergraph.spectralRadius r := by
  rcases H.edges.eq_empty_or_nonempty with hemp | hne
  · have hemp_core : H.activeCore.edges = ∅ := by
      rw [← Finset.card_eq_zero, H.card_edges_activeCore, Finset.card_eq_zero]
      exact hemp
    rw [H.activeCore.spectralRadius_eq_zero_of_edges_empty (by omega) hemp_core,
      H.spectralRadius_eq_zero_of_edges_empty (by omega) hemp]
  · refine le_antisymm (H.activeCore.spectralRadius_le_of_embeds hr H.activeCore_embeds_self) ?_
    rcases hne with ⟨e₀, he₀⟩
    have he₀_pos : 0 < e₀.card := by rw [H.edge_card e₀ he₀]; omega
    obtain ⟨v₀, hv₀e⟩ := Finset.card_pos.mp he₀_pos
    have : Nonempty ↥H.activeVertices := ⟨⟨v₀, mem_activeVertices_iff.mpr ⟨e₀, he₀, hv₀e⟩⟩⟩
    have : Nonempty V := ⟨v₀⟩
    rcases eq_or_lt_of_le (H.toHypergraph.spectralRadius_nonneg r) with hzero | hpos
    · rw [← hzero]
      exact H.activeCore.toHypergraph.spectralRadius_nonneg r
    · let x := Hypermatrix.principalEigenvector hr (H.toHypergraph.adjTensor r)
      have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r V :=
        Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr (H.toHypergraph.adjTensor r)
      have heig : (H.toHypergraph.adjTensor r).IsEigenvector (H.toHypergraph.spectralRadius r) x :=
        by
          rw [H.toHypergraph.spectralRadius_def]
          exact Hypermatrix.isEigenvector_principalEigenvector hr
            (H.toHypergraph.isSymmetric_adjTensor r) (H.toHypergraph.isNonneg_adjTensor r)
      have hx_iso : ∀ v : V, v ∉ H.activeVertices → x v = 0 := fun v hv ↦ by
        have hinc_empty : H.toHypergraph.incEdgeFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Hypergraph.mem_incEdgeFinset, coe_mem_toHypergraph_edgeSet] at he
          exact hv (mem_activeVertices_iff.mpr ⟨e, he⟩)
        have hcontr : Hypermatrix.contract (H.toHypergraph.adjTensor r) x v = 0 := by
          rw [H.toHypergraph.contract_adjTensor_apply (by omega) H.isUniform_toHypergraph x v,
            hinc_empty, Finset.sum_empty]
        have heqv := congrFun heig.2 v
        simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at heqv
        rw [hcontr] at heqv
        have hpow0 : x v ^ (r - 1) = 0 := (mul_eq_zero.mp heqv.symm).resolve_left hpos.ne'
        exact eq_zero_of_pow_eq_zero hpow0
      let y : ↥H.activeVertices → ℝ := fun v ↦ x v.val
      have hy_sph : y ∈ Hypermatrix.unitSphereNonneg r ↥H.activeVertices := by
        refine ⟨fun v ↦ hx_sph.1 v.val, ?_⟩
        calc (∑ v : ↥H.activeVertices, y v ^ r)
            = ∑ v ∈ H.activeVertices, x v ^ r :=
                Finset.sum_coe_sort H.activeVertices fun v ↦ x v ^ r
          _ = ∑ v : V, x v ^ r := by
                rw [← Finset.sum_subset (Finset.subset_univ H.activeVertices)]
                intro v _ hv
                simp [hx_iso v hv, zero_pow (by omega : r ≠ 0)]
          _ = 1 := hx_sph.2
      have heval_eq : Hypermatrix.eval (H.activeCore.toHypergraph.adjTensor r) y =
          Hypermatrix.eval (H.toHypergraph.adjTensor r) x := by
        rw [H.activeCore.toHypergraph.eval_adjTensor (by omega)
            H.activeCore.isUniform_toHypergraph y,
          H.toHypergraph.eval_adjTensor (by omega) H.isUniform_toHypergraph x]
        congr 1
        refine Finset.sum_bij (fun f _ ↦ f.image Subtype.val) ?_ ?_ ?_ ?_
        · intro f hf
          rw [Hypergraph.mem_edgeFinset, coe_mem_toHypergraph_edgeSet, edges_activeCore] at hf
          rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
          have hsub : (e.subtype (· ∈ H.activeVertices)).image Subtype.val = e := by
            ext v
            simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hve⟩ ↦ hve, fun hve ↦ ⟨mem_activeVertices_iff.mpr ⟨e, he, hve⟩, hve⟩⟩
          rw [hsub, Hypergraph.mem_edgeFinset, coe_mem_toHypergraph_edgeSet]
          exact he
        · intro _ _ _ _ heq
          exact Finset.image_injective Subtype.val_injective heq
        · intro e he
          rw [Hypergraph.mem_edgeFinset, coe_mem_toHypergraph_edgeSet] at he
          refine ⟨e.subtype (· ∈ H.activeVertices), ?_, ?_⟩
          · rw [Hypergraph.mem_edgeFinset, coe_mem_toHypergraph_edgeSet, edges_activeCore]
            exact Finset.mem_image_of_mem _ he
          · ext v
            simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hve⟩ ↦ hve, fun hve ↦ ⟨mem_activeVertices_iff.mpr ⟨e, he, hve⟩, hve⟩⟩
        · intro f _
          rw [Finset.prod_image fun a _ b _ hab ↦ Subtype.val_injective hab]
      rw [H.toHypergraph.spectralRadius_def,
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
          (H.toHypergraph.isSymmetric_adjTensor r) (H.toHypergraph.isNonneg_adjTensor r),
        ← heval_eq, H.activeCore.toHypergraph.spectralRadius_def]
      exact Hypermatrix.eval_le_spectralRadius hr
        (H.activeCore.toHypergraph.isSymmetric_adjTensor r)
        (H.activeCore.toHypergraph.isNonneg_adjTensor r) hy_sph

end SpectralInvariance

end TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### Section 3: The `r = 2` Nosal–Mantel bound and concrete spectral witnesses -/

section NosalAndWitnesses

/-- **Nosal–Mantel spectral theorem (`r = 2` base case)**: every $K_3^+$-free `2`-uniform
hypergraph `H` on a finite vertex type `V` satisfies `H.toHypergraph.spectralRadius 2 ≤ |V| / 2`.
(Note that every `2`-uniform hypergraph is automatically linear.) -/
theorem nosal_mantel_linear_two_uniform {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 2 V}
    (hfree : ¬ (TauCeti.UniformHypergraph.graphExpansion
      (⊤ : SimpleGraph (Fin 3)) 2 (by decide)).Embeds H) :
    H.toHypergraph.spectralRadius 2 ≤ (Fintype.card V : ℝ) / 2 := by
  classical
  let G : SimpleGraph V := H.primalGraph
  have hcf : G.CliqueFree 3 := by
    intro s hs
    have hcard : Fintype.card s = 3 := by simpa using hs.card_eq
    let φ : Fin 3 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let g : Fin 3 → V := fun i ↦ (φ i : V)
    have hginj : Function.Injective g := Subtype.val_injective.comp φ.injective
    have hgadj : ∀ {a b : Fin 3}, a ≠ b → G.Adj (g a) (g b) := fun {a b} hab ↦
      hs.isClique (φ a).property (φ b).property (fun hEq ↦ hab (φ.injective (Subtype.ext hEq)))
    let f : Fin 3 ⊕ (⊤ : SimpleGraph (Fin 3)).edgeSet × Fin (2 - 2) → V
      | Sum.inl i => g i
      | Sum.inr p => Fin.elim0 p.2
    have hfinj : Function.Injective f := by
      intro x y hxy
      cases x with
      | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (hginj hxy)
          | inr q => exact Fin.elim0 q.2
      | inr p => exact Fin.elim0 p.2
    have hhom : (TauCeti.UniformHypergraph.graphExpansion
        (⊤ : SimpleGraph (Fin 3)) 2 (by decide)).IsHom H f := by
      rw [TauCeti.UniformHypergraph.isHom_iff]
      intro e he
      rcases TauCeti.UniformHypergraph.mem_edges_graphExpansion_iff.mp he with ⟨eG, rfl⟩
      rcases eG with ⟨sG, hsG⟩
      refine Sym2.ind (fun a b hab ↦ ?_) sG hsG
      have hne : a ≠ b := ((⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp hab).ne
      have hadj : G.Adj (g a) (g b) := hgadj hne
      rcases TauCeti.UniformHypergraph.primalGraph_adj.mp hadj with ⟨hgne, e', he', hga, hgb⟩
      have he'_card : #e' = 2 := H.edge_card e' he'
      have hsub : {g a, g b} ⊆ e' := Finset.insert_subset hga (Finset.singleton_subset_iff.mpr hgb)
      have hpair_card : ({g a, g b} : Finset V).card = 2 := Finset.card_pair hgne
      have heq_e' : ({g a, g b} : Finset V) = e' :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have himg : (s(a, b).toFinset.map Function.Embedding.inl ∪
          Finset.univ.map ⟨fun i : Fin (2 - 2) ↦ Sum.inr (⟨s(a, b), hab⟩, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩).image f = {g a, g b} := by
        have hinr : (Finset.univ : Finset (Fin (2 - 2))) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
        rw [hinr, Finset.map_empty, Finset.union_empty]
        ext v
        simp only [f, g, Finset.mem_image, Finset.mem_map, Function.Embedding.inl_apply,
          Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨x, ⟨a', ha', rfl⟩, rfl⟩
          rcases ha' with rfl | rfl <;> tauto
        · rintro (rfl | rfl)
          · exact ⟨Sum.inl a, ⟨a, Or.inl rfl, rfl⟩, rfl⟩
          · exact ⟨Sum.inl b, ⟨b, Or.inr rfl, rfl⟩, rfl⟩
      rw [himg, heq_e']
      exact he'
    exact hfree (TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj, hhom⟩⟩)
  have hwilf := hcf.adjSpectralRadius_le_one_sub_inv_mul_card (by decide : 1 ≤ 2)
  have hG_eq : H.toHypergraph.spectralRadius 2 = G.adjSpectralRadius := by
    have hspec := spectralRadius_two_eq_primalGraph (H := H.toHypergraph) H.isUniform_toHypergraph
    have hiso : H.toHypergraph.primalGraph ≃g G :=
      { toEquiv := Equiv.refl V
        map_rel_iff' := by simp [G, TauCeti.UniformHypergraph.primalGraph_def] }
    exact hspec.trans hiso.adjSpectralRadius_eq
  rw [hG_eq]
  linarith

/-- Unconditional Mantel edge-count corollary of `nosal_mantel_linear_two_uniform` (`r = 2`,
standard Lean axioms): every $K_3^+$-free `2`-uniform hypergraph on `V` satisfies
`4 * #H.edges ≤ Fintype.card V ^ 2`. -/
theorem nosal_mantel_four_mul_card_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph 2 V}
    (hfree : ¬ (TauCeti.UniformHypergraph.graphExpansion
      (⊤ : SimpleGraph (Fin 3)) 2 (by decide)).Embeds H) :
    4 * #H.edges ≤ Fintype.card V ^ 2 := by
  rcases isEmpty_or_nonempty V with _ | _
  · have hemp : H.edges = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have hpos : 0 < #e := by rw [H.edge_card e he]; decide
      obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
      exact IsEmpty.false v
    simp [hemp]
  · have hlb := mul_size_div_card_le_spectralRadius (by decide : 2 ≤ 2) H.isUniform_toHypergraph
    have hub := nosal_mantel_linear_two_uniform hfree
    rw [TauCeti.UniformHypergraph.toHypergraph_size] at hlb
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hreal : (2 : ℝ) * (#H.edges : ℝ) / (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      exact_mod_cast hlb.trans hub
    have hmul : (4 : ℝ) * (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have h' := (div_le_div_iff₀ hcard_pos (by norm_num : (0 : ℝ) < 2)).mp hreal
      nlinarith
    exact_mod_cast hmul

/-- **Fano plane Cooper–Dutle witness (standard Lean axioms)**:
`TauCeti.UniformHypergraph.fanoLinearHypergraph` on `Fin 7` is linear, $K_4^+$-free (by vertex
count `10 > 7`), `3`-regular with `7` hyperedges (`maxDegree = 3`), has spectral radius `3`, and
strictly exceeds `7 / 3`, demonstrating that `N > 7` is necessary when `r = 3` in
Gao–Chang–Hou's theorem. -/
theorem fano_cooper_dutle_witness :
    let F := TauCeti.UniformHypergraph.fanoLinearHypergraph
    F.IsLinear ∧
      ¬ (TauCeti.UniformHypergraph.graphExpansion
        (⊤ : SimpleGraph (Fin 4)) 3 (by decide)).Embeds F ∧
      F.toHypergraph.size = 7 ∧
      F.toHypergraph.maxDegree = 3 ∧
      F.toHypergraph.spectralRadius 3 = 3 ∧
      ¬ (F.toHypergraph.spectralRadius 3 ≤ (7 : ℝ) / 3) := by
  dsimp only
  set F := TauCeti.UniformHypergraph.fanoLinearHypergraph
  have hdeg : ∀ v : Fin 7, F.toHypergraph.degree v = 3 := fun v ↦ by
    fin_cases v <;>
      rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
        TauCeti.UniformHypergraph.fanoLinearHypergraph_edges_def] <;>
      decide
  have hreg : F.toHypergraph.IsRegularOfDegree 3 := fun v _ ↦ hdeg v
  have hρ : F.toHypergraph.spectralRadius 3 = 3 := by
    simpa using hreg.spectralRadius_eq (by decide : 1 ≤ 3)
      F.toHypergraph_vertexSet F.isUniform_toHypergraph
  have hmax : F.toHypergraph.maxDegree = 3 := by
    rw [maxDegree_def, F.toHypergraph_vertexSet]
    have himg : F.toHypergraph.degree '' (Set.univ : Set (Fin 7)) = {3} := by
      ext d
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨v, hv⟩ ↦ hv.symm.trans (hdeg v), fun hd ↦ ⟨0, hd ▸ hdeg 0⟩⟩
    rw [himg, csSup_singleton]
  have hfree : ¬ (TauCeti.UniformHypergraph.graphExpansion
      (⊤ : SimpleGraph (Fin 4)) 3 (by decide)).Embeds F := by
    intro hemb
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    have hinj := (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).1
    have hcard := Fintype.card_le_of_injective f hinj
    have hK4_card : Fintype.card
        (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).edgeSet × Fin (3 - 2)) = 10 := by
      decide
    rw [hK4_card, Fintype.card_fin] at hcard
    omega
  refine ⟨TauCeti.UniformHypergraph.isLinear_fanoLinearHypergraph, hfree, ?_, hmax, hρ, ?_⟩
  · rw [F.toHypergraph_size, TauCeti.UniformHypergraph.card_edges_fanoLinearHypergraph]
  · rw [hρ]; norm_num

/-- **Non-linear $K_4^{(3)}$ Cooper–Dutle witness (standard Lean axioms)**:
`TauCeti.UniformHypergraph.complete 3 (Fin 4)` is non-linear, has `4` hyperedges, `maxDegree = 3`,
and spectral radius `3`. -/
theorem complete_three_fin_four_cooper_dutle_witness :
    let K := TauCeti.UniformHypergraph.complete 3 (Fin 4)
    ¬ K.IsLinear ∧
      K.toHypergraph.size = 4 ∧
      K.toHypergraph.maxDegree = 3 ∧
      K.toHypergraph.spectralRadius 3 = 3 := by
  dsimp only
  set K := TauCeti.UniformHypergraph.complete 3 (Fin 4)
  have hedges : K.edges = Finset.univ.powersetCard 3 := by
    ext e
    simp [K, TauCeti.UniformHypergraph.mem_edges_complete]
  have hdeg : ∀ v : Fin 4, K.toHypergraph.degree v = 3 := fun v ↦ by
    fin_cases v <;>
      rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter, hedges] <;>
      decide
  have hreg : K.toHypergraph.IsRegularOfDegree 3 := fun v _ ↦ hdeg v
  have hρ : K.toHypergraph.spectralRadius 3 = 3 := by
    simpa using hreg.spectralRadius_eq (by decide : 1 ≤ 3)
      K.toHypergraph_vertexSet K.isUniform_toHypergraph
  have hmax : K.toHypergraph.maxDegree = 3 := by
    rw [maxDegree_def, K.toHypergraph_vertexSet]
    have himg : K.toHypergraph.degree '' (Set.univ : Set (Fin 4)) = {3} := by
      ext d
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨v, hv⟩ ↦ hv.symm.trans (hdeg v), fun hd ↦ ⟨0, hd ▸ hdeg 0⟩⟩
    rw [himg, csSup_singleton]
  have hsize : K.toHypergraph.size = 4 := by
    rw [K.toHypergraph_size, TauCeti.UniformHypergraph.card_edges_complete]
    decide
  exact ⟨TauCeti.UniformHypergraph.not_isLinear_complete_three_fin_four, hsize, hmax, hρ⟩

/-- **`r = 2` $K_3^+$-freeness sharpness witness (standard Lean axioms)**:
the complete triangle `TauCeti.UniformHypergraph.complete 2 (Fin 3)` is linear (`2`-uniform),
embeds `K_3^+`, and has spectral radius `2 > 3 / 2`, showing that $K_3^+$-freeness cannot be
omitted in `nosal_mantel_linear_two_uniform`. -/
theorem complete_two_fin_three_spectral_sharpness :
    let K3 := TauCeti.UniformHypergraph.complete 2 (Fin 3)
    K3.IsLinear ∧
      (TauCeti.UniformHypergraph.graphExpansion
        (⊤ : SimpleGraph (Fin 3)) 2 (by decide)).Embeds K3 ∧
      K3.toHypergraph.spectralRadius 2 = 2 ∧
      ¬ (K3.toHypergraph.spectralRadius 2 ≤ (3 : ℝ) / 2) := by
  dsimp only
  set K3 := TauCeti.UniformHypergraph.complete 2 (Fin 3)
  have hlin : K3.IsLinear := TauCeti.UniformHypergraph.isLinear_complete_iff.mpr (Or.inl le_rfl)
  let f : Fin 3 ⊕ (⊤ : SimpleGraph (Fin 3)).edgeSet × Fin (2 - 2) → Fin 3
    | Sum.inl i => i
    | Sum.inr p => Fin.elim0 p.2
  have hfinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl hxy
        | inr q => exact Fin.elim0 q.2
    | inr p => exact Fin.elim0 p.2
  have hemb : (TauCeti.UniformHypergraph.graphExpansion
      (⊤ : SimpleGraph (Fin 3)) 2 (by decide)).Embeds K3 := by
    refine TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj, ?_⟩⟩
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    rw [TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_image_of_injective _ hfinj]
    exact (TauCeti.UniformHypergraph.graphExpansion
      (⊤ : SimpleGraph (Fin 3)) 2 (by decide)).edge_card e he
  have hedges : K3.edges = Finset.univ.powersetCard 2 := by
    ext e
    simp [K3, TauCeti.UniformHypergraph.mem_edges_complete]
  have hdeg : ∀ v : Fin 3, K3.toHypergraph.degree v = 2 := fun v ↦ by
    fin_cases v <;>
      rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter, hedges] <;>
      decide
  have hreg : K3.toHypergraph.IsRegularOfDegree 2 := fun v _ ↦ hdeg v
  have hρ : K3.toHypergraph.spectralRadius 2 = 2 := by
    simpa using hreg.spectralRadius_eq (by decide : 1 ≤ 2)
      K3.toHypergraph_vertexSet K3.isUniform_toHypergraph
  refine ⟨hlin, hemb, hρ, ?_⟩
  rw [hρ]; norm_num

private def starThree (n : ℕ) : TauCeti.UniformHypergraph 3 (Fin n) where
  edges := if hn : 0 < n then
    Finset.univ.filter fun e : Finset (Fin n) ↦ #e = 3 ∧ ⟨0, hn⟩ ∈ e
    else ∅
  edge_card e he := by
    split_ifs at he with hn
    · exact (Finset.mem_filter.mp he).2.1
    · simp at he

private lemma mem_edges_starThree_iff {n : ℕ} (hn : 0 < n) {e : Finset (Fin n)} :
    e ∈ (starThree n).edges ↔ #e = 3 ∧ ⟨0, hn⟩ ∈ e := by
  simp [starThree, hn]

private lemma card_edges_starThree {n : ℕ} (hn : 0 < n) :
    #(starThree n).edges = (n - 1).choose 2 := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hcard_bij : #(starThree n).edges = #((Finset.univ.erase v₀).powersetCard 2) := by
    refine Finset.card_bij (fun e _ ↦ e.erase v₀) ?_ ?_ ?_
    · intro e he
      rcases (mem_edges_starThree_iff hn).mp he with ⟨hcard, hv₀⟩
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase v₀ (Finset.subset_univ e),
          by rw [Finset.card_erase_of_mem hv₀, hcard]⟩
    · intro e₁ he₁ e₂ he₂ heq
      have hv₁ : v₀ ∈ e₁ := ((mem_edges_starThree_iff hn).mp he₁).2
      have hv₂ : v₀ ∈ e₂ := ((mem_edges_starThree_iff hn).mp he₂).2
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
    · intro p hp
      rcases Finset.mem_powersetCard.mp hp with ⟨hpsub, hpcard⟩
      have hv₀p : v₀ ∉ p := fun hmem ↦ (Finset.mem_erase.mp (hpsub hmem)).1 rfl
      refine ⟨insert v₀ p, (mem_edges_starThree_iff hn).mpr ⟨?_, Finset.mem_insert_self v₀ p⟩,
        Finset.erase_insert hv₀p⟩
      rw [Finset.card_insert_of_notMem hv₀p, hpcard]
  rw [hcard_bij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v₀),
    Finset.card_univ, Fintype.card_fin]

/-- **Linearity necessity witness for `n ≥ 4` (standard Lean axioms)**: for every `n ≥ 4`, the
`3`-uniform full star centered at `0` on `Fin n` is non-linear and $K_4^+$-free (since every
hyperedge contains `0`, whereas $K_4^+$ has two disjoint hyperedges), yet satisfies
`n / 3 < ρ(H)`. Hence `H.IsLinear` cannot be omitted in `gao_chang_hou_linear_spectral_radius`. -/
theorem exists_not_isLinear_expansion_top_free_spectralRadius_gt {n : ℕ} (hn : 4 ≤ n) :
    ∃ H : TauCeti.UniformHypergraph 3 (Fin n),
      ¬ H.IsLinear ∧
      ¬ (TauCeti.UniformHypergraph.graphExpansion
        (⊤ : SimpleGraph (Fin 4)) 3 (by decide)).Embeds H ∧
      (n : ℝ) / 3 < H.toHypergraph.spectralRadius 3 := by
  have hn0 : 0 < n := by omega
  let H := starThree n
  let v₀ : Fin n := ⟨0, hn0⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hv₀₂ : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
  have hv₁₂ : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  have hv₀₃ : v₀ ≠ v₃ := by simp [v₀, v₃, Fin.ext_iff]
  have hv₁₃ : v₁ ≠ v₃ := by simp [v₁, v₃, Fin.ext_iff]
  have hv₂₃ : v₂ ≠ v₃ := by simp [v₂, v₃, Fin.ext_iff]
  have hnotlin : ¬ H.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff_forall_ne_not_mem_both]
    push Not
    let e₁ : Finset (Fin n) := {v₀, v₁, v₂}
    let e₂ : Finset (Fin n) := {v₀, v₁, v₃}
    have he₁ : e₁ ∈ H.edges := (mem_edges_starThree_iff hn0).mpr ⟨by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hv₁₂]
      simp [hv₀₁, hv₀₂], Finset.mem_insert_self v₀ _⟩
    have he₂ : e₂ ∈ H.edges := (mem_edges_starThree_iff hn0).mpr ⟨by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hv₁₃]
      simp [hv₀₁, hv₀₃], Finset.mem_insert_self v₀ _⟩
    have hene : e₁ ≠ e₂ := fun heq ↦ by
      have hv₂e₂ : v₂ ∈ e₂ := heq ▸ by simp [e₁]
      simp [e₂, hv₀₂.symm, hv₁₂.symm, hv₂₃] at hv₂e₂
    exact ⟨e₁, he₁, e₂, he₂, hene, v₀, v₁, hv₀₁,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hfree : ¬ (TauCeti.UniformHypergraph.graphExpansion
      (⊤ : SimpleGraph (Fin 4)) 3 (by decide)).Embeds H := by
    intro hemb
    rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    let K4exp := TauCeti.UniformHypergraph.graphExpansion
      (⊤ : SimpleGraph (Fin 4)) 3 (by decide)
    let g₁ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
    let g₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(2, 3), by decide⟩
    let f₁ : Finset (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).edgeSet × Fin (3 - 2)) :=
      g₁.val.toFinset.map Function.Embedding.inl ∪
        Finset.univ.map ⟨fun i : Fin (3 - 2) ↦ Sum.inr (g₁, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    let f₂ : Finset (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).edgeSet × Fin (3 - 2)) :=
      g₂.val.toFinset.map Function.Embedding.inl ∪
        Finset.univ.map ⟨fun i : Fin (3 - 2) ↦ Sum.inr (g₂, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
    have hf₁_mem : f₁ ∈ K4exp.edges :=
      TauCeti.UniformHypergraph.mem_edges_graphExpansion_iff.mpr ⟨g₁, rfl⟩
    have hf₂_mem : f₂ ∈ K4exp.edges :=
      TauCeti.UniformHypergraph.mem_edges_graphExpansion_iff.mpr ⟨g₂, rfl⟩
    have hv₀_mem₁ : v₀ ∈ f₁.image f := ((mem_edges_starThree_iff hn0).mp (hhom.image_mem hf₁_mem)).2
    have hv₀_mem₂ : v₀ ∈ f₂.image f := ((mem_edges_starThree_iff hn0).mp (hhom.image_mem hf₂_mem)).2
    rcases Finset.mem_image.mp hv₀_mem₁ with ⟨x₁, hx₁f₁, hfx₁⟩
    rcases Finset.mem_image.mp hv₀_mem₂ with ⟨x₂, hx₂f₂, hfx₂⟩
    have hx_eq : x₁ = x₂ := hinj (hfx₁.trans hfx₂.symm)
    subst hx_eq
    simp only [f₁, f₂, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Sym2.mem_toFinset, Finset.mem_univ, true_and] at hx₁f₁ hx₂f₂
    rcases hx₁f₁ with ⟨a, ha, rfl⟩ | ⟨i, hgi⟩
    · rcases hx₂f₂ with ⟨b, hb, hba⟩ | ⟨j, hgj⟩
      · have hab : b = a := Sum.inl.inj hba
        subst hab
        simp only [g₁, g₂, Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> omega
      · exact Sum.inr_ne_inl hgj
    · rcases hx₂f₂ with ⟨b, _, hgb⟩ | ⟨j, hgj⟩
      · exact Sum.inl_ne_inr (hgb.trans hgi.symm)
      · have heq_g : g₁ = g₂ := (Prod.ext_iff.mp (Sum.inr.inj (hgi.trans hgj.symm))).1
        have hs_eq : (s(0, 1) : Sym2 (Fin 4)) = s(2, 3) := congrArg Subtype.val heq_g
        exact (by decide : (s(0, 1) : Sym2 (Fin 4)) ≠ s(2, 3)) hs_eq
  have : Nonempty (Fin n) := ⟨v₀⟩
  have hlb := mul_size_div_card_le_spectralRadius (by decide : 2 ≤ 3) H.isUniform_toHypergraph
  rw [H.toHypergraph_size, card_edges_starThree hn0, Fintype.card_fin] at hlb
  have hchoose : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 1)))
  have hchoose_real : 2 * (((n - 1).choose 2 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hcast : ((2 * (n - 1).choose 2 : ℕ) : ℝ) = (((n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hchoose
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    simpa using hcast
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) / 3 < (3 : ℝ) * (((n - 1).choose 2 : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)]
    nlinarith [hchoose_real, hn_real]
  exact ⟨H, hnotlin, hfree, hlt.trans_le hlb⟩

end NosalAndWitnesses

/-! ### Section 4: Gao–Chang–Hou spectral Turán theorem and unified corollaries -/

section GaoChangHou

/-- **Gao–Chang–Hou theorem on the spectral radius of linear hypergraphs** (Gao, Chang, and Hou,
*SIAM J. Discrete Math.* 36(2):1000–1011, 2022, Theorem 1.1): for every `r ≥ 3`, there exists a
threshold `N : ℕ` such that every $K_{r+1}^+$-free linear `r`-uniform hypergraph `H` on `n ≥ N`
vertices satisfies `ρ(H) ≤ n / r`. -/
theorem gao_chang_hou_linear_spectral_radius
    (r : ℕ) (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : TauCeti.UniformHypergraph r (Fin n),
      H.IsLinear →
      ¬ (TauCeti.UniformHypergraph.graphExpansion
          (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds H →
      H.toHypergraph.spectralRadius r ≤ (n : ℝ) / (r : ℝ) := by
  obtain ⟨N, hN⟩ :=
    PaperLib.UniformHypergraph.spectralRadius_le_card_div_of_not_embeds_expansion_top r hr
  refine ⟨N, fun n hn H hlin hfree ↦ ?_⟩
  simpa only [Fintype.card_fin] using hN (V := Fin n) (by simpa only [Fintype.card_fin] using hn)
    H hlin hfree

/-- **Unified spectral bound for $K_{r+1}^+$-free linear `r`-uniform hypergraphs (`r ≥ 2`)**:
for every `r ≥ 2`, there exists `N : ℕ` such that every $K_{r+1}^+$-free linear `r`-uniform
hypergraph `H` on any finite vertex type `V` with `|V| ≥ N` satisfies
`H.toHypergraph.spectralRadius r ≤ |V| / r`. -/
theorem isLinear_expansion_top_free_spectralRadius_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∀ H : TauCeti.UniformHypergraph r V,
        H.IsLinear →
        ¬ (TauCeti.UniformHypergraph.graphExpansion
            (⊤ : SimpleGraph (Fin (r + 1))) r hr).Embeds H →
        H.toHypergraph.spectralRadius r ≤ (Fintype.card V : ℝ) / (r : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · refine ⟨0, fun {V} _ _ _ H _ hfree ↦ ?_⟩
    simpa using nosal_mantel_linear_two_uniform hfree
  · obtain ⟨N, hN⟩ := gao_chang_hou_linear_spectral_radius r hr3
    refine ⟨N, fun {V} _ _ hcard H hlin hfree ↦ ?_⟩
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hlin' : (H.mapEquiv φ).IsLinear := hlin.mapEquiv φ
    have hfree' : ¬ (TauCeti.UniformHypergraph.graphExpansion
        (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds (H.mapEquiv φ) := by
      intro hemb
      rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨g, hg⟩
      exact hfree ((H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hg).embeds
    have hspec := hN (Fintype.card V) hcard (H.mapEquiv φ) hlin' hfree'
    rwa [H.spectralRadius_mapEquiv hr φ] at hspec

/-- **Asymptotic Turán edge-count corollary**: for every `r ≥ 2`, there exists `N : ℕ` such that
every $K_{r+1}^+$-free linear `r`-uniform hypergraph `H` on any finite vertex type `V` with
`|V| ≥ N` satisfies `r ^ 2 * #H.edges ≤ |V| ^ 2`. -/
theorem isLinear_expansion_top_free_sq_mul_card_edges_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∀ H : TauCeti.UniformHypergraph r V,
        H.IsLinear →
        ¬ (TauCeti.UniformHypergraph.graphExpansion
            (⊤ : SimpleGraph (Fin (r + 1))) r hr).Embeds H →
        r ^ 2 * #H.edges ≤ Fintype.card V ^ 2 := by
  obtain ⟨N, hN⟩ := isLinear_expansion_top_free_spectralRadius_le r hr
  refine ⟨N, fun {V} _ _ hcard H hlin hfree ↦ ?_⟩
  rcases isEmpty_or_nonempty V with _ | _
  · have hemp : H.edges = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have hpos : 0 < #e := by rw [H.edge_card e he]; omega
      obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
      exact IsEmpty.false v
    simp [hemp]
  · have hlb := mul_size_div_card_le_spectralRadius hr H.isUniform_toHypergraph
    have hub := hN hcard H hlin hfree
    rw [TauCeti.UniformHypergraph.toHypergraph_size] at hlb
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hreal : (r : ℝ) * (#H.edges : ℝ) / (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ) :=
      hlb.trans hub
    have hmul : (r : ℝ) ^ 2 * (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have h' := (div_le_div_iff₀ hcard_pos hr_pos).mp hreal
      nlinarith
    exact_mod_cast hmul

end GaoChangHou

end Hypergraph
