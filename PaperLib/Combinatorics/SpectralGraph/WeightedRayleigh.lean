/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh

/-!
# Weighted Graph Laplacians, Variational Algebraic Connectivity, and Rayleigh Bounds

This module develops spectral and variational Rayleigh bounds for symmetric and weight-balanced
nonnegative weight matrices `A : Matrix V V ℝ` on finite vertex sets, extending the unweighted
simple-graph Rayleigh theory in `PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh` and the
Dirichlet energy identities in `PaperLib.Combinatorics.Digraph.WeightedLaplacian`:

1. **Undirected positive-weight support graph**: `Matrix.supportSimpleGraph A`, joining distinct
   vertices `u ≠ v` with `0 < A u v` and `0 < A v u`, its identification with `A.supportDigraph`
   when `A` is symmetric, and equivalence of connectivity with `A.IsStronglyConnected`.
2. **Weighted variational algebraic connectivity & maximum Laplacian eigenvalue**:
   `Matrix.algebraicConnectivity A` and `Matrix.maxLapEigenvalue A`, nonnegativity, subsingleton
   vanishing, entrywise weight monotonicity, comparison with `SimpleGraph.algebraicConnectivity`,
   strict positivity `0 < A.algebraicConnectivity` on nontrivial connected symmetric weight graphs,
   and maximum-degree upper bounds.
3. **Weighted Laplacian Rayleigh sandwich & operator-norm bounds**:
   `Matrix.outLaplacian_rayleigh_sandwich`, `Matrix.symOutLaplacian_rayleigh_sandwich`,
   `Matrix.sum_sq_outLaplacian_mulVec_le_mul_dotProduct`, and
   `Matrix.sum_sq_outLaplacian_mulVec_le`, together with concrete `Fin 3` path and triangle
   witnesses.

## Main declarations

- `Matrix.supportSimpleGraph`, `Matrix.supportSimpleGraph_def`, `Matrix.supportSimpleGraph_adj`,
  `Matrix.IsSymm.supportSimpleGraph_adj`, `Matrix.IsSymm.isStronglyConnected_iff_connected`
- `Matrix.algebraicConnectivity`, `Matrix.algebraicConnectivity_def`,
  `Matrix.algebraicConnectivity_nonneg`, `Matrix.algebraicConnectivity_of_subsingleton`,
  `Matrix.algebraicConnectivity_mul_sum_sq_le`,
  `Matrix.algebraicConnectivity_mul_dotProduct_le_outLaplacian`,
  `Matrix.algebraicConnectivity_mono`,
  `Matrix.mul_algebraicConnectivity_le_of_adj_le`,
  `Matrix.IsSymm.algebraicConnectivity_pos_of_connected`
- `Matrix.maxLapEigenvalue`, `Matrix.maxLapEigenvalue_def`, `Matrix.maxLapEigenvalue_isEmpty`,
  `Matrix.maxLapEigenvalue_nonneg`, `Matrix.algebraicConnectivity_le_maxLapEigenvalue`,
  `Matrix.dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue`,
  `Matrix.outLaplacian_rayleigh_sandwich`, `Matrix.symOutLaplacian_rayleigh_sandwich`,
  `Matrix.sum_sq_outLaplacian_mulVec_le_mul_dotProduct`, `Matrix.sum_sq_outLaplacian_mulVec_le`,
  `Matrix.maxLapEigenvalue_mono`, `Matrix.maxLapEigenvalue_le_two_mul_of_forall_outWeight_le`
- `Matrix.weightedPath3`, `Matrix.weightedTriangle3`,
  `Matrix.algebraicConnectivity_weightedPath3_pos`,
  `Matrix.algebraicConnectivity_weightedPath3_le_weightedTriangle3`

## References

* Mohammadreza Doostmohammadian, Usman A. Khan, Alireza Aghasi, Themistoklis Charalambous,
  *Distributed Constraint-Coupled Optimization over Lossy Networks*, arXiv:2208.14116 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Matrix

/-! ### Undirected positive-weight support graph -/

section SupportSimpleGraph

variable {V : Type*}

/-- The undirected positive-weight support graph of a real square matrix `A`, joining distinct
vertices `u ≠ v` whenever both `0 < A u v` and `0 < A v u`. -/
def supportSimpleGraph (A : Matrix V V ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ 0 < A u v ∧ 0 < A v u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Matrix.supportSimpleGraph`. -/
lemma supportSimpleGraph_def (A : Matrix V V ℝ) :
    A.supportSimpleGraph =
      { Adj := fun u v ↦ u ≠ v ∧ 0 < A u v ∧ 0 < A v u
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization in `Matrix.supportSimpleGraph`. -/
@[simp, grind =]
theorem supportSimpleGraph_adj (A : Matrix V V ℝ) (u v : V) :
    A.supportSimpleGraph.Adj u v ↔ u ≠ v ∧ 0 < A u v ∧ 0 < A v u :=
  Iff.rfl

/-- For a symmetric matrix `A`, adjacency in `A.supportSimpleGraph` reduces to `u ≠ v ∧ 0 < A u v`.
-/
theorem IsSymm.supportSimpleGraph_adj {A : Matrix V V ℝ} (hsymm : A.IsSymm) (u v : V) :
    A.supportSimpleGraph.Adj u v ↔ u ≠ v ∧ 0 < A u v := by
  rw [Matrix.supportSimpleGraph_adj, hsymm.apply v u, and_self]

/-- For a symmetric matrix `A` on a nonempty vertex set, strong connectivity of `A` coincides with
connectivity of `A.supportSimpleGraph`. -/
theorem IsSymm.isStronglyConnected_iff_connected [Nonempty V] {A : Matrix V V ℝ}
    (hsymm : A.IsSymm) :
    A.IsStronglyConnected ↔ A.supportSimpleGraph.Connected := by
  rw [A.isStronglyConnected_iff_forall_ne_reflTransGen]
  have hadj : (fun u v ↦ u ≠ v ∧ 0 < A u v) = A.supportSimpleGraph.Adj := by
    ext u v; exact (hsymm.supportSimpleGraph_adj u v).symm
  rw [hadj]
  refine ⟨fun h ↦ SimpleGraph.Connected.mk fun u v ↦
      (A.supportSimpleGraph.reachable_iff_reflTransGen u v).mpr (h u v),
    fun h u v ↦ (A.supportSimpleGraph.reachable_iff_reflTransGen u v).mp (h u v)⟩

end SupportSimpleGraph

/-! ### Weighted variational algebraic connectivity and Rayleigh bounds -/

section WeightedRayleigh

variable {V : Type*} [Fintype V]

private lemma dirichlet_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (u : V → ℝ) :
    0 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (u x - u y) ^ 2 :=
  mul_nonneg (by norm_num) <|
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hA x y) (sq_nonneg _)

private lemma dirichlet_smul (A : Matrix V V ℝ) (c : ℝ) (u : V → ℝ) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (c * u x - c * u y) ^ 2 =
      c ^ 2 * ((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (u x - u y) ^ 2) := by
  have hterm : ∀ x y : V, A x y * (c * u x - c * u y) ^ 2 = c ^ 2 * (A x y * (u x - u y) ^ 2) :=
    fun x y ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma exists_unit_zero_sum [Nontrivial V] :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
  let u : V → ℝ := fun x ↦
    if x = x₀ then (Real.sqrt 2)⁻¹ else if x = x₁ then -(Real.sqrt 2)⁻¹ else 0
  have hx₀ : x₀ ∈ Finset.univ := Finset.mem_univ x₀
  have hx₁ : x₁ ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₁⟩
  refine ⟨u, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ hx₀, ← Finset.add_sum_erase _ _ hx₁]
    have hrest : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, u x ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have h1 : x ≠ x₁ := (Finset.mem_erase.mp hx).1
        have h0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [u, h0, h1]
    rw [hrest, add_zero]
    simp [u, hne.symm, inv_pow]
    norm_num
  · rw [← Finset.add_sum_erase _ _ hx₀, ← Finset.add_sum_erase _ _ hx₁]
    have hrest : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, u x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have h1 : x ≠ x₁ := (Finset.mem_erase.mp hx).1
        have h0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [u, h0, h1]
    rw [hrest, add_zero]
    simp [u, hne.symm]

/-- The variational algebraic connectivity (weighted Fiedler value) of a real square matrix `A` on
a finite vertex set `V`, defined as the infimum of the symmetric Dirichlet energy
$\frac{1}{2} \sum_{x, y} A_{xy} (u_x - u_y)^2$ over all mean-zero unit vectors `u : V → ℝ`. -/
noncomputable def algebraicConnectivity (A : Matrix V V ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
    r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (u x - u y) ^ 2}

/-- Definitional unfolding of `Matrix.algebraicConnectivity`. -/
lemma algebraicConnectivity_def (A : Matrix V V ℝ) :
    A.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (u x - u y) ^ 2} :=
  rfl

private lemma bddBelow_weightedRayleighSet {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    BddBelow {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (u x - u y) ^ 2} :=
  ⟨0, by rintro _ ⟨u, _, _, rfl⟩; exact dirichlet_nonneg hA u⟩

/-- The weighted variational algebraic connectivity of a nonnegative weight matrix is nonnegative.
-/
theorem algebraicConnectivity_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ A.algebraicConnectivity := by
  rw [algebraicConnectivity_def]
  exact Real.sInf_nonneg fun _ ⟨u, _, _, hr⟩ ↦ hr ▸ dirichlet_nonneg hA u

/-- On any subsingleton vertex set, `Matrix.algebraicConnectivity` equals `0`. -/
theorem algebraicConnectivity_of_subsingleton [Subsingleton V] (A : Matrix V V ℝ) :
    A.algebraicConnectivity = 0 := by
  rw [algebraicConnectivity_def]
  suffices {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (u x - u y) ^ 2} = ∅ by
    rw [this, Real.sInf_empty]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu1 hu0 _
  by_cases hne : Nonempty V
  · obtain ⟨x₀⟩ := hne
    have huniq : Finset.univ = ({x₀} : Finset V) := by
      ext x; simp [Subsingleton.elim x x₀]
    rw [huniq, Finset.sum_singleton] at hu0 hu1
    rw [hu0] at hu1
    norm_num at hu1
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp at hu1

/-- Variational Rayleigh lower bound (Dirichlet energy form): for every nonnegative weight matrix
`A` and every mean-zero vector `u : V → ℝ`,
`A.algebraicConnectivity * ∑ x, u x ^ 2 ≤ (1 / 2) * ∑ x, ∑ y, A x y * (u x - u y) ^ 2`. -/
theorem algebraicConnectivity_mul_sum_sq_le {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    A.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (u x - u y) ^ 2 := by
  set s : ℝ := ∑ x : V, u x ^ 2
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero]; exact dirichlet_nonneg hA u
  · set c : ℝ := (Real.sqrt s)⁻¹
    let v : V → ℝ := fun x ↦ c * u x
    have hc2 : c ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs_nonneg]
    have hv1 : ∑ x : V, v x ^ 2 = 1 := by
      calc ∑ x : V, (c * u x) ^ 2 = c ^ 2 * ∑ x : V, u x ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = s⁻¹ * s := by rw [hc2]
        _ = 1 := inv_mul_cancel₀ hs0
    have hv0 : ∑ x : V, v x = 0 := by
      have hsum : ∑ x : V, v x = c * ∑ x : V, u x := by simp only [v, Finset.mul_sum]
      rw [hsum, hu, mul_zero]
    have hle : A.algebraicConnectivity ≤
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, A x y * (v x - v y) ^ 2 := by
      rw [algebraicConnectivity_def]
      exact csInf_le (bddBelow_weightedRayleighSet hA) ⟨v, hv1, hv0, rfl⟩
    rw [dirichlet_smul, hc2] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs_nonneg
    rwa [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one] at hmul

/-- Variational Rayleigh lower bound (out-Laplacian quadratic-form version): for every nonnegative
weight-balanced matrix `A` and every mean-zero vector `u : V → ℝ`,
`A.algebraicConnectivity * (u ⬝ᵥ u) ≤ u ⬝ᵥ A.outLaplacian *ᵥ u`. -/
theorem algebraicConnectivity_mul_dotProduct_le_outLaplacian [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    A.algebraicConnectivity * (u ⬝ᵥ u) ≤ u ⬝ᵥ A.outLaplacian *ᵥ u := by
  rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbal u, ← one_div,
    show u ⬝ᵥ u = ∑ x : V, u x ^ 2 by simp [dotProduct, sq]]
  exact algebraicConnectivity_mul_sum_sq_le hA hu

/-- Entrywise monotonicity of `Matrix.algebraicConnectivity` for nonnegative weight matrices. -/
theorem algebraicConnectivity_mono {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hle : ∀ i j, A i j ≤ B i j) : A.algebraicConnectivity ≤ B.algebraicConnectivity := by
  by_cases hsub : Subsingleton V
  · rw [algebraicConnectivity_of_subsingleton A, algebraicConnectivity_of_subsingleton B]
  · have := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u₀, hu₀_sq, hu₀_sum⟩ := exists_unit_zero_sum (V := V)
    rw [algebraicConnectivity_def, algebraicConnectivity_def]
    refine le_csInf ⟨_, u₀, hu₀_sq, hu₀_sum, rfl⟩ ?_
    rintro _ ⟨u, hu1, hu0, rfl⟩
    refine (csInf_le (bddBelow_weightedRayleighSet hA) ⟨u, hu1, hu0, rfl⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_right (hle x y) (sq_nonneg _)) (by norm_num)

/-- Comparison between unweighted `SimpleGraph.algebraicConnectivity` and
`Matrix.algebraicConnectivity`: if `0 ≤ c` and `c ≤ A x y` whenever `G.Adj x y` (with `A`
nonnegative), then `c * G.algebraicConnectivity ≤ A.algebraicConnectivity`. -/
theorem mul_algebraicConnectivity_le_of_adj_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c)
    (hGc : ∀ x y, G.Adj x y → c ≤ A x y) :
    c * G.algebraicConnectivity ≤ A.algebraicConnectivity := by
  let W : Matrix V V ℝ := fun x y ↦ if G.Adj x y then c else 0
  have hW_nonneg : ∀ i j, 0 ≤ W i j := fun i j ↦ by
    dsimp [W]; split_ifs <;> [exact hc; exact le_rfl]
  have hW_le : ∀ i j, W i j ≤ A i j := fun i j ↦ by
    dsimp [W]; split_ifs with hadj
    · exact hGc i j hadj
    · exact hA i j
  have hW_eq : W.algebraicConnectivity = c * G.algebraicConnectivity := by
    by_cases hsub : Subsingleton V
    · rw [algebraicConnectivity_of_subsingleton W, G.algebraicConnectivity_of_subsingleton,
        mul_zero]
    · have := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨u₀, hu₀_sq, hu₀_sum⟩ := exists_unit_zero_sum (V := V)
      rw [algebraicConnectivity_def, G.algebraicConnectivity_def]
      let S := {r : ℝ | ∃ u : V → ℝ,
        (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0}
      have hS_ne : S.Nonempty := ⟨_, u₀, hu₀_sq, hu₀_sum, rfl⟩
      have hS_nn : ∀ t ∈ S, (0 : ℝ) ≤ t := by
        rintro _ ⟨u, _, _, rfl⟩
        exact mul_nonneg (by norm_num) <| Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hS_bdd : BddBelow S := ⟨0, hS_nn⟩
      have himg : {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
          r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, W x y * (u x - u y) ^ 2} =
          (fun r ↦ c * r) '' S := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_image, S]
        refine ⟨fun ⟨u, hu1, hu0, hr⟩ ↦ ⟨_, ⟨u, hu1, hu0, rfl⟩, ?_⟩,
          fun ⟨s, ⟨u, hu1, hu0, hs⟩, hr⟩ ↦ ⟨u, hu1, hu0, ?_⟩⟩
        · rw [hr]
          have hterm : ∀ x y : V, W x y * (u x - u y) ^ 2 =
              c * (if G.Adj x y then (u x - u y) ^ 2 else 0) :=
            fun x y ↦ by dsimp [W]; split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum]; ring
        · rw [← hr, hs]
          have hterm : ∀ x y : V, W x y * (u x - u y) ^ 2 =
              c * (if G.Adj x y then (u x - u y) ^ 2 else 0) :=
            fun x y ↦ by dsimp [W]; split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum]; ring
      rw [himg]
      change sInf ((fun r ↦ c * r) '' S) = c * sInf S
      refine le_antisymm ?_ ?_
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · simp only [zero_mul, hS_ne.image_const, csInf_singleton, le_rfl]
        · rw [← div_le_iff₀' hc_pos]
          refine le_csInf hS_ne fun s hs ↦ (div_le_iff₀' hc_pos).mpr ?_
          exact csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact mul_nonneg hc (hS_nn t ht)⟩
            ⟨s, hs, rfl⟩
      · refine le_csInf (hS_ne.image _) ?_
        rintro _ ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd hs) hc
  exact hW_eq ▸ algebraicConnectivity_mono hW_nonneg hW_le

/-- On any nontrivial finite vertex set, if `A` is symmetric, nonnegative, and its positive-weight
graph `A.supportSimpleGraph` is connected, then `0 < A.algebraicConnectivity`. -/
theorem IsSymm.algebraicConnectivity_pos_of_connected [Nontrivial V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hsymm : A.IsSymm) (hconn : A.supportSimpleGraph.Connected) :
    0 < A.algebraicConnectivity := by
  classical
  let G := A.supportSimpleGraph
  obtain ⟨u₀, u₁, hne⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn u₀ u₁
  cases w with
  | nil => exact False.elim (hne rfl)
  | @cons _ v₁ _ hadj _ =>
    let E : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
    have hE_ne : E.Nonempty := ⟨(u₀, v₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    let W_vals : Finset ℝ := E.image fun p ↦ A p.1 p.2
    have hW_ne : W_vals.Nonempty := hE_ne.image _
    let wmin : ℝ := W_vals.min' hW_ne
    have hwmin_pos : 0 < wmin := by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem W_vals hW_ne)
      change 0 < W_vals.min' hW_ne
      rw [← hpeq]
      exact ((hsymm.supportSimpleGraph_adj p.1 p.2).mp (Finset.mem_filter.mp hp).2).2
    have hwmin_le : ∀ x y : V, G.Adj x y → wmin ≤ A x y := fun x y hadj_xy ↦
      Finset.min'_le W_vals _ (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_xy⟩, rfl⟩)
    have hG_pos : 0 < G.algebraicConnectivity :=
      (SimpleGraph.algebraicConnectivity_pos_iff_connected G Fintype.one_lt_card).mpr hconn
    have hcmp := mul_algebraicConnectivity_le_of_adj_le G hA hwmin_pos.le hwmin_le
    exact lt_of_lt_of_le (mul_pos hwmin_pos hG_pos) hcmp

/-- The maximum Laplacian eigenvalue of a real square matrix `A` on a finite vertex set `V`,
defined via its symmetric out-Laplacian `A.symOutLaplacian` (`0` when `V` is empty). -/
noncomputable def maxLapEigenvalue (A : Matrix V V ℝ) : ℝ :=
  let _ := Classical.decEq V
  if h : 0 < Fintype.card V then (A.isHermitian_symOutLaplacian).eigenvalues₀ ⟨0, h⟩ else 0

/-- Definitional unfolding of `Matrix.maxLapEigenvalue`. -/
lemma maxLapEigenvalue_def [DecidableEq V] (A : Matrix V V ℝ) :
    A.maxLapEigenvalue =
      if h : 0 < Fintype.card V then (A.isHermitian_symOutLaplacian).eigenvalues₀ ⟨0, h⟩
      else 0 := by
  unfold maxLapEigenvalue; congr!

/-- On an empty vertex set, `Matrix.maxLapEigenvalue` equals `0`. -/
theorem maxLapEigenvalue_isEmpty [IsEmpty V] (A : Matrix V V ℝ) : A.maxLapEigenvalue = 0 := by
  classical
  rw [maxLapEigenvalue_def]
  simp [Fintype.card_eq_zero]

private lemma spectral_symOutLaplacian_expansion [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (y : V → ℝ) :
    let hH := A.isHermitian_symOutLaplacian
    let q := hH.eigenvectorBasis
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (∀ i, 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ A.maxLapEigenvalue) ∧
      (∑ v : V, y v ^ 2 = ∑ i : V, (q.repr x i) ^ 2) ∧
      (y ⬝ᵥ (A.symOutLaplacian *ᵥ y) = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2) ∧
      (∑ v : V, ((A.symOutLaplacian *ᵥ y) v) ^ 2 =
        ∑ i : V, hH.eigenvalues i ^ 2 * (q.repr x i) ^ 2) := by
  intro hH q x
  have hpsd := Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hA hbal
  have heig_mem : ∀ i, 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ A.maxLapEigenvalue := fun i ↦ by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    refine ⟨?_, ?_⟩
    · rw [hH.eigenvalues_eq]
      simpa only [RCLike.re_to_real, star_trivial] using
        hpsd.dotProduct_mulVec_nonneg ⇑(hH.eigenvectorBasis i)
    · rw [maxLapEigenvalue_def]; simp only [hpos, ↓reduceDIte]
      exact hH.eigenvalues₀_antitone (Nat.zero_le _)
  have hnorm_x : ∑ v : V, y v ^ 2 = ∑ i : V, (q.repr x i) ^ 2 := by
    calc ∑ v : V, y v ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, sq_abs]
      _ = ‖q.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : V, (q.repr x i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  let w : EuclideanSpace ℝ V := WithLp.toLp 2 (A.symOutLaplacian *ᵥ y)
  have hrepr_L : ∀ i : V, q.repr w i = hH.eigenvalues i * q.repr x i := fun i ↦ by
    rw [q.repr_apply_apply, q.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x, w]
    rw [dotProduct_comm, ← A.isSymm_symOutLaplacian.dotProduct_mulVec_comm,
      hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (A.symOutLaplacian *ᵥ y) = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2 := by
    calc y ⬝ᵥ (A.symOutLaplacian *ᵥ y) = ⟪x, w⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪q.repr x, q.repr w⟫_ℝ := (q.repr.inner_map_map _ _).symm
      _ = ∑ i : V, hH.eigenvalues i * (q.repr x i) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_L]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_Ly :
      ∑ v : V, ((A.symOutLaplacian *ᵥ y) v) ^ 2 =
        ∑ i : V, hH.eigenvalues i ^ 2 * (q.repr x i) ^ 2 := by
    have hw_sq : ∑ v : V, ((A.symOutLaplacian *ᵥ y) v) ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [w, Real.norm_eq_abs, sq_abs]
    rw [hw_sq, ← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hrepr_L]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨heig_mem, hnorm_x, hquad, hnorm_Ly⟩

/-- The maximum Laplacian eigenvalue of a nonnegative weight-balanced matrix is nonnegative. -/
theorem maxLapEigenvalue_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hbal : A.IsWeightBalanced) : 0 ≤ A.maxLapEigenvalue := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have ⟨heig, _, _, _⟩ := spectral_symOutLaplacian_expansion hA hbal (fun _ ↦ 0)
    exact (heig v₀).1.trans (heig v₀).2
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [maxLapEigenvalue_isEmpty]

/-- Rayleigh upper bound for the out-Laplacian of a nonnegative weight-balanced matrix `A`:
`y ⬝ᵥ (A.outLaplacian *ᵥ y) ≤ A.maxLapEigenvalue * (y ⬝ᵥ y)`. -/
theorem dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (y : V → ℝ) :
    y ⬝ᵥ (A.outLaplacian *ᵥ y) ≤ A.maxLapEigenvalue * (y ⬝ᵥ y) := by
  have ⟨heig, hnorm, hquad, _⟩ := spectral_symOutLaplacian_expansion hA hbal y
  rw [← Matrix.dotProduct_symOutLaplacian_mulVec, hquad,
    show y ⬝ᵥ y = ∑ v : V, y v ^ 2 by simp [dotProduct, sq], hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i).2 (sq_nonneg _)

/-- **Mean-zero weighted Laplacian Rayleigh sandwich**: for any nonnegative weight-balanced matrix
`A` and any mean-zero vector `y : V → ℝ` (`∑ v, y v = 0`),
`A.algebraicConnectivity * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A.outLaplacian *ᵥ y) ≤ A.maxLapEigenvalue * (y ⬝ᵥ y)`.
-/
theorem outLaplacian_rayleigh_sandwich [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    A.algebraicConnectivity * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A.outLaplacian *ᵥ y) ∧
      y ⬝ᵥ (A.outLaplacian *ᵥ y) ≤ A.maxLapEigenvalue * (y ⬝ᵥ y) :=
  ⟨algebraicConnectivity_mul_dotProduct_le_outLaplacian hA hbal hy,
    dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue hA hbal y⟩

/-- On any nontrivial finite vertex set, `A.algebraicConnectivity ≤ A.maxLapEigenvalue` for every
nonnegative weight-balanced matrix `A`. -/
theorem algebraicConnectivity_le_maxLapEigenvalue [Nontrivial V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) :
    A.algebraicConnectivity ≤ A.maxLapEigenvalue := by
  classical
  obtain ⟨u₀, hu₀_sq, hu₀_sum⟩ := exists_unit_zero_sum (V := V)
  have hu₀_dot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
  have ⟨h1, h2⟩ := outLaplacian_rayleigh_sandwich hA hbal hu₀_sum
  rw [hu₀_dot, mul_one] at h1 h2
  exact h1.trans h2

/-- **Mean-zero symmetric out-Laplacian Rayleigh sandwich**. -/
theorem symOutLaplacian_rayleigh_sandwich [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    A.algebraicConnectivity * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A.symOutLaplacian *ᵥ y) ∧
      y ⬝ᵥ (A.symOutLaplacian *ᵥ y) ≤ A.maxLapEigenvalue * (y ⬝ᵥ y) := by
  simpa only [Matrix.dotProduct_symOutLaplacian_mulVec] using
    outLaplacian_rayleigh_sandwich hA hbal hy

/-- Spectral quadratic norm bound for the out-Laplacian of a symmetric nonnegative weight matrix:
`∑ v, ((A.outLaplacian *ᵥ y) v) ^ 2 ≤ A.maxLapEigenvalue * (y ⬝ᵥ (A.outLaplacian *ᵥ y))`. -/
theorem sum_sq_outLaplacian_mulVec_le_mul_dotProduct [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hsymm : A.IsSymm) (y : V → ℝ) :
    ∑ v : V, ((A.outLaplacian *ᵥ y) v) ^ 2 ≤
      A.maxLapEigenvalue * (y ⬝ᵥ (A.outLaplacian *ᵥ y)) := by
  have ⟨heig, _, hquad, hnorm_Ly⟩ := spectral_symOutLaplacian_expansion hA hsymm.isWeightBalanced y
  rw [← Matrix.symOutLaplacian_eq_of_isSymm hsymm, hnorm_Ly, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨h0, hmax⟩ := heig i
  have hsq : (A.isHermitian_symOutLaplacian).eigenvalues i ^ 2 ≤
      A.maxLapEigenvalue * (A.isHermitian_symOutLaplacian).eigenvalues i := by nlinarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Spectral operator-norm bound for the out-Laplacian of a symmetric nonnegative weight matrix:
`∑ v, ((A.outLaplacian *ᵥ y) v) ^ 2 ≤ A.maxLapEigenvalue ^ 2 * (y ⬝ᵥ y)`. -/
theorem sum_sq_outLaplacian_mulVec_le [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hsymm : A.IsSymm) (y : V → ℝ) :
    ∑ v : V, ((A.outLaplacian *ᵥ y) v) ^ 2 ≤ A.maxLapEigenvalue ^ 2 * (y ⬝ᵥ y) := by
  have h1 := sum_sq_outLaplacian_mulVec_le_mul_dotProduct hA hsymm y
  have h2 := dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue hA hsymm.isWeightBalanced y
  have hnn : 0 ≤ A.maxLapEigenvalue := maxLapEigenvalue_nonneg hA hsymm.isWeightBalanced
  nlinarith

/-- Entrywise monotonicity of `Matrix.maxLapEigenvalue` for nonnegative weight-balanced matrices. -/
theorem maxLapEigenvalue_mono {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hbalA : A.IsWeightBalanced) (hbalB : B.IsWeightBalanced) (hle : ∀ i j, A i j ≤ B i j) :
    A.maxLapEigenvalue ≤ B.maxLapEigenvalue := by
  classical
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let hHA := A.isHermitian_symOutLaplacian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let u : V → ℝ := ⇑(hHA.eigenvectorBasis i₀)
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖hHA.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hHA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have humax : u ⬝ᵥ (A.outLaplacian *ᵥ u) = A.maxLapEigenvalue := by
      rw [← Matrix.dotProduct_symOutLaplacian_mulVec, hHA.mulVec_eigenvectorBasis i₀,
        dotProduct_smul, smul_eq_mul, hu1, mul_one, maxLapEigenvalue_def]
      simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hdir : u ⬝ᵥ (A.outLaplacian *ᵥ u) ≤ u ⬝ᵥ (B.outLaplacian *ᵥ u) := by
      rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbalA,
        Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbalB]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (hle x y) (sq_nonneg _)) (by norm_num)
    have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hle i j)
    have hBmax := dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue hB hbalB u
    rw [hu1, mul_one] at hBmax
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [maxLapEigenvalue_isEmpty A, maxLapEigenvalue_isEmpty B]

/-- Out-weight upper bound on `Matrix.maxLapEigenvalue`: if `A` is nonnegative and weight-balanced
with `A.outWeight v ≤ d` for every vertex `v`, then `A.maxLapEigenvalue ≤ 2 * d`. -/
theorem maxLapEigenvalue_le_two_mul_of_forall_outWeight_le {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) {d : ℝ} (hd_nonneg : 0 ≤ d)
    (hd : ∀ v : V, A.outWeight v ≤ d) : A.maxLapEigenvalue ≤ 2 * d := by
  classical
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let hH := A.isHermitian_symOutLaplacian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let y : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hy1 : y ⬝ᵥ y = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, y, Real.norm_eq_abs, sq_abs] using hnorm
    have hymax : y ⬝ᵥ (A.outLaplacian *ᵥ y) = A.maxLapEigenvalue := by
      rw [← Matrix.dotProduct_symOutLaplacian_mulVec, hH.mulVec_eigenvectorBasis i₀,
        dotProduct_smul, smul_eq_mul, hy1, mul_one, maxLapEigenvalue_def]
      simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hquad := Matrix.dotProduct_outLaplacian_mulVec_le_two_mul_outWeight hA hbal y
    have hdeg_le : ∑ i : V, A.outWeight i * y i ^ 2 ≤ d := by
      calc ∑ i : V, A.outWeight i * y i ^ 2
            ≤ ∑ i : V, d * y i ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
        _ = d * (y ⬝ᵥ y) := by rw [← Finset.mul_sum]; simp [dotProduct, sq]
        _ = d := by rw [hy1, mul_one]
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [maxLapEigenvalue_isEmpty]; positivity

end WeightedRayleigh

/-! ### Concrete `Fin 3` witnesses -/

section Witnesses

/-- Weighted path on `Fin 3` with edge weights `2` on `{0, 1}` and `3` on `{1, 2}`. -/
def weightedPath3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
    else 0

/-- Weighted triangle on `Fin 3` adding edge `{0, 2}` of weight `1` to `weightedPath3`. -/
def weightedTriangle3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    weightedPath3 i j + if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- Positive algebraic connectivity witness on `weightedPath3`. -/
theorem algebraicConnectivity_weightedPath3_pos : 0 < weightedPath3.algebraicConnectivity := by
  have hnonneg : ∀ i j, 0 ≤ weightedPath3 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [weightedPath3]
  have hsymm : weightedPath3.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weightedPath3]
  have hconn : weightedPath3.supportSimpleGraph.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h01 : weightedPath3.supportSimpleGraph.Adj 0 1 := by
      rw [hsymm.supportSimpleGraph_adj]; constructor <;> [decide; norm_num [weightedPath3]]
    have h12 : weightedPath3.supportSimpleGraph.Adj 1 2 := by
      rw [hsymm.supportSimpleGraph_adj]; constructor <;> [decide; norm_num [weightedPath3]]
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact .refl _
    · exact h12.reachable
    · exact (h01.reachable.trans h12.reachable).symm
    · exact h12.symm.reachable
    · exact .refl _
  exact hsymm.algebraicConnectivity_pos_of_connected hnonneg hconn

/-- Monotonicity witness comparing `weightedPath3` and `weightedTriangle3`. -/
theorem algebraicConnectivity_weightedPath3_le_weightedTriangle3 :
    weightedPath3.algebraicConnectivity ≤ weightedTriangle3.algebraicConnectivity := by
  refine algebraicConnectivity_mono
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [weightedPath3])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [weightedPath3, weightedTriangle3])

end Witnesses

end Matrix
