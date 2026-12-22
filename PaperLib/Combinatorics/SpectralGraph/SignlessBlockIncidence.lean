/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BlockIncidence
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Signless Block Incidence Operators, Spectral Upper Bounds, and Two-by-Two Coercivity

This module develops the signless block incidence operator `SimpleGraph.signlessBlockIncidence`
($\mathcal{B}_+$) and its coboundary transpose `SimpleGraph.signlessBlockIncidenceTranspose`
($\mathcal{B}_+^\top$) for vector-valued signals on finite simple graphs, proves their exact
Hilbert-space adjointness and signless Laplacian quadratic-form identities under
`SimpleGraph.IsGraphOrientation`, establishes signless Laplacian spectral upper bounds in an
arbitrary real inner product space `H` without finite-dimensionality hypotheses, and derives the
exact $2 \times 2$ diagonal-block coercivity inequality governed by `Real.diagQuadMinEig` along
with regular-graph specializations and concrete `[Nontrivial]` witnesses.

As in `PaperLib.Combinatorics.SpectralGraph.BlockIncidence`, all Hilbert-space spectral bounds
hold in an arbitrary real inner product space `H`: for any vertex signal `x : V → H`, the finite
span `Submodule.span ℝ (Set.range x)` is finite-dimensional, permitting coordinatewise reduction via
`stdOrthonormalBasis` to the scalar Rayleigh bound for `SimpleGraph.signlessLapSpectralRadius`.

## Main declarations

- **Signless block incidence and coboundary operators**:
  `SimpleGraph.signlessBlockIncidence`, `SimpleGraph.signlessBlockIncidence_def`,
  `SimpleGraph.signlessBlockIncidence_apply`, `SimpleGraph.signlessBlockIncidenceTranspose`,
  `SimpleGraph.signlessBlockIncidenceTranspose_def`,
  `SimpleGraph.signlessBlockIncidenceTranspose_apply`,
  `SimpleGraph.signlessBlockIncidenceLinearMap`,
  `SimpleGraph.signlessBlockIncidenceLinearMap_apply`,
  `SimpleGraph.signlessBlockIncidenceTransposeLinearMap`,
  `SimpleGraph.signlessBlockIncidenceTransposeLinearMap_apply`,
  `SimpleGraph.sum_signlessBlockIncidence`,
  `SimpleGraph.signlessBlockIncidenceTranspose_const`,
  `SimpleGraph.sum_inner_signlessBlockIncidence`.
- **Orientation identities and signless quadratic forms**:
  `SimpleGraph.IsGraphOrientation.sum_neighborFinset_norm_add_sq`,
  `SimpleGraph.IsGraphOrientation.sum_signlessBlockIncidenceTranspose_sq_eq_dotProduct`,
  `SimpleGraph.IsGraphOrientation.sum_norm_sq_endpoints_eq_sum_degree_mul`,
  `SimpleGraph.IsGraphOrientation.sum_norm_sub_edge_sq`,
  `SimpleGraph.IsGraphOrientation.sum_neighborFinset_norm_sub_edge_sq`,
  `SimpleGraph.IsGraphOrientation.sum_incident_edge_norm_sub_sq`.
- **Signless Laplacian spectral upper bounds**:
  `SimpleGraph.IsGraphOrientation.sum_signlessBlockIncidenceTranspose_norm_sq_le`,
  `SimpleGraph.IsGraphOrientation.sum_signlessBlockIncidence_norm_sq_le`.
- **Two-by-two block lower eigenvalue**:
  `Real.diagQuadMinEig`, `Real.diagQuadMinEig_def`, `Real.diagQuadMinEig_comm`,
  `Real.diagQuadMinEig_neg_mid`, `Real.diagQuadMinEig_zero_right`,
  `Real.diagQuadMinEig_zero_mid`, `Real.diagQuadMinEig_self`, `Real.diagQuadMinEig_add_const`,
  `Real.diagQuadMinEig_le_min`, `Real.diagQuadMinEig_le_left`, `Real.diagQuadMinEig_le_right`,
  `Real.sub_diagQuadMinEig_mul_sub`, `Real.diagQuadMinEig_eq_div`, `Real.diagQuadMinEig_nonneg`,
  `Real.diagQuadMinEig_pos`, `Real.diagQuadMinEig_antitone_right`,
  `Real.diagQuadMinEig_mono_left`, `Real.diagQuadMinEig_mono_right`,
  `Real.two_mul_div_le_diagQuadMinEig`, `Real.diagQuadMinEig_le_two_mul_div`.
- **Hilbert-space $2 \times 2$ block coercivity and regular-graph bounds**:
  `SimpleGraph.IsGraphOrientation.diagQuadMinEig_mul_sum_le`,
  `SimpleGraph.IsGraphOrientation.diagQuadMinEig_signlessLapSpectralRadius_mul_sum_le`,
  `SimpleGraph.IsGraphOrientation.diagQuadMinEig_mul_sum_le_of_isRegularOfDegree`,
  `SimpleGraph.IsGraphOrientation.diagQuadMinEig_add_norm_sub_edge_sq_of_regular`,
  `SimpleGraph.IsGraphOrientation.two_mul_div_add_norm_sub_edge_sq_of_regular`.
- **Concrete `[Nontrivial]` and regular-graph witnesses**:
  `SimpleGraph.isGraphOrientation_top_fin_three`,
  `SimpleGraph.isGraphOrientation_cycleGraph`,
  `SimpleGraph.signless_spectral_top_fin_two_witness`,
  `SimpleGraph.diagQuadMinEig_top_fin_two_witness`,
  `SimpleGraph.diagQuadMinEig_top_fin_two_parametric_witness`,
  `SimpleGraph.signless_bot_fin_two_witness`,
  `SimpleGraph.regular_top_fin_three_sigma_witness`,
  `SimpleGraph.regular_cycleGraph_four_sigma_witness`.

## References

* Neelkamal Bhuyan, Debankur Mukherjee, Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Signless Block Incidence and Coboundary Operators -/

section SignlessBlockIncidence

section AddCommMonoid

variable {V E H : Type*} [AddCommMonoid H]

/-- The signless block incidence operator $\mathcal{B}_+$ associated to endpoints
`src tgt : E → V`, mapping an edge-indexed family `y : E → H` to the vertex-indexed family whose
value at `i : V` is $\sum_{e : \mathrm{src}(e) = i} y(e) + \sum_{e : \mathrm{tgt}(e) = i} y(e)$.
-/
def signlessBlockIncidence [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H)
    (i : V) : H :=
  ∑ e : E, ((if i = src e then y e else 0) + (if i = tgt e then y e else 0))

/-- Definitional unfolding of `SimpleGraph.signlessBlockIncidence`. -/
lemma signlessBlockIncidence_def [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H) :
    signlessBlockIncidence src tgt y =
      fun i ↦ ∑ e : E, ((if i = src e then y e else 0) + (if i = tgt e then y e else 0)) := by
  rfl

@[simp, grind =]
lemma signlessBlockIncidence_apply [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H)
    (i : V) :
    signlessBlockIncidence src tgt y i =
      ∑ e : E, ((if i = src e then y e else 0) + (if i = tgt e then y e else 0)) := by
  rfl

/-- The signless block coboundary (edge-sum) operator $\mathcal{B}_+^\top$ associated to endpoints
`src tgt : E → V`, mapping a vertex-indexed family `x : V → H` to the edge-indexed family
$e \mapsto x(\mathrm{src}(e)) + x(\mathrm{tgt}(e))$. -/
def signlessBlockIncidenceTranspose (src tgt : E → V) (x : V → H) (e : E) : H :=
  x (src e) + x (tgt e)

/-- Definitional unfolding of `SimpleGraph.signlessBlockIncidenceTranspose`. -/
lemma signlessBlockIncidenceTranspose_def (src tgt : E → V) (x : V → H) :
    signlessBlockIncidenceTranspose src tgt x = fun e ↦ x (src e) + x (tgt e) := by
  rfl

@[simp, grind =]
lemma signlessBlockIncidenceTranspose_apply (src tgt : E → V) (x : V → H) (e : E) :
    signlessBlockIncidenceTranspose src tgt x e = x (src e) + x (tgt e) := by
  rfl

@[simp]
lemma signlessBlockIncidence_zero [Fintype E] [DecidableEq V] (src tgt : E → V) :
    signlessBlockIncidence src tgt (0 : E → H) = 0 := by
  ext i; simp [signlessBlockIncidence_apply]

@[simp]
lemma signlessBlockIncidence_add [Fintype E] [DecidableEq V] (src tgt : E → V)
    (y₁ y₂ : E → H) :
    signlessBlockIncidence src tgt (y₁ + y₂) =
      signlessBlockIncidence src tgt y₁ + signlessBlockIncidence src tgt y₂ := by
  ext i
  simp only [signlessBlockIncidence_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by
    split_ifs <;> simp [add_left_comm, add_comm]

@[simp]
lemma signlessBlockIncidenceTranspose_zero (src tgt : E → V) :
    signlessBlockIncidenceTranspose src tgt (0 : V → H) = 0 := by
  ext e; simp [signlessBlockIncidenceTranspose_apply]

@[simp]
lemma signlessBlockIncidenceTranspose_add (src tgt : E → V) (x₁ x₂ : V → H) :
    signlessBlockIncidenceTranspose src tgt (x₁ + x₂) =
      signlessBlockIncidenceTranspose src tgt x₁ + signlessBlockIncidenceTranspose src tgt x₂ := by
  ext e
  simp only [signlessBlockIncidenceTranspose_apply, Pi.add_apply, add_left_comm, add_comm]

/-- Vertex conservation for `signlessBlockIncidence`: summing `signlessBlockIncidence src tgt y`
over all vertices yields twice the total edge sum `2 • ∑ e : E, y e`. -/
theorem sum_signlessBlockIncidence [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (y : E → H) :
    ∑ i : V, signlessBlockIncidence src tgt y i = 2 • ∑ e : E, y e := by
  simp_rw [signlessBlockIncidence_apply]
  rw [Finset.sum_comm, two_nsmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_add_distrib]
  simp

/-- Constant vertex signals double under `signlessBlockIncidenceTranspose`. -/
theorem signlessBlockIncidenceTranspose_const (src tgt : E → V) (c : H) :
    signlessBlockIncidenceTranspose src tgt (fun _ ↦ c) = fun _ ↦ 2 • c := by
  ext e; simp [signlessBlockIncidenceTranspose_apply, two_nsmul]

end AddCommMonoid

section AddCommGroup

variable {V E H : Type*} [AddCommGroup H]

@[simp]
lemma signlessBlockIncidence_neg [Fintype E] [DecidableEq V] (src tgt : E → V) (y : E → H) :
    signlessBlockIncidence src tgt (-y) = -signlessBlockIncidence src tgt y := by
  ext i
  simp only [signlessBlockIncidence_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> abel

@[simp]
lemma signlessBlockIncidence_sub [Fintype E] [DecidableEq V] (src tgt : E → V)
    (y₁ y₂ : E → H) :
    signlessBlockIncidence src tgt (y₁ - y₂) =
      signlessBlockIncidence src tgt y₁ - signlessBlockIncidence src tgt y₂ := by
  rw [sub_eq_add_neg, signlessBlockIncidence_add, signlessBlockIncidence_neg, ← sub_eq_add_neg]

@[simp]
lemma signlessBlockIncidenceTranspose_neg (src tgt : E → V) (x : V → H) :
    signlessBlockIncidenceTranspose src tgt (-x) = -signlessBlockIncidenceTranspose src tgt x := by
  ext e; simp only [signlessBlockIncidenceTranspose_apply, Pi.neg_apply]; abel

@[simp]
lemma signlessBlockIncidenceTranspose_sub (src tgt : E → V) (x₁ x₂ : V → H) :
    signlessBlockIncidenceTranspose src tgt (x₁ - x₂) =
      signlessBlockIncidenceTranspose src tgt x₁ - signlessBlockIncidenceTranspose src tgt x₂ := by
  rw [sub_eq_add_neg, signlessBlockIncidenceTranspose_add, signlessBlockIncidenceTranspose_neg,
    ← sub_eq_add_neg]

end AddCommGroup

section Module

variable {R V E H : Type*} [Semiring R] [AddCommMonoid H] [Module R H]

@[simp]
lemma signlessBlockIncidence_smul [Fintype E] [DecidableEq V] (src tgt : E → V)
    (r : R) (y : E → H) :
    signlessBlockIncidence src tgt (r • y) = r • signlessBlockIncidence src tgt y := by
  ext i
  simp only [signlessBlockIncidence_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp [smul_add]

@[simp]
lemma signlessBlockIncidenceTranspose_smul (src tgt : E → V) (r : R) (x : V → H) :
    signlessBlockIncidenceTranspose src tgt (r • x) =
      r • signlessBlockIncidenceTranspose src tgt x := by
  ext e; simp [signlessBlockIncidenceTranspose_apply, smul_add]

/-- Bundled `R`-linear map for `SimpleGraph.signlessBlockIncidence`. -/
def signlessBlockIncidenceLinearMap [Fintype E] [DecidableEq V] (src tgt : E → V) :
    (E → H) →ₗ[R] (V → H) where
  toFun := signlessBlockIncidence src tgt
  map_add' := signlessBlockIncidence_add src tgt
  map_smul' := signlessBlockIncidence_smul src tgt

@[simp, grind =]
lemma signlessBlockIncidenceLinearMap_apply [Fintype E] [DecidableEq V] (src tgt : E → V)
    (y : E → H) :
    signlessBlockIncidenceLinearMap (R := R) src tgt y = signlessBlockIncidence src tgt y := by
  rfl

/-- Bundled `R`-linear map for `SimpleGraph.signlessBlockIncidenceTranspose`. -/
def signlessBlockIncidenceTransposeLinearMap (src tgt : E → V) : (V → H) →ₗ[R] (E → H) where
  toFun := signlessBlockIncidenceTranspose src tgt
  map_add' := signlessBlockIncidenceTranspose_add src tgt
  map_smul' := signlessBlockIncidenceTranspose_smul src tgt

@[simp, grind =]
lemma signlessBlockIncidenceTransposeLinearMap_apply (src tgt : E → V) (x : V → H) :
    signlessBlockIncidenceTransposeLinearMap (R := R) src tgt x =
      signlessBlockIncidenceTranspose src tgt x := by
  rfl

end Module

section Adjointness

variable {V E H : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact Hilbert-space adjointness between `signlessBlockIncidence` and
`signlessBlockIncidenceTranspose`:
$\sum_{i \in V} \langle (\mathcal{B}_+ y)_i, x_i \rangle =
\sum_{e \in E} \langle y_e, (\mathcal{B}_+^\top x)_e \rangle$. -/
theorem sum_inner_signlessBlockIncidence (src tgt : E → V) (y : E → H) (x : V → H) :
    ∑ i : V, ⟪signlessBlockIncidence src tgt y i, x i⟫_ℝ =
      ∑ e : E, ⟪y e, signlessBlockIncidenceTranspose src tgt x e⟫_ℝ := by
  have hpick : ∀ (v : V) (w : H),
      ∑ i : V, ⟪if i = v then w else 0, x i⟫_ℝ = ⟪w, x v⟫_ℝ := fun v w ↦ by
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  calc
    ∑ i : V, ⟪signlessBlockIncidence src tgt y i, x i⟫_ℝ
        = ∑ i : V, ∑ e : E,
            (⟪if i = src e then y e else 0, x i⟫_ℝ +
              ⟪if i = tgt e then y e else 0, x i⟫_ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [signlessBlockIncidence_apply, sum_inner]
          exact Finset.sum_congr rfl fun e _ ↦ inner_add_left _ _ _
    _ = ∑ e : E, ∑ i : V,
          (⟪if i = src e then y e else 0, x i⟫_ℝ +
            ⟪if i = tgt e then y e else 0, x i⟫_ℝ) := Finset.sum_comm
    _ = ∑ e : E, ⟪y e, signlessBlockIncidenceTranspose src tgt x e⟫_ℝ := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_add_distrib, hpick (src e), hpick (tgt e),
            ← inner_add_right, signlessBlockIncidenceTranspose_apply]

end Adjointness

end SignlessBlockIncidence

/-! ### 2. Orientation Identities and Signless Quadratic Forms -/

section OrientationIdentities

private lemma sum_neighborFinset_eq_sum_ite {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (g : V → M) :
    ∑ j ∈ G.neighborFinset i, g j = ∑ j : V, if G.Adj i j then g j else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma sum_adj_symmetric_eq_two_mul_sum_edges {V E M : Type*} [Fintype V] [Fintype E]
    [AddCommMonoid M] {G : SimpleGraph V} [DecidableRel G.Adj] {src tgt : E → V}
    (h : IsGraphOrientation G src tgt) (f : V → V → M) (hsym : ∀ u v, f u v = f v u) :
    ∑ i : V, ∑ j : V, (if G.Adj i j then f i j else 0) =
      2 • ∑ e : E, f (src e) (tgt e) := by
  classical
  have hterm : ∀ i j : V,
      (if G.Adj i j then f i j else 0) =
        ∑ e : E, ((if src e = i ∧ tgt e = j then f i j else 0) +
          (if src e = j ∧ tgt e = i then f i j else 0)) := fun i j ↦ by
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte]
      obtain ⟨e₀, he₀⟩ := h.2.2 i j hadj
      rw [Finset.sum_eq_single e₀]
      · rcases he₀ with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · simp [hs, ht, hadj.ne]
        · simp [hs, ht, hadj.ne.symm]
      · intro e _ hne
        have he₀_sym : s(src e₀, tgt e₀) = s(i, j) := by
          rcases he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
        have h1 : ¬ (src e = i ∧ tgt e = j) := fun ⟨hs, ht⟩ ↦
          hne (h.inj (by rw [hs, ht, he₀_sym]))
        have h2 : ¬ (src e = j ∧ tgt e = i) := fun ⟨hs, ht⟩ ↦
          hne (h.inj (by rw [hs, ht, Sym2.eq_swap, he₀_sym]))
        simp [h1, h2]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · simp only [hadj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have h1 : ¬ (src e = i ∧ tgt e = j) := by rintro ⟨rfl, rfl⟩; exact hadj (h.adj e)
      have h2 : ¬ (src e = j ∧ tgt e = i) := by rintro ⟨rfl, rfl⟩; exact hadj (h.adj e).symm
      simp [h1, h2]
  have hsingle : ∀ a b : V,
      ∑ i : V, ∑ j : V, (if a = i ∧ b = j then f i j else 0) = f a b := fun a b ↦ by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  calc
    ∑ i : V, ∑ j : V, (if G.Adj i j then f i j else 0)
        = ∑ i : V, ∑ j : V, ∑ e : E,
            ((if src e = i ∧ tgt e = j then f i j else 0) +
              (if src e = j ∧ tgt e = i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = ∑ i : V, ∑ e : E, ∑ j : V,
          ((if src e = i ∧ tgt e = j then f i j else 0) +
            (if src e = j ∧ tgt e = i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ e : E, ∑ i : V, ∑ j : V,
          ((if src e = i ∧ tgt e = j then f i j else 0) +
            (if src e = j ∧ tgt e = i then f i j else 0)) := Finset.sum_comm
    _ = ∑ e : E, (f (src e) (tgt e) + f (tgt e) (src e)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp_rw [Finset.sum_add_distrib]
          rw [hsingle (src e) (tgt e)]
          have hcomm : ∀ i j : V,
              (if src e = j ∧ tgt e = i then f i j else 0) =
                (if tgt e = i ∧ src e = j then f i j else 0) := fun i j ↦ by simp [and_comm]
          simp_rw [hcomm, hsingle (tgt e) (src e)]
    _ = 2 • ∑ e : E, f (src e) (tgt e) := by
          rw [two_nsmul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by rw [hsym (tgt e) (src e)]

namespace IsGraphOrientation

section Normed

variable {V E H : Type*} [Fintype V] [Fintype E] [SeminormedAddCommGroup H]
  {G : SimpleGraph V} {src tgt : E → V}

/-- The directed-pair sum of squared neighbor sums equals twice the edge-summed squared norm of
`signlessBlockIncidenceTranspose`. -/
theorem sum_neighborFinset_norm_add_sq [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (x : V → H) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x i + x j‖ ^ 2 =
      2 * ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2 := by
  have h1 :
      ∑ i : V, ∑ j ∈ G.neighborFinset i, ‖x i + x j‖ ^ 2 =
        ∑ i : V, ∑ j : V, if G.Adj i j then ‖x i + x j‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      sum_neighborFinset_eq_sum_ite G i (fun j ↦ ‖x i + x j‖ ^ 2)
  rw [h1, sum_adj_symmetric_eq_two_mul_sum_edges h (fun u v ↦ ‖x u + x v‖ ^ 2)
    (fun u v ↦ by rw [add_comm (x u)])]
  simp [signlessBlockIncidenceTranspose_apply, two_mul]

/-- Scalar quadratic-form identity connecting `signlessBlockIncidenceTranspose` and
`G.signlessLapMatrix ℝ`:
$\sum_{e \in E} ((\mathcal{B}_+^\top u)_e)^2 = u^\top Q(G) u$. -/
theorem sum_signlessBlockIncidenceTranspose_sq_eq_dotProduct [DecidableEq V] [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (u : V → ℝ) :
    ∑ e : E, (signlessBlockIncidenceTranspose src tgt u e) ^ 2 =
      u ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ u) := by
  rw [G.dotProduct_signlessLapMatrix_mulVec u,
    sum_adj_symmetric_eq_two_mul_sum_edges h (fun a b ↦ (u a + u b) ^ 2) fun a b ↦ by ring]
  simp only [signlessBlockIncidenceTranspose_apply, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Summing endpoint squared norms over all edges weights each vertex by its graph degree:
$\sum_{e \in E} (\|x(\mathrm{src}(e))\|^2 + \|x(\mathrm{tgt}(e))\|^2) =
\sum_{i \in V} d_i \|x_i\|^2$. -/
theorem sum_norm_sq_endpoints_eq_sum_degree_mul [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (x : V → H) :
    ∑ e : E, (‖x (src e)‖ ^ 2 + ‖x (tgt e)‖ ^ 2) =
      ∑ i : V, (G.degree i : ℝ) * ‖x i‖ ^ 2 := by
  have hsym := sum_adj_symmetric_eq_two_mul_sum_edges h
    (fun u v ↦ ‖x u‖ ^ 2 + ‖x v‖ ^ 2) (fun u v ↦ add_comm _ _)
  have hlhs :
      ∑ i : V, ∑ j : V, (if G.Adj i j then ‖x i‖ ^ 2 + ‖x j‖ ^ 2 else 0) =
        2 * ∑ i : V, (G.degree i : ℝ) * ‖x i‖ ^ 2 := by
    have hnb :
        ∑ i : V, ∑ j : V, (if G.Adj i j then ‖x i‖ ^ 2 + ‖x j‖ ^ 2 else 0) =
          ∑ i : V, ∑ j ∈ G.neighborFinset i, (‖x i‖ ^ 2 + ‖x j‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦
        (sum_neighborFinset_eq_sum_ite G i (fun j ↦ ‖x i‖ ^ 2 + ‖x j‖ ^ 2)).symm
    rw [hnb]
    simp_rw [Finset.sum_add_distrib]
    rw [sum_neighborFinset_eq_sum_degree_mul]
    have hfirst :
        ∑ i : V, ∑ _j ∈ G.neighborFinset i, ‖x i‖ ^ 2 =
          ∑ i : V, (G.degree i : ℝ) * ‖x i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hfirst, two_mul]
  rw [hsym, two_nsmul, ← two_mul] at hlhs
  linarith

/-- Incidence-sum identity for vertex-edge discrepancies: summing `‖x i - z e‖ ^ 2` over all
incident `(i, e)` pairs recovers `∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2)`. -/
theorem sum_incident_edge_norm_sub_sq [DecidableEq V]
    (h : IsGraphOrientation G src tgt) (x : V → H) (z : E → H) :
    ∑ i : V, ∑ e ∈ Finset.univ.filter (fun e ↦ i = src e ∨ i = tgt e), ‖x i - z e‖ ^ 2 =
      ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : src e ≠ tgt e := h.src_ne_tgt e
  have hsplit : ∀ i : V,
      (if i = src e ∨ i = tgt e then ‖x i - z e‖ ^ 2 else 0) =
        (if i = src e then ‖x i - z e‖ ^ 2 else 0) +
          (if i = tgt e then ‖x i - z e‖ ^ 2 else 0) := fun i ↦ by
    by_cases hs : i = src e
    · subst hs; simp [hne]
    · by_cases ht : i = tgt e
      · subst ht; simp [hne.symm]
      · simp [hs, ht]
  simp [hsplit, Finset.sum_add_distrib]

end Normed

section InnerProduct

variable {V E H : Type*} [Fintype V] [Fintype E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {G : SimpleGraph V} {src tgt : E → V}

/-- Algebraic expansion of edgewise endpoint-discrepancy energies in terms of vertex degrees and
`signlessBlockIncidenceTranspose`:
$\sum_{e \in E} (\|x_{\mathrm{src}(e)} - z_e\|^2 + \|x_{\mathrm{tgt}(e)} - z_e\|^2) =
\sum_{i \in V} d_i \|x_i\|^2 - 2 \sum_{e \in E} \langle (\mathcal{B}_+^\top x)_e, z_e \rangle +
2 \sum_{e \in E} \|z_e\|^2$. -/
theorem sum_norm_sub_edge_sq [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (x : V → H) (z : E → H) :
    ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) =
      (∑ i : V, (G.degree i : ℝ) * ‖x i‖ ^ 2) -
        2 * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
          2 * ∑ e : E, ‖z e‖ ^ 2 := by
  have hexp : ∀ e : E,
      ‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2 =
        (‖x (src e)‖ ^ 2 + ‖x (tgt e)‖ ^ 2) -
          2 * ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ + 2 * ‖z e‖ ^ 2 := fun e ↦ by
    rw [norm_sub_sq_real, norm_sub_sq_real, signlessBlockIncidenceTranspose_apply, inner_add_left]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h.sum_norm_sq_endpoints_eq_sum_degree_mul x]

/-- Scaled algebraic decomposition of neighbor endpoint norm-squared differences:
$2 \sum_{e \in E} (\|x_{\mathrm{src}(e)} - z_e\|^2 + \|x_{\mathrm{tgt}(e)} - z_e\|^2) =
2 \sum_{i \in V} d_i \|x_i\|^2 - 4 \sum_{e \in E} \langle (\mathcal{B}_+^\top x)_e, z_e \rangle +
4 \sum_{e \in E} \|z_e\|^2$. -/
theorem sum_neighborFinset_norm_sub_edge_sq [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (x : V → H) (z : E → H) :
    2 * ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) =
      2 * (∑ i : V, (G.degree i : ℝ) * ‖x i‖ ^ 2) -
        4 * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
          4 * ∑ e : E, ‖z e‖ ^ 2 := by
  rw [h.sum_norm_sub_edge_sq x z]
  ring

end InnerProduct

end IsGraphOrientation

end OrientationIdentities

/-! ### 3. Signless Laplacian Spectral Upper Bounds in Arbitrary Inner Product Spaces -/

section SpectralBounds

namespace IsGraphOrientation

variable {V E H : Type*} [Fintype V] [Fintype E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SimpleGraph V} {src tgt : E → V}

/-- Hilbert-space spectral upper bound for `signlessBlockIncidenceTranspose` in an arbitrary real
inner product space `H` (no finite-dimensionality hypothesis required):
$\sum_{e \in E} \|(\mathcal{B}_+^\top x)_e\|^2 \le q(G) \sum_{i \in V} \|x_i\|^2$. -/
theorem sum_signlessBlockIncidenceTranspose_norm_sq_le [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (x : V → H) :
    ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2 ≤
      G.signlessLapSpectralRadius * ∑ i : V, ‖x i‖ ^ 2 := by
  classical
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let b := stdOrthonormalBasis ℝ S
  let xs : V → S := fun i ↦ ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hnorm_x : ∀ i : V, ‖x i‖ ^ 2 = ∑ k, ⟪b k, xs i⟫_ℝ ^ 2 := fun i ↦ by
    have hp := b.sum_sq_norm_inner_right (xs i)
    simp only [Real.norm_eq_abs, sq_abs] at hp
    exact hp.symm
  have hnorm_add : ∀ e : E,
      ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2 =
        ∑ k, (⟪b k, xs (src e)⟫_ℝ + ⟪b k, xs (tgt e)⟫_ℝ) ^ 2 := fun e ↦ by
    have hp := b.sum_sq_norm_inner_right (xs (src e) + xs (tgt e))
    simp only [Real.norm_eq_abs, sq_abs, inner_add_right] at hp
    simpa [signlessBlockIncidenceTranspose_apply, xs] using hp.symm
  calc
    ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2
        = ∑ e : E, ∑ k, (⟪b k, xs (src e)⟫_ℝ + ⟪b k, xs (tgt e)⟫_ℝ) ^ 2 :=
          Finset.sum_congr rfl fun e _ ↦ hnorm_add e
    _ = ∑ k, ∑ e : E, (⟪b k, xs (src e)⟫_ℝ + ⟪b k, xs (tgt e)⟫_ℝ) ^ 2 := Finset.sum_comm
    _ ≤ ∑ k, G.signlessLapSpectralRadius * ∑ i : V, ⟪b k, xs i⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let u : V → ℝ := fun i ↦ ⟪b k, xs i⟫_ℝ
          have hray := G.signlessLapSpectralRadius_dotProduct_mulVec_le u
          have huu : u ⬝ᵥ u = ∑ i : V, u i ^ 2 := by
            simp only [dotProduct, sq]
          rw [← h.sum_signlessBlockIncidenceTranspose_sq_eq_dotProduct u, huu] at hray
          simpa only [u, signlessBlockIncidenceTranspose_apply] using hray
    _ = G.signlessLapSpectralRadius * ∑ i : V, ∑ k, ⟪b k, xs i⟫_ℝ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ = G.signlessLapSpectralRadius * ∑ i : V, ‖x i‖ ^ 2 :=
          congrArg _ (Finset.sum_congr rfl fun i _ ↦ (hnorm_x i).symm)

/-- Dual Hilbert-space spectral upper bound for `signlessBlockIncidence` in an arbitrary real inner
product space `H` (no finite-dimensionality hypothesis required):
$\sum_{i \in V} \|(\mathcal{B}_+ y)_i\|^2 \le q(G) \sum_{e \in E} \|y_e\|^2$. -/
theorem sum_signlessBlockIncidence_norm_sq_le [DecidableEq V] [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (y : E → H) :
    ∑ i : V, ‖signlessBlockIncidence src tgt y i‖ ^ 2 ≤
      G.signlessLapSpectralRadius * ∑ e : E, ‖y e‖ ^ 2 := by
  let x : V → H := signlessBlockIncidence src tgt y
  set B : ℝ := ∑ i : V, ‖x i‖ ^ 2
  set Y : ℝ := ∑ e : E, ‖y e‖ ^ 2
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hB0 : B = 0
  · rw [hB0]
    exact mul_nonneg G.signlessLapSpectralRadius_nonneg hY_nonneg
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
    have hB_eq : B = ∑ e : E, ⟪y e, signlessBlockIncidenceTranspose src tgt x e⟫_ℝ := calc
      B = ∑ i : V, ⟪x i, x i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm
      _ = ∑ e : E, ⟪y e, signlessBlockIncidenceTranspose src tgt x e⟫_ℝ :=
          sum_inner_signlessBlockIncidence src tgt y x
    have hcs :
        B ^ 2 ≤ Y * ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2 := by
      have h1 : B ≤ ∑ e : E, ‖y e‖ * ‖signlessBlockIncidenceTranspose src tgt x e‖ := by
        rw [hB_eq]
        exact Finset.sum_le_sum fun e _ ↦ real_inner_le_norm _ _
      exact (pow_le_pow_left₀ hB_nonneg h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun e ↦ ‖y e‖) (fun e ↦ ‖signlessBlockIncidenceTranspose src tgt x e‖))
    have hfwd := h.sum_signlessBlockIncidenceTranspose_norm_sq_le x
    have hmul : B * B ≤ (G.signlessLapSpectralRadius * Y) * B := calc
      B * B = B ^ 2 := (sq B).symm
      _ ≤ Y * ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2 := hcs
      _ ≤ Y * (G.signlessLapSpectralRadius * B) := mul_le_mul_of_nonneg_left hfwd hY_nonneg
      _ = (G.signlessLapSpectralRadius * Y) * B := by ring
    exact le_of_mul_le_mul_right hmul hB_pos

end IsGraphOrientation

end SpectralBounds

end SimpleGraph

/-! ### 4. Two-by-Two Diagonal-Block Lower Eigenvalue -/

namespace Real

section DiagQuadMinEig

/-- Smaller eigenvalue $\lambda_{\min}(a, c, d, w) = \frac{1}{2}\bigl(a + d -
\sqrt{(d - a)^2 + 4 c^2 w}\bigr)$ of the $2 \times 2$ symmetric matrix
$\begin{pmatrix} a & c\sqrt{w} \\ c\sqrt{w} & d \end{pmatrix}$ for $w \ge 0$. -/
noncomputable def diagQuadMinEig (a c d w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a + d - Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w))

/-- Definitional unfolding of `Real.diagQuadMinEig`. -/
lemma diagQuadMinEig_def (a c d w : ℝ) :
    diagQuadMinEig a c d w =
      (1 / 2 : ℝ) * (a + d - Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w)) := by
  rfl

/-- Symmetry of `Real.diagQuadMinEig` under swapping the two diagonal entries `a` and `d`. -/
lemma diagQuadMinEig_comm (a c d w : ℝ) :
    diagQuadMinEig a c d w = diagQuadMinEig d c a w := by
  simp only [diagQuadMinEig_def, add_comm a d, sub_sq_comm d a]

/-- Negating the off-diagonal coefficient `c` leaves `Real.diagQuadMinEig` unchanged. -/
@[simp]
lemma diagQuadMinEig_neg_mid (a c d w : ℝ) :
    diagQuadMinEig a (-c) d w = diagQuadMinEig a c d w := by
  simp [diagQuadMinEig_def]

private lemma half_add_sub_abs_sub_eq_min (a d : ℝ) :
    (1 / 2 : ℝ) * (a + d - |d - a|) = min a d := by
  rcases le_total a d with had | hda
  · rw [abs_of_nonneg (sub_nonneg.mpr had), min_eq_left had]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hda), min_eq_right hda]
    ring

@[simp]
lemma diagQuadMinEig_zero_right (a c d : ℝ) :
    diagQuadMinEig a c d 0 = min a d := by
  rw [diagQuadMinEig_def, mul_zero, add_zero, Real.sqrt_sq_eq_abs, half_add_sub_abs_sub_eq_min]

@[simp]
lemma diagQuadMinEig_zero_mid (a d w : ℝ) :
    diagQuadMinEig a 0 d w = min a d := by
  rw [diagQuadMinEig_def, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero,
    Real.sqrt_sq_eq_abs, half_add_sub_abs_sub_eq_min]

/-- When `a = d`, `diagQuadMinEig a c a w = a - |c| * Real.sqrt w`. -/
lemma diagQuadMinEig_self (a c w : ℝ) :
    diagQuadMinEig a c a w = a - |c| * Real.sqrt w := by
  rw [diagQuadMinEig_def, sub_self, sq, mul_zero, zero_add, mul_assoc 4 (c ^ 2) w,
    Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_sq_eq_abs]
  ring

/-- Translation equivariance: shifting both diagonal entries by `s` shifts `diagQuadMinEig` by `s`.
-/
lemma diagQuadMinEig_add_const (a c d w s : ℝ) :
    diagQuadMinEig (a + s) c (d + s) w = diagQuadMinEig a c d w + s := by
  rw [diagQuadMinEig_def, diagQuadMinEig_def, show (d + s) - (a + s) = d - a by ring]
  ring

/-- For `0 ≤ w`, `diagQuadMinEig a c d w ≤ min a d`. -/
lemma diagQuadMinEig_le_min {a c d w : ℝ} (hw : 0 ≤ w) :
    diagQuadMinEig a c d w ≤ min a d := by
  have hsq : (d - a) ^ 2 ≤ (d - a) ^ 2 + 4 * c ^ 2 * w :=
    le_add_of_nonneg_right (by positivity)
  have hsqrt : |d - a| ≤ Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w) := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  rw [diagQuadMinEig_def, ← half_add_sub_abs_sub_eq_min a d]
  linarith

/-- For `0 ≤ w`, `diagQuadMinEig a c d w ≤ a`. -/
lemma diagQuadMinEig_le_left {a c d w : ℝ} (hw : 0 ≤ w) :
    diagQuadMinEig a c d w ≤ a :=
  (diagQuadMinEig_le_min hw).trans (min_le_left a d)

/-- For `0 ≤ w`, `diagQuadMinEig a c d w ≤ d`. -/
lemma diagQuadMinEig_le_right {a c d w : ℝ} (hw : 0 ≤ w) :
    diagQuadMinEig a c d w ≤ d :=
  (diagQuadMinEig_le_min hw).trans (min_le_right a d)

/-- Characteristic determinant identity for `diagQuadMinEig`: whenever `0 ≤ w`,
`(a - diagQuadMinEig a c d w) * (d - diagQuadMinEig a c d w) = c ^ 2 * w`. -/
theorem sub_diagQuadMinEig_mul_sub {a c d w : ℝ} (hw : 0 ≤ w) :
    (a - diagQuadMinEig a c d w) * (d - diagQuadMinEig a c d w) = c ^ 2 * w := by
  set Δ : ℝ := (d - a) ^ 2 + 4 * c ^ 2 * w
  have hΔ : 0 ≤ Δ := by positivity
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  rw [diagQuadMinEig_def]
  change (a - (1 / 2 : ℝ) * (a + d - Real.sqrt Δ)) *
      (d - (1 / 2 : ℝ) * (a + d - Real.sqrt Δ)) = c ^ 2 * w
  have halg :
      (a - (1 / 2 : ℝ) * (a + d - Real.sqrt Δ)) *
          (d - (1 / 2 : ℝ) * (a + d - Real.sqrt Δ)) =
        (1 / 4 : ℝ) * (Real.sqrt Δ ^ 2 - (d - a) ^ 2) := by
    ring
  rw [halg, hsq]
  dsimp [Δ]
  ring

/-- Rationalized representation of `diagQuadMinEig`: whenever `0 ≤ w` and
`0 < a + d + Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w)`,
`diagQuadMinEig a c d w = 2 * (a * d - c ^ 2 * w) / (a + d + Real.sqrt (...))`. -/
theorem diagQuadMinEig_eq_div {a c d w : ℝ} (hw : 0 ≤ w)
    (hpos : 0 < a + d + Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w)) :
    diagQuadMinEig a c d w =
      2 * (a * d - c ^ 2 * w) / (a + d + Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w)) := by
  set Δ : ℝ := (d - a) ^ 2 + 4 * c ^ 2 * w
  have hΔ : 0 ≤ Δ := by positivity
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  rw [eq_div_iff hpos.ne', diagQuadMinEig_def]
  change (1 / 2 : ℝ) * (a + d - Real.sqrt Δ) * (a + d + Real.sqrt Δ) = 2 * (a * d - c ^ 2 * w)
  have hdiff :
      (1 / 2 : ℝ) * (a + d - Real.sqrt Δ) * (a + d + Real.sqrt Δ) =
        (1 / 2 : ℝ) * ((a + d) ^ 2 - Real.sqrt Δ ^ 2) := by
    ring
  rw [hdiff, hsq]
  dsimp [Δ]
  ring

/-- Nonnegativity criterion for `Real.diagQuadMinEig`: if `0 ≤ a`, `0 ≤ d`, and
`c ^ 2 * w ≤ a * d`, then `0 ≤ diagQuadMinEig a c d w`. -/
theorem diagQuadMinEig_nonneg {a c d w : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : c ^ 2 * w ≤ a * d) :
    0 ≤ diagQuadMinEig a c d w := by
  rw [diagQuadMinEig_def]
  have hsqrt : Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w) ≤ a + d := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    linarith
  linarith

/-- Strict positivity criterion for `Real.diagQuadMinEig`: if `0 < a + d` and
`c ^ 2 * w < a * d`, then `0 < diagQuadMinEig a c d w`. -/
theorem diagQuadMinEig_pos {a c d w : ℝ}
    (had : 0 < a + d) (hdet : c ^ 2 * w < a * d) :
    0 < diagQuadMinEig a c d w := by
  rw [diagQuadMinEig_def]
  have hsqrt : Real.sqrt ((d - a) ^ 2 + 4 * c ^ 2 * w) < a + d :=
    Real.sqrt_lt' had |>.mpr (by linarith)
  linarith

/-- Anti-monotonicity of `Real.diagQuadMinEig` in the spectral bound parameter `w`. -/
theorem diagQuadMinEig_antitone_right {a c d w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) :
    diagQuadMinEig a c d w₂ ≤ diagQuadMinEig a c d w₁ := by
  rw [diagQuadMinEig_def, diagQuadMinEig_def]
  have hle : (d - a) ^ 2 + 4 * c ^ 2 * w₁ ≤ (d - a) ^ 2 + 4 * c ^ 2 * w₂ := by
    have hc : 0 ≤ 4 * c ^ 2 := by positivity
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hle
  linarith

/-- Monotonicity of `Real.diagQuadMinEig` in the first diagonal entry `a` for `0 ≤ w`. -/
theorem diagQuadMinEig_mono_left {a₁ a₂ c d w : ℝ} (hw : 0 ≤ w) (ha : a₁ ≤ a₂) :
    diagQuadMinEig a₁ c d w ≤ diagQuadMinEig a₂ c d w := by
  set Δ₁ : ℝ := (d - a₁) ^ 2 + 4 * c ^ 2 * w
  set Δ₂ : ℝ := (d - a₂) ^ 2 + 4 * c ^ 2 * w
  have hΔ₁ : 0 ≤ Δ₁ := by positivity
  have habs : a₁ - d ≤ Real.sqrt Δ₁ := by
    have h1 : (d - a₁) ^ 2 ≤ Δ₁ := le_add_of_nonneg_right (by positivity)
    have h2 : |d - a₁| ≤ Real.sqrt Δ₁ := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h1
    exact (neg_le_abs (d - a₁)).trans' (by linarith) |>.trans h2
  have hsqrt_le : Real.sqrt Δ₂ ≤ Real.sqrt Δ₁ + (a₂ - a₁) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq₁ : Real.sqrt Δ₁ ^ 2 = Δ₁ := Real.sq_sqrt hΔ₁
    have hexp :
        (Real.sqrt Δ₁ + (a₂ - a₁)) ^ 2 - Δ₂ =
          2 * (a₂ - a₁) * (Real.sqrt Δ₁ + d - a₁) := by
      have hid : Δ₁ - Δ₂ = (d - a₁) ^ 2 - (d - a₂) ^ 2 := by dsimp [Δ₁, Δ₂]; ring
      nlinarith [hsq₁, hid]
    have hdiff : 0 ≤ 2 * (a₂ - a₁) * (Real.sqrt Δ₁ + d - a₁) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  rw [diagQuadMinEig_def, diagQuadMinEig_def]
  change (1 / 2 : ℝ) * (a₁ + d - Real.sqrt Δ₁) ≤ (1 / 2 : ℝ) * (a₂ + d - Real.sqrt Δ₂)
  linarith

/-- Monotonicity of `Real.diagQuadMinEig` in the second diagonal entry `d` for `0 ≤ w`. -/
theorem diagQuadMinEig_mono_right {a c d₁ d₂ w : ℝ} (hw : 0 ≤ w) (hd : d₁ ≤ d₂) :
    diagQuadMinEig a c d₁ w ≤ diagQuadMinEig a c d₂ w := by
  rw [diagQuadMinEig_comm a c d₁ w, diagQuadMinEig_comm a c d₂ w]
  exact diagQuadMinEig_mono_left hw hd

/-- Sharp algebraic lower bound on the $2 \times 2$ block coercivity constant for `D`-regular
graphs (`2 ≤ D`, `0 < βm`, `0 ≤ μ + lam`):
`2 * (μ + lam) / (2 * D + κ) ≤ diagQuadMinEig (μ + lam + 2 * βm * D) (-2 * βm) (4 * βm) (2 * D)`
where `κ = (μ + lam) / (2 * βm)`. -/
theorem two_mul_div_le_diagQuadMinEig {μ lam βm D : ℝ}
    (hD : 2 ≤ D) (hβ : 0 < βm) (hs : 0 ≤ μ + lam) :
    2 * (μ + lam) / (2 * D + (μ + lam) / (2 * βm)) ≤
      diagQuadMinEig (μ + lam + 2 * βm * D) (-2 * βm) (4 * βm) (2 * D) := by
  set s : ℝ := μ + lam
  set a : ℝ := s + 2 * βm * D
  set c : ℝ := -2 * βm
  set d : ℝ := 4 * βm
  set w : ℝ := 2 * D
  set Δ : ℝ := (d - a) ^ 2 + 4 * c ^ 2 * w
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hpos_sum : 0 < a + d + Real.sqrt Δ := by
    have ha_pos : 0 < a := by dsimp [a]; nlinarith
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hsqrt_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg _
    linarith
  rw [diagQuadMinEig_eq_div hw0 hpos_sum]
  have hnum_eq : 2 * (a * d - c ^ 2 * w) = 8 * βm * s := by
    dsimp [a, c, d, w]; ring
  have hden_eq : 4 * βm * (2 * D + s / (2 * βm)) = 8 * βm * D + 2 * s := by
    field_simp [hβ.ne']
    ring
  have hfrac_lhs : 2 * s / (2 * D + s / (2 * βm)) = 8 * βm * s / (8 * βm * D + 2 * s) := by
    rw [← hden_eq]
    field_simp [hβ.ne']
    ring
  have hden_pos : 0 < 8 * βm * D + 2 * s := by nlinarith
  have hsqrt_le : Real.sqrt Δ ≤ 6 * βm * D + s - 4 * βm := by
    refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
    have hΔ_eq : Δ = (2 * βm * D + s - 4 * βm) ^ 2 + 32 * βm ^ 2 * D := by
      dsimp [Δ, a, c, d, w]; ring
    have hdiff : (6 * βm * D + s - 4 * βm) ^ 2 - Δ =
        32 * βm ^ 2 * D * (D - 2) + 8 * βm * D * s := by
      rw [hΔ_eq]; ring
    have hnonneg : 0 ≤ 32 * βm ^ 2 * D * (D - 2) + 8 * βm * D * s := by
      have h1 : 0 ≤ 32 * βm ^ 2 * D * (D - 2) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      have h2 : 0 ≤ 8 * βm * D * s :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) hs
      linarith
    linarith
  have had_le : a + d + Real.sqrt Δ ≤ 8 * βm * D + 2 * s := by
    have had_eq : a + d = s + 2 * βm * D + 4 * βm := rfl
    linarith
  change 2 * s / (2 * D + s / (2 * βm)) ≤ 2 * (a * d - c ^ 2 * w) / (a + d + Real.sqrt Δ)
  rw [hfrac_lhs, hnum_eq]
  exact div_le_div_of_nonneg_left (by positivity) hpos_sum had_le

/-- Sharp algebraic upper bound on the $2 \times 2$ block coercivity constant for `D`-regular
graphs (`0 < D`, `0 < βm`, `0 ≤ μ + lam`):
`diagQuadMinEig (μ + lam + 2 * βm * D) (-2 * βm) (4 * βm) (2 * D) ≤ 2 * (μ + lam) / (D + κ)`
where `κ = (μ + lam) / (2 * βm)`. -/
theorem diagQuadMinEig_le_two_mul_div {μ lam βm D : ℝ}
    (hD : 0 < D) (hβ : 0 < βm) (hs : 0 ≤ μ + lam) :
    diagQuadMinEig (μ + lam + 2 * βm * D) (-2 * βm) (4 * βm) (2 * D) ≤
      2 * (μ + lam) / (D + (μ + lam) / (2 * βm)) := by
  set s : ℝ := μ + lam
  set a : ℝ := s + 2 * βm * D
  set c : ℝ := -2 * βm
  set d : ℝ := 4 * βm
  set w : ℝ := 2 * D
  set Δ : ℝ := (d - a) ^ 2 + 4 * c ^ 2 * w
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hpos_sum : 0 < a + d + Real.sqrt Δ := by
    have ha_pos : 0 < a := by dsimp [a]; nlinarith
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hsqrt_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg _
    linarith
  rw [diagQuadMinEig_eq_div hw0 hpos_sum]
  have hnum_eq : 2 * (a * d - c ^ 2 * w) = 8 * βm * s := by
    dsimp [a, c, d, w]; ring
  have hden_eq : 4 * βm * (D + s / (2 * βm)) = 4 * βm * D + 2 * s := by
    field_simp [hβ.ne']
    ring
  have hfrac_rhs : 2 * s / (D + s / (2 * βm)) = 8 * βm * s / (4 * βm * D + 2 * s) := by
    rw [← hden_eq]
    field_simp [hβ.ne']
    ring
  have hden_pos : 0 < 4 * βm * D + 2 * s := by nlinarith
  have hle_sqrt : 2 * βm * D + s - 4 * βm ≤ Real.sqrt Δ := by
    refine Real.le_sqrt_of_sq_le ?_
    have hΔ_eq : Δ = (2 * βm * D + s - 4 * βm) ^ 2 + 32 * βm ^ 2 * D := by
      dsimp [Δ, a, c, d, w]; ring
    have h32 : 0 ≤ 32 * βm ^ 2 * D := by positivity
    linarith
  have hden_le : 4 * βm * D + 2 * s ≤ a + d + Real.sqrt Δ := by
    have had_eq : a + d = s + 2 * βm * D + 4 * βm := rfl
    linarith
  change 2 * (a * d - c ^ 2 * w) / (a + d + Real.sqrt Δ) ≤ 2 * s / (D + s / (2 * βm))
  rw [hfrac_rhs, hnum_eq]
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

end DiagQuadMinEig

end Real

/-! ### 5. Hilbert-Space $2 \times 2$ Block Coercivity and Regular-Graph Specializations -/

namespace SimpleGraph

namespace IsGraphOrientation

section BlockCoercivity

variable {V E H : Type*} [Fintype V] [Fintype E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SimpleGraph V} {src tgt : E → V}

/-- Exact Hilbert-space $2 \times 2$ diagonal-block lower bound in an arbitrary real inner product
space `H` (no finite-dimensionality assumption required): whenever
`G.signlessLapSpectralRadius ≤ w`,
$$\lambda_{\min}(a, c, d, w)\Bigl(\sum_{i \in V} \|x_i\|^2 + \sum_{e \in E} \|z_e\|^2\Bigr) \le
a \sum_{i \in V} \|x_i\|^2 + 2 c \sum_{e \in E} \langle (\mathcal{B}_+^\top x)_e, z_e \rangle +
d \sum_{e \in E} \|z_e\|^2.$$ -/
theorem diagQuadMinEig_mul_sum_le [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) {a c d w : ℝ}
    (hw : G.signlessLapSpectralRadius ≤ w) (x : V → H) (z : E → H) :
    Real.diagQuadMinEig a c d w * (∑ i : V, ‖x i‖ ^ 2 + ∑ e : E, ‖z e‖ ^ 2) ≤
      a * ∑ i : V, ‖x i‖ ^ 2 +
        2 * c * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
        d * ∑ e : E, ‖z e‖ ^ 2 := by
  have hw0 : 0 ≤ w := G.signlessLapSpectralRadius_nonneg.trans hw
  set lam : ℝ := Real.diagQuadMinEig a c d w
  set U : ℝ := ∑ i : V, ‖x i‖ ^ 2
  set W : ℝ := ∑ e : E, ‖z e‖ ^ 2
  set T : ℝ := ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2
  set I : ℝ := ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_sub : 0 ≤ a - lam := sub_nonneg.mpr (Real.diagQuadMinEig_le_left hw0)
  have hd_sub : 0 ≤ d - lam := sub_nonneg.mpr (Real.diagQuadMinEig_le_right hw0)
  have hdet : (a - lam) * (d - lam) = c ^ 2 * w := Real.sub_diagQuadMinEig_mul_sub hw0
  have hT_le : T ≤ w * U :=
    (h.sum_signlessBlockIncidenceTranspose_norm_sq_le x).trans
      (mul_le_mul_of_nonneg_right hw hU)
  have hcs_sq :
      (∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ * ‖z e‖) ^ 2 ≤ T * W :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun e ↦ ‖signlessBlockIncidenceTranspose src tgt x e‖) (fun e ↦ ‖z e‖)
  have hI_abs : |I| ≤ ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ * ‖z e‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ ↦ abs_real_inner_le_norm _ _)
  have hI_bound : |I| ≤ Real.sqrt T * Real.sqrt W := by
    have hsum_le :
        ∑ e : E, ‖signlessBlockIncidenceTranspose src tgt x e‖ * ‖z e‖ ≤
          Real.sqrt T * Real.sqrt W := by
      refine (Real.le_sqrt_of_sq_le hcs_sq).trans ?_
      rw [Real.sqrt_mul hT]
    exact hI_abs.trans hsum_le
  have hsqrtT_le : Real.sqrt T ≤ Real.sqrt w * Real.sqrt U := by
    rw [← Real.sqrt_mul hw0]
    exact Real.sqrt_le_sqrt hT_le
  have hI_le_uv : |I| ≤ Real.sqrt w * Real.sqrt U * Real.sqrt W := by
    refine hI_bound.trans ?_
    calc
      Real.sqrt T * Real.sqrt W ≤ (Real.sqrt w * Real.sqrt U) * Real.sqrt W :=
        mul_le_mul_of_nonneg_right hsqrtT_le (Real.sqrt_nonneg _)
      _ = Real.sqrt w * Real.sqrt U * Real.sqrt W := rfl
  have hcross : -(2 * |c| * Real.sqrt w * Real.sqrt U * Real.sqrt W) ≤ 2 * c * I := by
    have habs_mul : |2 * c * I| ≤ 2 * |c| * Real.sqrt w * Real.sqrt U * Real.sqrt W := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc
        2 * |c| * |I| ≤ 2 * |c| * (Real.sqrt w * Real.sqrt U * Real.sqrt W) :=
          mul_le_mul_of_nonneg_left hI_le_uv (by positivity)
        _ = 2 * |c| * Real.sqrt w * Real.sqrt U * Real.sqrt W := by ring
    exact (abs_le.mp habs_mul).1
  have hsqrt_prod : Real.sqrt (a - lam) * Real.sqrt (d - lam) = |c| * Real.sqrt w := by
    rw [← Real.sqrt_mul ha_sub, hdet, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hsq_nonneg :
      0 ≤ (Real.sqrt (a - lam) * Real.sqrt U - Real.sqrt (d - lam) * Real.sqrt W) ^ 2 :=
    sq_nonneg _
  have hexp_sq :
      (Real.sqrt (a - lam) * Real.sqrt U - Real.sqrt (d - lam) * Real.sqrt W) ^ 2 =
        (a - lam) * U - 2 * |c| * Real.sqrt w * Real.sqrt U * Real.sqrt W + (d - lam) * W := by
    have h1 : Real.sqrt (a - lam) ^ 2 = a - lam := Real.sq_sqrt ha_sub
    have h2 : Real.sqrt (d - lam) ^ 2 = d - lam := Real.sq_sqrt hd_sub
    have h3 : Real.sqrt U ^ 2 = U := Real.sq_sqrt hU
    have h4 : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
    calc
      (Real.sqrt (a - lam) * Real.sqrt U - Real.sqrt (d - lam) * Real.sqrt W) ^ 2
          = Real.sqrt (a - lam) ^ 2 * Real.sqrt U ^ 2 -
              2 * (Real.sqrt (a - lam) * Real.sqrt (d - lam)) * Real.sqrt U * Real.sqrt W +
              Real.sqrt (d - lam) ^ 2 * Real.sqrt W ^ 2 := by ring
      _ = (a - lam) * U - 2 * |c| * Real.sqrt w * Real.sqrt U * Real.sqrt W + (d - lam) * W := by
          rw [h1, h2, h3, h4, hsqrt_prod]
          ring
  linarith

/-- Specialization of `diagQuadMinEig_mul_sum_le` with `w = G.signlessLapSpectralRadius`. -/
theorem diagQuadMinEig_signlessLapSpectralRadius_mul_sum_le [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) (a c d : ℝ) (x : V → H) (z : E → H) :
    Real.diagQuadMinEig a c d G.signlessLapSpectralRadius *
        (∑ i : V, ‖x i‖ ^ 2 + ∑ e : E, ‖z e‖ ^ 2) ≤
      a * ∑ i : V, ‖x i‖ ^ 2 +
        2 * c * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
        d * ∑ e : E, ‖z e‖ ^ 2 :=
  h.diagQuadMinEig_mul_sum_le le_rfl x z

/-- Regular-graph specialization of `diagQuadMinEig_mul_sum_le`: for a `D`-regular graph on a
nonempty finite vertex set, `q(G) = 2 * D`. -/
theorem diagQuadMinEig_mul_sum_le_of_isRegularOfDegree [Nonempty V] [DecidableRel G.Adj]
    (h : IsGraphOrientation G src tgt) {D : ℕ} (hd : G.IsRegularOfDegree D)
    (a c d : ℝ) (x : V → H) (z : E → H) :
    Real.diagQuadMinEig a c d (2 * (D : ℝ)) * (∑ i : V, ‖x i‖ ^ 2 + ∑ e : E, ‖z e‖ ^ 2) ≤
      a * ∑ i : V, ‖x i‖ ^ 2 +
        2 * c * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
        d * ∑ e : E, ‖z e‖ ^ 2 :=
  h.diagQuadMinEig_mul_sum_le hd.signlessLapSpectralRadius_eq.le x z

/-- Exact $2 \times 2$ coercivity lower bound for the vertex-plus-discrepancy quadratic form on a
`D`-regular finite simple graph in an arbitrary real inner product space `H`:
$$\lambda_{\min}(\mu + \lambda_1 + 2\beta_m D, -2\beta_m, 4\beta_m, 2D)
\Bigl(\sum_{i \in V} \|x_i\|^2 + \sum_{e \in E} \|z_e\|^2\Bigr) \le
(\mu + \lambda_1) \sum_{i \in V} \|x_i\|^2 +
2\beta_m \sum_{e \in E} \bigl(\|x_{\mathrm{src}(e)} - z_e\|^2 +
\|x_{\mathrm{tgt}(e)} - z_e\|^2\bigr).$$ -/
theorem diagQuadMinEig_add_norm_sub_edge_sq_of_regular
    [Nonempty V] [DecidableRel G.Adj] (h : IsGraphOrientation G src tgt)
    {D : ℕ} (hd : G.IsRegularOfDegree D) (μ lam βm : ℝ) (x : V → H) (z : E → H) :
    Real.diagQuadMinEig (μ + lam + 2 * βm * (D : ℝ)) (-2 * βm) (4 * βm) (2 * (D : ℝ)) *
        (∑ i : V, ‖x i‖ ^ 2 + ∑ e : E, ‖z e‖ ^ 2) ≤
      (μ + lam) * ∑ i : V, ‖x i‖ ^ 2 +
        2 * βm * ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) := by
  have hdeg : ∑ i : V, (G.degree i : ℝ) * ‖x i‖ ^ 2 = (D : ℝ) * ∑ i : V, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd.degree_eq i]
  have hquad :
      (μ + lam) * ∑ i : V, ‖x i‖ ^ 2 +
          2 * βm * ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) =
        (μ + lam + 2 * βm * (D : ℝ)) * ∑ i : V, ‖x i‖ ^ 2 +
          2 * (-2 * βm) * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
          (4 * βm) * ∑ e : E, ‖z e‖ ^ 2 := by
    have hsub := h.sum_neighborFinset_norm_sub_edge_sq x z
    rw [hdeg] at hsub
    calc
      (μ + lam) * ∑ i : V, ‖x i‖ ^ 2 +
          2 * βm * ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2)
          = (μ + lam) * ∑ i : V, ‖x i‖ ^ 2 +
              βm * (2 * ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2)) := by ring
      _ = (μ + lam) * ∑ i : V, ‖x i‖ ^ 2 +
              βm * (2 * ((D : ℝ) * ∑ i : V, ‖x i‖ ^ 2) -
                4 * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
                4 * ∑ e : E, ‖z e‖ ^ 2) := by rw [hsub]
      _ = (μ + lam + 2 * βm * (D : ℝ)) * ∑ i : V, ‖x i‖ ^ 2 +
              2 * (-2 * βm) * ∑ e : E, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
              (4 * βm) * ∑ e : E, ‖z e‖ ^ 2 := by ring
  rw [hquad]
  exact h.diagQuadMinEig_mul_sum_le_of_isRegularOfDegree hd
    (μ + lam + 2 * βm * (D : ℝ)) (-2 * βm) (4 * βm) x z

/-- Explicit rational coercivity lower bound for a `D`-regular finite simple graph with `2 ≤ D`,
`0 < βm`, and `0 ≤ μ + lam`:
$$\frac{2(\mu + \lambda_1)}{2D + (\mu + \lambda_1)/(2\beta_m)}
\Bigl(\sum_{i \in V} \|x_i\|^2 + \sum_{e \in E} \|z_e\|^2\Bigr) \le
(\mu + \lambda_1) \sum_{i \in V} \|x_i\|^2 +
2\beta_m \sum_{e \in E} \bigl(\|x_{\mathrm{src}(e)} - z_e\|^2 +
\|x_{\mathrm{tgt}(e)} - z_e\|^2\bigr).$$ -/
theorem two_mul_div_add_norm_sub_edge_sq_of_regular
    [Nonempty V] [DecidableRel G.Adj] (h : IsGraphOrientation G src tgt)
    {D : ℕ} (hd : G.IsRegularOfDegree D) (hD : 2 ≤ D)
    {μ lam βm : ℝ} (hβ : 0 < βm) (hs : 0 ≤ μ + lam) (x : V → H) (z : E → H) :
    (2 * (μ + lam) / (2 * (D : ℝ) + (μ + lam) / (2 * βm))) *
        (∑ i : V, ‖x i‖ ^ 2 + ∑ e : E, ‖z e‖ ^ 2) ≤
      (μ + lam) * ∑ i : V, ‖x i‖ ^ 2 +
        2 * βm * ∑ e : E, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) := by
  have hD_R : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.mpr hD
  have hsum_nn : 0 ≤ ∑ i : V, ‖x i‖ ^ 2 + ∑ e : E, ‖z e‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlam := Real.two_mul_div_le_diagQuadMinEig hD_R hβ hs
  exact (mul_le_mul_of_nonneg_right hlam hsum_nn).trans
    (h.diagQuadMinEig_add_norm_sub_edge_sq_of_regular hd μ lam βm x z)

end BlockCoercivity

end IsGraphOrientation

/-! ### 6. Concrete `[Nontrivial]` and Regular-Graph Witnesses -/

section Witnesses

/-- Concrete orientation of the triangle graph `K₃ = (⊤ : SimpleGraph (Fin 3))` indexed by
`Fin 3`. -/
theorem isGraphOrientation_top_fin_three :
    IsGraphOrientation (⊤ : SimpleGraph (Fin 3)) (id : Fin 3 → Fin 3) (fun e : Fin 3 ↦ e + 1) := by
  refine ⟨fun e ↦ ?_, fun e₁ e₂ he ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases e <;> decide
  · fin_cases e₁ <;> fin_cases e₂ <;> simp_all
  · fin_cases u <;> fin_cases v
    · exact absurd huv (by simp)
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd huv (by simp)
    · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd huv (by simp)

/-- Canonical orientation of the cycle graph `cycleGraph (n + 3)` indexed by `Fin (n + 3)` with
`src e = e` and `tgt e = e + 1`. -/
theorem isGraphOrientation_cycleGraph (n : ℕ) :
    IsGraphOrientation (cycleGraph (n + 3)) (id : Fin (n + 3) → Fin (n + 3))
      (fun e : Fin (n + 3) ↦ e + 1) := by
  refine ⟨fun e ↦ ?_, fun e₁ e₂ he ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left e 1)
  · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      change e₁ = e₂ + 1 at h1
      change e₁ + 1 = e₂ at h2
      have h11 : (1 : Fin (n + 3)) + 1 = 0 := by
        have hstep : e₂ + ((1 : Fin (n + 3)) + 1) = e₂ := by
          calc
            e₂ + ((1 : Fin (n + 3)) + 1) = (e₂ + 1) + 1 := (add_assoc e₂ 1 1).symm
            _ = e₁ + 1 := by rw [← h1]
            _ = e₂ := h2
        simpa using hstep
      have hval := congrArg Fin.val h11
      have hlt1 : 1 < n + 3 := by omega
      have hlt2 : 2 < n + 3 := by omega
      simp [Fin.val_add, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  · rw [cycleGraph_adj] at huv
    rcases huv with hsub | hsub
    · exact ⟨v, Or.inr ⟨rfl, by
        calc v + 1 = v + (u - v) := by rw [hsub]
        _ = u := add_sub_cancel v u⟩⟩
    · exact ⟨u, Or.inl ⟨rfl, by
        calc u + 1 = u + (v - u) := by rw [hsub]
        _ = v := add_sub_cancel u v⟩⟩

/-- Concrete `[Nontrivial]` tightness witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`): `x = ![1, 1]`
attains exact equality in `sum_signlessBlockIncidenceTranspose_norm_sq_le` and `y = ![1]` attains
exact equality in `sum_signlessBlockIncidence_norm_sq_le` with `q(K₂) = 2`. -/
theorem signless_spectral_top_fin_two_witness :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 1
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 1 → ℝ := ![1]
    IsGraphOrientation (⊤ : SimpleGraph (Fin 2)) src tgt ∧
      (⊤ : SimpleGraph (Fin 2)).signlessLapSpectralRadius = 2 ∧
      ∑ e : Fin 1, ‖signlessBlockIncidenceTranspose src tgt x e‖ ^ 2 =
        (⊤ : SimpleGraph (Fin 2)).signlessLapSpectralRadius * ∑ i : Fin 2, ‖x i‖ ^ 2 ∧
      ∑ i : Fin 2, ‖signlessBlockIncidence src tgt y i‖ ^ 2 =
        (⊤ : SimpleGraph (Fin 2)).signlessLapSpectralRadius * ∑ e : Fin 1, ‖y e‖ ^ 2 := by
  refine ⟨isGraphOrientation_top_fin_two, signlessLapSpectralRadius_top_fin_two, ?_, ?_⟩
  · rw [signlessLapSpectralRadius_top_fin_two]
    simp [Fin.sum_univ_two, signlessBlockIncidenceTranspose_apply]
    norm_num
  · rw [signlessLapSpectralRadius_top_fin_two]
    simp [Fin.sum_univ_two, signlessBlockIncidence_apply]
    norm_num

/-- Concrete `[Nontrivial]` equality witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`) for
`diagQuadMinEig_mul_sum_le`: with `a = 6`, `c = -2`, `d = 4`, `w = 2 = q(K₂)`, `x = ![1, 1]`, and
`z = (2 : ℝ) • ![1]`, we have `diagQuadMinEig 6 (-2) 4 2 = 2` and exact equality `12 = 12`. -/
theorem diagQuadMinEig_top_fin_two_witness :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 1
    let x : Fin 2 → ℝ := ![1, 1]
    let z : Fin 1 → ℝ := (2 : ℝ) • ![1]
    Real.diagQuadMinEig 6 (-2) 4 (⊤ : SimpleGraph (Fin 2)).signlessLapSpectralRadius = 2 ∧
      Real.diagQuadMinEig 6 (-2) 4 (⊤ : SimpleGraph (Fin 2)).signlessLapSpectralRadius *
          (∑ i : Fin 2, ‖x i‖ ^ 2 + ∑ e : Fin 1, ‖z e‖ ^ 2) =
        6 * ∑ i : Fin 2, ‖x i‖ ^ 2 +
          2 * (-2 : ℝ) * ∑ e : Fin 1, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
          4 * ∑ e : Fin 1, ‖z e‖ ^ 2 := by
  rw [signlessLapSpectralRadius_top_fin_two]
  have hlam : Real.diagQuadMinEig 6 (-2) 4 2 = 2 := by
    rw [Real.diagQuadMinEig_def]
    have hsqrt : Real.sqrt ((4 - 6 : ℝ) ^ 2 + 4 * (-2 : ℝ) ^ 2 * 2) = 6 := by
      rw [show (4 - 6 : ℝ) ^ 2 + 4 * (-2 : ℝ) ^ 2 * 2 = 6 ^ 2 by norm_num, Real.sqrt_sq]
      norm_num
    rw [hsqrt]
    norm_num
  refine ⟨hlam, ?_⟩
  rw [hlam]
  simp [Fin.sum_univ_two, signlessBlockIncidenceTranspose_apply]
  norm_num

/-- Parametric tightness witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`) for arbitrary `a d : ℝ` and
`c ≠ 0`: setting `lam = Real.diagQuadMinEig a c d 2`, `x = ![1, 1]`, and
`z = ((a - lam) / (-c)) • ![1]` attains exact equality in `diagQuadMinEig_mul_sum_le`. -/
theorem diagQuadMinEig_top_fin_two_parametric_witness (a c d : ℝ) (hc : c ≠ 0) :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let tgt : Fin 1 → Fin 2 := fun _ ↦ 1
    let lam : ℝ := Real.diagQuadMinEig a c d (⊤ : SimpleGraph (Fin 2)).signlessLapSpectralRadius
    let x : Fin 2 → ℝ := ![1, 1]
    let z : Fin 1 → ℝ := ((a - lam) / (-c)) • ![1]
    lam * (∑ i : Fin 2, ‖x i‖ ^ 2 + ∑ e : Fin 1, ‖z e‖ ^ 2) =
      a * ∑ i : Fin 2, ‖x i‖ ^ 2 +
        2 * c * ∑ e : Fin 1, ⟪signlessBlockIncidenceTranspose src tgt x e, z e⟫_ℝ +
        d * ∑ e : Fin 1, ‖z e‖ ^ 2 := by
  dsimp only
  rw [signlessLapSpectralRadius_top_fin_two]
  set lam : ℝ := Real.diagQuadMinEig a c d 2
  set t : ℝ := (a - lam) / (-c)
  have hdet : (a - lam) * (d - lam) = c ^ 2 * 2 := Real.sub_diagQuadMinEig_mul_sub (by norm_num)
  have ht_id : (d - lam) * t ^ 2 + 4 * c * t + 2 * (a - lam) = 0 := by
    have hct : c * t = -(a - lam) := by
      dsimp [t]
      field_simp [hc]
    have hdt2 : (d - lam) * t ^ 2 = 2 * (a - lam) := by
      calc
        (d - lam) * t ^ 2 = (d - lam) * ((a - lam) ^ 2 / c ^ 2) := by
          dsimp [t]; ring
        _ = (a - lam) * ((a - lam) * (d - lam)) / c ^ 2 := by ring
        _ = (a - lam) * (c ^ 2 * 2) / c ^ 2 := by rw [hdet]
        _ = 2 * (a - lam) := by field_simp [hc]
    linarith
  simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
    smul_eq_mul, mul_one, Real.norm_eq_abs, sq_abs, signlessBlockIncidenceTranspose_apply,
    RCLike.inner_apply, conj_trivial]
  change lam * ((1 : ℝ) ^ 2 + 1 ^ 2 + t ^ 2) =
    a * ((1 : ℝ) ^ 2 + 1 ^ 2) + 2 * c * (t * (1 + 1)) + d * t ^ 2
  linarith

/-- Concrete `[Nontrivial]` witness on the edgeless graph `⊥ : SimpleGraph (Fin 2)` (oriented by
`Fin 0`): `q(⊥) = 0`, `signlessBlockIncidenceTranspose` vanishes on `x = ![1, 1]` despite strictly
positive vertex energy, and `diagQuadMinEig` reduces to `min a d`. -/
theorem signless_bot_fin_two_witness (a c d : ℝ) :
    let src : Fin 0 → Fin 2 := Fin.elim0
    let tgt : Fin 0 → Fin 2 := Fin.elim0
    let x : Fin 2 → ℝ := ![1, 1]
    IsGraphOrientation (⊥ : SimpleGraph (Fin 2)) src tgt ∧
      (⊥ : SimpleGraph (Fin 2)).signlessLapSpectralRadius = 0 ∧
      0 < ∑ i : Fin 2, ‖x i‖ ^ 2 ∧
      signlessBlockIncidenceTranspose src tgt x = 0 ∧
      Real.diagQuadMinEig a c d (⊥ : SimpleGraph (Fin 2)).signlessLapSpectralRadius = min a d := by
  refine ⟨⟨fun e ↦ e.elim0, fun e₁ ↦ e₁.elim0, fun _ _ h ↦ False.elim h⟩,
    signlessLapSpectralRadius_bot_fin_two, ?_, funext fun e ↦ e.elim0, ?_⟩
  · simp [Fin.sum_univ_two]
  · rw [signlessLapSpectralRadius_bot_fin_two, Real.diagQuadMinEig_zero_right]

/-- Concrete `D = 2` regular-graph witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): with `μ + lam = 6`
and `βm = 1` (`κ = 3`), the coercivity constant equals `2`, satisfies `12 / 7 ≤ 2 ≤ 12 / 5`, and
attains exact equality `30 = 30` at `x = ![1, 1, 1]`, `z = (2 : ℝ) • ![1, 1, 1]`. -/
theorem regular_top_fin_three_sigma_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let src : Fin 3 → Fin 3 := id
    let tgt : Fin 3 → Fin 3 := fun e ↦ e + 1
    let σ : ℝ := Real.diagQuadMinEig (6 + 2 * 1 * (2 : ℝ)) (-2 * 1) (4 * 1) (2 * (2 : ℝ))
    let κ : ℝ := (6 : ℝ) / (2 * 1)
    let x : Fin 3 → ℝ := ![1, 1, 1]
    let z : Fin 3 → ℝ := (2 : ℝ) • ![1, 1, 1]
    G.IsRegularOfDegree 2 ∧
      IsGraphOrientation G src tgt ∧
      G.signlessLapSpectralRadius = 4 ∧
      σ = 2 ∧
      2 * (6 : ℝ) / (2 * 2 + κ) ≤ σ ∧
      σ ≤ 2 * (6 : ℝ) / (2 + κ) ∧
      σ * (∑ i : Fin 3, ‖x i‖ ^ 2 + ∑ e : Fin 3, ‖z e‖ ^ 2) =
        6 * ∑ i : Fin 3, ‖x i‖ ^ 2 +
          2 * 1 * ∑ e : Fin 3, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by
    rw [((⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one v).mpr fun _ h ↦ (top_adj v _).mpr h,
      Fintype.card_fin]
  have hσ : Real.diagQuadMinEig (6 + 2 * 1 * (2 : ℝ)) (-2 * 1) (4 * 1) (2 * (2 : ℝ)) = 2 := by
    rw [Real.diagQuadMinEig_def]
    have hsqrt : Real.sqrt ((4 * 1 - (6 + 2 * 1 * 2) : ℝ) ^ 2 + 4 * (-2 * 1 : ℝ) ^ 2 * (2 * 2)) =
        10 := by
      rw [show (4 * 1 - (6 + 2 * 1 * 2) : ℝ) ^ 2 + 4 * (-2 * 1 : ℝ) ^ 2 * (2 * 2) = 10 ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  refine ⟨hreg, isGraphOrientation_top_fin_three, signlessLapSpectralRadius_top_fin_three,
    hσ, ?_, ?_, ?_⟩
  · rw [hσ]; norm_num
  · rw [hσ]; norm_num
  · rw [hσ]
    simp [Fin.sum_univ_three]
    norm_num

/-- Concrete `D = 2` regular-graph witness on the `4`-cycle `C₄ = cycleGraph 4`: with `μ + lam = 6`
and `βm = 1` (`κ = 3`), the coercivity constant equals `2`, satisfies `12 / 7 ≤ 2 ≤ 12 / 5`, and
attains exact equality `40 = 40` at `x = ![1, 1, 1, 1]`, `z = (2 : ℝ) • ![1, 1, 1, 1]`. -/
theorem regular_cycleGraph_four_sigma_witness :
    let G : SimpleGraph (Fin 4) := cycleGraph 4
    let src : Fin 4 → Fin 4 := id
    let tgt : Fin 4 → Fin 4 := fun e ↦ e + 1
    let σ : ℝ := Real.diagQuadMinEig (6 + 2 * 1 * (2 : ℝ)) (-2 * 1) (4 * 1) (2 * (2 : ℝ))
    let κ : ℝ := (6 : ℝ) / (2 * 1)
    let x : Fin 4 → ℝ := ![1, 1, 1, 1]
    let z : Fin 4 → ℝ := (2 : ℝ) • ![1, 1, 1, 1]
    G.IsRegularOfDegree 2 ∧
      IsGraphOrientation G src tgt ∧
      G.signlessLapSpectralRadius = 4 ∧
      σ = 2 ∧
      2 * (6 : ℝ) / (2 * 2 + κ) ≤ σ ∧
      σ ≤ 2 * (6 : ℝ) / (2 + κ) ∧
      σ * (∑ i : Fin 4, ‖x i‖ ^ 2 + ∑ e : Fin 4, ‖z e‖ ^ 2) =
        6 * ∑ i : Fin 4, ‖x i‖ ^ 2 +
          2 * 1 * ∑ e : Fin 4, (‖x (src e) - z e‖ ^ 2 + ‖x (tgt e) - z e‖ ^ 2) := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  have hσ : Real.diagQuadMinEig (6 + 2 * 1 * (2 : ℝ)) (-2 * 1) (4 * 1) (2 * (2 : ℝ)) = 2 := by
    rw [Real.diagQuadMinEig_def]
    have hsqrt : Real.sqrt ((4 * 1 - (6 + 2 * 1 * 2) : ℝ) ^ 2 + 4 * (-2 * 1 : ℝ) ^ 2 * (2 * 2)) =
        10 := by
      rw [show (4 * 1 - (6 + 2 * 1 * 2) : ℝ) ^ 2 + 4 * (-2 * 1 : ℝ) ^ 2 * (2 * 2) = 10 ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  refine ⟨hreg, isGraphOrientation_cycleGraph 1, ?_, hσ, ?_, ?_, ?_⟩
  · rw [hreg.signlessLapSpectralRadius_eq]; norm_num
  · rw [hσ]; norm_num
  · rw [hσ]; norm_num
  · rw [hσ]
    simp [Fin.sum_univ_four]
    norm_num

end Witnesses

end SimpleGraph
