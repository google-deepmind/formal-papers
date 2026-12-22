/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Cartesian Box Powers, Discrete Lattice Hypercubes, and Laplacian Algebraic Connectivity

This module develops finite indexed Cartesian box products `SimpleGraph.piBoxProd` and $d$-fold
box powers `SimpleGraph.boxPower`, discrete lattice hypercubes `SimpleGraph.latticeHypercubeSet`
and `SimpleGraph.latticeHypercubeFinset` inside $\mathbb{Z}^d$ together with the canonical graph
isomorphism between the $d$-fold box power of the path graph $P_n$ and the induced subgraph of
`SimpleGraph.intLatticeGraph` on $\{1, \dots, n\}^d$, and the variational theory of combinatorial
graph Laplacian algebraic connectivity (Fiedler value) `SimpleGraph.algebraicConnectivity`
(imported from `TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues`).

## Main declarations

- **Indexed box products and $d$-fold box powers**: `SimpleGraph.piBoxProd`,
  `SimpleGraph.piBoxProd_def`, `SimpleGraph.piBoxProd_adj`,
  `SimpleGraph.instDecidableRelPiBoxProdAdj`, `SimpleGraph.Preconnected.piBoxProd`,
  `SimpleGraph.Connected.piBoxProd`, `SimpleGraph.boxPower`, `SimpleGraph.boxPower_def`,
  `SimpleGraph.boxPower_adj`, `SimpleGraph.instDecidableRelBoxPowerAdj`,
  `SimpleGraph.boxPowerOneIso`, `SimpleGraph.boxPower_connected`.
- **Discrete lattice hypercubes $R^d_n \subseteq \mathbb{Z}^d$**:
  `SimpleGraph.latticeHypercubeSet`, `SimpleGraph.latticeHypercubeFinset`,
  `SimpleGraph.mem_latticeHypercubeSet_iff`, `SimpleGraph.mem_latticeHypercubeFinset`,
  `SimpleGraph.coe_latticeHypercubeFinset`, `SimpleGraph.instDecidablePredMemLatticeHypercubeSet`,
  `SimpleGraph.instFintypeLatticeHypercubeSet`, `SimpleGraph.latticeHypercubeEquiv`,
  `SimpleGraph.card_latticeHypercubeFinset`, `SimpleGraph.card_latticeHypercubeSet`,
  `SimpleGraph.latticeHypercubeSet_mono`, `SimpleGraph.latticeHypercubeFinset_mono`,
  `SimpleGraph.boxPowerPathGraphIsoLatticeHypercube`,
  `SimpleGraph.connected_induce_latticeHypercubeSet`.
- **Combinatorial Laplacian algebraic connectivity**:
  `SimpleGraph.algebraicConnectivity_def`, `SimpleGraph.algebraicConnectivity_eq_sInf_lapMatrix`,
  `SimpleGraph.algebraicConnectivity_of_subsingleton`,
  `SimpleGraph.algebraicConnectivity_mul_sum_sq_le`,
  `SimpleGraph.algebraicConnectivity_mul_sum_sq_le_lapMatrix`,
  `SimpleGraph.exists_unit_eigenvector_algebraicConnectivity`,
  `SimpleGraph.isLeast_algebraicConnectivity`,
  `SimpleGraph.algebraicConnectivity_le_of_eigenvector`,
  `SimpleGraph.algebraicConnectivity_eq_of_orthonormalBasis`,
  `SimpleGraph.Iso.algebraicConnectivity_eq`,
  `SimpleGraph.algebraicConnectivity_bot`, `SimpleGraph.algebraicConnectivity_top_fin_two`,
  `SimpleGraph.algebraicConnectivity_bot_fin_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Finite Cartesian Box Products and $d$-Fold Box Powers -/

section BoxProducts

/-- The indexed Cartesian box product of a family of simple graphs `G : ∀ i, SimpleGraph (V i)`:
two tuples `x, y : ∀ i, V i` are adjacent if and only if they differ in a single coordinate `i`
where `(G i).Adj (x i) (y i)` holds and agree in all other coordinates. -/
def piBoxProd {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (∀ i, V i) where
  Adj x y := ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm.symm _ _ := fun ⟨i, hadj, heq⟩ ↦ ⟨i, hadj.symm, fun j hj ↦ (heq j hj).symm⟩
  loopless.irrefl _ := fun ⟨i, hadj, _⟩ ↦ (G i).loopless.irrefl _ hadj

/-- Definitional unfolding of `SimpleGraph.piBoxProd`. -/
lemma piBoxProd_def {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    piBoxProd G =
      { Adj := fun x y ↦ ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
        symm.symm := fun _ _ ⟨i, hadj, heq⟩ ↦ ⟨i, hadj.symm, fun j hj ↦ (heq j hj).symm⟩
        loopless.irrefl := fun _ ⟨i, hadj, _⟩ ↦ (G i).loopless.irrefl _ hadj } := rfl

@[simp, grind =]
lemma piBoxProd_adj {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} :
    (piBoxProd G).Adj x y ↔ ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j :=
  Iff.rfl

/-- Decidable adjacency relation for `SimpleGraph.piBoxProd` over a finite index type. -/
instance instDecidableRelPiBoxProdAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (piBoxProd G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j))

/-- A finite Cartesian box product of preconnected simple graphs is preconnected. -/
theorem Preconnected.piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Preconnected) :
    (SimpleGraph.piBoxProd G).Preconnected := by
  classical
  have := Fintype.ofFinite ι
  intro x y
  suffices ∀ (s : Finset ι) (x : ∀ i, V i), (∀ j, j ∉ s → x j = y j) →
      (SimpleGraph.piBoxProd G).Reachable x y from
    this Finset.univ x fun _ h ↦ False.elim (h (Finset.mem_univ _))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    have hxy : x = y := funext fun j ↦ hx j (Finset.notMem_empty j)
    exact hxy ▸ Reachable.refl x
  | insert i s hi ih =>
    intro x hx
    let z : ∀ k, V k := Function.update x i (y i)
    have hxz : (SimpleGraph.piBoxProd G).Reachable x z := by
      let f : G i →g SimpleGraph.piBoxProd G :=
        { toFun := Function.update x i
          map_rel' := fun {a b} hab ↦
            ⟨i, by simpa using hab, fun j hj ↦ by simp [hj]⟩ }
      obtain ⟨w⟩ := hG i (x i) (y i)
      have hfx : f (x i) = x := Function.update_eq_self i x
      have hfy : f (y i) = z := rfl
      rw [← hfx, ← hfy]
      exact ⟨w.map f⟩
    have hzy : (SimpleGraph.piBoxProd G).Reachable z y := by
      refine ih z fun j hj ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [z]
      · simpa [z, hji] using hx j (by simp [hji, hj])
    exact hxz.trans hzy

/-- A finite Cartesian box product of connected simple graphs is connected. -/
theorem Connected.piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected) :
    (SimpleGraph.piBoxProd G).Connected := by
  have : Nonempty (∀ i, V i) := ⟨fun i ↦ Classical.choice (hG i).nonempty⟩
  exact ⟨Preconnected.piBoxProd fun i ↦ (hG i).preconnected⟩

/-- The $d$-fold Cartesian box power $G^{\Box d}$ of a simple graph `G`, on vertex set
`Fin d → V`. -/
def boxPower (d : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin d → V) :=
  piBoxProd fun _ : Fin d ↦ G

/-- Definitional unfolding of `SimpleGraph.boxPower`. -/
lemma boxPower_def (d : ℕ) {V : Type*} (G : SimpleGraph V) :
    boxPower d G = piBoxProd fun _ : Fin d ↦ G := rfl

@[simp, grind =]
lemma boxPower_adj {d : ℕ} {V : Type*} {G : SimpleGraph V} {x y : Fin d → V} :
    (boxPower d G).Adj x y ↔
      ∃ i : Fin d, G.Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j :=
  Iff.rfl

/-- Decidable adjacency relation for `SimpleGraph.boxPower`. -/
instance instDecidableRelBoxPowerAdj (d : ℕ) {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    DecidableRel (boxPower d G).Adj :=
  inferInstanceAs (DecidableRel (piBoxProd fun _ : Fin d ↦ G).Adj)

/-- The canonical graph isomorphism $G^{\Box 1} \simeq_g G$ evaluating at the unique coordinate
`0 : Fin 1`. -/
def boxPowerOneIso {V : Type*} (G : SimpleGraph V) : boxPower 1 G ≃g G where
  toFun x := x 0
  invFun v _ := v
  left_inv x := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxPower_adj]
    constructor
    · intro h; exact ⟨0, h, fun j hj ↦ False.elim (hj (Fin.eq_zero j))⟩
    · rintro ⟨i, hi, _⟩; rwa [Fin.eq_zero i] at hi

/-- Definitional unfolding of the underlying map of `SimpleGraph.boxPowerOneIso`. -/
lemma boxPowerOneIso_def {V : Type*} (G : SimpleGraph V) :
    (boxPowerOneIso G : (Fin 1 → V) → V) = fun x ↦ x 0 := rfl

@[simp, grind =]
lemma boxPowerOneIso_apply {V : Type*} (G : SimpleGraph V) (x : Fin 1 → V) :
    boxPowerOneIso G x = x 0 := rfl

@[simp, grind =]
lemma boxPowerOneIso_symm_apply {V : Type*} (G : SimpleGraph V) (v : V) (i : Fin 1) :
    (boxPowerOneIso G).symm v i = v := rfl

/-- Any $d$-fold box power of a connected simple graph is connected. -/
theorem boxPower_connected {d : ℕ} {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    (boxPower d G).Connected :=
  Connected.piBoxProd fun _ ↦ hG

end BoxProducts

/-! ### 2. Discrete Lattice Hypercubes $R^d_n \subseteq \mathbb{Z}^d$ -/

section LatticeHypercube

/-- The discrete lattice hypercube $R^d_n = \{1, \dots, n\}^d \subseteq \mathbb{Z}^d$ as a set of
lattice points `Fin d → ℤ`. -/
def latticeHypercubeSet (d n : ℕ) : Set (Fin d → ℤ) :=
  {x | ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ)}

/-- Definitional unfolding of `SimpleGraph.latticeHypercubeSet`. -/
lemma latticeHypercubeSet_def (d n : ℕ) :
    latticeHypercubeSet d n = {x | ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ)} := rfl

@[simp, grind =]
lemma mem_latticeHypercubeSet_iff {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeHypercubeSet d n ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ) :=
  Iff.rfl

/-- Decidable membership in `SimpleGraph.latticeHypercubeSet`. -/
instance instDecidablePredMemLatticeHypercubeSet (d n : ℕ) :
    DecidablePred (· ∈ latticeHypercubeSet d n) :=
  fun x ↦ inferInstanceAs (Decidable (∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ)))

/-- The discrete lattice hypercube $R^d_n = \{1, \dots, n\}^d \subseteq \mathbb{Z}^d$ as a
`Finset` of lattice points `Fin d → ℤ`. -/
def latticeHypercubeFinset (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (n : ℤ)

/-- Definitional unfolding of `SimpleGraph.latticeHypercubeFinset`. -/
lemma latticeHypercubeFinset_def (d n : ℕ) :
    latticeHypercubeFinset d n =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (n : ℤ) := rfl

@[simp, grind =]
lemma mem_latticeHypercubeFinset {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeHypercubeFinset d n ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [latticeHypercubeFinset_def]

@[simp]
lemma coe_latticeHypercubeFinset (d n : ℕ) :
    (latticeHypercubeFinset d n : Set (Fin d → ℤ)) = latticeHypercubeSet d n := by
  ext x; simp

/-- `Fintype` instance on `SimpleGraph.latticeHypercubeSet` enumerated by
`SimpleGraph.latticeHypercubeFinset`. -/
instance instFintypeLatticeHypercubeSet (d n : ℕ) : Fintype (latticeHypercubeSet d n) :=
  Fintype.ofFinset (latticeHypercubeFinset d n) fun _ ↦ by simp

/-- The coordinate-shift equivalence `(Fin d → Fin n) ≃ latticeHypercubeSet d n` sending
`x ↦ fun i ↦ (x i : ℤ) + 1`. -/
def latticeHypercubeEquiv (d n : ℕ) : (Fin d → Fin n) ≃ latticeHypercubeSet d n where
  toFun x := ⟨fun i ↦ (x i : ℤ) + 1, fun i ↦ ⟨by dsimp; omega, by dsimp; have := (x i).isLt; omega⟩⟩
  invFun y i := ⟨(y.val i - 1).toNat, by have := y.property i; omega⟩
  left_inv x := funext fun i ↦ Fin.ext (by simp)
  right_inv y := Subtype.ext <| funext fun i ↦ by have := y.property i; dsimp; omega

/-- Definitional unfolding of the forward map of `SimpleGraph.latticeHypercubeEquiv`. -/
lemma latticeHypercubeEquiv_def (d n : ℕ) (x : Fin d → Fin n) :
    (latticeHypercubeEquiv d n x : Fin d → ℤ) = fun i ↦ (x i : ℤ) + 1 := rfl

@[simp, grind =]
lemma latticeHypercubeEquiv_apply (d n : ℕ) (x : Fin d → Fin n) (i : Fin d) :
    (latticeHypercubeEquiv d n x : Fin d → ℤ) i = (x i : ℤ) + 1 := rfl

@[simp, grind =]
lemma latticeHypercubeEquiv_symm_apply (d n : ℕ) (y : latticeHypercubeSet d n) (i : Fin d) :
    ((latticeHypercubeEquiv d n).symm y i).val = (y.val i - 1).toNat := rfl

lemma latticeHypercubeEquiv_symm_apply_int (d n : ℕ) (y : latticeHypercubeSet d n) (i : Fin d) :
    (((latticeHypercubeEquiv d n).symm y i : ℕ) : ℤ) = y.val i - 1 := by
  have := y.property i
  rw [latticeHypercubeEquiv_symm_apply]
  omega

@[simp]
lemma card_latticeHypercubeFinset (d n : ℕ) :
    (latticeHypercubeFinset d n).card = n ^ d := by
  rw [latticeHypercubeFinset_def, Fintype.card_piFinset]
  simp [Int.card_Icc]

/-- Cardinality of the discrete lattice hypercube $R^d_n$ as a subtype. -/
lemma card_latticeHypercubeSet (d n : ℕ) :
    Fintype.card (latticeHypercubeSet d n) = n ^ d := by
  rw [← Fintype.card_congr (latticeHypercubeEquiv d n)]
  simp

/-- Monotonicity of `SimpleGraph.latticeHypercubeSet` in the side length $n$. -/
lemma latticeHypercubeSet_mono {d m n : ℕ} (h : m ≤ n) :
    latticeHypercubeSet d m ⊆ latticeHypercubeSet d n :=
  fun _ hx i ↦ ⟨(hx i).1, (hx i).2.trans (Nat.cast_le.mpr h)⟩

/-- Monotonicity of `SimpleGraph.latticeHypercubeFinset` in the side length $n$. -/
lemma latticeHypercubeFinset_mono {d m n : ℕ} (h : m ≤ n) :
    latticeHypercubeFinset d m ⊆ latticeHypercubeFinset d n :=
  fun _ hx ↦ mem_latticeHypercubeFinset.mpr fun i ↦
    ⟨(mem_latticeHypercubeFinset.mp hx i).1,
      (mem_latticeHypercubeFinset.mp hx i).2.trans (Nat.cast_le.mpr h)⟩

/-- Canonical graph isomorphism between the $d$-fold box power $P_n^{\Box d}$ of the path graph
and the subgraph of `SimpleGraph.intLatticeGraph` $d$ induced by the discrete lattice hypercube
$R^d_n = \{1, \dots, n\}^d$. -/
def boxPowerPathGraphIsoLatticeHypercube (d n : ℕ) :
    boxPower d (pathGraph n) ≃g (intLatticeGraph d).induce (latticeHypercubeSet d n) where
  toEquiv := latticeHypercubeEquiv d n
  map_rel_iff' {x y} := by
    simp only [induce_adj, intLatticeGraph_adj_iff_exists_unique_coord, boxPower_adj, pathGraph_adj,
      latticeHypercubeEquiv_apply]
    refine exists_congr fun i ↦ ?_
    constructor
    · rintro ⟨heq, habs⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at habs
      refine ⟨?_, fun j hj ↦ Fin.ext (by have := heq j hj; omega)⟩
      rcases habs with h | h <;> omega
    · rintro ⟨hadj, heq⟩
      refine ⟨fun j hj ↦ by rw [heq j hj], ?_⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      rcases hadj with h | h <;> omega

/-- Definitional unfolding of the forward map of
`SimpleGraph.boxPowerPathGraphIsoLatticeHypercube`. -/
lemma boxPowerPathGraphIsoLatticeHypercube_def (d n : ℕ) (x : Fin d → Fin n) :
    (boxPowerPathGraphIsoLatticeHypercube d n x : Fin d → ℤ) = fun i ↦ (x i : ℤ) + 1 := rfl

@[simp, grind =]
lemma boxPowerPathGraphIsoLatticeHypercube_apply (d n : ℕ) (x : Fin d → Fin n) (i : Fin d) :
    (boxPowerPathGraphIsoLatticeHypercube d n x : Fin d → ℤ) i = (x i : ℤ) + 1 := rfl

@[simp, grind =]
lemma boxPowerPathGraphIsoLatticeHypercube_symm_apply (d n : ℕ) (y : latticeHypercubeSet d n)
    (i : Fin d) :
    ((boxPowerPathGraphIsoLatticeHypercube d n).symm y i).val = (y.val i - 1).toNat := rfl

/-- For every $d \in \mathbb{N}$ and $n \ge 1$, the induced subgraph of
`SimpleGraph.intLatticeGraph` $d$ on the discrete lattice hypercube $R^d_n$ is connected. -/
theorem connected_induce_latticeHypercubeSet (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((intLatticeGraph d).induce (latticeHypercubeSet d n)).Connected := by
  have hpath : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  exact (boxPower_connected (d := d) hpath).map
    (boxPowerPathGraphIsoLatticeHypercube d n).toHom
    (boxPowerPathGraphIsoLatticeHypercube d n).surjective

end LatticeHypercube

/-! ### 3. Combinatorial Graph Laplacian Algebraic Connectivity -/

section AlgebraicConnectivity

private lemma dotProduct_lapMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]
  ring

private lemma rayleigh_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → ℝ) :
    0 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 :=
  mul_nonneg (by norm_num) <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity

private lemma inner_euclideanSpace_eq_dotProduct {V : Type*} [Fintype V]
    (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum_sq {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (WithLp.ofLp x v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ofLp_mulVec_eq_sum_repr {V ι : Type*} [Fintype V] [Fintype ι]
    (A : Matrix V V ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ)
    (hb_eig : ∀ i, A *ᵥ ⇑(b i) = lam i • ⇑(b i)) (v : EuclideanSpace ℝ V) :
    (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v) = ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 := by
  have hv_repr : v = ∑ i : ι, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hAv : WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) =
      ∑ i : ι, (⟪b i, v⟫_ℝ * lam i) • b i := by
    have h1 : A *ᵥ WithLp.ofLp v = ∑ i : ι, ⟪b i, v⟫_ℝ • (A *ᵥ ⇑(b i)) := by
      conv_lhs => rw [hv_repr]
      rw [show WithLp.ofLp (∑ i : ι, ⟪b i, v⟫_ℝ • b i) = ∑ i : ι, ⟪b i, v⟫_ℝ • ⇑(b i) by
        ext x; simp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul]
    apply PiLp.ext
    intro x
    change (A *ᵥ WithLp.ofLp v) x = WithLp.ofLp (∑ i : ι, (⟪b i, v⟫_ℝ * lam i) • b i) x
    rw [h1, WithLp.ofLp_sum]
    simp only [hb_eig, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  calc
    (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)
        = ⟪v, WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)⟫_ℝ := by
          simpa using (inner_euclideanSpace_eq_dotProduct v
            (WithLp.toLp 2 (A *ᵥ WithLp.ofLp v))).symm
    _ = ⟪v, ∑ i : ι, (⟪b i, v⟫_ℝ * lam i) • b i⟫_ℝ := by rw [hAv]
    _ = ∑ i : ι, (⟪b i, v⟫_ℝ * lam i) * ⟪v, b i⟫_ℝ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_right]
    _ = ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm v (b i)]
          ring

/-- Variational Rayleigh lower bound (Laplacian quadratic-form version): for every mean-zero vector
$u : V \to \mathbb{R}$, $a(G) \sum_x u(x)^2 \le u^\top L(G) u$. -/
theorem algebraicConnectivity_mul_sum_sq_le_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    G.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
  by_cases hn : 2 ≤ Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [G.algebraicConnectivity_of_two_le hn, lapEigenvalues_def]
    simpa [dotProduct, sq, star_trivial, dotProduct_one] using
      (posSemidef_lapMatrix ℝ G).eigenvalues₀_mul_dotProduct_self_le_of_mulVec_eq_zero hn
        one_ne_zero (G.lapMatrix_mulVec_one_eq_zero (R := ℝ))
        (by simpa only [star_trivial, dotProduct_one] using hu)
  · rw [G.algebraicConnectivity_of_lt_two (by omega), zero_mul]
    simpa using (posSemidef_lapMatrix ℝ G).dotProduct_mulVec_nonneg u

/-- Variational Rayleigh lower bound (edge-difference form): for every mean-zero vector
$u : V \to \mathbb{R}$, $a(G) \sum_x u(x)^2 \le \frac{1}{2} \sum_{x \sim y} (u(x) - u(y))^2$. -/
theorem algebraicConnectivity_mul_sum_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    G.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
  rw [← dotProduct_lapMatrix_mulVec_eq]
  exact algebraicConnectivity_mul_sum_sq_le_lapMatrix G hu

/-- The variational characterization of `SimpleGraph.algebraicConnectivity` in terms of the
Laplacian quadratic form $u^\top L(G) u$. -/
theorem algebraicConnectivity_eq_sInf_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)} := by
  by_cases hcard : Fintype.card V < 2
  · rw [G.algebraicConnectivity_of_lt_two hcard]
    have hempty : {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu1 hu0 _
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      by_cases hne : Nonempty V
      · obtain ⟨x₀⟩ := hne
        have huniq : Finset.univ = ({x₀} : Finset V) := by
          ext x; simp [Subsingleton.elim x x₀]
        rw [huniq, Finset.sum_singleton] at hu0 hu1
        rw [hu0] at hu1
        norm_num at hu1
      · have : IsEmpty V := not_nonempty_iff.mp hne
        simp at hu1
    rw [hempty, Real.sInf_empty]
  · have h2 : 2 ≤ Fintype.card V := by omega
    obtain ⟨x, hx_ne, hx_sum, hx_le⟩ :=
      (G.isHermitian_lapMatrix ℝ).exists_dotProduct_mulVec_le_eigenvalues₀_mul h2 1
    simp only [star_trivial, dotProduct_one, RCLike.re_to_real] at hx_sum hx_le
    rw [← lapEigenvalues_def, ← G.algebraicConnectivity_of_two_le h2] at hx_le
    have hx_pos : 0 < x ⬝ᵥ x := by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hx_ne
      simpa [dotProduct, sq] using
        Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
    set s : ℝ := x ⬝ᵥ x
    set c : ℝ := (Real.sqrt s)⁻¹
    let u : V → ℝ := fun v ↦ c * x v
    have hc2 : c ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hx_pos.le]
    have hu1 : ∑ v : V, u v ^ 2 = 1 := by
      calc
        ∑ v : V, (c * x v) ^ 2 = c ^ 2 * ∑ v : V, x v ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
        _ = s⁻¹ * s := by simp [hc2, s, dotProduct, sq]
        _ = 1 := inv_mul_cancel₀ hx_pos.ne'
    have hu0 : ∑ v : V, u v = 0 := by
      have hsum : (∑ v : V, u v) = c * ∑ v : V, x v := by simp only [u, Finset.mul_sum]
      rw [hsum, hx_sum, mul_zero]
    have hu_quad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = s⁻¹ * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
      have hu_eq : u = c • x := rfl
      rw [hu_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← sq, hc2]
    have hne_set : {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)}.Nonempty :=
      ⟨u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u), u, hu1, hu0, rfl⟩
    apply le_antisymm
    · refine le_csInf hne_set ?_
      rintro r ⟨v, hv1, hv0, rfl⟩
      have hlow := algebraicConnectivity_mul_sum_sq_le_lapMatrix G hv0
      rwa [hv1, mul_one] at hlow
    · have hbdd : BddBelow {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
          r = u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)} :=
        ⟨0, by
          rintro r ⟨v, _, _, rfl⟩
          rw [dotProduct_lapMatrix_mulVec_eq]
          exact rayleigh_nonneg G v⟩
      refine (csInf_le hbdd ⟨u, hu1, hu0, rfl⟩).trans ?_
      rw [hu_quad, inv_mul_le_iff₀ hx_pos]
      linarith

/-- Variational edge-difference characterization of `SimpleGraph.algebraicConnectivity`. -/
lemma algebraicConnectivity_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0} := by
  rw [algebraicConnectivity_eq_sInf_lapMatrix]
  congr 1
  ext r
  simp [dotProduct_lapMatrix_mulVec_eq]

/-- On any subsingleton vertex set, `SimpleGraph.algebraicConnectivity` equals $0$. -/
theorem algebraicConnectivity_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.algebraicConnectivity = 0 :=
  G.algebraicConnectivity_of_lt_two
    (Nat.lt_succ_of_le (Fintype.card_le_one_iff_subsingleton.mpr inferInstance))

/-- Any nonzero mean-zero eigenvector of `G.lapMatrix ℝ` provides an upper bound on
`SimpleGraph.algebraicConnectivity`. -/
theorem algebraicConnectivity_le_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} {μ : ℝ}
    (hu_ne : u ≠ 0) (hu_sum : ∑ x : V, u x = 0) (heig : G.lapMatrix ℝ *ᵥ u = μ • u) :
    G.algebraicConnectivity ≤ μ := by
  have hsq_pos : 0 < ∑ x : V, u x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  have hle := algebraicConnectivity_mul_sum_sq_le_lapMatrix G hu_sum
  have hdot : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = μ * ∑ x : V, u x ^ 2 := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, sq]
  rw [hdot] at hle
  exact le_of_mul_le_mul_right hle hsq_pos

/-- Exact spectral formula for `SimpleGraph.algebraicConnectivity` given an orthonormal eigenbasis
of `G.lapMatrix ℝ` whose `i₀`-th basis vector is constant and whose remaining eigenvalues achieve
their minimum `μ` at some `i₁ ≠ i₀`. -/
theorem algebraicConnectivity_eq_of_orthonormalBasis {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (lam : ι → ℝ) (i₀ : ι) {c : ℝ} (μ : ℝ)
    (hb_eig : ∀ i, G.lapMatrix ℝ *ᵥ ⇑(b i) = lam i • ⇑(b i))
    (hb_const : ∀ x, b i₀ x = c)
    (hmin : ∀ i, i ≠ i₀ → μ ≤ lam i)
    (hatt : ∃ i₁, i₁ ≠ i₀ ∧ lam i₁ = μ) :
    G.algebraicConnectivity = μ := by
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hzero : b i₀ = 0 := PiLp.ext fun x ↦ by simp [hb_const x, hc0]
    have hnorm := b.orthonormal.1 i₀
    simp [hzero] at hnorm
  have hinner_i₀ : ∀ v : EuclideanSpace ℝ V, ⟪b i₀, v⟫_ℝ = c * ∑ x : V, WithLp.ofLp v x := by
    intro v
    rw [inner_euclideanSpace_eq_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact congrArg (· * WithLp.ofLp v x) (hb_const x)
  obtain ⟨i₁, hi₁_ne, hi₁_lam⟩ := hatt
  have hu₁_sq : ∑ x : V, (⇑(b i₁) x) ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (b i₁), b.orthonormal.1 i₁, one_pow]
  have hu₁_sum : ∑ x : V, ⇑(b i₁) x = 0 := by
    have horth : ⟪b i₀, b i₁⟫_ℝ = 0 := b.orthonormal.2 hi₁_ne.symm
    rw [hinner_i₀] at horth
    exact (mul_eq_zero.mp horth).resolve_left hc_ne
  have hle : G.algebraicConnectivity ≤ μ := by
    have hu₁_ne : (⇑(b i₁) : V → ℝ) ≠ 0 := by
      intro h0
      simp [h0] at hu₁_sq
    exact hi₁_lam ▸ algebraicConnectivity_le_of_eigenvector G hu₁_ne hu₁_sum (hb_eig i₁)
  have hge : μ ≤ G.algebraicConnectivity := by
    rw [algebraicConnectivity_eq_sInf_lapMatrix]
    refine le_csInf ⟨μ, ⇑(b i₁), hu₁_sq, hu₁_sum, ?_⟩ ?_
    · rw [hb_eig i₁, dotProduct_smul, smul_eq_mul, hi₁_lam]
      have hdot : (⇑(b i₁) : V → ℝ) ⬝ᵥ ⇑(b i₁) = 1 := by
        simpa [dotProduct, sq] using hu₁_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      have hv_norm : ∑ i : ι, ⟪b i, v⟫_ℝ ^ 2 = 1 := by
        have hparseval := b.sum_sq_norm_inner_right v
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval, norm_sq_euclideanSpace_eq_sum_sq]
        exact hu1
      have hvi₀ : ⟪b i₀, v⟫_ℝ = 0 := by
        rw [hinner_i₀]
        simp [v, hu0]
      have hquad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 :=
        ofLp_mulVec_eq_sum_repr (G.lapMatrix ℝ) b lam hb_eig v
      rw [hquad]
      calc
        μ = μ * ∑ i : ι, ⟪b i, v⟫_ℝ ^ 2 := by rw [hv_norm, mul_one]
        _ = ∑ i : ι, μ * ⟪b i, v⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : ι, lam i * ⟪b i, v⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i = i₀
          · subst hi; simp [hvi₀]
          · exact mul_le_mul_of_nonneg_right (hmin i hi) (sq_nonneg _)
  exact le_antisymm hle hge

/-- On any nontrivial finite vertex set, `SimpleGraph.algebraicConnectivity` is attained by a
unit mean-zero eigenvector of `G.lapMatrix ℝ`. -/
theorem exists_unit_eigenvector_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      G.lapMatrix ℝ *ᵥ u = G.algebraicConnectivity • u := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ x : V, WithLp.ofLp v x = 0 := by
    intro v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_euclideanSpace_eq_dotProduct, dotProduct]
    simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := by
    apply PiLp.ext
    intro x
    have hrow := congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using hrow
  have hW_inv : ∀ v ∈ W, L v ∈ W := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  set m : ℕ := Module.finrank ℝ W
  have hm_pos : 0 < m := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
    let w₀ : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun x : V ↦ (if x = x₀ then (1 : ℝ) else 0) - if x = x₁ then 1 else 0)
    have hw₀_mem : w₀ ∈ W := by
      rw [hmem_W]
      simp [w₀, Finset.sum_sub_distrib]
    have hw₀_ne : (⟨w₀, hw₀_mem⟩ : W) ≠ 0 := by
      intro h0
      have hx₀ := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0)) x₀
      simp [w₀, hne] at hx₀
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀_mem⟩, 0, hw₀_ne⟩⟩
    exact Module.finrank_pos
  let bW : OrthonormalBasis (Fin m) ℝ W := hLW_symm.eigenvectorBasis rfl
  let lamW : Fin m → ℝ := hLW_symm.eigenvalues rfl
  let kmin : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hmin : ∀ i : Fin m, lamW kmin ≤ lamW i := fun i ↦
    hLW_symm.eigenvalues_antitone rfl (by simp only [kmin, Fin.le_def]; omega)
  let u₀ : V → ℝ := WithLp.ofLp (bW kmin : EuclideanSpace ℝ V)
  have hu₀_sq : ∑ x : V, u₀ x ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (bW kmin : EuclideanSpace ℝ V)]
    change ‖(bW kmin : W)‖ ^ 2 = 1
    rw [bW.orthonormal.1 kmin, one_pow]
  have hu₀_sum : ∑ x : V, u₀ x = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).property
  have hu₀_eig : G.lapMatrix ℝ *ᵥ u₀ = lamW kmin • u₀ := by
    have h1 : LW (bW kmin) = lamW kmin • bW kmin :=
      hLW_symm.apply_eigenvectorBasis rfl kmin
    have h2 : L (bW kmin : EuclideanSpace ℝ V) =
        lamW kmin • (bW kmin : EuclideanSpace ℝ V) := congrArg Subtype.val h1
    have h3 : G.lapMatrix ℝ *ᵥ u₀ =
        WithLp.ofLp (L (bW kmin : EuclideanSpace ℝ V)) := rfl
    rw [h3, h2]
    rfl
  have hle : G.algebraicConnectivity ≤ lamW kmin := by
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      simp [h0] at hu₀_sq
    exact algebraicConnectivity_le_of_eigenvector G hu₀_ne hu₀_sum hu₀_eig
  have hge : lamW kmin ≤ G.algebraicConnectivity := by
    rw [algebraicConnectivity_eq_sInf_lapMatrix]
    refine le_csInf ⟨lamW kmin, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have hdot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      have hv_mem : v ∈ W := (hmem_W v).mpr hu0
      let w : W := ⟨v, hv_mem⟩
      have hw_norm : ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 = 1 := by
        have hparseval := bW.sum_sq_norm_inner_right w
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval]
        change ‖v‖ ^ 2 = 1
        rw [norm_sq_euclideanSpace_eq_sum_sq]
        exact hu1
      have hw_quad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
        have hrepr : w = ∑ i : Fin m, ⟪bW i, w⟫_ℝ • bW i := (bW.sum_repr' w).symm
        have hLWw : LW w = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i := by
          conv_lhs => rw [hrepr]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heig_i : LW (bW i) = lamW i • bW i :=
            hLW_symm.apply_eigenvectorBasis rfl i
          rw [map_smul, heig_i, smul_smul, mul_comm]
        calc
          u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ⟪v, L v⟫_ℝ :=
            (inner_euclideanSpace_eq_dotProduct v (L v)).symm
          _ = ⟪w, LW w⟫_ℝ := rfl
          _ = ⟪w, ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i⟫_ℝ := by rw [hLWw]
          _ = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) * ⟪w, bW i⟫_ℝ := by
                rw [inner_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [inner_smul_right]
          _ = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [real_inner_comm w (bW i)]
                ring
      rw [hw_quad]
      calc
        lamW kmin = lamW kmin * ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 := by rw [hw_norm, mul_one]
        _ = ∑ i : Fin m, lamW kmin * ⟪bW i, w⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  have heq : G.algebraicConnectivity = lamW kmin := le_antisymm hle hge
  exact ⟨u₀, hu₀_sq, hu₀_sum, heq.symm ▸ hu₀_eig⟩

/-- On any nontrivial finite vertex set, `SimpleGraph.algebraicConnectivity` is the least element of
the variational Rayleigh-quotient set. -/
theorem isLeast_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0}
      G.algebraicConnectivity := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
    refine ⟨u, hu1, hu0, ?_⟩
    rw [← dotProduct_lapMatrix_mulVec_eq, heig, dotProduct_smul, smul_eq_mul]
    have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
    rw [hdot, mul_one]
  · rintro r ⟨u, hu1, hu0, rfl⟩
    have hle := algebraicConnectivity_mul_sum_sq_le G hu0
    rwa [hu1, mul_one] at hle

private lemma algebraicConnectivity_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    H.algebraicConnectivity ≤ G.algebraicConnectivity := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have : Subsingleton W := e.symm.toEquiv.subsingleton
    rw [algebraicConnectivity_of_subsingleton, algebraicConnectivity_of_subsingleton]
  · obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity G
    have hG : G.algebraicConnectivity =
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
      rw [← dotProduct_lapMatrix_mulVec_eq, heig, dotProduct_smul, smul_eq_mul]
      have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
      rw [hdot, mul_one]
    have hv1 : ∑ y : W, (u (e.symm y)) ^ 2 = 1 := by
      rw [← hu1]; exact Equiv.sum_comp e.symm.toEquiv (fun x ↦ u x ^ 2)
    have hv0 : ∑ y : W, u (e.symm y) = 0 := by
      rw [← hu0]; exact Equiv.sum_comp e.symm.toEquiv u
    have hH := algebraicConnectivity_mul_sum_sq_le H hv0
    rw [hv1, mul_one] at hH
    rw [hG]
    refine hH.trans_eq (congrArg ((1 / 2 : ℝ) * ·) ?_)
    rw [← Equiv.sum_comp e.symm.toEquiv (fun x₁ ↦ ∑ x₂ : V, if G.Adj x₁ x₂ then
      (u x₁ - u x₂) ^ 2 else 0)]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [← Equiv.sum_comp e.symm.toEquiv (fun x₂ ↦ if G.Adj (e.symm.toEquiv y₁) x₂ then
      (u (e.symm.toEquiv y₁) - u x₂) ^ 2 else 0)]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    simp [e.symm.map_rel_iff]

/-- Graph isomorphisms preserve `SimpleGraph.algebraicConnectivity`. -/
theorem Iso.algebraicConnectivity_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.algebraicConnectivity = H.algebraicConnectivity :=
  le_antisymm (algebraicConnectivity_le_of_iso e.symm) (algebraicConnectivity_le_of_iso e)

/-- The edgeless graph $\bot$ has algebraic connectivity $0$. -/
@[simp]
theorem algebraicConnectivity_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).algebraicConnectivity = 0 := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact algebraicConnectivity_of_subsingleton _
  · obtain ⟨u, hu1, _, heig⟩ :=
      exists_unit_eigenvector_algebraicConnectivity (⊥ : SimpleGraph V)
    rw [lapMatrix_bot, Matrix.zero_mulVec] at heig
    exact (smul_eq_zero.mp heig.symm).resolve_right fun h0 ↦ by simp [h0] at hu1

/-- Concrete `[Nontrivial]` positive witness: the complete graph on `Fin 2` has algebraic
connectivity $2$. -/
theorem algebraicConnectivity_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity = 2 := by
  rw [algebraicConnectivity_def]
  have hset :
      {r : ℝ | ∃ u : Fin 2 → ℝ, (∑ x : Fin 2, u x ^ 2) = 1 ∧ (∑ x : Fin 2, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : Fin 2, ∑ y : Fin 2,
          if (⊤ : SimpleGraph (Fin 2)).Adj x y then (u x - u y) ^ 2 else 0} = {2} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_two, top_adj, ne_eq,
      not_true_eq_false, ↓reduceIte, zero_add, add_zero]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, not_false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨u, hu1, hu0, rfl⟩; nlinarith
    · rintro rfl
      refine ⟨![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹], by simp [inv_pow]; ring, by simp, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith
  rw [hset, csInf_singleton]

/-- Concrete `[Nontrivial]` non-connected witness: the edgeless graph on `Fin 2` has algebraic
connectivity $0$. -/
theorem algebraicConnectivity_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).algebraicConnectivity = 0 :=
  algebraicConnectivity_bot

end AlgebraicConnectivity

end SimpleGraph
