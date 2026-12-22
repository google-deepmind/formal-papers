module

public import PaperLib.Combinatorics.Grid.EulerComplex

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Acyclic-Complement Exactness and the Planar Cubical Euler Characteristic

This module constructs the zero-extended vertical-prefix `2`-chain potential on finite rectangular
grids `Fin (M + 1) × Fin (N + 1)`, proves degree-one chain and cochain exactness for strictly
interior active cell subsets with four-connected complement, and deduces the planar cubical Euler
characteristic formula together with its `2 × 2` interior square witness and `3 × 3` punctured-ring
counterexample.

## Main declarations

- `Combinatorics.Grid.horizChainExt`, `Combinatorics.Grid.vertChainExt`,
  `Combinatorics.Grid.fullGridPotential`: zero-extended horizontal and vertical `1`-chains and the
  vertical-prefix `2`-chain potential `σ_ext(i, j) = ∑_{r ≤ j} c_H(i, r)` on `Fin M × Fin N`.
- `Combinatorics.Grid.div_chainExt_eq_zero_of_ker_gridBound1`,
  `Combinatorics.Grid.sum_col_horizChainExt_eq_zero`,
  `Combinatorics.Grid.sum_castSucc_sub_succ_fullGridPotential`,
  `Combinatorics.Grid.sum_succ_sub_castSucc_fullGridPotential`: ambient divergence vanishing,
  column-sum vanishing, and horizontal/vertical boundary relations for `fullGridPotential`.
- `Combinatorics.Grid.ker_gridBound1_eq_range_gridBound2`,
  `Combinatorics.Grid.exact_gridBound2_gridBound1`,
  `Combinatorics.Grid.ker_gridCurl_eq_range_gridGrad`,
  `Combinatorics.Grid.exact_gridGrad_gridCurl`: degree-one chain exactness over any ring `R` and
  degree-one cochain exactness (discrete Poincaré lemma) over any linearly ordered field `K` when
  `A` avoids the outer grid border and its complement is four-connected from `(0, 0)`.
- `Combinatorics.Grid.grid_euler_characteristic`,
  `Combinatorics.Grid.intCast_grid_euler_characteristic`: discrete planar cubical Euler formula
  `|A| + |Q_{2×2}(A)| = |E_H(A)| + |E_V(A)| + 1` and its signed integer alternating-sum form.
- `Combinatorics.Grid.interiorSquare2x2`,
  `Combinatorics.Grid.exists_nontrivial_hole_free_grid_config`,
  `Combinatorics.Grid.puncturedRing3x3`, `Combinatorics.Grid.euler_defect_puncturedRing3x3`:
  nontrivial hole-free witness and punctured `3 × 3` ring counterexample demonstrating necessity of
  complement four-connectivity.
-/

@[expose] public section

namespace Combinatorics.Grid

section AcyclicComplementExactness

/-- Extension by zero of the horizontal component of a `1`-chain `c` on `A` to all horizontal grid
edges `Fin M × Fin (N + 1)`. -/
def horizChainExt {R : Type*} [Zero R] {M N : ℕ} {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (c : gridHorizAdj A ⊕ gridVertAdj A → R) (e : Fin M × Fin (N + 1)) : R :=
  if h : e ∈ gridHorizAdj A then c (Sum.inl ⟨e, h⟩) else 0

/-- Definitional expansion of `Combinatorics.Grid.horizChainExt`. -/
lemma horizChainExt_def {R : Type*} [Zero R] {M N : ℕ} {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (c : gridHorizAdj A ⊕ gridVertAdj A → R) (e : Fin M × Fin (N + 1)) :
    horizChainExt c e = if h : e ∈ gridHorizAdj A then c (Sum.inl ⟨e, h⟩) else 0 := rfl

/-- On `e ∈ E_H(A)`, `Combinatorics.Grid.horizChainExt` agrees with `c (Sum.inl ⟨e, he⟩)`. -/
@[simp, grind =] lemma horizChainExt_of_mem {R : Type*} [Zero R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (c : gridHorizAdj A ⊕ gridVertAdj A → R)
    {e : Fin M × Fin (N + 1)} (he : e ∈ gridHorizAdj A) :
    horizChainExt c e = c (Sum.inl ⟨e, he⟩) := by simp [horizChainExt_def, he]

/-- Outside `E_H(A)`, `Combinatorics.Grid.horizChainExt` vanishes. -/
@[simp, grind =] lemma horizChainExt_of_notMem {R : Type*} [Zero R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (c : gridHorizAdj A ⊕ gridVertAdj A → R)
    {e : Fin M × Fin (N + 1)} (he : e ∉ gridHorizAdj A) :
    horizChainExt c e = 0 := by simp [horizChainExt_def, he]

/-- Zero `1`-chain has identically zero `Combinatorics.Grid.horizChainExt`. -/
@[simp] lemma horizChainExt_zero {R : Type*} [Zero R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (e : Fin M × Fin (N + 1)) :
    horizChainExt (0 : gridHorizAdj A ⊕ gridVertAdj A → R) e = 0 := by simp [horizChainExt_def]

/-- Extension by zero of the vertical component of a `1`-chain `c` on `A` to all vertical grid
edges `Fin (M + 1) × Fin N`. -/
def vertChainExt {R : Type*} [Zero R] {M N : ℕ} {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (c : gridHorizAdj A ⊕ gridVertAdj A → R) (e : Fin (M + 1) × Fin N) : R :=
  if h : e ∈ gridVertAdj A then c (Sum.inr ⟨e, h⟩) else 0

/-- Definitional expansion of `Combinatorics.Grid.vertChainExt`. -/
lemma vertChainExt_def {R : Type*} [Zero R] {M N : ℕ} {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (c : gridHorizAdj A ⊕ gridVertAdj A → R) (e : Fin (M + 1) × Fin N) :
    vertChainExt c e = if h : e ∈ gridVertAdj A then c (Sum.inr ⟨e, h⟩) else 0 := rfl

/-- On `e ∈ E_V(A)`, `Combinatorics.Grid.vertChainExt` agrees with `c (Sum.inr ⟨e, he⟩)`. -/
@[simp, grind =] lemma vertChainExt_of_mem {R : Type*} [Zero R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (c : gridHorizAdj A ⊕ gridVertAdj A → R)
    {e : Fin (M + 1) × Fin N} (he : e ∈ gridVertAdj A) :
    vertChainExt c e = c (Sum.inr ⟨e, he⟩) := by simp [vertChainExt_def, he]

/-- Outside `E_V(A)`, `Combinatorics.Grid.vertChainExt` vanishes. -/
@[simp, grind =] lemma vertChainExt_of_notMem {R : Type*} [Zero R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (c : gridHorizAdj A ⊕ gridVertAdj A → R)
    {e : Fin (M + 1) × Fin N} (he : e ∉ gridVertAdj A) :
    vertChainExt c e = 0 := by simp [vertChainExt_def, he]

/-- Zero `1`-chain has identically zero `Combinatorics.Grid.vertChainExt`. -/
@[simp] lemma vertChainExt_zero {R : Type*} [Zero R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (e : Fin (M + 1) × Fin N) :
    vertChainExt (0 : gridHorizAdj A ⊕ gridVertAdj A → R) e = 0 := by simp [vertChainExt_def]

/-- Any `1`-cycle `c ∈ ker ∂₁` over a ring `R` extends by zero to a divergence-free `1`-chain on
the ambient grid `Fin (M + 1) × Fin (N + 1)`. -/
lemma div_chainExt_eq_zero_of_ker_gridBound1 {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {c : gridHorizAdj A ⊕ gridVertAdj A → R}
    (hc : gridBound1 R A c = 0) (p : Fin (M + 1) × Fin (N + 1)) :
    (∑ a : Fin M, ((if a.succ = p.1 then horizChainExt c (a, p.2) else 0) -
      (if a.castSucc = p.1 then horizChainExt c (a, p.2) else 0))) +
    (∑ b : Fin N, ((if b.succ = p.2 then vertChainExt c (p.1, b) else 0) -
      (if b.castSucc = p.2 then vertChainExt c (p.1, b) else 0))) = 0 := by
  by_cases hp : p ∈ A
  · have h0 := congrFun hc ⟨p, hp⟩
    rw [gridBound1_apply, Pi.zero_apply] at h0
    let gH : Fin M × Fin (N + 1) → R := fun e ↦
      (if (e.1.succ, e.2) = (p.1, p.2) then horizChainExt c e else 0) -
        (if (e.1.castSucc, e.2) = (p.1, p.2) then horizChainExt c e else 0)
    have hH : ∑ e : gridHorizAdj A,
        ((if (e.val.1.succ, e.val.2) = p then c (Sum.inl e) else 0) -
         (if (e.val.1.castSucc, e.val.2) = p then c (Sum.inl e) else 0)) =
        ∑ a : Fin M, ((if a.succ = p.1 then horizChainExt c (a, p.2) else 0) -
          (if a.castSucc = p.1 then horizChainExt c (a, p.2) else 0)) := by
      have hcongr : ∑ e : gridHorizAdj A,
          ((if (e.val.1.succ, e.val.2) = p then c (Sum.inl e) else 0) -
           (if (e.val.1.castSucc, e.val.2) = p then c (Sum.inl e) else 0)) =
          ∑ e : gridHorizAdj A, gH e.val :=
        Finset.sum_congr rfl fun e _ ↦ by dsimp [gH]; rw [Prod.mk.eta, horizChainExt_of_mem c
            e.property]
      rw [hcongr, sum_subtype_finset_eq_univ (gridHorizAdj A) gH fun e he ↦ by
        simp [gH, horizChainExt_of_notMem c he]]
      dsimp [gH]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single p.2]
      · simp only [Prod.ext_iff, and_true]
      · intro b _ hne; exact Finset.sum_eq_zero fun a _ ↦ by simp [Prod.ext_iff, hne]
      · simp
    let gV : Fin (M + 1) × Fin N → R := fun e ↦
      (if (e.1, e.2.succ) = (p.1, p.2) then vertChainExt c e else 0) -
        (if (e.1, e.2.castSucc) = (p.1, p.2) then vertChainExt c e else 0)
    have hV : ∑ e : gridVertAdj A,
        ((if (e.val.1, e.val.2.succ) = p then c (Sum.inr e) else 0) -
         (if (e.val.1, e.val.2.castSucc) = p then c (Sum.inr e) else 0)) =
        ∑ b : Fin N, ((if b.succ = p.2 then vertChainExt c (p.1, b) else 0) -
          (if b.castSucc = p.2 then vertChainExt c (p.1, b) else 0)) := by
      have hcongr : ∑ e : gridVertAdj A,
          ((if (e.val.1, e.val.2.succ) = p then c (Sum.inr e) else 0) -
           (if (e.val.1, e.val.2.castSucc) = p then c (Sum.inr e) else 0)) =
          ∑ e : gridVertAdj A, gV e.val :=
        Finset.sum_congr rfl fun e _ ↦ by dsimp [gV]; rw [Prod.mk.eta, vertChainExt_of_mem c
            e.property]
      rw [hcongr, sum_subtype_finset_eq_univ (gridVertAdj A) gV fun e he ↦ by
        simp [gV, vertChainExt_of_notMem c he]]
      dsimp [gV]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · simp only [Prod.ext_iff, true_and]
      · intro a _ hne; exact Finset.sum_eq_zero fun b _ ↦ by simp [Prod.ext_iff, hne]
      · simp
    rw [← hH, ← hV, h0]
  · have hH0 : ∑ a : Fin M, ((if a.succ = p.1 then horizChainExt c (a, p.2) else 0) -
        (if a.castSucc = p.1 then horizChainExt c (a, p.2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have h1 : (if a.succ = p.1 then horizChainExt c (a, p.2) else 0) = 0 := by
        split_ifs with h1
        · exact horizChainExt_of_notMem c fun hm ↦
            hp ((Prod.ext h1 rfl : (a.succ, p.2) = p) ▸ (mem_gridHorizAdj.mp hm).2)
        · rfl
      have h2 : (if a.castSucc = p.1 then horizChainExt c (a, p.2) else 0) = 0 := by
        split_ifs with h2
        · exact horizChainExt_of_notMem c fun hm ↦
            hp ((Prod.ext h2 rfl : (a.castSucc, p.2) = p) ▸ (mem_gridHorizAdj.mp hm).1)
        · rfl
      rw [h1, h2, sub_zero]
    have hV0 : ∑ b : Fin N, ((if b.succ = p.2 then vertChainExt c (p.1, b) else 0) -
        (if b.castSucc = p.2 then vertChainExt c (p.1, b) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have h1 : (if b.succ = p.2 then vertChainExt c (p.1, b) else 0) = 0 := by
        split_ifs with h1
        · exact vertChainExt_of_notMem c fun hm ↦
            hp ((Prod.ext rfl h1 : (p.1, b.succ) = p) ▸ (mem_gridVertAdj.mp hm).2)
        · rfl
      have h2 : (if b.castSucc = p.2 then vertChainExt c (p.1, b) else 0) = 0 := by
        split_ifs with h2
        · exact vertChainExt_of_notMem c fun hm ↦
            hp ((Prod.ext rfl h2 : (p.1, b.castSucc) = p) ▸ (mem_gridVertAdj.mp hm).1)
        · rfl
      rw [h1, h2, sub_zero]
    rw [hH0, hV0, add_zero]

/-- For `c ∈ ker ∂₁` over a ring `R` and `i ∈ Fin M`, the column sum `∑ r, c_H(i, r)` vanishes. -/
lemma sum_col_horizChainExt_eq_zero {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {c : gridHorizAdj A ⊕ gridVertAdj A → R}
    (hc : gridBound1 R A c = 0) (i : Fin M) :
    ∑ r : Fin (N + 1), horizChainExt c (i, r) = 0 := by
  have hrect : ∑ k ∈ Finset.univ.filter (· ≤ i.castSucc), ∑ r : Fin (N + 1),
      ((∑ a : Fin M, ((if a.succ = k then horizChainExt c (a, r) else 0) -
        (if a.castSucc = k then horizChainExt c (a, r) else 0))) +
       (∑ b : Fin N, ((if b.succ = r then vertChainExt c (k, b) else 0) -
        (if b.castSucc = r then vertChainExt c (k, b) else 0)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun r _ ↦ div_chainExt_eq_zero_of_ker_gridBound1 hc (k, r)
  simp_rw [Finset.sum_add_distrib] at hrect
  have hV_zero : ∀ k : Fin (M + 1), ∑ r : Fin (N + 1),
      ∑ b : Fin N, ((if b.succ = r then vertChainExt c (k, b) else 0) -
        (if b.castSucc = r then vertChainExt c (k, b) else 0)) = 0 := by
    intro k
    have huniv : (Finset.univ : Finset (Fin (N + 1))) =
        Finset.univ.filter (· ≤ Fin.last N) := by ext r; simp [Fin.le_last]
    rw [huniv, sum_le_fin_succ_sub_castSucc, sum_ite_castSucc_last, neg_zero]
  simp_rw [hV_zero, Finset.sum_const_zero, add_zero] at hrect
  rw [Finset.sum_comm] at hrect
  have hH_tel : ∀ r : Fin (N + 1), ∑ k ∈ Finset.univ.filter (· ≤ i.castSucc),
      ∑ a : Fin M, ((if a.succ = k then horizChainExt c (a, r) else 0) -
        (if a.castSucc = k then horizChainExt c (a, r) else 0)) = -horizChainExt c (i, r) :=
    fun _ ↦ by rw [sum_le_fin_succ_sub_castSucc, sum_ite_castSucc_eq]
  simp_rw [hH_tel, Finset.sum_neg_distrib, neg_eq_zero] at hrect
  exact hrect

/-- Ambient `2`-chain potential `σ_ext(i, j) = ∑_{r ≤ j} c_H(i, r)` on all grid squares
`Fin M × Fin N`. -/
def fullGridPotential {R : Type*} [AddCommMonoid R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (c : gridHorizAdj A ⊕ gridVertAdj A → R)
    (q : Fin M × Fin N) : R :=
  ∑ r ∈ Finset.univ.filter (· ≤ q.2.castSucc), horizChainExt c (q.1, r)

/-- Definitional expansion of `Combinatorics.Grid.fullGridPotential`. -/
lemma fullGridPotential_def {R : Type*} [AddCommMonoid R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (c : gridHorizAdj A ⊕ gridVertAdj A → R)
    (q : Fin M × Fin N) :
    fullGridPotential c q =
      ∑ r ∈ Finset.univ.filter (· ≤ q.2.castSucc), horizChainExt c (q.1, r) := rfl

/-- Zero `1`-chain has identically zero `Combinatorics.Grid.fullGridPotential`. -/
@[simp] lemma fullGridPotential_zero {R : Type*} [AddCommMonoid R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (q : Fin M × Fin N) :
    fullGridPotential (0 : gridHorizAdj A ⊕ gridVertAdj A → R) q = 0 := by
  simp [fullGridPotential_def]

/-- Along the bottom square row `(i, 0)`, `Combinatorics.Grid.fullGridPotential` equals
`Combinatorics.Grid.horizChainExt` at `(i, 0)`. -/
lemma fullGridPotential_zero_right {R : Type*} [AddCommMonoid R] {M N : ℕ} (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))} (c : gridHorizAdj A ⊕ gridVertAdj A → R)
    (i : Fin M) :
    fullGridPotential c (i, ⟨0, hN⟩) = horizChainExt c (i, 0) := by
  have h0eq : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
  have hfilt : Finset.univ.filter (· ≤ (0 : Fin (N + 1))) = {0} := by ext r; simp
  rw [fullGridPotential_def, h0eq, hfilt, Finset.sum_singleton]

/-- Horizontal boundary relation for `Combinatorics.Grid.fullGridPotential` over any ring `R`. -/
lemma sum_castSucc_sub_succ_fullGridPotential {R : Type*} [Ring R] {M N : ℕ} (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {c : gridHorizAdj A ⊕ gridVertAdj A → R}
    (hc : gridBound1 R A c = 0) (e : Fin M × Fin (N + 1)) :
    ∑ b : Fin N, ((if b.castSucc = e.2 then fullGridPotential c (e.1, b) else 0) -
      (if b.succ = e.2 then fullGridPotential c (e.1, b) else 0)) = horizChainExt c e :=
  sum_prefix_castSucc_sub_succ hN (fun r ↦ horizChainExt c (e.1, r))
    (sum_col_horizChainExt_eq_zero hc e.1) e.2

/-- Vertical boundary relation for `Combinatorics.Grid.fullGridPotential` over any ring `R`. -/
lemma sum_succ_sub_castSucc_fullGridPotential {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {c : gridHorizAdj A ⊕ gridVertAdj A → R}
    (hc : gridBound1 R A c = 0) (e : Fin (M + 1) × Fin N) :
    ∑ a : Fin M, ((if a.succ = e.1 then fullGridPotential c (a, e.2) else 0) -
      (if a.castSucc = e.1 then fullGridPotential c (a, e.2) else 0)) = vertChainExt c e := by
  rcases e with ⟨i, j⟩
  have hsum0 : ∑ r ∈ Finset.univ.filter (· ≤ j.castSucc),
      ((∑ a : Fin M, ((if a.succ = i then horizChainExt c (a, r) else 0) -
        (if a.castSucc = i then horizChainExt c (a, r) else 0))) +
       (∑ b : Fin N, ((if b.succ = r then vertChainExt c (i, b) else 0) -
        (if b.castSucc = r then vertChainExt c (i, b) else 0)))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ div_chainExt_eq_zero_of_ker_gridBound1 hc (i, r)
  rw [Finset.sum_add_distrib, sum_le_fin_succ_sub_castSucc, sum_ite_castSucc_eq,
    Finset.sum_comm] at hsum0
  have ha_eq : ∑ a : Fin M, ∑ r ∈ Finset.univ.filter (· ≤ j.castSucc),
      ((if a.succ = i then horizChainExt c (a, r) else 0) -
        (if a.castSucc = i then horizChainExt c (a, r) else 0)) =
      ∑ a : Fin M, ((if a.succ = i then fullGridPotential c (a, j) else 0) -
        (if a.castSucc = i then fullGridPotential c (a, j) else 0)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_sub_distrib, fullGridPotential_def]; congr 1 <;> split_ifs <;> simp
  rw [ha_eq, ← sub_eq_add_neg] at hsum0
  exact sub_eq_zero.mp hsum0

/-- Across `p ∉ A`, `Combinatorics.Grid.fullGridPotential` agrees on horizontally adjacent incident
squares `(i₁, j)` and `(i₂, j)`. -/
lemma fullGridPotential_eq_of_notMem_fst {R : Type*} [Ring R] {M N : ℕ}
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {c : gridHorizAdj A ⊕ gridVertAdj A → R}
    (hc : gridBound1 R A c = 0) {p : Fin (M + 1) × Fin (N + 1)} (hp : p ∉ A)
    {i₁ i₂ : Fin M} {j : Fin N} (h₁ : IsIncidentGridSquare p (i₁, j))
    (h₂ : IsIncidentGridSquare p (i₂, j)) :
    fullGridPotential c (i₁, j) = fullGridPotential c (i₂, j) := by
  have hnotV : (p.1, j) ∉ gridVertAdj A := fun hm ↦ by
    rcases (isIncidentGridSquare_iff.mp h₁).2 with hy | hy
    · exact hp ((Prod.ext rfl hy.symm : (p.1, j.castSucc) = p) ▸ (mem_gridVertAdj.mp hm).1)
    · exact hp ((Prod.ext rfl hy.symm : (p.1, j.succ) = p) ▸ (mem_gridVertAdj.mp hm).2)
  have hbV := sum_succ_sub_castSucc_fullGridPotential hc (p.1, j)
  rw [vertChainExt_of_notMem c hnotV, Finset.sum_sub_distrib] at hbV
  dsimp only at hbV
  rcases (isIncidentGridSquare_iff.mp h₁).1 with hx₁ | hx₁ <;>
    rcases (isIncidentGridSquare_iff.mp h₂).1 with hx₂ | hx₂ <;> dsimp only at hx₁ hx₂
  · rw [Fin.castSucc_injective M (hx₁.symm.trans hx₂)]
  · have hs1 : (∑ a : Fin M, if a.succ = p.1 then fullGridPotential c (a, j) else 0) =
        fullGridPotential c (i₂, j) := by
      rw [hx₂, sum_ite_succ_eq (fun a ↦ fullGridPotential c (a, j)) i₂]
    have hs2 : (∑ a : Fin M, if a.castSucc = p.1 then fullGridPotential c (a, j) else 0) =
        fullGridPotential c (i₁, j) := by
      rw [hx₁, sum_ite_castSucc_eq (fun a ↦ fullGridPotential c (a, j)) i₁]
    rw [hs1, hs2] at hbV; exact (sub_eq_zero.mp hbV).symm
  · have hs1 : (∑ a : Fin M, if a.succ = p.1 then fullGridPotential c (a, j) else 0) =
        fullGridPotential c (i₁, j) := by
      rw [hx₁, sum_ite_succ_eq (fun a ↦ fullGridPotential c (a, j)) i₁]
    have hs2 : (∑ a : Fin M, if a.castSucc = p.1 then fullGridPotential c (a, j) else 0) =
        fullGridPotential c (i₂, j) := by
      rw [hx₂, sum_ite_castSucc_eq (fun a ↦ fullGridPotential c (a, j)) i₂]
    rw [hs1, hs2] at hbV; exact sub_eq_zero.mp hbV
  · rw [Fin.succ_injective M (hx₁.symm.trans hx₂)]

/-- Across `p ∉ A`, when `0 < N`, `Combinatorics.Grid.fullGridPotential` agrees on vertically
adjacent incident squares `(i, j₁)` and `(i, j₂)`. -/
lemma fullGridPotential_eq_of_notMem_snd {R : Type*} [Ring R] {M N : ℕ} (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {c : gridHorizAdj A ⊕ gridVertAdj A → R}
    (hc : gridBound1 R A c = 0) {p : Fin (M + 1) × Fin (N + 1)} (hp : p ∉ A)
    {i : Fin M} {j₁ j₂ : Fin N} (h₁ : IsIncidentGridSquare p (i, j₁))
    (h₂ : IsIncidentGridSquare p (i, j₂)) :
    fullGridPotential c (i, j₁) = fullGridPotential c (i, j₂) := by
  have hnotH : (i, p.2) ∉ gridHorizAdj A := fun hm ↦ by
    rcases (isIncidentGridSquare_iff.mp h₁).1 with hx | hx
    · exact hp ((Prod.ext hx.symm rfl : (i.castSucc, p.2) = p) ▸ (mem_gridHorizAdj.mp hm).1)
    · exact hp ((Prod.ext hx.symm rfl : (i.succ, p.2) = p) ▸ (mem_gridHorizAdj.mp hm).2)
  have hbH := sum_castSucc_sub_succ_fullGridPotential hN hc (i, p.2)
  rw [horizChainExt_of_notMem c hnotH, Finset.sum_sub_distrib] at hbH
  dsimp only at hbH
  rcases (isIncidentGridSquare_iff.mp h₁).2 with hy₁ | hy₁ <;>
    rcases (isIncidentGridSquare_iff.mp h₂).2 with hy₂ | hy₂ <;> dsimp only at hy₁ hy₂
  · rw [Fin.castSucc_injective N (hy₁.symm.trans hy₂)]
  · have hs1 : (∑ b : Fin N, if b.castSucc = p.2 then fullGridPotential c (i, b) else 0) =
        fullGridPotential c (i, j₁) := by
      rw [hy₁, sum_ite_castSucc_eq (fun b ↦ fullGridPotential c (i, b)) j₁]
    have hs2 : (∑ b : Fin N, if b.succ = p.2 then fullGridPotential c (i, b) else 0) =
        fullGridPotential c (i, j₂) := by
      rw [hy₂, sum_ite_succ_eq (fun b ↦ fullGridPotential c (i, b)) j₂]
    rw [hs1, hs2] at hbH; exact sub_eq_zero.mp hbH
  · have hs1 : (∑ b : Fin N, if b.castSucc = p.2 then fullGridPotential c (i, b) else 0) =
        fullGridPotential c (i, j₂) := by
      rw [hy₂, sum_ite_castSucc_eq (fun b ↦ fullGridPotential c (i, b)) j₂]
    have hs2 : (∑ b : Fin N, if b.succ = p.2 then fullGridPotential c (i, b) else 0) =
        fullGridPotential c (i, j₁) := by
      rw [hy₁, sum_ite_succ_eq (fun b ↦ fullGridPotential c (i, b)) j₁]
    rw [hs1, hs2] at hbH; exact (sub_eq_zero.mp hbH).symm
  · rw [Fin.succ_injective N (hy₁.symm.trans hy₂)]

/-- Any two `2 × 2` squares sharing an inactive corner cell `p ∉ A` have equal
`Combinatorics.Grid.fullGridPotential` when `0 < N` and `c ∈ ker ∂₁`. -/
lemma fullGridPotential_eq_of_notMem {R : Type*} [Ring R] {M N : ℕ} (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))} {c : gridHorizAdj A ⊕ gridVertAdj A → R}
    (hc : gridBound1 R A c = 0) {p : Fin (M + 1) × Fin (N + 1)} (hp : p ∉ A)
    {q₁ q₂ : Fin M × Fin N} (h₁ : IsIncidentGridSquare p q₁) (h₂ : IsIncidentGridSquare p q₂) :
    fullGridPotential c q₁ = fullGridPotential c q₂ := by
  rcases q₁ with ⟨i₁, j₁⟩; rcases q₂ with ⟨i₂, j₂⟩
  have hmid : IsIncidentGridSquare p (i₂, j₁) :=
    isIncidentGridSquare_iff.mpr ⟨(isIncidentGridSquare_iff.mp h₂).1,
      (isIncidentGridSquare_iff.mp h₁).2⟩
  exact (fullGridPotential_eq_of_notMem_fst hc hp h₁ hmid).trans
    (fullGridPotential_eq_of_notMem_snd hN hc hp hmid h₂)

/-- When `0 < M`, `0 < N`, `A` avoids the outer grid border, and `Aᶜ` is four-connected from
`(0, 0)`, `Combinatorics.Grid.fullGridPotential` vanishes outside `Combinatorics.Grid.gridSquares`.
-/
lemma fullGridPotential_eq_zero_of_notMem_gridSquares {R : Type*} [Ring R] {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p)
    {c : gridHorizAdj A ⊕ gridVertAdj A → R} (hc : gridBound1 R A c = 0)
    {q : Fin M × Fin N} (hq : q ∉ gridSquares A) :
    fullGridPotential c q = 0 := by
  have h00_notMem : ((0 : Fin (M + 1)), (0 : Fin (N + 1))) ∉ A :=
    fun h00 ↦ (Nat.lt_irrefl 0 (hBorder (0, 0) h00).1).elim
  have hσ00 : fullGridPotential c (⟨0, hM⟩, ⟨0, hN⟩) = 0 := by
    rw [fullGridPotential_zero_right hN c ⟨0, hM⟩]
    exact horizChainExt_of_notMem c fun hm ↦ h00_notMem (mem_gridHorizAdj.mp hm).1
  have hVanishCompl : ∀ {p : Fin (M + 1) × Fin (N + 1)} (hp : p ∉ A) {q' : Fin M × Fin N},
      IsIncidentGridSquare p q' → fullGridPotential c q' = 0 := by
    intro p hp q' hpq'
    have hrel := hConnCompl p hp
    induction hrel generalizing q' with
    | refl =>
      exact (fullGridPotential_eq_of_notMem hN hc h00_notMem hpq'
        (isIncidentGridSquare_iff.mpr ⟨Or.inl (Fin.ext rfl), Or.inl (Fin.ext rfl)⟩)).trans hσ00
    | tail _ hxy ih =>
      obtain ⟨q_mid, hqm_x, hqm_y⟩ := exists_isIncidentGridSquare_of_isGridAdj4 hM hN hxy.2.2
      exact (fullGridPotential_eq_of_notMem hN hc hp hpq' hqm_y).trans (ih hxy.1 hqm_x)
  rw [mem_gridSquares, not_and_or, not_and_or, not_and_or] at hq
  rcases hq with h1 | h2 | h3 | h4
  · exact hVanishCompl h1 (isIncidentGridSquare_iff.mpr ⟨Or.inl rfl, Or.inl rfl⟩)
  · exact hVanishCompl h2 (isIncidentGridSquare_iff.mpr ⟨Or.inr rfl, Or.inl rfl⟩)
  · exact hVanishCompl h3 (isIncidentGridSquare_iff.mpr ⟨Or.inl rfl, Or.inr rfl⟩)
  · exact hVanishCompl h4 (isIncidentGridSquare_iff.mpr ⟨Or.inr rfl, Or.inr rfl⟩)

/-- When `0 < M`, `0 < N`, `A` avoids the outer border, and `Aᶜ` is four-connected from `(0, 0)`,
`ker ∂₁ ≤ range ∂₂` over any ring `R`. -/
lemma ker_gridBound1_le_range_gridBound2 (R : Type*) [Ring R] {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) :
    LinearMap.ker (gridBound1 R A) ≤ LinearMap.range (gridBound2 R A) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc
  refine ⟨fun q ↦ fullGridPotential c q.val, ?_⟩
  ext (e | e)
  · rw [gridBound2_apply_inl]
    let g₁ : Fin M × Fin N → R := fun q ↦
      (if (q.1, q.2.castSucc) = (e.val.1, e.val.2) then fullGridPotential c q else 0) -
        (if (q.1, q.2.succ) = (e.val.1, e.val.2) then fullGridPotential c q else 0)
    have hcongr : ∑ q : gridSquares A,
        ((if (q.val.1, q.val.2.castSucc) = e.val then fullGridPotential c q.val else 0) -
         (if (q.val.1, q.val.2.succ) = e.val then fullGridPotential c q.val else 0)) =
        ∑ q : gridSquares A, g₁ q.val := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hcongr, sum_subtype_finset_eq_univ (gridSquares A) g₁ fun q hq ↦ by
      simp [g₁, fullGridPotential_eq_zero_of_notMem_gridSquares hM hN hBorder hConnCompl hc hq]]
    dsimp [g₁]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single e.val.1]
    · simp only [Prod.ext_iff, true_and]
      rw [sum_castSucc_sub_succ_fullGridPotential hN hc e.val, horizChainExt_of_mem c e.property]
    · intro a _ hne; exact Finset.sum_eq_zero fun b _ ↦ by simp [Prod.ext_iff, hne]
    · simp
  · rw [gridBound2_apply_inr]
    let g₂ : Fin M × Fin N → R := fun q ↦
      (if (q.1.succ, q.2) = (e.val.1, e.val.2) then fullGridPotential c q else 0) -
        (if (q.1.castSucc, q.2) = (e.val.1, e.val.2) then fullGridPotential c q else 0)
    have hcongr : ∑ q : gridSquares A,
        ((if (q.val.1.succ, q.val.2) = e.val then fullGridPotential c q.val else 0) -
         (if (q.val.1.castSucc, q.val.2) = e.val then fullGridPotential c q.val else 0)) =
        ∑ q : gridSquares A, g₂ q.val := Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hcongr, sum_subtype_finset_eq_univ (gridSquares A) g₂ fun q hq ↦ by
      simp [g₂, fullGridPotential_eq_zero_of_notMem_gridSquares hM hN hBorder hConnCompl hc hq]]
    dsimp [g₂]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single e.val.2]
    · simp only [Prod.ext_iff, and_true]
      rw [sum_succ_sub_castSucc_fullGridPotential hc e.val, vertChainExt_of_mem c e.property]
    · intro b _ hne; exact Finset.sum_eq_zero fun a _ ↦ by simp [Prod.ext_iff, hne]
    · simp

/-- Degree-one chain exactness `ker ∂₁ = range ∂₂` over any ring `R` when `A` avoids the outer grid
border and `Aᶜ` is four-connected from `(0, 0)`. -/
theorem ker_gridBound1_eq_range_gridBound2 (R : Type*) [Ring R] {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) :
    LinearMap.ker (gridBound1 R A) = LinearMap.range (gridBound2 R A) :=
  le_antisymm (ker_gridBound1_le_range_gridBound2 R hM hN hBorder hConnCompl)
    (range_gridBound2_le_ker_gridBound1 R A)

/-- Exactness (`Function.Exact`) of the chain pair `Combinatorics.Grid.gridBound2` and
`Combinatorics.Grid.gridBound1` over any ring `R` when `A` avoids the outer grid border and `Aᶜ` is
four-connected from `(0, 0)`. -/
theorem exact_gridBound2_gridBound1 (R : Type*) [Ring R] {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) :
    Function.Exact (gridBound2 R A) (gridBound1 R A) :=
  LinearMap.exact_iff.mpr (ker_gridBound1_eq_range_gridBound2 R hM hN hBorder hConnCompl)

/-- Discrete Poincaré lemma `ker d₁ = range d₀` over any linearly ordered field `K` when `A` avoids
the outer grid border and `Aᶜ` is four-connected from `(0, 0)`. -/
theorem ker_gridCurl_eq_range_gridGrad (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) :
    LinearMap.ker (gridCurl K A) = LinearMap.range (gridGrad K A) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (range_gridGrad_le_ker_gridCurl K A)
  have hadjGrad := finrank_range_add_finrank_ker_of_adjoint (gridGrad K A) (gridBound1 K A)
    fun f c ↦ by simp_rw [mul_comm (gridGrad K A f _), ← gridBound1_adjoint A c f, mul_comm]
  have hadjBound2 := finrank_range_add_finrank_ker_of_adjoint (gridBound2 K A) (gridCurl K A)
    fun σ ω ↦ by simp_rw [mul_comm (gridBound2 K A σ _), ← gridBound2_adjoint A ω σ, mul_comm]
  rw [ker_gridBound1_eq_range_gridBound2 K hM hN hBorder hConnCompl] at hadjGrad
  omega

/-- Exactness (`Function.Exact`) of the cochain pair `Combinatorics.Grid.gridGrad` and
`Combinatorics.Grid.gridCurl` over any linearly ordered field `K` when `A` avoids the outer grid
border and `Aᶜ` is four-connected from `(0, 0)`. -/
theorem exact_gridGrad_gridCurl (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) :
    Function.Exact (gridGrad K A) (gridCurl K A) :=
  LinearMap.exact_iff.mpr (ker_gridCurl_eq_range_gridGrad K hM hN hBorder hConnCompl)

end AcyclicComplementExactness

section GridEulerCharacteristic

/-- Discrete planar cubical Euler characteristic formula: for any finite nonempty four-connected
active cell set `A ⊆ Fin (M + 1) × Fin (N + 1)` (`0 < M`, `0 < N`) strictly inside the outer grid
border whose complement `Aᶜ` is four-connected from `(0, 0)`,
`|A| + |Q_{2×2}(A)| = |E_H(A)| + |E_V(A)| + 1`. -/
theorem grid_euler_characteristic {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))}
    {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) :
    A.card + (gridSquares A).card = (gridHorizAdj A).card + (gridVertAdj A).card + 1 := by
  have hadj1 := finrank_range_add_finrank_ker_of_adjoint (gridBound1 ℚ A) (gridGrad ℚ A)
    (gridBound1_adjoint A)
  rw [finrank_ker_gridGrad ℚ hp₀ hConn, Fintype.card_coe] at hadj1
  have hadj2 := finrank_range_add_finrank_ker_of_adjoint (gridCurl ℚ A) (gridBound2 ℚ A)
    (gridBound2_adjoint A)
  have hsurj : LinearMap.range (gridCurl ℚ A) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_gridCurl ℚ A)
  have hfr_curl : Module.finrank ℚ (LinearMap.range (gridCurl ℚ A)) = (gridSquares A).card := by
    rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe]
  rw [hfr_curl, Fintype.card_coe] at hadj2
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (gridBound2 ℚ A)
  rw [Module.finrank_pi, Fintype.card_coe] at hrn2
  have hexact := ker_gridBound1_eq_range_gridBound2 ℚ hM hN hBorder hConnCompl
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (gridBound1 ℚ A)
  rw [hexact, Module.finrank_pi, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hrn1
  omega

/-- Signed integer alternating-sum form of `Combinatorics.Grid.grid_euler_characteristic`: for any
nonempty four-connected active cell set `A ⊆ Fin (M + 1) × Fin (N + 1)` (`0 < M`, `0 < N`) strictly
inside the outer border with four-connected complement from `(0, 0)`,
`|A| - (|E_H(A)| + |E_V(A)|) + |Q_{2×2}(A)| = 1` in `ℤ`. -/
theorem intCast_grid_euler_characteristic {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {A : Finset (Fin (M + 1) × Fin (N + 1))}
    {p₀ : Fin (M + 1) × Fin (N + 1)} (hp₀ : p₀ ∈ A)
    (hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N)
    (hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p)
    (hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) :
    (A.card : ℤ) - ((gridHorizAdj A).card + (gridVertAdj A).card) + (gridSquares A).card = 1 := by
  have h := grid_euler_characteristic hM hN hp₀ hBorder hConn hConnCompl
  omega

/-- Concrete `2 × 2` interior square `{(1, 1), (2, 1), (1, 2), (2, 2)} ⊆ Fin 4 × Fin 4` strictly
inside the outer border. -/
def interiorSquare2x2 : Finset (Fin 4 × Fin 4) :=
  {(1, 1), (2, 1), (1, 2), (2, 2)}

/-- Definitional expansion of `Combinatorics.Grid.interiorSquare2x2`. -/
lemma interiorSquare2x2_def :
    interiorSquare2x2 = ({(1, 1), (2, 1), (1, 2), (2, 2)} : Finset (Fin 4 × Fin 4)) := rfl

/-- Membership characterization for `Combinatorics.Grid.interiorSquare2x2`. -/
@[simp, grind =] lemma mem_interiorSquare2x2 {p : Fin 4 × Fin 4} :
    p ∈ interiorSquare2x2 ↔ p = (1, 1) ∨ p = (2, 1) ∨ p = (1, 2) ∨ p = (2, 2) := by
  simp [interiorSquare2x2_def]

/-- The basepoint `(1, 1)` belongs to `Combinatorics.Grid.interiorSquare2x2`. -/
lemma one_one_mem_interiorSquare2x2 : ((1 : Fin 4), (1 : Fin 4)) ∈ interiorSquare2x2 := by simp

/-- Every cell of `Combinatorics.Grid.interiorSquare2x2` lies strictly inside the outer border of
`Fin 4 × Fin 4`. -/
lemma interiorSquare2x2_border :
    ∀ p ∈ interiorSquare2x2, 0 < p.1.val ∧ p.1.val < 3 ∧ 0 < p.2.val ∧ p.2.val < 3 := by decide

/-- `Combinatorics.Grid.interiorSquare2x2` is four-connected from `(1, 1)`. -/
lemma interiorSquare2x2_connected :
    ∀ p ∈ interiorSquare2x2,
      Relation.ReflTransGen
        (fun u v ↦ u ∈ interiorSquare2x2 ∧ v ∈ interiorSquare2x2 ∧ IsGridAdj4 u v) (1, 1) p := by
  let rel := fun u v : Fin 4 × Fin 4 ↦
    u ∈ interiorSquare2x2 ∧ v ∈ interiorSquare2x2 ∧ IsGridAdj4 u v
  have h12 : Relation.ReflTransGen rel (1, 1) (2, 1) := Relation.ReflTransGen.single
    ⟨one_one_mem_interiorSquare2x2, by decide, isGridAdj4_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
  have h13 : Relation.ReflTransGen rel (1, 1) (1, 2) := Relation.ReflTransGen.single
    ⟨one_one_mem_interiorSquare2x2, by decide, isGridAdj4_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
  have h14 : Relation.ReflTransGen rel (1, 1) (2, 2) :=
    h12.tail ⟨by decide, by decide, isGridAdj4_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
  rintro ⟨x, y⟩ hp
  fin_cases x <;> fin_cases y
  all_goals dsimp only at hp ⊢
  all_goals first | exact absurd hp (by decide) | exact Relation.ReflTransGen.refl | assumption

/-- The complement of `Combinatorics.Grid.interiorSquare2x2` in `Fin 4 × Fin 4` is four-connected
from `(0, 0)`. -/
lemma interiorSquare2x2_compl_connected :
    ∀ p ∉ interiorSquare2x2,
      Relation.ReflTransGen
        (fun u v ↦ u ∉ interiorSquare2x2 ∧ v ∉ interiorSquare2x2 ∧ IsGridAdj4 u v) (0, 0) p := by
  let rel := fun u v : Fin 4 × Fin 4 ↦
    u ∉ interiorSquare2x2 ∧ v ∉ interiorSquare2x2 ∧ IsGridAdj4 u v
  have hstep : ∀ u v : Fin 4 × Fin 4, u ∉ interiorSquare2x2 → v ∉ interiorSquare2x2 →
      IsGridAdj4 u v → Relation.ReflTransGen rel u v :=
    fun u v hu hv hadj ↦ Relation.ReflTransGen.single ⟨hu, hv, hadj⟩
  have h01 := hstep (0, 0) (1, 0) (by decide) (by decide) (by decide)
  have h02 := h01.trans (hstep (1, 0) (2, 0) (by decide) (by decide) (by decide))
  have h03 := h02.trans (hstep (2, 0) (3, 0) (by decide) (by decide) (by decide))
  have h10 := hstep (0, 0) (0, 1) (by decide) (by decide) (by decide)
  have h20 := h10.trans (hstep (0, 1) (0, 2) (by decide) (by decide) (by decide))
  have h30 := h20.trans (hstep (0, 2) (0, 3) (by decide) (by decide) (by decide))
  have h31 := h30.trans (hstep (0, 3) (1, 3) (by decide) (by decide) (by decide))
  have h32 := h31.trans (hstep (1, 3) (2, 3) (by decide) (by decide) (by decide))
  have h33 := h32.trans (hstep (2, 3) (3, 3) (by decide) (by decide) (by decide))
  have h13c := h03.trans (hstep (3, 0) (3, 1) (by decide) (by decide) (by decide))
  have h23c := h13c.trans (hstep (3, 1) (3, 2) (by decide) (by decide) (by decide))
  rintro ⟨x, y⟩ hp
  fin_cases x <;> fin_cases y
  all_goals dsimp only at hp ⊢
  all_goals first | exact (hp (by decide)).elim | exact Relation.ReflTransGen.refl | assumption

/-- `Combinatorics.Grid.interiorSquare2x2` contains `4` active cells. -/
lemma card_interiorSquare2x2 : interiorSquare2x2.card = 4 := by decide

/-- `Combinatorics.Grid.interiorSquare2x2` contains `1` active `2 × 2` square. -/
lemma card_gridSquares_interiorSquare2x2 : (gridSquares interiorSquare2x2).card = 1 := by decide

/-- `Combinatorics.Grid.interiorSquare2x2` has `2` active horizontal edges. -/
lemma card_gridHorizAdj_interiorSquare2x2 : (gridHorizAdj interiorSquare2x2).card = 2 := by decide

/-- `Combinatorics.Grid.interiorSquare2x2` has `2` active vertical edges. -/
lemma card_gridVertAdj_interiorSquare2x2 : (gridVertAdj interiorSquare2x2).card = 2 := by decide

/-- Joint satisfiability witness for `Combinatorics.Grid.grid_euler_characteristic`:
`Combinatorics.Grid.interiorSquare2x2` is a nontrivial four-connected interior configuration on
`Fin 4 × Fin 4` with nonempty `2 × 2` square set and four-connected complement. -/
theorem exists_nontrivial_hole_free_grid_config :
    ∃ (A : Finset (Fin 4 × Fin 4)) (p₀ : Fin 4 × Fin 4),
      Nontrivial A ∧ p₀ ∈ A ∧
        (∀ p ∈ A, 0 < p.1.val ∧ p.1.val < 3 ∧ 0 < p.2.val ∧ p.2.val < 3) ∧
        (∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p) ∧
        (∀ p ∉ A, Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p) ∧
        (gridSquares A).Nonempty :=
  ⟨interiorSquare2x2, (1, 1),
    ⟨⟨(1, 1), one_one_mem_interiorSquare2x2⟩, ⟨(2, 1), by decide⟩, by decide⟩,
    one_one_mem_interiorSquare2x2, interiorSquare2x2_border, interiorSquare2x2_connected,
    interiorSquare2x2_compl_connected,
    Finset.card_pos.mp (by rw [card_gridSquares_interiorSquare2x2]; decide)⟩

/-- Cochain complex non-degeneracy witness: `Combinatorics.Grid.gridGrad` over `ℤ` on
`Combinatorics.Grid.interiorSquare2x2` is nonzero. -/
lemma exists_gridGrad_ne_zero :
    ∃ f : interiorSquare2x2 → ℤ, gridGrad ℤ interiorSquare2x2 f ≠ 0 := by
  let f : interiorSquare2x2 → ℤ := fun p ↦ if p.val = (1, 1) then 1 else 0
  refine ⟨f, fun h ↦ ?_⟩
  have he : ((1 : Fin 3), (1 : Fin 4)) ∈ gridHorizAdj interiorSquare2x2 := by decide
  have h0 := congrFun h (Sum.inl ⟨(1, 1), he⟩)
  simp [f] at h0

/-- Cochain complex non-degeneracy witness: `Combinatorics.Grid.gridCurl` over `ℤ` on
`Combinatorics.Grid.interiorSquare2x2` is nonzero. -/
lemma exists_gridCurl_ne_zero :
    ∃ ω : gridHorizAdj interiorSquare2x2 ⊕ gridVertAdj interiorSquare2x2 → ℤ,
      gridCurl ℤ interiorSquare2x2 ω ≠ 0 := by
  have hq : ((1 : Fin 3), (1 : Fin 3)) ∈ gridSquares interiorSquare2x2 := by decide
  obtain ⟨ω, hω⟩ := surjective_gridCurl ℤ interiorSquare2x2 (fun _ ↦ (1 : ℤ))
  refine ⟨ω, fun h0 ↦ ?_⟩
  have h1 := congrFun (h0.symm.trans hω) ⟨(1, 1), hq⟩
  simp at h1

/-- Punctured `3 × 3` interior ring `({1, 2, 3} × {1, 2, 3}) \ {(2, 2)}` inside `Fin 5 × Fin 5`,
having one enclosed hole at `(2, 2)`. -/
def puncturedRing3x3 : Finset (Fin 5 × Fin 5) :=
  (({1, 2, 3} : Finset (Fin 5)) ×ˢ ({1, 2, 3} : Finset (Fin 5))).erase (2, 2)

/-- Definitional expansion of `Combinatorics.Grid.puncturedRing3x3`. -/
lemma puncturedRing3x3_def :
    puncturedRing3x3 =
      (({1, 2, 3} : Finset (Fin 5)) ×ˢ ({1, 2, 3} : Finset (Fin 5))).erase (2, 2) := rfl

/-- Membership characterization for `Combinatorics.Grid.puncturedRing3x3`. -/
@[simp, grind =] lemma mem_puncturedRing3x3 {p : Fin 5 × Fin 5} :
    p ∈ puncturedRing3x3 ↔
      p ≠ (2, 2) ∧ (p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3) ∧ (p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3) := by
  simp [puncturedRing3x3_def]

/-- The basepoint `(1, 1)` belongs to `Combinatorics.Grid.puncturedRing3x3`. -/
lemma one_one_mem_puncturedRing3x3 : ((1 : Fin 5), (1 : Fin 5)) ∈ puncturedRing3x3 := by simp

/-- Every cell of `Combinatorics.Grid.puncturedRing3x3` lies strictly inside the outer border of
`Fin 5 × Fin 5`. -/
lemma puncturedRing3x3_border :
    ∀ p ∈ puncturedRing3x3, 0 < p.1.val ∧ p.1.val < 4 ∧ 0 < p.2.val ∧ p.2.val < 4 := by decide

/-- `Combinatorics.Grid.puncturedRing3x3` is four-connected from `(1, 1)`. -/
lemma puncturedRing3x3_connected :
    ∀ p ∈ puncturedRing3x3,
      Relation.ReflTransGen
        (fun u v ↦ u ∈ puncturedRing3x3 ∧ v ∈ puncturedRing3x3 ∧ IsGridAdj4 u v) (1, 1) p := by
  let rel := fun u v : Fin 5 × Fin 5 ↦
    u ∈ puncturedRing3x3 ∧ v ∈ puncturedRing3x3 ∧ IsGridAdj4 u v
  have hstep : ∀ u v : Fin 5 × Fin 5, u ∈ puncturedRing3x3 → v ∈ puncturedRing3x3 →
      IsGridAdj4 u v → Relation.ReflTransGen rel u v :=
    fun u v hu hv hadj ↦ Relation.ReflTransGen.single ⟨hu, hv, hadj⟩
  have h11 := one_one_mem_puncturedRing3x3
  have h21 := hstep (1, 1) (2, 1) h11 (by decide) (by decide)
  have h31 := h21.trans (hstep (2, 1) (3, 1) (by decide) (by decide) (by decide))
  have h32 := h31.trans (hstep (3, 1) (3, 2) (by decide) (by decide) (by decide))
  have h33 := h32.trans (hstep (3, 2) (3, 3) (by decide) (by decide) (by decide))
  have h12 := hstep (1, 1) (1, 2) h11 (by decide) (by decide)
  have h13 := h12.trans (hstep (1, 2) (1, 3) (by decide) (by decide) (by decide))
  have h23 := h13.trans (hstep (1, 3) (2, 3) (by decide) (by decide) (by decide))
  rintro ⟨x, y⟩ hp
  fin_cases x <;> fin_cases y
  all_goals dsimp only at hp ⊢
  all_goals first | exact absurd hp (by decide) | exact Relation.ReflTransGen.refl | assumption

/-- `Combinatorics.Grid.puncturedRing3x3` contains `8` active cells. -/
lemma card_puncturedRing3x3 : puncturedRing3x3.card = 8 := by decide

/-- `Combinatorics.Grid.puncturedRing3x3` contains `0` active `2 × 2` squares. -/
lemma card_gridSquares_puncturedRing3x3 : (gridSquares puncturedRing3x3).card = 0 := by decide

/-- `Combinatorics.Grid.puncturedRing3x3` has `4` active horizontal edges. -/
lemma card_gridHorizAdj_puncturedRing3x3 : (gridHorizAdj puncturedRing3x3).card = 4 := by decide

/-- `Combinatorics.Grid.puncturedRing3x3` has `4` active vertical edges. -/
lemma card_gridVertAdj_puncturedRing3x3 : (gridVertAdj puncturedRing3x3).card = 4 := by decide

/-- On `Combinatorics.Grid.puncturedRing3x3`, `|A_∘| + |Q_{2×2}(A_∘)| = 8`. -/
lemma card_add_card_gridSquares_puncturedRing3x3 :
    puncturedRing3x3.card + (gridSquares puncturedRing3x3).card = 8 := by
  rw [card_puncturedRing3x3, card_gridSquares_puncturedRing3x3]

/-- On `Combinatorics.Grid.puncturedRing3x3`, `|E_H(A_∘)| + |E_V(A_∘)| + 1 = 9`. -/
lemma card_gridHorizAdj_add_gridVertAdj_succ_puncturedRing3x3 :
    (gridHorizAdj puncturedRing3x3).card + (gridVertAdj puncturedRing3x3).card + 1 = 9 := by
  rw [card_gridHorizAdj_puncturedRing3x3, card_gridVertAdj_puncturedRing3x3]

/-- Sharpness of complement four-connectivity in `Combinatorics.Grid.grid_euler_characteristic`:
`Combinatorics.Grid.puncturedRing3x3` is nonempty, strictly interior to `Fin 5 × Fin 5`, and
four-connected, yet `|A| + |Q_{2×2}(A)| = 8 ≠ 9 = |E_H(A)| + |E_V(A)| + 1` because its complement
has two four-connected components. -/
theorem euler_defect_puncturedRing3x3 :
    puncturedRing3x3.card + (gridSquares puncturedRing3x3).card ≠
      (gridHorizAdj puncturedRing3x3).card + (gridVertAdj puncturedRing3x3).card + 1 := by
  rw [card_add_card_gridSquares_puncturedRing3x3,
    card_gridHorizAdj_add_gridVertAdj_succ_puncturedRing3x3]
  decide

end GridEulerCharacteristic

end Combinatorics.Grid
