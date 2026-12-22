/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SimpleGraph.DisjointCliques
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group Divisible Designs, Complete Multipartite Graphs, and Bose–Connor Classification

This module develops rectangular all-ones matrices, group-partition block matrices, complete
multipartite and disjoint-clique graphs, group divisible designs (GDDs) via their $\{0, 1\}$
incidence matrices, the Bose–Connor classification into singular, semiregular, and regular
designs, and the exact characteristic polynomials of $B B^\top$ and $B^\top B$.

## Main declarations

- **Rectangular all-ones and group block matrices (`Matrix`)**:
  - `Matrix.rectAllOnes`, `Matrix.rectAllOnes_def`, `Matrix.rectAllOnes_apply`,
    `Matrix.transpose_rectAllOnes`, `Matrix.rectAllOnes_eq_allOnes`,
    `Matrix.isZeroOneMatrix_rectAllOnes`, `Matrix.mul_rectAllOnes`, `Matrix.rectAllOnes_mul`,
    `Matrix.rectAllOnes_mul_rectAllOnes`: rectangular all-ones matrices $J_{X, Y}$.
  - `Matrix.groupBlockMatrix`, `Matrix.groupBlockMatrix_def`, `Matrix.groupBlockMatrix_apply`,
    `Matrix.transpose_groupBlockMatrix`, `Matrix.isSymm_groupBlockMatrix`,
    `Matrix.isZeroOneMatrix_groupBlockMatrix`, `Matrix.groupBlockMatrix_mul_self`,
    `Matrix.groupBlockMatrix_mul_allOnes`, `Matrix.allOnes_mul_groupBlockMatrix`: the group
    block matrix $H_g$ of a point-to-group map $g : X \to \iota$.
  - `Matrix.charpoly_linearComb_one_groupBlockMatrix_allOnes`: exact characteristic polynomial of
    $a I + b H_g + c J$ for any uniform-fiber partition over a field with $m, n \ne 0$.
- **Complete multipartite and disjoint-clique graphs (`SimpleGraph`)**:
  - `SimpleGraph.adjMatrix_completeMultipartite`,
    `SimpleGraph.adjMatrix_completeMultipartite_sq`, `SimpleGraph.adjMatrix_disjointCliques`,
    `SimpleGraph.adjMatrix_disjointCliques_sq` (over canonical `SimpleGraph.completeMultipartite`
    and `SimpleGraph.disjointCliques` from
    `PaperLib.Combinatorics.SimpleGraph.DisjointCliques`).
- **Group divisible designs and Bose–Connor classification (`BlockDesign`)**:
  - `BlockDesign.IsGroupDivisibleDesign`, `BlockDesign.IsGroupDivisibleDesign.card_points`,
    `BlockDesign.IsGroupDivisibleDesign.double_count`,
    `BlockDesign.IsGroupDivisibleDesign.mul_transpose_eq`,
    `BlockDesign.isGroupDivisibleDesign_of_mul_transpose_eq`,
    `BlockDesign.IsGroupDivisibleDesign.param_identity`,
    `BlockDesign.IsGroupDivisibleDesign.param_identity_sub`,
    `BlockDesign.IsGroupDivisibleDesign.param_identity_real`,
    `BlockDesign.IsGroupDivisibleDesign.lam₁_le_r`,
    `BlockDesign.IsGroupDivisibleDesign.mul_lam₂_le_r_mul_k`,
    `BlockDesign.IsGroupDivisibleDesign.bose_connor_trichotomy`.
  - `BlockDesign.IsSingularGDD`, `BlockDesign.IsSemiregularGDD`, `BlockDesign.IsRegularGDD`,
    `BlockDesign.IsSemiregularGDD.sub_eq_mul_sub`,
    `BlockDesign.IsSemiregularGDD.sum_group_col_eq`, `BlockDesign.IsSemiregularGDD.dvd_k`,
    `BlockDesign.IsSemiregularGDD.groupBlockMatrix_mul_eq`.
  - `BlockDesign.IsGroupDivisibleDesign.charpoly_mul_transpose`,
    `BlockDesign.IsSemiregularGDD.le_card_blocks`,
    `BlockDesign.IsSemiregularGDD.charpoly_transpose_mul`.
  - `BlockDesign.kTwoTwoIncidence`, `BlockDesign.isSemiregularGDD_kTwoTwoIncidence`,
    `BlockDesign.exists_isSemiregularGDD`, `BlockDesign.exists_isSingularGDD`,
    `BlockDesign.exists_isRegularGDD`, `BlockDesign.not_isGroupDivisibleDesign_one_fin2Prod`,
    `BlockDesign.exists_not_isGroupDivisibleDesign`: nontrivial positive and negative witnesses.

## References

* Gary Greaves, Jose Yip, *Graphs with three eigenvalues from group divisible designs*,
  arXiv:2610.21724 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### Section 1: Rectangular All-Ones and Group Block Matrices -/

namespace Matrix

section RectAllOnes

/-- The rectangular all-ones matrix $J_{X, Y} \in \mathrm{Mat}_{X \times Y}(R)$ with every entry
equal to $1$. -/
def rectAllOnes (X Y R : Type*) [One R] : Matrix X Y R := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `Matrix.rectAllOnes`. -/
lemma rectAllOnes_def (X Y R : Type*) [One R] : rectAllOnes X Y R = Matrix.of fun _ _ ↦ 1 := rfl

/-- Every entry of `Matrix.rectAllOnes X Y R` equals `1`. -/
@[simp, grind =]
lemma rectAllOnes_apply (X Y R : Type*) [One R] (x : X) (y : Y) : rectAllOnes X Y R x y = 1 := rfl

/-- Transposing `Matrix.rectAllOnes X Y R` swaps row and column index types. -/
@[simp]
lemma transpose_rectAllOnes (X Y R : Type*) [One R] : (rectAllOnes X Y R)ᵀ = rectAllOnes Y X R :=
  rfl

/-- When row and column index types coincide, `Matrix.rectAllOnes` equals
`AssociationScheme.allOnes`. -/
lemma rectAllOnes_eq_allOnes (X R : Type*) [One R] :
    rectAllOnes X X R = AssociationScheme.allOnes X R := rfl

/-- Every rectangular all-ones matrix is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_rectAllOnes (X Y R : Type*) [Zero R] [One R] :
    AssociationScheme.IsZeroOneMatrix (rectAllOnes X Y R) := fun _ _ ↦ Or.inr rfl

/-- Entrywise formula for right multiplication by `Matrix.rectAllOnes`. -/
lemma mul_rectAllOnes_apply {X Y Z R : Type*} [Fintype Y] [Semiring R]
    (M : Matrix X Y R) (x : X) (z : Z) : (M * rectAllOnes Y Z R) x z = ∑ y : Y, M x y := by
  simp [Matrix.mul_apply]

/-- Entrywise formula for left multiplication by `Matrix.rectAllOnes`. -/
lemma rectAllOnes_mul_apply {X Y Z R : Type*} [Fintype X] [Semiring R]
    (M : Matrix X Y R) (z : Z) (y : Y) : (rectAllOnes Z X R * M) z y = ∑ x : X, M x y := by
  simp [Matrix.mul_apply]

/-- If every row of `M` sums to `c`, then `M * J_{Y, Z} = c • J_{X, Z}`. -/
lemma mul_rectAllOnes {X Y Z R : Type*} [Fintype Y] [Semiring R]
    {M : Matrix X Y R} {c : R} (hrow : ∀ x : X, ∑ y : Y, M x y = c) :
    M * rectAllOnes Y Z R = c • rectAllOnes X Z R := by
  ext x z; simp [mul_rectAllOnes_apply, hrow x]

/-- If every column of `M` sums to `c`, then `J_{Z, X} * M = c • J_{Z, Y}`. -/
lemma rectAllOnes_mul {X Y Z R : Type*} [Fintype X] [Semiring R]
    {M : Matrix X Y R} {c : R} (hcol : ∀ y : Y, ∑ x : X, M x y = c) :
    rectAllOnes Z X R * M = c • rectAllOnes Z Y R := by
  ext z y; simp [rectAllOnes_mul_apply, hcol y]

/-- The product of two conformable rectangular all-ones matrices is `|Y| • J_{X, Z}`. -/
lemma rectAllOnes_mul_rectAllOnes (X Y Z R : Type*) [Fintype Y] [Semiring R] :
    rectAllOnes X Y R * rectAllOnes Y Z R = (Fintype.card Y : R) • rectAllOnes X Z R :=
  mul_rectAllOnes fun _ ↦ by simp

end RectAllOnes

section GroupBlockMatrix

/-- The group block matrix $H_g \in \mathrm{Mat}_{X \times X}(R)$ of a partition map
$g : X \to \iota$, with $(x, y)$-entry equal to $1$ if $g(x) = g(y)$ and $0$ otherwise. -/
def groupBlockMatrix {X ι : Type*} (g : X → ι) [DecidableEq ι] (R : Type*)
    [Zero R] [One R] : Matrix X X R := Matrix.of fun x y ↦ if g x = g y then 1 else 0

/-- Definitional unfolding of `Matrix.groupBlockMatrix`. -/
lemma groupBlockMatrix_def {X ι : Type*} (g : X → ι) [DecidableEq ι] (R : Type*)
    [Zero R] [One R] :
    groupBlockMatrix g R = Matrix.of fun x y ↦ if g x = g y then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.groupBlockMatrix`. -/
@[simp, grind =]
lemma groupBlockMatrix_apply {X ι : Type*} (g : X → ι) [DecidableEq ι] (R : Type*)
    [Zero R] [One R] (x y : X) :
    groupBlockMatrix g R x y = if g x = g y then 1 else 0 := rfl

/-- `Matrix.groupBlockMatrix` is invariant under transpose. -/
@[simp]
lemma transpose_groupBlockMatrix {X ι : Type*} (g : X → ι) [DecidableEq ι] (R : Type*)
    [Zero R] [One R] : (groupBlockMatrix g R)ᵀ = groupBlockMatrix g R := by
  ext x y; simp [eq_comm]

/-- `Matrix.groupBlockMatrix` is symmetric. -/
lemma isSymm_groupBlockMatrix {X ι : Type*} (g : X → ι) [DecidableEq ι] (R : Type*)
    [Zero R] [One R] : (groupBlockMatrix g R).IsSymm := transpose_groupBlockMatrix g R

/-- Every `Matrix.groupBlockMatrix` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_groupBlockMatrix {X ι : Type*} (g : X → ι) [DecidableEq ι] (R : Type*)
    [Zero R] [One R] : AssociationScheme.IsZeroOneMatrix (groupBlockMatrix g R) := fun x y ↦ by
  by_cases h : g x = g y <;> simp [h]

/-- Action of `Matrix.groupBlockMatrix` on a vector `v`: the `x`-entry is the sum of `v` over the
group fiber of `x`. -/
lemma groupBlockMatrix_mulVec {X ι R : Type*} [Fintype X] [DecidableEq ι] [Semiring R]
    (g : X → ι) (v : X → R) (x : X) :
    (groupBlockMatrix g R).mulVec v x =
      ∑ y ∈ Finset.univ.filter (fun y : X ↦ g y = g x), v y := by
  simp only [Matrix.mulVec, dotProduct, groupBlockMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : g x = g y <;> simp [h, eq_comm]

/-- If every fiber of `g : X → ι` has cardinality `n`, then `Fintype.card X = Fintype.card ι * n`.
-/
lemma card_eq_mul_of_card_fiber {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {g : X → ι} {n : ℕ} (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n) :
    Fintype.card X = Fintype.card ι * n := by
  calc
    Fintype.card X = ∑ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
        (t := Finset.univ) (fun x _ ↦ Finset.mem_univ (g x)))
    _ = Fintype.card ι * n := by simp [hfib]

/-- If every fiber of `g` has size `n`, then `H_g * H_g = n • H_g`. -/
lemma groupBlockMatrix_mul_self {X ι R : Type*} [Fintype X] [DecidableEq ι] [Semiring R]
    {g : X → ι} {n : ℕ} (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n) :
    groupBlockMatrix g R * groupBlockMatrix g R = (n : R) • groupBlockMatrix g R := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, groupBlockMatrix_apply, smul_eq_mul]
  by_cases hxy : g x = g y
  · have hsum : ∑ z : X, groupBlockMatrix g R x z * groupBlockMatrix g R z y =
        ∑ z : X, if g z = g x then (1 : R) else 0 := Finset.sum_congr rfl fun z _ ↦ by
      by_cases hzx : g z = g x
      · simp [hzx, hxy]
      · simp [hzx, Ne.symm hzx]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfib (g x)]
    simp [hxy]
  · have hsum : ∑ z : X, groupBlockMatrix g R x z * groupBlockMatrix g R z y = 0 :=
      Finset.sum_eq_zero fun z _ ↦ by
        by_cases hxz : g x = g z
        · have hzy : g z ≠ g y := fun h ↦ hxy (hxz.trans h)
          simp [hxz, hzy]
        · simp [hxz]
    rw [hsum]; simp [hxy]

/-- If every fiber of `g` has size `n`, then `H_g * J = n • J`. -/
lemma groupBlockMatrix_mul_allOnes {X ι R : Type*} [Fintype X] [DecidableEq ι] [Semiring R]
    {g : X → ι} {n : ℕ} (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n) :
    groupBlockMatrix g R * AssociationScheme.allOnes X R =
      (n : R) • AssociationScheme.allOnes X R := by
  rw [← rectAllOnes_eq_allOnes]
  refine mul_rectAllOnes fun x ↦ ?_
  have hsum : ∑ y : X, groupBlockMatrix g R x y = ∑ y : X, if g y = g x then (1 : R) else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by
      by_cases h : g y = g x
      · simp [h]
      · simp [h, Ne.symm h]
  rw [hsum, ← Finset.sum_filter]; simp [hfib (g x)]

/-- If every fiber of `g` has size `n`, then `J * H_g = n • J`. -/
lemma allOnes_mul_groupBlockMatrix {X ι R : Type*} [Fintype X] [DecidableEq ι] [Semiring R]
    {g : X → ι} {n : ℕ} (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n) :
    AssociationScheme.allOnes X R * groupBlockMatrix g R =
      (n : R) • AssociationScheme.allOnes X R := by
  rw [← rectAllOnes_eq_allOnes]
  refine rectAllOnes_mul fun y ↦ ?_
  have hsum : ∑ x : X, groupBlockMatrix g R x y = ∑ x : X, if g x = g y then (1 : R) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp
  rw [hsum, ← Finset.sum_filter]; simp [hfib (g y)]

end GroupBlockMatrix

section GroupBlockSpectrum

private lemma sum_fiberwise_univ {X ι R : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] (g : X → ι) (f : X → R) :
    ∑ x : X, f x = ∑ i : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), f x :=
  (Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (g x)) f).symm

private lemma sum_const_on_fiber {X ι R : Type*} [Fintype X] [DecidableEq ι] [Semiring R]
    {g : X → ι} {n : ℕ} (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n)
    (u : ι → R) (i : ι) :
    ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), u (g x) = (n : R) * u i := by
  calc
    ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), u (g x)
        = ∑ _x ∈ Finset.univ.filter (fun x : X ↦ g x = i), u i :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    _ = (n : R) * u i := by simp [hfib i]

private lemma mulVec_smul_one_add_smul_allOnes {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring K] (α β : K) (u : ι → K) (i : ι) :
    (α • (1 : Matrix ι ι K) + β • AssociationScheme.allOnes ι K).mulVec u i =
      α * u i + β * ∑ j : ι, u j := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct]

private lemma charpoly_smul_one_add_smul_allOnes {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {m : ℕ} (hm : Fintype.card ι = m) (hmK : (m : K) ≠ 0) (α β : K) :
    (α • (1 : Matrix ι ι K) + β • AssociationScheme.allOnes ι K).charpoly =
      (Polynomial.X - Polynomial.C (α + (m : K) * β)) *
        (Polynomial.X - Polynomial.C α) ^ (m - 1) := by
  let Q : Matrix ι ι K := α • (1 : Matrix ι ι K) + β • AssociationScheme.allOnes ι K
  let S₀ : Submodule K (ι → K) := Submodule.span K ({fun _ : ι ↦ (1 : K)} : Set (ι → K))
  let S₁ : Submodule K (ι → K) :=
    { carrier := {u : ι → K | ∑ i : ι, u i = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        change ∑ i : ι, (u i + v i) = 0; rw [Finset.sum_add_distrib, hu, hv, add_zero]
      smul_mem' := fun c {u} hu ↦ by
        change ∑ i : ι, c * u i = 0; rw [← Finset.mul_sum, hu, mul_zero] }
  have hS₀_mem : ∀ u : ι → K, u ∈ S₀ ↔ ∃ c : K, u = fun _ ↦ c := fun u ↦ by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, h⟩ ↦ ⟨c, h ▸ by ext; simp⟩, fun ⟨c, h⟩ ↦ ⟨c, by ext; simp [h]⟩⟩
  have hcompl : IsCompl S₀ S₁ := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun u hu₀ hu₁ ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · obtain ⟨c, rfl⟩ := (hS₀_mem u).mp hu₀
      have hsum : ∑ _i : ι, c = 0 := hu₁
      have hmc : (m : K) * c = 0 := by simpa [hm] using hsum
      ext i; exact (mul_eq_zero.mp hmc).resolve_left hmK
    · intro u _
      let avg : K := (m : K)⁻¹ * ∑ i : ι, u i
      rw [show u = (fun _ : ι ↦ avg) + (u - fun _ : ι ↦ avg) by simp]
      refine Submodule.add_mem_sup ((hS₀_mem _).mpr ⟨avg, rfl⟩) ?_
      change ∑ i : ι, (u i - avg) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
      simp [avg, mul_inv_cancel_left₀ hmK]
  have hS₀_act : ∀ u ∈ S₀, Q.mulVecLin u = (α + (m : K) * β) • u := fun u hu ↦ by
    obtain ⟨c, rfl⟩ := (hS₀_mem u).mp hu
    ext i
    simp only [Matrix.mulVecLin_apply, Q, mulVec_smul_one_add_smul_allOnes, Finset.sum_const,
      Finset.card_univ, hm, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    ring
  have hS₁_act : ∀ u ∈ S₁, Q.mulVecLin u = α • u := fun u hu ↦ by
    ext i; have hsum : ∑ j : ι, u j = 0 := hu
    simp only [Matrix.mulVecLin_apply, Q, mulVec_smul_one_add_smul_allOnes, hsum, mul_zero,
      add_zero, Pi.smul_apply, smul_eq_mul]
  have hS₀_inv : ∀ u ∈ S₀, Q.mulVecLin u ∈ S₀ := fun u hu ↦ hS₀_act u hu ▸ S₀.smul_mem _ hu
  have hS₁_inv : ∀ u ∈ S₁, Q.mulVecLin u ∈ S₁ := fun u hu ↦ hS₁_act u hu ▸ S₁.smul_mem _ hu
  have hne : (fun _ : ι ↦ (1 : K)) ≠ 0 := by
    have hpos : 0 < Fintype.card ι := hm ▸ Nat.pos_of_ne_zero fun h ↦ hmK (by simp [h])
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    intro h; exact one_ne_zero (congr_fun h i₀)
  have hdim₀ : Module.finrank K S₀ = 1 := finrank_span_singleton hne
  have hdim₁ : Module.finrank K S₁ = m - 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_pi, hm, hdim₀] at h; omega
  have hres₀ : Q.mulVecLin.restrict hS₀_inv = (α + (m : K) * β) • (1 : Module.End K S₀) := by
    ext ⟨u, hu⟩; exact congr_fun (hS₀_act u hu) _
  have hres₁ : Q.mulVecLin.restrict hS₁_inv = α • (1 : Module.End K S₁) := by
    ext ⟨u, hu⟩; exact congr_fun (hS₁_act u hu) _
  rw [← Matrix.charpoly_mulVecLin Q,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant Q.mulVecLin hcompl hS₀_inv hS₁_inv,
    hres₀, hres₁, LinearMap.charpoly_smul_one, LinearMap.charpoly_smul_one, hdim₀, hdim₁, pow_one]

/-- Exact characteristic polynomial of any linear combination $a I + b H_g + c J$ for a uniform
partition $g : X \to \iota$ into $m$ groups of size $n$ over a field $K$ with $m, n \ne 0$ in $K$.
-/
theorem charpoly_linearComb_one_groupBlockMatrix_allOnes
    {X ι K : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι] [Field K]
    {g : X → ι} {m n : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n)
    (hmK : (m : K) ≠ 0) (hnK : (n : K) ≠ 0) (a b c : K) :
    (a • (1 : Matrix X X K) + b • groupBlockMatrix g K +
        c • AssociationScheme.allOnes X K).charpoly =
      (Polynomial.X - Polynomial.C (a + (n : K) * b + (m : K) * (n : K) * c)) *
        (Polynomial.X - Polynomial.C (a + (n : K) * b)) ^ (m - 1) *
        (Polynomial.X - Polynomial.C a) ^ (m * (n - 1)) := by
  let M : Matrix X X K :=
    a • (1 : Matrix X X K) + b • groupBlockMatrix g K + c • AssociationScheme.allOnes X K
  let pull : (ι → K) →ₗ[K] (X → K) :=
    { toFun := fun u x ↦ u (g x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective g := fun i ↦ by
    have hpos : 0 < (Finset.univ.filter fun x : X ↦ g x = i).card :=
      hfib i ▸ Nat.pos_of_ne_zero fun h ↦ hnK (by simp [h])
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  have hpull_inj : Function.Injective pull := fun u v huv ↦ by
    ext i; obtain ⟨x, rfl⟩ := hsurj i; exact congr_fun huv x
  let S₁₂ : Submodule K (X → K) := LinearMap.range pull
  let S₂ : Submodule K (X → K) :=
    { carrier := {v : X → K | ∀ i : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), v x = 0}
      zero_mem' := fun i ↦ by simp
      add_mem' := fun {v w} hv hw i ↦ by
        change ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), (v x + w x) = 0
        rw [Finset.sum_add_distrib, hv i, hw i, add_zero]
      smul_mem' := fun r {v} hv i ↦ by
        change ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), r * v x = 0
        rw [← Finset.mul_sum, hv i, mul_zero] }
  have hcompl : IsCompl S₁₂ S₂ := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · rintro _ ⟨u, rfl⟩ hv₂
      have hu : u = 0 := by
        ext i; have hsum := hv₂ i
        rw [show ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), pull u x = (n : K) * u i from
          sum_const_on_fiber hfib u i] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left hnK
      simp [hu]
    · intro v _
      let u : ι → K := fun i ↦ (n : K)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), v x
      rw [show v = pull u + (v - pull u) by simp]
      refine Submodule.add_mem_sup ⟨u, rfl⟩ fun i ↦ ?_
      change ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), (v x - u (g x)) = 0
      rw [Finset.sum_sub_distrib, sum_const_on_fiber hfib u i]
      simp [u, mul_inv_cancel_left₀ hnK]
  have hM_mulVec : ∀ v : X → K, ∀ x : X, M.mulVec v x =
      a * v x + b * (∑ y ∈ Finset.univ.filter (fun y : X ↦ g y = g x), v y) +
        c * ∑ y : X, v y := fun v x ↦ by
    dsimp only [M]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, groupBlockMatrix_mulVec]
    simp [Matrix.mulVec, dotProduct]
  let Q : Matrix ι ι K :=
    (a + (n : K) * b) • (1 : Matrix ι ι K) + ((n : K) * c) • AssociationScheme.allOnes ι K
  have hpull_comm : ∀ u : ι → K, M.mulVec (pull u) = pull (Q.mulVec u) := fun u ↦ by
    ext x
    have htot : ∑ y : X, u (g y) = (n : K) * ∑ i : ι, u i := by
      rw [sum_fiberwise_univ g (fun y ↦ u (g y))]
      simp_rw [sum_const_on_fiber hfib u, ← Finset.mul_sum]
    change M.mulVec (fun y ↦ u (g y)) x = Q.mulVec u (g x)
    rw [hM_mulVec, sum_const_on_fiber hfib u (g x), htot, mulVec_smul_one_add_smul_allOnes]
    ring
  have hS₁₂_inv : ∀ v ∈ S₁₂, M.mulVecLin v ∈ S₁₂ := by
    rintro _ ⟨u, rfl⟩; exact ⟨Q.mulVec u, (hpull_comm u).symm⟩
  have hS₂_act : ∀ v ∈ S₂, M.mulVecLin v = a • v := fun v hv ↦ by
    ext x
    have htot : ∑ y : X, v y = 0 := by
      rw [sum_fiberwise_univ g v]; exact Finset.sum_eq_zero fun i _ ↦ hv i
    simp [hM_mulVec, hv (g x), htot]
  have hS₂_inv : ∀ v ∈ S₂, M.mulVecLin v ∈ S₂ := fun v hv ↦ hS₂_act v hv ▸ S₂.smul_mem _ hv
  let e : (ι → K) ≃ₗ[K] S₁₂ := LinearEquiv.ofInjective pull hpull_inj
  have hconj : e.conj Q.mulVecLin = M.mulVecLin.restrict hS₁₂_inv := by
    apply LinearMap.ext; rintro ⟨_, ⟨u, rfl⟩⟩; apply Subtype.ext
    have hesymm : e.symm ⟨pull u, ⟨u, rfl⟩⟩ = u :=
      e.injective (by rw [e.apply_symm_apply]; rfl)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hesymm,
      Matrix.mulVecLin_apply, LinearMap.restrict_apply]
    exact (hpull_comm u).symm
  have hdim₁₂ : Module.finrank K S₁₂ = m := by rw [← e.finrank_eq, Module.finrank_pi, hm]
  have hdim₂ : Module.finrank K S₂ = m * (n - 1) := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_pi, card_eq_mul_of_card_fiber hfib, hm, hdim₁₂] at hsum
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ hnK (by simp [h])
    have hmul : m * n = m + m * (n - 1) := by
      calc m * n = m * (1 + (n - 1)) := by rw [Nat.add_sub_of_le hn_pos]
        _ = m + m * (n - 1) := by ring
    omega
  have hres₂ : M.mulVecLin.restrict hS₂_inv = a • (1 : Module.End K S₂) := by
    ext ⟨v, hv⟩; exact congr_fun (hS₂_act v hv) _
  rw [← Matrix.charpoly_mulVecLin M,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin hcompl hS₁₂_inv hS₂_inv,
    ← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin Q,
    charpoly_smul_one_add_smul_allOnes hm hmK (a + (n : K) * b) ((n : K) * c),
    hres₂, LinearMap.charpoly_smul_one, hdim₂,
    show a + (n : K) * b + (m : K) * ((n : K) * c) = a + (n : K) * b + (m : K) * (n : K) * c by
      ring]

end GroupBlockSpectrum

end Matrix

/-! ### Section 2: Complete Multipartite and Disjoint-Clique Graphs -/

namespace SimpleGraph

/-- The adjacency matrix of `SimpleGraph.completeMultipartite g` equals $J - H_g$. -/
lemma adjMatrix_completeMultipartite {X ι : Type*} (g : X → ι) [DecidableEq ι]
    [DecidableRel (completeMultipartite g).Adj] (R : Type*) [Ring R] :
    (completeMultipartite g).adjMatrix R =
      AssociationScheme.allOnes X R - Matrix.groupBlockMatrix g R := by
  ext x y; by_cases h : g x = g y <;> simp [adjMatrix_apply, h]

/-- For a uniform-fiber partition $g : X \to \iota$ with fiber size $n$, the square of the
adjacency matrix of `completeMultipartite g` satisfies $X_D^2 = (|X| - 2 n) J + n H_g$. -/
theorem adjMatrix_completeMultipartite_sq {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
    {g : X → ι} [DecidableRel (completeMultipartite g).Adj] {n : ℕ}
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n) (R : Type*) [Ring R] :
    ((completeMultipartite g).adjMatrix R) ^ 2 =
      ((Fintype.card X : R) - 2 * (n : R)) • AssociationScheme.allOnes X R +
        (n : R) • Matrix.groupBlockMatrix g R := by
  rw [sq, adjMatrix_completeMultipartite]
  have hJJ : AssociationScheme.allOnes X R * AssociationScheme.allOnes X R =
      (Fintype.card X : R) • AssociationScheme.allOnes X R := by
    simpa [Matrix.rectAllOnes_eq_allOnes] using Matrix.rectAllOnes_mul_rectAllOnes X X X R
  rw [sub_mul, mul_sub, mul_sub, hJJ, Matrix.allOnes_mul_groupBlockMatrix (R := R) hfib,
    Matrix.groupBlockMatrix_mul_allOnes (R := R) hfib,
    Matrix.groupBlockMatrix_mul_self (R := R) hfib]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, two_mul,
    add_mul]
  abel

/-- The adjacency matrix of `SimpleGraph.disjointCliques g` equals $H_g - I$. -/
lemma adjMatrix_disjointCliques {X ι : Type*} [DecidableEq X] [DecidableEq ι]
    (g : X → ι) [DecidableRel (disjointCliques g).Adj] (R : Type*) [Ring R] :
    (disjointCliques g).adjMatrix R = Matrix.groupBlockMatrix g R - 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [adjMatrix_apply]
  · by_cases hg : g x = g y <;> simp [adjMatrix_apply, hxy, hg]

/-- For a uniform-fiber partition $g : X \to \iota$ with fiber size $n$, the square of the
adjacency matrix of `disjointCliques g` satisfies $(H_g - I)^2 = (n - 2) H_g + I$. -/
theorem adjMatrix_disjointCliques_sq {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
    {g : X → ι} [DecidableRel (disjointCliques g).Adj] {n : ℕ}
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n) (R : Type*) [Ring R] :
    ((disjointCliques g).adjMatrix R) ^ 2 = ((n : R) - 2) • Matrix.groupBlockMatrix g R + 1 := by
  rw [sq, adjMatrix_disjointCliques, sub_mul, mul_sub, mul_sub,
    Matrix.groupBlockMatrix_mul_self (R := R) hfib, Matrix.one_mul, Matrix.mul_one]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, two_mul,
    one_mul]
  abel

end SimpleGraph

/-! ### Section 3: Group Divisible Designs and the Bose–Connor Classification -/

namespace BlockDesign

/-- A group divisible design (GDD) with parameters $(r, k; \lambda_1, \lambda_2; m, n)$ on a
finite point set $X$ partitioned into $m$ groups of size $n \ge 2$ via $g : X \to \iota$, given
by its $\{0, 1\}$-valued incidence matrix $B \in \mathrm{Mat}_{X \times b}(\mathbb{R})$. -/
structure IsGroupDivisibleDesign {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b]
    [DecidableEq ι] (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) : Prop where
  /-- Every entry of the incidence matrix $B$ lies in $\{0, 1\}$. -/
  isZeroOne : AssociationScheme.IsZeroOneMatrix B
  /-- There are exactly $m$ groups. -/
  card_groups : Fintype.card ι = m
  /-- Every group has size at least $2$. -/
  two_le_n : 2 ≤ n
  /-- Every group fiber has cardinality $n$. -/
  card_fiber : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n
  /-- Every point lies in $r$ blocks. -/
  row_sum : ∀ x : X, ∑ j : b, B x j = r
  /-- Every block has size $k$. -/
  col_sum : ∀ j : b, ∑ x : X, B x j = k
  /-- Any two distinct points in the same group occur together in $\lambda_1$ blocks. -/
  same_group_pair : ∀ x y : X, x ≠ y → g x = g y → (B * Bᵀ) x y = lam₁
  /-- Any two points in distinct groups occur together in $\lambda_2$ blocks. -/
  diff_group_pair : ∀ x y : X, g x ≠ g y → (B * Bᵀ) x y = lam₂

section BasicGDD

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]
variable {g : X → ι} {B : Matrix X b ℝ} {r k lam₁ lam₂ m n : ℕ}

/-- The total number of points in a group divisible design is $v = m n$. -/
lemma IsGroupDivisibleDesign.card_points (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) :
    Fintype.card X = m * n := by
  rw [Matrix.card_eq_mul_of_card_fiber h.card_fiber, h.card_groups]

/-- Right multiplication of the incidence matrix by a rectangular all-ones matrix scales by $r$. -/
lemma IsGroupDivisibleDesign.mul_rectAllOnes_right (Y : Type*)
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) :
    B * Matrix.rectAllOnes b Y ℝ = (r : ℝ) • Matrix.rectAllOnes X Y ℝ :=
  Matrix.mul_rectAllOnes h.row_sum

/-- Left multiplication of the incidence matrix by a rectangular all-ones matrix scales by $k$. -/
lemma IsGroupDivisibleDesign.rectAllOnes_mul_left (Y : Type*)
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) :
    Matrix.rectAllOnes Y X ℝ * B = (k : ℝ) • Matrix.rectAllOnes Y b ℝ :=
  Matrix.rectAllOnes_mul h.col_sum

/-- Double counting of point-block incidences gives $|X| \cdot r = |b| \cdot k$. -/
theorem IsGroupDivisibleDesign.double_count (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) :
    Fintype.card X * r = Fintype.card b * k := by
  have hR : ((Fintype.card X * r : ℕ) : ℝ) = ((Fintype.card b * k : ℕ) : ℝ) := by
    calc
      ((Fintype.card X * r : ℕ) : ℝ) = ∑ _x : X, (r : ℝ) := by simp
      _ = ∑ x : X, ∑ j : b, B x j := Finset.sum_congr rfl fun x _ ↦ (h.row_sum x).symm
      _ = ∑ j : b, ∑ x : X, B x j := Finset.sum_comm
      _ = ∑ _j : b, (k : ℝ) := Finset.sum_congr rfl fun j _ ↦ h.col_sum j
      _ = ((Fintype.card b * k : ℕ) : ℝ) := by simp
  exact Nat.cast_injective hR

/-- Double counting in terms of group parameters gives $m n r = |b| k$. -/
lemma IsGroupDivisibleDesign.double_count_mul (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) :
    m * n * r = Fintype.card b * k := by
  rw [← h.card_points]; exact h.double_count

/-- Every diagonal entry of $B B^\top$ equals the replication number $r$. -/
lemma IsGroupDivisibleDesign.mul_transpose_diag (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n)
    (x : X) : (B * Bᵀ) x x = r := by
  calc
    (B * Bᵀ) x x = ∑ j : b, B x j * B x j := by simp [Matrix.mul_apply]
    _ = ∑ j : b, B x j := Finset.sum_congr rfl fun j _ ↦ h.isZeroOne.mul_self_entry x j
    _ = r := h.row_sum x

/-- The fundamental incidence equation of a group divisible design:
$B B^\top = (r - \lambda_1) I + (\lambda_1 - \lambda_2) H_g + \lambda_2 J$. -/
theorem IsGroupDivisibleDesign.mul_transpose_eq [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) :
    B * Bᵀ =
      ((r : ℝ) - lam₁) • (1 : Matrix X X ℝ) +
        ((lam₁ : ℝ) - lam₂) • Matrix.groupBlockMatrix g ℝ +
        (lam₂ : ℝ) • AssociationScheme.allOnes X ℝ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [h.mul_transpose_diag x]
  · by_cases hg : g x = g y
    · simp [h.same_group_pair x y hxy hg, hxy, hg]
    · simp [h.diff_group_pair x y hg, hxy, hg]

/-- Equivalent form of the incidence equation in terms of $I$, $H_g - I$, and $J - H_g$. -/
lemma IsGroupDivisibleDesign.mul_transpose_eq_add [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) :
    B * Bᵀ =
      (r : ℝ) • (1 : Matrix X X ℝ) +
        (lam₁ : ℝ) • (Matrix.groupBlockMatrix g ℝ - 1) +
        (lam₂ : ℝ) • (AssociationScheme.allOnes X ℝ - Matrix.groupBlockMatrix g ℝ) := by
  rw [h.mul_transpose_eq]; ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Converse characterization: a $\{0, 1\}$-matrix with constant column sum $k$ on a uniform
group partition ($n \ge 2$) satisfying the incidence equation
$B B^\top = (r - \lambda_1) I + (\lambda_1 - \lambda_2) H_g + \lambda_2 J$
is a group divisible design. -/
theorem isGroupDivisibleDesign_of_mul_transpose_eq [DecidableEq X]
    (hzo : AssociationScheme.IsZeroOneMatrix B)
    (hm : Fintype.card ι = m) (hn : 2 ≤ n)
    (hfib : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n)
    (hcol : ∀ j : b, ∑ x : X, B x j = k)
    (heq : B * Bᵀ =
      ((r : ℝ) - lam₁) • (1 : Matrix X X ℝ) +
        ((lam₁ : ℝ) - lam₂) • Matrix.groupBlockMatrix g ℝ +
        (lam₂ : ℝ) • AssociationScheme.allOnes X ℝ) :
    IsGroupDivisibleDesign g B r k lam₁ lam₂ m n where
  isZeroOne := hzo
  card_groups := hm
  two_le_n := hn
  card_fiber := hfib
  row_sum x := by
    have hdiag := congr_fun (congr_fun heq x) x
    have hsq : (B * Bᵀ) x x = ∑ j : b, B x j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.transpose_apply]; exact hzo.mul_self_entry x j
    rw [hsq] at hdiag; simpa using hdiag
  col_sum := hcol
  same_group_pair x y hxy hg := by simpa [hxy, hg] using congr_fun (congr_fun heq x) y
  diff_group_pair x y hg := by
    have hxy : x ≠ y := fun h ↦ hg (congr_arg g h)
    simpa [hxy, hg] using congr_fun (congr_fun heq x) y

/-- Fundamental parameter identity of a group divisible design with $m \ge 1$:
$r k = r + (n - 1) \lambda_1 + n (m - 1) \lambda_2$. -/
theorem IsGroupDivisibleDesign.param_identity
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    r * k = r + (n - 1) * lam₁ + n * (m - 1) * lam₂ := by
  classical
  have hX_pos : 0 < Fintype.card X := by
    rw [h.card_points]; have := h.two_le_n; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hX_pos
  have hLHS : ∑ y : X, (B * Bᵀ) x y = (r : ℝ) * k := by
    calc
      ∑ y : X, (B * Bᵀ) x y = ∑ y : X, ∑ j : b, B x j * B y j := by simp [Matrix.mul_apply]
      _ = ∑ j : b, B x j * ∑ y : X, B y j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j : b, B x j * (k : ℝ) := Finset.sum_congr rfl fun j _ ↦ by rw [h.col_sum j]
      _ = (∑ j : b, B x j) * (k : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (r : ℝ) * k := by rw [h.row_sum x]
  have hRHS : ∑ y : X, (B * Bᵀ) x y =
      (r : ℝ) + ((n - 1 : ℕ) : ℝ) * lam₁ + (n : ℝ) * ((m - 1 : ℕ) : ℝ) * lam₂ := by
    have hsum_eq : ∑ y : X, (B * Bᵀ) x y =
        ((r : ℝ) - lam₁) * (∑ y : X, (1 : Matrix X X ℝ) x y) +
        ((lam₁ : ℝ) - lam₂) * (∑ y : X, Matrix.groupBlockMatrix g ℝ x y) +
        (lam₂ : ℝ) * (∑ y : X, AssociationScheme.allOnes X ℝ x y) := by
      simp_rw [h.mul_transpose_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ y : X, (1 : Matrix X X ℝ) x y = 1 := by simp [Matrix.one_apply]
    have h2 : ∑ y : X, Matrix.groupBlockMatrix g ℝ x y = (n : ℝ) := by
      have := congr_fun (congr_fun (Matrix.groupBlockMatrix_mul_allOnes (R := ℝ) h.card_fiber) x) x
      simpa [Matrix.mul_apply] using this
    have h3 : ∑ y : X, AssociationScheme.allOnes X ℝ x y = ((m * n : ℕ) : ℝ) := by
      simp [h.card_points]
    rw [hsum_eq, h1, h2, h3, Nat.cast_mul,
      Nat.cast_sub (by have := h.two_le_n; omega), Nat.cast_sub hm, Nat.cast_one]
    ring
  have hnat : ((r * k : ℕ) : ℝ) = ((r + (n - 1) * lam₁ + n * (m - 1) * lam₂ : ℕ) : ℝ) := by
    push_cast; exact hLHS.symm.trans hRHS
  exact Nat.cast_injective hnat

/-- Natural-number subtracted parameter identity
$r (k - 1) = (n - 1) \lambda_1 + n (m - 1) \lambda_2$ for $m \ge 1$ and $k \ge 1$. -/
lemma IsGroupDivisibleDesign.param_identity_sub
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    r * (k - 1) = (n - 1) * lam₁ + n * (m - 1) * lam₂ := by
  have hid := h.param_identity hm
  have hmul : r * k = r + r * (k - 1) := by
    calc r * k = r * (1 + (k - 1)) := by rw [Nat.add_sub_of_le hk]
      _ = r + r * (k - 1) := by ring
  omega

/-- Real-valued parameter identity $r (k - 1) = (n - 1) \lambda_1 + n (m - 1) \lambda_2$ for
$m \ge 1$. -/
lemma IsGroupDivisibleDesign.param_identity_real
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    (r : ℝ) * ((k : ℝ) - 1) = ((n : ℝ) - 1) * lam₁ + (n : ℝ) * ((m : ℝ) - 1) * lam₂ := by
  have hid := congr_arg (Nat.cast (R := ℝ)) (h.param_identity hm)
  push_cast at hid
  rw [Nat.cast_sub (by have := h.two_le_n; omega), Nat.cast_sub hm, Nat.cast_one] at hid
  linarith

/-- In every group divisible design with $m \ge 1$, $\lambda_1 \le r$. -/
theorem IsGroupDivisibleDesign.lam₁_le_r
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) : lam₁ ≤ r := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by rw [h.card_groups]; omega : 0 < Fintype.card ι)
  have hcard : 1 < (Finset.univ.filter fun x : X ↦ g x = i).card := by
    rw [h.card_fiber i]; have := h.two_le_n; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hle : (lam₁ : ℝ) ≤ (r : ℝ) := by
    rw [← h.same_group_pair x y hxy ((Finset.mem_filter.mp hx).2.trans
      (Finset.mem_filter.mp hy).2.symm), ← h.row_sum x, Matrix.mul_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.transpose_apply]
    rcases h.isZeroOne x j with h0 | h1 <;> rcases h.isZeroOne y j with h0' | h1' <;> simp [*]
  exact Nat.cast_le.mp hle

private lemma mul_transpose_mulVec_pullback (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n)
    (hm : 1 ≤ m) (u : ι → ℝ) (hu : ∑ i : ι, u i = 0) :
    (B * Bᵀ).mulVec (fun x ↦ u (g x)) =
      ((r * k : ℝ) - (m * n : ℝ) * lam₂) • (fun x ↦ u (g x)) := by
  classical
  rw [h.mul_transpose_eq]
  have hid := h.param_identity_real hm
  have hcoeff : ((r : ℝ) - lam₁) + (n : ℝ) * ((lam₁ : ℝ) - lam₂) =
      (r * k : ℝ) - (m * n : ℝ) * lam₂ := by linarith
  ext x
  have hfib_sum : ∑ y ∈ Finset.univ.filter (fun y : X ↦ g y = g x), u (g y) =
      (n : ℝ) * u (g x) := by
    calc ∑ y ∈ Finset.univ.filter (fun y : X ↦ g y = g x), u (g y)
        = ∑ _y ∈ Finset.univ.filter (fun y : X ↦ g y = g x), u (g x) :=
          Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
      _ = (n : ℝ) * u (g x) := by simp [h.card_fiber (g x)]
  have htot : ∑ y : X, u (g y) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun y _ ↦ Finset.mem_univ (g y)) (fun y ↦ u (g y))]
    have hterm : ∀ i : ι, ∑ y ∈ Finset.univ.filter (fun y : X ↦ g y = i), u (g y) =
        (n : ℝ) * u i := fun i ↦ by
      calc ∑ y ∈ Finset.univ.filter (fun y : X ↦ g y = i), u (g y)
          = ∑ _y ∈ Finset.univ.filter (fun y : X ↦ g y = i), u i :=
            Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
        _ = (n : ℝ) * u i := by simp [h.card_fiber i]
    simp_rw [hterm, ← Finset.mul_sum, hu, mul_zero]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.groupBlockMatrix_mulVec, hfib_sum]
  have hall : (AssociationScheme.allOnes X ℝ).mulVec (fun y ↦ u (g y)) x = 0 := by
    simpa [Matrix.mulVec, dotProduct] using htot
  rw [hall, mul_zero, add_zero, ← hcoeff]; ring

private lemma dotProduct_mul_transpose_mulVec (B : Matrix X b ℝ) (v : X → ℝ) :
    v ⬝ᵥ (B * Bᵀ).mulVec v = ∑ j : b, (Bᵀ.mulVec v j) ^ 2 := by
  have h1 : v ⬝ᵥ (B * Bᵀ).mulVec v = Bᵀ.mulVec v ⬝ᵥ Bᵀ.mulVec v := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm

/-- In every group divisible design with $m \ge 2$, $m n \lambda_2 \le r k$. -/
theorem IsGroupDivisibleDesign.mul_lam₂_le_r_mul_k
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 2 ≤ m) :
    m * n * lam₂ ≤ r * k := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.card_groups]; omega)
  obtain ⟨i₁, i₂, hne⟩ := exists_pair_ne ι
  let u : ι → ℝ := Pi.single i₁ 1 - Pi.single i₂ 1
  have hu : ∑ i : ι, u i = 0 := by simp [u, Finset.sum_sub_distrib]
  let v : X → ℝ := fun x ↦ u (g x)
  have hnn : 0 ≤ v ⬝ᵥ (B * Bᵀ).mulVec v := by
    rw [dotProduct_mul_transpose_mulVec]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [mul_transpose_mulVec_pullback h (by omega) u hu, dotProduct_smul, smul_eq_mul] at hnn
  have hv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp
      (by rw [h.card_fiber i₁]; have := h.two_le_n; omega :
        0 < (Finset.univ.filter fun x : X ↦ g x = i₁).card)
    have hvx₁ : v x₁ = 1 := by simp [v, u, (Finset.mem_filter.mp hx₁).2, hne]
    calc (0 : ℝ) < v x₁ * v x₁ := by rw [hvx₁]; norm_num
      _ ≤ ∑ x : X, v x * v x :=
        Finset.single_le_sum (f := fun x ↦ v x * v x) (fun x _ ↦ mul_self_nonneg _)
          (Finset.mem_univ x₁)
  have hdiff : 0 ≤ (r * k : ℝ) - (m * n : ℝ) * lam₂ := nonneg_of_mul_nonneg_left hnn hv_pos
  have hcast : ((m * n * lam₂ : ℕ) : ℝ) ≤ ((r * k : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp hcast

end BasicGDD

section BoseConnor

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]

/-- A group divisible design is *singular* (in the Bose–Connor classification) if $r = \lambda_1$.
-/
def IsSingularGDD (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) : Prop :=
  IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ r = lam₁

/-- Definitional unfolding of `BlockDesign.IsSingularGDD`. -/
lemma isSingularGDD_def (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) :
    IsSingularGDD g B r k lam₁ lam₂ m n =
      (IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ r = lam₁) := rfl

/-- Characterization of `BlockDesign.IsSingularGDD`. -/
@[simp, grind =]
lemma isSingularGDD_iff (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) :
    IsSingularGDD g B r k lam₁ lam₂ m n ↔
      IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ r = lam₁ := Iff.rfl

/-- A group divisible design is *semiregular* (in the Bose–Connor classification) if
$\lambda_1 < r$ and $r k = m n \lambda_2$. -/
def IsSemiregularGDD (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) : Prop :=
  IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ lam₁ < r ∧ r * k = m * n * lam₂

/-- Definitional unfolding of `BlockDesign.IsSemiregularGDD`. -/
lemma isSemiregularGDD_def (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) :
    IsSemiregularGDD g B r k lam₁ lam₂ m n =
      (IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ lam₁ < r ∧ r * k = m * n * lam₂) := rfl

/-- Characterization of `BlockDesign.IsSemiregularGDD`. -/
@[simp, grind =]
lemma isSemiregularGDD_iff (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) :
    IsSemiregularGDD g B r k lam₁ lam₂ m n ↔
      IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ lam₁ < r ∧ r * k = m * n * lam₂ := Iff.rfl

/-- A group divisible design is *regular* (in the Bose–Connor classification) if $\lambda_1 < r$
and $m n \lambda_2 < r k$. -/
def IsRegularGDD (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) : Prop :=
  IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ lam₁ < r ∧ m * n * lam₂ < r * k

/-- Definitional unfolding of `BlockDesign.IsRegularGDD`. -/
lemma isRegularGDD_def (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) :
    IsRegularGDD g B r k lam₁ lam₂ m n =
      (IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ lam₁ < r ∧ m * n * lam₂ < r * k) := rfl

/-- Characterization of `BlockDesign.IsRegularGDD`. -/
@[simp, grind =]
lemma isRegularGDD_iff (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ) :
    IsRegularGDD g B r k lam₁ lam₂ m n ↔
      IsGroupDivisibleDesign g B r k lam₁ lam₂ m n ∧ lam₁ < r ∧ m * n * lam₂ < r * k := Iff.rfl

/-- The Bose–Connor trichotomy: every group divisible design with $m \ge 2$ groups is singular,
semiregular, or regular. -/
theorem IsGroupDivisibleDesign.bose_connor_trichotomy
    {g : X → ι} {B : Matrix X b ℝ} {r k lam₁ lam₂ m n : ℕ}
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 2 ≤ m) :
    IsSingularGDD g B r k lam₁ lam₂ m n ∨
      IsSemiregularGDD g B r k lam₁ lam₂ m n ∨ IsRegularGDD g B r k lam₁ lam₂ m n := by
  rcases eq_or_lt_of_le (h.lam₁_le_r (by omega)) with h1eq | h1lt
  · exact Or.inl ⟨h, h1eq.symm⟩
  · rcases eq_or_lt_of_le (h.mul_lam₂_le_r_mul_k hm) with h2eq | h2lt
    · exact Or.inr (Or.inl ⟨h, h1lt, h2eq.symm⟩)
    · exact Or.inr (Or.inr ⟨h, h1lt, h2lt⟩)

section Semiregular

variable {g : X → ι} {B : Matrix X b ℝ} {r k lam₁ lam₂ m n : ℕ}

private lemma semiregular_n_mul_lam₂ (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    n * lam₂ = r + (n - 1) * lam₁ := by
  have hid := h.1.param_identity hm
  have hrk := h.2.2
  have hmn : m * n * lam₂ = n * lam₂ + n * (m - 1) * lam₂ := by
    calc m * n * lam₂ = (1 + (m - 1)) * n * lam₂ := by rw [Nat.add_sub_of_le hm]
      _ = n * lam₂ + n * (m - 1) * lam₂ := by ring
  omega

/-- In a semiregular GDD with $m \ge 1$, $\lambda_1 < \lambda_2$. -/
lemma IsSemiregularGDD.lam₁_lt_lam₂ (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    lam₁ < lam₂ := by
  have hstep := semiregular_n_mul_lam₂ h hm
  have hn1 : 1 ≤ n := by have := h.1.two_le_n; omega
  have hnlam : n * lam₁ = lam₁ + (n - 1) * lam₁ := by
    calc n * lam₁ = (1 + (n - 1)) * lam₁ := by rw [Nat.add_sub_of_le hn1]
      _ = lam₁ + (n - 1) * lam₁ := by ring
  exact Nat.lt_of_mul_lt_mul_left (by have := h.2.1; omega : n * lam₁ < n * lam₂)

/-- In a semiregular GDD with $m \ge 1$, $r - \lambda_1 = n (\lambda_2 - \lambda_1)$ in
$\mathbb{N}$. -/
theorem IsSemiregularGDD.sub_eq_mul_sub (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    r - lam₁ = n * (lam₂ - lam₁) := by
  have hstep := semiregular_n_mul_lam₂ h hm
  have hn1 : 1 ≤ n := by have := h.1.two_le_n; omega
  have hsub : n * (lam₂ - lam₁) + n * lam₁ = n * lam₂ := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt (h.lam₁_lt_lam₂ hm))]
  have hnlam : n * lam₁ = lam₁ + (n - 1) * lam₁ := by
    calc n * lam₁ = (1 + (n - 1)) * lam₁ := by rw [Nat.add_sub_of_le hn1]
      _ = lam₁ + (n - 1) * lam₁ := by ring
  have := h.2.1; omega

/-- Real-valued form of `IsSemiregularGDD.sub_eq_mul_sub`:
$r - \lambda_1 = n (\lambda_2 - \lambda_1)$. -/
lemma IsSemiregularGDD.sub_eq_mul_sub_real (h : IsSemiregularGDD g B r k lam₁ lam₂ m n)
    (hm : 1 ≤ m) : (r : ℝ) - lam₁ = (n : ℝ) * ((lam₂ : ℝ) - lam₁) := by
  have hnat := congr_arg (Nat.cast (R := ℝ)) (h.sub_eq_mul_sub hm)
  rw [Nat.cast_sub (Nat.le_of_lt h.2.1), Nat.cast_mul,
    Nat.cast_sub (Nat.le_of_lt (h.lam₁_lt_lam₂ hm))] at hnat
  exact hnat

/-- Every block of a semiregular GDD with $m \ge 1$ meets every group in exactly $k / m$ points. -/
theorem IsSemiregularGDD.sum_group_col_eq (h : IsSemiregularGDD g B r k lam₁ lam₂ m n)
    (hm : 1 ≤ m) (i : ι) (j : b) :
    ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), B x j = (k : ℝ) / m := by
  have heq_group : ∀ i₁ i₂ : ι,
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₁), B x j =
        ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₂), B x j := fun i₁ i₂ ↦ by
    let u : ι → ℝ := Pi.single i₁ 1 - Pi.single i₂ 1
    have hu : ∑ i' : ι, u i' = 0 := by simp [u, Finset.sum_sub_distrib]
    let v : X → ℝ := fun x ↦ u (g x)
    have hzero : (B * Bᵀ).mulVec v = 0 := by
      rw [mul_transpose_mulVec_pullback h.1 hm u hu]
      have hcast := congr_arg (Nat.cast (R := ℝ)) h.2.2
      push_cast at hcast
      simp [show (r * k : ℝ) - (m * n : ℝ) * lam₂ = 0 by linarith]
    have hsum_sq : ∑ j' : b, (Bᵀ.mulVec v j') ^ 2 = 0 := by
      rw [← dotProduct_mul_transpose_mulVec, hzero, dotProduct_zero]
    have hj_zero : Bᵀ.mulVec v j = 0 := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp hsum_sq j (Finset.mem_univ j))
    have hcomp : Bᵀ.mulVec v j =
        (∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₁), B x j) -
          ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₂), B x j := by
      rw [Matrix.mulVec, dotProduct]
      have hfib : ∑ x : X, Bᵀ j x * v x =
          ∑ i' : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i'), B x j * u (g x) := by
        symm
        simpa [Matrix.transpose_apply, v] using
          (Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (g x))
            (fun x ↦ B x j * u (g x)))
      rw [hfib]
      have hterm : ∀ i' : ι,
          ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i'), B x j * u (g x) =
            (∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i'), B x j) * u i' := fun i' ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      simp_rw [hterm, u, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hsingle : ∀ i₀ : ι,
          ∑ i' : ι, (∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i'), B x j) *
              (Pi.single i₀ (1 : ℝ) : ι → ℝ) i' =
            ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₀), B x j := fun i₀ ↦ by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
        · intro habs; exact False.elim (habs (Finset.mem_univ i₀))
      rw [hsingle i₁, hsingle i₂]
    linarith
  have htot : (m : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), B x j = (k : ℝ) := by
    calc (m : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), B x j
        = ∑ _i' : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i), B x j := by
            simp [h.1.card_groups]
      _ = ∑ i' : ι, ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i'), B x j :=
            Finset.sum_congr rfl fun i' _ ↦ heq_group i i'
      _ = ∑ x : X, B x j :=
            Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_univ (g x)) (fun x ↦ B x j)
      _ = (k : ℝ) := h.1.col_sum j
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (by linarith)

/-- In every semiregular GDD with $m \ge 1$, the number of groups $m$ divides the block size $k$.
-/
theorem IsSemiregularGDD.dvd_k (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    m ∣ k := by
  have hlam₂_pos : 0 < lam₂ := Nat.lt_of_le_of_lt (Nat.zero_le lam₁) (h.lam₁_lt_lam₂ hm)
  have hrk_pos : 0 < r * k := by
    rw [h.2.2]; have := h.1.two_le_n
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hlam₂_pos
  have hb_pos : 0 < Fintype.card b := by
    have hmnr : 0 < m * n * r := by
      have := h.1.two_le_n
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pos_of_mul_pos_right hrk_pos)
    rw [h.1.double_count_mul] at hmnr; exact Nat.pos_of_mul_pos_right hmnr
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hb_pos
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by rw [h.1.card_groups]; omega : 0 < Fintype.card ι)
  classical
  let c : ℕ := (Finset.univ.filter fun x : X ↦ g x = i₀ ∧ B x j₀ = 1).card
  have hsum_c : ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₀), B x j₀ = (c : ℝ) := by
    have hval : ∀ x : X, B x j₀ = if B x j₀ = 1 then (1 : ℝ) else 0 := fun x ↦ by
      rcases h.1.isZeroOne x j₀ with h0 | h1 <;> simp [*]
    calc ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₀), B x j₀
        = ∑ x ∈ Finset.univ.filter (fun x : X ↦ g x = i₀), if B x j₀ = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ ↦ hval x
      _ = ((Finset.filter (fun x : X ↦ B x j₀ = 1)
            (Finset.univ.filter fun x : X ↦ g x = i₀)).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
      _ = (c : ℝ) := by congr 2; ext x; simp [Finset.mem_filter]
  have hcol_eq := h.sum_group_col_eq hm i₀ j₀
  rw [hsum_c, eq_div_iff (Nat.cast_ne_zero.mpr (by omega))] at hcol_eq
  exact ⟨c, (Nat.cast_injective (by push_cast; linarith : ((m * c : ℕ) : ℝ) = (k : ℝ))).symm⟩

/-- For a semiregular GDD with $m \ge 1$, $H_g B = (k / m) J_{X, b}$ over $\mathbb{R}$. -/
lemma IsSemiregularGDD.groupBlockMatrix_mul_eq_div
    (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    Matrix.groupBlockMatrix g ℝ * B = ((k : ℝ) / m) • Matrix.rectAllOnes X b ℝ := by
  ext x j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.rectAllOnes_apply, smul_eq_mul, mul_one]
  have hsum : ∑ y : X, Matrix.groupBlockMatrix g ℝ x y * B y j =
      ∑ y ∈ Finset.univ.filter (fun y : X ↦ g y = g x), B y j := by
    simp only [Matrix.groupBlockMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hy : g y = g x
      · simp [hy]
      · simp [hy, Ne.symm hy]
  rw [hsum, h.sum_group_col_eq hm (g x) j]

/-- For a semiregular GDD with $m \ge 1$, $H_g B = (k / m : \mathbb{N}) \cdot J_{X, b}$. -/
theorem IsSemiregularGDD.groupBlockMatrix_mul_eq
    (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    Matrix.groupBlockMatrix g ℝ * B = ((k / m : ℕ) : ℝ) • Matrix.rectAllOnes X b ℝ := by
  rw [h.groupBlockMatrix_mul_eq_div hm]
  congr 1; rw [Nat.cast_div (h.dvd_k hm) (Nat.cast_ne_zero.mpr (by omega))]

end Semiregular

end BoseConnor

/-! ### Section 4: Spectra of $B B^\top$ and $B^\top B$ -/

section Spectra

variable {X ι b : Type*} [Fintype X] [Fintype ι] [Fintype b] [DecidableEq ι]
variable {g : X → ι} {B : Matrix X b ℝ} {r k lam₁ lam₂ m n : ℕ}

/-- Exact characteristic polynomial of $B B^\top$ for a group divisible design with $m \ge 1$:
$\chi_{B B^\top}(X) = (X - r k)(X - (r k - m n \lambda_2))^{m - 1}(X - (r - \lambda_1))^{m(n - 1)}$.
-/
theorem IsGroupDivisibleDesign.charpoly_mul_transpose [DecidableEq X]
    (h : IsGroupDivisibleDesign g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    (B * Bᵀ).charpoly =
      (Polynomial.X - Polynomial.C (r * k : ℝ)) *
        (Polynomial.X - Polynomial.C ((r * k : ℝ) - (m * n : ℝ) * lam₂)) ^ (m - 1) *
        (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1)) := by
  rw [h.mul_transpose_eq]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.two_le_n; omega)
  rw [Matrix.charpoly_linearComb_one_groupBlockMatrix_allOnes h.card_groups h.card_fiber hmR hnR]
  have hid := h.param_identity_real hm
  rw [show ((r : ℝ) - lam₁) + (n : ℝ) * ((lam₁ : ℝ) - lam₂) + (m : ℝ) * (n : ℝ) * lam₂ =
        (r * k : ℝ) by linarith,
      show ((r : ℝ) - lam₁) + (n : ℝ) * ((lam₁ : ℝ) - lam₂) =
        (r * k : ℝ) - (m * n : ℝ) * lam₂ by linarith]

private lemma mul_eq_mul_sub_one_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n = m * (n - 1) + 1 + (m - 1) := by
  calc m * n = m * ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
    _ = m * (n - 1) + (1 + (m - 1)) := by rw [Nat.mul_add, mul_one, Nat.add_sub_of_le hm]
    _ = m * (n - 1) + 1 + (m - 1) := by ring

private lemma semiregular_charpoly_comm [DecidableEq b]
    (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    Polynomial.X ^ Fintype.card b *
      ((Polynomial.X - Polynomial.C (r * k : ℝ)) * Polynomial.X ^ (m - 1) *
        (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1))) =
      Polynomial.X ^ (m * n) * (Bᵀ * B).charpoly := by
  classical
  have hcomm := Matrix.charpoly_mul_comm' B Bᵀ
  rw [h.1.charpoly_mul_transpose hm, h.1.card_points] at hcomm
  have hcast := congr_arg (Nat.cast (R := ℝ)) h.2.2
  push_cast at hcast
  rw [show (r * k : ℝ) - (m * n : ℝ) * lam₂ = 0 by linarith, map_zero, sub_zero] at hcomm
  exact hcomm

/-- Bose's inequality for semiregular group divisible designs ($m \ge 1$):
$b \ge v - m + 1 = m(n - 1) + 1$. -/
theorem IsSemiregularGDD.le_card_blocks
    (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    m * (n - 1) + 1 ≤ Fintype.card b := by
  classical
  have hcomm := semiregular_charpoly_comm h hm
  let q : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C (r * k : ℝ)) *
      (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1))
  have hlam₂_pos : 0 < lam₂ := Nat.lt_of_le_of_lt (Nat.zero_le lam₁) (h.lam₁_lt_lam₂ hm)
  have hrk_ne : (r * k : ℝ) ≠ 0 := by
    have hrk_pos : 0 < r * k := by
      rw [h.2.2]; have := h.1.two_le_n
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hlam₂_pos
    exact_mod_cast hrk_pos.ne'
  have hrl_ne : (r : ℝ) - lam₁ ≠ 0 := by
    have : (lam₁ : ℝ) < (r : ℝ) := Nat.cast_lt.mpr h.2.1; linarith
  have hq_eval : q.eval 0 ≠ 0 := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    exact mul_ne_zero (neg_ne_zero.mpr hrk_ne) (pow_ne_zero _ (neg_ne_zero.mpr hrl_ne))
  have hq_ne : q ≠ 0 := fun hq0 ↦ hq_eval (by simp [hq0])
  have hrew : q * (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (Fintype.card b + (m - 1)) =
      (Bᵀ * B).charpoly * (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (m * n) := by
    rw [map_zero, sub_zero, pow_add]
    calc q * (Polynomial.X ^ Fintype.card b * Polynomial.X ^ (m - 1))
        = Polynomial.X ^ Fintype.card b *
            ((Polynomial.X - Polynomial.C (r * k : ℝ)) * Polynomial.X ^ (m - 1) *
              (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1))) := by simp [q]; ring
      _ = Polynomial.X ^ (m * n) * (Bᵀ * B).charpoly := hcomm
      _ = (Bᵀ * B).charpoly * Polynomial.X ^ (m * n) := by ring
  have hmult := congr_arg (Polynomial.rootMultiplicity (0 : ℝ)) hrew
  rw [Polynomial.rootMultiplicity_mul_X_sub_C_pow hq_ne,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow (Matrix.charpoly_monic _).ne_zero,
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hq_eval),
    zero_add] at hmult
  have hn1 : 1 ≤ n := by have := h.1.two_le_n; omega
  have hmn := mul_eq_mul_sub_one_add hm hn1
  omega

/-- Exact characteristic polynomial of $B^\top B$ for a semiregular group divisible design with
$m \ge 1$:
$\chi_{B^\top B}(X) = (X - r k)(X - (r - \lambda_1))^{m(n - 1)} X^{|b| - m(n - 1) - 1}$. -/
theorem IsSemiregularGDD.charpoly_transpose_mul [DecidableEq b]
    (h : IsSemiregularGDD g B r k lam₁ lam₂ m n) (hm : 1 ≤ m) :
    (Bᵀ * B).charpoly =
      (Polynomial.X - Polynomial.C (r * k : ℝ)) *
        (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1)) *
        Polynomial.X ^ (Fintype.card b - m * (n - 1) - 1) := by
  have hcomm := semiregular_charpoly_comm h hm
  have hb := h.le_card_blocks hm
  have hn1 : 1 ≤ n := by have := h.1.two_le_n; omega
  have hmn := mul_eq_mul_sub_one_add hm hn1
  have hexp : Fintype.card b + (m - 1) = m * n + (Fintype.card b - m * (n - 1) - 1) := by omega
  have hLHS :
      Polynomial.X ^ Fintype.card b *
        ((Polynomial.X - Polynomial.C (r * k : ℝ)) * Polynomial.X ^ (m - 1) *
          (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1))) =
      Polynomial.X ^ (m * n) *
        ((Polynomial.X - Polynomial.C (r * k : ℝ)) *
          (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1)) *
          Polynomial.X ^ (Fintype.card b - m * (n - 1) - 1)) := by
    calc Polynomial.X ^ Fintype.card b *
            ((Polynomial.X - Polynomial.C (r * k : ℝ)) * Polynomial.X ^ (m - 1) *
              (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1)))
        = Polynomial.X ^ (Fintype.card b + (m - 1)) *
            ((Polynomial.X - Polynomial.C (r * k : ℝ)) *
              (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1))) := by
            rw [pow_add]; ring
      _ = Polynomial.X ^ (m * n) *
            ((Polynomial.X - Polynomial.C (r * k : ℝ)) *
              (Polynomial.X - Polynomial.C ((r : ℝ) - lam₁)) ^ (m * (n - 1)) *
              Polynomial.X ^ (Fintype.card b - m * (n - 1) - 1)) := by
            rw [hexp, pow_add]; ring
  rw [hLHS] at hcomm
  exact (Polynomial.isRegular_X_pow (m * n)).left hcomm.symm

end Spectra

/-! ### Section 5: Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Incidence matrix of the complete bipartite graph $K_{2, 2}$ on point set `Fin 2 × Fin 2`
(groups indexed by `Prod.fst`) and block set `Fin 2 × Fin 2`, where block `(u, v)` contains
`(0, u)` and `(1, v)`. -/
def kTwoTwoIncidence : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun x j ↦ if (x.1 = 0 ∧ x.2 = j.1) ∨ (x.1 = 1 ∧ x.2 = j.2) then 1 else 0

/-- Definitional unfolding of `BlockDesign.kTwoTwoIncidence`. -/
lemma kTwoTwoIncidence_def :
    kTwoTwoIncidence =
      Matrix.of fun x j ↦ if (x.1 = 0 ∧ x.2 = j.1) ∨ (x.1 = 1 ∧ x.2 = j.2) then 1 else 0 := rfl

/-- Entrywise evaluation of `BlockDesign.kTwoTwoIncidence`. -/
@[simp, grind =]
lemma kTwoTwoIncidence_apply (x j : Fin 2 × Fin 2) :
    kTwoTwoIncidence x j = if (x.1 = 0 ∧ x.2 = j.1) ∨ (x.1 = 1 ∧ x.2 = j.2) then 1 else 0 := rfl

/-- `kTwoTwoIncidence` realizes a semiregular $(2, 2; 0, 1; 2, 2)$ group divisible design on
`Fin 2 × Fin 2`. -/
theorem isSemiregularGDD_kTwoTwoIncidence :
    IsSemiregularGDD (Prod.fst : Fin 2 × Fin 2 → Fin 2) kTwoTwoIncidence 2 2 0 1 2 2 := by
  refine ⟨⟨?_, by simp, by decide, ?_, ?_, ?_, ?_, ?_⟩, by decide, by decide⟩
  · intro x j; by_cases h : (x.1 = 0 ∧ x.2 = j.1) ∨ (x.1 = 1 ∧ x.2 = j.2) <;> simp [h]
  · intro i; fin_cases i <;> decide
  · intro ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp <;> norm_cast
  · intro ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp <;> norm_cast
  · intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hxy hg
    fin_cases i₁ <;> fin_cases a₁ <;> fin_cases i₂ <;> fin_cases a₂ <;>
      simp_all [Matrix.mul_apply, Fintype.sum_prod_type]
  · intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hg
    fin_cases i₁ <;> fin_cases a₁ <;> fin_cases i₂ <;> fin_cases a₂ <;>
      simp_all [Matrix.mul_apply, Fintype.sum_prod_type]

/-- Non-vacuity witness for `BlockDesign.IsSemiregularGDD` on nontrivial finite types. -/
theorem exists_isSemiregularGDD :
    ∃ (X ι b : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype b) (_ : DecidableEq ι)
      (_ : Nontrivial X) (_ : Nontrivial ι) (_ : Nontrivial b)
      (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ),
      IsSemiregularGDD g B r k lam₁ lam₂ m n :=
  ⟨Fin 2 × Fin 2, Fin 2, Fin 2 × Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Prod.fst, kTwoTwoIncidence, 2, 2, 0, 1, 2, 2,
    isSemiregularGDD_kTwoTwoIncidence⟩

/-- Non-vacuity witness for `BlockDesign.IsSingularGDD` on nontrivial finite types: the $2$ group
indicator blocks on `Fin 2 × Fin 2` form a singular $(1, 2; 1, 0; 2, 2)$ GDD. -/
theorem exists_isSingularGDD :
    ∃ (X ι b : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype b) (_ : DecidableEq ι)
      (_ : Nontrivial X) (_ : Nontrivial ι) (_ : Nontrivial b)
      (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ),
      IsSingularGDD g B r k lam₁ lam₂ m n := by
  let B : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.of fun x j ↦ if x.1 = j then 1 else 0
  refine ⟨Fin 2 × Fin 2, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Prod.fst, B, 1, 2, 1, 0, 2, 2,
    ⟨⟨?_, by simp, by decide, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩⟩
  · intro x j; by_cases h : x.1 = j <;> simp [B, h]
  · intro i; fin_cases i <;> decide
  · intro ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [B]
  · intro j; fin_cases j <;> simp [B] <;> norm_cast
  · intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hxy hg
    fin_cases i₁ <;> fin_cases a₁ <;> fin_cases i₂ <;> fin_cases a₂ <;>
      simp_all [B, Matrix.mul_apply]
  · intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hg
    fin_cases i₁ <;> fin_cases a₁ <;> fin_cases i₂ <;> fin_cases a₂ <;>
      simp_all [B, Matrix.mul_apply]

/-- Non-vacuity witness for `BlockDesign.IsRegularGDD` on nontrivial finite types: the identity
matrix on `Fin 2 × Fin 2` forms a regular $(1, 1; 0, 0; 2, 2)$ GDD. -/
theorem exists_isRegularGDD :
    ∃ (X ι b : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype b) (_ : DecidableEq ι)
      (_ : Nontrivial X) (_ : Nontrivial ι) (_ : Nontrivial b)
      (g : X → ι) (B : Matrix X b ℝ) (r k lam₁ lam₂ m n : ℕ),
      IsRegularGDD g B r k lam₁ lam₂ m n := by
  refine ⟨Fin 2 × Fin 2, Fin 2, Fin 2 × Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Prod.fst, 1, 1, 1, 0, 0, 2, 2,
    ⟨⟨AssociationScheme.IsZeroOneMatrix.one, by simp, by decide, ?_, ?_, ?_, ?_, ?_⟩,
      by decide, by decide⟩⟩
  · intro i; fin_cases i <;> decide
  · intro x; simp [Matrix.one_apply]
  · intro j; simp [Matrix.one_apply]
  · intro x y hxy _; simp [hxy]
  · intro x y hg; simp [show x ≠ y from fun h ↦ hg (congr_arg Prod.fst h)]

/-- The identity matrix on `Fin 2 × Fin 2` is not a group divisible design with parameters
$(1, 1; 0, 1; 2, 2)$. -/
theorem not_isGroupDivisibleDesign_one_fin2Prod :
    ¬ IsGroupDivisibleDesign (Prod.fst : Fin 2 × Fin 2 → Fin 2)
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 1 1 0 1 2 2 := by
  intro h
  have hdiff := h.diff_group_pair (0, 0) (1, 0) (by decide)
  simp at hdiff

/-- Non-tautology witness: on `Fin 2 × Fin 2`, a single-entry matrix has non-constant row sums
and is not a group divisible design for any parameters $(r, k; \lambda_1, \lambda_2; m, n)$. -/
theorem exists_not_isGroupDivisibleDesign :
    ∃ (X ι b : Type) (_ : Fintype X) (_ : Fintype ι) (_ : Fintype b) (_ : DecidableEq ι)
      (_ : Nontrivial X) (_ : Nontrivial ι) (_ : Nontrivial b)
      (g : X → ι) (B : Matrix X b ℝ),
      ∀ r k lam₁ lam₂ m n : ℕ, ¬ IsGroupDivisibleDesign g B r k lam₁ lam₂ m n := by
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun x j ↦ if x = (0, 0) ∧ j = (0, 0) then 1 else 0
  refine ⟨Fin 2 × Fin 2, Fin 2, Fin 2 × Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Prod.fst, B, ?_⟩
  intro r k lam₁ lam₂ m n h
  have h0 := h.row_sum (0, 0)
  have h1 := h.row_sum (0, 1)
  have hv0 : ∑ j : Fin 2 × Fin 2, B (0, 0) j = 1 := by simp [B]
  have hv1 : ∑ j : Fin 2 × Fin 2, B (0, 1) j = 0 := by simp [B]
  linarith

end Witnesses

end BlockDesign
