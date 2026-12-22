/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Reflexive

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Discrete Edge Energy Sums and Homogeneous Sobolev Spaces `D^{1,p}(ℤ^N)`

This module develops infinite nearest-neighbor lattice edge energy sums on $\mathbb{Z}^N$
(`Fin N → ℤ`), discrete $\ell^p$ helpers at real exponents `p`, and the homogeneous discrete
Sobolev space `DiscreteSobolev.LatticeD1p N p hp` ($1 \le p < \infty$), defined as the norm-closure
of
finitely supported functions `(Fin N → ℤ) →₀ ℝ` under the discrete forward-difference embedding
`DiscreteSobolev.latticeFwdDiffCc` into `lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)`.

## Main declarations

- `DiscreteSobolev.latticeEdgeEnergySum`, `DiscreteSobolev.latticeEdgeEnergySum_def`,
  `DiscreteSobolev.summable_latticeEdgeEnergy_iff_fwd`,
  `DiscreteSobolev.latticeEdgeEnergySum_eq_tsum_fwd`:
  symmetrized nearest-neighbor edge sums $\frac{1}{2}\sum_{x}\sum_{y\sim x} f(x, y)$ and their
  equivalence with forward coordinate sums $\sum_{(x,i)} f(x, x + e_i)$ for nonnegative symmetric
  kernels.
- `DiscreteSobolev.memℓp_iff_summable_rpow`, `DiscreteSobolev.norm_lp_rpow_eq_tsum`,
  `DiscreteSobolev.memℓp_of_le_exponent`, `DiscreteSobolev.norm_lp_le_of_le_exponent`: discrete `lp`
  characterization, `p`-th power norm sum, and exponent-monotonicity embeddings at real exponents.
- `DiscreteSobolev.latticeD1pNorm`, `DiscreteSobolev.latticeFwdDiffCc`,
  `DiscreteSobolev.norm_latticeFwdDiffCc_eq`,
  `DiscreteSobolev.injective_latticeFwdDiffCc`: homogeneous $D^{1,p}(\mathbb{Z}^N)$ norm and
  injective
  forward-difference linear map on finitely supported functions for `1 ≤ N`.
- `DiscreteSobolev.latticeD1pSubmodule`, `DiscreteSobolev.LatticeD1p`,
  `DiscreteSobolev.surjective_inclusionInDoubleDual_latticeD1p`: closed-submodule realization of
  $D^{1,p}(\mathbb{Z}^N)$, Banach completeness (`CompleteSpace`), Hilbert space structure at `p = 2`
  (`InnerProductSpace`), and reflexivity for `1 < p`.
- `DiscreteSobolev.LatticeD1p.ofCc`, `DiscreteSobolev.LatticeD1p.denseRange_ofCc`,
  `DiscreteSobolev.LatticeD1p.fwdVal`, `DiscreteSobolev.LatticeD1p.edgeDiff`,
  `DiscreteSobolev.LatticeD1p.abs_fwdVal_le_norm`,
  `DiscreteSobolev.LatticeD1p.abs_edgeDiff_le_norm`: dense
  embedding of $C_c(\mathbb{Z}^N)$, canonical forward and symmetric edge gradients on
  `LatticeD1p`, pointwise gradient bounds, and a concrete non-vacuity witness at `N = 3, p = 2`.

## References

* Chao Ji, Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal functions on the
  lattice graph $\mathbb Z^N$*, arXiv:2609.18142 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace DiscreteSobolev

open TauCeti

/-! ### Lattice edge sums -/

section LatticeEdgeEnergy

/-- Sum of `g y` over the `2 * N` nearest neighbors `y ∈ SimpleGraph.intLatticeNeighbors x` splits
into forward and backward coordinate shifts `x ± e_i`. -/
lemma sum_intLatticeNeighbors {α : Type*} [AddCommMonoid α] {N : ℕ}
    (x : Fin N → ℤ) (g : (Fin N → ℤ) → α) :
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, g y =
      (∑ i : Fin N, g (x + Pi.single i (1 : ℤ))) +
        ∑ i : Fin N, g (x - Pi.single i (1 : ℤ)) := by
  have hinj₁ : Function.Injective (fun i : Fin N ↦ x + Pi.single i (1 : ℤ)) := fun i j h ↦
    (Prod.mk.inj
      (PaperLib.DiscreteBox.lattice_neighbor_injective x (a₁ := (i, true)) (a₂ := (j, true)) h)).1
  have hinj₂ : Function.Injective (fun i : Fin N ↦ x - Pi.single i (1 : ℤ)) := fun i j h ↦
    (Prod.mk.inj
      (PaperLib.DiscreteBox.lattice_neighbor_injective x (a₁ := (i, false)) (a₂ := (j, false)) h)).1
  have hdisj : Disjoint (Finset.univ.image fun i : Fin N ↦ x + Pi.single i (1 : ℤ))
      (Finset.univ.image fun i : Fin N ↦ x - Pi.single i (1 : ℤ)) := by
    rw [Finset.disjoint_left]
    rintro y hy₁ hy₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hy₂
    exact Bool.noConfusion (Prod.mk.inj
      (PaperLib.DiscreteBox.lattice_neighbor_injective x (a₁ := (j, false)) (a₂ :=
        (i, true)) hEq)).2
  rw [SimpleGraph.intLatticeNeighbors_def]
  simp only [Combinatorics.Grid.intAxisPoint_def]
  rw [Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ h ↦ hinj₁ h),
    Finset.sum_image (fun i _ j _ h ↦ hinj₂ h)]

/-- Symmetrized nearest-neighbor lattice edge energy sum
`1 / 2 * ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y`.
Defaults to `0` when the vertex sum is not summable. -/
noncomputable def latticeEdgeEnergySum (N : ℕ)
    (f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y

/-- Definitional unfolding of `DiscreteSobolev.latticeEdgeEnergySum`. -/
lemma latticeEdgeEnergySum_def (N : ℕ) (f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ) :
    latticeEdgeEnergySum N f =
      (1 / 2 : ℝ) * ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y :=
  rfl

/-- `latticeEdgeEnergySum` vanishes on the zero kernel. -/
@[simp]
lemma latticeEdgeEnergySum_zero (N : ℕ) :
    latticeEdgeEnergySum N (fun _ _ ↦ (0 : ℝ)) = 0 := by
  simp [latticeEdgeEnergySum_def]

/-- Nonnegativity of `latticeEdgeEnergySum` for nonnegative kernels. -/
lemma latticeEdgeEnergySum_nonneg {N : ℕ} {f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hf : ∀ x y, 0 ≤ f x y) : 0 ≤ latticeEdgeEnergySum N f := by
  rw [latticeEdgeEnergySum_def]
  refine mul_nonneg (by norm_num) (tsum_nonneg fun x ↦ Finset.sum_nonneg fun y _ ↦ hf x y)

/-- Congruence of `latticeEdgeEnergySum` for kernels agreeing on adjacent lattice pairs. -/
lemma latticeEdgeEnergySum_congr {N : ℕ} {f g : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (h : ∀ x y, (SimpleGraph.intLatticeGraph N).Adj x y → f x y = g x y) :
    latticeEdgeEnergySum N f = latticeEdgeEnergySum N g := by
  rw [latticeEdgeEnergySum_def, latticeEdgeEnergySum_def]
  congr 1
  refine tsum_congr fun x ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  exact h x y (SimpleGraph.mem_intLatticeNeighbors.mp hy)

/-- Additivity of `latticeEdgeEnergySum` under vertex-sum summability of both summands. -/
lemma latticeEdgeEnergySum_add {N : ℕ} {f g : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hf : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y)
    (hg : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, g x y) :
    latticeEdgeEnergySum N (fun x y ↦ f x y + g x y) =
      latticeEdgeEnergySum N f + latticeEdgeEnergySum N g := by
  simp only [latticeEdgeEnergySum_def, Finset.sum_add_distrib]
  rw [hf.tsum_add hg, mul_add]

/-- Negation pulls out of `latticeEdgeEnergySum`. -/
@[simp]
lemma latticeEdgeEnergySum_neg (N : ℕ) (f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ) :
    latticeEdgeEnergySum N (fun x y ↦ -f x y) = -latticeEdgeEnergySum N f := by
  simp only [latticeEdgeEnergySum_def, Finset.sum_neg_distrib, tsum_neg, mul_neg]

/-- Subtraction pulls out of `latticeEdgeEnergySum` under vertex-sum summability. -/
lemma latticeEdgeEnergySum_sub {N : ℕ} {f g : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hf : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y)
    (hg : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, g x y) :
    latticeEdgeEnergySum N (fun x y ↦ f x y - g x y) =
      latticeEdgeEnergySum N f - latticeEdgeEnergySum N g := by
  have hg' : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (-g x y) := by
    simpa only [Finset.sum_neg_distrib] using hg.neg
  simp only [sub_eq_add_neg]
  rw [latticeEdgeEnergySum_add hf hg', latticeEdgeEnergySum_neg]

/-- Scalar multiplication pulls out of `latticeEdgeEnergySum`. -/
lemma latticeEdgeEnergySum_mul_left (N : ℕ) (c : ℝ) (f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ) :
    latticeEdgeEnergySum N (fun x y ↦ c * f x y) = c * latticeEdgeEnergySum N f := by
  simp only [latticeEdgeEnergySum_def, ← Finset.mul_sum, tsum_mul_left]
  ring

/-- Monotonicity of `latticeEdgeEnergySum` under pointwise domination and summability. -/
lemma latticeEdgeEnergySum_mono {N : ℕ} {f g : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hfg : ∀ x y, (SimpleGraph.intLatticeGraph N).Adj x y → f x y ≤ g x y)
    (hf : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y)
    (hg : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, g x y) :
    latticeEdgeEnergySum N f ≤ latticeEdgeEnergySum N g := by
  rw [latticeEdgeEnergySum_def, latticeEdgeEnergySum_def]
  refine mul_le_mul_of_nonneg_left (hf.tsum_le_tsum (fun x ↦ Finset.sum_le_sum fun y hy ↦ ?_) hg)
    (by norm_num)
  exact hfg x y (SimpleGraph.mem_intLatticeNeighbors.mp hy)

/-- Monotonicity of `latticeEdgeEnergySum` for nonnegative kernels bounded by a summable kernel. -/
lemma latticeEdgeEnergySum_mono_of_nonneg {N : ℕ} {f g : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y)
    (hfg : ∀ x y, (SimpleGraph.intLatticeGraph N).Adj x y → f x y ≤ g x y)
    (hg : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, g x y) :
    latticeEdgeEnergySum N f ≤ latticeEdgeEnergySum N g := by
  have hf : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y := by
    refine hg.of_nonneg_of_le (fun x ↦ Finset.sum_nonneg fun y _ ↦ hf0 x y) fun x ↦ ?_
    exact Finset.sum_le_sum fun y hy ↦ hfg x y (SimpleGraph.mem_intLatticeNeighbors.mp hy)
  exact latticeEdgeEnergySum_mono hfg hf hg

/-- Vertex-sum summability for kernels whose neighbor sums vanish outside a finite vertex set. -/
lemma summable_latticeEdgeEnergy_of_support {N : ℕ} {f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (s : Finset (Fin N → ℤ))
    (hs : ∀ x ∉ s, ∀ y ∈ SimpleGraph.intLatticeNeighbors x, f x y = 0) :
    Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y := by
  refine summable_of_ne_finset_zero (s := s) fun x hx ↦ ?_
  exact Finset.sum_eq_zero fun y hy ↦ hs x hx y hy

/-- Finite-sum evaluation of `latticeEdgeEnergySum` when neighbor sums vanish outside `s`. -/
lemma latticeEdgeEnergySum_eq_sum_of_support {N : ℕ} {f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (s : Finset (Fin N → ℤ))
    (hs : ∀ x ∉ s, ∀ y ∈ SimpleGraph.intLatticeNeighbors x, f x y = 0) :
    latticeEdgeEnergySum N f =
      (1 / 2 : ℝ) * ∑ x ∈ s, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y := by
  rw [latticeEdgeEnergySum_def, tsum_eq_sum (s := s)]
  intro x hx
  exact Finset.sum_eq_zero fun y hy ↦ hs x hx y hy

/-- For any finitely supported function `u : (Fin N → ℤ) →₀ ℝ` and real exponent `p ≠ 0`,
the edge energy kernel `(x, y) ↦ |u y - u x| ^ p` has finite support on vertices and hence
is summable in `latticeEdgeEnergySum`. -/
lemma summable_latticeEdgeEnergy_sub_of_finsupp {N : ℕ} (u : (Fin N → ℤ) →₀ ℝ)
    {p : ℝ} (hp : p ≠ 0) :
    Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p := by
  let S : Finset (Fin N → ℤ) :=
    u.support ∪ u.support.biUnion SimpleGraph.intLatticeNeighbors
  refine summable_latticeEdgeEnergy_of_support S fun x hx y hy ↦ ?_
  have hx0 : u x = 0 := Finsupp.notMem_support_iff.mp fun hxs ↦
    hx (Finset.mem_union_left _ hxs)
  have hy0 : u y = 0 := Finsupp.notMem_support_iff.mp fun hys ↦
    hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hys,
      SimpleGraph.mem_intLatticeNeighbors.mpr (SimpleGraph.mem_intLatticeNeighbors.mp hy).symm⟩))
  simp [hx0, hy0, Real.zero_rpow hp]

private lemma sum_intLatticeNeighbors_symm {N : ℕ} {f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hfsym : ∀ x y, f x y = f y x) (x : Fin N → ℤ) :
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y =
      (∑ i : Fin N, f x (x + Pi.single i (1 : ℤ))) +
        ∑ i : Fin N, f (x - Pi.single i (1 : ℤ))
          ((x - Pi.single i (1 : ℤ)) + Pi.single i (1 : ℤ)) := by
  rw [sum_intLatticeNeighbors]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_add_cancel, hfsym]

/-- For a nonnegative symmetric kernel `f`, the vertex-grouped lattice edge energy sum is summable
if and only if the forward-edge family `(x, i) ↦ f x (x + e_i)` is summable on
`(Fin N → ℤ) × Fin N`. -/
theorem summable_latticeEdgeEnergy_iff_fwd {N : ℕ} {f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) (hfsym : ∀ x y, f x y = f y x) :
    Summable (fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y) ↔
      Summable (fun q : (Fin N → ℤ) × Fin N ↦ f q.1 (q.1 + Pi.single q.2 (1 : ℤ))) := by
  let F : (Fin N → ℤ) → Fin N → ℝ := fun x i ↦ f x (x + Pi.single i (1 : ℤ))
  let φ : Fin N → (Fin N → ℤ) ≃ (Fin N → ℤ) := fun i ↦
    { toFun := fun x ↦ x - Pi.single i (1 : ℤ), invFun := fun x ↦ x + Pi.single i (1 : ℤ),
      left_inv := fun x ↦ sub_add_cancel x _, right_inv := fun x ↦ add_sub_cancel_right x _ }
  have hsplit : (fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y) =
      fun x ↦ (∑ i : Fin N, F x i) + ∑ i : Fin N, F (φ i x) i :=
    funext fun x ↦ sum_intLatticeNeighbors_symm hfsym x
  rw [hsplit]
  constructor
  · intro hg
    have hi : ∀ i : Fin N, Summable (fun x ↦ F x i) := by
      intro i
      refine hg.of_nonneg_of_le (fun x ↦ hf0 _ _) fun x ↦ ?_
      have hterm : F x i ≤ ∑ j : Fin N, F x j :=
        Finset.single_le_sum (f := fun j ↦ F x j) (fun j _ ↦ hf0 _ _) (Finset.mem_univ i)
      have hbwd_nonneg : 0 ≤ ∑ j : Fin N, F (φ j x) j :=
        Finset.sum_nonneg fun j _ ↦ hf0 _ _
      linarith
    refine (Equiv.prodComm (Fin N) (Fin N → ℤ)).summable_iff.mp ?_
    change Summable fun q : Fin N × (Fin N → ℤ) ↦ F q.2 q.1
    rw [summable_prod_of_nonneg (fun _ ↦ hf0 _ _)]
    exact ⟨hi, ⟨_, hasSum_fintype _⟩⟩
  · intro hfwd
    have hi : ∀ i : Fin N, Summable (fun x ↦ F x i) := fun i ↦
      hfwd.comp_injective fun x y hxy ↦ (Prod.mk.inj hxy).1
    exact (summable_sum fun i _ ↦ hi i).add (summable_sum fun i _ ↦ ((φ i).summable_iff).mpr (hi i))

/-- For a nonnegative symmetric kernel `f`, the symmetrized nearest-neighbor sum
`latticeEdgeEnergySum N f` equals the forward-coordinate sum
`∑' q : (Fin N → ℤ) × Fin N, f q.1 (q.1 + e_{q.2})`. -/
theorem latticeEdgeEnergySum_eq_tsum_fwd {N : ℕ} {f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) (hfsym : ∀ x y, f x y = f y x) :
    latticeEdgeEnergySum N f =
      ∑' q : (Fin N → ℤ) × Fin N, f q.1 (q.1 + Pi.single q.2 (1 : ℤ)) := by
  by_cases hsum :
      Summable (fun q : (Fin N → ℤ) × Fin N ↦ f q.1 (q.1 + Pi.single q.2 (1 : ℤ)))
  · have hsum_x : ∀ i : Fin N, Summable (fun x : Fin N → ℤ ↦ f x (x + Pi.single i (1 : ℤ))) :=
      fun i ↦ hsum.comp_injective fun x y hxy ↦ (Prod.mk.inj hxy).1
    let φ : Fin N → (Fin N → ℤ) ≃ (Fin N → ℤ) := fun i ↦
      { toFun := fun x ↦ x - Pi.single i (1 : ℤ), invFun := fun x ↦ x + Pi.single i (1 : ℤ),
        left_inv := fun x ↦ sub_add_cancel x _, right_inv := fun x ↦ add_sub_cancel_right x _ }
    have hsum_b : ∀ i : Fin N,
        Summable (fun x : Fin N → ℤ ↦ f (φ i x) (φ i x + Pi.single i (1 : ℤ))) :=
      fun i ↦ ((φ i).summable_iff).mpr (hsum_x i)
    have hsplit : (fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y) =
        fun x ↦ (∑ i : Fin N, f x (x + Pi.single i (1 : ℤ))) +
          ∑ i : Fin N, f (φ i x) (φ i x + Pi.single i (1 : ℤ)) :=
      funext fun x ↦ sum_intLatticeNeighbors_symm hfsym x
    have htsum_bwd :
        (∑' x : Fin N → ℤ, ∑ i : Fin N, f (φ i x) (φ i x + Pi.single i (1 : ℤ))) =
          ∑' x : Fin N → ℤ, ∑ i : Fin N, f x (x + Pi.single i (1 : ℤ)) := by
      rw [Summable.tsum_finsetSum (fun i _ ↦ hsum_b i),
        Summable.tsum_finsetSum (fun i _ ↦ hsum_x i)]
      exact Finset.sum_congr rfl fun i _ ↦ (φ i).tsum_eq fun x ↦ f x (x + Pi.single i (1 : ℤ))
    have htsum_prod :
        (∑' q : (Fin N → ℤ) × Fin N, f q.1 (q.1 + Pi.single q.2 (1 : ℤ))) =
          ∑' x : Fin N → ℤ, ∑ i : Fin N, f x (x + Pi.single i (1 : ℤ)) := by
      rw [hsum.tsum_prod' fun x ↦ hsum.prod_factor x]
      exact tsum_congr fun x ↦ tsum_fintype _
    rw [latticeEdgeEnergySum_def, hsplit,
      (summable_sum fun i _ ↦ hsum_x i).tsum_add (summable_sum fun i _ ↦ hsum_b i),
      htsum_bwd, htsum_prod]
    ring
  · have hnot : ¬ Summable (fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y) :=
      mt (summable_latticeEdgeEnergy_iff_fwd hf0 hfsym).mp hsum
    rw [latticeEdgeEnergySum_def, tsum_eq_zero_of_not_summable hnot,
      tsum_eq_zero_of_not_summable hsum, mul_zero]

end LatticeEdgeEnergy

/-! ### Discrete `lp` helpers at real exponents -/

section DiscreteLpHelpers

/-- A real-valued function `u : ι → ℝ` lies in `ℓ^p` (`Memℓp u (ENNReal.ofReal p)`) for `0 < p`
if and only if `x ↦ |u x| ^ p` is summable. -/
theorem memℓp_iff_summable_rpow {ι : Type*} {p : ℝ} (hp : 0 < p) (u : ι → ℝ) :
    Memℓp u (ENNReal.ofReal p) ↔ Summable (fun x ↦ |u x| ^ p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp.le]
    exact hp
  rw [memℓp_gen_iff hp']
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs]

/-- For `1 ≤ p`, the `p`-th power of the `lp` norm of `u : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)`
equals `∑' x, |u x| ^ p`. -/
theorem norm_lp_rpow_eq_tsum {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    (u : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)) :
    ‖u‖ ^ p = ∑' x, |u x| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hp0
  simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using lp.norm_rpow_eq_tsum hp' u

/-- Exponent inclusion for `Memℓp`: if `1 ≤ r ≤ s`, then `Memℓp u (ENNReal.ofReal r)` implies
`Memℓp u (ENNReal.ofReal s)`. -/
theorem memℓp_of_le_exponent {ι : Type*} {r s : ℝ} (_hr : 1 ≤ r) (hrs : r ≤ s)
    {u : ι → ℝ} (hu : Memℓp u (ENNReal.ofReal r)) : Memℓp u (ENNReal.ofReal s) :=
  hu.of_exponent_ge (ENNReal.ofReal_le_ofReal hrs)

/-- Monotonicity of discrete `ℓ^p` norms with respect to the exponent (`1 ≤ r ≤ s`):
if `u ∈ ℓ^r` and `v ∈ ℓ^s` agree pointwise, then `‖v‖ ≤ ‖u‖`. -/
theorem norm_lp_le_of_le_exponent {ι : Type*} {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s)
    {u : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal r)} {v : lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal s)}
    (huv : ∀ i, v i = u i) : ‖v‖ ≤ ‖u‖ := by
  have hr0 : ENNReal.ofReal r ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hr)).ne'
  exact lp.norm_le_norm_of_exponent_le hr0 (ENNReal.ofReal_le_ofReal hrs) fun i ↦ by rw [huv i]

end DiscreteLpHelpers

/-! ### Homogeneous discrete Sobolev space `D^{1,p}(ℤ^N)` -/

section LatticeD1pSpace

/-- Homogeneous discrete Sobolev seminorm/norm of `u : (Fin N → ℤ) → ℝ`:
`(latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) ^ (1 / p)`.
Defaults to `0` when the edge energy sum is not summable. -/
noncomputable def latticeD1pNorm (N : ℕ) (p : ℝ) (u : (Fin N → ℤ) → ℝ) : ℝ :=
  (latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) ^ (1 / p)

/-- Definitional unfolding of `DiscreteSobolev.latticeD1pNorm`. -/
lemma latticeD1pNorm_def (N : ℕ) (p : ℝ) (u : (Fin N → ℤ) → ℝ) :
    latticeD1pNorm N p u = (latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) ^ (1 / p) :=
  rfl

/-- Nonnegativity of `latticeD1pNorm`. -/
lemma latticeD1pNorm_nonneg (N : ℕ) (p : ℝ) (u : (Fin N → ℤ) → ℝ) :
    0 ≤ latticeD1pNorm N p u := by
  rw [latticeD1pNorm_def]
  exact Real.rpow_nonneg
    (latticeEdgeEnergySum_nonneg fun x y ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- For `0 < p`, `latticeD1pNorm N p u ^ p` equals the edge energy sum of `|u y - u x| ^ p`. -/
lemma latticeD1pNorm_rpow_eq {N : ℕ} {p : ℝ} (hp : 0 < p) (u : (Fin N → ℤ) → ℝ) :
    latticeD1pNorm N p u ^ p = latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p) := by
  have he : 0 ≤ latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p) :=
    latticeEdgeEnergySum_nonneg fun x y ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [latticeD1pNorm_def, ← Real.rpow_mul he, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Expresses `latticeD1pNorm N p u` via `PaperLib.DiscreteBox.edgeDiff u (x, y)`. -/
lemma latticeD1pNorm_eq_edgeDiff (N : ℕ) (p : ℝ) (u : (Fin N → ℤ) → ℝ) :
    latticeD1pNorm N p u =
      (latticeEdgeEnergySum N (fun x y ↦ |PaperLib.DiscreteBox.edgeDiff u (x,
        y)| ^ p)) ^ (1 / p) := by
  simp only [latticeD1pNorm_def, PaperLib.DiscreteBox.edgeDiff_pair]

/-- Expresses `latticeD1pNorm N p u ^ p` (`0 < p`) via the forward-difference sum over
`(Fin N → ℤ) × Fin N`. -/
lemma latticeD1pNorm_rpow_eq_tsum_fwd {N : ℕ} {p : ℝ} (hp : 0 < p) (u : (Fin N → ℤ) → ℝ) :
    latticeD1pNorm N p u ^ p =
      ∑' q : (Fin N → ℤ) × Fin N, |PaperLib.DiscreteBox.fwdDiff q.2 u q.1| ^ p := by
  rw [latticeD1pNorm_rpow_eq hp]
  have hsym : ∀ x y : Fin N → ℤ, |u y - u x| ^ p = |u x - u y| ^ p :=
    fun x y ↦ by rw [abs_sub_comm]
  rw [latticeEdgeEnergySum_eq_tsum_fwd (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsym]
  rfl

lemma memℓp_fwdDiff_of_finsupp (N : ℕ) (p : ℝ) (φ : (Fin N → ℤ) →₀ ℝ) :
    Memℓp (fun q : (Fin N → ℤ) × Fin N ↦ PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin N → ℤ) → ℝ) q.1)
      (ENNReal.ofReal p) := by
  refine (memℓp_zero ?_).of_exponent_ge bot_le
  let S : Finset ((Fin N → ℤ) × Fin N) :=
    (φ.support ∪ φ.support.biUnion SimpleGraph.intLatticeNeighbors) ×ˢ Finset.univ
  refine S.finite_toSet.subset ?_
  rintro ⟨x, i⟩ hne
  rw [Finset.mem_coe, Finset.mem_product]
  refine ⟨?_, Finset.mem_univ i⟩
  by_contra hnot
  have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun hx ↦ hnot (Finset.mem_union_left _ hx)
  have hadj : x ∈ SimpleGraph.intLatticeNeighbors (x + Pi.single i (1 : ℤ)) := by
    rw [SimpleGraph.mem_intLatticeNeighbors, ← SimpleGraph.mem_intLatticeNeighbors,
      SimpleGraph.intLatticeNeighbors_def]
    simp only [Combinatorics.Grid.intAxisPoint_def]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, by rw [add_sub_cancel_right]⟩)
  have hxp0 : φ (x + Pi.single i (1 : ℤ)) = 0 := Finsupp.notMem_support_iff.mp fun hxp ↦
    hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hxp, hadj⟩))
  exact hne (by simp [PaperLib.DiscreteBox.fwdDiff_def, hx0, hxp0])

/-- Forward-difference linear embedding from finitely supported lattice functions
`(Fin N → ℤ) →₀ ℝ` into `lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)`. -/
noncomputable def latticeFwdDiffCc (N : ℕ) (p : ℝ) (_hp : 1 ≤ p) :
    ((Fin N → ℤ) →₀ ℝ) →ₗ[ℝ] lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p) where
  toFun φ := ⟨fun q ↦ PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin N → ℤ) → ℝ) q.1,
    memℓp_fwdDiff_of_finsupp N p φ⟩
  map_add' φ ψ := by
    ext ⟨x, i⟩
    simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk, PaperLib.DiscreteBox.fwdDiff_def]
    ring
  map_smul' c φ := by
    ext ⟨x, i⟩
    simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, lp.coe_mk, smul_eq_mul,
      PaperLib.DiscreteBox.fwdDiff_def]
    ring

/-- Definitional unfolding of `DiscreteSobolev.latticeFwdDiffCc` at a pair `(x, i)`. -/
@[simp, grind =]
lemma latticeFwdDiffCc_apply (N : ℕ) (p : ℝ) (hp : 1 ≤ p) (φ : (Fin N → ℤ) →₀ ℝ)
    (q : (Fin N → ℤ) × Fin N) :
    latticeFwdDiffCc N p hp φ q = PaperLib.DiscreteBox.fwdDiff q.2 (φ : (Fin N → ℤ) → ℝ) q.1 :=
  rfl

/-- The `lp` norm of `latticeFwdDiffCc N p hp φ` equals `latticeD1pNorm N p φ`. -/
theorem norm_latticeFwdDiffCc_eq (N : ℕ) (p : ℝ) (hp : 1 ≤ p) (φ : (Fin N → ℤ) →₀ ℝ) :
    ‖latticeFwdDiffCc N p hp φ‖ = latticeD1pNorm N p φ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlhs : 0 ≤ ‖latticeFwdDiffCc N p hp φ‖ := lp.norm_nonneg' _
  have hrhs : 0 ≤ latticeD1pNorm N p φ := latticeD1pNorm_nonneg N p φ
  refine Real.rpow_left_injOn hp0.ne' hlhs hrhs ?_
  dsimp only
  rw [norm_lp_rpow_eq_tsum hp, latticeD1pNorm_rpow_eq_tsum_fwd hp0]
  rfl

/-- For `1 ≤ N`, `latticeFwdDiffCc N p hp` is injective: any finitely supported function on the
connected infinite lattice `Fin N → ℤ` with vanishing forward differences is identically zero. -/
theorem injective_latticeFwdDiffCc {N : ℕ} (hN : 1 ≤ N) (p : ℝ) (hp : 1 ≤ p) :
    Function.Injective (latticeFwdDiffCc N p hp) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have hadj : ∀ x y : Fin N → ℤ, (SimpleGraph.intLatticeGraph N).Adj x y → φ x = φ y := by
    intro x y hxy
    rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def] at hxy
    simp only [Combinatorics.Grid.intAxisPoint_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hxy
    rcases hxy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : latticeFwdDiffCc N p hp φ (x, i) = 0 := by rw [hφ]; rfl
      rw [latticeFwdDiffCc_apply, PaperLib.DiscreteBox.fwdDiff_def, sub_eq_zero] at hi
      exact hi.symm
    · have hi : latticeFwdDiffCc N p hp φ (x - Pi.single i (1 : ℤ), i) = 0 := by
        rw [hφ]; rfl
      rw [latticeFwdDiffCc_apply, PaperLib.DiscreteBox.fwdDiff_def, sub_add_cancel,
        sub_eq_zero] at hi
      exact hi
  have hconst : ∀ x y : Fin N → ℤ, φ x = φ y := by
    intro x y
    obtain ⟨w⟩ := (SimpleGraph.connected_intLatticeGraph N) x y
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj a b hab).trans ih
  have hinf : Infinite (Fin N → ℤ) := by
    let i0 : Fin N := ⟨0, hN⟩
    refine Infinite.of_injective (fun k : ℤ ↦ Pi.single i0 k) fun a b hab ↦ ?_
    simpa [i0] using congr_fun hab i0
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset φ.support
  have hx0_val : φ x₀ = 0 := Finsupp.notMem_support_iff.mp hx₀
  ext x
  exact (hconst x x₀).trans hx0_val

/-- The closed submodule of `lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)` spanned
by the forward-difference image of finitely supported lattice functions. -/
noncomputable def latticeD1pSubmodule (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    @ClosedSubmodule ℝ (lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))
      _ _ (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _
            (lp.normedAddCommGroup (E := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)
              (p := ENNReal.ofReal p) (hp := ⟨ENNReal.one_le_ofReal.mpr hp⟩)))))) _ :=
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  (LinearMap.range (latticeFwdDiffCc N p hp)).closure

/-- The homogeneous discrete Sobolev space `D^{1,p}(ℤ^N)` (`1 ≤ p`), realized as the underlying
submodule of `DiscreteSobolev.latticeD1pSubmodule`. -/
noncomputable abbrev LatticeD1p (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :=
  @ClosedSubmodule.toSubmodule ℝ _ _ _
    (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
      (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _
          (lp.normedAddCommGroup (E := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)
            (p := ENNReal.ofReal p) (hp := ⟨ENNReal.one_le_ofReal.mpr hp⟩)))))) _
    (latticeD1pSubmodule N p hp)

/-- Normed additive commutative group structure on `LatticeD1p N p hp` induced from `lp`. -/
noncomputable instance (priority := 50) instNormedAddCommGroupLatticeD1p
    (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    NormedAddCommGroup (LatticeD1p N p hp) :=
  @AddSubgroupClass.normedAddCommGroup _
    (lp.normedAddCommGroup (E := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)
      (p := ENNReal.ofReal p) (hp := ⟨ENNReal.one_le_ofReal.mpr hp⟩))
    _ _ _ (LatticeD1p N p hp)

/-- Real normed space structure on `LatticeD1p N p hp` induced from `lp`. -/
noncomputable instance (priority := 50) instNormedSpaceLatticeD1p
    (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    NormedSpace ℝ (LatticeD1p N p hp) where
  __ := (inferInstance : Module ℝ (LatticeD1p N p hp))
  norm_smul_le c u := by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    exact norm_smul_le c (u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))

/-- `LatticeD1p N p hp` is a Banach space (`CompleteSpace`). -/
instance (priority := 50) instCompleteSpaceLatticeD1p (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    CompleteSpace (LatticeD1p N p hp) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  rw [Metric.cauchySeq_iff] at hF
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hF' : CauchySeq (fun n ↦ (F n :
      lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))) :=
    Metric.cauchySeq_iff.mpr hF
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hF'
  have hx_mem : x ∈ LatticeD1p N p hp :=
    (@ClosedSubmodule.isClosed _ _ _ _ _ _ (latticeD1pSubmodule N p hp)).mem_of_tendsto hx
      (Filter.Eventually.of_forall fun n ↦ (F n).property)
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  exact hx

/-- Transport from `lp ... (ENNReal.ofReal 2)` to `lp ... 2` via `ENNReal.ofReal 2 = 2`. -/
private lemma norm_toLpTwo {N : ℕ}
    (f : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal 2)) :
    ‖(⟨f, by simpa only [ENNReal.ofReal_ofNat] using f.memℓp⟩ :
        lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) 2)‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp)]
  simp only [lp.coe_mk, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]

/-- Inner product space (hence Hilbert space) structure on `LatticeD1p N 2 _` via
`ENNReal.ofReal 2 = 2`. -/
noncomputable instance (priority := 50) instInnerProductSpaceLatticeD1p (N : ℕ) :
    InnerProductSpace ℝ (LatticeD1p N 2 (by norm_num)) where
  toNormedSpace := instNormedSpaceLatticeD1p N 2 (by norm_num)
  inner u v :=
    (lp.instInnerProductSpace (𝕜 := ℝ) (G := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)).inner
      ⟨u.val, by simpa only [ENNReal.ofReal_ofNat] using u.val.memℓp⟩
      ⟨v.val, by simpa only [ENNReal.ofReal_ofNat] using v.val.memℓp⟩
  norm_sq_eq_re_inner u := by
    have h : ‖u‖ = ‖(⟨u.val, by simpa only [ENNReal.ofReal_ofNat] using u.val.memℓp⟩ :
        lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) 2)‖ := (norm_toLpTwo u.val).symm
    rw [h]
    exact (lp.instInnerProductSpace (𝕜 := ℝ)
      (G := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)).norm_sq_eq_re_inner _
  conj_inner_symm u v := (lp.instInnerProductSpace (𝕜 := ℝ)
    (G := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)).conj_inner_symm
      ⟨u.val, by simpa only [ENNReal.ofReal_ofNat] using u.val.memℓp⟩
      ⟨v.val, by simpa only [ENNReal.ofReal_ofNat] using v.val.memℓp⟩
  add_left u v w := (lp.instInnerProductSpace (𝕜 := ℝ)
    (G := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)).add_left
      ⟨u.val, by simpa only [ENNReal.ofReal_ofNat] using u.val.memℓp⟩
      ⟨v.val, by simpa only [ENNReal.ofReal_ofNat] using v.val.memℓp⟩
      ⟨w.val, by simpa only [ENNReal.ofReal_ofNat] using w.val.memℓp⟩
  smul_left u v r := (lp.instInnerProductSpace (𝕜 := ℝ)
    (G := fun _ : (Fin N → ℤ) × Fin N ↦ ℝ)).smul_left
      ⟨u.val, by simpa only [ENNReal.ofReal_ofNat] using u.val.memℓp⟩
      ⟨v.val, by simpa only [ENNReal.ofReal_ofNat] using v.val.memℓp⟩ r

/-- For `1 < p`, the homogeneous discrete Sobolev space `LatticeD1p N p hp` is reflexive
(inherited from `lp` via Hahn–Banach extension `Submodule.surjective_inclusionInDoubleDual`). -/
theorem surjective_inclusionInDoubleDual_latticeD1p (N : ℕ) (p : ℝ) (hp1 : 1 < p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (LatticeD1p N p hp1.le)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hcl : IsClosed ((LatticeD1p N p hp1.le : Submodule ℝ
      (lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))) :
      Set (lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))) :=
    @ClosedSubmodule.isClosed _ _ _ _ _ _ (latticeD1pSubmodule N p hp1.le)
  have href := Submodule.surjective_inclusionInDoubleDual (LatticeD1p N p hp1.le) hcl
    (lp.surjective_inclusionInDoubleDual (ENNReal.one_lt_ofReal.mpr hp1) ENNReal.ofReal_ne_top)
  let e : (↥(LatticeD1p N p hp1.le)) ≃L[ℝ] (↥(LatticeD1p N p hp1.le)) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := (@Metric.continuous_iff _ _
        ((LatticeD1p N p hp1.le).seminormedAddCommGroup.toPseudoMetricSpace)
        ((instNormedAddCommGroupLatticeD1p N p hp1.le).toPseudoMetricSpace)).mpr
        fun _ ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩,
      continuous_invFun := (@Metric.continuous_iff _ _
        ((instNormedAddCommGroupLatticeD1p N p hp1.le).toPseudoMetricSpace)
        ((LatticeD1p N p hp1.le).seminormedAddCommGroup.toPseudoMetricSpace)).mpr
        fun _ ε hε ↦ ⟨ε, hε, fun _ h ↦ h⟩ }
  exact (@ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff ℝ
    (↥(LatticeD1p N p hp1.le)) (↥(LatticeD1p N p hp1.le)) _
    ((instNormedAddCommGroupLatticeD1p N p hp1.le).toSeminormedAddCommGroup)
    (instNormedSpaceLatticeD1p N p hp1.le) ((LatticeD1p N p hp1.le).seminormedAddCommGroup)
    ((LatticeD1p N p hp1.le).normedSpace) e).mpr href

/-- Canonical linear embedding of finitely supported functions `(Fin N → ℤ) →₀ ℝ` into
`LatticeD1p N p hp`. -/
noncomputable def LatticeD1p.ofCc (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    ((Fin N → ℤ) →₀ ℝ) →ₗ[ℝ] LatticeD1p N p hp :=
  (latticeFwdDiffCc N p hp).codRestrict (LatticeD1p N p hp) fun φ ↦ by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ φ)

/-- The ambient `lp` vector underlying `LatticeD1p.ofCc N p hp φ` is `latticeFwdDiffCc N p hp φ`. -/
@[simp]
lemma LatticeD1p.coe_ofCc (N : ℕ) (p : ℝ) (hp : 1 ≤ p) (φ : (Fin N → ℤ) →₀ ℝ) :
    ((LatticeD1p.ofCc N p hp φ : LatticeD1p N p hp) :
        lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)) =
      latticeFwdDiffCc N p hp φ :=
  rfl

/-- The norm of `LatticeD1p.ofCc N p hp φ` in `LatticeD1p N p hp` equals `latticeD1pNorm N p φ`. -/
lemma LatticeD1p.norm_ofCc_eq (N : ℕ) (p : ℝ) (hp : 1 ≤ p) (φ : (Fin N → ℤ) →₀ ℝ) :
    ‖LatticeD1p.ofCc N p hp φ‖ = latticeD1pNorm N p φ := by
  change ‖latticeFwdDiffCc N p hp φ‖ = latticeD1pNorm N p φ
  exact norm_latticeFwdDiffCc_eq N p hp φ

/-- For `1 ≤ N`, `LatticeD1p.ofCc N p hp` is injective. -/
theorem LatticeD1p.injective_ofCc {N : ℕ} (hN : 1 ≤ N) (p : ℝ) (hp : 1 ≤ p) :
    Function.Injective (LatticeD1p.ofCc N p hp) := fun _ _ h ↦
  injective_latticeFwdDiffCc hN p hp (congrArg Subtype.val h)

private lemma LatticeD1p.mem_closure_range {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    (u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)) ∈
      closure (LinearMap.range (latticeFwdDiffCc N p hp) :
        Set (lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))) :=
  u.property

/-- Finitely supported functions have dense image in `LatticeD1p N p hp`. -/
theorem LatticeD1p.denseRange_ofCc (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    DenseRange (LatticeD1p.ofCc N p hp) := by
  rw [Metric.denseRange_iff]
  intro u ε hε
  have hex : ∃ φ : (Fin N → ℤ) →₀ ℝ, ‖u - LatticeD1p.ofCc N p hp φ‖ < ε := by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (LatticeD1p.mem_closure_range u) ε hε
    obtain ⟨φ, rfl⟩ := hv
    rw [dist_eq_norm] at hdist
    exact ⟨φ, hdist⟩
  obtain ⟨φ, hφ⟩ := hex
  exact ⟨φ, by rwa [dist_eq_norm]⟩

/-- The forward coordinate difference `(u : lp ... ) (x, i)` of `u : LatticeD1p N p hp`. -/
def LatticeD1p.fwdVal {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) : ℝ :=
  (u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)) (x, i)

/-- Definitional unfolding of `DiscreteSobolev.LatticeD1p.fwdVal`. -/
lemma LatticeD1p.fwdVal_def {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal u x i =
      (u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)) (x, i) :=
  rfl

@[simp]
lemma LatticeD1p.fwdVal_zero {N : ℕ} {p : ℝ} {hp : 1 ≤ p} (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal (0 : LatticeD1p N p hp) x i = 0 := rfl

@[simp]
lemma LatticeD1p.fwdVal_add {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u v : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal (u + v) x i = LatticeD1p.fwdVal u x i + LatticeD1p.fwdVal v x i := rfl

@[simp]
lemma LatticeD1p.fwdVal_sub {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u v : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal (u - v) x i = LatticeD1p.fwdVal u x i - LatticeD1p.fwdVal v x i := rfl

@[simp]
lemma LatticeD1p.fwdVal_neg {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal (-u) x i = -LatticeD1p.fwdVal u x i := rfl

@[simp]
lemma LatticeD1p.fwdVal_smul {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (c : ℝ) (u : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal (c • u) x i = c * LatticeD1p.fwdVal u x i := rfl

@[simp, grind =]
lemma LatticeD1p.fwdVal_ofCc (N : ℕ) (p : ℝ) (hp : 1 ≤ p) (φ : (Fin N → ℤ) →₀ ℝ)
    (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.fwdVal (LatticeD1p.ofCc N p hp φ) x i =
      PaperLib.DiscreteBox.fwdDiff i (φ : (Fin N → ℤ) → ℝ) x := rfl

/-- Every forward difference of `u : LatticeD1p N p hp` is bounded by `‖u‖`. -/
theorem LatticeD1p.abs_fwdVal_le_norm {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    |LatticeD1p.fwdVal u x i| ≤ ‖u‖ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  have hcoe : ‖u‖ = ‖(u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := rfl
  rw [hcoe]
  simpa only [LatticeD1p.fwdVal_def, Real.norm_eq_abs] using
    lp.norm_apply_le_norm hp0 (u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)) (x, i)

/-- Oriented nearest-neighbor edge gradient `∇_{xy} u` on `LatticeD1p N p hp`: equals
`LatticeD1p.fwdVal u x i` when `y = x + e_i`, `-LatticeD1p.fwdVal u y i` when `x = y + e_i`,
and `0` for non-adjacent vertices. -/
def LatticeD1p.edgeDiff {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x y : Fin N → ℤ) : ℝ :=
  ∑ i : Fin N,
    ((if y = x + Pi.single i (1 : ℤ) then LatticeD1p.fwdVal u x i else 0) -
      (if x = y + Pi.single i (1 : ℤ) then LatticeD1p.fwdVal u y i else 0))

/-- Definitional unfolding of `DiscreteSobolev.LatticeD1p.edgeDiff`. -/
lemma LatticeD1p.edgeDiff_def {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x y : Fin N → ℤ) :
    LatticeD1p.edgeDiff u x y =
      ∑ i : Fin N,
        ((if y = x + Pi.single i (1 : ℤ) then LatticeD1p.fwdVal u x i else 0) -
          (if x = y + Pi.single i (1 : ℤ) then LatticeD1p.fwdVal u y i else 0)) :=
  rfl

/-- Antisymmetry of `LatticeD1p.edgeDiff`: swapping endpoints negates the edge gradient. -/
lemma LatticeD1p.edgeDiff_swap {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x y : Fin N → ℤ) :
    LatticeD1p.edgeDiff u y x = -LatticeD1p.edgeDiff u x y := by
  simp only [LatticeD1p.edgeDiff_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
lemma LatticeD1p.edgeDiff_self {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x : Fin N → ℤ) :
    LatticeD1p.edgeDiff u x x = 0 := by
  have h := LatticeD1p.edgeDiff_swap u x x
  linarith

@[simp]
lemma LatticeD1p.edgeDiff_zero {N : ℕ} {p : ℝ} {hp : 1 ≤ p} (x y : Fin N → ℤ) :
    LatticeD1p.edgeDiff (0 : LatticeD1p N p hp) x y = 0 := by
  rw [LatticeD1p.edgeDiff_def]
  simp

@[simp]
lemma LatticeD1p.edgeDiff_add {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u v : LatticeD1p N p hp) (x y : Fin N → ℤ) :
    LatticeD1p.edgeDiff (u + v) x y =
      LatticeD1p.edgeDiff u x y + LatticeD1p.edgeDiff v x y := by
  simp only [LatticeD1p.edgeDiff_def, LatticeD1p.fwdVal_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp]
lemma LatticeD1p.edgeDiff_sub {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u v : LatticeD1p N p hp) (x y : Fin N → ℤ) :
    LatticeD1p.edgeDiff (u - v) x y =
      LatticeD1p.edgeDiff u x y - LatticeD1p.edgeDiff v x y := by
  simp only [LatticeD1p.edgeDiff_def, LatticeD1p.fwdVal_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp]
lemma LatticeD1p.edgeDiff_neg {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x y : Fin N → ℤ) :
    LatticeD1p.edgeDiff (-u) x y = -LatticeD1p.edgeDiff u x y := by
  simp only [LatticeD1p.edgeDiff_def, LatticeD1p.fwdVal_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp]
lemma LatticeD1p.edgeDiff_smul {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (c : ℝ) (u : LatticeD1p N p hp) (x y : Fin N → ℤ) :
    LatticeD1p.edgeDiff (c • u) x y = c * LatticeD1p.edgeDiff u x y := by
  simp only [LatticeD1p.edgeDiff_def, LatticeD1p.fwdVal_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- On a forward lattice edge `(x, x + e_i)`, `LatticeD1p.edgeDiff` agrees with
`LatticeD1p.fwdVal u x i`. -/
@[simp, grind =]
lemma LatticeD1p.edgeDiff_add_single {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.edgeDiff u x (x + Pi.single i (1 : ℤ)) = LatticeD1p.fwdVal u x i := by
  rw [LatticeD1p.edgeDiff_def, Finset.sum_eq_single i]
  · have hne : x ≠ x + Pi.single i (1 : ℤ) + Pi.single i (1 : ℤ) := fun hEq ↦ by
      have h' := congr_fun hEq i
      simp only [Pi.add_apply, Pi.single_eq_same] at h'
      omega
    simp [hne]
  · intro j _ hji
    have h1 : x + Pi.single i (1 : ℤ) ≠ x + Pi.single j (1 : ℤ) := fun hEq ↦ by
      have hp' := PaperLib.DiscreteBox.lattice_neighbor_injective x
        (a₁ := (i, true)) (a₂ := (j, true)) hEq
      exact hji (Prod.mk.inj hp').1.symm
    have h2 : x ≠ x + Pi.single i (1 : ℤ) + Pi.single j (1 : ℤ) := fun hEq ↦ by
      have h' := congr_fun hEq i
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hji)] at h'
      omega
    simp [h1, h2]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- On a backward lattice edge `(x, x - e_i)`, `LatticeD1p.edgeDiff` equals
`-LatticeD1p.fwdVal u (x - e_i) i`. -/
@[simp, grind =]
lemma LatticeD1p.edgeDiff_sub_single {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x : Fin N → ℤ) (i : Fin N) :
    LatticeD1p.edgeDiff u x (x - Pi.single i (1 : ℤ)) =
      -LatticeD1p.fwdVal u (x - Pi.single i (1 : ℤ)) i := by
  have h := LatticeD1p.edgeDiff_add_single u (x - Pi.single i (1 : ℤ)) i
  rw [sub_add_cancel, LatticeD1p.edgeDiff_swap] at h
  linarith

/-- On `LatticeD1p.ofCc N p hp φ`, `LatticeD1p.edgeDiff` agrees with `φ y - φ x` for adjacent
lattice points `x ~ y`. -/
theorem LatticeD1p.edgeDiff_ofCc {N : ℕ} {p : ℝ} {hp : 1 ≤ p} (φ : (Fin N → ℤ) →₀ ℝ)
    {x y : Fin N → ℤ} (hxy : (SimpleGraph.intLatticeGraph N).Adj x y) :
    LatticeD1p.edgeDiff (LatticeD1p.ofCc N p hp φ) x y = φ y - φ x := by
  rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def] at hxy
  simp only [Combinatorics.Grid.intAxisPoint_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hxy
  rcases hxy with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [LatticeD1p.edgeDiff_add_single, LatticeD1p.fwdVal_ofCc, PaperLib.DiscreteBox.fwdDiff_def]
  · rw [LatticeD1p.edgeDiff_sub_single, LatticeD1p.fwdVal_ofCc, PaperLib.DiscreteBox.fwdDiff_def,
      sub_add_cancel]
    ring

/-- On `LatticeD1p.ofCc N p hp φ`, `LatticeD1p.edgeDiff` agrees with `PaperLib.DiscreteBox.edgeDiff`
on adjacent pairs `(x, y)`. -/
lemma LatticeD1p.edgeDiff_ofCc_eq_edgeDiff {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (φ : (Fin N → ℤ) →₀ ℝ) {x y : Fin N → ℤ} (hxy : (SimpleGraph.intLatticeGraph N).Adj x y) :
    LatticeD1p.edgeDiff (LatticeD1p.ofCc N p hp φ) x y =
      PaperLib.DiscreteBox.edgeDiff (φ : (Fin N → ℤ) → ℝ) (x, y) := by
  rw [LatticeD1p.edgeDiff_ofCc φ hxy, PaperLib.DiscreteBox.edgeDiff_pair]

/-- Every edge gradient `|LatticeD1p.edgeDiff u x y|` of `u : LatticeD1p N p hp` is bounded by
`‖u‖`. -/
theorem LatticeD1p.abs_edgeDiff_le_norm {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) (x y : Fin N → ℤ) :
    |LatticeD1p.edgeDiff u x y| ≤ ‖u‖ := by
  by_cases hxy : (SimpleGraph.intLatticeGraph N).Adj x y
  · rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def] at hxy
    simp only [Combinatorics.Grid.intAxisPoint_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hxy
    rcases hxy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [LatticeD1p.edgeDiff_add_single]
      exact LatticeD1p.abs_fwdVal_le_norm u x i
    · rw [LatticeD1p.edgeDiff_sub_single, abs_neg]
      exact LatticeD1p.abs_fwdVal_le_norm u (x - Pi.single i (1 : ℤ)) i
  · have hzero : LatticeD1p.edgeDiff u x y = 0 := by
      rw [LatticeD1p.edgeDiff_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : y ≠ x + Pi.single i (1 : ℤ) := fun hEq ↦ hxy (by
        rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
        simp only [Combinatorics.Grid.intAxisPoint_def]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq.symm⟩))
      have h2 : x ≠ y + Pi.single i (1 : ℤ) := fun hEq ↦ hxy (by
        rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
        simp only [Combinatorics.Grid.intAxisPoint_def]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, by rw [hEq, add_sub_cancel_right]⟩))
      simp [h1, h2]
    rw [hzero, abs_zero]
    exact norm_nonneg u

/-- For every `u : LatticeD1p N p hp`, the edge `p`-th power energy
`|LatticeD1p.edgeDiff u x y| ^ p` is summable and equals `‖u‖ ^ p`. -/
theorem LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (u : LatticeD1p N p hp) :
    Summable (fun x : Fin N → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |LatticeD1p.edgeDiff u x y| ^ p) ∧
      ‖u‖ ^ p = latticeEdgeEnergySum N (fun x y ↦ |LatticeD1p.edgeDiff u x y| ^ p) := by
  have hsym : ∀ x y : Fin N → ℤ,
      |LatticeD1p.edgeDiff u x y| ^ p = |LatticeD1p.edgeDiff u y x| ^ p :=
    fun x y ↦ by rw [LatticeD1p.edgeDiff_swap, abs_neg]
  have hfwd : Summable fun q : (Fin N → ℤ) × Fin N ↦
      |LatticeD1p.edgeDiff u q.1 (q.1 + Pi.single q.2 (1 : ℤ))| ^ p := by
    simp only [LatticeD1p.edgeDiff_add_single, LatticeD1p.fwdVal_def]
    exact (memℓp_iff_summable_rpow (zero_lt_one.trans_le hp) _).mp
      (u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p)).memℓp
  refine ⟨(summable_latticeEdgeEnergy_iff_fwd
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsym).mpr hfwd, ?_⟩
  rw [latticeEdgeEnergySum_eq_tsum_fwd (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsym]
  simp only [LatticeD1p.edgeDiff_add_single, LatticeD1p.fwdVal_def]
  have hcoe : ‖u‖ = ‖(u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := rfl
  rw [hcoe]
  exact norm_lp_rpow_eq_tsum hp (u : lp (fun _ : (Fin N → ℤ) × Fin N ↦ ℝ) (ENNReal.ofReal p))

/-! ### Non-vacuity witness at `N = 3, p = 2` -/

/-- Exact energy of the Kronecker delta `Finsupp.single 0 (1 : ℝ)` on `ℤ^3` in `D^{1,2}(ℤ^3)`:
`‖u‖ ^ 2 = 6`, `⟪u, u⟫_ℝ = 6`, `u ≠ 0`, and `edgeDiff u 0 e_0 = -1`. -/
theorem witness_latticeD1p_three_two_single_zero :
    let u := LatticeD1p.ofCc 3 2 (by norm_num) (Finsupp.single (0 : Fin 3 → ℤ) (1 : ℝ))
    ‖u‖ ^ (2 : ℝ) = 6 ∧ ⟪u, u⟫_ℝ = 6 ∧ u ≠ 0 ∧
      LatticeD1p.edgeDiff u 0 (Pi.single 0 (1 : ℤ)) = -1 := by
  intro u
  have hnorm_sq : ‖u‖ ^ (2 : ℝ) = ∑' q : (Fin 3 → ℤ) × Fin 3,
      |(PaperLib.DiscreteBox.fwdDiff q.2 (Finsupp.single (0 : Fin 3 →
        ℤ) (1 : ℝ)) q.1)| ^ (2 : ℝ) := by
    rw [LatticeD1p.norm_ofCc_eq, latticeD1pNorm_rpow_eq_tsum_fwd (by norm_num)]
  have htsum : (∑' q : (Fin 3 → ℤ) × Fin 3,
      |(PaperLib.DiscreteBox.fwdDiff q.2 (Finsupp.single (0 : Fin 3 →
        ℤ) (1 : ℝ)) q.1)| ^ (2 : ℝ)) = 6 := by
    let S : Finset ((Fin 3 → ℤ) × Fin 3) :=
      Finset.univ.biUnion fun i : Fin 3 ↦ {(0, i), (-Pi.single i (1 : ℤ), i)}
    have hsupp : ∀ q ∉ S,
        |(PaperLib.DiscreteBox.fwdDiff q.2 (Finsupp.single (0 : Fin 3 →
          ℤ) (1 : ℝ)) q.1)| ^ (2 : ℝ) = 0 := by
      rintro ⟨x, i⟩ hq
      have hx0 : x ≠ 0 := fun h ↦ hq (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩)
      have hx1 : x + Pi.single i (1 : ℤ) ≠ 0 := fun h ↦ hq (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, by simp [eq_neg_of_add_eq_zero_left h]⟩)
      simp [PaperLib.DiscreteBox.fwdDiff_def, hx0, hx1]
    rw [tsum_eq_sum hsupp, Finset.sum_biUnion]
    · have hi : ∀ i : Fin 3,
          (∑ q ∈ ({(0, i), (-Pi.single i (1 : ℤ), i)} : Finset ((Fin 3 → ℤ) × Fin 3)),
            |(PaperLib.DiscreteBox.fwdDiff q.2 (Finsupp.single (0 : Fin 3 →
              ℤ) (1 : ℝ)) q.1)| ^ (2 : ℝ)) =
            2 := by
        intro i
        have hne : (0 : Fin 3 → ℤ) ≠ -Pi.single i (1 : ℤ) := fun h ↦ by
          have h' := congr_fun h i; simp at h'
        rw [Finset.sum_pair (fun h ↦ hne (Prod.mk.inj h).1)]
        simp [PaperLib.DiscreteBox.fwdDiff_def, hne.symm]; norm_num
      rw [Finset.sum_congr rfl fun i _ ↦ hi i]; norm_num
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro q hqi hqj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqi hqj
      rcases hqi with rfl | rfl <;> rcases hqj with h | h <;> exact hij (Prod.mk.inj h).2
  have hval : ‖u‖ ^ (2 : ℝ) = 6 := hnorm_sq.trans htsum
  have hinner : ⟪u, u⟫_ℝ = 6 := by
    rw [real_inner_self_eq_norm_sq]; simpa [Real.rpow_two] using hval
  refine ⟨hval, hinner, fun hu0 ↦ by rw [hu0, norm_zero] at hval; norm_num at hval, ?_⟩
  have hadj : (SimpleGraph.intLatticeGraph 3).Adj 0 (Pi.single 0 (1 : ℤ)) := by
    rw [← SimpleGraph.mem_intLatticeNeighbors, SimpleGraph.intLatticeNeighbors_def]
    simp only [Combinatorics.Grid.intAxisPoint_def]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩)
  rw [LatticeD1p.edgeDiff_ofCc (N := 3) (p := 2) (hp := by norm_num)
    (Finsupp.single (0 : Fin 3 → ℤ) (1 : ℝ)) hadj]
  simp

end LatticeD1pSpace

end DiscreteSobolev
