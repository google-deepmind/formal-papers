/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl

/-!
# Face Commutation and Chvátal's Finite-Rank Theorem

This module proves Chvátal's finite-rank theorem for bounded rational polyhedra and develops the
Chvátal rank API on finite-dimensional coordinate spaces `n → ℝ`:

- **Face commutation of Chvátal–Gomory closures**: for any rational polyhedron `Q : Set (n → ℝ)`
  and any valid integer inequality `c_ℝ ⬝ᵥ x ≤ k` (`c : n → ℤ`, `k : ℤ`), intersecting `Q^{(q)}`
  with the supporting hyperplane `{x | c_ℝ ⬝ᵥ x = k}` is contained in the `q`-th closure of the
  face `Q ∩ {x | c_ℝ ⬝ᵥ x = k}`.
- **Finite rank of integer-free rational polytopes**: by strong induction on the affine dimension
  `Module.finrank ℝ (affineSpan ℝ Q).direction`, every bounded rational polyhedron `Q` disjoint
  from `intPoints n` satisfies `iteratedCGClosure t Q = ∅` for some `t : ℕ`.
- **Chvátal's finite-rank theorem and Chvátal rank API**: every bounded rational polyhedron
  `P : Set (n → ℝ)` reaches `integerHull P` in finitely many Chvátal–Gomory closure steps, with
  `chvatalRank h` recording the minimum number of steps.
- **Concrete witnesses**: exact Chvátal rank `1` on `Fin 1 → ℝ` for `[0, 1/2]`, and `[Nontrivial]`
  witnesses on `Fin 2 → ℝ` exhibiting rank `0` (`Set.Icc 0 1`), rank `1`
  (`Set.Icc 0 (fun _ ↦ 1 / 2)`), and failure of `HasChvatalRank` on the non-convex two-point
  lattice set `{0, 1}`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `HasChvatalRank`: predicate asserting that some iterated Chvátal–Gomory closure
  `iteratedCGClosure t P` equals `integerHull P`.
- `chvatalRank`: the minimum iteration count `t : ℕ` achieving `iteratedCGClosure t P =
  integerHull P` for a set `P` satisfying `HasChvatalRank P`.

## Main results

- `elemCGClosure_inter_hyperplane_subset`, `iteratedCGClosure_inter_hyperplane_subset`: face
  commutation of elementary and iterated Chvátal–Gomory closures with supporting integer
  hyperplanes.
- `exists_iteratedCGClosure_eq_empty_of_disjoint_intPoints`: finite Chvátal–Gomory termination to
  `∅` for bounded rational polyhedra missing `intPoints n`.
- `exists_iteratedCGClosure_eq_integerHull`, `hasChvatalRank_of_isRationalPolyhedron_of_isBounded`:
  Chvátal's finite-rank theorem for bounded rational polyhedra.
- `iteratedCGClosure_chvatalRank`, `iteratedCGClosure_eq_integerHull_of_chvatalRank_le`,
  `chvatalRank_le_iff`, `chvatalRank_eq_zero_iff`, `chvatalRank_eq_iff`: characterization and
  monotonicity API for `chvatalRank`.
- `chvatalRank_Icc_zero_half_fin_one`, `chvatalRank_Icc_zero_one_fin_two`,
  `chvatalRank_Icc_zero_half_fin_two`, `not_hasChvatalRank_pair_zero_one_fin_two`,
  `exists_nontrivial_hasChvatalRank_separation`: rank-`0`, rank-`1`, and negative `HasChvatalRank`
  witnesses on `Fin 1 → ℝ` and `Fin 2 → ℝ`.

## References

- V. Chvátal, *Edmonds polytopes and a hierarchy of combinatorial problems*, Discrete Math. 4
  (1973), no. 4, 305–337, `doi:10.1016/0012-365x(73)90167-2`.
- A. Schrijver, *On cutting planes*, Annals of Discrete Mathematics 9 (1980), 291–296,
  `doi:10.1016/s0167-5060(08)70085-2`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics **271**, Springer, 2014, `doi:10.1007/978-3-319-11008-0`.
* Friedrich Eisenbrand, Samuel Fiorini, Lars Rohwedder, Jiaye Wei, *Polyhedral extended
  formulations that approximate the Gomory closure for packing problems*, arXiv:2607.09222
  (2026) (source licensed under CC BY 4.0).

## Tags

Chvátal–Gomory closure, Chvátal rank, cutting planes, integer hull, rational polyhedron,
face commutation
-/

public section

open scoped Matrix

/-! ### Private coordinate and hyperplane-stepping helpers -/

section Helpers

private lemma single_intCast_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (j : n) (y : n → ℝ) :
    (fun i ↦ (((Pi.single j 1 : n → ℤ) i : ℤ) : ℝ)) ⬝ᵥ y = y j := by
  have hcast :
      (fun i ↦ (((Pi.single j 1 : n → ℤ) i : ℤ) : ℝ)) = (Pi.single j 1 : n → ℝ) := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  rw [hcast, single_one_dotProduct]

private lemma finrank_direction_affineSpan_inter_coord_lt {n : Type*} [Finite n]
    {Q S : Set (n → ℝ)} {x₀ x₁ : n → ℝ} {j : n} {m : ℝ}
    (hx₀ : x₀ ∈ Q) (hx₁ : x₁ ∈ Q) (hne : x₀ j ≠ x₁ j)
    (hS : S ⊆ Q ∩ {w : n → ℝ | w j = m}) :
    Module.finrank ℝ (affineSpan ℝ S).direction <
      Module.finrank ℝ (affineSpan ℝ Q).direction := by
  rw [direction_affineSpan, direction_affineSpan]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (vectorSpan_mono ℝ
    (hS.trans Set.inter_subset_left)) ?_)
  intro heq
  have hv_mem : x₀ -ᵥ x₁ ∈ vectorSpan ℝ Q := vsub_mem_vectorSpan ℝ hx₀ hx₁
  rw [← heq] at hv_mem
  have hker : vectorSpan ℝ S ≤ LinearMap.ker (LinearMap.proj j : (n → ℝ) →ₗ[ℝ] ℝ) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have hy₁m : y₁ j = m := (hS hy₁).2
    have hy₂m : y₂ j = m := (hS hy₂).2
    change y₁ j - y₂ j = 0
    rw [hy₁m, hy₂m, sub_self]
  have hj0 : (x₀ -ᵥ x₁) j = 0 := hker hv_mem
  exact hne (sub_eq_zero.mp hj0)

end Helpers

/-! ### Face commutation of Chvátal–Gomory closures -/

section FaceCommutation

variable {n : Type*} [Fintype n]

/-- **Single-step face commutation of Chvátal–Gomory closure.** If `Q : Set (n → ℝ)` is a rational
polyhedron on which the integer linear inequality `c_ℝ ⬝ᵥ x ≤ k` (`c : n → ℤ`, `k : ℤ`) is valid,
then intersecting `elemCGClosure Q` with the supporting hyperplane `{x | c_ℝ ⬝ᵥ x = k}` is
contained in the elementary Chvátal–Gomory closure of the face `Q ∩ {x | c_ℝ ⬝ᵥ x = k}`. -/
theorem elemCGClosure_inter_hyperplane_subset {Q : Set (n → ℝ)}
    (hQ : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q)
    {c : n → ℤ} {k : ℤ}
    (hvalid : ∀ x ∈ Q, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (k : ℝ)) :
    elemCGClosure Q ∩ {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)} ⊆
      elemCGClosure (Q ∩ {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)}) := by
  rintro x ⟨hx_cg, hxk⟩
  rcases mem_elemCGClosure_iff.mp hx_cg with ⟨hxQ, hx_cut⟩
  have hxk_eq : (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ) := hxk
  refine mem_elemCGClosure_iff.mpr ⟨⟨hxQ, hxk_eq⟩, fun w β hw ↦ ?_⟩
  -- Step 1: Augment an integer presentation D x ≤ h of Q with -c ⬝ᵥ x ≤ -k and apply Farkas.
  obtain ⟨p, D, h, rfl⟩ := isRationalPolyhedron_iff_exists_int_matrix.mp hQ
  let D_R : Matrix (Fin p) n ℝ := D.map (Int.cast : ℤ → ℝ)
  let h_R : Fin p → ℝ := fun i ↦ (h i : ℝ)
  let c_R : n → ℝ := fun j ↦ (c j : ℝ)
  let w_R : n → ℝ := fun j ↦ (w j : ℝ)
  let B : Matrix (Fin p ⊕ Unit) n ℝ :=
    Matrix.of fun r j ↦
      match r with
      | Sum.inl i => D_R i j
      | Sum.inr () => -c_R j
  let d : Fin p ⊕ Unit → ℝ := Sum.elim h_R (fun _ ↦ -(k : ℝ))
  have hx_feas : B *ᵥ x ≤ d := by
    rintro (i | ⟨⟩)
    · exact Matrix.mem_halfspacePolyhedron_iff.mp hxQ i
    · simp only [B, d, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, Sum.elim_inr]
      change -(c_R ⬝ᵥ x) ≤ -(k : ℝ)
      linarith [hxk_eq]
  have hw_farkas : ∀ y : n → ℝ, B *ᵥ y ≤ d → w_R ⬝ᵥ y ≤ β := by
    intro y hy
    have hyQ : y ∈ D_R.halfspacePolyhedron h_R :=
      Matrix.mem_halfspacePolyhedron_iff.mpr fun i ↦ hy (Sum.inl i)
    have hy_ge : -(c_R ⬝ᵥ y) ≤ -(k : ℝ) := by
      have hy_inr := hy (Sum.inr ())
      simpa only [B, d, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, Sum.elim_inr] using hy_inr
    have hy_eq : c_R ⬝ᵥ y = (k : ℝ) := le_antisymm (hvalid y hyQ) (neg_le_neg_iff.mp hy_ge)
    exact hw y ⟨hyQ, hy_eq⟩
  obtain ⟨v, hv_nonneg, hBv, hvd⟩ := (B.farkas_affine ⟨x, hx_feas⟩ w_R β).mp hw_farkas
  -- Step 2: Shift w by M₀ • c with M₀ = ⌈lam⌉ to obtain a valid integer inequality on Q.
  let u : Fin p → ℝ := fun i ↦ v (Sum.inl i)
  let lam : ℝ := v (Sum.inr ())
  have hu_nonneg : 0 ≤ u := fun i ↦ hv_nonneg (Sum.inl i)
  have hDu : D_Rᵀ *ᵥ u - lam • c_R = w_R := by
    rw [← hBv]
    ext j
    simp [B, u, lam, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      sub_eq_add_neg, mul_comm]
  have hud : u ⬝ᵥ h_R - lam * (k : ℝ) ≤ β := by
    have hvd' : u ⬝ᵥ h_R + lam * -(k : ℝ) ≤ β := by
      simpa [d, u, lam, dotProduct, Fintype.sum_sum_type] using hvd
    linarith
  let M₀ : ℤ := ⌈lam⌉
  let μ : ℝ := (M₀ : ℝ) - lam
  have hμ_nonneg : 0 ≤ μ := sub_nonneg.mpr (Int.le_ceil lam)
  have hcast_shift : (fun j ↦ ((w + M₀ • c) j : ℝ)) = w_R + (M₀ : ℝ) • c_R := by
    ext j
    simp [w_R, c_R]
  have hshift_valid : ∀ y ∈ D_R.halfspacePolyhedron h_R,
      (fun j ↦ ((w + M₀ • c) j : ℝ)) ⬝ᵥ y ≤ β + ((M₀ * k : ℤ) : ℝ) := by
    intro y hy
    have hvec : w_R + (M₀ : ℝ) • c_R = D_Rᵀ *ᵥ u + μ • c_R := by
      ext j
      have hj := congrFun hDu j
      simp only [μ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hpair : (D_Rᵀ *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (D_R *ᵥ y) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hDy : D_R *ᵥ y ≤ h_R := Matrix.mem_halfspacePolyhedron_iff.mp hy
    have huDy : u ⬝ᵥ (D_R *ᵥ y) ≤ u ⬝ᵥ h_R :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hDy i) (hu_nonneg i)
    have hcy : μ * (c_R ⬝ᵥ y) ≤ μ * (k : ℝ) :=
      mul_le_mul_of_nonneg_left (hvalid y hy) hμ_nonneg
    rw [hcast_shift, hvec, add_dotProduct, hpair, smul_dotProduct, smul_eq_mul, Int.cast_mul]
    dsimp only [μ] at hcy
    linarith [huDy, hcy, hud]
  -- Step 3: Apply the elementary CG cut for w + M₀ • c at x and cancel M₀ * k.
  have hx_shift : (fun j ↦ ((w + M₀ • c) j : ℝ)) ⬝ᵥ x ≤
      (⌊β + ((M₀ * k : ℤ) : ℝ)⌋ : ℝ) :=
    hx_cut (w + M₀ • c) (β + ((M₀ * k : ℤ) : ℝ)) hshift_valid
  rw [Int.floor_add_intCast, Int.cast_add, Int.cast_mul] at hx_shift
  have hx_split : (fun j ↦ ((w + M₀ • c) j : ℝ)) ⬝ᵥ x = w_R ⬝ᵥ x + (M₀ : ℝ) * (k : ℝ) := by
    rw [hcast_shift, add_dotProduct, smul_dotProduct, smul_eq_mul, hxk_eq]
  linarith [hx_shift, hx_split]

/-- **Face commutation of iterated Chvátal–Gomory closures.** For any rational polyhedron
`Q : Set (n → ℝ)`, any integer inequality `c_ℝ ⬝ᵥ x ≤ k` (`c : n → ℤ`, `k : ℤ`) valid on `Q`, and
any step count `q : ℕ`, intersecting `iteratedCGClosure q Q` with `{x | c_ℝ ⬝ᵥ x = k}` is
contained in `iteratedCGClosure q (Q ∩ {x | c_ℝ ⬝ᵥ x = k})`. -/
theorem iteratedCGClosure_inter_hyperplane_subset {Q : Set (n → ℝ)}
    (hQ : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q)
    {c : n → ℤ} {k : ℤ}
    (hvalid : ∀ x ∈ Q, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (k : ℝ)) (q : ℕ) :
    iteratedCGClosure q Q ∩ {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)} ⊆
      iteratedCGClosure q (Q ∩ {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)}) := by
  induction q with
  | zero => exact Set.Subset.rfl
  | succ q ih =>
    rw [iteratedCGClosure_succ', iteratedCGClosure_succ']
    have hQq :
        TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
          (iteratedCGClosure q Q) :=
      isRationalPolyhedron_iteratedCGClosure q hQ
    have hvalid_q : ∀ x ∈ iteratedCGClosure q Q, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (k : ℝ) :=
      fun x hx ↦ hvalid x (iteratedCGClosure_subset hx)
    exact (elemCGClosure_inter_hyperplane_subset hQq hvalid_q).trans (elemCGClosure_mono ih)

end FaceCommutation

/-! ### Finite rank of integer-free rational polytopes and Chvátal's finite-rank theorem -/

section FiniteRank

variable {n : Type*} [Fintype n]

private lemma step_down_int_dotProduct {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) {c : n → ℤ} {k : ℤ}
    (hvalid : ∀ x ∈ P, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (k : ℝ))
    (hface_empty : ∃ q : ℕ,
      iteratedCGClosure q (P ∩ {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)}) = ∅) :
    ∃ t : ℕ, ∀ x ∈ iteratedCGClosure t P, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ ((k - 1 : ℤ) : ℝ) := by
  obtain ⟨q, hq⟩ := hface_empty
  have hPq_poly :
      TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
        (iteratedCGClosure q P) :=
    isRationalPolyhedron_iteratedCGClosure q hP
  have hPq_bdd : Bornology.IsBounded (iteratedCGClosure q P) :=
    hbdd.subset iteratedCGClosure_subset
  have hdisj : iteratedCGClosure q P ∩ {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (k : ℝ)} = ∅ :=
    Set.eq_empty_of_subset (iteratedCGClosure_inter_hyperplane_subset hP hvalid q) hq
  rcases (iteratedCGClosure q P).eq_empty_or_nonempty with hemp | hne
  · refine ⟨q, fun x hx ↦ ?_⟩
    rw [hemp] at hx
    exact False.elim hx
  · refine ⟨q + 1, fun x hx ↦ ?_⟩
    rw [iteratedCGClosure_succ'] at hx
    obtain ⟨x_star, hx_star_ext, _, hx_max⟩ :=
      exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hPq_poly hPq_bdd hne
        (fun i ↦ (c i : ℝ))
    have hx_star_mem : x_star ∈ iteratedCGClosure q P := hx_star_ext.1
    have hlt_k : (fun i ↦ (c i : ℝ)) ⬝ᵥ x_star < (k : ℝ) := by
      refine lt_of_le_of_ne (hvalid x_star (iteratedCGClosure_subset hx_star_mem)) fun heq ↦ ?_
      have hmem_inter : x_star ∈
          iteratedCGClosure q P ∩ {y : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ y = (k : ℝ)} :=
        ⟨hx_star_mem, heq⟩
      rw [hdisj] at hmem_inter
      exact hmem_inter
    have hfloor_le : ⌊(fun i ↦ (c i : ℝ)) ⬝ᵥ x_star⌋ ≤ k - 1 := by
      have hlt_int : ⌊(fun i ↦ (c i : ℝ)) ⬝ᵥ x_star⌋ < k := Int.floor_lt.mpr hlt_k
      omega
    have hx_le : (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (⌊(fun i ↦ (c i : ℝ)) ⬝ᵥ x_star⌋ : ℝ) :=
      (mem_elemCGClosure_iff.mp hx).2 c ((fun i ↦ (c i : ℝ)) ⬝ᵥ x_star) fun y hy ↦ hx_max hy
    exact hx_le.trans (Int.cast_mono hfloor_le)

private lemma step_down_int_dotProduct_iter {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) {c : n → ℤ} {k₀ : ℤ} {M : ℕ}
    (hinit : ∃ s₀ : ℕ, ∀ x ∈ iteratedCGClosure s₀ P, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ (k₀ : ℝ))
    (hstep : ∀ m < M, ∀ s : ℕ,
      (∀ x ∈ iteratedCGClosure s P, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ ((k₀ - (m : ℤ) : ℤ) : ℝ)) →
      ∃ q : ℕ, iteratedCGClosure q (iteratedCGClosure s P ∩
        {x : n → ℝ | (fun i ↦ (c i : ℝ)) ⬝ᵥ x = ((k₀ - (m : ℤ) : ℤ) : ℝ)}) = ∅) :
    ∃ s : ℕ, ∀ x ∈ iteratedCGClosure s P, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ ((k₀ - (M : ℤ) : ℤ) : ℝ) := by
  suffices h : ∀ m ≤ M, ∃ s : ℕ,
      ∀ x ∈ iteratedCGClosure s P, (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ ((k₀ - (m : ℤ) : ℤ) : ℝ) from
    h M le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    simpa using hinit
  | succ m ihm =>
    intro hm_le
    obtain ⟨s, hs⟩ := ihm (Nat.le_of_succ_le hm_le)
    let k : ℤ := k₀ - (m : ℤ)
    have hPs_poly := isRationalPolyhedron_iteratedCGClosure s hP
    have hPs_bdd := hbdd.subset (iteratedCGClosure_subset (t := s))
    obtain ⟨t_step, ht_step⟩ :=
      step_down_int_dotProduct hPs_poly hPs_bdd hs (hstep m (Nat.lt_of_succ_le hm_le) s hs)
    refine ⟨t_step + s, fun x hx ↦ ?_⟩
    rw [iteratedCGClosure_add] at hx
    have hx_le := ht_step x hx
    have hk_eq : (k - 1 : ℤ) = k₀ - ((m + 1 : ℕ) : ℤ) := by dsimp [k]; omega
    rwa [hk_eq] at hx_le

private lemma exists_iteratedCGClosure_eq_empty_of_subsingleton_disjoint_intPoints
    {Q : Set (n → ℝ)} (hQ_ne : Q.Nonempty) (hsub : Q.Subsingleton) (hdisj : Q ∩ intPoints n = ∅) :
    ∃ t : ℕ, iteratedCGClosure t Q = ∅ := by
  classical
  obtain ⟨x_star, hx_star⟩ := hQ_ne
  have hQ_sing : Q = {x_star} :=
    Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hsub hy hx_star))
      (Set.singleton_subset_iff.mpr hx_star)
  have hx_not_int : x_star ∉ intPoints n := fun hint ↦ by
    have hmem : x_star ∈ Q ∩ intPoints n := ⟨hx_star, hint⟩
    rw [hdisj] at hmem
    exact hmem
  rw [mem_intPoints_iff] at hx_not_int
  push Not at hx_not_int
  obtain ⟨j, hj⟩ := hx_not_int
  refine ⟨1, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  rw [iteratedCGClosure_one, hQ_sing, mem_elemCGClosure_iff, Set.mem_singleton_iff] at hx
  rcases hx with ⟨rfl, hcut⟩
  have hdot_le : (fun i ↦ (((Pi.single j 1 : n → ℤ) i : ℤ) : ℝ)) ⬝ᵥ x ≤ (⌊x j⌋ : ℝ) :=
    hcut (Pi.single j 1) (x j) fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, single_intCast_dotProduct]
  rw [single_intCast_dotProduct j x] at hdot_le
  exact not_lt_of_ge hdot_le (lt_of_le_of_ne (Int.floor_le (x j)) (hj ⌊x j⌋))

/-- **Finite Chvátal rank of integer-free rational polytopes.** Every bounded rational polyhedron
`Q : Set (n → ℝ)` containing no integer lattice points (`Q ∩ intPoints n = ∅`) becomes empty after
finitely many elementary Chvátal–Gomory closure steps. -/
theorem exists_iteratedCGClosure_eq_empty_of_disjoint_intPoints {Q : Set (n → ℝ)}
    (hQ : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q)
    (hbdd : Bornology.IsBounded Q) (hdisj : Q ∩ intPoints n = ∅) :
    ∃ t : ℕ, iteratedCGClosure t Q = ∅ := by
  classical
  -- Step 1: Set up strong induction on the affine dimension d = finrank(affineSpan Q).
  suffices h_ind : ∀ d : ℕ, ∀ Q : Set (n → ℝ),
      TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) Q →
      Bornology.IsBounded Q →
      Q ∩ intPoints n = ∅ →
      Module.finrank ℝ (affineSpan ℝ Q).direction = d →
      ∃ t : ℕ, iteratedCGClosure t Q = ∅ from
    h_ind (Module.finrank ℝ (affineSpan ℝ Q).direction) Q hQ hbdd hdisj rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hQ hbdd hdisj hd
    rcases Q.eq_empty_or_nonempty with rfl | hQ_ne
    · exact ⟨0, rfl⟩
    · by_cases hd0 : d = 0
      · rw [hd0, direction_affineSpan, Submodule.finrank_eq_zero,
          vectorSpan_eq_bot_iff_subsingleton] at hd
        exact exists_iteratedCGClosure_eq_empty_of_subsingleton_disjoint_intPoints hQ_ne hd hdisj
      · -- Step 2: Pick a non-constant coordinate j on Q and bound Q along e_j.
        have hnot_sub : ¬ Q.Subsingleton := fun hsub ↦ hd0 (by
          rw [← hd, direction_affineSpan, Submodule.finrank_eq_zero,
            vectorSpan_eq_bot_iff_subsingleton]
          exact hsub)
        rw [Set.not_subsingleton_iff] at hnot_sub
        obtain ⟨x₀, hx₀, x₁, hx₁, hx_ne⟩ := hnot_sub
        have hex_j : ∃ j : n, x₀ j ≠ x₁ j := by
          by_contra hall
          push Not at hall
          exact hx_ne (funext hall)
        obtain ⟨j, hj_ne⟩ := hex_j
        have hcomp : IsCompact Q :=
          Metric.isCompact_of_isClosed_isBounded hQ.isRationalNormalPolyhedron.isClosed hbdd
        obtain ⟨y_max, _, hy_max⟩ :=
          hcomp.exists_isMaxOn hQ_ne (continuous_apply j).continuousOn
        obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
          hcomp.exists_isMinOn hQ_ne (continuous_apply j).continuousOn
        let u₀ : ℤ := ⌊y_max j⌋
        let ℓ₀ : ℤ := ⌊y_min j⌋ - 1
        let K : ℕ := (u₀ - ℓ₀).toNat
        have huℓ_nonneg : 0 ≤ u₀ - ℓ₀ := by
          have hfl : ⌊y_min j⌋ ≤ ⌊y_max j⌋ := Int.floor_mono (hy_max hy_min_mem)
          dsimp [u₀, ℓ₀]
          omega
        -- Step 3: Step down x j from u₀ to ℓ₀ via lower-dimensional hyperplane faces.
        have hinit : ∃ s₀ : ℕ, ∀ x ∈ iteratedCGClosure s₀ Q,
            (fun i ↦ (((Pi.single j 1 : n → ℤ) i : ℤ) : ℝ)) ⬝ᵥ x ≤ (u₀ : ℝ) := by
          refine ⟨1, fun x hx ↦ ?_⟩
          rw [iteratedCGClosure_one, mem_elemCGClosure_iff] at hx
          exact hx.2 (Pi.single j 1) (y_max j) fun y hy ↦
            (single_intCast_dotProduct j y).trans_le (hy_max hy)
        obtain ⟨s_K, hs_K⟩ := step_down_int_dotProduct_iter (M := K) hQ hbdd hinit
          fun r _ s _ ↦ by
            let m : ℤ := u₀ - (r : ℤ)
            have hQs_poly := isRationalPolyhedron_iteratedCGClosure s hQ
            have hQs_bdd := hbdd.subset (iteratedCGClosure_subset (t := s))
            let F : Set (n → ℝ) := iteratedCGClosure s Q ∩
              {x : n → ℝ | (fun i ↦ (((Pi.single j 1 : n → ℤ) i : ℤ) : ℝ)) ⬝ᵥ x = (m : ℝ)}
            have hF_poly :=
              hQs_poly.inter (isRationalPolyhedron_setOf_int_dotProduct_eq (Pi.single j 1) m)
            have hF_disj : F ∩ intPoints n = ∅ :=
              Set.eq_empty_of_subset (Set.inter_subset_inter_left _
                (Set.inter_subset_left.trans iteratedCGClosure_subset)) hdisj
            have hF_sub : F ⊆ Q ∩ {w : n → ℝ | w j = (m : ℝ)} := fun w ⟨hw_cg, hwm⟩ ↦
              ⟨iteratedCGClosure_subset hw_cg, (single_intCast_dotProduct j w).symm.trans hwm⟩
            have hF_lt : Module.finrank ℝ (affineSpan ℝ F).direction < d :=
              hd ▸ finrank_direction_affineSpan_inter_coord_lt hx₀ hx₁ hj_ne hF_sub
            exact ih _ hF_lt F hF_poly (hQs_bdd.subset Set.inter_subset_left) hF_disj rfl
        refine ⟨s_K, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
        have hx_ub : x j ≤ ((u₀ - (K : ℤ) : ℤ) : ℝ) :=
          (single_intCast_dotProduct j x).symm.trans_le (hs_K x hx)
        have hK_eq : u₀ - (K : ℤ) = ℓ₀ := by
          have htoNat : ((K : ℤ)) = u₀ - ℓ₀ := Int.toNat_of_nonneg huℓ_nonneg
          omega
        rw [hK_eq] at hx_ub
        have hx_lb : y_min j ≤ x j := hy_min (iteratedCGClosure_subset hx)
        have hℓ_lt : (ℓ₀ : ℝ) < y_min j := by
          dsimp [ℓ₀]
          push_cast
          linarith [Int.floor_le (y_min j)]
        linarith [hx_ub, hx_lb, hℓ_lt]

/-- **Chvátal's finite-rank theorem.** For every bounded rational polyhedron `P : Set (n → ℝ)`,
there exists a finite iteration count `T : ℕ` such that `iteratedCGClosure T P = integerHull P`. -/
theorem exists_iteratedCGClosure_eq_integerHull {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) :
    ∃ T : ℕ, iteratedCGClosure T P = integerHull P := by
  -- Step 1: Handle the integer-free case directly via finite termination to ∅.
  rcases (P ∩ intPoints n).eq_empty_or_nonempty with hdisj | hne_int
  · obtain ⟨T, hT⟩ := exists_iteratedCGClosure_eq_empty_of_disjoint_intPoints hP hbdd hdisj
    refine ⟨T, ?_⟩
    rw [hT, integerHull_def, hdisj, convexHull_empty]
  · -- Step 2: Obtain an integer half-space presentation C x ≤ β of integerHull P (Meyer)
    -- and step down each defining inequality independently.
    have hhull_poly :
        TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
          (integerHull P) :=
      isRationalPolyhedron_integerHull hP
    obtain ⟨R, C, β, hhull_eq⟩ := isRationalPolyhedron_iff_exists_int_matrix.mp hhull_poly
    have hrow_reach : ∀ r : Fin R, ∃ t : ℕ,
        ∀ x ∈ iteratedCGClosure t P, (fun j ↦ (C r j : ℝ)) ⬝ᵥ x ≤ (β r : ℝ) := by
      intro r
      let c : n → ℤ := C r
      let c_R : n → ℝ := fun j ↦ (c j : ℝ)
      obtain ⟨y_max, _, _, hy_max⟩ :=
        exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hP hbdd hne_int.left c_R
      let k₀ : ℤ := ⌊c_R ⬝ᵥ y_max⌋
      have hk₀_valid : ∀ x ∈ iteratedCGClosure 1 P, c_R ⬝ᵥ x ≤ (k₀ : ℝ) := by
        intro x hx
        rw [iteratedCGClosure_one, mem_elemCGClosure_iff] at hx
        exact hx.2 c (c_R ⬝ᵥ y_max) fun y hy ↦ hy_max hy
      by_cases hk_le : k₀ ≤ β r
      · exact ⟨1, fun x hx ↦ (hk₀_valid x hx).trans (Int.cast_mono hk_le)⟩
      · push Not at hk_le
        let M : ℕ := (k₀ - β r).toNat
        have hM_eq : (M : ℤ) = k₀ - β r := Int.toNat_of_nonneg (by omega)
        obtain ⟨t_r, ht_r⟩ := step_down_int_dotProduct_iter (M := M) hP hbdd ⟨1, hk₀_valid⟩
          fun m hm s _ ↦ by
            let k : ℤ := k₀ - (m : ℤ)
            have hk_gt : β r < k := by omega
            have hPs_poly := isRationalPolyhedron_iteratedCGClosure s hP
            have hPs_bdd := hbdd.subset (iteratedCGClosure_subset (t := s))
            let F : Set (n → ℝ) := iteratedCGClosure s P ∩ {x : n → ℝ | c_R ⬝ᵥ x = (k : ℝ)}
            have hF_poly := hPs_poly.inter (isRationalPolyhedron_setOf_int_dotProduct_eq c k)
            have hF_disj : F ∩ intPoints n = ∅ := by
              refine Set.eq_empty_iff_forall_notMem.mpr ?_
              rintro z ⟨⟨hz_Ps, hz_eq⟩, hz_int⟩
              have hz_Pint : z ∈ P ∩ intPoints n :=
                (iteratedCGClosure_inter_intPoints s P) ▸ ⟨hz_Ps, hz_int⟩
              have hz_hull : z ∈ integerHull P := inter_intPoints_subset_integerHull P hz_Pint
              rw [hhull_eq, Matrix.mem_halfspacePolyhedron_iff] at hz_hull
              have hz_le : c_R ⬝ᵥ z ≤ (β r : ℝ) := hz_hull r
              have hz_eq' : c_R ⬝ᵥ z = (k : ℝ) := hz_eq
              have hk_lt_real : (β r : ℝ) < (k : ℝ) := Int.cast_lt.mpr hk_gt
              linarith
            exact exists_iteratedCGClosure_eq_empty_of_disjoint_intPoints hF_poly
              (hPs_bdd.subset Set.inter_subset_left) hF_disj
        refine ⟨t_r, fun x hx ↦ ?_⟩
        have hx_le := ht_r x hx
        have hsub_eq : k₀ - (M : ℤ) = β r := by omega
        rwa [hsub_eq] at hx_le
    -- Step 3: Take the maximum step count across all R facets of integerHull P.
    choose t_fn ht_fn using hrow_reach
    let T : ℕ := Finset.univ.sup t_fn
    refine ⟨T, Set.Subset.antisymm ?_
      (integerHull_subset_iteratedCGClosure T hP.isRationalNormalPolyhedron.convex)⟩
    intro x hx
    rw [hhull_eq, Matrix.mem_halfspacePolyhedron_iff]
    intro r
    have htr_le : t_fn r ≤ T := Finset.le_sup (Finset.mem_univ r)
    exact ht_fn r x (iteratedCGClosure_antitone P htr_le hx)

end FiniteRank

/-! ### Chvátal rank predicate and minimum-step API -/

section ChvatalRankAPI

variable {n : Type*} [Fintype n]

/-- A subset `P : Set (n → ℝ)` has finite Chvátal rank if some iterated Chvátal–Gomory closure
`iteratedCGClosure t P` coincides with `integerHull P`. -/
@[expose]
def HasChvatalRank (P : Set (n → ℝ)) : Prop :=
  ∃ t : ℕ, iteratedCGClosure t P = integerHull P

/-- Definitional equality for `HasChvatalRank`. -/
lemma hasChvatalRank_def (P : Set (n → ℝ)) :
    HasChvatalRank P = (∃ t : ℕ, iteratedCGClosure t P = integerHull P) :=
  rfl

/-- `HasChvatalRank P` holds if and only if `iteratedCGClosure t P = integerHull P` for some
`t : ℕ`. -/
@[simp, grind =]
lemma hasChvatalRank_iff {P : Set (n → ℝ)} :
    HasChvatalRank P ↔ ∃ t : ℕ, iteratedCGClosure t P = integerHull P :=
  Iff.rfl

/-- The Chvátal rank of a subset `P : Set (n → ℝ)` satisfying `h : HasChvatalRank P`, defined as
the least `t : ℕ` such that `iteratedCGClosure t P = integerHull P`. -/
@[expose]
noncomputable def chvatalRank {P : Set (n → ℝ)} (h : HasChvatalRank P) : ℕ :=
  by classical exact Nat.find (hasChvatalRank_iff.mp h)

/-- Definitional equality for `chvatalRank`. -/
lemma chvatalRank_def {P : Set (n → ℝ)} (h : HasChvatalRank P) :
    chvatalRank h = (by classical exact Nat.find (hasChvatalRank_iff.mp h)) :=
  rfl

/-- At `t = chvatalRank h`, the iterated Chvátal–Gomory closure of `P` equals `integerHull P`. -/
@[simp]
theorem iteratedCGClosure_chvatalRank {P : Set (n → ℝ)} (h : HasChvatalRank P) :
    iteratedCGClosure (chvatalRank h) P = integerHull P := by
  classical
  rw [chvatalRank_def]
  exact Nat.find_spec (hasChvatalRank_iff.mp h)

/-- For a convex set `P` with finite Chvátal rank, `iteratedCGClosure t P = integerHull P` holds
for every `t ≥ chvatalRank h`. -/
theorem iteratedCGClosure_eq_integerHull_of_chvatalRank_le {P : Set (n → ℝ)}
    (hP : Convex ℝ P) (h : HasChvatalRank P) {t : ℕ} (ht : chvatalRank h ≤ t) :
    iteratedCGClosure t P = integerHull P :=
  Set.Subset.antisymm
    ((iteratedCGClosure_antitone P ht).trans_eq (iteratedCGClosure_chvatalRank h))
    (integerHull_subset_iteratedCGClosure t hP)

/-- For a convex set `P` with finite Chvátal rank, `chvatalRank h ≤ t` holds if and only if
`iteratedCGClosure t P = integerHull P`. -/
theorem chvatalRank_le_iff {P : Set (n → ℝ)} (hP : Convex ℝ P) (h : HasChvatalRank P) {t : ℕ} :
    chvatalRank h ≤ t ↔ iteratedCGClosure t P = integerHull P := by
  classical
  refine ⟨iteratedCGClosure_eq_integerHull_of_chvatalRank_le hP h, fun ht ↦ ?_⟩
  rw [chvatalRank_def]
  exact Nat.find_min' (hasChvatalRank_iff.mp h) ht

/-- `chvatalRank h = 0` holds if and only if `P = integerHull P`. -/
@[simp]
theorem chvatalRank_eq_zero_iff {P : Set (n → ℝ)} (h : HasChvatalRank P) :
    chvatalRank h = 0 ↔ P = integerHull P := by
  classical
  rw [chvatalRank_def, Nat.find_eq_zero, iteratedCGClosure_zero]

/-- `chvatalRank h = t` holds if and only if `iteratedCGClosure t P = integerHull P` and no smaller
`s < t` achieves `integerHull P`. -/
theorem chvatalRank_eq_iff {P : Set (n → ℝ)} (h : HasChvatalRank P) {t : ℕ} :
    chvatalRank h = t ↔
      iteratedCGClosure t P = integerHull P ∧
        ∀ s < t, iteratedCGClosure s P ≠ integerHull P := by
  classical
  rw [chvatalRank_def, Nat.find_eq_iff]

/-- Every bounded rational polyhedron in `n → ℝ` has finite Chvátal rank. -/
theorem hasChvatalRank_of_isRationalPolyhedron_of_isBounded {P : Set (n → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) :
    HasChvatalRank P :=
  exists_iteratedCGClosure_eq_integerHull hP hbdd

end ChvatalRankAPI

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isBounded_pi_Icc {n : Type*} (a b : n → ℝ) :
    Bornology.IsBounded (Set.Icc a b) := by
  have hpi : Set.Icc a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [hpi, Bornology.isBounded_pi]
  exact Or.inr fun i ↦ Metric.isBounded_Icc (a i) (b i)

private lemma one_mem_intPoints {n : Type*} :
    (1 : n → ℝ) ∈ intPoints n := by
  have h1 : (fun _ : n ↦ ((1 : ℤ) : ℝ)) = (1 : n → ℝ) := by
    ext
    simp
  exact h1 ▸ intCast_mem_intPoints fun _ ↦ 1

private lemma integerHull_Icc_zero_half_eq_singleton_zero {n : Type*} :
    integerHull (Set.Icc (0 : n → ℝ) (fun _ ↦ 1 / 2)) = {0} := by
  have hPint : Set.Icc (0 : n → ℝ) (fun _ ↦ 1 / 2) ∩ intPoints n = {0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply, mem_intPoints_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨h0, hhalf⟩, hint⟩ ↦ ?_, fun hx ↦ ?_⟩
    · ext i
      obtain ⟨z, hz⟩ := hint i
      have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ h0 i : (0 : ℝ) ≤ (z : ℝ))
      have hz_lt1 : z < 1 := by
        by_contra hge
        push Not at hge
        have h1z : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hge
        linarith [hz ▸ hhalf i]
      have hz_eq : z = 0 := by omega
      simp [← hz, hz_eq]
    · subst hx
      exact ⟨⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩, fun _ ↦ ⟨0, by simp⟩⟩
  rw [integerHull_def, hPint, convexHull_singleton]

private lemma elemCGClosure_Icc_zero_half_eq_singleton_zero {n : Type*} [Fintype n] :
    elemCGClosure (Set.Icc (0 : n → ℝ) (fun _ ↦ 1 / 2)) = {0} := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr
    (inter_intPoints_subset_elemCGClosure ⟨⟨le_rfl, fun _ ↦ by norm_num⟩, zero_mem_intPoints⟩))
  rcases mem_elemCGClosure_iff.mp hx with ⟨hxIcc, hcut⟩
  rw [Set.mem_singleton_iff]
  ext i
  have hdot_le :
      (fun j ↦ (((Pi.single i 1 : n → ℤ) j : ℤ) : ℝ)) ⬝ᵥ x ≤ (⌊(1 / 2 : ℝ)⌋ : ℝ) :=
    hcut (Pi.single i 1) (1 / 2) fun y hy ↦ (single_intCast_dotProduct i y).trans_le (hy.2 i)
  rw [single_intCast_dotProduct i x] at hdot_le
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfloor, Int.cast_zero] at hdot_le
  exact le_antisymm hdot_le (hxIcc.1 i)

private lemma iteratedCGClosure_zero_Icc_zero_half_ne_integerHull {n : Type*} [Fintype n]
    [Nonempty n] :
    iteratedCGClosure 0 (Set.Icc (0 : n → ℝ) (fun _ ↦ 1 / 2)) ≠
      integerHull (Set.Icc (0 : n → ℝ) (fun _ ↦ 1 / 2)) := by
  rw [iteratedCGClosure_zero, integerHull_Icc_zero_half_eq_singleton_zero]
  intro heq
  have hmem : (fun _ : n ↦ (1 / 2 : ℝ)) ∈ ({0} : Set (n → ℝ)) := by
    rw [← heq]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩
  have h0 := congrFun (Set.mem_singleton_iff.mp hmem) (Classical.arbitrary n)
  norm_num at h0

/-- On `Fin 1 → ℝ`, `[0, 1/2]` satisfies `P^{(0)} ≠ P_I`. -/
theorem iteratedCGClosure_zero_Icc_zero_half_fin_one_ne_integerHull :
    iteratedCGClosure 0 (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)) ≠
      integerHull (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)) :=
  iteratedCGClosure_zero_Icc_zero_half_ne_integerHull

/-- On `Fin 1 → ℝ`, `[0, 1/2]` satisfies `P^{(1)} = P_I = {0}`. -/
theorem iteratedCGClosure_one_Icc_zero_half_fin_one_eq_integerHull :
    iteratedCGClosure 1 (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)) =
      integerHull (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)) := by
  rw [iteratedCGClosure_one, elemCGClosure_Icc_zero_half_eq_singleton_zero,
    integerHull_Icc_zero_half_eq_singleton_zero]

/-- On `Fin 1 → ℝ`, the bounded rational polyhedron `[0, 1/2]` has finite Chvátal rank. -/
theorem hasChvatalRank_Icc_zero_half_fin_one :
    HasChvatalRank (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)) :=
  ⟨1, iteratedCGClosure_one_Icc_zero_half_fin_one_eq_integerHull⟩

/-- On `Fin 1 → ℝ`, the bounded rational polyhedron `[0, 1/2]` has exact Chvátal rank `1`. -/
theorem chvatalRank_Icc_zero_half_fin_one :
    chvatalRank hasChvatalRank_Icc_zero_half_fin_one = 1 := by
  rw [chvatalRank_eq_iff]
  refine ⟨iteratedCGClosure_one_Icc_zero_half_fin_one_eq_integerHull, fun s hs ↦ ?_⟩
  have hs0 : s = 0 := Nat.lt_one_iff.mp hs
  subst hs0
  exact iteratedCGClosure_zero_Icc_zero_half_fin_one_ne_integerHull

/-- Positive witness on `Fin 2 → ℝ`: the unit square `Set.Icc 0 1` has finite Chvátal rank. -/
theorem hasChvatalRank_Icc_zero_one_fin_two :
    HasChvatalRank (Set.Icc (0 : Fin 2 → ℝ) 1) :=
  hasChvatalRank_of_isRationalPolyhedron_of_isBounded
    isRationalPolyhedron_Icc_zero_one_fin_two (isBounded_pi_Icc 0 1)

/-- Rank-`0` witness on `Fin 2 → ℝ`: the unit square `Set.Icc 0 1` has Chvátal rank `0`. -/
theorem chvatalRank_Icc_zero_one_fin_two :
    chvatalRank hasChvatalRank_Icc_zero_one_fin_two = 0 := by
  rw [chvatalRank_eq_zero_iff]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (integerHull_subset_of_convex (convex_Icc 0 1))
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  have hmem (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      (fun i : Fin 2 ↦ if i = 0 then (a : ℝ) else (b : ℝ)) ∈
        integerHull (Set.Icc (0 : Fin 2 → ℝ) 1) := by
    refine inter_intPoints_subset_integerHull _ ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> simp [ha.1, hb.1]
    · fin_cases i
      · simpa using (Int.cast_le (R := ℝ)).mpr ha.2
      · simpa using (Int.cast_le (R := ℝ)).mpr hb.2
    · exact mem_intPoints_iff.mpr fun i ↦ ⟨if i = 0 then a else b, by split_ifs <;> rfl⟩
  have hconv := convex_integerHull (Set.Icc (0 : Fin 2 → ℝ) 1)
  have hu0 := hconv (hmem 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩)
    (hmem 1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩)
    (sub_nonneg.mpr (hx1 0 : x 0 ≤ 1)) (hx0 0 : 0 ≤ x 0) (sub_add_cancel 1 (x 0))
  have hu1 := hconv (hmem 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    (hmem 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩)
    (sub_nonneg.mpr (hx1 0 : x 0 ≤ 1)) (hx0 0 : 0 ≤ x 0) (sub_add_cancel 1 (x 0))
  have hcomb :
      (1 - x 1) • ((1 - x 0) • (fun i : Fin 2 ↦ if i = 0 then ((0 : ℤ) : ℝ) else ((0 : ℤ) : ℝ)) +
        x 0 • (fun i : Fin 2 ↦ if i = 0 then ((1 : ℤ) : ℝ) else ((0 : ℤ) : ℝ))) +
      x 1 • ((1 - x 0) • (fun i : Fin 2 ↦ if i = 0 then ((0 : ℤ) : ℝ) else ((1 : ℤ) : ℝ)) +
        x 0 • (fun i : Fin 2 ↦ if i = 0 then ((1 : ℤ) : ℝ) else ((1 : ℤ) : ℝ))) = x := by
    ext i
    fin_cases i
    · change (1 - x 1) * ((1 - x 0) * ((0 : ℤ) : ℝ) + x 0 * ((1 : ℤ) : ℝ)) +
        x 1 * ((1 - x 0) * ((0 : ℤ) : ℝ) + x 0 * ((1 : ℤ) : ℝ)) = x 0
      push_cast; ring
    · change (1 - x 1) * ((1 - x 0) * ((0 : ℤ) : ℝ) + x 0 * ((0 : ℤ) : ℝ)) +
        x 1 * ((1 - x 0) * ((1 : ℤ) : ℝ) + x 0 * ((1 : ℤ) : ℝ)) = x 1
      push_cast; ring
  rw [← hcomb]
  exact hconv hu0 hu1 (sub_nonneg.mpr (hx1 1 : x 1 ≤ 1)) (hx0 1 : 0 ≤ x 1) (sub_add_cancel 1 (x 1))

/-- Positive witness on `Fin 2 → ℝ`: the half-integer square `Set.Icc 0 (fun _ ↦ 1 / 2)` has finite
Chvátal rank. -/
theorem hasChvatalRank_Icc_zero_half_fin_two :
    HasChvatalRank (Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1 / 2)) := by
  refine hasChvatalRank_of_isRationalPolyhedron_of_isBounded ?_
    (isBounded_pi_Icc 0 (fun _ ↦ 1 / 2))
  have h0 : (fun _ : Fin 2 ↦ ((0 : ℚ) : ℝ)) = 0 := by ext; simp
  have hhalf : (fun _ : Fin 2 ↦ ((1 / 2 : ℚ) : ℝ)) = fun _ ↦ (1 / 2 : ℝ) := by ext; norm_num
  rw [← h0, ← hhalf]
  exact isRationalPolyhedron_pi_Icc_rat 0 (fun _ ↦ 1 / 2)

/-- Rank-`1` witness on `Fin 2 → ℝ`: the half-integer square `Set.Icc 0 (fun _ ↦ 1 / 2)` has exact
Chvátal rank `1`. -/
theorem chvatalRank_Icc_zero_half_fin_two :
    chvatalRank hasChvatalRank_Icc_zero_half_fin_two = 1 := by
  rw [chvatalRank_eq_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [iteratedCGClosure_one, elemCGClosure_Icc_zero_half_fin_two,
      integerHull_Icc_zero_half_eq_singleton_zero]
  · have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    exact iteratedCGClosure_zero_Icc_zero_half_ne_integerHull

/-- Negative witness on `Fin 2 → ℝ`: the non-convex two-point lattice subset `{0, 1}` is fixed by
every iterated Chvátal–Gomory closure while its integer hull contains the midpoint `(1/2, 1/2)`, so
`¬ HasChvatalRank {(0 : Fin 2 → ℝ), 1}`. -/
theorem not_hasChvatalRank_pair_zero_one_fin_two :
    ¬ HasChvatalRank ({(0 : Fin 2 → ℝ), 1} : Set (Fin 2 → ℝ)) := by
  let S : Set (Fin 2 → ℝ) := {0, 1}
  have hS_int : S ⊆ intPoints (Fin 2) := by
    intro x hx
    rcases hx with rfl | h1
    · exact zero_mem_intPoints
    · rw [Set.mem_singleton_iff.mp h1]
      exact one_mem_intPoints
  have hfixed (t : ℕ) : iteratedCGClosure t S = S := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [iteratedCGClosure_succ', ih]
      refine Set.Subset.antisymm elemCGClosure_subset ?_
      exact (Set.subset_inter Set.Subset.rfl hS_int).trans inter_intPoints_subset_elemCGClosure
  rintro ⟨t, ht⟩
  rw [hfixed t] at ht
  have hmid_hull : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ integerHull S := by
    have h0_hull : (0 : Fin 2 → ℝ) ∈ integerHull S :=
      inter_intPoints_subset_integerHull S ⟨Set.mem_insert 0 {1}, zero_mem_intPoints⟩
    have h1_hull : (1 : Fin 2 → ℝ) ∈ integerHull S :=
      inter_intPoints_subset_integerHull S ⟨Set.mem_insert_of_mem 0 rfl, one_mem_intPoints⟩
    have hcomb : (1 / 2 : ℝ) • (0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • (1 : Fin 2 → ℝ) =
        fun _ ↦ 1 / 2 := by
      ext i
      norm_num
    rw [← hcomb]
    exact (convex_integerHull S) h0_hull h1_hull (by norm_num) (by norm_num) (by norm_num)
  rw [← ht] at hmid_hull
  rcases hmid_hull with h0 | h1
  · have h := congrFun h0 0
    norm_num at h
  · have h := congrFun (Set.mem_singleton_iff.mp h1) 0
    norm_num at h

/-- Combined nontrivial positive (rank `0` and rank `1`) and negative separation witness for
`HasChvatalRank` and `chvatalRank` on `Fin 2 → ℝ`. -/
theorem exists_nontrivial_hasChvatalRank_separation :
    ∃ (n : Type) (_ : Fintype n) (P₀ P₁ Q : Set (n → ℝ))
      (h₀ : HasChvatalRank P₀) (h₁ : HasChvatalRank P₁),
      Nontrivial (n → ℝ) ∧
        chvatalRank h₀ = 0 ∧
        chvatalRank h₁ = 1 ∧
        ¬ HasChvatalRank Q :=
  ⟨Fin 2, inferInstance,
    Set.Icc 0 1, Set.Icc 0 (fun _ ↦ 1 / 2), {0, 1},
    hasChvatalRank_Icc_zero_one_fin_two,
    hasChvatalRank_Icc_zero_half_fin_two,
    inferInstance,
    chvatalRank_Icc_zero_one_fin_two,
    chvatalRank_Icc_zero_half_fin_two,
    not_hasChvatalRank_pair_zero_one_fin_two⟩

end Witnesses
