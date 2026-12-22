/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank-Two Skew-Symmetric Bivectors and Baryshnikov–Schlafly Eigenpairs

This module develops the algebra, characteristic-free rank dichotomy, Euclidean Gram area, and
complex spectral eigenpairs of skew-symmetric outer-wedge matrices (matrix bivectors), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Skew-symmetric outer-wedge algebra**: for `a b : n → R`,
   `Matrix.skewOuter a b := vecMulVec a b - vecMulVec b a` defines the skew-symmetric matrix
   `a bᵀ - b aᵀ` together with its entry, symmetry, zero, trace, ring-homomorphism, and
   matrix-vector action identities.
2. **Characteristic-free linear-independence criterion and rank-(0, 2) dichotomy**: over any field
   `K`, `skewOuter a b = 0 ↔ ¬ LinearIndependent K ![a, b]` and `(skewOuter a b).rank` lies in
   `{0, 2}`, equaling `2` iff `LinearIndependent K ![a, b]` (equivalently `skewOuter a b ≠ 0`).
3. **Euclidean Gram parallelogram area and Baryshnikov–Schlafly complex eigenpairs**: over `ℝ`,
   `Matrix.skewOuterGramArea a b := √((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)` satisfies Lagrange's
   identity, positivity iff `LinearIndependent ℝ ![a, b]`, the Euclidean sine-angle formula
   `sin (angle a b) * ‖a‖₂ * ‖b‖₂`, and the Baryshnikov–Schlafly complex eigenpair equations for
   `± Complex.I * skewOuterGramArea a b` on `(skewOuter a b).map Complex.ofReal` (in both
   Gram-algebraic and angle-phase forms).
4. **Concrete witness**: an explicit `Fin 3` witness exhibiting both a non-orthogonal rank-2 pair
   and a collinear rank-0 pair.

## Main definitions

* `Matrix.skewOuter`: the skew-symmetric outer-wedge matrix `a bᵀ - b aᵀ`.
* `Matrix.skewOuterGramArea`: the Euclidean Gram parallelogram area
  `√((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)`.
* `Matrix.skewOuterEigenvecPos`, `Matrix.skewOuterEigenvecNeg`: the positive- and
  negative-frequency Baryshnikov–Schlafly complex eigenvectors of `(skewOuter a b).map ofReal`.

## Main results

* **Outer-wedge algebra**: `Matrix.skewOuter_self`, `Matrix.skewOuter_swap`,
  `Matrix.skewOuter_zero_left`, `Matrix.skewOuter_zero_right`, `Matrix.transpose_skewOuter`,
  `Matrix.diag_skewOuter`, `Matrix.trace_skewOuter`, `Matrix.map_skewOuter`,
  `Matrix.skewOuter_mulVec`.
* **Characteristic-free rank dichotomy**: `Matrix.skewOuter_eq_zero_iff`,
  `Matrix.skewOuter_ne_zero_iff`, `Matrix.range_mulVecLin_skewOuter_of_linearIndependent`,
  `Matrix.rank_skewOuter_eq_two_iff`, `Matrix.rank_skewOuter_of_ne_zero`,
  `Matrix.rank_skewOuter_eq_zero_or_two`.
* **Lagrange identity and Gram area**: `Matrix.sum_sq_skewOuter_apply`,
  `Matrix.sq_skewOuterGramArea`, `Matrix.skewOuterGramArea_pos_iff`,
  `Matrix.skewOuterGramArea_eq_zero_iff`, `Matrix.skewOuterGramArea_eq_sin_angle_mul_norm`.
* **Baryshnikov–Schlafly complex eigenpairs**: `Matrix.map_ofReal_skewOuter_mulVec_eigenvecPos`,
  `Matrix.map_ofReal_skewOuter_mulVec_eigenvecNeg`, `Matrix.skewOuterEigenvecPos_ne_zero`,
  `Matrix.skewOuterEigenvecNeg_ne_zero`, `Matrix.map_ofReal_skewOuter_mulVec_angle_pos`,
  `Matrix.map_ofReal_skewOuter_mulVec_angle_neg`.

## References

* Y. Baryshnikov and E. Schlafly, *Cyclicity in multivariate time series and applications to
  functional MRI data*, Ann. Appl. Stat. 10 (2016), no. 4, 2032–2057.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* J. Gallier, *Geometric Methods and Applications for Computer Science and Engineering*, 2nd ed.,
  Springer, New York, 2011, doi:10.1007/978-1-4419-9961-0.
* S. Axler, *Linear Algebra Done Right*, 4th ed., Undergraduate Texts in Mathematics, Springer,
  Cham, 2024, ISBN 978-3-031-41025-3, doi:10.1007/978-3-031-41026-0.
* Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process*, arXiv:2409.12102 (2024)
  (source licensed under CC BY 4.0).

## Tags

skew-symmetric matrix, bivector, rank two, Gram determinant, Lagrange identity, eigenpair
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Rank-2 Skew-Symmetric Bivector (`Matrix.skewOuter`) -/

section SkewOuterAlgebra

/-- The skew-symmetric outer-wedge matrix (bivector) `a bᵀ - b aᵀ` associated to `a b : n → R`,
with `(i, j)` entry `a i * b j - b i * a j`. -/
@[expose] def skewOuter {n R : Type*} [Mul R] [Sub R] (a b : n → R) : Matrix n n R :=
  vecMulVec a b - vecMulVec b a

theorem skewOuter_def {n R : Type*} [Mul R] [Sub R] (a b : n → R) :
    skewOuter a b = vecMulVec a b - vecMulVec b a :=
  rfl

@[simp, grind =]
theorem skewOuter_apply {n R : Type*} [Mul R] [Sub R] (a b : n → R) (i j : n) :
    skewOuter a b i j = a i * b j - b i * a j :=
  rfl

@[simp]
theorem skewOuter_self {n R : Type*} [Ring R] (a : n → R) :
    skewOuter a a = 0 :=
  sub_self _

/-- Swapping the two vectors negates `Matrix.skewOuter`. -/
theorem skewOuter_swap {n R : Type*} [Ring R] (a b : n → R) :
    skewOuter b a = -skewOuter a b :=
  (neg_sub _ _).symm

@[simp]
theorem skewOuter_zero_left {n R : Type*} [Ring R] (b : n → R) :
    skewOuter (0 : n → R) b = 0 := by
  simp [skewOuter_def]

@[simp]
theorem skewOuter_zero_right {n R : Type*} [Ring R] (a : n → R) :
    skewOuter a (0 : n → R) = 0 := by
  simp [skewOuter_def]

@[simp]
theorem transpose_skewOuter {n R : Type*} [CommRing R] (a b : n → R) :
    (skewOuter a b)ᵀ = -skewOuter a b := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, skewOuter_apply]
  ring

@[simp]
theorem diag_skewOuter {n R : Type*} [CommRing R] (a b : n → R) :
    diag (skewOuter a b) = 0 := by
  ext i
  simp [mul_comm]

@[simp]
theorem trace_skewOuter {n R : Type*} [CommRing R] [Fintype n] (a b : n → R) :
    trace (skewOuter a b) = 0 := by
  rw [trace, diag_skewOuter]
  simp

/-- Ring homomorphisms commute with `Matrix.skewOuter`. -/
theorem map_skewOuter {n R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b : n → R) :
    (skewOuter a b).map f = skewOuter (f ∘ a) (f ∘ b) := by
  ext i j
  simp

/-- Matrix-vector product action of `Matrix.skewOuter`: `(a bᵀ - b aᵀ) x = (b ⬝ᵥ x) a - (a ⬝ᵥ x) b`.
-/
theorem skewOuter_mulVec {n R : Type*} [CommRing R] [Fintype n] (a b x : n → R) :
    skewOuter a b *ᵥ x = (b ⬝ᵥ x) • a - (a ⬝ᵥ x) • b := by
  ext i
  simp only [mulVec, dotProduct, skewOuter_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  exact congrArg₂ Sub.sub
    (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

end SkewOuterAlgebra

section SkewOuterRank

variable {K n : Type*} [Field K]

/-- Over any field `K`, `skewOuter a b = 0` if and only if `![a, b]` is linearly dependent. -/
theorem skewOuter_eq_zero_iff (a b : n → K) :
    skewOuter a b = 0 ↔ ¬ LinearIndependent K ![a, b] := by
  refine ⟨fun h0 hli ↦ ?_, fun hdep ↦ ?_⟩
  · have ha : a ≠ 0 := hli.ne_zero 0
    obtain ⟨i, hai⟩ := Function.ne_iff.mp ha
    change a i ≠ 0 at hai
    have hb : b = (b i / a i) • a := by
      ext j
      have hij : a i * b j - b i * a j = 0 := by
        simpa [skewOuter_apply] using congr_fun (congr_fun h0 i) j
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hai]
      linear_combination hij
    have hrel : (b i / a i) • (![a, b] 0) + (-1 : K) • (![a, b] 1) = 0 := by
      change (b i / a i) • a + (-1 : K) • b = 0
      nth_rw 2 [hb]
      rw [neg_one_smul, add_neg_cancel]
    have hc := (LinearIndependent.pair_iff.mp hli) (b i / a i) (-1) hrel
    exact neg_ne_zero.mpr one_ne_zero hc.2
  · by_cases ha : a = 0
    · subst ha; simp
    · have hb_mem : b ∈ Submodule.span K {a} := by
        by_contra hnot
        refine hdep (LinearIndependent.pair_iff.mpr fun s t hst ↦ ?_)
        by_cases ht : t = 0
        · subst ht
          simp only [zero_smul, add_zero] at hst
          exact ⟨(smul_eq_zero.mp hst).resolve_right ha, rfl⟩
        · exfalso
          refine hnot (Submodule.mem_span_singleton.mpr ⟨-(s / t), ?_⟩)
          ext i
          have hi : s * a i + t * b i = 0 := by
            simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
              congr_fun hst i
          rw [Pi.smul_apply, smul_eq_mul, neg_mul, div_mul_eq_mul_div, ← neg_div, div_eq_iff ht]
          linear_combination -hi
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb_mem
      ext i j
      simp only [skewOuter_apply, Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
      ring

/-- Over any field `K`, `skewOuter a b ≠ 0` if and only if `![a, b]` is linearly independent. -/
theorem skewOuter_ne_zero_iff (a b : n → K) :
    skewOuter a b ≠ 0 ↔ LinearIndependent K ![a, b] := by
  rw [ne_eq, skewOuter_eq_zero_iff, not_not]

/-- Over any field `K` (characteristic-free), if `![a, b]` is linearly independent on a finite index
type `n`, then the column range of `skewOuter a b` equals `Submodule.span K {a, b}`. -/
theorem range_mulVecLin_skewOuter_of_linearIndependent [Fintype n] {a b : n → K}
    (hli : LinearIndependent K ![a, b]) :
    LinearMap.range (skewOuter a b).mulVecLin = Submodule.span K {a, b} := by
  classical
  apply le_antisymm
  · -- Step 1: every column image lies in `span {a, b}` by `skewOuter_mulVec`.
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, skewOuter_mulVec]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert a {b})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem a rfl)))
  · -- Step 2: pick a nonzero entry `d = a i * b j - b i * a j` and invert on columns `i`, `j`.
    have hne : skewOuter a b ≠ 0 := (skewOuter_ne_zero_iff a b).mpr hli
    have ⟨i, j, hij⟩ : ∃ i j, skewOuter a b i j ≠ 0 := by
      by_contra! hall
      exact hne (ext hall)
    set d : K := a i * b j - b i * a j
    have hd : d ≠ 0 := hij
    set R : Submodule K (n → K) := LinearMap.range (skewOuter a b).mulVecLin
    set u : n → K := (skewOuter a b).mulVecLin (Pi.single i 1)
    set v : n → K := (skewOuter a b).mulVecLin (Pi.single j 1)
    have hu_mem : u ∈ R := ⟨Pi.single i 1, rfl⟩
    have hv_mem : v ∈ R := ⟨Pi.single j 1, rfl⟩
    have hu_eq : u = b i • a - a i • b := by
      rw [show u = skewOuter a b *ᵥ Pi.single i 1 from rfl, skewOuter_mulVec]
      simp
    have hv_eq : v = b j • a - a j • b := by
      rw [show v = skewOuter a b *ᵥ Pi.single j 1 from rfl, skewOuter_mulVec]
      simp
    have hcomb_mem (c₁ c₂ : K) : d⁻¹ • (c₁ • v - c₂ • u) ∈ R :=
      R.smul_mem _ (R.sub_mem (R.smul_mem _ hv_mem) (R.smul_mem _ hu_mem))
    have ha_eq : d⁻¹ • (a i • v - a j • u) = a := by
      ext k
      simp only [hu_eq, hv_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hring : a i * (b j * a k - a j * b k) - a j * (b i * a k - a i * b k) = d * a k := by
        dsimp [d]; ring
      rw [hring, inv_mul_cancel_left₀ hd]
    have hb_eq : d⁻¹ • (b i • v - b j • u) = b := by
      ext k
      simp only [hu_eq, hv_eq, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hring : b i * (b j * a k - a j * b k) - b j * (b i * a k - a i * b k) = d * b k := by
        dsimp [d]; ring
      rw [hring, inv_mul_cancel_left₀ hd]
    rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · exact ha_eq ▸ hcomb_mem (w i) (w j)
    · exact hb_eq ▸ hcomb_mem (w i) (w j)

/-- Over any field `K`, `(skewOuter a b).rank = 2` if and only if `![a, b]` is linearly
independent. -/
theorem rank_skewOuter_eq_two_iff [Finite n] (a b : n → K) :
    (skewOuter a b).rank = 2 ↔ LinearIndependent K ![a, b] := by
  let _ : Fintype n := Fintype.ofFinite n
  refine ⟨fun hr ↦ ?_, fun hli ↦ ?_⟩
  · by_contra hdep
    rw [(skewOuter_eq_zero_iff a b).mpr hdep, rank_zero] at hr
    omega
  · rw [← Matrix.finrank_range_mulVecLin, range_mulVecLin_skewOuter_of_linearIndependent hli,
      show ({a, b} : Set (n → K)) = Set.range ![a, b] by ext x; simp [or_comm],
      finrank_span_eq_card hli, Fintype.card_fin]

/-- Over any field `K`, any nonzero skew-symmetric outer-wedge matrix `skewOuter a b` has rank `2`.
-/
theorem rank_skewOuter_of_ne_zero [Finite n] {a b : n → K} (hne : skewOuter a b ≠ 0) :
    (skewOuter a b).rank = 2 :=
  (rank_skewOuter_eq_two_iff a b).mpr ((skewOuter_ne_zero_iff a b).mp hne)

/-- Rank dichotomy for `Matrix.skewOuter` over any field `K`: its rank is either `0` or `2`. -/
theorem rank_skewOuter_eq_zero_or_two [Finite n] (a b : n → K) :
    (skewOuter a b).rank = 0 ∨ (skewOuter a b).rank = 2 := by
  by_cases h0 : skewOuter a b = 0
  · exact Or.inl (by rw [h0, rank_zero])
  · exact Or.inr (rank_skewOuter_of_ne_zero h0)

end SkewOuterRank

/-! ### 2. Euclidean Gram Area and Baryshnikov–Schlafly Complex Eigenpairs -/

section SkewOuterReal

variable {n : Type*} [Fintype n]

/-- The Euclidean Gram parallelogram area `√((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)` associated to
`a b : n → ℝ`. -/
@[expose] noncomputable def skewOuterGramArea (a b : n → ℝ) : ℝ :=
  Real.sqrt ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)

theorem skewOuterGramArea_def (a b : n → ℝ) :
    skewOuterGramArea a b = Real.sqrt ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) :=
  rfl

/-- `Matrix.skewOuterGramArea` is nonnegative. -/
theorem skewOuterGramArea_nonneg (a b : n → ℝ) :
    0 ≤ skewOuterGramArea a b :=
  Real.sqrt_nonneg _

/-- `Matrix.skewOuterGramArea` is symmetric in `a` and `b`. -/
theorem skewOuterGramArea_comm (a b : n → ℝ) :
    skewOuterGramArea a b = skewOuterGramArea b a := by
  rw [skewOuterGramArea_def, skewOuterGramArea_def, dotProduct_comm a b, mul_comm (a ⬝ᵥ a)]

@[simp]
theorem skewOuterGramArea_self (a : n → ℝ) :
    skewOuterGramArea a a = 0 := by
  simp [skewOuterGramArea_def, sq]

@[simp]
theorem skewOuterGramArea_zero_left (b : n → ℝ) :
    skewOuterGramArea (0 : n → ℝ) b = 0 := by
  simp [skewOuterGramArea_def]

@[simp]
theorem skewOuterGramArea_zero_right (a : n → ℝ) :
    skewOuterGramArea a (0 : n → ℝ) = 0 := by
  simp [skewOuterGramArea_def]

/-- **Lagrange's identity** for `Matrix.skewOuter`: the sum of squared entries of `skewOuter a b`
equals `2 * ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2)`. -/
theorem sum_sq_skewOuter_apply (a b : n → ℝ) :
    ∑ i : n, ∑ j : n, (skewOuter a b i j) ^ 2 =
      2 * ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) := by
  have hexp : ∀ i : n, (∑ j : n, (skewOuter a b i j) ^ 2) =
      a i ^ 2 * (b ⬝ᵥ b) - 2 * (a i * b i) * (a ⬝ᵥ b) + b i ^ 2 * (a ⬝ᵥ a) := by
    intro i
    have hterm : ∀ j : n, (skewOuter a b i j) ^ 2 =
        a i ^ 2 * (b j * b j) - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * (a j * a j) :=
      fun j ↦ by simp only [skewOuter_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have ha2 : (∑ i : n, a i ^ 2) = a ⬝ᵥ a := Finset.sum_congr rfl fun i _ ↦ sq (a i)
  have hb2 : (∑ i : n, b i ^ 2) = b ⬝ᵥ b := Finset.sum_congr rfl fun i _ ↦ sq (b i)
  have hab : (∑ i : n, 2 * (a i * b i)) = 2 * (a ⬝ᵥ b) := by
    rw [← Finset.mul_sum]; rfl
  rw [ha2, hb2, hab]
  ring

/-- Squaring `Matrix.skewOuterGramArea` recovers the Gram determinant
`(a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2`. -/
theorem sq_skewOuterGramArea (a b : n → ℝ) :
    (skewOuterGramArea a b) ^ 2 = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ i : n, ∑ j : n, (skewOuter a b i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [sum_sq_skewOuter_apply] at hsum_nonneg
  exact Real.sq_sqrt (by linarith)

/-- `0 < skewOuterGramArea a b` if and only if `![a, b]` is linearly independent over `ℝ`. -/
theorem skewOuterGramArea_pos_iff (a b : n → ℝ) :
    0 < skewOuterGramArea a b ↔ LinearIndependent ℝ ![a, b] := by
  rw [skewOuterGramArea_def, Real.sqrt_pos, ← skewOuter_ne_zero_iff]
  have hsum := sum_sq_skewOuter_apply a b
  have hsum_nonneg : 0 ≤ ∑ i : n, ∑ j : n, (skewOuter a b i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ ?_⟩
  · rw [h0] at hsum
    simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsum
    linarith
  · refine lt_of_le_of_ne (by linarith) fun hzero ↦ hne ?_
    have hsum0 : ∑ i : n, ∑ j : n, (skewOuter a b i j) ^ 2 = 0 := by linarith
    ext i j
    have hi0 : ∑ k : n, (skewOuter a b i k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        Finset.sum_nonneg fun s _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hij0 : (skewOuter a b i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hi0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij0

/-- `skewOuterGramArea a b = 0` if and only if `![a, b]` is linearly dependent over `ℝ`. -/
theorem skewOuterGramArea_eq_zero_iff (a b : n → ℝ) :
    skewOuterGramArea a b = 0 ↔ ¬ LinearIndependent ℝ ![a, b] := by
  rw [← skewOuterGramArea_pos_iff]
  exact ⟨fun h0 hpos ↦ hpos.ne' h0,
    fun hnot ↦ le_antisymm (not_lt.mp hnot) (skewOuterGramArea_nonneg a b)⟩

private lemma inner_toLp_eq_dotProduct (u v : n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

/-- **Euclidean sine-angle formula** for `Matrix.skewOuterGramArea`:
`skewOuterGramArea a b = sin (angle a b) * ‖a‖₂ * ‖b‖₂`. -/
theorem skewOuterGramArea_eq_sin_angle_mul_norm (a b : n → ℝ) :
    skewOuterGramArea a b =
      Real.sin (InnerProductGeometry.angle (WithLp.toLp 2 a) (WithLp.toLp 2 b)) *
        ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  rw [mul_assoc, InnerProductGeometry.sin_angle_mul_norm_mul_norm, skewOuterGramArea_def,
    inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct, sq]

/-- The Baryshnikov–Schlafly complex eigenvector of `(skewOuter a b).map Complex.ofReal` associated
to the eigenvalue `+Complex.I * skewOuterGramArea a b`. -/
@[expose] noncomputable def skewOuterEigenvecPos (a b : n → ℝ) : n → ℂ :=
  fun k ↦ (((a ⬝ᵥ b : ℝ) : ℂ) + Complex.I * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
    ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ)

theorem skewOuterEigenvecPos_def (a b : n → ℝ) :
    skewOuterEigenvecPos a b =
      fun k ↦ (((a ⬝ᵥ b : ℝ) : ℂ) + Complex.I * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
        ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ) :=
  rfl

@[simp, grind =]
theorem skewOuterEigenvecPos_apply (a b : n → ℝ) (k : n) :
    skewOuterEigenvecPos a b k =
      (((a ⬝ᵥ b : ℝ) : ℂ) + Complex.I * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
        ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ) :=
  rfl

/-- The Baryshnikov–Schlafly complex eigenvector of `(skewOuter a b).map Complex.ofReal` associated
to the eigenvalue `-Complex.I * skewOuterGramArea a b`. -/
@[expose] noncomputable def skewOuterEigenvecNeg (a b : n → ℝ) : n → ℂ :=
  fun k ↦ (((a ⬝ᵥ b : ℝ) : ℂ) - Complex.I * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
    ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ)

theorem skewOuterEigenvecNeg_def (a b : n → ℝ) :
    skewOuterEigenvecNeg a b =
      fun k ↦ (((a ⬝ᵥ b : ℝ) : ℂ) - Complex.I * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
        ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ) :=
  rfl

@[simp, grind =]
theorem skewOuterEigenvecNeg_apply (a b : n → ℝ) (k : n) :
    skewOuterEigenvecNeg a b k =
      (((a ⬝ᵥ b : ℝ) : ℂ) - Complex.I * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
        ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ) :=
  rfl

private lemma dotProduct_ofReal (u v : n → ℝ) :
    (Complex.ofRealHom ∘ u) ⬝ᵥ (Complex.ofRealHom ∘ v) = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [dotProduct]

private lemma map_ofReal_skewOuter_mulVec_eigenvec_aux (a b : n → ℝ) {s : ℂ} (hs : s ^ 2 = -1) :
    let v : n → ℂ := fun k ↦ (((a ⬝ᵥ b : ℝ) : ℂ) + s * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
      ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ)
    (skewOuter a b).map Complex.ofReal *ᵥ v = (s * (skewOuterGramArea a b : ℂ)) • v := by
  intro v
  change (skewOuter a b).map Complex.ofRealHom *ᵥ v = _
  rw [map_skewOuter, skewOuter_mulVec]
  set aC : n → ℂ := Complex.ofRealHom ∘ a
  set bC : n → ℂ := Complex.ofRealHom ∘ b
  set Δ : ℂ := (skewOuterGramArea a b : ℂ)
  have hvec : v = (((a ⬝ᵥ b : ℝ) : ℂ) + s * Δ) • aC - ((a ⬝ᵥ a : ℝ) : ℂ) • bC := by
    ext k; simp [v, aC, bC, Δ]
  have hprod_eq : ((a ⬝ᵥ a : ℝ) : ℂ) * ((b ⬝ᵥ b : ℝ) : ℂ) =
      Δ ^ 2 + ((a ⬝ᵥ b : ℝ) : ℂ) ^ 2 := by
    have hsq := congrArg (Complex.ofReal : ℝ → ℂ) (sq_skewOuterGramArea a b)
    push_cast at hsq
    dsimp [Δ]
    linear_combination -hsq
  have hba : bC ⬝ᵥ aC = ((a ⬝ᵥ b : ℝ) : ℂ) := by rw [dotProduct_ofReal, dotProduct_comm]
  rw [hvec, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, hba, dotProduct_ofReal b b, dotProduct_ofReal a a, dotProduct_ofReal a b]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ((a ⬝ᵥ a : ℝ) : ℂ) * ((b ⬝ᵥ b : ℝ) : ℂ) = Δ ^ 2 + ((a ⬝ᵥ b : ℝ) : ℂ) ^ 2 from hprod_eq]
  linear_combination -(Δ ^ 2 * aC k) * hs

/-- **Baryshnikov–Schlafly positive-frequency complex eigenpair identity.** For any `a b : n → ℝ`,
`((skewOuter a b).map Complex.ofReal) *ᵥ skewOuterEigenvecPos a b =
  (Complex.I * skewOuterGramArea a b) • skewOuterEigenvecPos a b`. -/
theorem map_ofReal_skewOuter_mulVec_eigenvecPos (a b : n → ℝ) :
    (skewOuter a b).map Complex.ofReal *ᵥ skewOuterEigenvecPos a b =
      (Complex.I * (skewOuterGramArea a b : ℂ)) • skewOuterEigenvecPos a b :=
  map_ofReal_skewOuter_mulVec_eigenvec_aux a b Complex.I_sq

/-- **Baryshnikov–Schlafly negative-frequency complex eigenpair identity.** For any `a b : n → ℝ`,
`((skewOuter a b).map Complex.ofReal) *ᵥ skewOuterEigenvecNeg a b =
  (-Complex.I * skewOuterGramArea a b) • skewOuterEigenvecNeg a b`. -/
theorem map_ofReal_skewOuter_mulVec_eigenvecNeg (a b : n → ℝ) :
    (skewOuter a b).map Complex.ofReal *ᵥ skewOuterEigenvecNeg a b =
      (-Complex.I * (skewOuterGramArea a b : ℂ)) • skewOuterEigenvecNeg a b := by
  have h := map_ofReal_skewOuter_mulVec_eigenvec_aux a b (s := -Complex.I) (by simp [Complex.I_sq])
  have hv : (fun k ↦ (((a ⬝ᵥ b : ℝ) : ℂ) + -Complex.I * (skewOuterGramArea a b : ℂ)) * (a k : ℂ) -
      ((a ⬝ᵥ a : ℝ) : ℂ) * (b k : ℂ)) = skewOuterEigenvecNeg a b := by
    ext k; simp [skewOuterEigenvecNeg_apply, sub_eq_add_neg]
  simpa only [hv] using h

/-- When `![a, b]` is linearly independent over `ℝ`, `skewOuterEigenvecPos a b` is nonzero. -/
theorem skewOuterEigenvecPos_ne_zero {a b : n → ℝ} (hli : LinearIndependent ℝ ![a, b]) :
    skewOuterEigenvecPos a b ≠ 0 := by
  have hΔ : 0 < skewOuterGramArea a b := (skewOuterGramArea_pos_iff a b).mpr hli
  obtain ⟨k, hak⟩ := Function.ne_iff.mp (hli.ne_zero 0)
  change a k ≠ 0 at hak
  intro h0
  have hk : skewOuterGramArea a b * a k = 0 := by
    simpa [skewOuterEigenvecPos_apply] using congrArg Complex.im (congr_fun h0 k)
  exact mul_ne_zero hΔ.ne' hak hk

/-- When `![a, b]` is linearly independent over `ℝ`, `skewOuterEigenvecNeg a b` is nonzero. -/
theorem skewOuterEigenvecNeg_ne_zero {a b : n → ℝ} (hli : LinearIndependent ℝ ![a, b]) :
    skewOuterEigenvecNeg a b ≠ 0 := by
  have hΔ : 0 < skewOuterGramArea a b := (skewOuterGramArea_pos_iff a b).mpr hli
  obtain ⟨k, hak⟩ := Function.ne_iff.mp (hli.ne_zero 0)
  change a k ≠ 0 at hak
  intro h0
  have hk : -(skewOuterGramArea a b * a k) = 0 := by
    simpa [skewOuterEigenvecNeg_apply] using congrArg Complex.im (congr_fun h0 k)
  exact neg_ne_zero.mpr (mul_ne_zero hΔ.ne' hak) hk

private lemma map_ofReal_skewOuter_mulVec_angle_aux (a b : n → ℝ) {s : ℂ} (hs : s ^ 2 = -1) :
    let x := WithLp.toLp 2 a
    let y := WithLp.toLp 2 b
    let θ := InnerProductGeometry.angle x y
    let e := Complex.cos (θ : ℂ) - s * Complex.sin (θ : ℂ)
    let w : n → ℂ := fun k ↦ (‖y‖ : ℂ) * (a k : ℂ) - e * (‖x‖ : ℂ) * (b k : ℂ)
    (skewOuter a b).map Complex.ofReal *ᵥ w = (s * (skewOuterGramArea a b : ℂ)) • w := by
  intro x y θ e w
  change (skewOuter a b).map Complex.ofRealHom *ᵥ w = _
  rw [map_skewOuter, skewOuter_mulVec]
  set aC : n → ℂ := Complex.ofRealHom ∘ a
  set bC : n → ℂ := Complex.ofRealHom ∘ b
  have hw : w = (‖y‖ : ℂ) • aC - (e * (‖x‖ : ℂ)) • bC := by ext k; simp [w, aC, bC]
  have hab_c : ((a ⬝ᵥ b : ℝ) : ℂ) = Complex.cos (θ : ℂ) * (‖x‖ : ℂ) * (‖y‖ : ℂ) := by
    have h : a ⬝ᵥ b = Real.cos θ * (‖x‖ * ‖y‖) := by
      rw [← inner_toLp_eq_dotProduct, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    rw [h]; push_cast; ring
  have haa_c : ((a ⬝ᵥ a : ℝ) : ℂ) = (‖x‖ : ℂ) ^ 2 := by
    have h : a ⬝ᵥ a = ‖x‖ ^ 2 := by rw [← inner_toLp_eq_dotProduct, real_inner_self_eq_norm_sq]
    rw [h]; push_cast; rfl
  have hbb_c : ((b ⬝ᵥ b : ℝ) : ℂ) = (‖y‖ : ℂ) ^ 2 := by
    have h : b ⬝ᵥ b = ‖y‖ ^ 2 := by rw [← inner_toLp_eq_dotProduct, real_inner_self_eq_norm_sq]
    rw [h]; push_cast; rfl
  have hΔ_c : (skewOuterGramArea a b : ℂ) = Complex.sin (θ : ℂ) * (‖x‖ : ℂ) * (‖y‖ : ℂ) := by
    rw [skewOuterGramArea_eq_sin_angle_mul_norm]; push_cast; rfl
  have hcs : Complex.sin (θ : ℂ) ^ 2 = 1 - Complex.cos (θ : ℂ) ^ 2 := by
    linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)
  have hba : bC ⬝ᵥ aC = ((a ⬝ᵥ b : ℝ) : ℂ) := by rw [dotProduct_ofReal, dotProduct_comm]
  rw [hw, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, hba, dotProduct_ofReal b b, dotProduct_ofReal a a, dotProduct_ofReal a b,
    hab_c, haa_c, hbb_c, hΔ_c]
  ext k
  simp only [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    ((‖x‖ : ℂ) ^ 2 * (‖y‖ : ℂ) * bC k) * hcs -
      (Complex.sin (θ : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 * (‖y‖ : ℂ) * bC k) * hs

/-- **Baryshnikov–Schlafly angle-phase positive-frequency eigenpair identity.** With
`θ = InnerProductGeometry.angle (WithLp.toLp 2 a) (WithLp.toLp 2 b)`, the phase-shifted linear
combination `‖b‖₂ • a - exp(-I * θ) • ‖a‖₂ • b` is an eigenvector of `(skewOuter a b).map ofReal`
with eigenvalue `Complex.I * skewOuterGramArea a b`. -/
theorem map_ofReal_skewOuter_mulVec_angle_pos (a b : n → ℝ) :
    let x := WithLp.toLp 2 a
    let y := WithLp.toLp 2 b
    let θ := InnerProductGeometry.angle x y
    let w : n → ℂ := fun k ↦ (‖y‖ : ℂ) * (a k : ℂ) -
      Complex.exp (-Complex.I * (θ : ℂ)) * (‖x‖ : ℂ) * (b k : ℂ)
    (skewOuter a b).map Complex.ofReal *ᵥ w =
      (Complex.I * (skewOuterGramArea a b : ℂ)) • w := by
  intro x y θ w
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hw : w = fun k ↦ (‖y‖ : ℂ) * (a k : ℂ) -
      (Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ)) * (‖x‖ : ℂ) * (b k : ℂ) := by
    ext k; dsimp only [w]; rw [hexp]
  rw [hw]
  exact map_ofReal_skewOuter_mulVec_angle_aux a b Complex.I_sq

/-- **Baryshnikov–Schlafly angle-phase negative-frequency eigenpair identity.** With
`θ = InnerProductGeometry.angle (WithLp.toLp 2 a) (WithLp.toLp 2 b)`, the phase-shifted linear
combination `‖b‖₂ • a - exp(I * θ) • ‖a‖₂ • b` is an eigenvector of `(skewOuter a b).map ofReal`
with eigenvalue `-Complex.I * skewOuterGramArea a b`. -/
theorem map_ofReal_skewOuter_mulVec_angle_neg (a b : n → ℝ) :
    let x := WithLp.toLp 2 a
    let y := WithLp.toLp 2 b
    let θ := InnerProductGeometry.angle x y
    let w : n → ℂ := fun k ↦ (‖y‖ : ℂ) * (a k : ℂ) -
      Complex.exp (Complex.I * (θ : ℂ)) * (‖x‖ : ℂ) * (b k : ℂ)
    (skewOuter a b).map Complex.ofReal *ᵥ w =
      (-Complex.I * (skewOuterGramArea a b : ℂ)) • w := by
  intro x y θ w
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) - (-Complex.I) * Complex.sin (θ : ℂ) := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    ring
  have hw : w = fun k ↦ (‖y‖ : ℂ) * (a k : ℂ) -
      (Complex.cos (θ : ℂ) - (-Complex.I) * Complex.sin (θ : ℂ)) * (‖x‖ : ℂ) * (b k : ℂ) := by
    ext k; simp [w, hexp]
  rw [hw]
  exact map_ofReal_skewOuter_mulVec_angle_aux a b (s := -Complex.I) (by simp [Complex.I_sq])

end SkewOuterReal

/-! ### 3. Concrete Witness -/

section Witness

/-- Concrete `Fin 3` witness for `Matrix.skewOuter`, `Matrix.skewOuterGramArea`, and the
Baryshnikov–Schlafly complex eigenpairs on a non-orthogonal pair `a = (1, 0, 0)`, `b = (3, 4, 0)`
alongside a collinear pair `a' = (1, 2, 3)`, `b' = (2, 4, 6)` with zero bivector and zero area. -/
theorem exists_skewOuter_fin_three_witness :
    let a : Fin 3 → ℝ := ![1, 0, 0]
    let b : Fin 3 → ℝ := ![3, 4, 0]
    let a' : Fin 3 → ℝ := ![1, 2, 3]
    let b' : Fin 3 → ℝ := ![2, 4, 6]
    a ⬝ᵥ b = 3 ∧
      (skewOuter a b).rank = 2 ∧
      skewOuterGramArea a b = 4 ∧
      skewOuterEigenvecPos a b ≠ 0 ∧
      (skewOuter a b).map Complex.ofReal *ᵥ skewOuterEigenvecPos a b =
        (4 * Complex.I) • skewOuterEigenvecPos a b ∧
      (skewOuter a b).map Complex.ofReal *ᵥ skewOuterEigenvecNeg a b =
        (-4 * Complex.I) • skewOuterEigenvecNeg a b ∧
      skewOuter a' b' = 0 ∧
      (skewOuter a' b').rank = 0 ∧
      skewOuterGramArea a' b' = 0 := by
  intro a b a' b'
  have hab : a ⬝ᵥ b = 3 := by simp [a, b, dotProduct, Fin.sum_univ_three]
  have haa : a ⬝ᵥ a = 1 := by simp [a, dotProduct, Fin.sum_univ_three]
  have hbb : b ⬝ᵥ b = 25 := by simp [b, dotProduct, Fin.sum_univ_three]; norm_num
  have hΔ : skewOuterGramArea a b = 4 := by
    rw [skewOuterGramArea_def, haa, hbb, hab, show (1 : ℝ) * 25 - 3 ^ 2 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hli : LinearIndependent ℝ ![a, b] :=
    (skewOuterGramArea_pos_iff a b).mp (by linarith)
  have h0' : skewOuter a' b' = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a', b', skewOuter_apply] <;> ring
  refine ⟨hab, (rank_skewOuter_eq_two_iff a b).mpr hli, hΔ, skewOuterEigenvecPos_ne_zero hli,
    ?_, ?_, h0', by rw [h0', rank_zero], ?_⟩
  · simpa [hΔ, mul_comm] using map_ofReal_skewOuter_mulVec_eigenvecPos a b
  · have h := map_ofReal_skewOuter_mulVec_eigenvecNeg a b
    rw [hΔ] at h
    simpa [show (-Complex.I * (4 : ℂ)) = -4 * Complex.I by ring] using h
  · rw [skewOuterGramArea_eq_zero_iff]
    exact (skewOuter_eq_zero_iff a' b').mp h0'

end Witness

end Matrix
