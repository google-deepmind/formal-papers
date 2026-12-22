module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain

/-!
# Linear Feasibility, Rational-Solution Density, and Unimodular Extension

This module provides four foundational linear-algebraic and polyhedral tools used in the
Einsiedler–Mouat–Tuncel decidability proof:

1. **Motzkin's transposition theorem** (`not_exists_mulVec_eq_and_pos_iff_motzkin`), derived over
   any linearly ordered field `K` from the Farkas feasibility alternative in
   `PaperLib.Optimization.IntegerProgramming.Basic`.
2. **Rational-solution density** (`exists_rat_mulVec_eq_near`): if a rational linear system
   `M *ᵥ x = b` has a real solution `x₀`, it has rational solutions arbitrarily close to `x₀`.
3. **Rational-cone avoidance** (`exists_int_avoid_rational_cones`): if a nonzero real vector `v₀`
   avoids finitely many projections of rational linear equality / strict-inequality cones, then
   some nonzero integer vector `w` also avoids all of them.
4. **Bézout unimodular extension** (`exists_intMatrix_inv_row0`): every nonzero integer vector
   `w : Fin k → ℤ` (`k ≥ 1`) is a positive integer multiple of the first row of a matrix in
   `GL_k(ℤ)`.

## Main declarations

* `PaperLib.not_exists_mulVec_eq_and_pos_iff_motzkin`: Motzkin's transposition theorem over any
  linearly ordered field `K`.
* `PaperLib.exists_rat_mulVec_eq_near`: density of rational solutions in real solution spaces of
  rational linear systems.
* `PaperLib.exists_int_avoid_rational_cones`: nonzero integer witness avoiding finitely many
  rational cone projections.
* `PaperLib.exists_intMatrix_inv_row0`: unimodular `GL_k(ℤ)` extension of a nonzero integer row.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Matrix

section Motzkin

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Motzkin's transposition theorem** over any linearly ordered field `K`: the mixed linear system
`A *ᵥ s = b₁` and `∀ r, 0 < (C *ᵥ s + b₂) r` is infeasible iff there exist `y : m₁ → K` and
`z : m₂ → K` with `0 ≤ z`, `Aᵀ *ᵥ y + Cᵀ *ᵥ z = 0`, and either `-y ⬝ᵥ b₁ + z ⬝ᵥ b₂ < 0` or
(`-y ⬝ᵥ b₁ + z ⬝ᵥ b₂ ≤ 0` and `∑ r, z r = 1`). -/
theorem not_exists_mulVec_eq_and_pos_iff_motzkin
    {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (b₁ : m₁ → K) (C : Matrix m₂ n K) (b₂ : m₂ → K) :
    (¬ ∃ s : n → K, A *ᵥ s = b₁ ∧ ∀ r : m₂, 0 < (C *ᵥ s + b₂) r) ↔
      ∃ (y : m₁ → K) (z : m₂ → K), (0 ≤ z) ∧ Aᵀ *ᵥ y + Cᵀ *ᵥ z = 0 ∧
        (-y ⬝ᵥ b₁ + z ⬝ᵥ b₂ < 0 ∨
          (-y ⬝ᵥ b₁ + z ⬝ᵥ b₂ ≤ 0 ∧ ∑ r : m₂, z r = 1)) := by
  classical
  constructor
  · intro hno
    -- Rewrite primal feasibility as a 4-block weak inequality system in `(s, lam)`.
    let M : Matrix ((m₁ ⊕ m₁) ⊕ (m₂ ⊕ Unit)) (n ⊕ Unit) K :=
      Matrix.of fun row col ↦
        match row, col with
        | Sum.inl (Sum.inl i), Sum.inl j => A i j
        | Sum.inl (Sum.inl i), Sum.inr _ => -b₁ i
        | Sum.inl (Sum.inr i), Sum.inl j => -A i j
        | Sum.inl (Sum.inr i), Sum.inr _ => b₁ i
        | Sum.inr (Sum.inl r), Sum.inl j => -C r j
        | Sum.inr (Sum.inl r), Sum.inr _ => -b₂ r
        | Sum.inr (Sum.inr _), Sum.inl _ => 0
        | Sum.inr (Sum.inr _), Sum.inr _ => -1
    let d : (m₁ ⊕ m₁) ⊕ (m₂ ⊕ Unit) → K :=
      Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) (Sum.elim (fun _ ↦ -1) (fun _ ↦ -1))
    have hno_weak : ¬ ∃ x : n ⊕ Unit → K, M *ᵥ x ≤ d := by
      rintro ⟨x, hx⟩
      let s' : n → K := fun j ↦ x (Sum.inl j)
      let lam : K := x (Sum.inr ())
      have hlam_ge : 1 ≤ lam := by
        have hrow := hx (Sum.inr (Sum.inr ()))
        simp only [M, d, mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
          neg_one_mul] at hrow
        linarith
      have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge
      have hAs' : A *ᵥ s' = lam • b₁ := by
        ext i
        have h1 := hx (Sum.inl (Sum.inl i))
        have h2 := hx (Sum.inl (Sum.inr i))
        simp only [M, d, mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, neg_mul] at h1 h2
        have hsum_neg : ∑ j : n, -(A i j * x (Sum.inl j)) = -(∑ j : n, A i j * x (Sum.inl j)) :=
          by rw [Finset.sum_neg_distrib]
        rw [hsum_neg] at h2
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, s', lam]
        linarith
      have hCs' : ∀ r : m₂, 1 ≤ (C *ᵥ s' + lam • b₂) r := by
        intro r
        have hrow := hx (Sum.inr (Sum.inl r))
        simp only [M, d, mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, Sum.elim_inr, Sum.elim_inl, neg_mul] at hrow
        have hsum_neg : ∑ j : n, -(C r j * x (Sum.inl j)) = -(∑ j : n, C r j * x (Sum.inl j)) :=
          by rw [Finset.sum_neg_distrib]
        rw [hsum_neg] at hrow
        simp only [Pi.add_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, s', lam]
        linarith
      refine hno ⟨lam⁻¹ • s', ?_, fun r ↦ ?_⟩
      · rw [mulVec_smul, hAs', smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      · have hpos := hCs' r
        have heq :
            (C *ᵥ (lam⁻¹ • s') + b₂) r = lam⁻¹ * (C *ᵥ s' + lam • b₂) r := by
          rw [mulVec_smul]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
        rw [heq]
        exact mul_pos (inv_pos.mpr hlam_pos) (lt_of_lt_of_le zero_lt_one hpos)
    have hdual := (not_iff_not.mpr (Matrix.exists_mulVec_le_iff_not_exists_dual M d)).mp hno_weak
    rw [not_not] at hdual
    obtain ⟨w, hw_nn, hMw, hwd⟩ := hdual
    let y₁ : m₁ → K := fun i ↦ w (Sum.inl (Sum.inl i))
    let y₂ : m₁ → K := fun i ↦ w (Sum.inl (Sum.inr i))
    let z : m₂ → K := fun r ↦ w (Sum.inr (Sum.inl r))
    let u : K := w (Sum.inr (Sum.inr ()))
    let y : m₁ → K := y₂ - y₁
    have hz_nn : 0 ≤ z := fun r ↦ hw_nn (Sum.inr (Sum.inl r))
    have hu_nn : 0 ≤ u := hw_nn (Sum.inr (Sum.inr ()))
    have hcol_s : Aᵀ *ᵥ y + Cᵀ *ᵥ z = 0 := by
      ext j
      have hj := congr_fun hMw (Sum.inl j)
      simp only [mulVec, dotProduct, transpose_apply, M, of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, Pi.zero_apply, neg_mul, zero_mul, Finset.sum_neg_distrib,
        add_zero] at hj
      simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Pi.sub_apply, Pi.zero_apply,
        y, y₁, y₂, z, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hcol_lam : -y ⬝ᵥ b₁ + z ⬝ᵥ b₂ = -u := by
      have hlam := congr_fun hMw (Sum.inr ())
      simp only [mulVec, dotProduct, transpose_apply, M, of_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at hlam
      have hy_dot : y ⬝ᵥ b₁ = y₂ ⬝ᵥ b₁ - y₁ ⬝ᵥ b₁ := by
        simp only [dotProduct, y, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hz_dot : z ⬝ᵥ b₂ = ∑ r : m₂, b₂ r * z r :=
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      have hy1_dot : y₁ ⬝ᵥ b₁ = ∑ i : m₁, b₁ i * y₁ i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hy2_dot : y₂ ⬝ᵥ b₁ = ∑ i : m₁, b₁ i * y₂ i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      simp only [neg_dotProduct, y₁, y₂, z, u] at hy_dot hz_dot hy1_dot hy2_dot ⊢
      linarith
    have hsum_pos : 0 < u + ∑ r : m₂, z r := by
      simp only [dotProduct, d, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
        Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, mul_neg, mul_one,
        Finset.sum_neg_distrib] at hwd
      simp only [z, u]
      linarith
    by_cases hu_pos : 0 < u
    · refine ⟨y, z, hz_nn, hcol_s, Or.inl ?_⟩
      linarith
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hu_pos) hu_nn
      have hZ_pos : 0 < ∑ r : m₂, z r := by linarith
      let invZ : K := (∑ r : m₂, z r)⁻¹
      have hinvZ_pos : 0 < invZ := inv_pos.mpr hZ_pos
      refine ⟨invZ • y, invZ • z, fun r ↦ mul_nonneg hinvZ_pos.le (hz_nn r), ?_,
        Or.inr ⟨?_, ?_⟩⟩
      · rw [mulVec_smul, mulVec_smul, ← smul_add, hcol_s, smul_zero]
      · have hlin : -(invZ • y) ⬝ᵥ b₁ + (invZ • z) ⬝ᵥ b₂ =
            invZ * (-y ⬝ᵥ b₁ + z ⬝ᵥ b₂) := by
          simp only [neg_dotProduct, smul_dotProduct, smul_eq_mul]
          ring
        rw [hlin, hcol_lam, hu0, neg_zero, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, invZ]
        exact inv_mul_cancel₀ hZ_pos.ne'
  · rintro ⟨y, z, hz_nn, hdual, hneg⟩ ⟨s, hs_eq, hs_pos⟩
    have hpair : -y ⬝ᵥ b₁ + z ⬝ᵥ b₂ = z ⬝ᵥ (C *ᵥ s + b₂) := by
      have h0 : (Aᵀ *ᵥ y + Cᵀ *ᵥ z) ⬝ᵥ s = 0 := by rw [hdual, zero_dotProduct]
      have hA : (Aᵀ *ᵥ y) ⬝ᵥ s = y ⬝ᵥ (A *ᵥ s) := by
        simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hC : (Cᵀ *ᵥ z) ⬝ᵥ s = z ⬝ᵥ (C *ᵥ s) := by
        simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [add_dotProduct, hA, hC, hs_eq] at h0
      rw [dotProduct_add]
      simp only [neg_dotProduct]
      linarith
    have hsum_nn : 0 ≤ z ⬝ᵥ (C *ᵥ s + b₂) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hz_nn r) (hs_pos r).le
    rcases hneg with hlt | ⟨hle, hsum1⟩
    · linarith
    · have hlt_pos : 0 < z ⬝ᵥ (C *ᵥ s + b₂) := by
        have hex : ∃ r : m₂, 0 < z r := by
          by_contra hno
          push Not at hno
          have hz0 : ∀ r : m₂, z r = 0 := fun r ↦ le_antisymm (hno r) (hz_nn r)
          have h0 : ∑ r : m₂, z r = 0 := Finset.sum_eq_zero fun r _ ↦ hz0 r
          linarith
        obtain ⟨r₀, hr₀⟩ := hex
        have hterm : 0 < z r₀ * (C *ᵥ s + b₂) r₀ := mul_pos hr₀ (hs_pos r₀)
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (fun r _ ↦ mul_nonneg (hz_nn r) (hs_pos r).le) (Finset.mem_univ r₀))
      linarith

end Motzkin

section RationalDensity

/-- Map a rational vector `x : ι → ℚ` into `ι → ℝ`. -/
def ratVecToReal {ι : Type*} (x : ι → ℚ) : ι → ℝ :=
  fun i ↦ (x i : ℝ)

@[simp]
theorem ratVecToReal_apply {ι : Type*} (x : ι → ℚ) (i : ι) :
    ratVecToReal x i = (x i : ℝ) := by rfl

/-- **Rational-solution density**: if a rational linear system `M *ᵥ x = b` admits a real solution
`x₀`, then for every `ε > 0` there is a rational solution `x` within `ε` of `x₀` in every
coordinate. -/
theorem exists_rat_mulVec_eq_near {p q : Type*} [Finite p] [Fintype q]
    (M : Matrix p q ℚ) (b : p → ℚ) (x₀ : q → ℝ)
    (hx₀ : M.map (algebraMap ℚ ℝ) *ᵥ x₀ = ratVecToReal b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : q → ℚ, M *ᵥ x = b ∧ ∀ j : q, |(x j : ℝ) - x₀ j| < ε := by
  classical
  let _ : Fintype p := Fintype.ofFinite p
  -- Decompose `q → ℚ = K ⊕ W` where `K = ker (M *ᵥ ·)` and `W` is a complement.
  let f : (q → ℚ) →ₗ[ℚ] (p → ℚ) := Matrix.mulVecLin M
  let K : Submodule ℚ (q → ℚ) := LinearMap.ker f
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  let bK := Module.finBasis ℚ K
  let bW := Module.finBasis ℚ W
  let eQW :
      Module.Basis (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ W)) ℚ (q → ℚ) :=
    (bK.prod bW).map (Submodule.prodEquivOfIsCompl K W hKW)
  -- `f` is injective on `W`, so `f '' bW` is linearly independent in `p → ℚ`.
  let R : Submodule ℚ (p → ℚ) := LinearMap.range f
  obtain ⟨U, hRU⟩ := Submodule.exists_isCompl R
  have hfW_inj : Function.Injective (f.domRestrict W) := by
    intro w₁ w₂ h
    have hsub : (w₁ : q → ℚ) - (w₂ : q → ℚ) ∈ K := by
      change f ((w₁ : q → ℚ) - (w₂ : q → ℚ)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have hWmem : (w₁ : q → ℚ) - (w₂ : q → ℚ) ∈ W := W.sub_mem w₁.property w₂.property
    have h0 : (w₁ : q → ℚ) - (w₂ : q → ℚ) = 0 :=
      (Submodule.mem_bot ℚ).mp (hKW.disjoint.le_bot ⟨hsub, hWmem⟩)
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hfW_surj : Function.Surjective (f.rangeRestrict.comp (Submodule.subtype W)) := by
    rintro ⟨y, ⟨v, rfl⟩⟩
    have hv : v ∈ K ⊔ W := by rw [hKW.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply,
      map_add, LinearMap.mem_ker.mp hk, zero_add]
  let eWtoR : W ≃ₗ[ℚ] R :=
    LinearEquiv.ofBijective (f.rangeRestrict.comp (Submodule.subtype W))
      ⟨fun w₁ w₂ h ↦ hfW_inj (congr_arg Subtype.val h), hfW_surj⟩
  let bR : Module.Basis (Fin (Module.finrank ℚ W)) ℚ R := bW.map eWtoR
  let bU := Module.finBasis ℚ U
  let ePU :
      Module.Basis (Fin (Module.finrank ℚ W) ⊕ Fin (Module.finrank ℚ U)) ℚ (p → ℚ) :=
    (bR.prod bU).map (Submodule.prodEquivOfIsCompl R U hRU)
  -- Build transition matrices `P, Qmat` (for `eQW`) and `Sinv` (for `ePU.repr`).
  let P : Matrix q (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ W)) ℚ :=
    Matrix.of fun j t ↦ eQW t j
  let Qmat : Matrix (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ W)) q ℚ :=
    Matrix.of fun t j ↦ eQW.repr (Pi.single j 1) t
  let Sinv : Matrix (Fin (Module.finrank ℚ W) ⊕ Fin (Module.finrank ℚ U)) p ℚ :=
    Matrix.of fun t i ↦ ePU.repr (Pi.single i 1) t
  -- Verify `P * Qmat = 1` over `ℚ`.
  have hP_mulVec : ∀ u, P *ᵥ u = ∑ t, u t • eQW t := by
    intro u
    ext j
    simp only [mulVec, dotProduct, P, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  have hQ_mulVec : ∀ v : q → ℚ, Qmat *ᵥ v = eQW.repr v := by
    intro v
    ext t
    have hv : v = ∑ j : q, v j • Pi.single j (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    have hsum : ∀ s : Finset q,
        (∑ j ∈ s, eQW.repr (v j • Pi.single j 1)) t =
          ∑ j ∈ s, (eQW.repr (v j • Pi.single j 1)) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum Finset.univ]
    simp only [mulVec, dotProduct, Qmat, of_apply, map_smul, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hSinv_mulVec : ∀ y : p → ℚ, Sinv *ᵥ y = ePU.repr y := by
    intro y
    ext t
    have hy : y = ∑ i : p, y i • Pi.single i (1 : ℚ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    have hsum : ∀ s : Finset p,
        (∑ i ∈ s, ePU.repr (y i • Pi.single i 1)) t =
          ∑ i ∈ s, (ePU.repr (y i • Pi.single i 1)) t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum Finset.univ]
    simp only [mulVec, dotProduct, Sinv, of_apply, map_smul, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hPQ : P * Qmat = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hQ_mulVec, hP_mulVec, Matrix.one_mulVec]
    exact eQW.sum_repr (Pi.single j 1)
  have hSinv_M_P : ∀ t, Sinv *ᵥ (M *ᵥ (eQW t)) =
      match t with
      | Sum.inl _ => 0
      | Sum.inr c => Pi.single (Sum.inl c) 1 := by
    intro t
    rw [hSinv_mulVec]
    cases t with
    | inl a =>
      have hk : eQW (Sum.inl a) ∈ K := by
        have hval : eQW (Sum.inl a) = (bK a : q → ℚ) := by
          simp only [eQW, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl]
          change (bK a : q → ℚ) + 0 = (bK a : q → ℚ)
          exact add_zero _
        rw [hval]
        exact (bK a).property
      have h0 : M *ᵥ eQW (Sum.inl a) = 0 := LinearMap.mem_ker.mp hk
      rw [h0, map_zero]
      rfl
    | inr c =>
      have hMe : M *ᵥ eQW (Sum.inr c) = ePU (Sum.inl c) := by
        have h1 : eQW (Sum.inr c) = (bW c : q → ℚ) := by
          simp only [eQW, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr]
          change (0 : q → ℚ) + (bW c : q → ℚ) = (bW c : q → ℚ)
          exact zero_add _
        have h2 : ePU (Sum.inl c) = (bR c : p → ℚ) := by
          simp only [ePU, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl]
          change (bR c : p → ℚ) + 0 = (bR c : p → ℚ)
          exact add_zero _
        rw [h1, h2]
        rfl
      rw [hMe, ePU.repr_self]
      ext s
      simp [Finsupp.single_apply, Pi.single_apply]
  -- Matrix identity: `Sinv * M * P` is block-diagonal `(0, I; 0, 0)`.
  let D : Matrix (Fin (Module.finrank ℚ W) ⊕ Fin (Module.finrank ℚ U))
      (Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ W)) ℚ :=
    Matrix.of fun r t ↦
      match r, t with
      | Sum.inl c₁, Sum.inr c₂ => if c₁ = c₂ then 1 else 0
      | _, _ => 0
  have hSMP : Sinv * M * P = D := by
    apply Matrix.ext_of_mulVec_single
    intro t
    have hPt : P *ᵥ Pi.single t 1 = eQW t := by
      rw [hP_mulVec]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'; simp [Pi.single_eq_of_ne ht']
      · intro hnot; exact (hnot (Finset.mem_univ t)).elim
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPt, hSinv_M_P t]
    ext r
    cases t with
    | inl a =>
      simp only [D, mulVec, dotProduct, of_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single (Sum.inl a)]
      · cases r <;> simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    | inr c =>
      simp only [D, mulVec, dotProduct, of_apply]
      rw [Finset.sum_eq_single (Sum.inr c)]
      · cases r with
        | inl c' => simp [Pi.single_apply, eq_comm]
        | inr u' => simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Map the matrix identities to `ℝ`.
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hPQ_R : P.map φ * Qmat.map φ = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hSMP_R : Sinv.map φ * M.map φ * P.map φ = D.map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hSMP]
  let u₀ := Qmat.map φ *ᵥ x₀
  have hPx0 : P.map φ *ᵥ u₀ = x₀ := by
    rw [Matrix.mulVec_mulVec, hPQ_R, Matrix.one_mulVec]
  -- Apply `Sinv.map φ` to `M.map φ *ᵥ x₀ = ratVecToReal b`.
  have hDu0 : D.map φ *ᵥ u₀ = ratVecToReal (Sinv *ᵥ b) := by
    have h1 : Sinv.map φ *ᵥ (M.map φ *ᵥ (P.map φ *ᵥ u₀)) =
        Sinv.map φ *ᵥ ratVecToReal b := by
      rw [hPx0, hx₀]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSMP_R] at h1
    rw [h1]
    ext r
    simp only [mulVec, dotProduct, Matrix.map_apply, ratVecToReal, φ, eq_ratCast, Rat.cast_sum,
      Rat.cast_mul]
  let sb : Fin (Module.finrank ℚ W) ⊕ Fin (Module.finrank ℚ U) → ℚ := Sinv *ᵥ b
  have hsb_U : ∀ u : Fin (Module.finrank ℚ U), sb (Sum.inr u) = 0 := by
    intro u
    have h := congr_fun hDu0 (Sum.inr u)
    have h0 : (D.map φ *ᵥ u₀) (Sum.inr u) = 0 := by
      simp only [mulVec, dotProduct, Matrix.map_apply, D, of_apply, map_zero, zero_mul,
        Finset.sum_const_zero]
    rw [h0] at h
    exact Rat.cast_eq_zero.mp h.symm
  have hu0_W : ∀ c : Fin (Module.finrank ℚ W), u₀ (Sum.inr c) = (sb (Sum.inl c) : ℝ) := by
    intro c
    have h := congr_fun hDu0 (Sum.inl c)
    have h1 : (D.map φ *ᵥ u₀) (Sum.inl c) = u₀ (Sum.inr c) := by
      simp only [mulVec, dotProduct, Matrix.map_apply, D, of_apply, Fintype.sum_sum_type,
        map_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Ne.symm hc']
      · intro hnot; exact (hnot (Finset.mem_univ c)).elim
    rw [h1] at h
    exact h
  -- Approximate `u₀ (Sum.inl a)` by rationals `uK_q a` within `δ`.
  let Cnorm : ℝ :=
    1 + ∑ j : q, ∑ a : Fin (Module.finrank ℚ K), |(P j (Sum.inl a) : ℝ)|
  have hCnorm_pos : 0 < Cnorm := by
    have : 0 ≤ ∑ j : q, ∑ a : Fin (Module.finrank ℚ K), |(P j (Sum.inl a) : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let δ : ℝ := ε / Cnorm
  have hδ_pos : 0 < δ := div_pos hε hCnorm_pos
  have huK_ex : ∀ a : Fin (Module.finrank ℚ K),
      ∃ r : ℚ, |(r : ℝ) - u₀ (Sum.inl a)| < δ := by
    intro a
    obtain ⟨r, hr1, hr2⟩ :=
      exists_rat_btwn (show u₀ (Sum.inl a) - δ < u₀ (Sum.inl a) + δ by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  let uK_q : Fin (Module.finrank ℚ K) → ℚ := fun a ↦ Classical.choose (huK_ex a)
  have huK_spec : ∀ a, |(uK_q a : ℝ) - u₀ (Sum.inl a)| < δ :=
    fun a ↦ Classical.choose_spec (huK_ex a)
  let u_q : Fin (Module.finrank ℚ K) ⊕ Fin (Module.finrank ℚ W) → ℚ :=
    Sum.elim uK_q (fun c ↦ sb (Sum.inl c))
  refine ⟨P *ᵥ u_q, ?_, fun j ↦ ?_⟩
  · -- Verify `M *ᵥ (P *ᵥ u_q) = b` by applying the injective map `Sinv *ᵥ · = ePU.repr`.
    have hEq : Sinv *ᵥ (M *ᵥ (P *ᵥ u_q)) = Sinv *ᵥ b := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSMP]
      ext r
      cases r with
      | inl c =>
        simp only [D, mulVec, dotProduct, of_apply, Fintype.sum_sum_type, zero_mul,
          Finset.sum_const_zero, zero_add, u_q, Sum.elim_inr]
        rw [Finset.sum_eq_single c]
        · simp [sb, mulVec, dotProduct]
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro hnot; exact (hnot (Finset.mem_univ c)).elim
      | inr u =>
        simp only [D, mulVec, dotProduct, of_apply, zero_mul, Finset.sum_const_zero]
        exact (hsb_U u).symm
    rw [hSinv_mulVec, hSinv_mulVec] at hEq
    exact ePU.repr.injective (Finsupp.ext (congr_fun hEq))
  · -- Bound `|((P *ᵥ u_q) j : ℝ) - x₀ j| < ε`.
    have hdiff : ((P *ᵥ u_q) j : ℝ) - x₀ j =
        ∑ a : Fin (Module.finrank ℚ K),
          (P j (Sum.inl a) : ℝ) * ((uK_q a : ℝ) - u₀ (Sum.inl a)) := by
      have hx0j : x₀ j = (P.map φ *ᵥ u₀) j := (congr_fun hPx0 j).symm
      rw [hx0j]
      simp only [mulVec, dotProduct, Matrix.map_apply, φ, eq_ratCast, Fintype.sum_sum_type,
        Rat.cast_add, Rat.cast_sum, Rat.cast_mul, u_q, Sum.elim_inl, Sum.elim_inr, hu0_W]
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hdiff]
    calc
      |∑ a : Fin (Module.finrank ℚ K),
          (P j (Sum.inl a) : ℝ) * ((uK_q a : ℝ) - u₀ (Sum.inl a))|
          ≤ ∑ a : Fin (Module.finrank ℚ K),
              |(P j (Sum.inl a) : ℝ)| * |(uK_q a : ℝ) - u₀ (Sum.inl a)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            rw [abs_mul]
      _ ≤ ∑ a : Fin (Module.finrank ℚ K), |(P j (Sum.inl a) : ℝ)| * δ := by
            refine Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (huK_spec a).le (abs_nonneg _)
      _ = (∑ a : Fin (Module.finrank ℚ K), |(P j (Sum.inl a) : ℝ)|) * δ := by
            rw [← Finset.sum_mul]
      _ < Cnorm * δ := by
            have hlt : ∑ a : Fin (Module.finrank ℚ K), |(P j (Sum.inl a) : ℝ)| < Cnorm := by
              have hle := Finset.single_le_sum
                (f := fun j' : q ↦ ∑ a : Fin (Module.finrank ℚ K), |(P j' (Sum.inl a) : ℝ)|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ j)
              linarith
            exact mul_lt_mul_of_pos_right hlt hδ_pos
      _ = ε := by
            simp only [δ]
            exact mul_div_cancel₀ ε hCnorm_pos.ne'

/-- A finite rational-cone specification: all `v : Fin k → ℝ` for which there exists
`s : Fin n → ℝ` with `A *ᵥ s = B *ᵥ v` and `∀ r, 0 < (C *ᵥ s + D *ᵥ v) r`. -/
structure RatConeSpec (k n : ℕ) where
  /-- Number of linear equality constraints. -/
  mEq : ℕ
  /-- Number of strict linear inequality constraints. -/
  mGt : ℕ
  /-- Equality-constraint matrix on existential variables `s`. -/
  A : Matrix (Fin mEq) (Fin n) ℚ
  /-- Equality-constraint right-hand matrix on parameters `v`. -/
  B : Matrix (Fin mEq) (Fin k) ℚ
  /-- Strict-inequality matrix on existential variables `s`. -/
  C : Matrix (Fin mGt) (Fin n) ℚ
  /-- Strict-inequality matrix on parameters `v`. -/
  D : Matrix (Fin mGt) (Fin k) ℚ

/-- Membership of `v : Fin k → ℝ` in the projection of the rational cone `spec`. -/
def memRatCone {k n : ℕ} (spec : RatConeSpec k n) (v : Fin k → ℝ) : Prop :=
  ∃ s : Fin n → ℝ,
    spec.A.map (algebraMap ℚ ℝ) *ᵥ s = spec.B.map (algebraMap ℚ ℝ) *ᵥ v ∧
    ∀ r : Fin spec.mGt,
      0 < (spec.C.map (algebraMap ℚ ℝ) *ᵥ s + spec.D.map (algebraMap ℚ ℝ) *ᵥ v) r

theorem memRatCone_def {k n : ℕ} (spec : RatConeSpec k n) (v : Fin k → ℝ) :
    memRatCone spec v ↔
      ∃ s : Fin n → ℝ,
        spec.A.map (algebraMap ℚ ℝ) *ᵥ s = spec.B.map (algebraMap ℚ ℝ) *ᵥ v ∧
        ∀ r : Fin spec.mGt,
          0 < (spec.C.map (algebraMap ℚ ℝ) *ᵥ s + spec.D.map (algebraMap ℚ ℝ) *ᵥ v) r := by
  rfl

/-- **Rational-cone avoidance**: if a nonzero real vector `v₀ : Fin k → ℝ` lies outside finitely
many rational cone projections `memRatCone (specs t)`, then there exists a nonzero integer vector
`w : Fin k → ℤ` whose cast to `ℝ` also lies outside all of them. -/
theorem exists_int_avoid_rational_cones {k n : ℕ} {ι : Type*} [Finite ι]
    (specs : ι → RatConeSpec k n) (v₀ : Fin k → ℝ) (hv₀ : v₀ ≠ 0)
    (havoid : ∀ t : ι, ¬ memRatCone (specs t) v₀) :
    ∃ w : Fin k → ℤ, w ≠ 0 ∧
      ∀ t : ι, ¬ memRatCone (specs t) (fun j ↦ (w j : ℝ)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  -- The rational linear relations satisfied by `v₀` form a finite-dimensional `ℚ`-subspace.
  let Rel : Submodule ℚ (Fin k → ℚ) :=
    { carrier := { a | (ratVecToReal a) ⬝ᵥ v₀ = 0 }
      add_mem' := fun {a b} ha hb ↦ by
        change ratVecToReal (a + b) ⬝ᵥ v₀ = 0
        have h : ratVecToReal (a + b) = ratVecToReal a + ratVecToReal b := by
          ext j; simp [ratVecToReal]
        rw [h, add_dotProduct]
        have ha' : ratVecToReal a ⬝ᵥ v₀ = 0 := ha
        have hb' : ratVecToReal b ⬝ᵥ v₀ = 0 := hb
        linarith
      zero_mem' := by
        change ratVecToReal (0 : Fin k → ℚ) ⬝ᵥ v₀ = 0
        have h : ratVecToReal (0 : Fin k → ℚ) = 0 := by ext j; simp [ratVecToReal]
        rw [h, zero_dotProduct]
      smul_mem' := fun c {a} ha ↦ by
        change ratVecToReal (c • a) ⬝ᵥ v₀ = 0
        have h : ratVecToReal (c • a) = (c : ℝ) • ratVecToReal a := by
          ext j; simp [ratVecToReal]
        rw [h, smul_dotProduct, smul_eq_mul]
        have ha' : ratVecToReal a ⬝ᵥ v₀ = 0 := ha
        rw [ha', mul_zero] }
  let bRel := Module.finBasis ℚ Rel
  let Mrel : Matrix (Fin (Module.finrank ℚ Rel)) (Fin k) ℚ :=
    Matrix.of fun r j ↦ (bRel r : Fin k → ℚ) j
  have hv₀_rel : Mrel.map φ *ᵥ v₀ =
      ratVecToReal (0 : Fin (Module.finrank ℚ Rel) → ℚ) := by
    ext r
    simp only [mulVec, dotProduct, Matrix.map_apply, Mrel, of_apply, ratVecToReal, Pi.zero_apply,
      Rat.cast_zero]
    exact (bRel r).property
  have hrel_imp : ∀ (v : Fin k → ℝ),
      Mrel.map φ *ᵥ v = ratVecToReal (0 : Fin (Module.finrank ℚ Rel) → ℚ) →
      ∀ a : Fin k → ℚ, ratVecToReal a ⬝ᵥ v₀ = 0 → ratVecToReal a ⬝ᵥ v = 0 := by
    intro v hv a ha
    have ha_mem : a ∈ Rel := ha
    have ha_eq : (⟨a, ha_mem⟩ : Rel) = ∑ r, bRel.repr ⟨a, ha_mem⟩ r • bRel r :=
      (bRel.sum_repr ⟨a, ha_mem⟩).symm
    have hvec : ratVecToReal a =
        ∑ r, ((bRel.repr ⟨a, ha_mem⟩ r : ℚ) : ℝ) •
          ratVecToReal (bRel r : Fin k → ℚ) := by
      ext j
      have hj := congr_fun (congr_arg Subtype.val ha_eq) j
      simp only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul] at hj
      simp only [ratVecToReal, hj, Rat.cast_sum, Rat.cast_mul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hvec, sum_dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    have hr := congr_fun hv r
    simp only [mulVec, dotProduct, Matrix.map_apply, Mrel, of_apply, ratVecToReal, Pi.zero_apply,
      Rat.cast_zero, φ, eq_ratCast] at hr
    change ((bRel.repr ⟨a, ha_mem⟩ r : ℚ) : ℝ) *
      (∑ j : Fin k, ((bRel r : Fin k → ℚ) j : ℝ) * v j) = 0
    rw [hr, mul_zero]
  -- For each `t : ι`, find `δ_t > 0` such that any `v` with `Mrel v = 0` and
  -- `‖v - v₀‖_∞ < δ_t` avoids `memRatCone (specs t)`.
  have hlocal : ∀ t : ι, ∃ δ : ℝ, 0 < δ ∧
      ∀ v : Fin k → ℝ,
        Mrel.map φ *ᵥ v = ratVecToReal (0 : Fin (Module.finrank ℚ Rel) → ℚ) →
        (∀ j : Fin k, |v j - v₀ j| < δ) → ¬ memRatCone (specs t) v := by
    intro t
    let sp := specs t
    have hmotz := (not_exists_mulVec_eq_and_pos_iff_motzkin
      (sp.A.map φ) (sp.B.map φ *ᵥ v₀) (sp.C.map φ) (sp.D.map φ *ᵥ v₀)).mp (havoid t)
    -- Helper: rewrite `-y ⬝ᵥ (B v) + z ⬝ᵥ (D v)` as `(-Bᵀ y + Dᵀ z) ⬝ᵥ v`.
    have hdot_v : ∀ (y : Fin sp.mEq → ℝ) (z : Fin sp.mGt → ℝ) (v : Fin k → ℝ),
        -y ⬝ᵥ (sp.B.map φ *ᵥ v) + z ⬝ᵥ (sp.D.map φ *ᵥ v) =
          (-(sp.B.map φ)ᵀ *ᵥ y + (sp.D.map φ)ᵀ *ᵥ z) ⬝ᵥ v := by
      intro y z v
      have hB : ((sp.B.map φ)ᵀ *ᵥ y) ⬝ᵥ v = y ⬝ᵥ (sp.B.map φ *ᵥ v) := by
        simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hD : ((sp.D.map φ)ᵀ *ᵥ z) ⬝ᵥ v = z ⬝ᵥ (sp.D.map φ *ᵥ v) := by
        simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [add_dotProduct, neg_mulVec, neg_dotProduct, neg_dotProduct, hB, hD]
    -- Case A: some dual `(y, z)` satisfies strict `< 0` at `v₀`.
    by_cases hstrict : ∃ (y : Fin sp.mEq → ℝ) (z : Fin sp.mGt → ℝ),
        0 ≤ z ∧ (sp.A.map φ)ᵀ *ᵥ y + (sp.C.map φ)ᵀ *ᵥ z = 0 ∧
        -y ⬝ᵥ (sp.B.map φ *ᵥ v₀) + z ⬝ᵥ (sp.D.map φ *ᵥ v₀) < 0
    · obtain ⟨y, z, hz_nn, hdual, hlt⟩ := hstrict
      let u : Fin k → ℝ := -(sp.B.map φ)ᵀ *ᵥ y + (sp.D.map φ)ᵀ *ᵥ z
      have huv0 : u ⬝ᵥ v₀ < 0 := by rwa [← hdot_v y z v₀]
      let U : ℝ := 1 + ∑ j : Fin k, |u j|
      have hU_pos : 0 < U := by
        have : 0 ≤ ∑ j : Fin k, |u j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      refine ⟨(-(u ⬝ᵥ v₀)) / U, div_pos (neg_pos.mpr huv0) hU_pos, fun v _ hv_near ↦ ?_⟩
      rw [memRatCone, not_exists_mulVec_eq_and_pos_iff_motzkin]
      refine ⟨y, z, hz_nn, hdual, Or.inl ?_⟩
      rw [hdot_v y z v]
      have hdiff : u ⬝ᵥ v - u ⬝ᵥ v₀ = ∑ j : Fin k, u j * (v j - v₀ j) := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have habs : |u ⬝ᵥ v - u ⬝ᵥ v₀| < -(u ⬝ᵥ v₀) := by
        rw [hdiff]
        calc
          |∑ j : Fin k, u j * (v j - v₀ j)|
              ≤ ∑ j : Fin k, |u j| * |v j - v₀ j| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [abs_mul]
          _ ≤ ∑ j : Fin k, |u j| * (-(u ⬝ᵥ v₀) / U) := by
                refine Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hv_near j).le (abs_nonneg _)
          _ = (∑ j : Fin k, |u j|) * (-(u ⬝ᵥ v₀) / U) := by rw [← Finset.sum_mul]
          _ < U * (-(u ⬝ᵥ v₀) / U) := by
                exact mul_lt_mul_of_pos_right (by linarith) (div_pos (neg_pos.mpr huv0) hU_pos)
          _ = -(u ⬝ᵥ v₀) := mul_div_cancel₀ _ hU_pos.ne'
      have h1 := (abs_lt.mp habs).2
      linarith
    · -- Case B: no dual achieves `< 0`, so every dual `(y, z)` with `z ≥ 0` and
      -- `Aᵀ y + Cᵀ z = 0` has `-y ⬝ᵥ B v₀ + z ⬝ᵥ D v₀ ≥ 0`, with `0` achieved at `(y₀, z₀)`.
      push Not at hstrict
      obtain ⟨y₀, z₀, hz₀_nn, hdual₀, hcase⟩ := hmotz
      have hval₀ :
          -y₀ ⬝ᵥ (sp.B.map φ *ᵥ v₀) + z₀ ⬝ᵥ (sp.D.map φ *ᵥ v₀) = 0 := by
        have hge := hstrict y₀ z₀ hz₀_nn hdual₀
        rcases hcase with hlt | ⟨hle, _⟩
        · linarith
        · linarith
      have hsum1 : ∑ r : Fin sp.mGt, z₀ r = 1 := by
        rcases hcase with hlt | ⟨_, h1⟩
        · exact absurd hlt (not_lt_of_ge (hstrict y₀ z₀ hz₀_nn hdual₀))
        · exact h1
      -- Define the minimal face `F` of the dual polyhedron containing `(y₀, z₀)`:
      -- `Aᵀ y + Cᵀ z = 0`, `∑ z = 1`, and `z r = 0` whenever `z₀ r = 0`.
      let Z0 : Finset (Fin sp.mGt) := Finset.univ.filter fun r ↦ z₀ r = 0
      let Mface : Matrix ((Fin n ⊕ Unit) ⊕ { r : Fin sp.mGt // r ∈ Z0 })
          (Fin sp.mEq ⊕ Fin sp.mGt) ℚ :=
        Matrix.of fun row col ↦
          match row, col with
          | Sum.inl (Sum.inl j), Sum.inl i => sp.A i j
          | Sum.inl (Sum.inl j), Sum.inr r => sp.C r j
          | Sum.inl (Sum.inr _), Sum.inl _ => 0
          | Sum.inl (Sum.inr _), Sum.inr _ => 1
          | Sum.inr _, Sum.inl _ => 0
          | Sum.inr r0, Sum.inr r => if r0.val = r then 1 else 0
      let bface : (Fin n ⊕ Unit) ⊕ { r : Fin sp.mGt // r ∈ Z0 } → ℚ :=
        Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)
      let x₀ : Fin sp.mEq ⊕ Fin sp.mGt → ℝ := Sum.elim y₀ z₀
      have hx₀_face : Mface.map φ *ᵥ x₀ = ratVecToReal bface := by
        ext row
        rcases row with (j | _) | ⟨r0, hr0⟩
        · have hj := congr_fun hdual₀ j
          simp only [mulVec, dotProduct, Matrix.map_apply, Mface, of_apply, Fintype.sum_sum_type,
            x₀, Sum.elim_inl, Sum.elim_inr, ratVecToReal, bface, Rat.cast_zero]
          simpa only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Matrix.map_apply,
            Pi.zero_apply] using hj
        · simp only [mulVec, dotProduct, Matrix.map_apply, Mface, of_apply, Fintype.sum_sum_type,
            x₀, Sum.elim_inl, Sum.elim_inr, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
            map_one, one_mul, ratVecToReal, bface, Rat.cast_one]
          exact hsum1
        · simp only [mulVec, dotProduct, Matrix.map_apply, Mface, of_apply, Fintype.sum_sum_type,
            x₀, Sum.elim_inl, Sum.elim_inr, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
            ratVecToReal, bface, Rat.cast_zero]
          rw [Finset.sum_eq_single r0]
          · simp [(Finset.mem_filter.mp hr0).2]
          · intro r _ hne; simp [Ne.symm hne]
          · intro hnot; exact (hnot (Finset.mem_univ r0)).elim
      -- Minimum positive entry of `z₀` gives a radius `η > 0` keeping `z ≥ 0` on `F`.
      let posZ : Finset (Fin sp.mGt) := Finset.univ.filter fun r ↦ 0 < z₀ r
      have hposZ_ne : posZ.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hz0_all : ∀ r : Fin sp.mGt, z₀ r = 0 := by
          intro r
          have hnot : ¬ (0 < z₀ r) := by
            intro hpos
            have : r ∈ posZ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩
            rw [hempty] at this
            exact Finset.notMem_empty r this
          exact le_antisymm (not_lt.mp hnot) (hz₀_nn r)
        have h0 : ∑ r : Fin sp.mGt, z₀ r = 0 := Finset.sum_eq_zero fun r _ ↦ hz0_all r
        linarith
      let η : ℝ := (posZ.image z₀).min' (hposZ_ne.image _)
      have hη_pos : 0 < η := by
        have hmem := Finset.min'_mem (posZ.image z₀) (hposZ_ne.image _)
        obtain ⟨r, hr, hηeq⟩ := Finset.mem_image.mp hmem
        change 0 < (posZ.image z₀).min' (hposZ_ne.image _)
        rw [← hηeq]
        exact (Finset.mem_filter.mp hr).2
      -- Obtain a rational point `x_q = (y_q, z_q)` on the face within `η / 2` of `x₀`.
      obtain ⟨x_q, hx_q_eq, hx_q_near⟩ := exists_rat_mulVec_eq_near Mface bface x₀ hx₀_face
        (half_pos hη_pos)
      let y_q : Fin sp.mEq → ℚ := fun i ↦ x_q (Sum.inl i)
      let z_q : Fin sp.mGt → ℚ := fun r ↦ x_q (Sum.inr r)
      have hz_q_nn : ∀ r : Fin sp.mGt, 0 ≤ (z_q r : ℝ) := by
        intro r
        by_cases hr0 : z₀ r = 0
        · have hr_mem : r ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩
          have hrow := congr_fun hx_q_eq (Sum.inr ⟨r, hr_mem⟩)
          simp only [mulVec, dotProduct, Mface, of_apply, Fintype.sum_sum_type, zero_mul,
            Finset.sum_const_zero, zero_add, bface, Sum.elim_inr] at hrow
          rw [Finset.sum_eq_single r] at hrow
          · simp only [↓reduceIte, one_mul] at hrow
            simp [z_q, hrow]
          · intro r' _ hne; simp [Ne.symm hne]
          · intro hnot; exact (hnot (Finset.mem_univ r)).elim
        · have hr_pos : 0 < z₀ r := lt_of_le_of_ne (hz₀_nn r) (Ne.symm hr0)
          have hη_le : η ≤ z₀ r := Finset.min'_le _ _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_pos⟩))
          have hnear := (abs_lt.mp (hx_q_near (Sum.inr r))).1
          simp only [x₀, Sum.elim_inr] at hnear
          change 0 ≤ (x_q (Sum.inr r) : ℝ)
          linarith
      have hdual_q :
          (sp.A.map φ)ᵀ *ᵥ ratVecToReal y_q + (sp.C.map φ)ᵀ *ᵥ ratVecToReal z_q = 0 := by
        ext j
        have hj := congr_fun hx_q_eq (Sum.inl (Sum.inl j))
        simp only [mulVec, dotProduct, Mface, of_apply, Fintype.sum_sum_type, bface,
          Sum.elim_inl] at hj
        have hcast := congr_arg (fun q : ℚ ↦ (q : ℝ)) hj
        simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] at hcast
        simpa only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Matrix.map_apply,
          ratVecToReal, y_q, z_q, φ, eq_ratCast, Pi.zero_apply] using hcast
      have hsum_q : ∑ r : Fin sp.mGt, (z_q r : ℝ) = 1 := by
        have h1 := congr_fun hx_q_eq (Sum.inl (Sum.inr ()))
        simp only [mulVec, dotProduct, Mface, of_apply, Fintype.sum_sum_type, zero_mul,
          Finset.sum_const_zero, zero_add, one_mul, bface, Sum.elim_inl, Sum.elim_inr] at h1
        have hcast := congr_arg (fun q : ℚ ↦ (q : ℝ)) h1
        simpa only [Rat.cast_sum, Rat.cast_one, z_q] using hcast
      -- Because `x₀` is in the relative interior of `F`, the functional vanishes at `x_q`.
      have hval_q : -ratVecToReal y_q ⬝ᵥ (sp.B.map φ *ᵥ v₀) +
          ratVecToReal z_q ⬝ᵥ (sp.D.map φ *ᵥ v₀) = 0 := by
        have hge_q : 0 ≤ -ratVecToReal y_q ⬝ᵥ (sp.B.map φ *ᵥ v₀) +
            ratVecToReal z_q ⬝ᵥ (sp.D.map φ *ᵥ v₀) :=
          hstrict (ratVecToReal y_q) (ratVecToReal z_q) hz_q_nn hdual_q
        -- `x_opp := 2 • x₀ - x_q` is also a valid nonnegative dual point (`|x_q - x₀| < η / 2`).
        let y_opp : Fin sp.mEq → ℝ := (2 : ℝ) • y₀ - ratVecToReal y_q
        let z_opp : Fin sp.mGt → ℝ := (2 : ℝ) • z₀ - ratVecToReal z_q
        have hz_opp_nn : 0 ≤ z_opp := by
          intro r
          simp only [z_opp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ratVecToReal]
          by_cases hr0 : z₀ r = 0
          · have hr_mem : r ∈ Z0 := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩
            have hrow := congr_fun hx_q_eq (Sum.inr ⟨r, hr_mem⟩)
            simp only [mulVec, dotProduct, Mface, of_apply, Fintype.sum_sum_type, zero_mul,
              Finset.sum_const_zero, zero_add, bface, Sum.elim_inr] at hrow
            rw [Finset.sum_eq_single r] at hrow
            · simp only [↓reduceIte, one_mul] at hrow
              simp [hr0, z_q, hrow]
            · intro r' _ hne; simp [Ne.symm hne]
            · intro hnot; exact (hnot (Finset.mem_univ r)).elim
          · have hr_pos : 0 < z₀ r := lt_of_le_of_ne (hz₀_nn r) (Ne.symm hr0)
            have hη_le : η ≤ z₀ r := Finset.min'_le _ _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_pos⟩))
            have hnear := (abs_lt.mp (hx_q_near (Sum.inr r))).2
            simp only [x₀, Sum.elim_inr] at hnear
            change 0 ≤ (2 : ℝ) * z₀ r - (x_q (Sum.inr r) : ℝ)
            linarith
        have hdual_opp : (sp.A.map φ)ᵀ *ᵥ y_opp + (sp.C.map φ)ᵀ *ᵥ z_opp = 0 := by
          simp only [y_opp, z_opp, mulVec_sub, mulVec_smul]
          have h1 : (sp.A.map φ)ᵀ *ᵥ y₀ + (sp.C.map φ)ᵀ *ᵥ z₀ = 0 := hdual₀
          have h2 :
              (sp.A.map φ)ᵀ *ᵥ ratVecToReal y_q + (sp.C.map φ)ᵀ *ᵥ ratVecToReal z_q = 0 :=
            hdual_q
          ext j
          have h1j := congr_fun h1 j
          have h2j := congr_fun h2 j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at h1j h2j ⊢
          linarith
        have hge_opp := hstrict y_opp z_opp hz_opp_nn hdual_opp
        have hlin_opp :
            -y_opp ⬝ᵥ (sp.B.map φ *ᵥ v₀) + z_opp ⬝ᵥ (sp.D.map φ *ᵥ v₀) =
            2 * (-y₀ ⬝ᵥ (sp.B.map φ *ᵥ v₀) + z₀ ⬝ᵥ (sp.D.map φ *ᵥ v₀)) -
              (-ratVecToReal y_q ⬝ᵥ (sp.B.map φ *ᵥ v₀) +
                ratVecToReal z_q ⬝ᵥ (sp.D.map φ *ᵥ v₀)) := by
          simp only [y_opp, z_opp, neg_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
          ring
        linarith
      -- `u_q := -Bᵀ y_q + Dᵀ z_q` is rational and orthogonal to `v₀`, hence to all `v` with
      -- `Mrel v = 0`.
      let u_q : Fin k → ℚ := -sp.Bᵀ *ᵥ y_q + sp.Dᵀ *ᵥ z_q
      have hu_q_cast : ratVecToReal u_q =
          -(sp.B.map φ)ᵀ *ᵥ ratVecToReal y_q + (sp.D.map φ)ᵀ *ᵥ ratVecToReal z_q := by
        ext j
        simp only [u_q, ratVecToReal, Pi.add_apply, neg_mulVec, Pi.neg_apply, mulVec, dotProduct,
          transpose_apply, Matrix.map_apply, φ, eq_ratCast, Rat.cast_add, Rat.cast_neg,
          Rat.cast_sum, Rat.cast_mul]
      have hu_q_v0 : ratVecToReal u_q ⬝ᵥ v₀ = 0 := by
        rw [hu_q_cast, ← hdot_v (ratVecToReal y_q) (ratVecToReal z_q) v₀, hval_q]
      refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      rw [memRatCone, not_exists_mulVec_eq_and_pos_iff_motzkin]
      refine ⟨ratVecToReal y_q, ratVecToReal z_q, hz_q_nn, hdual_q, Or.inr ⟨?_, hsum_q⟩⟩
      rw [hdot_v (ratVecToReal y_q) (ratVecToReal z_q) v, ← hu_q_cast, hrel_imp v hv u_q hu_q_v0]
  -- Choose `δ_min` small enough to stay inside every `δ_t` and keep the nonzero coordinate of `v₀`
  -- nonzero.
  have hex_nz : ∃ j₀ : Fin k, v₀ j₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv₀ (funext hno)
  obtain ⟨j₀, hj₀⟩ := hex_nz
  let δfun : ι → ℝ := fun t ↦ Classical.choose (hlocal t)
  have hδfun_spec : ∀ t : ι, 0 < δfun t ∧
      ∀ v : Fin k → ℝ,
        Mrel.map φ *ᵥ v = ratVecToReal (0 : Fin (Module.finrank ℚ Rel) → ℚ) →
        (∀ j : Fin k, |v j - v₀ j| < δfun t) → ¬ memRatCone (specs t) v :=
    fun t ↦ Classical.choose_spec (hlocal t)
  let δset : Finset ℝ := insert |v₀ j₀| (Finset.univ.image δfun)
  have hδset_ne : δset.Nonempty := ⟨|v₀ j₀|, Finset.mem_insert_self _ _⟩
  let δmin : ℝ := δset.min' hδset_ne
  have hδmin_pos : 0 < δmin := by
    have hmem := Finset.min'_mem δset hδset_ne
    change 0 < δset.min' hδset_ne
    rcases Finset.mem_insert.mp hmem with heq | himg
    · rw [heq]; exact abs_pos.mpr hj₀
    · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp himg
      rw [← heq]; exact (hδfun_spec t).1
  obtain ⟨w_q, hw_q_eq, hw_q_near⟩ :=
    exists_rat_mulVec_eq_near Mrel 0 v₀ hv₀_rel hδmin_pos
  have hw_q_ne : w_q ≠ 0 := by
    intro h0
    have h1 := hw_q_near j₀
    rw [h0, Pi.zero_apply, Rat.cast_zero, zero_sub, abs_neg] at h1
    have hle : δmin ≤ |v₀ j₀| := Finset.min'_le δset _ (Finset.mem_insert_self _ _)
    linarith
  have hw_q_rel : Mrel.map φ *ᵥ ratVecToReal w_q =
      ratVecToReal (0 : Fin (Module.finrank ℚ Rel) → ℚ) := by
    ext r
    have hr := congr_fun hw_q_eq r
    have hcast := congr_arg (fun q : ℚ ↦ (q : ℝ)) hr
    simpa only [mulVec, dotProduct, Matrix.map_apply, ratVecToReal, φ, eq_ratCast, Rat.cast_sum,
      Rat.cast_mul, Pi.zero_apply, Rat.cast_zero] using hcast
  have hw_q_avoid : ∀ t : ι, ¬ memRatCone (specs t) (ratVecToReal w_q) := by
    intro t
    refine (hδfun_spec t).2 (ratVecToReal w_q) hw_q_rel fun j ↦ ?_
    have hle : δmin ≤ δfun t := Finset.min'_le δset _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    exact lt_of_lt_of_le (hw_q_near j) hle
  -- Clear denominators of `w_q` by multiplying by `D_den := ∏ j, (w_q j).den > 0`.
  let Dden : ℕ := ∏ j : Fin k, (w_q j).den
  have hDden_pos : 0 < Dden := Finset.prod_pos fun j _ ↦ (w_q j).den_pos
  have hDden_Rpos : (0 : ℝ) < (Dden : ℝ) := Nat.cast_pos.mpr hDden_pos
  let w : Fin k → ℤ := fun j ↦ (w_q j).num * ((Dden / (w_q j).den : ℕ) : ℤ)
  have hw_cast : ∀ j : Fin k, (w j : ℝ) = (Dden : ℝ) * (w_q j : ℝ) := by
    intro j
    have hdvd : (w_q j).den ∣ Dden := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul : (w_q j).den * (Dden / (w_q j).den) = Dden := Nat.mul_div_cancel' hdvd
    have hden_ne : ((w_q j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (w_q j).den_pos.ne'
    have hrat : (w_q j : ℝ) = ((w_q j).num : ℝ) / ((w_q j).den : ℝ) := Rat.cast_def (w_q j)
    simp only [w, Int.cast_mul, Int.cast_natCast, hrat]
    have hmul_R : ((w_q j).den : ℝ) * ((Dden / (w_q j).den : ℕ) : ℝ) = (Dden : ℝ) := by
      exact_mod_cast hmul
    rw [← hmul_R]
    field_simp [hden_ne]
  refine ⟨w, ?_, fun t hmem ↦ ?_⟩
  · intro h0
    apply hw_q_ne
    ext j
    have hj := hw_cast j
    rw [h0, Pi.zero_apply, Int.cast_zero] at hj
    have hqj : (w_q j : ℝ) = 0 := (mul_eq_zero.mp hj.symm).resolve_left hDden_Rpos.ne'
    exact Rat.cast_eq_zero.mp hqj
  · -- Rescaling `s` by `Dden⁻¹ > 0` transfers `memRatCone` from `w` back to `w_q`.
    obtain ⟨s, hEq, hPos⟩ := hmem
    refine hw_q_avoid t ⟨(Dden : ℝ)⁻¹ • s, ?_, fun r ↦ ?_⟩
    · have hw_eq : (fun j ↦ (w j : ℝ)) = (Dden : ℝ) • ratVecToReal w_q := by
        ext j; exact hw_cast j
      rw [hw_eq, mulVec_smul] at hEq
      rw [mulVec_smul, hEq, smul_smul, inv_mul_cancel₀ hDden_Rpos.ne', one_smul]
    · have hw_eq : (fun j ↦ (w j : ℝ)) = (Dden : ℝ) • ratVecToReal w_q := by
        ext j; exact hw_cast j
      have hpos_r := hPos r
      rw [hw_eq, mulVec_smul] at hpos_r
      have hscaled : ((specs t).C.map φ *ᵥ ((Dden : ℝ)⁻¹ • s) +
          (specs t).D.map φ *ᵥ ratVecToReal w_q) r =
          (Dden : ℝ)⁻¹ * ((specs t).C.map φ *ᵥ s +
            (Dden : ℝ) • ((specs t).D.map φ *ᵥ ratVecToReal w_q)) r := by
        rw [mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hDden_Rpos.ne', one_mul]
      rw [hscaled]
      exact mul_pos (inv_pos.mpr hDden_Rpos) hpos_r

end RationalDensity

section BezoutGL

/-- **Bézout unimodular extension**: every nonzero integer vector `w : Fin k → ℤ` (`1 ≤ k`) is
a positive integer multiple `d • A 0` of the first row of an invertible integer matrix
`A ∈ GL_k(ℤ)`. -/
theorem exists_intMatrix_inv_row0 {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℤ) (hw : w ≠ 0) :
    ∃ (A B : Matrix (Fin k) (Fin k) ℤ) (d : ℤ),
      0 < d ∧ A * B = 1 ∧ B * A = 1 ∧ w = d • A ⟨0, hk⟩ := by
  obtain ⟨e, _, d, hew⟩ := TauCeti.exists_mem_elementarySubgroup_mulVec_eq_single w ⟨0, hk⟩
  have hUV : e.val * e.inv = 1 := e.mul_inv
  have hVU : e.inv * e.val = 1 := e.inv_mul
  have hUw : e.val *ᵥ w = Pi.single ⟨0, hk⟩ d := hew
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hw
    have h1 : e.inv *ᵥ (e.val *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]
    rw [hUw, hd0, Pi.single_zero, Matrix.mulVec_zero] at h1
    exact h1.symm
  have hrow : ∀ (U V : Matrix (Fin k) (Fin k) ℤ) (d' : ℤ),
      0 < d' → U * V = 1 → V * U = 1 → U *ᵥ w = Pi.single ⟨0, hk⟩ d' →
      ∃ (A B : Matrix (Fin k) (Fin k) ℤ) (d₀ : ℤ),
        0 < d₀ ∧ A * B = 1 ∧ B * A = 1 ∧ w = d₀ • A ⟨0, hk⟩ := by
    intro U V d' hd' hUV' hVU' hUw'
    refine ⟨Vᵀ, Uᵀ, d', hd', ?_, ?_, ?_⟩
    · rw [← Matrix.transpose_mul, hUV', Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, hVU', Matrix.transpose_one]
    · have hVw : V *ᵥ (U *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hVU', Matrix.one_mulVec]
      rw [hUw'] at hVw
      ext j
      have hj := congr_fun hVw j
      simp only [mulVec, dotProduct] at hj
      rw [Finset.sum_eq_single ⟨0, hk⟩] at hj
      · simp only [Pi.single_eq_same] at hj
        simp only [Pi.smul_apply, smul_eq_mul, transpose_apply]
        linarith
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
  · refine hrow (-e.val) (-e.inv) (-d) (neg_pos.mpr hd_neg) ?_ ?_ ?_
    · rw [neg_mul_neg, hUV]
    · rw [neg_mul_neg, hVU]
    · rw [Matrix.neg_mulVec, hUw, ← Pi.single_neg]
  · exact hrow e.val e.inv d hd_pos hUV hVU hUw

end BezoutGL

end PaperLib
