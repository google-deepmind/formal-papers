module

public import PaperLib.Algebra.Lie.JordanKronecker
public import PaperLib.Algebra.Lie.SpecialLinearSemidirect

import PaperLib.Algebra.Lie.SemidirectKrylov
import PaperLib.Algebra.Lie.SemidirectZariski
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Zariski-Open Pencils for $\mathfrak{sl}_n(K) \ltimes (K^n)^k$, Remainder $k - 1$

This module proves **Vorushilov's Regime 3**: when $k \ge 2$, $d \ge 1$, and $n = kd + (k - 1)$,
the semidirect product Lie algebra $\mathfrak{sl}_n(K) \ltimes (K^n)^k$ over an algebraically
closed field $K$ of characteristic zero is of Kronecker type.

## Proof Strategy

In this regime the Krylov matrix `krylovMat (d + 1) W X` has $k(d+1) = n + 1$ rows and $n$ columns.
By `finrank_slRaisKer_of_ker_krylovMat_eq_bot`, whenever `ker (krylovMat (d + 1) W X).mulVecLin = ⊥`
the Rais kernel has constant dimension $k$. The degenerate locus
$$B = \{(X, W) \mid \ker \mathrm{krylovMat}(d+1, W, X) \neq \{0\}\}$$
is scale-invariant and covered by two finite families of rational/polynomial charts of codimension
$\ge 2$:
- **Case A** (independent Krylov vectors $v, Xv, \dots, X^d v$): choosing a pivot coordinate
  $v_{i_0} = 1$ and $d + 1$ linearly independent rows $\sigma$ of $[v, Xv, \dots, X^d v]$ solves
  $W_{\sigma}$ rationally from the remaining entries, using
  $(n^2 - 1) + (n - 1) + k(n - d - 1) = \dim V_1 - 2$ parameters.
- **Case B** (dependent Krylov vectors): choosing the minimal $1 \le r \le d$ such that
  $X^r v \in \mathrm{span}\{v, \dots, X^{r-1} v\}$ produces an $r$-dimensional $X$-invariant
  subspace $U \le \ker W$. Reindexing along a pivot basis $\sigma$ of $U$ gives a block-triangular
  conjugate $X'$ with zero $(2, 1)$-block and $W_{\sigma} = -W_{\sigma^c} C$, using
  $\dim V_1 - kr \le \dim V_1 - 2$ parameters.

Each codimension-$\ge 2$ chart lifts via `exists_mvPolynomial_vanish_rational` to a nonzero
polynomial on $V_1 \oplus V_1$ avoiding all projective lines hitting the chart image. Multiplying
over all finitely many charts and applying `isKroneckerType_of_mvPolynomial` yields Kronecker type.

## Source correspondence

Companion exposition
:
* `isKroneckerType_of_rem_pred_zariski`.

## References

- K. S. Vorushilov, "Jordan–Kronecker invariants of semidirect sums of the form
  $\mathrm{sl}(n) + (\mathbb{R}^n)^k$ and $\mathrm{gl}(n) + (\mathbb{R}^n)^k$",
  *Fundam. Prikl. Mat.* **22**:6 (2019), 3–18 (*J. Math. Sci. (N.Y.)* **262**:5 (2022),
  602–612), Theorem 3.
-/

public section

namespace PaperLib.SemidirectKronecker

open _root_.LieAlgebra _root_.LieAlgebra.SpecialLinearSemidirect PaperLib.LieAlgebra
open scoped Matrix

/-! ### 1. Row Selection, Krylov Scaling, and Chart Lifting -/

section Helpers

/-- If an `n × m` matrix over a field has linearly independent columns, there exists an injective
row selection `σ : Fin m → Fin n` whose `m × m` submatrix `M.submatrix σ id` has nonzero
determinant. -/
private lemma exists_det_submatrix_ne_zero_of_linearIndependent {K : Type*} [Field K] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) K)
    (hli : LinearIndependent K (fun j : Fin m ↦ fun i : Fin n ↦ M i j)) :
    ∃ σ : Fin m → Fin n, Function.Injective σ ∧ (M.submatrix σ id).det ≠ 0 := by
  classical
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hsum : ∑ j : Fin m, c j • (fun i : Fin n ↦ M i j) = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    have h0 := (Fintype.linearIndependent_iff.mp hli) c hsum
    exact funext h0
  have hrank : M.rank = m := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_pi, Fintype.card_fin]
  have hrankT : Mᵀ.rank = m := by rw [Matrix.rank_transpose, hrank]
  have htop : LinearMap.range Mᵀ.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin]
    exact hrankT
  have hspan : Submodule.span K (Set.range fun i : Fin n ↦ M i) = ⊤ := by
    rw [← htop]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    · rintro _ ⟨c, rfl⟩
      have hvec : Mᵀ.mulVecLin c = ∑ i : Fin n, c i • M i := by
        ext j
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent K (Set.range fun i : Fin n ↦ M i)
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let sfin : Finset (Fin m → K) := hs_fin.toFinset
  let es : sfin ≃ s :=
    { toFun := fun x ↦ ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩
      invFun := fun x ↦ ⟨x.val, hs_fin.mem_toFinset.mpr x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsfin_li : LinearIndependent K (Subtype.val : sfin → (Fin m → K)) :=
    hs_li.comp es es.injective
  have hcard_s : Fintype.card sfin = m := by
    have h1 :
        Module.finrank K (Submodule.span K (Set.range (Subtype.val : sfin → (Fin m → K)))) =
          Fintype.card sfin := finrank_span_eq_card hsfin_li
    have hrange : Set.range (Subtype.val : sfin → (Fin m → K)) = s := by
      rw [Subtype.range_coe]
      exact hs_fin.coe_toFinset
    rw [hrange, hs_span, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let e : Fin m ≃ sfin := (Fintype.equivFinOfCardEq hcard_s).symm
  let σ : Fin m → Fin n := fun a ↦ Classical.choose (hs_sub (hs_fin.mem_toFinset.mp (e a).property))
  have hσ_spec : ∀ a : Fin m, M (σ a) = (e a).val :=
    fun a ↦ Classical.choose_spec (hs_sub (hs_fin.mem_toFinset.mp (e a).property))
  have hrow_li : LinearIndependent K (fun a : Fin m ↦ M (σ a)) := by
    have hcomp : (fun a : Fin m ↦ M (σ a)) = (Subtype.val : sfin → (Fin m → K)) ∘ e := by
      funext a; exact hσ_spec a
    rw [hcomp]
    exact hsfin_li.comp e e.injective
  have hσ_inj : Function.Injective σ := by
    intro a₁ a₂ heq
    have hmeq : M (σ a₁) = M (σ a₂) := congrArg M heq
    exact hrow_li.injective hmeq
  refine ⟨σ, hσ_inj, ?_⟩
  intro hdet
  have hdetT : (M.submatrix σ id)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hsum : ∑ a : Fin m, c a • M (σ a) = 0 := by
    ext j
    have hj := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Pi.zero_apply] at hj
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hrow_li) c hsum))

/-- Nonzero scalar scaling preserves the Krylov matrix kernel. -/
private lemma ker_krylovMat_smul {K : Type*} [Field K] {n k m : ℕ}
    (W : Matrix (Fin k) (Fin n) K) (X : Matrix (Fin n) (Fin n) K) {c : K} (hc : c ≠ 0) :
    LinearMap.ker (krylovMat m (c • W) (c • X)).mulVecLin =
      LinearMap.ker (krylovMat m W X).mulVecLin := by
  ext v
  simp only [mem_ker_krylovMat_iff]
  constructor
  · intro h r
    have hr := h r
    rw [smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mulVec] at hr
    exact (smul_eq_zero.mp hr).resolve_left (mul_ne_zero hc (pow_ne_zero r.val hc))
  · intro h r
    rw [smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mulVec, h r, smul_zero]

/-- **Codimension-$\ge 2$ chart lifting**: if a rational chart `t ↦ num(t) / den(t)` into `V1 → K`
has `Fintype.card ι + 2 ≤ Fintype.card V1`, then there is a nonzero polynomial
`Q : MvPolynomial (V1 ⊕ V1) K` whose nonvanishing at `(c₀, c₁)` forces both `c₁` and every affine
combination `c₀ + s • c₁` to lie outside the chart image. -/
private lemma exists_pencil_poly_avoid_chart {K V1 ι : Type*} [Field K]
    [Fintype V1] [Fintype ι]
    (hcodim : Fintype.card ι + 2 ≤ Fintype.card V1)
    (num : V1 → MvPolynomial ι K) (den : MvPolynomial ι K) :
    ∃ Q : MvPolynomial (V1 ⊕ V1) K, Q ≠ 0 ∧
      ∀ (c₀ c₁ : V1 → K), MvPolynomial.eval (Sum.elim c₀ c₁) Q ≠ 0 →
        (∀ t : ι → K, MvPolynomial.eval t den ≠ 0 →
          c₁ ≠ fun v ↦ MvPolynomial.eval t (num v) / MvPolynomial.eval t den) ∧
        (∀ (s : K) (t : ι → K), MvPolynomial.eval t den ≠ 0 →
          c₀ + s • c₁ ≠ fun v ↦ MvPolynomial.eval t (num v) / MvPolynomial.eval t den) := by
  have hlt₀ : Fintype.card (V1 ⊕ ι) < Fintype.card (V1 ⊕ V1) := by
    simp only [Fintype.card_sum]; omega
  let den₀ : MvPolynomial (V1 ⊕ ι) K := MvPolynomial.rename Sum.inr den
  let num₀ : V1 ⊕ V1 → MvPolynomial (V1 ⊕ ι) K :=
    Sum.elim (fun v ↦ MvPolynomial.X (Sum.inl v) * den₀)
      (fun v ↦ MvPolynomial.rename Sum.inr (num v))
  obtain ⟨Q₀, hQ₀_ne, hQ₀_van⟩ := exists_mvPolynomial_vanish_rational hlt₀ num₀ den₀
  have hlt₁ : Fintype.card ((V1 ⊕ Unit) ⊕ ι) < Fintype.card (V1 ⊕ V1) := by
    simp only [Fintype.card_sum, Fintype.card_unique]; omega
  let den₁ : MvPolynomial ((V1 ⊕ Unit) ⊕ ι) K := MvPolynomial.rename Sum.inr den
  let num₁ : V1 ⊕ V1 → MvPolynomial ((V1 ⊕ Unit) ⊕ ι) K :=
    Sum.elim
      (fun v ↦ MvPolynomial.rename Sum.inr (num v) -
        MvPolynomial.X (Sum.inl (Sum.inr ())) * MvPolynomial.X (Sum.inl (Sum.inl v)) * den₁)
      (fun v ↦ MvPolynomial.X (Sum.inl (Sum.inl v)) * den₁)
  obtain ⟨Q₁, hQ₁_ne, hQ₁_van⟩ := exists_mvPolynomial_vanish_rational hlt₁ num₁ den₁
  refine ⟨Q₀ * Q₁, mul_ne_zero hQ₀_ne hQ₁_ne, fun c₀ c₁ hne ↦ ?_⟩
  rw [map_mul] at hne
  have hQ₀_c : MvPolynomial.eval (Sum.elim c₀ c₁) Q₀ ≠ 0 := left_ne_zero_of_mul hne
  have hQ₁_c : MvPolynomial.eval (Sum.elim c₀ c₁) Q₁ ≠ 0 := right_ne_zero_of_mul hne
  constructor
  · intro t hden hc₁
    have hden₀ : MvPolynomial.eval (Sum.elim c₀ t) den₀ ≠ 0 := by
      simpa [den₀, MvPolynomial.eval_rename] using hden
    have hv := hQ₀_van (Sum.elim c₀ t) hden₀
    have heq : (fun j : V1 ⊕ V1 ↦
        MvPolynomial.eval (Sum.elim c₀ t) (num₀ j) / MvPolynomial.eval (Sum.elim c₀ t) den₀) =
        Sum.elim c₀ c₁ := by
      ext j
      cases j with
      | inl v =>
        simp only [num₀, den₀, Sum.elim_inl, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]
        exact mul_div_cancel_right₀ _ hden
      | inr v =>
        simp only [num₀, den₀, Sum.elim_inr, MvPolynomial.eval_rename]
        exact (congrFun hc₁ v).symm
    rw [heq] at hv
    exact hQ₀_c hv
  · intro s t hden hcomb
    let x : (V1 ⊕ Unit) ⊕ ι → K := Sum.elim (Sum.elim c₁ (fun _ ↦ s)) t
    have hden₁ : MvPolynomial.eval x den₁ ≠ 0 := by
      simpa [x, den₁, MvPolynomial.eval_rename] using hden
    have hv := hQ₁_van x hden₁
    have heq : (fun j : V1 ⊕ V1 ↦
        MvPolynomial.eval x (num₁ j) / MvPolynomial.eval x den₁) = Sum.elim c₀ c₁ := by
      ext j
      cases j with
      | inl v =>
        have hcv := congrFun hcomb v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcv
        simp only [num₁, den₁, x, Sum.elim_inl, map_sub, map_mul, MvPolynomial.eval_X,
          MvPolynomial.eval_rename, Sum.elim_inr]
        have hcomp : Sum.elim (Sum.elim c₁ fun _ : Unit ↦ s) t ∘ Sum.inr = t := rfl
        rw [hcomp]
        have hnum_eq : MvPolynomial.eval t (num v) =
            (c₀ v + s * c₁ v) * MvPolynomial.eval t den := by
          rw [hcv, div_mul_cancel₀ _ hden]
        rw [hnum_eq]
        have hsub : (c₀ v + s * c₁ v) * MvPolynomial.eval t den -
            s * c₁ v * MvPolynomial.eval t den = c₀ v * MvPolynomial.eval t den := by ring
        rw [hsub, mul_div_cancel_right₀ _ hden]
      | inr v =>
        simp only [num₁, den₁, x, Sum.elim_inr, map_mul, MvPolynomial.eval_X,
          MvPolynomial.eval_rename, Sum.elim_inl]
        exact mul_div_cancel_right₀ _ hden
    rw [heq] at hv
    exact hQ₁_c hv

end Helpers

/-! ### 2. Case A Charts: Independent Krylov Vectors -/

section CaseA

/-- For fixed pivot index `i₀` and injective row selection `σ : Fin (d + 1) → Fin n`, constructs
a nonzero polynomial on `Coords n k hn1 ⊕ Coords n k hn1` avoiding all pencils hitting the Case A
chart `(i₀, σ)`. -/
private lemma exists_poly_caseA {K : Type*} [Field K] {n k d : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k * d + (k - 1)) (hn1 : 1 ≤ n)
    (i₀ : Fin n) (σ : Fin (d + 1) → Fin n) (hσ : Function.Injective σ) :
    ∃ Q : MvPolynomial (Coords n k hn1 ⊕ Coords n k hn1) K, Q ≠ 0 ∧
      ∀ (X₀ X₁ : SpecialLinear.sl (Fin n) K) (W₀ W₁ : Matrix (Fin k) (Fin n) K),
        MvPolynomial.eval (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁)) Q ≠ 0 →
        ∀ (X : SpecialLinear.sl (Fin n) K) (W : Matrix (Fin k) (Fin n) K),
          (coordsOf hn1 X.val W = coordsOf hn1 X₁.val W₁ ∨
            ∃ s : K, coordsOf hn1 X.val W =
              coordsOf hn1 X₀.val W₀ + s • coordsOf hn1 X₁.val W₁) →
          ∀ v : Fin n → K, v i₀ = 1 →
            krylovMat (d + 1) W X.val *ᵥ v = 0 →
            ((Matrix.of fun i (r : Fin (d + 1)) ↦
              (X.val ^ r.val *ᵥ v) i).submatrix σ id).det = 0 := by
  classical
  let I : Finset (Fin n) := Finset.univ.image σ
  let Ic := {i : Fin n // i ∉ I}
  let SlIdx := {p : Fin n × Fin n // p ≠ (⟨0, hn1⟩, ⟨0, hn1⟩)}
  let ParamA := SlIdx ⊕ {i : Fin n // i ≠ i₀} ⊕ (Fin k × Ic)
  have hI_card : I.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin]
  have hd1_le : d + 1 ≤ n := by
    have : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
    omega
  have hIc_card : Fintype.card Ic = n - (d + 1) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI_card]
  have hcodim : Fintype.card ParamA + 2 ≤ Fintype.card (Coords n k hn1) := by
    have hcard_p : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hsl_card : Fintype.card SlIdx = n * n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique]
    rw [card_coords]
    simp only [ParamA, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      hsl_card, hcard_p, hIc_card]
    have hkd : k * (d + 1) = n + 1 := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      calc k * (d + 1) = k * d + k := by ring
        _ = k * d + (k - 1) + 1 := by omega
        _ = n + 1 := by omega
    have hmul_sub : k * (n - (d + 1)) = k * n - k * (d + 1) := Nat.mul_sub_left_distrib k n (d + 1)
    have hle_kn : n + 1 ≤ k * n := by nlinarith
    omega
  let Xsym : Matrix (Fin n) (Fin n) (MvPolynomial ParamA K) :=
    Matrix.of fun i j ↦
      if h : (i, j) = (⟨0, hn1⟩, ⟨0, hn1⟩) then
        -∑ m ∈ (Finset.univ.erase (⟨0, hn1⟩ : Fin n)).attach,
          MvPolynomial.X (Sum.inl ⟨(m.val, m.val),
            fun heq ↦ (Finset.mem_erase.mp m.property).1 (Prod.mk.inj heq).1⟩)
      else MvPolynomial.X (Sum.inl ⟨(i, j), h⟩)
  let vsym : Fin n → MvPolynomial ParamA K := fun i ↦
    if h : i = i₀ then 1 else MvPolynomial.X (Sum.inr (Sum.inl ⟨i, h⟩))
  let Msym : Matrix (Fin n) (Fin (d + 1)) (MvPolynomial ParamA K) :=
    Matrix.of fun i r ↦ (Xsym ^ r.val *ᵥ vsym) i
  let MIsym : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial ParamA K) :=
    Msym.submatrix σ id
  let Moutsym : Matrix Ic (Fin (d + 1)) (MvPolynomial ParamA K) :=
    Msym.submatrix Subtype.val id
  let Woutsym : Matrix (Fin k) Ic (MvPolynomial ParamA K) :=
    Matrix.of fun j i ↦ MvPolynomial.X (Sum.inr (Sum.inr (j, i)))
  let WIsymNum : Matrix (Fin k) (Fin (d + 1)) (MvPolynomial ParamA K) :=
    -(Woutsym * Moutsym) * MIsym.adjugate
  let denA : MvPolynomial ParamA K := MIsym.det
  let numA : Coords n k hn1 → MvPolynomial ParamA K :=
    Sum.elim
      (fun p ↦ MvPolynomial.X (Sum.inl p) * denA)
      (fun q ↦
        if h : q.2 ∈ I then
          WIsymNum q.1 (Classical.choose (Finset.mem_image.mp h))
        else MvPolynomial.X (Sum.inr (Sum.inr (q.1, ⟨q.2, h⟩))) * denA)
  obtain ⟨Q, hQ_ne, hQ_avoid⟩ := exists_pencil_poly_avoid_chart hcodim numA denA
  refine ⟨Q, hQ_ne, fun X₀ X₁ W₀ W₁ hQval X W hXW v hv0 hkrylov ↦ ?_⟩
  by_contra hdet_ne
  let t : ParamA → K :=
    Sum.elim (fun p ↦ X.val p.val.1 p.val.2)
      (Sum.elim (fun i ↦ v i.val) (fun q ↦ W q.1 q.2.val))
  let ev := MvPolynomial.eval t
  have hX_ev : Xsym.map ev = X.val := by
    ext i j
    simp only [Matrix.map_apply, Xsym, Matrix.of_apply]
    by_cases h : (i, j) = (⟨0, hn1⟩, ⟨0, hn1⟩)
    · simp only [h, ↓reduceDIte]
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [ev, map_neg, map_sum, MvPolynomial.eval_X, t, Sum.elim_inl]
      have htr : X.val.trace = 0 := X.property
      rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))] at htr
      simp only [Matrix.diag] at htr
      rw [Finset.sum_attach (Finset.univ.erase (⟨0, hn1⟩ : Fin n)) (fun m ↦ X.val m m)]
      linear_combination -htr
    · simp only [h, ↓reduceDIte, ev, t, MvPolynomial.eval_X, Sum.elim_inl]
  have hv_ev : (fun i ↦ ev (vsym i)) = v := by
    ext i
    dsimp only [vsym]
    by_cases h : i = i₀
    · simp only [h, ↓reduceDIte, map_one, hv0]
    · simp only [h, ↓reduceDIte, ev, t, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl]
  have hM_ev : Msym.map ev = Matrix.of fun i (r : Fin (d + 1)) ↦ (X.val ^ r.val *ᵥ v) i := by
    have hpow : ∀ r : ℕ, (Xsym ^ r).map ev = X.val ^ r := by
      intro r
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hX_ev]
    ext i r
    simp only [Matrix.map_apply, Msym, Matrix.of_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro l _
    have hpl := congrFun (congrFun (hpow r.val) i) l
    simp only [Matrix.map_apply] at hpl
    rw [hpl, ← congrFun hv_ev l]
  have hMI_ev : MIsym.map ev =
      (Matrix.of fun i (r : Fin (d + 1)) ↦ (X.val ^ r.val *ᵥ v) i).submatrix σ id := by
    ext a r
    have hme := congrFun (congrFun hM_ev (σ a)) r
    simpa [MIsym, Matrix.map_apply] using hme
  have hMout_ev : Moutsym.map ev =
      (Matrix.of fun i (r : Fin (d + 1)) ↦ (X.val ^ r.val *ᵥ v) i).submatrix Subtype.val id := by
    ext i r
    have hme := congrFun (congrFun hM_ev i.val) r
    simpa [Moutsym, Matrix.map_apply] using hme
  have hWout_ev : Woutsym.map ev = W.submatrix id Subtype.val := by
    ext j i; simp [Woutsym, ev, t]
  have hden_ev : ev denA =
      ((Matrix.of fun i (r : Fin (d + 1)) ↦ (X.val ^ r.val *ᵥ v) i).submatrix σ id).det := by
    dsimp only [denA]
    rw [RingHom.map_det]
    change (MIsym.map ev).det = _
    rw [hMI_ev]
  have hden_ne : ev denA ≠ 0 := by rw [hden_ev]; exact hdet_ne
  let M := Matrix.of fun i (r : Fin (d + 1)) ↦ (X.val ^ r.val *ᵥ v) i
  have hWM_zero : W * M = 0 := by
    ext j r
    have hr := congrFun hkrylov (r, j)
    simp only [krylovMat_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
    have hmul : (W * M) j r = ((W * X.val ^ r.val) *ᵥ v) j := by
      simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.mulVec, dotProduct]
      calc ∑ l : Fin n, W j l * ∑ m : Fin n, (X.val ^ r.val) l m * v m
          = ∑ l : Fin n, ∑ m : Fin n, W j l * (X.val ^ r.val) l m * v m := by
            apply Finset.sum_congr rfl; intro l _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; ring
        _ = ∑ m : Fin n, ∑ l : Fin n, W j l * (X.val ^ r.val) l m * v m := Finset.sum_comm
        _ = ∑ m : Fin n, (∑ l : Fin n, W j l * (X.val ^ r.val) l m) * v m := by
            apply Finset.sum_congr rfl; intro m _; rw [Finset.sum_mul]
    rw [hmul]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hr
  have hWI_eq : W.submatrix id σ * M.submatrix σ id =
      -(W.submatrix id (Subtype.val : Ic → Fin n) *
        M.submatrix (Subtype.val : Ic → Fin n) id) := by
    ext j r
    have h0 := congrFun (congrFun hWM_zero j) r
    simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.submatrix_apply,
      id_eq] at h0 ⊢
    have hsplit : (∑ i : Fin n, W j i * M i r) =
        (∑ i ∈ I, W j i * M i r) + ∑ i ∈ Iᶜ, W j i * M i r :=
      (Finset.sum_add_sum_compl I (fun i ↦ W j i * M i r)).symm
    have hsumI : ∑ i ∈ I, W j i * M i r = ∑ a : Fin (d + 1), W j (σ a) * M (σ a) r :=
      Finset.sum_image fun a _ b _ h ↦ hσ h
    have hsumIc : ∑ i ∈ Iᶜ, W j i * M i r = ∑ i : Ic, W j i.val * M i.val r := by
      rw [← Finset.sum_subtype Iᶜ (fun _ ↦ Finset.mem_compl) (fun i ↦ W j i * M i r)]
    rw [hsplit, hsumI, hsumIc] at h0
    linear_combination h0
  have hWInum_ev : WIsymNum.map ev =
      (M.submatrix σ id).det • W.submatrix id σ := by
    have h1 : WIsymNum.map ev =
        -(Woutsym.map ev * Moutsym.map ev) * (MIsym.map ev).adjugate := by
      dsimp only [WIsymNum]
      rw [Matrix.map_mul, Matrix.map_neg _ (map_neg ev), Matrix.map_mul]
      congr 1
      exact RingHom.map_adjugate ev MIsym
    rw [h1, hWout_ev, hMout_ev, hMI_ev]
    change -(W.submatrix id Subtype.val * M.submatrix Subtype.val id) *
        (M.submatrix σ id).adjugate = _
    rw [← hWI_eq, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hcoords_eq : coordsOf hn1 X.val W = fun u ↦ ev (numA u) / ev denA := by
    ext u
    rcases u with p | ⟨j, i⟩
    · simp only [coordsOf_inl, numA, Sum.elim_inl, map_mul, MvPolynomial.eval_X, ev, t]
      exact (mul_div_cancel_right₀ _ hden_ne).symm
    · simp only [coordsOf_inr, numA, Sum.elim_inr]
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceDIte]
        set a := Classical.choose (Finset.mem_image.mp hi)
        have ha : σ a = i := (Classical.choose_spec (Finset.mem_image.mp hi)).2
        have hentry := congrFun (congrFun hWInum_ev j) a
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.submatrix_apply, id_eq,
          smul_eq_mul, ha] at hentry
        rw [hentry, hden_ev]
        change W j i = ((M.submatrix σ id).det * W j i) / (M.submatrix σ id).det
        rw [mul_div_cancel_left₀ _ hdet_ne]
      · simp only [hi, ↓reduceDIte, map_mul, MvPolynomial.eval_X, ev, t, Sum.elim_inr]
        exact (mul_div_cancel_right₀ _ hden_ne).symm
  have havoid := hQ_avoid (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁) hQval
  rcases hXW with h1 | ⟨s, hs⟩
  · exact havoid.1 t hden_ne (h1.symm.trans hcoords_eq)
  · exact havoid.2 s t hden_ne (hs.symm.trans hcoords_eq)

end CaseA

/-! ### 3. Case B Charts: Dependent Krylov Vectors and Invariant Subspaces -/

section CaseB

/-- For fixed dimension `r' = r.val + 1` (`1 ≤ r' ≤ d`) and injective pivot selection
`σ : Fin r' → Fin n`, constructs a nonzero polynomial on `Coords n k hn1 ⊕ Coords n k hn1`
avoiding all pencils hitting the Case B invariant-subspace chart `(r, σ)`. -/
private lemma exists_poly_caseB {K : Type*} [Field K] {n k d : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k * d + (k - 1)) (hn1 : 1 ≤ n)
    (r : Fin d) (σ : Fin (r.val + 1) → Fin n) (hσ : Function.Injective σ) :
    ∃ Q : MvPolynomial (Coords n k hn1 ⊕ Coords n k hn1) K, Q ≠ 0 ∧
      ∀ (X₀ X₁ : SpecialLinear.sl (Fin n) K) (W₀ W₁ : Matrix (Fin k) (Fin n) K),
        MvPolynomial.eval (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁)) Q ≠ 0 →
        ∀ (X : SpecialLinear.sl (Fin n) K) (W : Matrix (Fin k) (Fin n) K),
          (coordsOf hn1 X.val W = coordsOf hn1 X₁.val W₁ ∨
            ∃ s : K, coordsOf hn1 X.val W =
              coordsOf hn1 X₀.val W₀ + s • coordsOf hn1 X₁.val W₁) →
          ∀ v : Fin n → K,
            krylovMat (d + 1) W X.val *ᵥ v = 0 →
            ¬ LinearIndependent K (fun j : Fin (r.val + 2) ↦ X.val ^ j.val *ᵥ v) →
            ((Matrix.of fun i (j : Fin (r.val + 1)) ↦
              (X.val ^ j.val *ᵥ v) i).submatrix σ id).det = 0 := by
  classical
  let r' := r.val + 1
  have hr'1 : 1 ≤ r' := Nat.succ_pos r.val
  have hr'd : r' ≤ d := r.isLt
  have hr'n : r' ≤ n := by
    have : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
    omega
  let I : Finset (Fin n) := Finset.univ.image σ
  let Ic := {i : Fin n // i ∉ I}
  let zeroR : Fin r' := ⟨0, hr'1⟩
  let e : Fin r' ⊕ Ic ≃ Fin n :=
    { toFun := Sum.elim σ Subtype.val
      invFun := fun i ↦
        if h : i ∈ I then Sum.inl (Classical.choose (Finset.mem_image.mp h))
        else Sum.inr ⟨i, h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl a =>
          have hmem : σ a ∈ I := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
          simp only [Sum.elim_inl, hmem, ↓reduceDIte]
          congr 1
          exact hσ (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        | inr i =>
          simp only [Sum.elim_inr, i.property, ↓reduceDIte]
          rfl
      right_inv := fun i ↦ by
        by_cases h : i ∈ I
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact (Classical.choose_spec (Finset.mem_image.mp h)).2
        · simp only [h, ↓reduceDIte, Sum.elim_inr] }
  let XIdx := {p : (Fin r' ⊕ Ic) × (Fin r' ⊕ Ic) //
    ¬(p.1.isRight ∧ p.2.isLeft) ∧ p ≠ (Sum.inl zeroR, Sum.inl zeroR)}
  let ParamB := (Ic × Fin r') ⊕ XIdx ⊕ (Fin k × Ic)
  have hI_card : I.card = r' := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin]
  have hIc_card : Fintype.card Ic = n - r' := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI_card]
  have hsum_card : Fintype.card (Fin r' ⊕ Ic) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, hIc_card]; omega
  have hXIdx_card : Fintype.card XIdx + (n - r') * r' + 1 = n * n := by
    let bad : Finset ((Fin r' ⊕ Ic) × (Fin r' ⊕ Ic)) :=
      Finset.univ.filter fun p ↦ (p.1.isRight ∧ p.2.isLeft) ∨ p = (Sum.inl zeroR, Sum.inl zeroR)
    have hcomp : Fintype.card XIdx = Fintype.card ((Fin r' ⊕ Ic) × (Fin r' ⊕ Ic)) - bad.card := by
      have h1 : Fintype.card XIdx = (Finset.univ.filter fun p : (Fin r' ⊕ Ic) × (Fin r' ⊕ Ic) ↦
          ¬((p.1.isRight ∧ p.2.isLeft) ∨ p = (Sum.inl zeroR, Sum.inl zeroR))).card := by
        rw [Fintype.card_subtype]
        congr 1; ext p; simp [not_or]
      rw [h1, Finset.filter_not, Finset.card_sdiff]
      simp [bad]
    have hbad_card : bad.card = (n - r') * r' + 1 := by
      let S1 : Finset ((Fin r' ⊕ Ic) × (Fin r' ⊕ Ic)) :=
        Finset.univ.image fun q : Ic × Fin r' ↦ (Sum.inr q.1, Sum.inl q.2)
      have hbad_eq : bad = insert (Sum.inl zeroR, Sum.inl zeroR) S1 := by
        ext ⟨a, b⟩
        simp only [bad, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro (⟨ha, hb⟩ | ⟨rfl, rfl⟩)
          · right
            cases a with
            | inl _ => simp at ha
            | inr ia =>
              cases b with
              | inl jb => exact ⟨(ia, jb), rfl, rfl⟩
              | inr _ => simp at hb
          · exact Or.inl ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨⟨ia, jb⟩, rfl, rfl⟩)
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
      have hnotmem : (Sum.inl zeroR, Sum.inl zeroR) ∉ S1 := by
        simp [S1]
      have hS1_card : S1.card = (n - r') * r' := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_univ, Fintype.card_prod, hIc_card, Fintype.card_fin]
        · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
          exact Prod.ext h.1 h.2
      rw [hbad_eq, Finset.card_insert_of_notMem hnotmem, hS1_card]
    have hbad_le : bad.card ≤ Fintype.card ((Fin r' ⊕ Ic) × (Fin r' ⊕ Ic)) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    rw [hcomp, Fintype.card_prod, hsum_card] at *
    omega
  have hcodim : Fintype.card ParamB + 2 ≤ Fintype.card (Coords n k hn1) := by
    rw [card_coords]
    simp only [ParamB, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hIc_card]
    have hmul_sub : k * (n - r') = k * n - k * r' := Nat.mul_sub_left_distrib k n r'
    have hkr_le : k * r' ≤ k * n := Nat.mul_le_mul_left k hr'n
    have h2_le : 2 ≤ k * r' := by nlinarith
    have hnn1 : 1 ≤ n * n := by nlinarith
    omega
  let Csym : Matrix Ic (Fin r') (MvPolynomial ParamB K) :=
    Matrix.of fun i a ↦ MvPolynomial.X (Sum.inl (i, a))
  let X'sym : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) (MvPolynomial ParamB K) :=
    Matrix.of fun p q ↦
      if h21 : p.isRight ∧ q.isLeft then 0
      else if h00 : (p, q) = (Sum.inl zeroR, Sum.inl zeroR) then
        -∑ m ∈ (Finset.univ.erase (Sum.inl zeroR : Fin r' ⊕ Ic)).attach,
          MvPolynomial.X (Sum.inr (Sum.inl ⟨(m.val, m.val), by
            refine ⟨?_, fun heq ↦ (Finset.mem_erase.mp m.property).1 (Prod.mk.inj heq).1⟩
            cases m.val <;> simp⟩))
      else MvPolynomial.X (Sum.inr (Sum.inl ⟨(p, q), ⟨h21, h00⟩⟩))
  let PCsym : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) (MvPolynomial ParamB K) :=
    Matrix.fromBlocks 1 0 Csym 1
  let PnegCsym : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) (MvPolynomial ParamB K) :=
    Matrix.fromBlocks 1 0 (-Csym) 1
  let Xsym : Matrix (Fin n) (Fin n) (MvPolynomial ParamB K) :=
    (PCsym * X'sym * PnegCsym).submatrix e.symm e.symm
  let Woutsym : Matrix (Fin k) Ic (MvPolynomial ParamB K) :=
    Matrix.of fun j i ↦ MvPolynomial.X (Sum.inr (Sum.inr (j, i)))
  let WIsym : Matrix (Fin k) (Fin r') (MvPolynomial ParamB K) := -(Woutsym * Csym)
  let numB : Coords n k hn1 → MvPolynomial ParamB K :=
    Sum.elim
      (fun p ↦ Xsym p.val.1 p.val.2)
      (fun q ↦
        match e.symm q.2 with
        | Sum.inl a => WIsym q.1 a
        | Sum.inr i => Woutsym q.1 i)
  obtain ⟨Q, hQ_ne, hQ_avoid⟩ := exists_pencil_poly_avoid_chart hcodim numB 1
  refine ⟨Q, hQ_ne, fun X₀ X₁ W₀ W₁ hQval X W hXW v hkrylov hdep ↦ ?_⟩
  by_contra hdet_ne
  let M : Matrix (Fin n) (Fin r') K := Matrix.of fun i j ↦ (X.val ^ j.val *ᵥ v) i
  let MI : Matrix (Fin r') (Fin r') K := M.submatrix σ id
  let Mout : Matrix Ic (Fin r') K := M.submatrix Subtype.val id
  have hMI_unit : IsUnit MI.det := isUnit_iff_ne_zero.mpr hdet_ne
  let C : Matrix Ic (Fin r') K := Mout * MI⁻¹
  let PC : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) K := Matrix.fromBlocks 1 0 C 1
  let PnegC : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) K := Matrix.fromBlocks 1 0 (-C) 1
  have hP_mul : PC * PnegC = 1 := by
    simp [PC, PnegC, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hP_mul' : PnegC * PC = 1 := by
    simp [PC, PnegC, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let Xe : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) K := X.val.submatrix e e
  let X' : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) K := PnegC * Xe * PC
  -- Columns of `M` are linearly independent because `MI.det ≠ 0`.
  have hM_li : LinearIndependent K (fun j : Fin r' ↦ X.val ^ j.val *ᵥ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hMIc : MI *ᵥ c = 0 := by
      ext a
      have ha := congrFun hc (σ a)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
      simpa [MI, M, Matrix.mulVec, dotProduct, mul_comm] using ha
    have h0 := congrArg (MI⁻¹ *ᵥ ·) hMIc
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMI_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h0
    exact fun j ↦ congrFun h0 j
  -- Since `r' + 1` Krylov vectors are dependent while the first `r'` are independent,
  -- `X^r' *ᵥ v` lies in the span of `{X^0 v, ..., X^(r'-1) v}`.
  have hXrv_mem : ∃ α : Fin r' → K, X.val ^ r' *ᵥ v = ∑ j : Fin r', α j • (X.val ^ j.val *ᵥ v) := by
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hc_sum, j₀, hj₀⟩ := hdep
    have hlast_ne : c ⟨r', Nat.lt_succ_self r'⟩ ≠ 0 := by
      intro hlast0
      have hsum' : ∑ j : Fin r', c ⟨j.val, by omega⟩ • (X.val ^ j.val *ᵥ v) = 0 := by
        rw [Fin.sum_univ_castSucc] at hc_sum
        have hlast_eq : (Fin.last r' : Fin (r.val + 2)) = ⟨r', Nat.lt_succ_self r'⟩ := rfl
        rw [hlast_eq, hlast0, zero_smul, add_zero] at hc_sum
        exact hc_sum
      have hall := (Fintype.linearIndependent_iff.mp hM_li)
        (fun j : Fin r' ↦ c ⟨j.val, by omega⟩) hsum'
      by_cases hj : j₀.val < r'
      · exact hj₀ (by simpa [Fin.ext_iff] using hall ⟨j₀.val, hj⟩)
      · have hjeq : j₀ = ⟨r', Nat.lt_succ_self r'⟩ :=
          Fin.ext (by have := j₀.isLt; dsimp only; omega)
        exact hj₀ (hjeq ▸ hlast0)
    refine ⟨fun j ↦ -(c ⟨r', Nat.lt_succ_self r'⟩)⁻¹ * c j.castSucc, ?_⟩
    rw [Fin.sum_univ_castSucc] at hc_sum
    have hlast_eq : (Fin.last r' : Fin (r.val + 2)) = ⟨r', Nat.lt_succ_self r'⟩ := rfl
    rw [hlast_eq] at hc_sum
    ext i
    have hi := congrFun hc_sum i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.val_castSucc] at hi ⊢
    have h1 : c ⟨r', Nat.lt_succ_self r'⟩ * (X.val ^ r' *ᵥ v) i =
        -∑ j : Fin r', c j.castSucc * (X.val ^ j.val *ᵥ v) i := by
      linear_combination hi
    calc (X.val ^ r' *ᵥ v) i
        = (c ⟨r', Nat.lt_succ_self r'⟩)⁻¹ *
            (c ⟨r', Nat.lt_succ_self r'⟩ * (X.val ^ r' *ᵥ v) i) := by
          rw [inv_mul_cancel_left₀ hlast_ne]
      _ = (c ⟨r', Nat.lt_succ_self r'⟩)⁻¹ *
            (-∑ j : Fin r', c j.castSucc * (X.val ^ j.val *ᵥ v) i) := by rw [h1]
      _ = ∑ j : Fin r', -(c ⟨r', Nat.lt_succ_self r'⟩)⁻¹ * c j.castSucc *
            (X.val ^ j.val *ᵥ v) i := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
  -- Hence `X.val * M = M * B` for some `r' × r'` companion matrix `B`,
  -- so `X'` has zero `(2, 1)` block.
  obtain ⟨α, hα⟩ := hXrv_mem
  let B : Matrix (Fin r') (Fin r') K :=
    Matrix.of fun i j ↦
      if j.val + 1 = r' then α i
      else if i.val = j.val + 1 then 1 else 0
  have hXM : X.val * M = M * B := by
    ext l j
    have h1 : (X.val * M) l j = (X.val ^ (j.val + 1) *ᵥ v) l := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.mulVec, dotProduct]
    rw [h1]
    by_cases hj : j.val + 1 = r'
    · rw [hj, hα]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, M, B,
        Matrix.of_apply, hj, ↓reduceIte]
      apply Finset.sum_congr rfl; intro i _; ring
    · have hjlt : j.val + 1 < r' := by have := j.isLt; omega
      simp only [Matrix.mul_apply, M, B, Matrix.of_apply, hj, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨j.val + 1, hjlt⟩]
      · simp
      · intro i _ hne
        have hne' : i.val ≠ j.val + 1 := fun h ↦ hne (Fin.ext h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
  have hX'_21 : ∀ (i : Ic) (a : Fin r'), X' (Sum.inr i) (Sum.inl a) = 0 := by
    have hPC_M : (M * MI⁻¹).submatrix e id = PC.submatrix id Sum.inl := by
      ext x a
      cases x with
      | inl b =>
        simp only [Matrix.submatrix_apply, id_eq, PC, Matrix.fromBlocks_apply₁₁, e,
          Equiv.coe_fn_mk, Sum.elim_inl]
        have hsub : (M * MI⁻¹) (σ b) a = (MI * MI⁻¹) b a := by
          simp [MI, Matrix.mul_apply]
        rw [hsub, Matrix.mul_nonsing_inv _ hMI_unit]
      | inr i =>
        simp only [Matrix.submatrix_apply, id_eq, PC, Matrix.fromBlocks_apply₂₁, e,
          Equiv.coe_fn_mk, Sum.elim_inr, C]
        simp [Mout, Matrix.mul_apply]
    have hXe_PC : Xe * PC.submatrix id Sum.inl = PC.submatrix id Sum.inl * (MI * B * MI⁻¹) := by
      rw [← hPC_M]
      ext x a
      have hlhs : (Xe * (M * MI⁻¹).submatrix e id) x a = (X.val * (M * MI⁻¹)) (e x) a := by
        simp only [Xe, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      have hcancel : X.val * (M * MI⁻¹) = (M * MI⁻¹) * (MI * B * MI⁻¹) := by
        rw [← Matrix.mul_assoc, hXM, Matrix.mul_assoc M B MI⁻¹,
          ← Matrix.mul_assoc (M * MI⁻¹), Matrix.mul_assoc M MI⁻¹ (MI * B),
          ← Matrix.mul_assoc MI⁻¹ MI B, Matrix.nonsing_inv_mul _ hMI_unit,
          Matrix.one_mul, Matrix.mul_assoc]
      rw [hlhs, hcancel]
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have hprod : X'.submatrix id Sum.inl =
        (Matrix.fromBlocks (MI * B * MI⁻¹) 0 0 0 : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) K).submatrix
          id Sum.inl := by
      ext x a
      have h1 : X'.submatrix id Sum.inl = PnegC * (Xe * PC.submatrix id Sum.inl) := by
        ext y b
        simp [X', Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply]
      rw [h1, hXe_PC, ← Matrix.mul_assoc]
      have h2 : PnegC * PC.submatrix id Sum.inl =
          (1 : Matrix (Fin r' ⊕ Ic) (Fin r' ⊕ Ic) K).submatrix id Sum.inl := by
        ext y b
        have := congrFun (congrFun hP_mul' y) (Sum.inl b)
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at this ⊢
        exact this
      rw [h2]
      cases x with
      | inl b =>
        simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
      | inr i =>
        simp [Matrix.mul_apply, Matrix.submatrix_apply]
    intro i a
    have h := congrFun (congrFun hprod (Sum.inr i)) a
    simpa [Matrix.submatrix_apply] using h
  have hX'_tr : X'.trace = 0 := by
    have h1 : X'.trace = Xe.trace := by
      dsimp only [X']
      rw [Matrix.trace_mul_cycle, hP_mul, Matrix.one_mul]
    have h2 : Xe.trace = X.val.trace := by
      simp only [Xe, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1, h2]
    exact X.property
  -- Also `W * M = 0` gives `W_I = -(W_out * C)`.
  have hWM_zero : W * M = 0 := by
    ext j a
    have hr := congrFun hkrylov (⟨a.val, by omega⟩, j)
    simp only [krylovMat_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
    have hmul : (W * M) j a = ((W * X.val ^ a.val) *ᵥ v) j := by
      simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.mulVec, dotProduct]
      calc ∑ l : Fin n, W j l * ∑ m : Fin n, (X.val ^ a.val) l m * v m
          = ∑ l : Fin n, ∑ m : Fin n, W j l * (X.val ^ a.val) l m * v m := by
            apply Finset.sum_congr rfl; intro l _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m _; ring
        _ = ∑ m : Fin n, ∑ l : Fin n, W j l * (X.val ^ a.val) l m * v m := Finset.sum_comm
        _ = ∑ m : Fin n, (∑ l : Fin n, W j l * (X.val ^ a.val) l m) * v m := by
            apply Finset.sum_congr rfl; intro m _; rw [Finset.sum_mul]
    rw [hmul]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hr
  have hWI_eq : W.submatrix id σ = -(W.submatrix id Subtype.val * C) := by
    have hsplit : W.submatrix id σ * MI + W.submatrix id Subtype.val * Mout = 0 := by
      ext j a
      have h0 := congrFun (congrFun hWM_zero j) a
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Matrix.submatrix_apply,
        id_eq, MI, Mout] at h0 ⊢
      have hs : (∑ i : Fin n, W j i * M i a) =
          (∑ i ∈ I, W j i * M i a) + ∑ i ∈ Iᶜ, W j i * M i a :=
        (Finset.sum_add_sum_compl I (fun i ↦ W j i * M i a)).symm
      have hsumI : ∑ i ∈ I, W j i * M i a = ∑ b : Fin r', W j (σ b) * M (σ b) a :=
        Finset.sum_image fun b₁ _ b₂ _ h ↦ hσ h
      have hsumIc : ∑ i ∈ Iᶜ, W j i * M i a = ∑ i : Ic, W j i.val * M i.val a := by
        rw [← Finset.sum_subtype Iᶜ (fun _ ↦ Finset.mem_compl) (fun i ↦ W j i * M i a)]
      rw [hs, hsumI, hsumIc] at h0
      exact h0
    have hmul := congrArg (· * MI⁻¹) hsplit
    rw [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMI_unit,
      Matrix.mul_one, Matrix.mul_assoc] at hmul
    change W.submatrix id σ + W.submatrix id Subtype.val * C = 0 at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  -- Evaluate `numB` at `t := (C, X', W_out)` to recover `coordsOf hn1 X.val W`.
  let t : ParamB → K :=
    Sum.elim (fun q ↦ C q.1 q.2)
      (Sum.elim (fun p ↦ X' p.val.1 p.val.2) (fun q ↦ W q.1 q.2.val))
  let ev := MvPolynomial.eval t
  have hC_ev : Csym.map ev = C := by ext i a; simp [Csym, ev, t]
  have hX'_ev : X'sym.map ev = X' := by
    ext p q
    simp only [Matrix.map_apply, X'sym, Matrix.of_apply]
    by_cases h21 : p.isRight ∧ q.isLeft
    · simp only [h21, and_self, ↓reduceDIte, map_zero]
      cases p with
      | inl _ => simp at h21
      | inr ip =>
        cases q with
        | inl aq => exact (hX'_21 ip aq).symm
        | inr _ => simp at h21
    · simp only [h21, ↓reduceDIte]
      by_cases h00 : (p, q) = (Sum.inl zeroR, Sum.inl zeroR)
      · simp only [h00, ↓reduceDIte]
        rcases Prod.mk.inj h00 with ⟨rfl, rfl⟩
        simp only [ev, map_neg, map_sum, MvPolynomial.eval_X, t, Sum.elim_inr, Sum.elim_inl]
        have htr := hX'_tr
        rw [Matrix.trace, ← Finset.add_sum_erase _ _
          (Finset.mem_univ (Sum.inl zeroR : Fin r' ⊕ Ic))] at htr
        simp only [Matrix.diag] at htr
        rw [Finset.sum_attach (Finset.univ.erase (Sum.inl zeroR : Fin r' ⊕ Ic)) (fun m ↦ X' m m)]
        linear_combination -htr
      · simp only [h00, ↓reduceDIte, ev, t, MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl]
  have hPC_ev : PCsym.map ev = PC := by
    ext p q
    cases p <;> cases q <;>
      simp [PCsym, PC, Matrix.map_apply, Csym, ev, t, Matrix.one_apply, apply_ite]
  have hPnegC_ev : PnegCsym.map ev = PnegC := by
    ext p q
    cases p <;> cases q <;>
      simp [PnegCsym, PnegC, Matrix.map_apply, Csym, ev, t, Matrix.one_apply, apply_ite]
  have hX_ev : Xsym.map ev = X.val := by
    have hconj : (PCsym * X'sym * PnegCsym).map ev = Xe := by
      rw [← RingHom.mapMatrix_apply, map_mul, map_mul]
      change PCsym.map ev * X'sym.map ev * PnegCsym.map ev = Xe
      rw [hPC_ev, hX'_ev, hPnegC_ev]
      dsimp only [X']
      rw [← Matrix.mul_assoc PC, ← Matrix.mul_assoc PC, hP_mul, Matrix.one_mul,
        Matrix.mul_assoc, hP_mul, Matrix.mul_one]
    ext i j
    have hce := congrFun (congrFun hconj (e.symm i)) (e.symm j)
    simpa [Xsym, Xe, Matrix.map_apply] using hce
  have hWout_ev : Woutsym.map ev = W.submatrix id Subtype.val := by
    ext j i; simp [Woutsym, ev, t]
  have hWI_ev : WIsym.map ev = W.submatrix id σ := by
    rw [hWI_eq]
    ext j a
    simp only [Matrix.map_apply, WIsym, Matrix.neg_apply, Matrix.mul_apply, map_neg, map_sum,
      map_mul, Matrix.submatrix_apply, id_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro ic _
    simp [Woutsym, Csym, ev, t]
  have hcoords_eq : coordsOf hn1 X.val W = fun u ↦ ev (numB u) / ev 1 := by
    ext u
    rw [map_one, div_one]
    rcases u with p | ⟨j, i⟩
    · simp only [coordsOf_inl, numB, Sum.elim_inl]
      have hxe := congrFun (congrFun hX_ev p.val.1) p.val.2
      simpa [Matrix.map_apply] using hxe.symm
    · simp only [coordsOf_inr, numB, Sum.elim_inr]
      cases h : e.symm i with
      | inl a =>
        have hi : i = σ a := by
          have := congrArg e h
          rw [e.apply_symm_apply] at this
          simpa [e] using this
        have hwe := congrFun (congrFun hWI_ev j) a
        simpa [Matrix.map_apply, hi] using hwe.symm
      | inr ic =>
        have hi : i = ic.val := by
          have := congrArg e h
          rw [e.apply_symm_apply] at this
          simpa [e] using this
        have hwe := congrFun (congrFun hWout_ev j) ic
        simpa [Matrix.map_apply, hi] using hwe.symm
  have hden_ne : ev (1 : MvPolynomial ParamB K) ≠ 0 := by simp
  have havoid := hQ_avoid (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁) hQval
  rcases hXW with h1 | ⟨s, hs⟩
  · exact havoid.1 t hden_ne (h1.symm.trans hcoords_eq)
  · exact havoid.2 s t hden_ne (hs.symm.trans hcoords_eq)

end CaseB

/-! ### 4. Regime 3 Assembly: `n = k * d + (k - 1)` -/

section RegimeThree

/-- **Vorushilov Regime 3 (`n = k * d + (k - 1)`, `k ≥ 2`, `d ≥ 1`)**: over an algebraically closed
field `K` of characteristic zero, `SpecialLinearSemidirect (Fin n) (Fin k) K` is of Kronecker
type. -/
theorem isKroneckerType_of_rem_pred_zariski
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] {n k d : ℕ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k * d + (k - 1)) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) := by
  classical
  subst hn
  have hn1 : 1 ≤ k * d + (k - 1) := by
    have : 2 * d ≤ k * d := Nat.mul_le_mul_right d hk
    omega
  let IdxA := Fin (k * d + (k - 1)) ×
    {σ : Fin (d + 1) → Fin (k * d + (k - 1)) // Function.Injective σ}
  let IdxB :=
    Σ r : Fin d, {σ : Fin (r.val + 1) → Fin (k * d + (k - 1)) // Function.Injective σ}
  have hA : ∀ α : IdxA,
      ∃ Q : MvPolynomial (Coords (k * d + (k - 1)) k hn1 ⊕ Coords (k * d + (k - 1)) k hn1) K,
        Q ≠ 0 ∧
        ∀ (X₀ X₁ : SpecialLinear.sl (Fin (k * d + (k - 1))) K)
          (W₀ W₁ : Matrix (Fin k) (Fin (k * d + (k - 1))) K),
          MvPolynomial.eval
            (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁)) Q ≠ 0 →
          ∀ (X : SpecialLinear.sl (Fin (k * d + (k - 1))) K)
            (W : Matrix (Fin k) (Fin (k * d + (k - 1))) K),
            (coordsOf hn1 X.val W = coordsOf hn1 X₁.val W₁ ∨
              ∃ s : K, coordsOf hn1 X.val W =
                coordsOf hn1 X₀.val W₀ + s • coordsOf hn1 X₁.val W₁) →
            ∀ v : Fin (k * d + (k - 1)) → K, v α.1 = 1 →
              krylovMat (d + 1) W X.val *ᵥ v = 0 →
              ((Matrix.of fun i (r : Fin (d + 1)) ↦ (X.val ^ r.val *ᵥ v) i).submatrix
                α.2.val id).det = 0 :=
    fun α ↦ exists_poly_caseA hk hd rfl hn1 α.1 α.2.val α.2.property
  have hB : ∀ β : IdxB,
      ∃ Q : MvPolynomial (Coords (k * d + (k - 1)) k hn1 ⊕ Coords (k * d + (k - 1)) k hn1) K,
        Q ≠ 0 ∧
        ∀ (X₀ X₁ : SpecialLinear.sl (Fin (k * d + (k - 1))) K)
          (W₀ W₁ : Matrix (Fin k) (Fin (k * d + (k - 1))) K),
          MvPolynomial.eval
            (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁)) Q ≠ 0 →
          ∀ (X : SpecialLinear.sl (Fin (k * d + (k - 1))) K)
            (W : Matrix (Fin k) (Fin (k * d + (k - 1))) K),
            (coordsOf hn1 X.val W = coordsOf hn1 X₁.val W₁ ∨
              ∃ s : K, coordsOf hn1 X.val W =
                coordsOf hn1 X₀.val W₀ + s • coordsOf hn1 X₁.val W₁) →
            ∀ v : Fin (k * d + (k - 1)) → K,
              krylovMat (d + 1) W X.val *ᵥ v = 0 →
              ¬ LinearIndependent K (fun j : Fin (β.1.val + 2) ↦ X.val ^ j.val *ᵥ v) →
              ((Matrix.of fun i (j : Fin (β.1.val + 1)) ↦
                (X.val ^ j.val *ᵥ v) i).submatrix β.2.val id).det = 0 :=
    fun β ↦ exists_poly_caseB hk hd rfl hn1 β.1 β.2.val β.2.property
  let QA : IdxA →
      MvPolynomial (Coords (k * d + (k - 1)) k hn1 ⊕ Coords (k * d + (k - 1)) k hn1) K :=
    fun α ↦ Classical.choose (hA α)
  let QB : IdxB →
      MvPolynomial (Coords (k * d + (k - 1)) k hn1 ⊕ Coords (k * d + (k - 1)) k hn1) K :=
    fun β ↦ Classical.choose (hB β)
  let P : MvPolynomial (Coords (k * d + (k - 1)) k hn1 ⊕ Coords (k * d + (k - 1)) k hn1) K :=
    (∏ α : IdxA, QA α) * (∏ β : IdxB, QB β)
  have hP_ne : P ≠ 0 := by
    refine mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun α _ ↦ (Classical.choose_spec (hA α)).1)
      (Finset.prod_ne_zero_iff.mpr fun β _ ↦ (Classical.choose_spec (hB β)).1)
  refine isKroneckerType_of_mvPolynomial K hn1 P hP_ne k ?_
  intro X₀ X₁ W₀ W₁ hPval μ lam hne
  have hQA_ne : ∀ α : IdxA,
      MvPolynomial.eval
        (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁)) (QA α) ≠ 0 := by
    intro α h0
    apply hPval
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ α) h0, zero_mul]
  have hQB_ne : ∀ β : IdxB,
      MvPolynomial.eval
        (Sum.elim (coordsOf hn1 X₀.val W₀) (coordsOf hn1 X₁.val W₁)) (QB β) ≠ 0 := by
    intro β h0
    apply hPval
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ β) h0, mul_zero]
  have hker_of_chart :
      ∀ (X : SpecialLinear.sl (Fin (k * d + (k - 1))) K)
        (W : Matrix (Fin k) (Fin (k * d + (k - 1))) K),
      (coordsOf hn1 X.val W = coordsOf hn1 X₁.val W₁ ∨
        ∃ s : K, coordsOf hn1 X.val W = coordsOf hn1 X₀.val W₀ + s • coordsOf hn1 X₁.val W₁) →
      LinearMap.ker (krylovMat (d + 1) W X.val).mulVecLin = ⊥ := by
    intro X W hXW
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    by_contra hv_ne
    by_cases hli : LinearIndependent K (fun r : Fin (d + 1) ↦ X.val ^ r.val *ᵥ v)
    · have hex_i₀ : ∃ i₀ : Fin (k * d + (k - 1)), v i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex_i₀
      let v' : Fin (k * d + (k - 1)) → K := (v i₀)⁻¹ • v
      have hv'_i₀ : v' i₀ = 1 := by simp [v', inv_mul_cancel₀ hi₀]
      have hv'_ker : krylovMat (d + 1) W X.val *ᵥ v' = 0 := by
        rw [Matrix.mulVec_smul, hv, smul_zero]
      have hli' : LinearIndependent K (fun r : Fin (d + 1) ↦ X.val ^ r.val *ᵥ v') := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : ∑ r : Fin (d + 1), ((v i₀)⁻¹ * c r) • (X.val ^ r.val *ᵥ v) = 0 := by
          rw [← hc]
          apply Finset.sum_congr rfl
          intro r _
          rw [Matrix.mulVec_smul, smul_smul, mul_comm (v i₀)⁻¹ (c r)]
        have h0 := (Fintype.linearIndependent_iff.mp hli) _ hc'
        intro r
        exact (mul_eq_zero.mp (h0 r)).resolve_left (inv_ne_zero hi₀)
      let M : Matrix (Fin (k * d + (k - 1))) (Fin (d + 1)) K :=
        Matrix.of fun i r ↦ (X.val ^ r.val *ᵥ v') i
      obtain ⟨σ, hσ_inj, hσ_det⟩ := exists_det_submatrix_ne_zero_of_linearIndependent M hli'
      exact hσ_det ((Classical.choose_spec (hA (i₀, ⟨σ, hσ_inj⟩))).2 X₀ X₁ W₀ W₁
        (hQA_ne (i₀, ⟨σ, hσ_inj⟩)) X W hXW v' hv'_i₀ hv'_ker)
    · have hex_dep : ∃ m : ℕ, ¬ LinearIndependent K (fun j : Fin (m + 2) ↦ X.val ^ j.val *ᵥ v) := by
        refine ⟨d - 1, ?_⟩
        intro hli_d
        apply hli
        have heq : d - 1 + 2 = d + 1 := by omega
        let eFin : Fin (d + 1) ≃ Fin (d - 1 + 2) := finCongr heq.symm
        have hcomp : (fun r : Fin (d + 1) ↦ X.val ^ r.val *ᵥ v) =
            (fun j : Fin (d - 1 + 2) ↦ X.val ^ j.val *ᵥ v) ∘ eFin := by
          funext r; simp [eFin]
        rw [hcomp]
        exact hli_d.comp eFin eFin.injective
      set m := Nat.find hex_dep with hm_def
      have hm_dep : ¬ LinearIndependent K (fun j : Fin (m + 2) ↦ X.val ^ j.val *ᵥ v) :=
        Nat.find_spec hex_dep
      have hm_lt : m < d := by
        have hle : m ≤ d - 1 := Nat.find_min' hex_dep (by
          intro hli_d
          apply hli
          have heq : d - 1 + 2 = d + 1 := by omega
          let eFin : Fin (d + 1) ≃ Fin (d - 1 + 2) := finCongr heq.symm
          have hcomp : (fun r : Fin (d + 1) ↦ X.val ^ r.val *ᵥ v) =
              (fun j : Fin (d - 1 + 2) ↦ X.val ^ j.val *ᵥ v) ∘ eFin := by
            funext r; simp [eFin]
          rw [hcomp]
          exact hli_d.comp eFin eFin.injective)
        omega
      have hm_li : LinearIndependent K (fun j : Fin (m + 1) ↦ X.val ^ j.val *ᵥ v) := by
        match hm : m with
        | 0 =>
          rw [Fintype.linearIndependent_iff]
          intro c hc j
          have hj : j = 0 := Fin.ext (by omega)
          subst hj
          rw [Fin.sum_univ_one] at hc
          simp only [Fin.val_zero, pow_zero, Matrix.one_mulVec] at hc
          exact (smul_eq_zero.mp hc).resolve_right hv_ne
        | m' + 1 =>
          have hnot := Nat.find_min hex_dep (show m' < Nat.find hex_dep by omega)
          push Not at hnot
          exact hnot
      let M : Matrix (Fin (k * d + (k - 1))) (Fin (m + 1)) K :=
        Matrix.of fun i j ↦ (X.val ^ j.val *ᵥ v) i
      obtain ⟨σ, hσ_inj, hσ_det⟩ := exists_det_submatrix_ne_zero_of_linearIndependent M hm_li
      let β : IdxB := ⟨⟨m, hm_lt⟩, ⟨σ, hσ_inj⟩⟩
      exact hσ_det ((Classical.choose_spec (hB β)).2 X₀ X₁ W₀ W₁ (hQB_ne β) X W hXW v hv hm_dep)
  have hker_comb :
      LinearMap.ker
        (krylovMat (d + 1) (μ • W₀ + lam • W₁) (μ • X₀.val + lam • X₁.val)).mulVecLin = ⊥ := by
    by_cases hμ : μ = 0
    · have hlam : lam ≠ 0 := fun hl ↦ hne (Prod.ext hμ hl)
      rw [hμ, zero_smul, zero_add, zero_smul, zero_add, ker_krylovMat_smul _ _ hlam]
      exact hker_of_chart X₁ W₁ (Or.inl rfl)
    · let s : K := lam / μ
      have hW_eq : μ • W₀ + lam • W₁ = μ • (W₀ + s • W₁) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hμ]
      have hX_eq : μ • X₀.val + lam • X₁.val = μ • (X₀ + s • X₁).val := by
        change μ • X₀.val + lam • X₁.val = μ • (X₀.val + s • X₁.val)
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hμ]
      rw [hW_eq, hX_eq, ker_krylovMat_smul _ _ hμ]
      refine hker_of_chart (X₀ + s • X₁) (W₀ + s • W₁) (Or.inr ⟨s, ?_⟩)
      ext u
      rcases u with p | q <;> simp [coordsOf_inl, coordsOf_inr]
  exact finrank_slRaisKer_of_ker_krylovMat_eq_bot hk d _ _ hker_comb

end RegimeThree

end PaperLib.SemidirectKronecker
