/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Basis
public import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
public import TauCeti.Combinatorics.Young.VerticalStrip

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Variable Stability, Kostka–Foulkes Polynomials, Dual Cauchy, and Pieri Foundations

Establishes variable stability (`aeval_snoc_zero_hallLittlewoodP`), Kostka–Foulkes polynomials
$K_{\lambda,\mu}(t)$ (`kostkaFoulkes`, `schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP`),
transformed & dual transformed Hall–Littlewood polynomials (`transformedHL`, `dualTransformedHL`),
the Hall–Littlewood Dual Cauchy identity (`sum_aeval_dualTransformedHL_mul_hallLittlewoodP`),
single-column evaluation $P_{(1^a)}(X_b; t) = e_a(X_b)$ (`hallLittlewoodP_singleCol`), and
interval-block symmetrizer replacement (`skewSymmetrize_intSet_esymm_replace`).

## Main declarations

- `TauCeti.aeval_snoc_zero_hallLittlewoodP`, `TauCeti.aeval_truncate_hallLittlewoodP`: variable
  stability of Hall–Littlewood $P$-polynomials under setting trailing variables to zero.
- `TauCeti.kostkaFoulkes`, `TauCeti.schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP`,
  `TauCeti.kostkaFoulkes_eq_zero_of_not_dominates`, `TauCeti.kostkaFoulkes_self`,
  `TauCeti.eval_zero_kostkaFoulkes`, `TauCeti.eval_one_kostkaFoulkes`: Kostka–Foulkes polynomials
  $K_{\lambda,\mu}(t)$, unitriangularity in dominance order, and $t = 0, 1$ specializations.
- `TauCeti.transformedHL`, `TauCeti.dualTransformedHL`,
  `TauCeti.sum_aeval_dualTransformedHL_mul_hallLittlewoodP`: transformed and dual transformed
  Hall–Littlewood polynomials and the Hall–Littlewood Dual Cauchy identity.
- `TauCeti.hlPieriCoeff`, `TauCeti.hallLittlewoodP_singleCol`, `TauCeti.intSet`,
  `TauCeti.skewSymmetrize_intSet_esymm_replace`: Pieri coefficients, single-column evaluation
  $P_{(1^a)}(X_b; t) = e_a(X_b)$, and interval-block symmetrizer replacement.
-/

public section

open MvPolynomial Finset Equiv
open scoped Polynomial

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition ofRowLensFin rowLen_ofRowLensFin card_ofRowLensFin)

private theorem schurPoly_fin_eq_diagramSchurPoly (R : Type*) [CommSemiring R] {d : ℕ} (n : ℕ)
    (μ : d.Partition) : schurPoly (Fin n) R μ = diagramSchurPoly n R (ofPartition μ) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]

private theorem map_aeval_mvPoly {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) : MvPolynomial.map φ
      (aeval f p) = aeval (fun i ↦ MvPolynomial.map φ (f i)) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, map_mul, aeval_X, map_X, aeval_X, hp]

private theorem aeval_comp_mvPoly {σ τ υ R : Type*} [CommSemiring R]
    (g : τ → MvPolynomial υ R) (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    aeval g (aeval f p) = aeval (fun i ↦ aeval g (f i)) p := by
  change ((aeval g).comp (aeval f)) p = aeval (fun i ↦ aeval g (f i)) p
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun _ ↦ by simp) p

private theorem aeval_truncate_of_snoc {R : Type*} [CommSemiring R]
    (P : (n : ℕ) → MvPolynomial (Fin n) R)
    (hsnoc : ∀ k, aeval (Fin.snoc (X : Fin k → MvPolynomial (Fin k) R) 0) (P (k + 1)) = P k)
    {n m : ℕ} (hnm : n ≤ m) : aeval (fun i : Fin m ↦ if h : (i : ℕ) < n then X ⟨i, h⟩
      else (0 : MvPolynomial (Fin n) R)) (P m) = P n := by
  induction m, hnm using Nat.le_induction with
  | base => rw [show (fun i : Fin n ↦ if h : (i : ℕ) < n then X ⟨i, h⟩ else
      (0 : MvPolynomial (Fin n) R)) = X from funext fun i ↦ dite_eq_left i.isLt, aeval_X_left]; rfl
  | succ k _ ih =>
    rw [← ih, ← hsnoc k, aeval_comp_mvPoly]
    refine congrArg (fun f ↦ aeval f _) (funext fun i ↦ Fin.lastCases
      (by rw [Fin.snoc_last, map_zero, dite_eq_right (by simp; omega)])
      (fun j ↦ by rw [Fin.snoc_castSucc, aeval_X]; simp) i)

/-! ### Variable stability of `hallLittlewoodP` -/

section Stability

private def extendPerm {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  τ.viaFintypeEmbedding Fin.castSuccEmb

private theorem extendPerm_castSucc {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    extendPerm τ i.castSucc = (τ i).castSucc := Perm.viaFintypeEmbedding_apply_image _ _ i

private theorem extendPerm_last {n : ℕ} (τ : Perm (Fin n)) :
    extendPerm τ (Fin.last n) = Fin.last n :=
  Perm.viaFintypeEmbedding_apply_notMem_range _ _ (by simp)

private theorem extendPerm_inv {n : ℕ} (τ : Perm (Fin n)) : (extendPerm τ)⁻¹ = extendPerm τ⁻¹ :=
  inv_eq_of_mul_eq_one_right (Perm.ext fun x ↦ Fin.lastCases (by simp [extendPerm_last])
    (fun j ↦ by simp [extendPerm_castSucc]) x)

private theorem extendPerm_mul {n : ℕ} (σ τ : Perm (Fin n)) :
    extendPerm (σ * τ) = extendPerm σ * extendPerm τ := Perm.ext fun x ↦ Fin.lastCases
  (by simp [extendPerm_last]) (fun j ↦ by simp [extendPerm_castSucc]) x

private theorem aeval_snoc_zero_alternant_staircase {R : Type*} [CommRing R] (n : ℕ) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0)
        (alternant (Fin (n + 1)) R (fun j : Fin (n + 1) ↦ n - (j : ℕ))) =
      (∏ i : Fin n, X i) * alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)) := by
  have h1 := alternant_staircase_eq_prod R (n + 1); simp only [Nat.add_sub_cancel] at h1
  rw [h1, alternant_staircase_eq_prod, map_prod, Fin.prod_univ_castSucc,
    show Ioi (Fin.last n) = ∅ from eq_empty_of_forall_notMem fun j hj ↦
      not_lt.mpr (Fin.le_last j) (mem_Ioi.mp hj), prod_empty, map_one, mul_one, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have hsplit : Ioi i.castSucc = insert (Fin.last n) ((Ioi i).map Fin.castSuccEmb) := by
    ext j; simp only [mem_Ioi, mem_insert, mem_map, Fin.castSuccEmb_apply]
    refine Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun k ↦ ?_) j
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or]
    exact ⟨fun h ↦ ⟨k, h, rfl⟩, by rintro ⟨_, hk', h⟩; rwa [← Fin.castSucc_injective _ h]⟩
  rw [hsplit, prod_insert (by simp), map_mul, map_sub, aeval_X, aeval_X, Fin.snoc_castSucc,
    Fin.snoc_last, sub_zero, map_prod, prod_map]
  exact congrArg _ (prod_congr rfl fun _ _ ↦ by simp [Fin.snoc_castSucc])

private theorem aeval_snoc_zero_hlBlockFactor {n : ℕ} {μ : YoungDiagram} (hμ0 : μ.colLen 0 ≤ n) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℤ[X]) 0)
        (hlBlockFactor (fun i : Fin (n + 1) ↦ μ.rowLen i) (Polynomial.X : ℤ[X])) =
      (∏ i : Fin n, X i) *
        hlBlockFactor (fun i : Fin n ↦ μ.rowLen i) (Polynomial.X : ℤ[X]) := by
  let ψ : Fin (n + 1) → MvPolynomial (Fin n) ℤ[X] :=
    Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℤ[X]) 0
  let α₁ : Fin (n + 1) → ℕ := fun i ↦ μ.rowLen i
  let α₀ : Fin n → ℕ := fun i ↦ μ.rowLen i
  have hfact (P : Fin (n + 1) → Fin (n + 1) → Prop) [∀ i j, Decidable (P i j)] (c : ℤ[X]) :
      aeval ψ (∏ i : Fin (n + 1), ∏ j ∈ (Ioi i).filter (P i), (X i - C c * X j)) =
        (∏ i : Fin n, if P i.castSucc (Fin.last n) then X i else 1) *
          ∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j ↦ P i.castSucc j.castSucc),
            (X i - C c * X j) := by
    rw [map_prod, Fin.prod_univ_castSucc,
      show (Ioi (Fin.last n)).filter (P (Fin.last n)) = ∅ from eq_empty_of_forall_notMem
        fun j hj ↦ not_lt.mpr (Fin.le_last j) (mem_Ioi.mp (mem_filter.mp hj).1),
      prod_empty, map_one, mul_one, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have hsub : ((Ioi i.castSucc).filter (P i.castSucc)).erase (Fin.last n) =
        ((Ioi i).filter fun j ↦ P i.castSucc j.castSucc).map Fin.castSuccEmb := by
      ext x; simp only [mem_erase, mem_filter, mem_Ioi, mem_map, Fin.castSuccEmb_apply]
      refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun k ↦ ?_) x
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
      exact ⟨fun h ↦ ⟨k, h.2, rfl⟩, fun ⟨_, hk', h⟩ ↦ ⟨Fin.castSucc_ne_last k, h ▸ hk'⟩⟩
    rw [map_prod]; by_cases hP : P i.castSucc (Fin.last n)
    · rw [ite_eq_left hP, ← mul_prod_erase _ _
        (mem_filter.mpr ⟨mem_Ioi.mpr (Fin.castSucc_lt_last i), hP⟩), map_sub, map_mul, aeval_X,
        aeval_X, aeval_C, show ψ i.castSucc = X i by simp [ψ],
        show ψ (Fin.last n) = (0 : MvPolynomial (Fin n) ℤ[X]) by simp [ψ],
        mul_zero, sub_zero, hsub, prod_map]
      exact congrArg _ (prod_congr rfl fun _ _ ↦ by simp [ψ, MvPolynomial.algebraMap_eq])
    · rw [ite_eq_right hP, one_mul, ← erase_eq_of_notMem (a := Fin.last n)
        (s := (Ioi i.castSucc).filter (P i.castSucc)) (by simp [hP]), hsub, prod_map]
      exact prod_congr rfl fun _ _ ↦ by simp [ψ, MvPolynomial.algebraMap_eq]
  have hαeq (j : Fin n) : α₁ j.castSucc = α₀ j := rfl
  have hf1 := hfact (fun i j ↦ α₁ j ≠ α₁ i) Polynomial.X
  have hf2 := hfact (fun i j ↦ α₁ j = α₁ i) 1
  simp only [hαeq, map_one, one_mul] at hf1 hf2
  rw [hlBlockFactor_def, hlBlockFactor_def, map_mul, map_mul, map_prod, Fin.prod_univ_castSucc,
    map_pow, aeval_X, show μ.rowLen (Fin.last n) = 0 from
      YoungDiagram.rowLen_eq_zero_iff.mpr hμ0, pow_zero, mul_one,
    show (∏ i : Fin n, aeval ψ (X i.castSucc ^ α₁ i.castSucc)) = ∏ i : Fin n, X i ^ α₀ i from
      prod_congr rfl fun i _ ↦ by simp [ψ, α₁, α₀], hf1, hf2]
  have hxs : (∏ i : Fin n, if α₁ (Fin.last n) ≠ α₀ i then
        (X i : MvPolynomial (Fin n) ℤ[X]) else 1) *
      (∏ i : Fin n, if α₁ (Fin.last n) = α₀ i then X i else 1) = ∏ i : Fin n, X i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by by_cases h : α₁ (Fin.last n) = α₀ i <;> simp [h]
  linear_combination (∏ i : Fin n, X i ^ α₀ i) * (∏ i : Fin n, ∏ j ∈ (Ioi i).filter
    (fun j : Fin n ↦ α₀ j ≠ α₀ i), (X i - C Polynomial.X * X j)) *
    (∏ i : Fin n, ∏ j ∈ (Ioi i).filter (fun j : Fin n ↦ α₀ j = α₀ i), (X i - X j)) * hxs

/-- **Variable stability of `hallLittlewoodP`**: evaluating `X (Fin.last n)` at `0` maps
`P_μ(x_0, ..., x_n; t)` to `P_μ(x_0, ..., x_{n-1}; t)`. -/
theorem aeval_snoc_zero_hallLittlewoodP (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram)
    (t : R) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0) (hallLittlewoodP R (n + 1) μ t) =
      hallLittlewoodP R n μ t := by
  suffices huniv : aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℤ[X]) 0)
      (hallLittlewoodPPoly (n + 1) μ) = hallLittlewoodPPoly n μ by
    have h := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) huniv
    rw [hallLittlewoodP_def, hallLittlewoodP_def, ← h, map_aeval_mvPoly]
    exact congrArg (fun g ↦ aeval g _) (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i)
  let ψ : Fin (n + 1) → MvPolynomial (Fin n) ℤ[X] :=
    Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℤ[X]) 0
  have hprod_ne : (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ[X])) *
      alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i)
      (alternant_ne_zero_of_injective (injective_staircase n))
  by_cases hμ1 : μ.colLen 0 ≤ n + 1
  · let α₁ : Fin (n + 1) → ℕ := fun i ↦ μ.rowLen i
    have hα₁ : Antitone α₁ := fun _ _ h ↦ μ.rowLen_anti _ _ h
    let _ : Fintype (Perm (Fin (n + 1)) ⧸ fiberSubgroup α₁) := Fintype.ofFinite _
    have hq := congrArg (aeval ψ) (by simpa only [hallLittlewoodP_polyX] using
      hallLittlewoodP_mul_alternant_eq_sum_quotient ℤ[X] hμ1 Polynomial.X)
    simp only [Nat.add_sub_cancel] at hq
    rw [map_mul, aeval_snoc_zero_alternant_staircase, map_sum] at hq
    have hkill (σ : Perm (Fin (n + 1))) (hpos : α₁ (σ.symm (Fin.last n)) ≠ 0) :
        aeval ψ (Perm.sign σ • rename σ (hlBlockFactor α₁ (Polynomial.X : ℤ[X]))) = 0 := by
      rw [Units.smul_def, map_zsmul, hlBlockFactor_def, map_mul, map_mul, map_mul, map_mul,
        aeval_rename, map_prod, prod_eq_zero (mem_univ (σ.symm (Fin.last n))) (by
          rw [map_pow, aeval_X]; dsimp only [Function.comp_def]
          rw [σ.apply_symm_apply, show ψ (Fin.last n) = (0 : MvPolynomial (Fin n) ℤ[X]) by
            simp [ψ], zero_pow hpos]), zero_mul, zero_mul, smul_zero]
    by_cases hμ0 : μ.colLen 0 ≤ n
    · let α₀ : Fin n → ℕ := fun i ↦ μ.rowLen i
      let _ : Fintype (Perm (Fin n) ⧸ fiberSubgroup α₀) := Fintype.ofFinite _
      have hlast0 : α₁ (Fin.last n) = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr hμ0
      have hterm_ext (τ : Perm (Fin n)) :
          aeval ψ (Perm.sign (extendPerm τ) •
              rename (extendPerm τ) (hlBlockFactor α₁ (Polynomial.X : ℤ[X]))) =
            (∏ i : Fin n, X i) *
              (Perm.sign τ • rename τ (hlBlockFactor α₀ (Polynomial.X : ℤ[X]))) := by
        have hcomp : aeval ((rename τ) ∘ ψ) (hlBlockFactor α₁ (Polynomial.X : ℤ[X])) =
            rename τ (aeval ψ (hlBlockFactor α₁ (Polynomial.X : ℤ[X]))) := by
          change aeval ((rename τ) ∘ ψ) _ = ((rename τ).comp (aeval ψ)) _
          exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun _ ↦ by simp) _
        rw [Units.smul_def, map_zsmul, show Perm.sign (extendPerm τ) = Perm.sign τ from
            Perm.viaFintypeEmbedding_sign τ Fin.castSuccEmb, aeval_rename,
          show ψ ∘ ⇑(extendPerm τ) = (rename τ) ∘ ψ from funext fun x ↦ Fin.lastCases
            (by simp [extendPerm_last, ψ]) (fun j ↦ by simp [extendPerm_castSucc, ψ]) x,
          hcomp, aeval_snoc_zero_hlBlockFactor hμ0, map_mul,
          show rename τ (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ[X])) = ∏ i : Fin n, X i from by
            rw [map_prod]; simp_rw [rename_X]; exact Equiv.prod_comp τ _,
          Units.smul_def, mul_smul_comm]
      have hrhs : (∑ q : Perm (Fin (n + 1)) ⧸ fiberSubgroup α₁,
            aeval ψ (Perm.sign q.out • rename q.out (hlBlockFactor α₁ (Polynomial.X : ℤ[X])))) =
          (∏ i : Fin n, X i) * (∑ q₀ : Perm (Fin n) ⧸ fiberSubgroup α₀,
            Perm.sign q₀.out • rename q₀.out (hlBlockFactor α₀ (Polynomial.X : ℤ[X]))) := by
        rw [mul_sum]; symm
        refine sum_bij_ne_zero (fun q₀ _ _ ↦ QuotientGroup.mk (extendPerm q₀.out))
          (fun _ _ _ ↦ mem_univ _) (fun q₁ _ _ q₂ _ _ h ↦ ?_) (fun q _ hne ↦ ?_) (fun q₀ _ _ ↦ ?_)
        · rw [QuotientGroup.eq, extendPerm_inv, ← extendPerm_mul] at h
          rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
          exact mem_fiberSubgroup.mpr fun i ↦ by
            have := mem_fiberSubgroup.mp h i.castSucc; rwa [extendPerm_castSucc] at this
        · have hr0 : α₁ (q.out.symm (Fin.last n)) = 0 := by
            by_contra hpos; exact hne (hkill q.out hpos)
          let u : Perm (Fin (n + 1)) := Equiv.swap (q.out.symm (Fin.last n)) (Fin.last n)
          have hu : u ∈ fiberSubgroup α₁ := mem_fiberSubgroup.mpr fun i ↦ by
            by_cases h1 : i = q.out.symm (Fin.last n)
            · rw [h1, show u _ = Fin.last n from swap_apply_left _ _, hlast0, hr0]
            · by_cases h2 : i = Fin.last n
              · rw [h2, show u _ = q.out.symm (Fin.last n) from swap_apply_right _ _, hr0, hlast0]
              · rw [show u i = i from swap_apply_of_ne_of_ne h1 h2]
          let σ : Perm (Fin (n + 1)) := q.out * u
          have hσlast : σ (Fin.last n) = Fin.last n := by simp [σ, u]
          let τ : Perm (Fin n) := Equiv.ofBijective (fun i : Fin n ↦
            ⟨(σ i.castSucc : ℕ), Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ i.castSucc).isLt)
              fun h ↦ Fin.castSucc_ne_last i (σ.injective ((Fin.ext h).trans hσlast.symm))⟩)
            (Finite.injective_iff_bijective.mp fun i j hij ↦ Fin.castSucc_injective n
              (σ.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij))))
          have hστ : extendPerm τ = σ := Perm.ext fun x ↦ Fin.lastCases
            (by simp [extendPerm_last, hσlast])
            (fun j ↦ (extendPerm_castSucc τ j).trans (Fin.ext rfl)) x
          let q₀ : Perm (Fin n) ⧸ fiberSubgroup α₀ := QuotientGroup.mk τ
          have hmk : QuotientGroup.mk (extendPerm q₀.out) = q := by
            have hu0 : q₀.out⁻¹ * τ ∈ fiberSubgroup α₀ :=
              QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
            rw [← QuotientGroup.out_eq' q, QuotientGroup.eq]
            have hex : (extendPerm q₀.out)⁻¹ * σ ∈ fiberSubgroup α₁ := by
              rw [extendPerm_inv, ← hστ, ← extendPerm_mul]
              exact mem_fiberSubgroup.mpr fun y ↦ Fin.lastCases (by simp [extendPerm_last])
                (fun j ↦ by rw [extendPerm_castSucc]; exact mem_fiberSubgroup.mp hu0 j) y
            rw [show (extendPerm q₀.out)⁻¹ * q.out = ((extendPerm q₀.out)⁻¹ * σ) * u by
              simp [σ, u, mul_assoc]]
            exact (fiberSubgroup α₁).mul_mem hex hu
          refine ⟨q₀, mem_univ _, fun h0 ↦ hne ?_, hmk⟩
          rw [hlBlockTerm_eq_of_mk_eq hα₁ Polynomial.X (QuotientGroup.out_eq' q |>.trans hmk.symm),
            hterm_ext]; exact h0
        · rw [hlBlockTerm_eq_of_mk_eq hα₁ Polynomial.X (QuotientGroup.out_eq' _), hterm_ext]
      have hq0 : alternant (Fin n) ℤ[X] (fun j : Fin n ↦ n - 1 - (j : ℕ)) *
            hallLittlewoodPPoly n μ = ∑ q₀ : Perm (Fin n) ⧸ fiberSubgroup α₀,
              Perm.sign q₀.out • rename q₀.out (hlBlockFactor α₀ (Polynomial.X : ℤ[X])) := by
        simpa only [hallLittlewoodP_polyX] using
          hallLittlewoodP_mul_alternant_eq_sum_quotient ℤ[X] hμ0 Polynomial.X
      rw [hrhs, ← hq0] at hq
      exact mul_left_cancel₀ hprod_ne (by linear_combination hq)
    · have h0 : ∑ q : Perm (Fin (n + 1)) ⧸ fiberSubgroup α₁, aeval ψ (Perm.sign q.out •
          rename q.out (hlBlockFactor α₁ (Polynomial.X : ℤ[X]))) = 0 := sum_eq_zero fun q _ ↦
        hkill q.out (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
          (by have := (q.out.symm (Fin.last n)).isLt; omega))).ne'
      rw [h0] at hq
      rw [← hallLittlewoodP_polyX n, hallLittlewoodP_eq_zero_of_lt_colLen ℤ[X] (not_le.mp hμ0)]
      exact (mul_eq_zero.mp hq).resolve_left hprod_ne
  · rw [← hallLittlewoodP_polyX (n + 1), ← hallLittlewoodP_polyX n,
      hallLittlewoodP_eq_zero_of_lt_colLen ℤ[X] (not_le.mp hμ1),
      hallLittlewoodP_eq_zero_of_lt_colLen ℤ[X]
        (lt_of_lt_of_le (Nat.lt_succ_self n) (not_le.mp hμ1).le), map_zero]

/-- Iterated variable projection: setting trailing variables `i ≥ n` to zero maps
`P_μ(x_0, ..., x_{m-1}; t)` to `P_μ(x_0, ..., x_{n-1}; t)` for all `n ≤ m`. -/
theorem aeval_truncate_hallLittlewoodP (R : Type*) [CommRing R] {n m : ℕ} (hnm : n ≤ m)
    (μ : YoungDiagram) (t : R) :
    aeval (fun i : Fin m ↦ if h : (i : ℕ) < n then X ⟨i, h⟩ else (0 : MvPolynomial (Fin n) R))
        (hallLittlewoodP R m μ t) = hallLittlewoodP R n μ t :=
  aeval_truncate_of_snoc (fun k ↦ hallLittlewoodP R k μ t)
    (fun k ↦ aeval_snoc_zero_hallLittlewoodP R k μ t) hnm

end Stability

/-! ### Kostka–Foulkes polynomials, transformed $H_\mu$, and Hall–Littlewood Dual Cauchy -/

section KostkaFoulkes

/-- **Kostka–Foulkes polynomial** $K_{\lambda, \mu}(t) \in \mathbb{Z}[t]$: the unique polynomial
coefficient of $P_\mu(X; t)$ in $s_\lambda(X) = \sum_{\mu \vdash d} K_{\lambda,\mu}(t)
P_\mu(X; t)$. -/
noncomputable def kostkaFoulkes {d : ℕ} (lam μ : d.Partition) : ℤ[X] :=
  (hallLittlewoodPBasis d ℤ[X] d Polynomial.X).repr
    ⟨schurPoly (Fin d) ℤ[X] lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
    ⟨μ, by simpa only [Fintype.card_fin] using μ.card_parts_le⟩

private theorem eval₂_intCast_X (p : ℤ[X]) :
    Polynomial.eval₂ (Int.castRingHom ℤ[X]) Polynomial.X p = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq]
  | monomial n a => rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]; simp

/-- **Defining expansion of Schur polynomials in Hall–Littlewood polynomials** in any number of
variables `n`, over any commutative ring `R` and parameter `t : R`:
`s_λ(X_n) = ∑_{μ ⊢ d} K_{λ,μ}(t) • P_μ(X_n; t)`. -/
theorem schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP (R : Type*) [CommRing R] {d : ℕ}
    (n : ℕ) (lam : d.Partition) (t : R) : schurPoly (Fin n) R lam = ∑ μ : d.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) •
        hallLittlewoodP R n (ofPartition μ) t := by
  suffices huniv : ∀ m : ℕ, schurPoly (Fin m) ℤ[X] lam = ∑ μ : d.Partition,
      kostkaFoulkes lam μ • hallLittlewoodP ℤ[X] m (ofPartition μ) Polynomial.X by
    have h := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) (huniv n)
    rw [map_schurPoly, map_sum] at h
    refine h.trans (sum_congr rfl fun μ _ ↦ ?_)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, map_C, map_hallLittlewoodP]; simp
  have htrunc_s {a b : ℕ} (hab : a ≤ b) : aeval (fun i : Fin b ↦ if h : (i : ℕ) < a then X ⟨i, h⟩
      else (0 : MvPolynomial (Fin a) ℤ[X])) (schurPoly (Fin b) ℤ[X] lam) =
      schurPoly (Fin a) ℤ[X] lam := by
    rw [schurPoly_fin_eq_diagramSchurPoly, schurPoly_fin_eq_diagramSchurPoly]
    exact aeval_truncate_of_snoc (fun k ↦ diagramSchurPoly k ℤ[X] (ofPartition lam))
      (fun k ↦ aeval_snoc_zero_diagramSchurPoly (R := ℤ[X]) k (ofPartition lam)) hab
  have hge (N : ℕ) (hN : d ≤ N) : schurPoly (Fin N) ℤ[X] lam = ∑ μ : d.Partition,
      kostkaFoulkes lam μ • hallLittlewoodP ℤ[X] N (ofPartition μ) Polynomial.X := by
    let c (M : ℕ) (hM : d ≤ M) (μ : d.Partition) : ℤ[X] :=
      (hallLittlewoodPBasis M ℤ[X] d Polynomial.X).repr
        ⟨schurPoly (Fin M) ℤ[X] lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
        ⟨μ, by simpa only [Fintype.card_fin] using μ.card_parts_le.trans hM⟩
    have hexp (M : ℕ) (hM : d ≤ M) : schurPoly (Fin M) ℤ[X] lam =
        ∑ μ : d.Partition, c M hM μ • hallLittlewoodP ℤ[X] M (ofPartition μ) Polynomial.X := by
      have hval := congrArg Subtype.val ((hallLittlewoodPBasis M ℤ[X] d Polynomial.X).sum_repr
        ⟨schurPoly (Fin M) ℤ[X] lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul, coe_hallLittlewoodPBasis] at hval
      exact hval.trans (sum_bij (fun ξ _ ↦ ξ.val) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun μ _ ↦ ⟨⟨μ, by simpa only [Fintype.card_fin] using μ.card_parts_le.trans hM⟩,
          mem_univ _, rfl⟩) (fun _ _ ↦ rfl))
    have hproj := congrArg (aeval (R := ℤ[X]) (fun i : Fin N ↦ if h : (i : ℕ) < d then X ⟨i, h⟩
      else (0 : MvPolynomial (Fin d) ℤ[X]))) (hexp N hN)
    rw [htrunc_s hN, map_sum] at hproj
    have hproj' : schurPoly (Fin d) ℤ[X] lam = ∑ μ : d.Partition,
        c N hN μ • hallLittlewoodP ℤ[X] d (ofPartition μ) Polynomial.X :=
      hproj.trans (sum_congr rfl fun μ _ ↦ by rw [map_smul, aeval_truncate_hallLittlewoodP ℤ[X] hN])
    have hceq : c N hN = kostkaFoulkes lam := funext fun μ ↦ sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp (linearIndependent_hallLittlewoodP (R := ℤ[X]) (n := d)
        (d := d) le_rfl Polynomial.X) (fun ξ ↦ c N hN ξ - kostkaFoulkes lam ξ) (by
          simp_rw [sub_smul, sum_sub_distrib, ← hproj', ← show c d le_rfl = kostkaFoulkes lam from
            rfl, ← hexp d le_rfl, sub_self]) μ)
    simpa only [hceq] using hexp N hN
  intro m; let N := max m d
  have h1 := congrArg (aeval (R := ℤ[X]) (fun i : Fin N ↦ if h : (i : ℕ) < m then X ⟨i, h⟩
    else (0 : MvPolynomial (Fin m) ℤ[X]))) (hge N (le_max_right m d))
  rw [htrunc_s (le_max_left m d), map_sum] at h1
  exact h1.trans (sum_congr rfl fun μ _ ↦ by
    rw [map_smul, aeval_truncate_hallLittlewoodP ℤ[X] (le_max_left m d)])

private theorem schurPolyBasis_repr_sum_kostkaFoulkes {d : ℕ} (lam ν : d.Partition) :
    (if lam = ν then (1 : ℤ[X]) else 0) = ∑ ξ : d.Partition, kostkaFoulkes lam ξ *
      (schurPolyBasis (Fin d) ℤ[X] d).repr
        ⟨hallLittlewoodP ℤ[X] d (ofPartition ξ) Polynomial.X,
          hallLittlewoodP_mem_symmetricHomogeneousSubmodule ξ Polynomial.X⟩
        ⟨ν, by simpa only [Fintype.card_fin] using ν.card_parts_le⟩ := by
  let idx (a : d.Partition) : {ξ : d.Partition // ξ.parts.card ≤ Fintype.card (Fin d)} :=
    ⟨a, by simpa only [Fintype.card_fin] using a.card_parts_le⟩
  have hexp : schurPolyBasis (Fin d) ℤ[X] d (idx lam) = ∑ ξ : d.Partition, kostkaFoulkes lam ξ •
      ⟨hallLittlewoodP ℤ[X] d (ofPartition ξ) Polynomial.X,
        hallLittlewoodP_mem_symmetricHomogeneousSubmodule ξ Polynomial.X⟩ := by
    refine Subtype.ext ?_; rw [coe_schurPolyBasis]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, eval₂_intCast_X] using
      schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP ℤ[X] d lam Polynomial.X
  have h := congrArg (fun p ↦ (schurPolyBasis (Fin d) ℤ[X] d).repr p (idx ν)) hexp
  rw [Module.Basis.repr_self, Finsupp.single_apply, map_sum] at h
  have hite : (if idx ν = idx lam then (1 : ℤ[X]) else 0) = if lam = ν then 1 else 0 := by
    by_cases hln : lam = ν
    · subst hln; simp
    · rw [ite_eq_right (fun e ↦ hln (congrArg Subtype.val e).symm), ite_eq_right hln]
  rw [← hite, h, sum_apply]
  exact sum_congr rfl fun ξ _ ↦ by
    rw [map_smul, smul_apply, smul_eq_mul]

open scoped PartitionLex in
/-- **Dominance vanishing of Kostka–Foulkes polynomials**: `K_{λ, μ}(t) = 0` unless
`λ.Dominates μ`. -/
theorem kostkaFoulkes_eq_zero_of_not_dominates {d : ℕ} {lam μ : d.Partition}
    (hnd : ¬ lam.Dominates μ) : kostkaFoulkes lam μ = 0 := by
  have hall : ∀ x : OrderDual d.Partition,
      ¬ lam.Dominates (OrderDual.ofDual x) → kostkaFoulkes lam (OrderDual.ofDual x) = 0 := by
    intro x; induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hnd_x; set ν : d.Partition := OrderDual.ofDual x
      have hcoord := schurPolyBasis_repr_sum_kostkaFoulkes lam ν
      rw [ite_eq_right (fun (h : lam = ν) ↦ hnd_x (h ▸ Nat.Partition.dominates_refl lam)),
        sum_eq_single ν] at hcoord
      · rw [schurPolyBasis_repr_hallLittlewoodP_self ⟨ν, by simpa using ν.card_parts_le⟩
          Polynomial.X, mul_one] at hcoord; exact hcoord.symm
      · intro ξ _ hξν
        by_cases hdom : ξ.Dominates ν
        · have hz : kostkaFoulkes lam ξ = 0 := ih (OrderDual.toDual ξ)
            (lt_of_le_of_ne (Nat.Partition.lex_le_of_dominates hdom)
              (fun h ↦ hξν (congrArg OrderDual.ofDual h)))
            (fun h ↦ hnd_x (Nat.Partition.dominates_iff.mpr fun k ↦
              (Nat.Partition.dominates_iff.mp hdom k).trans (Nat.Partition.dominates_iff.mp h k)))
          rw [hz, zero_mul]
        · rw [schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates
            ⟨ξ, by simpa using ξ.card_parts_le⟩ ⟨ν, by simpa using ν.card_parts_le⟩
            Polynomial.X hdom, mul_zero]
      · intro h; exact absurd (mem_univ _) h
  exact hall (OrderDual.toDual μ) hnd

open scoped PartitionLex in
/-- **Unit diagonal of Kostka–Foulkes polynomials**: `K_{λ, λ}(t) = 1`. -/
@[simp] theorem kostkaFoulkes_self {d : ℕ} (lam : d.Partition) : kostkaFoulkes lam lam = 1 := by
  have hcoord := schurPolyBasis_repr_sum_kostkaFoulkes lam lam
  rw [ite_eq_left rfl, sum_eq_single lam] at hcoord
  · rw [schurPolyBasis_repr_hallLittlewoodP_self ⟨lam, by simpa using lam.card_parts_le⟩
      Polynomial.X, mul_one] at hcoord; exact hcoord.symm
  · intro ξ _ hξ
    by_cases hdom : ξ.Dominates lam
    · rw [kostkaFoulkes_eq_zero_of_not_dominates (fun h ↦ hξ (le_antisymm
        (Nat.Partition.lex_le_of_dominates h) (Nat.Partition.lex_le_of_dominates hdom))), zero_mul]
    · rw [schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates
        ⟨ξ, by simpa using ξ.card_parts_le⟩ ⟨lam, by simpa using lam.card_parts_le⟩
        Polynomial.X hdom, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- **Specialization at `t = 0`**: `K_{λ, μ}(0) = δ_{λ, μ}`. -/
@[simp] theorem eval_zero_kostkaFoulkes {d : ℕ} (lam μ : d.Partition) :
    (kostkaFoulkes lam μ).eval 0 = if lam = μ then 1 else 0 := by
  have h := schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP ℤ d lam 0
  simp only [hallLittlewoodP_eval_zero_ofPartition] at h
  have h0 : ∑ ξ : d.Partition,
      ((kostkaFoulkes lam ξ).eval 0 - if lam = ξ then 1 else 0) • schurPoly (Fin d) ℤ ξ = 0 := by
    have hev (ξ : d.Partition) : Polynomial.eval₂ (Int.castRingHom ℤ) 0 (kostkaFoulkes lam ξ) =
        (kostkaFoulkes lam ξ).eval 0 :=
      (congrArg (fun f ↦ Polynomial.eval₂ f 0 _) (Subsingleton.elim _ _))
    simp_rw [hev] at h
    simp_rw [sub_smul, sum_sub_distrib, ← h, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ,
      ite_true, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (linearIndependent_schurPoly (σ := Fin d) (R := ℤ) (n := d) (by rw [Fintype.card_fin])) _ h0 μ)

/-- **Specialization at `t = 1`**: `K_{λ, μ}(1) = K_{λ, μ}` (the ordinary Kostka number). -/
@[simp] theorem eval_one_kostkaFoulkes {d : ℕ} (lam μ : d.Partition) :
    (kostkaFoulkes lam μ).eval 1 = (kostkaNumber lam μ : ℤ) := by
  have h := schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP ℤ d lam 1
  simp only [hallLittlewoodP_eval_one] at h
  have hμd : μ.parts.card ≤ Fintype.card (Fin d) := by rw [Fintype.card_fin]; exact μ.card_parts_le
  have hc := congrArg (fun p : MvPolynomial (Fin d) ℤ ↦ p.coeff (partWeight (Fin d) μ)) h
  rw [coeff_schurPoly_partWeight lam μ (by rw [YoungDiagram.colLen_zero_ofPartition]; exact hμd),
    coeff_sum, sum_eq_single μ] at hc
  · rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_msymm_partWeight ℤ μ μ hμd,
      ite_eq_left rfl, smul_eq_mul, mul_one] at hc
    rw [Polynomial.eval]
    exact (congrArg (fun f ↦ Polynomial.eval₂ f 1 _) (Subsingleton.elim _ _)).trans hc.symm
  · intro ξ _ hξ
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_msymm_partWeight ℤ ξ μ hμd,
      ite_eq_right hξ.symm, smul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- **Transformed Hall–Littlewood polynomial**
$H_\mu(X_n; t) = \sum_{\lambda \vdash |\mu|} K_{\lambda, \mu}(t) s_\lambda(X_n)$. -/
noncomputable def transformedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial (Fin n) R := ∑ lam : μ.card.Partition,
  Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam (shapePartition μ)) •
    schurPoly (Fin n) R lam

theorem transformedHL_def (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    transformedHL R n μ t = ∑ lam : μ.card.Partition, Polynomial.eval₂ (Int.castRingHom R) t
      (kostkaFoulkes lam (shapePartition μ)) • schurPoly (Fin n) R lam := (rfl)

/-- **Dual transformed Hall–Littlewood polynomial**
$\omega H_\mu(X_n; t) = \sum_{\lambda \vdash |\mu|} K_{\lambda, \mu}(t) s_{\lambda'}(X_n)$. -/
noncomputable def dualTransformedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial (Fin n) R := ∑ lam : μ.card.Partition,
  Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam (shapePartition μ)) •
    schurPoly (Fin n) R lam.conjugate

theorem dualTransformedHL_def (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    dualTransformedHL R n μ t = ∑ lam : μ.card.Partition, Polynomial.eval₂ (Int.castRingHom R) t
      (kostkaFoulkes lam (shapePartition μ)) • schurPoly (Fin n) R lam.conjugate := (rfl)

@[simp] theorem map_transformedHL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (μ : YoungDiagram) (t : R) : MvPolynomial.map f (transformedHL R n μ t) =
      transformedHL S n μ (f t) := by
  simp only [transformedHL_def, map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
    map_C, map_schurPoly, Polynomial.hom_eval₂, show ((MvPolynomial.map (σ := Fin n) f).comp
      (C.comp (Int.castRingHom R)) : ℤ →+* MvPolynomial (Fin n) S) = C.comp (Int.castRingHom S)
      from Subsingleton.elim _ _]

@[simp] theorem map_dualTransformedHL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (μ : YoungDiagram) (t : R) : MvPolynomial.map f (dualTransformedHL R n μ t) =
      dualTransformedHL S n μ (f t) := by
  simp only [dualTransformedHL_def, map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
    map_C, map_schurPoly, Polynomial.hom_eval₂, show ((MvPolynomial.map (σ := Fin n) f).comp
      (C.comp (Int.castRingHom R)) : ℤ →+* MvPolynomial (Fin n) S) = C.comp (Int.castRingHom S)
      from Subsingleton.elim _ _]

theorem isSymmetric_transformedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    (transformedHL R n μ t).IsSymmetric := fun σ ↦ by
  simp only [transformedHL_def, map_sum, map_smul, schurPoly_isSymmetric _ σ]

theorem isSymmetric_dualTransformedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    (dualTransformedHL R n μ t).IsSymmetric := fun σ ↦ by
  simp only [dualTransformedHL_def, map_sum, map_smul, schurPoly_isSymmetric _ σ]

theorem isHomogeneous_transformedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    (transformedHL R n μ t).IsHomogeneous μ.card := IsHomogeneous.sum _ _ _ fun lam _ ↦ by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact IsHomogeneous.C_mul (isHomogeneous_schurPoly lam) _

theorem isHomogeneous_dualTransformedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram)
    (t : R) : (dualTransformedHL R n μ t).IsHomogeneous μ.card :=
  IsHomogeneous.sum _ _ _ fun lam _ ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact IsHomogeneous.C_mul (isHomogeneous_schurPoly lam.conjugate) _

private theorem eval₂_kostkaFoulkes_zero (R : Type*) [CommRing R] {d : ℕ} (lam μ : d.Partition) :
    Polynomial.eval₂ (Int.castRingHom R) (0 : R) (kostkaFoulkes lam μ) =
      if lam = μ then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (eval_zero_kostkaFoulkes lam μ)
  rw [Polynomial.eval, Polynomial.hom_eval₂, show (Int.castRingHom R).comp (RingHom.id ℤ) =
    Int.castRingHom R from Subsingleton.elim _ _, map_zero] at h; simpa [apply_ite] using h

/-- **Specialization of `transformedHL` at `t = 0`**: `H_μ(X_n; 0) = s_μ(X_n)`. -/
@[simp] theorem transformedHL_eval_zero_eq_schur (R : Type*) [CommRing R] (n : ℕ)
    (μ : YoungDiagram) : transformedHL R n μ 0 = diagramSchurPoly n R μ := by
  rw [transformedHL_def]; simp_rw [eval₂_kostkaFoulkes_zero, ite_smul, one_smul, zero_smul,
    sum_ite_eq', mem_univ, ite_true, schurPoly_fin_eq_diagramSchurPoly, ofPartition_shapePartition]

/-- **Specialization of `dualTransformedHL` at `t = 0`**: `ω H_μ(X_n; 0) = s_{μ'}(X_n)`. -/
@[simp] theorem dualTransformedHL_eval_zero_eq_schur_transpose (R : Type*) [CommRing R] (n : ℕ)
    (μ : YoungDiagram) : dualTransformedHL R n μ 0 = diagramSchurPoly n R μ.transpose := by
  rw [dualTransformedHL_def]; simp_rw [eval₂_kostkaFoulkes_zero, ite_smul, one_smul, zero_smul,
    sum_ite_eq', mem_univ, ite_true, schurPoly_fin_eq_diagramSchurPoly,
    YoungDiagram.ofPartition_conjugate, ofPartition_shapePartition]

/-- Partition-indexed expansion of `dualTransformedHL R m (ofPartition μ) t`. -/
theorem dualTransformedHL_ofPartition (R : Type*) [CommRing R] {d : ℕ} (m : ℕ) (μ : d.Partition)
    (t : R) : dualTransformedHL R m (ofPartition μ) t = ∑ lam : d.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) •
        schurPoly (Fin m) R lam.conjugate := by
  suffices ∀ (D : YoungDiagram) (_ : D.card = d) (ξ : d.Partition), ofPartition ξ = D →
      dualTransformedHL R m D t = ∑ lam : d.Partition, Polynomial.eval₂ (Int.castRingHom R) t
        (kostkaFoulkes lam ξ) • schurPoly (Fin m) R lam.conjugate from
    this (ofPartition μ) (card_ofPartition μ) μ rfl
  rintro D rfl ξ hξ; rw [dualTransformedHL_def,
    YoungDiagram.ofPartition_injective ((ofPartition_shapePartition D).trans hξ.symm)]

/-- **Hall–Littlewood Dual Cauchy Identity**: for any commutative `R`-algebra `S`, families
`u : Fin m → S` and `v : Fin n → S`, degree `d : ℕ`, and parameter `t : R`,
`∑_{μ ⊢ d} (ω H_μ)(u; t) · P_μ(v; t) = e_d(u_i v_j)`. -/
theorem sum_aeval_dualTransformedHL_mul_hallLittlewoodP {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {m n d : ℕ} (u : Fin m → S) (v : Fin n → S) (t : R) :
    ∑ μ : d.Partition, aeval u (dualTransformedHL R m (ofPartition μ) t) *
        aeval v (hallLittlewoodP R n (ofPartition μ) t) =
      aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (esymm (Fin m × Fin n) R d) := by
  simp_rw [dualTransformedHL_ofPartition, map_sum, map_smul, sum_mul]; rw [sum_comm]
  have hinner (lam : d.Partition) : ∑ μ : d.Partition,
      (Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) •
        aeval u (schurPoly (Fin m) R lam.conjugate)) *
        aeval v (hallLittlewoodP R n (ofPartition μ) t) =
      aeval u (schurPoly (Fin m) R lam.conjugate) * aeval v (schurPoly (Fin n) R lam) := by
    rw [schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP R n lam t, map_sum, mul_sum]
    exact sum_congr rfl fun μ _ ↦ by rw [map_smul, Algebra.smul_def, Algebra.smul_def]; ring
  simp_rw [hinner, mul_comm (aeval u _)]
  refine (sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (n := d) v u).trans ?_
  have hren : rename (Equiv.prodComm (Fin n) (Fin m)) (esymm (Fin n × Fin m) R d) =
      esymm (Fin m × Fin n) R d := by
    rw [esymm, esymm, map_sum]
    exact sum_bij (fun s _ ↦ s.map (Equiv.prodComm (Fin n) (Fin m)).toEmbedding)
      (fun _ hs ↦ mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_map, (mem_powersetCard.mp hs).2]⟩) (fun _ _ _ _ h ↦ map_injective _ h)
      (fun t ht ↦ ⟨t.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding,
        mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp ht).2]⟩,
        by ext ⟨a, b⟩; simp⟩)
      (fun _ _ ↦ by rw [map_prod, prod_map]; exact prod_congr rfl fun _ _ ↦ rename_X _ _)
  rw [← hren, aeval_rename]
  exact congrArg (fun f ↦ aeval f _) (funext fun ⟨j, i⟩ ↦ mul_comm (v j) (u i))

end KostkaFoulkes

/-! ### Pieri foundations: coefficients, single columns, and interval symmetrizers -/

section PieriFoundations

/-- Macdonald's vertical-strip Pieri coefficient
$\psi'_{\mu/\nu}(t) = \prod_{c \ge 0} \binom{\mu'_c - \mu'_{c+1}}{\mu'_c - \nu'_c}_t$. -/
def hlPieriCoeff {R : Type*} [CommRing R] (μ ν : YoungDiagram) (t : R) : R :=
  ∏ c ∈ range (μ.rowLen 0),
    QAnalogue.qBinom t (μ.colLen c - μ.colLen (c + 1)) (μ.colLen c - ν.colLen c)

theorem hlPieriCoeff_def {R : Type*} [CommRing R] (μ ν : YoungDiagram) (t : R) :
    hlPieriCoeff μ ν t = ∏ c ∈ range (μ.rowLen 0),
      QAnalogue.qBinom t (μ.colLen c - μ.colLen (c + 1)) (μ.colLen c - ν.colLen c) := (rfl)

@[simp] theorem map_hlPieriCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (μ ν : YoungDiagram) (t : R) : f (hlPieriCoeff μ ν t) = hlPieriCoeff μ ν (f t) := by
  simp only [hlPieriCoeff_def, map_prod, QAnalogue.map_qBinom]

theorem colLen_eq_zero_of_rowLen_le {μ : YoungDiagram} {c : ℕ} (hc : μ.rowLen 0 ≤ c) :
    μ.colLen c = 0 := by
  rw [← YoungDiagram.rowLen_transpose]
  exact YoungDiagram.rowLen_eq_zero_iff.mpr (by rwa [YoungDiagram.colLen_transpose])

theorem hlPieriCoeff_eq_prod_range {R : Type*} [CommRing R] {μ ν : YoungDiagram} (hνμ : ν ≤ μ)
    (t : R) {M : ℕ} (hM : μ.rowLen 0 ≤ M) : hlPieriCoeff μ ν t = ∏ c ∈ range M,
      QAnalogue.qBinom t (μ.colLen c - μ.colLen (c + 1)) (μ.colLen c - ν.colLen c) := by
  refine prod_subset (range_mono hM) fun c _ hc ↦ ?_
  have hc0 : μ.colLen c = 0 := colLen_eq_zero_of_rowLen_le (Nat.le_of_not_lt (by simpa using hc))
  have hν0 : ν.colLen c = 0 :=
    Nat.eq_zero_of_le_zero ((YoungDiagram.colLen_le_of_le hνμ c).trans hc0.le)
  rw [hc0, hν0, Nat.zero_sub, QAnalogue.qBinom_zero_right]

private theorem antitone_const_one (a : ℕ) : Antitone (fun _ : Fin a ↦ (1 : ℕ)) :=
  fun _ _ _ ↦ le_rfl

/-- The single-column Young diagram `(1^a)`. -/
def singleCol (a : ℕ) : YoungDiagram := ofRowLensFin (fun _ : Fin a ↦ 1) (antitone_const_one a)

theorem rowLen_singleCol (a i : ℕ) : (singleCol a).rowLen i = if i < a then 1 else 0 := by
  by_cases hi : i < a
  · rw [ite_eq_left hi]; exact rowLen_ofRowLensFin _ (antitone_const_one a) ⟨i, hi⟩
  · rw [ite_eq_right hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (antitone_const_one a) (not_lt.mp hi)

theorem card_singleCol (a : ℕ) : (singleCol a).card = a := by
  rw [singleCol, card_ofRowLensFin]; simp

theorem colLen_zero_singleCol (a : ℕ) : (singleCol a).colLen 0 = a := by
  refine le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ (antitone_const_one a)) ?_
  by_contra hlt
  have h0 := (YoungDiagram.rowLen_eq_zero_iff (μ := singleCol a)).mpr le_rfl
  rw [rowLen_singleCol, ite_eq_left (not_le.mp hlt)] at h0; exact one_ne_zero h0

private theorem eq_singleCol_of_rowLen_le_one {D : YoungDiagram} (h1 : ∀ i, D.rowLen i ≤ 1) :
    D = singleCol D.card := by
  have hcol : D.colLen 0 = D.card := by
    rw [D.card_eq_sum_range_rowLen le_rfl, show (∑ i ∈ range (D.colLen 0), D.rowLen i) =
      ∑ _ ∈ range (D.colLen 0), (1 : ℕ) from sum_congr rfl fun i hi ↦ by
        have := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (mem_range.mp hi)); have := h1 i; omega]; simp
  ext ⟨i, j⟩; change (i, j) ∈ D ↔ (i, j) ∈ singleCol D.card
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_singleCol, ← hcol]
  by_cases hi : i < D.colLen 0
  · have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have := h1 i; rw [ite_eq_left hi]; omega
  · rw [ite_eq_right hi, YoungDiagram.rowLen_eq_zero_iff.mpr (not_lt.mp hi)]

/-- **Single-column Hall–Littlewood polynomial**: $P_{(1^a)}(X_b; t) = e_a(X_b)$ for all $a, b$. -/
theorem hallLittlewoodP_singleCol (R : Type*) [CommRing R] (b a : ℕ) (t : R) :
    hallLittlewoodP R b (singleCol a) t = esymm (Fin b) R a := by
  classical
  have hcast (d : ℕ) (hd : (singleCol a).card = d) :
      ofPartition (cast (congrArg Nat.Partition hd) (shapePartition (singleCol a))) =
        singleCol a := by cases hd; exact ofPartition_shapePartition _
  let μ : a.Partition := cast (congrArg Nat.Partition (card_singleCol a))
    (shapePartition (singleCol a))
  have hμ_diag : ofPartition μ = singleCol a := hcast a (card_singleCol a)
  have hschur : diagramSchurPoly b R (singleCol a) = esymm (Fin b) R a := by
    have hp := esymm_mul_diagramSchurPoly (R := R) (N := b) ⊥ a
    rw [diagramSchurPoly_bot, mul_one] at hp
    have hbot : (⊥ : YoungDiagram).card + a = a := by simp [YoungDiagram.card]
    have h0 : (singleCol a).card = (⊥ : YoungDiagram).card + a := by rw [card_singleCol, hbot]
    let μ' : ((⊥ : YoungDiagram).card + a).Partition :=
      cast (congrArg Nat.Partition h0) (shapePartition (singleCol a))
    rw [hp, sum_eq_single μ']
    · rw [hcast _ h0]
    · intro ν hν hne
      have heq : ofPartition ν = singleCol a := (eq_singleCol_of_rowLen_le_one fun i ↦ by
        simpa using (mem_filter.mp hν).2.rowLen_le_succ i).trans
        (congrArg singleCol ((card_ofPartition ν).trans hbot))
      exact absurd (YoungDiagram.ofPartition_injective (heq.trans (hcast _ h0).symm)) hne
    · intro hnot; exfalso; apply hnot; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hcast _ h0, YoungDiagram.isVerticalStrip_iff]
      intro i; rw [rowLen_singleCol]; simp only [YoungDiagram.rowLen_bot, zero_add]
      split_ifs <;> omega
  by_cases hab : a ≤ b
  · rw [← hschur]
    let idxμ : {ξ : a.Partition // ξ.parts.card ≤ Fintype.card (Fin b)} :=
      ⟨μ, by rw [← YoungDiagram.colLen_zero_ofPartition, hμ_diag, colLen_zero_singleCol,
        Fintype.card_fin]; exact hab⟩
    have hrep := (schurPolyBasis (Fin b) R a).sum_repr
      ⟨hallLittlewoodP R b (ofPartition μ) t, hallLittlewoodP_mem_symmetricHomogeneousSubmodule μ t⟩
    rw [sum_eq_single idxμ] at hrep
    · rw [schurPolyBasis_repr_hallLittlewoodP_self idxμ t, one_smul] at hrep
      simpa only [idxμ, hμ_diag, coe_schurPolyBasis, schurPoly_fin_eq_diagramSchurPoly] using
        congrArg Subtype.val hrep.symm
    · intro ν _ hν
      have hnd : ¬ μ.Dominates ν.val := fun hdom ↦ hν (Subtype.ext (by
        have h1 : ∀ i, (ofPartition ν.val).rowLen i ≤ 1 := fun i ↦ by
          have hk := Nat.Partition.dominates_iff.mp hdom 1
          have htake (ξ : a.Partition) :
              (List.take 1 (ξ.parts.sort (· ≥ ·))).sum = (ofPartition ξ).rowLen 0 := by
            cases hL : ξ.parts.sort (· ≥ ·) with
            | nil =>
              have h0 : ξ.parts = 0 := Multiset.card_eq_zero.mp (by
                have hlen := congrArg List.length hL
                rwa [Multiset.length_sort, List.length_nil] at hlen)
              simp [YoungDiagram.rowLen_ofPartition, h0]
            | cons x xs => simp [YoungDiagram.rowLen_ofPartition, hL]
          rw [htake, htake, hμ_diag, rowLen_singleCol] at hk
          exact ((ofPartition ν.val).rowLen_anti 0 i (Nat.zero_le _)).trans
            (hk.trans (by split_ifs <;> omega))
        exact YoungDiagram.ofPartition_injective (by
          rw [eq_singleCol_of_rowLen_le_one h1, card_ofPartition, hμ_diag])))
      rw [schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates idxμ ν t hnd, zero_smul]
    · intro h; exact absurd (mem_univ _) h
  · rw [hallLittlewoodP_eq_zero_of_lt_colLen R (by rw [colLen_zero_singleCol]; omega), esymm,
      powersetCard_eq_empty.mpr (by simpa using not_le.mp hab), sum_empty]

/-- Half-open interval `[l, r)` inside `Fin n`. -/
@[expose] def intSet (n l r : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ l ≤ (i : ℕ) ∧ (i : ℕ) < r

/-- Explicit unfolding of `TauCeti.intSet`. -/
lemma intSet_def (n l r : ℕ) :
    intSet n l r = univ.filter fun i : Fin n ↦ l ≤ (i : ℕ) ∧ (i : ℕ) < r := rfl

/-- Membership characterization for `TauCeti.intSet`. -/
@[simp, grind =] lemma mem_intSet {n l r : ℕ} {i : Fin n} :
    i ∈ intSet n l r ↔ l ≤ (i : ℕ) ∧ (i : ℕ) < r := by
  simp [intSet]

theorem card_intSet {n l r : ℕ} (hlr : l ≤ r) (hrn : r ≤ n) : (intSet n l r).card = r - l :=
  (card_bij (s := intSet n l r) (t := range (r - l)) (fun (i : Fin n) _ ↦ (i : ℕ) - l)
    (fun _ hi ↦ mem_range.mpr (by have := (mem_filter.mp hi).2; omega))
    (fun _ hi₁ _ hi₂ h ↦ Fin.ext (by
      have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; omega))
    (fun j hj ↦ ⟨⟨l + j, by have := mem_range.mp hj; omega⟩,
      mem_filter.mpr ⟨mem_univ _, show l ≤ l + j ∧ l + j < r by have := mem_range.mp hj; omega⟩,
      Nat.add_sub_cancel_left l j⟩)).trans (card_range _)

theorem filter_rowLen_eq_intSet {n : ℕ} (D : YoungDiagram) (k : ℕ) :
    (univ.filter fun i : Fin n ↦ D.rowLen i = k) =
      intSet n (D.colLen k) (if k = 0 then n else D.colLen (k - 1)) := by
  ext i; simp only [mem_filter, mem_univ, true_and, intSet]
  cases k with
  | zero =>
    simp only [↓reduceIte, i.isLt, and_true]
    refine ⟨fun h ↦ ?_, fun h ↦ YoungDiagram.rowLen_eq_zero_iff.mpr h⟩
    by_contra hlt
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt))
    omega
  | succ c =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨fun h ↦ ⟨?_, YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))⟩, fun ⟨hge, hlt⟩ ↦ ?_⟩
    · by_contra hlt
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt))
      omega
    · have h1 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
      have h2 : ¬ (c + 1 < D.rowLen i) := fun hc ↦
        not_lt.mpr hge (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hc))
      omega

theorem hlPartMult_eq_sub_colLen {n : ℕ} {D : YoungDiagram} (hD : D.colLen 0 ≤ n) (k : ℕ) :
    hlPartMult n D k = (if k = 0 then n else D.colLen (k - 1)) - D.colLen k := by
  rw [hlPartMult_def, filter_rowLen_eq_intSet]
  refine card_intSet ?_ ?_
  · cases k with | zero => simpa using hD | succ c => exact D.colLen_anti c (c + 1) (Nat.le_succ c)
  · cases k with | zero => simp | succ c => exact (D.colLen_anti 0 c (Nat.zero_le c)).trans hD

private theorem skewSymmetrize_esymm_mul_hlKernel {R : Type*} [CommRing R] {b a : ℕ}
    (hab : a ≤ b) (t : R) : skewSymmetrize (esymm (Fin b) R a * hlKernel b t) =
      C (QAnalogue.qBinom t b a) *
        skewSymmetrize ((∏ i : Fin b, X i ^ (if (i : ℕ) < a then 1 else 0)) * hlKernel b t) := by
  have hlhs : skewSymmetrize (esymm (Fin b) R a * hlKernel b t) = esymm (Fin b) R a *
      (C (QAnalogue.qFactorial t b) * alternant (Fin b) R (fun j : Fin b ↦ b - 1 - (j : ℕ))) := by
    rw [skewSymmetrize_def]
    simp_rw [map_mul, esymm_isSymmetric (Fin b) R a _, ← mul_smul_comm, ← mul_sum]
    rw [← skewSymmetrize_def, skewSymmetrize_hlKernel]
  have hcol_mult : hlMultiplicity R b (singleCol a) t =
      QAnalogue.qFactorial t a * QAnalogue.qFactorial t (b - a) := by
    have h0 := colLen_zero_singleCol a
    have h1 : (singleCol a).colLen 1 = 0 :=
      colLen_eq_zero_of_rowLen_le (by rw [rowLen_singleCol]; split_ifs <;> omega)
    rw [hlMultiplicity_eq_prod_range (R := R) b (singleCol a) t (M := 2)
        (by rw [rowLen_singleCol]; split_ifs <;> omega), prod_range_succ, prod_range_one, mul_comm,
      hlPartMult_eq_sub_colLen (by rw [h0]; exact hab) 1,
      hlPartMult_eq_sub_colLen (by rw [h0]; exact hab) 0]; simp [h0, h1]
  have hrhs := hlMultiplicity_mul_alternant_mul_hallLittlewoodP (R := R) (n := b) (μ := singleCol a)
    (by rw [colLen_zero_singleCol]; exact hab) t
  rw [hallLittlewoodP_singleCol, hcol_mult, hlSymmetrizer_def,
    show (∏ i : Fin b, (X i : MvPolynomial (Fin b) R) ^ (singleCol a).rowLen i) =
      ∏ i : Fin b, X i ^ (if (i : ℕ) < a then 1 else 0) from
      prod_congr rfl fun i _ ↦ by rw [rowLen_singleCol]] at hrhs
  rw [hlhs, ← hrhs, ← QAnalogue.qBinom_mul_qFactorial t hab, map_mul]; ring

/-- Elementary symmetric polynomial restricted to a subset `S ⊆ Fin n`. -/
@[expose] noncomputable def setEsymm {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n)) (a : ℕ) :
    MvPolynomial (Fin n) R := ∑ T ∈ S.powersetCard a, ∏ i ∈ T, X i

/-- Explicit unfolding of `TauCeti.setEsymm`. -/
lemma setEsymm_def {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n)) (a : ℕ) :
    setEsymm (R := R) S a = ∑ T ∈ S.powersetCard a, ∏ i ∈ T, X i := rfl

/-- Product of `X i` over the initial subinterval `[l, l + a)` of `Fin n`. -/
@[expose] noncomputable def intTopProd {R : Type*} [CommRing R] (n l a : ℕ) :
    MvPolynomial (Fin n) R := ∏ i ∈ intSet n l (l + a), X i

/-- Explicit unfolding of `TauCeti.intTopProd`. -/
lemma intTopProd_def {R : Type*} [CommRing R] (n l a : ℕ) :
    intTopProd (R := R) n l a = ∏ i ∈ intSet n l (l + a), X i := rfl

/-- Subgroup of `Perm (Fin n)` fixing every element outside `S`. -/
@[expose] def fixOutside {n : ℕ} (S : Finset (Fin n)) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ i, i ∉ S → σ i = i}
  mul_mem' {σ τ} hσ hτ i hi := by simp [hτ i hi, hσ i hi]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ i hi := by simpa using congrArg (σ⁻¹ : Perm (Fin n)) (hσ i hi).symm

theorem mem_of_fixOutside {n : ℕ} {S : Finset (Fin n)} {u : fixOutside S} {i : Fin n}
    (hi : i ∈ S) : u.val i ∈ S := by
  by_contra hnot; exact hnot ((u.val.injective (u.property (u.val i) hnot)).symm ▸ hi)

/-- Single-interval Pieri replacement inside `skewSymmetrize`: for an interval `S = [l, r)` and
any `fixOutside S`-invariant polynomial `A`, replacing `setEsymm S a` by `intTopProd n l a` pulls
out the Gaussian $t$-binomial coefficient $\binom{r - l}{a}_t$. -/
theorem skewSymmetrize_intSet_esymm_replace {R : Type*} [CommRing R] {n l r a : ℕ}
    (hlr : l ≤ r) (hrn : r ≤ n) (ha : a ≤ r - l) (t : R) (A : MvPolynomial (Fin n) R)
    (hA : ∀ u : fixOutside (intSet n l r), rename u.val A = A) :
    skewSymmetrize (A * setEsymm (intSet n l r) a * hlKernel n t) =
      C (QAnalogue.qBinom t (r - l) a) * skewSymmetrize (A * intTopProd n l a * hlKernel n t) := by
  classical
  let S := intSet n l r; let _ : Fintype (Perm (Fin n) ⧸ fixOutside S) := Fintype.ofFinite _
  let _ : Fintype (fixOutside S) := Fintype.ofFinite _
  let ι : Fin (r - l) → Fin n := fun j ↦ ⟨l + j.val, by omega⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [ι] at this; omega)
  have hι_mem (j : Fin (r - l)) : ι j ∈ S := mem_filter.mpr ⟨mem_univ _, by dsimp [ι]; omega⟩
  let e : Fin (r - l) ≃ S :=
    ⟨fun j ↦ ⟨ι j, hι_mem j⟩,
      fun x ↦ ⟨x.val.val - l, by have := (mem_filter.mp x.property).2; omega⟩,
      fun j ↦ Fin.ext (Nat.add_sub_cancel_left l j.val),
      fun x ↦ Subtype.ext (Fin.ext (Nat.add_sub_of_le (mem_filter.mp x.property).2.1))⟩
  let lift : Perm (Fin (r - l)) ≃ fixOutside S :=
    ⟨fun g ↦ ⟨Perm.ofSubtype (e.permCongr g), fun _ hi ↦ Perm.ofSubtype_apply_of_not_mem _ hi⟩,
      fun u ↦ e.symm.permCongr ⟨fun x ↦ ⟨u.val x.val, mem_of_fixOutside x.property⟩,
        fun x ↦ ⟨u.val⁻¹ x.val, mem_of_fixOutside (u := u⁻¹) x.property⟩,
        fun x ↦ Subtype.ext (u.val.symm_apply_apply x.val),
        fun x ↦ Subtype.ext (u.val.apply_symm_apply x.val)⟩,
      fun g ↦ Perm.ext fun j ↦ by simp [permCongr_apply, Perm.ofSubtype_apply_of_mem],
      fun u ↦ Subtype.ext (Perm.ext fun i ↦ by
        by_cases hi : i ∈ S
        · rw [Perm.ofSubtype_apply_of_mem _ hi]; simp [permCongr_apply]
        · rw [Perm.ofSubtype_apply_of_not_mem _ hi, u.property i hi])⟩
  have hren_lift (g : Perm (Fin (r - l))) (p : MvPolynomial (Fin (r - l)) R) :
      rename (lift g).val (rename ι p) = rename ι (rename g p) := by
    rw [rename_rename, rename_rename]; refine congrArg (fun f ↦ rename f p) (funext fun j ↦ ?_)
    change (lift g).val (e j).val = (e (g j)).val
    simp [lift, Perm.ofSubtype_apply_of_mem _ (e j).property, permCongr_apply]
  let pairs : Finset (Σ _ : Fin n, Fin n) := (univ : Finset (Fin n)).sigma Ioi
  let P_in := ∏ p ∈ pairs.filter (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S), (X p.1 - C t * X p.2)
  let P_out := ∏ p ∈ pairs.filter (fun p ↦ ¬(p.1 ∈ S ∧ p.2 ∈ S)), (X p.1 - C t * X p.2)
  have hker : hlKernel n t = P_out * P_in := by
    rw [hlKernel_def, prod_sigma']
    exact (prod_filter_mul_prod_filter_not pairs (fun p ↦ ¬(p.1 ∈ S ∧ p.2 ∈ S)) _).symm.trans
      (by simp [P_out, P_in])
  have hP_in : P_in = rename ι (hlKernel (r - l) t) := by
    rw [hlKernel_def, prod_sigma', map_prod]
    exact (prod_bij (fun p _ ↦ ⟨ι p.1, ι p.2⟩)
      (fun p hp ↦ mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr (Fin.lt_def.mpr (by
        have := Fin.lt_def.mp (mem_Ioi.mp (mem_sigma.mp hp).2); dsimp [ι]; omega))⟩,
        hι_mem p.1, hι_mem p.2⟩)
      (fun p₁ _ p₂ _ h ↦ by
        cases p₁; cases p₂; simp only [Sigma.mk.injEq] at h
        exact Sigma.ext (hι_inj h.1) (heq_of_eq (hι_inj (eq_of_heq h.2))))
      (fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hq', h1, h2⟩
        exact ⟨⟨e.symm ⟨q.1, h1⟩, e.symm ⟨q.2, h2⟩⟩, mem_sigma.mpr ⟨mem_univ _,
          mem_Ioi.mpr (Fin.lt_def.mpr (by
            have := Fin.lt_def.mp (mem_Ioi.mp (mem_sigma.mp hq').2)
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; dsimp [e]; omega))⟩,
          Sigma.ext (congrArg Subtype.val (e.apply_symm_apply ⟨q.1, h1⟩))
            (heq_of_eq (congrArg Subtype.val (e.apply_symm_apply ⟨q.2, h2⟩)))⟩)
      fun _ _ ↦ by simp).symm
  have hP_out (u : fixOutside S) : rename u.val P_out = P_out := by
    have hpres (v : fixOutside S) {i j : Fin n} (hij : i < j) (hnot : ¬(i ∈ S ∧ j ∈ S)) :
        v.val i < v.val j ∧ ¬(v.val i ∈ S ∧ v.val j ∈ S) := by
      have hconv {x z y : Fin n} (hx : x ∈ S) (hz : z ∈ S) (h1 : x ≤ y) (h2 : y ≤ z) : y ∈ S :=
        mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hx).2; have := (mem_filter.mp hz).2
          have := Fin.le_def.mp h1; have := Fin.le_def.mp h2; omega⟩
      by_cases hi : i ∈ S
      · have hj : j ∉ S := fun hc ↦ hnot ⟨hi, hc⟩
        refine ⟨lt_of_not_ge fun hge ↦ hj (hconv hi (mem_of_fixOutside hi) hij.le
          (v.property j hj ▸ hge)), fun h ↦ hj (v.property j hj ▸ h.2)⟩
      · by_cases hj : j ∈ S
        · refine ⟨lt_of_not_ge fun hge ↦ hi (hconv (mem_of_fixOutside hj) hj
            (v.property i hi ▸ hge) hij.le), fun h ↦ hi (v.property i hi ▸ h.1)⟩
        · rw [v.property i hi, v.property j hj]; exact ⟨hij, hnot⟩
    rw [map_prod]
    refine prod_bij (fun (p : Σ _ : Fin n, Fin n) _ ↦ ⟨u.val p.1, u.val p.2⟩)
      (fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hp', hnot⟩
        have h := hpres u (mem_Ioi.mp (mem_sigma.mp hp').2) hnot
        exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr h.1⟩, h.2⟩)
      (fun p₁ _ p₂ _ h ↦ by
        cases p₁; cases p₂; simp only [Sigma.mk.injEq] at h
        exact Sigma.ext (u.val.injective h.1) (heq_of_eq (u.val.injective (eq_of_heq h.2))))
      (fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hq', hnot⟩
        have h := hpres u⁻¹ (mem_Ioi.mp (mem_sigma.mp hq').2) hnot
        exact ⟨⟨u.val⁻¹ q.1, u.val⁻¹ q.2⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr
            h.1⟩,
          h.2⟩, by simp⟩) (fun _ _ ↦ by simp)
  have hes : setEsymm S a = rename ι (esymm (Fin (r - l)) R a) := by
    rw [setEsymm, esymm, map_sum]
    refine (sum_bij (fun T _ ↦ T.image ι) (fun T hT ↦ mem_powersetCard.mpr
      ⟨fun x hx ↦ by rcases mem_image.mp hx with ⟨j, _, rfl⟩; exact hι_mem j,
        (card_image_of_injective T hι_inj).trans (mem_powersetCard.mp hT).2⟩)
      (fun _ _ _ _ h ↦ image_injective hι_inj h) (fun U hU ↦ ?_)
      fun T _ ↦ by rw [map_prod, prod_image (fun _ _ _ _ h ↦ hι_inj h)]; simp).symm
    let T : Finset (Fin (r - l)) := univ.filter fun j ↦ ι j ∈ U
    have him : T.image ι = U := by
      ext x; simp only [T, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hx ↦ ?_⟩
      have hxe : ι (e.symm ⟨x, (mem_powersetCard.mp hU).1 hx⟩) = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, (mem_powersetCard.mp hU).1 hx⟩)
      exact ⟨e.symm ⟨x, (mem_powersetCard.mp hU).1 hx⟩, hxe.symm ▸ hx, hxe⟩
    exact ⟨T, mem_powersetCard.mpr ⟨subset_univ _, by
      rw [← card_image_of_injective T hι_inj, him, (mem_powersetCard.mp hU).2]⟩, him⟩
  have htop : intTopProd n l a = rename ι (∏ j : Fin (r - l),
      (X j : MvPolynomial (Fin (r - l)) R) ^ (if (j : ℕ) < a then 1 else 0)) := by
    have h1 : ∏ j ∈ univ.filter (fun j : Fin (r - l) ↦ ¬(j : ℕ) < a),
        rename ι ((X j : MvPolynomial (Fin (r - l)) R) ^ (if (j : ℕ) < a then 1 else 0)) = 1 :=
      prod_eq_one fun j hj ↦ by rw [ite_eq_right (mem_filter.mp hj).2, pow_zero, map_one]
    rw [intTopProd, map_prod,
      ← prod_filter_mul_prod_filter_not univ (fun j : Fin (r - l) ↦ (j : ℕ) < a), h1, mul_one]
    exact (prod_bij (fun j _ ↦ ι j)
      (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, by dsimp [ι]; have := (mem_filter.mp hj).2; omega⟩)
      (fun _ _ _ _ h ↦ hι_inj h)
      (fun i hi ↦ ⟨⟨i.val - l, by have := (mem_filter.mp hi).2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, show i.val - l < a by have := (mem_filter.mp hi).2; omega⟩,
        Fin.ext (Nat.add_sub_of_le (mem_filter.mp hi).2.1)⟩)
      fun j hj ↦ by rw [ite_eq_left (mem_filter.mp hj).2, pow_one, rename_X]).symm
  have hinner : ∑ u : fixOutside S, Perm.sign u.val • rename u.val (setEsymm S a * P_in) =
      C (QAnalogue.qBinom t (r - l) a) *
        ∑ u : fixOutside S, Perm.sign u.val • rename u.val (intTopProd n l a * P_in) := by
    rw [← Equiv.sum_comp lift, ← Equiv.sum_comp lift]
    have hsum (p : MvPolynomial (Fin (r - l)) R) :
        ∑ g : Perm (Fin (r - l)), Perm.sign (lift g).val • rename (lift g).val (rename ι p) =
          rename ι (skewSymmetrize p) := by
      rw [skewSymmetrize_def, map_sum]; refine sum_congr rfl fun g _ ↦ ?_
      rw [show Perm.sign (lift g).val = Perm.sign g from by
          change Perm.sign (Perm.ofSubtype (e.permCongr g)) = Perm.sign g
          rw [Perm.sign_ofSubtype, Perm.sign_permCongr],
        hren_lift, Units.smul_def, Units.smul_def, map_zsmul]
    simp_rw [hes, htop, hP_in, ← map_mul, hsum, skewSymmetrize_esymm_mul_hlKernel ha t,
      map_mul, rename_C]
  rw [skewSymmetrize_eq_sum_quotient (fixOutside S),
    skewSymmetrize_eq_sum_quotient (fixOutside S), mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  have hfac (F : MvPolynomial (Fin n) R) :
      ∑ u : fixOutside S, Perm.sign u.val • rename u.val (A * F * hlKernel n t) =
        (A * P_out) * ∑ u : fixOutside S, Perm.sign u.val • rename u.val (F * P_in) := by
    rw [mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
    rw [hker, show A * F * (P_out * P_in) = (A * P_out) * (F * P_in) by ring, map_mul, map_mul,
      hA u, hP_out u, mul_smul_comm]
  rw [hfac, hfac, hinner, ← mul_assoc, mul_comm (A * P_out), mul_assoc, map_mul, rename_C,
    mul_smul_comm]
end PieriFoundations

end TauCeti
