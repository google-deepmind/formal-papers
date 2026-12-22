/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.FieldTheory.Galois.MooreMatrix
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Kernel Bounds and Relative Norm Criteria for $\sigma$-Linearized Maps

Given a field extension $E / F$ and an $F$-algebra automorphism $\sigma : E \simeq_F E$, a
$\sigma$-linearized combination of order $k$ with coefficients $a_0, \dots, a_k \in E$ is the
$F$-linear endomorphism
$$f(x) = \sum_{i = 0}^{k} a_i \, \sigma^i(x).$$
Building on `PaperLib.FieldTheory.Galois.MooreMatrix`, this module establishes the Gow--Quinlan
(2009) kernel dimension bound and the Csajbók--Marino--Polverino--Zullo (2019, Corollary 3.1)
relative norm criterion together with their finite-field Frobenius-power specializations, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **$\sigma$-linearized endomorphisms (`AlgEquiv.sigmaCombLinearMap`)**: bundling
   $x \mapsto \sum_{i = 0}^{k} a_i \, \sigma^i(x)$ as an $F$-linear map $E \to_F E$ with
   definitional unfolding and `@[simp, grind =]` evaluation lemmas.
2. **Gow--Quinlan kernel bound (`AlgEquiv.finrank_ker_sigmaCombLinearMap_le`)**: whenever
   $[E : F] < \infty$, $\mathrm{ord}(\sigma) = [E : F]$, and $a_k \ne 0$, one has
   $\dim_F(\ker f) \le k$ (proved via the Galois Moore matrix rank identity).
3. **Csajbók--Marino--Polverino--Zullo norm criterion
   (`AlgEquiv.norm_eq_of_finrank_ker_sigmaCombLinearMap_eq`,
   `AlgEquiv.norm_eq_neg_one_pow_of_finrank_ker_sigmaCombLinearMap_eq`)**: whenever
   $\mathrm{ord}(\sigma) = [E : F]$, $a_k \ne 0$, and $\dim_F(\ker f) = k$, companion-matrix
   factorization of the truncated Moore matrix yields
   $\mathrm{N}_{E / F}(a_0) = (-1)^{[E : F] k}\,\mathrm{N}_{E / F}(a_k)$, and in particular
   $\mathrm{N}_{E / F}(a_0) = (-1)^{[E : F](k + 1)}$ when $a_k = -1$.
4. **Finite-field Frobenius-power specializations (`FiniteField.frobeniusPowComb`)**:
   specializing to $\sigma(x) = x^{|F|^s}$ with $\gcd(s, [E : F]) = 1$ gives
   `FiniteField.finrank_ker_frobeniusPowComb_le`,
   `FiniteField.norm_eq_of_finrank_ker_frobeniusPowComb_eq`, and
   `FiniteField.norm_eq_neg_one_pow_of_finrank_ker_frobeniusPowComb_eq`, together with positive and
   sharpness examples over $\mathbb{F}_3$ inside `GaloisField 3 2` and `GaloisField 3 3`.

## Main definitions

* `AlgEquiv.sigmaCombLinearMap`: the $F$-linear endomorphism
  $x \mapsto \sum_{i = 0}^{k} a_i \, \sigma^i(x)$ associated to $\sigma : E \simeq_F E$.
* `FiniteField.frobeniusPowComb`: the $F$-linear endomorphism
  $x \mapsto \sum_{i = 0}^{k} a_i \, x^{|F|^{s i}}$ over a finite field $F$.

## Main results

* `AlgEquiv.sigmaCombLinearMap_def`, `AlgEquiv.sigmaCombLinearMap_apply`: unfolding and evaluation
  formulas for `AlgEquiv.sigmaCombLinearMap`.
* `AlgEquiv.finrank_ker_sigmaCombLinearMap_le`: Gow--Quinlan kernel dimension bound for cyclic
  Galois $\sigma$-linearized endomorphisms.
* `AlgEquiv.norm_eq_of_finrank_ker_sigmaCombLinearMap_eq`,
  `AlgEquiv.norm_eq_neg_one_pow_of_finrank_ker_sigmaCombLinearMap_eq`:
  Csajbók--Marino--Polverino--Zullo relative norm criterion for maximal-kernel $\sigma$-linearized
  maps.
* `FiniteField.frobeniusPowComb_def`, `FiniteField.frobeniusPowComb_apply`,
  `FiniteField.frobeniusPowComb_eq_sigmaCombLinearMap`: evaluation formulas and identification with
  `AlgEquiv.sigmaCombLinearMap` for the $s$-th iterate of relative $|F|$-Frobenius.
* `FiniteField.finrank_ker_frobeniusPowComb_le`,
  `FiniteField.norm_eq_of_finrank_ker_frobeniusPowComb_eq`,
  `FiniteField.norm_eq_neg_one_pow_of_finrank_ker_frobeniusPowComb_eq`: finite-field Frobenius-power
  kernel bound and relative norm criterion.
* `FiniteField.finrank_ker_frobeniusPowComb_witness_three_two`,
  `FiniteField.finrank_ker_frobeniusPowComb_lt_witness_three_three`,
  `FiniteField.finrank_ker_frobeniusPowComb_not_le_of_leading_zero`: positive, contrapositive, and
  leading-coefficient sharpness witnesses over $\mathbb{F}_3$.

## References

* R. Gow and R. Quinlan, "Galois theory and linear algebra", *Linear Algebra Appl.* **430**
  (2009), no. 7, 1778–1789, `doi:10.1016/j.laa.2008.06.030`.
* B. Csajbók, G. Marino, O. Polverino, and F. Zullo, "A characterization of linearized polynomials
  with maximum kernel", *Finite Fields Appl.* **56** (2019), 109–130,
  `doi:10.1016/j.ffa.2018.11.009`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, Cambridge, 1997,
  `doi:10.1017/cbo9780511525926`.
* S. Lang, *Algebra*, rev. 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York,
  2002, ISBN 978-0-387-95385-4, `doi:10.1007/978-1-4613-0041-0`.
* Geertrui Van de Voorde, Ferdinando Zullo, *On the weight distribution of linear sets with
  complementary weights and related constructions*, arXiv:2511.20057 (2025) (source licensed
  under CC BY 4.0).

## Tags

finite field, linearized polynomial, Moore matrix, Gow-Quinlan bound, relative norm
-/

public section

namespace AlgEquiv

/-! ### 1. $\sigma$-Linearized Combinations -/

section SigmaComb

variable {F E : Type*} [CommSemiring F] [CommRing E] [Algebra F E]

/-- Given an $F$-algebra automorphism $\sigma : E \simeq_F E$ and a coefficient tuple
$a : \mathrm{Fin}\,(k + 1) \to E$, `AlgEquiv.sigmaCombLinearMap σ a` is the $F$-linear
endomorphism $E \to_F E$ sending $x \mapsto \sum_{i = 0}^{k} a_i \, \sigma^i(x)$. -/
def sigmaCombLinearMap (σ : E ≃ₐ[F] E) {k : ℕ} (a : Fin (k + 1) → E) : E →ₗ[F] E where
  toFun x := ∑ i : Fin (k + 1), a i * (σ ^ (i : ℕ)) x
  map_add' x y := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Explicit unfolding of `AlgEquiv.sigmaCombLinearMap`. -/
theorem sigmaCombLinearMap_def (σ : E ≃ₐ[F] E) {k : ℕ} (a : Fin (k + 1) → E) (x : E) :
    sigmaCombLinearMap σ a x = ∑ i : Fin (k + 1), a i * (σ ^ (i : ℕ)) x := by
  rfl

/-- Evaluation formula for `AlgEquiv.sigmaCombLinearMap`. -/
@[simp, grind =]
theorem sigmaCombLinearMap_apply (σ : E ≃ₐ[F] E) {k : ℕ} (a : Fin (k + 1) → E) (x : E) :
    sigmaCombLinearMap σ a x = ∑ i : Fin (k + 1), a i * (σ ^ (i : ℕ)) x := by
  rfl

end SigmaComb

/-! ### 2. Gow--Quinlan Bound and Csajbók--Marino--Polverino--Zullo Norm Criterion -/

section KernelAndNorm

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

private lemma isGalois_of_orderOf_eq_finrank {σ : E ≃ₐ[F] E}
    (hσ : orderOf σ = Module.finrank F E) : IsGalois F E := by
  have hmul := IntermediateField.finrank_fixedField_zpowers_mul_orderOf σ
  rw [hσ] at hmul
  have hfixed_bot : IntermediateField.fixedField (Subgroup.zpowers σ) = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp
      (Nat.eq_of_mul_eq_mul_right Module.finrank_pos (hmul.trans (one_mul _).symm))
  have hfin_zp : Finite (Subgroup.zpowers σ) :=
    finite_zpowers.mpr (orderOf_pos_iff.mp (hσ.symm ▸ Module.finrank_pos))
  have hgal := IntermediateField.isGalois_fixedField (Subgroup.zpowers σ)
  rw [hfixed_bot] at hgal
  exact isGalois_iff_isGalois_bot.mp hgal

private noncomputable def finEquivGalOfOrderOf {σ : E ≃ₐ[F] E}
    (hσ : orderOf σ = Module.finrank F E) : Fin (Module.finrank F E) ≃ (E ≃ₐ[F] E) := by
  classical
  have hgal : IsGalois F E := isGalois_of_orderOf_eq_finrank hσ
  have hinj : Function.Injective (fun r : Fin (Module.finrank F E) ↦ σ ^ (r : ℕ)) :=
    fun r₁ r₂ hr ↦ Fin.ext <| pow_injOn_Iio_orderOf
      (Set.mem_Iio.mpr (hσ.symm ▸ r₁.isLt)) (Set.mem_Iio.mpr (hσ.symm ▸ r₂.isLt)) hr
  let _ : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite (E ≃ₐ[F] E)
  have hcard : Fintype.card (Fin (Module.finrank F E)) = Fintype.card (E ≃ₐ[F] E) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  exact Equiv.ofBijective (fun r ↦ σ ^ (r : ℕ))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

private lemma finEquivGalOfOrderOf_apply {σ : E ≃ₐ[F] E}
    (hσ : orderOf σ = Module.finrank F E) (r : Fin (Module.finrank F E)) :
    finEquivGalOfOrderOf hσ r = σ ^ (r : ℕ) :=
  rfl

omit [FiniteDimensional F E] in
private lemma span_range_coe_basis {ι : Type*} {W : Submodule F E}
    (b : Module.Basis ι F W) :
    Submodule.span F (Set.range (fun j ↦ (b j : E))) = W := by
  change Submodule.span F (Set.range (W.subtype ∘ b)) = W
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private noncomputable def truncatedMooreMatrix (σ : E ≃ₐ[F] E) {ι : Type*} (k : ℕ)
    (w : ι → E) : Matrix (Fin k) ι E :=
  Matrix.of fun r j ↦ (σ ^ (r : ℕ)) (w j)

omit [FiniteDimensional F E] in
private lemma truncatedMooreMatrix_row_mem_span (σ : E ≃ₐ[F] E) {k : ℕ} {a : Fin (k + 1) → E}
    (ha : a (Fin.last k) ≠ 0) {ι : Type*} (w : ι → E)
    (hw : ∀ j : ι, sigmaCombLinearMap σ a (w j) = 0) (r : ℕ) :
    (fun j : ι ↦ (σ ^ r) (w j)) ∈
      Submodule.span E (Set.range (truncatedMooreMatrix σ k w).row) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hr : r < k
    · refine Submodule.subset_span ⟨⟨r, hr⟩, ?_⟩
      ext j
      simp [truncatedMooreMatrix]
    · have hk : k ≤ r := Nat.le_of_not_lt hr
      let r' : ℕ := r - k
      have hr'k : r' + k = r := Nat.sub_add_cancel hk
      let c : E := (σ ^ r') (a (Fin.last k))
      have hc0 : c ≠ 0 := (map_ne_zero_iff (σ ^ r') (σ ^ r').injective).mpr ha
      have hvec : (fun j : ι ↦ (σ ^ r) (w j)) =
          ∑ i : Fin k, (-((σ ^ r') (a i.castSucc)) / c) •
            (fun j : ι ↦ (σ ^ (r' + (i : ℕ))) (w j)) := by
        ext j
        have hwj := congrArg (σ ^ r') (hw j)
        rw [sigmaCombLinearMap_apply, map_sum, Fin.sum_univ_castSucc, map_zero] at hwj
        have hterm : (σ ^ r') (a (Fin.last k) * (σ ^ k) (w j)) = c * (σ ^ r) (w j) := by
          rw [map_mul, ← AlgEquiv.mul_apply, ← pow_add, hr'k]
        have hfin : (∑ i : Fin k, (σ ^ r') (a i.castSucc * (σ ^ (i : ℕ)) (w j))) =
            ∑ i : Fin k, (σ ^ r') (a i.castSucc) * (σ ^ (r' + (i : ℕ))) (w j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, ← AlgEquiv.mul_apply, ← pow_add]
        have hsum_step : c * (σ ^ r) (w j) +
            ∑ i : Fin k, (σ ^ r') (a i.castSucc) * (σ ^ (r' + (i : ℕ))) (w j) = 0 := by
          rw [← hterm, ← hfin, add_comm]
          exact hwj
        have hmul : c * (σ ^ r) (w j) =
            ∑ i : Fin k, -((σ ^ r') (a i.castSucc)) * (σ ^ (r' + (i : ℕ))) (w j) := by
          rw [eq_neg_of_add_eq_zero_left hsum_step, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        calc (σ ^ r) (w j)
            = c⁻¹ * (c * (σ ^ r) (w j)) := (inv_mul_cancel_left₀ hc0 _).symm
          _ = ∑ i : Fin k, (-((σ ^ r') (a i.castSucc)) / c) * (σ ^ (r' + (i : ℕ))) (w j) := by
              rw [hmul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
          _ = (∑ i : Fin k, (-((σ ^ r') (a i.castSucc)) / c) •
                (fun j : ι ↦ (σ ^ (r' + (i : ℕ))) (w j))) j := by
              simp [Finset.sum_apply, smul_eq_mul]
      rw [hvec]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ih (r' + i) (by omega))

private lemma finrank_span_le_rank_truncatedMooreMatrix {σ : E ≃ₐ[F] E}
    (hσ : orderOf σ = Module.finrank F E) {k : ℕ} {a : Fin (k + 1) → E}
    (ha : a (Fin.last k) ≠ 0) {ι : Type*} [Finite ι] (w : ι → E)
    (hw : ∀ j : ι, sigmaCombLinearMap σ a (w j) = 0) :
    Module.finrank F (Submodule.span F (Set.range w)) ≤ (truncatedMooreMatrix σ k w).rank := by
  let _ := Fintype.ofFinite ι
  have hgal : IsGalois F E := isGalois_of_orderOf_eq_finrank hσ
  have hmoore : (Matrix.mooreMatrix (AlgEquiv.galRingEndHom F E) w).rank =
      Module.finrank F (Submodule.span F (Set.range w)) :=
    Matrix.rank_mooreMatrix_galRingEndHom_eq_finrank_span F E w
  let e := finEquivGalOfOrderOf hσ
  let Mfull : Matrix (Fin (Module.finrank F E)) ι E :=
    (Matrix.mooreMatrix (AlgEquiv.galRingEndHom F E) w).submatrix e id
  have hMfull_rank : Mfull.rank = Module.finrank F (Submodule.span F (Set.range w)) := by
    rw [← hmoore]
    exact Matrix.rank_submatrix _ e (Equiv.refl ι)
  have hMfull_le : Mfull.rank ≤ (truncatedMooreMatrix σ k w).rank := by
    rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨r, rfl⟩
    have hrow : Mfull.row r = fun j : ι ↦ (σ ^ (r : ℕ)) (w j) := by
      ext j
      change (e r) (w j) = (σ ^ (r : ℕ)) (w j)
      rw [finEquivGalOfOrderOf_apply]
    rw [hrow]
    exact truncatedMooreMatrix_row_mem_span σ ha w hw r
  exact hMfull_rank ▸ hMfull_le

/-- **Gow--Quinlan kernel dimension bound**: if $E / F$ is a finite field extension,
$\sigma \in \mathrm{Aut}_F(E)$ has order $[E : F]$, and $a_k \ne 0$, then the $F$-linear kernel of
$x \mapsto \sum_{i = 0}^{k} a_i \, \sigma^i(x)$ has $F$-dimension at most $k$. -/
theorem finrank_ker_sigmaCombLinearMap_le {σ : E ≃ₐ[F] E}
    (hσ : orderOf σ = Module.finrank F E) {k : ℕ} {a : Fin (k + 1) → E}
    (ha : a (Fin.last k) ≠ 0) :
    Module.finrank F (LinearMap.ker (sigmaCombLinearMap σ a)) ≤ k := by
  let W : Submodule F E := LinearMap.ker (sigmaCombLinearMap σ a)
  let b : Module.Basis (Fin (Module.finrank F W)) F W := Module.finBasis F W
  let w : Fin (Module.finrank F W) → E := fun j ↦ (b j : E)
  have hw : ∀ j, sigmaCombLinearMap σ a (w j) = 0 := fun j ↦ LinearMap.mem_ker.mp (b j).property
  have hle := finrank_span_le_rank_truncatedMooreMatrix hσ ha w hw
  rw [span_range_coe_basis b] at hle
  exact hle.trans (Matrix.rank_le_height _)

private def companionRowMatrix {m : ℕ} (c : Fin (m + 1) → E) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  Matrix.of (Fin.lastCases c (fun i ↦ Pi.single i.succ 1))

private lemma det_companionRowMatrix {m : ℕ} (c : Fin (m + 1) → E) :
    (companionRowMatrix c).det = (-1 : E) ^ m * c 0 := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last m)]
  · have hlast : companionRowMatrix c (Fin.last m) 0 = c 0 := by
      simp [companionRowMatrix]
    have hsub : (companionRowMatrix c).submatrix (Fin.last m).succAbove Fin.succ =
        (1 : Matrix (Fin m) (Fin m) E) := by
      ext i j
      simp [companionRowMatrix, Fin.succAbove_last, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hlast, hsub, Matrix.det_one, mul_one, Fin.val_last]
  · intro i _ hi
    rcases Fin.exists_castSucc_eq.mpr hi with ⟨i₀, rfl⟩
    have hzero : companionRowMatrix c i₀.castSucc 0 = 0 := by
      simp [companionRowMatrix, Fin.succ_ne_zero]
    simp [hzero]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [FiniteDimensional F E] in
private lemma companionRowMatrix_mul_truncatedMooreMatrix {σ : E ≃ₐ[F] E} {m : ℕ}
    {a : Fin (m + 2) → E} (ha : a (Fin.last (m + 1)) ≠ 0) {ι : Type*} (w : ι → E)
    (hw : ∀ j : ι, sigmaCombLinearMap σ a (w j) = 0) :
    let c : Fin (m + 1) → E := fun i ↦ -a i.castSucc / a (Fin.last (m + 1))
    companionRowMatrix c * truncatedMooreMatrix σ (m + 1) w =
      (truncatedMooreMatrix σ (m + 1) w).map σ := by
  intro c
  ext r j
  rw [Matrix.mul_apply, Matrix.map_apply]
  dsimp only [truncatedMooreMatrix]
  simp only [Matrix.of_apply]
  induction r using Fin.lastCases with
  | cast i =>
    have hrow : ∀ k : Fin (m + 1),
        companionRowMatrix c i.castSucc k = if k = i.succ then 1 else 0 := fun k ↦ by
      simp [companionRowMatrix, Pi.single_apply]
    simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fin.val_succ, ← Fin.val_castSucc i, add_comm (i.castSucc : ℕ) 1, pow_add, pow_one,
      AlgEquiv.mul_apply]
  | last =>
    have hrow : ∀ k : Fin (m + 1), companionRowMatrix c (Fin.last m) k = c k := fun k ↦ by
      simp [companionRowMatrix]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hrow k]]
    have hwj := hw j
    rw [sigmaCombLinearMap_apply, Fin.sum_univ_castSucc] at hwj
    have hmul : a (Fin.last (m + 1)) * (σ ^ (m + 1)) (w j) =
        -∑ i : Fin (m + 1), a i.castSucc * (σ ^ (i : ℕ)) (w j) :=
      eq_neg_of_add_eq_zero_right hwj
    have hdiv : (σ ^ (m + 1)) (w j) =
        ∑ i : Fin (m + 1), c i * (σ ^ (i : ℕ)) (w j) := by
      have hneg : -(∑ i : Fin (m + 1), a i.castSucc * (σ ^ (i : ℕ)) (w j)) =
          ∑ i : Fin (m + 1), -(a i.castSucc * (σ ^ (i : ℕ)) (w j)) := by
        rw [Finset.sum_neg_distrib]
      calc (σ ^ (m + 1)) (w j)
          = (a (Fin.last (m + 1)))⁻¹ * (a (Fin.last (m + 1)) * (σ ^ (m + 1)) (w j)) :=
            (inv_mul_cancel_left₀ ha _).symm
        _ = (a (Fin.last (m + 1)))⁻¹ *
              ∑ i : Fin (m + 1), -(a i.castSucc * (σ ^ (i : ℕ)) (w j)) := by rw [hmul, hneg]
        _ = ∑ i : Fin (m + 1), c i * (σ ^ (i : ℕ)) (w j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [c]
            ring
    have hsig : σ ((σ ^ m) (w j)) = (σ ^ (m + 1)) (w j) := by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [Fin.val_last, hsig, hdiv]

/-- **Csajbók--Marino--Polverino--Zullo relative norm criterion**: if $E / F$ is a finite field
extension, $\sigma \in \mathrm{Aut}_F(E)$ has order $[E : F]$, $a_k \ne 0$, and
$\dim_F(\ker(\mathrm{sigmaCombLinearMap}\,\sigma\,a)) = k$ (which automatically forces
$k \le [E : F]$), then
$$\mathrm{N}_{E / F}(a_0) = (-1)^{[E : F] k}\,\mathrm{N}_{E / F}(a_k).$$ -/
theorem norm_eq_of_finrank_ker_sigmaCombLinearMap_eq {σ : E ≃ₐ[F] E}
    (hσ : orderOf σ = Module.finrank F E) {k : ℕ}
    {a : Fin (k + 1) → E} (ha : a (Fin.last k) ≠ 0)
    (hker : Module.finrank F (LinearMap.ker (sigmaCombLinearMap σ a)) = k) :
    Algebra.norm F (a 0) =
      (-1 : F) ^ (Module.finrank F E * k) * Algebra.norm F (a (Fin.last k)) := by
  cases k with
  | zero =>
    simp [Fin.last_zero]
  | succ m =>
    -- Step 1: Choose an `F`-basis of `ker` and show the truncated Moore matrix `M₀` is invertible.
    have hgal : IsGalois F E := isGalois_of_orderOf_eq_finrank hσ
    let W : Submodule F E := LinearMap.ker (sigmaCombLinearMap σ a)
    let b : Module.Basis (Fin (m + 1)) F W := Module.finBasisOfFinrankEq F W hker
    let w : Fin (m + 1) → E := fun j ↦ (b j : E)
    have hw : ∀ j, sigmaCombLinearMap σ a (w j) = 0 := fun j ↦ LinearMap.mem_ker.mp (b j).property
    let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) E := truncatedMooreMatrix σ (m + 1) w
    have hM₀_rank : M₀.rank = Fintype.card (Fin (m + 1)) := by
      have hge := finrank_span_le_rank_truncatedMooreMatrix hσ ha w hw
      rw [span_range_coe_basis b, hker] at hge
      rw [Fintype.card_fin]
      exact le_antisymm (Matrix.rank_le_height M₀) hge
    have hM₀_det : M₀.det ≠ 0 := by
      have hsurj : Function.Surjective M₀.mulVecLin :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM₀_rank
      have hinj : Function.Injective M₀.mulVec := LinearMap.injective_iff_surjective.mpr hsurj
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M₀).mp
        (Matrix.mulVec_injective_iff_isUnit.mp hinj))
    -- Step 2: Factor `M₀.map σ = companionRowMatrix c * M₀` and take determinants.
    let c : Fin (m + 1) → E := fun i ↦ -a i.castSucc / a (Fin.last (m + 1))
    have hmul : companionRowMatrix c * M₀ = M₀.map σ :=
      companionRowMatrix_mul_truncatedMooreMatrix ha w hw
    have hdet : (-1 : E) ^ m * c 0 * M₀.det = σ M₀.det := by
      have h := congrArg Matrix.det hmul
      have hmap : M₀.map (σ : E → E) = σ.toRingHom.mapMatrix M₀ := rfl
      rw [Matrix.det_mul, det_companionRowMatrix, hmap, ← RingHom.map_det] at h
      exact h
    have hratio : (-1 : E) ^ (m + 1) * (a 0 / a (Fin.last (m + 1))) * M₀.det = σ M₀.det := by
      have h0 : (-1 : E) ^ m * c 0 = (-1 : E) ^ (m + 1) * (a 0 / a (Fin.last (m + 1))) := by
        simp only [c, pow_succ]
        change (-1 : E) ^ m * (-a 0 / a (Fin.last (m + 1))) = _
        ring
      rwa [← h0]
    -- Step 3: Apply `Algebra.norm F`, cancel `Algebra.norm F M₀.det ≠ 0`,
    -- and solve for `Algebra.norm F (a 0)`.
    have hnorm_det : Algebra.norm F (σ M₀.det) = Algebra.norm F M₀.det := by
      apply (algebraMap F E).injective
      rw [← Algebra.groupNorm_galRingEndHom_eq_norm, ← Algebra.groupNorm_galRingEndHom_eq_norm]
      have hcomp : (AlgEquiv.galRingEndHom F E).groupNorm (σ M₀.det) =
          ∏ τ : E ≃ₐ[F] E, (τ * σ) M₀.det := by
        simp [MonoidHom.groupNorm_apply]
      rw [hcomp]
      exact Equiv.prod_comp (Equiv.mulRight σ) fun τ : E ≃ₐ[F] E ↦ τ M₀.det
    have hnorm_M₀_ne : Algebra.norm F M₀.det ≠ 0 := Algebra.norm_ne_zero_iff.mpr hM₀_det
    have hnorm_eq := congrArg (Algebra.norm F) hratio
    rw [map_mul, map_mul, hnorm_det] at hnorm_eq
    have hnorm_cancel :
        Algebra.norm F ((-1 : E) ^ (m + 1)) * Algebra.norm F (a 0 / a (Fin.last (m + 1))) = 1 :=
      mul_left_injective₀ hnorm_M₀_ne (by simpa [one_mul] using hnorm_eq)
    have hnorm_neg_one :
        Algebra.norm F ((-1 : E) ^ (m + 1)) = (-1 : F) ^ (Module.finrank F E * (m + 1)) := by
      rw [show (-1 : E) = algebraMap F E (-1) from by simp, ← map_pow, Algebra.norm_algebraMap,
        ← pow_mul, mul_comm (m + 1), pow_mul]
    rw [hnorm_neg_one, div_eq_mul_inv, map_mul, Algebra.norm_inv] at hnorm_cancel
    have hna_ne : Algebra.norm F (a (Fin.last (m + 1))) ≠ 0 :=
      Algebra.norm_ne_zero_iff.mpr ha
    have hnorm_mul : (-1 : F) ^ (Module.finrank F E * (m + 1)) * Algebra.norm F (a 0) =
        Algebra.norm F (a (Fin.last (m + 1))) := by
      have h := congrArg (· * Algebra.norm F (a (Fin.last (m + 1)))) hnorm_cancel
      simpa [mul_assoc, inv_mul_cancel₀ hna_ne, mul_one] using h
    have hsq : (-1 : F) ^ (Module.finrank F E * (m + 1)) *
        (-1 : F) ^ (Module.finrank F E * (m + 1)) = 1 := by
      rw [← mul_pow]
      simp
    calc Algebra.norm F (a 0)
        = 1 * Algebra.norm F (a 0) := (one_mul _).symm
      _ = ((-1 : F) ^ (Module.finrank F E * (m + 1)) *
            (-1 : F) ^ (Module.finrank F E * (m + 1))) * Algebra.norm F (a 0) := by rw [hsq]
      _ = (-1 : F) ^ (Module.finrank F E * (m + 1)) *
            ((-1 : F) ^ (Module.finrank F E * (m + 1)) * Algebra.norm F (a 0)) := mul_assoc _ _ _
      _ = (-1 : F) ^ (Module.finrank F E * (m + 1)) *
            Algebra.norm F (a (Fin.last (m + 1))) := by rw [hnorm_mul]

/-- **Normalized Csajbók--Marino--Polverino--Zullo norm criterion**: when the leading coefficient
$a_k$ equals $-1$, $\dim_F(\ker(\mathrm{sigmaCombLinearMap}\,\sigma\,a)) = k$ implies
$\mathrm{N}_{E / F}(a_0) = (-1)^{[E : F](k + 1)}$. -/
theorem norm_eq_neg_one_pow_of_finrank_ker_sigmaCombLinearMap_eq {σ : E ≃ₐ[F] E}
    (hσ : orderOf σ = Module.finrank F E) {k : ℕ}
    {a : Fin (k + 1) → E} (ha : a (Fin.last k) = -1)
    (hker : Module.finrank F (LinearMap.ker (sigmaCombLinearMap σ a)) = k) :
    Algebra.norm F (a 0) = (-1 : F) ^ (Module.finrank F E * (k + 1)) := by
  have hne : a (Fin.last k) ≠ 0 := by rw [ha]; exact neg_ne_zero.mpr one_ne_zero
  have h := norm_eq_of_finrank_ker_sigmaCombLinearMap_eq hσ hne hker
  rw [ha, show (-1 : E) = algebraMap F E (-1) from by simp, Algebra.norm_algebraMap] at h
  rwa [← pow_add, ← mul_add_one] at h

end KernelAndNorm

end AlgEquiv

/-! ### 3. Finite-Field Frobenius-Power Specializations and Concrete Witnesses -/

namespace FiniteField

section FrobeniusPowComb

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]

/-- Over a finite field $F$ of cardinality $q = |F|$ and an extension $E / F$,
`FiniteField.frobeniusPowComb F E s a` is the $F$-linear endomorphism $E \to_F E$ sending
$x \mapsto \sum_{i = 0}^{k} a_i \, x^{q^{s i}}$. -/
noncomputable def frobeniusPowComb (s : ℕ) {k : ℕ} (a : Fin (k + 1) → E) : E →ₗ[F] E where
  toFun x := ∑ i : Fin (k + 1), a i * x ^ (Nat.card F ^ (s * (i : ℕ)))
  map_add' x y := by
    let _ := Fintype.ofFinite F
    have hpow : ∀ m : ℕ,
        (x + y) ^ (Nat.card F ^ m) = x ^ (Nat.card F ^ m) + y ^ (Nat.card F ^ m) := fun m ↦ by
      simpa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply] using
        map_add ((FiniteField.frobeniusAlgHom F E) ^ m) x y
    simp only [hpow, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    let _ := Fintype.ofFinite F
    have hsmul : ∀ m : ℕ, (c • x) ^ (Nat.card F ^ m) = c • x ^ (Nat.card F ^ m) := fun m ↦ by
      have hf := map_smul ((FiniteField.frobeniusAlgHom F E) ^ m) c x
      rwa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
        TauCeti.FiniteField.frobeniusAlgHom_pow_apply] at hf
    simp_rw [hsmul]
    simp only [RingHom.id_apply, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Explicit unfolding of `FiniteField.frobeniusPowComb`. -/
theorem frobeniusPowComb_def (s : ℕ) {k : ℕ} (a : Fin (k + 1) → E) (x : E) :
    frobeniusPowComb F E s a x = ∑ i : Fin (k + 1), a i * x ^ (Nat.card F ^ (s * (i : ℕ))) := by
  rfl

/-- Evaluation formula for `FiniteField.frobeniusPowComb`. -/
@[simp, grind =]
theorem frobeniusPowComb_apply (s : ℕ) {k : ℕ} (a : Fin (k + 1) → E) (x : E) :
    frobeniusPowComb F E s a x = ∑ i : Fin (k + 1), a i * x ^ (Nat.card F ^ (s * (i : ℕ))) := by
  rfl

variable {F E}

/-- Identification of `FiniteField.frobeniusPowComb F E s a` with `AlgEquiv.sigmaCombLinearMap`
for the $s$-th iterate of the relative $|F|$-Frobenius automorphism when $E$ is finite. -/
theorem frobeniusPowComb_eq_sigmaCombLinearMap [Finite E] (s : ℕ) {k : ℕ}
    (a : Fin (k + 1) → E) :
    let _ := Fintype.ofFinite F
    frobeniusPowComb F E s a =
      AlgEquiv.sigmaCombLinearMap (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ s) a := by
  let _ := Fintype.ofFinite F
  ext x
  rw [frobeniusPowComb_apply, AlgEquiv.sigmaCombLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card]

private lemma orderOf_frobeniusAlgEquiv_pow [Finite E] {s : ℕ}
    (hs : Nat.Coprime s (Module.finrank F E)) :
    let _ := Fintype.ofFinite F
    orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ s) = Module.finrank F E := by
  let _ := Fintype.ofFinite F
  dsimp only
  rw [orderOf_pow, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hs.symm.gcd_eq_one,
    Nat.div_one]

/-- **Gow--Quinlan kernel bound for finite-field Frobenius-power combinations**: when
$\gcd(s, [E : F]) = 1$ and $a_k \ne 0$, the $|F|$-subspace $\ker(x \mapsto \sum_{i = 0}^{k}
a_i \, x^{|F|^{s i}})$ has $|F|$-dimension at most $k$. -/
theorem finrank_ker_frobeniusPowComb_le [Finite E] {s : ℕ}
    (hs : Nat.Coprime s (Module.finrank F E)) {k : ℕ} {a : Fin (k + 1) → E}
    (ha : a (Fin.last k) ≠ 0) :
    Module.finrank F (LinearMap.ker (frobeniusPowComb F E s a)) ≤ k := by
  let _ := Fintype.ofFinite F
  have hfd : FiniteDimensional F E := Module.Finite.of_finite
  rw [frobeniusPowComb_eq_sigmaCombLinearMap]
  exact AlgEquiv.finrank_ker_sigmaCombLinearMap_le (orderOf_frobeniusAlgEquiv_pow hs) ha

/-- **Csajbók--Marino--Polverino--Zullo norm criterion for finite-field Frobenius-power
combinations**: when $\gcd(s, [E : F]) = 1$, $a_k \ne 0$, and
$\dim_{|F|}(\ker(\mathrm{frobeniusPowComb}\;F\;E\;s\;a)) = k$ (which automatically forces
$k \le [E : F]$), one has
$\mathrm{N}_{E / F}(a_0) = (-1)^{[E : F] k}\,\mathrm{N}_{E / F}(a_k)$. -/
theorem norm_eq_of_finrank_ker_frobeniusPowComb_eq [Finite E] {s : ℕ}
    (hs : Nat.Coprime s (Module.finrank F E)) {k : ℕ}
    {a : Fin (k + 1) → E} (ha : a (Fin.last k) ≠ 0)
    (hker : Module.finrank F (LinearMap.ker (frobeniusPowComb F E s a)) = k) :
    Algebra.norm F (a 0) =
      (-1 : F) ^ (Module.finrank F E * k) * Algebra.norm F (a (Fin.last k)) := by
  let _ := Fintype.ofFinite F
  have hfd : FiniteDimensional F E := Module.Finite.of_finite
  rw [frobeniusPowComb_eq_sigmaCombLinearMap] at hker
  exact AlgEquiv.norm_eq_of_finrank_ker_sigmaCombLinearMap_eq
    (orderOf_frobeniusAlgEquiv_pow hs) ha hker

/-- **Normalized Csajbók--Marino--Polverino--Zullo norm criterion (Corollary 3.1)** over finite
fields: when $\gcd(s, [E : F]) = 1$, $a_k = -1$, and
$\dim_{|F|}(\ker(x \mapsto \sum_{i = 0}^{k} a_i \, x^{|F|^{s i}})) = k$ (which automatically forces
$k \le [E : F]$), one has
$\mathrm{N}_{E / F}(a_0) = (-1)^{[E : F](k + 1)}$. -/
theorem norm_eq_neg_one_pow_of_finrank_ker_frobeniusPowComb_eq [Finite E] {s : ℕ}
    (hs : Nat.Coprime s (Module.finrank F E)) {k : ℕ}
    {a : Fin (k + 1) → E} (ha : a (Fin.last k) = -1)
    (hker : Module.finrank F (LinearMap.ker (frobeniusPowComb F E s a)) = k) :
    Algebra.norm F (a 0) = (-1 : F) ^ (Module.finrank F E * (k + 1)) := by
  let _ := Fintype.ofFinite F
  have hfd : FiniteDimensional F E := Module.Finite.of_finite
  rw [frobeniusPowComb_eq_sigmaCombLinearMap] at hker
  exact AlgEquiv.norm_eq_neg_one_pow_of_finrank_ker_sigmaCombLinearMap_eq
    (orderOf_frobeniusAlgEquiv_pow hs) ha hker

end FrobeniusPowComb

section Witnesses

/-- Positive and norm-tightness witness over `ZMod 3` inside `GaloisField 3 2`: for $k = 2$,
$s = 1$, and $a = (1, 0, -1)$ (representing $x - x^9$), the kernel is all of `GaloisField 3 2`
of dimension $2 = k$, and $\mathrm{N}_{\mathbb{F}_9/\mathbb{F}_3}(1) = 1 = (-1)^{2 \cdot 3}$. -/
theorem finrank_ker_frobeniusPowComb_witness_three_two :
    let a : Fin 3 → GaloisField 3 2 := ![1, 0, -1]
    Module.finrank (ZMod 3)
        (LinearMap.ker (frobeniusPowComb (ZMod 3) (GaloisField 3 2) 1 a)) = 2 ∧
      Algebra.norm (ZMod 3) (a 0) =
        (-1 : ZMod 3) ^ (Module.finrank (ZMod 3) (GaloisField 3 2) * 3) := by
  let a : Fin 3 → GaloisField 3 2 := ![1, 0, -1]
  have hcard : Nat.card (GaloisField 3 2) = 9 :=
    (GaloisField.card 3 2 two_ne_zero).trans (by norm_num)
  have hker_top : LinearMap.ker (frobeniusPowComb (ZMod 3) (GaloisField 3 2) 1 a) = ⊤ := by
    ext x
    rw [LinearMap.mem_ker, frobeniusPowComb_apply, Fin.sum_univ_three]
    simp only [Nat.card_zmod, Fin.val_zero, mul_zero, pow_zero, pow_one,
      Fin.val_one, mul_one, Fin.val_two, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, zero_mul, add_zero,
      neg_mul, Submodule.mem_top, iff_true]
    let _ := Fintype.ofFinite (GaloisField 3 2)
    have hxp : x ^ 9 = x := by
      have hc : Fintype.card (GaloisField 3 2) = 9 := Nat.card_eq_fintype_card.symm.trans hcard
      simpa [hc] using FiniteField.pow_card x
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num, hxp, add_neg_cancel]
  have hdim : Module.finrank (ZMod 3)
      (LinearMap.ker (frobeniusPowComb (ZMod 3) (GaloisField 3 2) 1 a)) = 2 := by
    rw [hker_top, finrank_top, GaloisField.finrank (p := 3) two_ne_zero]
  refine ⟨hdim, ?_⟩
  exact norm_eq_neg_one_pow_of_finrank_ker_frobeniusPowComb_eq (Nat.coprime_one_left _) (by simp)
    hdim

/-- Contrapositive norm-criterion witness over `ZMod 3` inside `GaloisField 3 3`: for $k = 2$,
$s = 1$, and $a = (1, 0, -1)$ (representing $x - x^9$), we have
$\mathrm{N}_{\mathbb{F}_{27}/\mathbb{F}_3}(1) = 1 \ne -1 = (-1)^{3 \cdot 3}$, so
$\dim_{\mathbb{F}_3}(\ker(x - x^9)) < 2$. -/
theorem finrank_ker_frobeniusPowComb_lt_witness_three_three :
    let a : Fin 3 → GaloisField 3 3 := ![1, 0, -1]
    Module.finrank (ZMod 3)
      (LinearMap.ker (frobeniusPowComb (ZMod 3) (GaloisField 3 3) 1 a)) < 2 := by
  intro a
  have hle : Module.finrank (ZMod 3)
      (LinearMap.ker (frobeniusPowComb (ZMod 3) (GaloisField 3 3) 1 a)) ≤ 2 :=
    finrank_ker_frobeniusPowComb_le (Nat.coprime_one_left _) (by simp [a])
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnorm := norm_eq_neg_one_pow_of_finrank_ker_frobeniusPowComb_eq (Nat.coprime_one_left _)
    (by simp [a]) heq
  rw [GaloisField.finrank (p := 3) (by decide)] at hnorm
  have h1 : (a 0 : GaloisField 3 3) = 1 := rfl
  rw [h1, map_one] at hnorm
  revert hnorm
  decide

/-- Sharpness of the nonzero leading coefficient hypothesis $a_k \ne 0$: over `ZMod 3` inside
`GaloisField 3 2` at $k = 1$, taking $a = (0, 0)$ yields kernel dimension $2 > 1$. -/
theorem finrank_ker_frobeniusPowComb_not_le_of_leading_zero :
    let a : Fin 2 → GaloisField 3 2 := 0
    1 < Module.finrank (ZMod 3)
      (LinearMap.ker (frobeniusPowComb (ZMod 3) (GaloisField 3 2) 1 a)) := by
  intro a
  have hker : LinearMap.ker (frobeniusPowComb (ZMod 3) (GaloisField 3 2) 1 a) = ⊤ := by
    ext x
    simp [a]
  rw [hker, finrank_top, GaloisField.finrank (p := 3) two_ne_zero]
  omega

end Witnesses

end FiniteField
