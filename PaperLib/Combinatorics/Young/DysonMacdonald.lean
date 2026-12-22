module

public import PaperLib.Combinatorics.Young.MacdonaldDenominator
public import PaperLib.NumberTheory.QSeries.QPochhammerSeries
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

import PaperLib.Combinatorics.Young.CoreSeries
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Binomial

/-!
# Dyson's Expansion via Macdonald's $\widehat{A}_{t-1}$ Denominator Identity

This module specializes Macdonald's affine $\widehat{A}_{t-1}$ denominator identity
(`YoungDiagram.macdonald_aHat_eq`) at $z_s = 1 + s T \in \mathbb{C}\llbracket T \rrbracket$ to
deduce Dyson's expansion of $(X; X)_\infty^{t^2 - 1}$ over zero-sum charge fibers and over
partitions via Han's $t$-core hook–Vandermonde formula.

## Main declarations

- `YoungDiagram.dysonVandermonde`, `YoungDiagram.dysonVandermonde_def`,
  `YoungDiagram.dysonVandermonde_zero`, `YoungDiagram.map_dysonVandermonde`,
  `YoungDiagram.prod_one_sub_sq_div_hookLength_sq_eq_dysonVandermonde`.
- `YoungDiagram.dyson_coeff_eq`, `YoungDiagram.dyson_powerSeries_eq`,
  `YoungDiagram.dyson_qPochhammer_eq`, `YoungDiagram.dyson_core_coeff_eq`,
  `YoungDiagram.dyson_core_powerSeries_eq`, `YoungDiagram.dyson_powerSeries_one`,
  `YoungDiagram.dyson_coeff_two_three`.

## References

* Alexander Berkovich, Aritram Dhar, *Finite analogs of partition bias related to hook length
  two and a variant of Sylvester's map*, arXiv:2503.17571 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Finset PowerSeries

namespace YoungDiagram

/-! ### Section 1: Shifted $A_{t-1}$ Vandermonde ratios -/

/-- The **shifted $A_{t-1}$ Vandermonde ratio** (Weyl dimension factor) of a tuple
$d : \mathrm{Fin}\, t \to \mathbb{Z}$ over a field `K`:
$$\prod_{0 \le s < u < t} \frac{(u + t d_u) - (s + t d_s)}{u - s}.$$ -/
def dysonVandermonde {K : Type*} [Field K] (t : ℕ) (d : Fin t → ℤ) : K :=
  ∏ s : Fin t, ∏ u ∈ Finset.univ.filter (s < ·),
    ((((u.val : ℤ) + (t : ℤ) * d u : ℤ) : K) - (((s.val : ℤ) + (t : ℤ) * d s : ℤ) : K)) /
      ((u.val : K) - (s.val : K))

/-- Definitional formula for `YoungDiagram.dysonVandermonde`. -/
theorem dysonVandermonde_def {K : Type*} [Field K] (t : ℕ) (d : Fin t → ℤ) :
    dysonVandermonde (K := K) t d =
      ∏ s : Fin t, ∏ u ∈ Finset.univ.filter (s < ·),
        ((((u.val : ℤ) + (t : ℤ) * d u : ℤ) : K) - (((s.val : ℤ) + (t : ℤ) * d s : ℤ) : K)) /
          ((u.val : K) - (s.val : K)) := by rfl

/-- At the zero tuple `0`, `YoungDiagram.dysonVandermonde` equals `1` in characteristic zero. -/
@[simp, grind =]
theorem dysonVandermonde_zero {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    dysonVandermonde (K := K) t 0 = 1 := by
  rw [dysonVandermonde_def]; refine Finset.prod_eq_one fun s _ ↦ Finset.prod_eq_one fun u hu ↦ ?_
  have hne : (u.val : K) - (s.val : K) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.lt_def.mp (Finset.mem_filter.mp hu).2).ne')
  simp [div_self hne]

/-- Ring homomorphisms between fields preserve `YoungDiagram.dysonVandermonde`. -/
theorem map_dysonVandermonde {K L : Type*} [Field K] [Field L] (φ : K →+* L) (t : ℕ)
    (d : Fin t → ℤ) :
    φ (dysonVandermonde (K := K) t d) = dysonVandermonde (K := L) t d := by
  simp only [dysonVandermonde_def, map_prod, map_div₀, map_sub, map_intCast, map_natCast]

/-- On a $t$-core `μ`, Han's hook product evaluates directly to `YoungDiagram.dysonVandermonde`
of `μ.coreZeroSumCharge`. -/
theorem prod_one_sub_sq_div_hookLength_sq_eq_dysonVandermonde {K : Type*} [Field K] [CharZero K]
    {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} (hμ : μ.IsCore t) :
    ∏ c ∈ μ.cells, (1 - (t : K) ^ 2 / (μ.hookLength c : K) ^ 2) =
      dysonVandermonde (K := K) t (μ.coreZeroSumCharge t ht) :=
  prod_one_sub_sq_div_hookLength_sq_of_isCore ht hμ

/-! ### Section 2: Dyson's specialization $z_s = 1 + s T$ -/

section DysonSpecialization
open Finset
open PowerSeries (coeff C X)
open Equiv (Perm)

private abbrev LaurentRing (t : ℕ) := AddMonoidAlgebra ℂ (Fin t → ℤ)

private noncomputable def zMon {t : ℕ} (a : Fin t → ℤ) : LaurentRing t :=
  AddMonoidAlgebra.single a (1 : ℂ)

private noncomputable def zVar {t : ℕ} (s : Fin t) : LaurentRing t := zMon (Pi.single s 1)

private noncomputable def zRatio {t : ℕ} (s u : Fin t) : LaurentRing t :=
  zMon (Pi.single s 1 - Pi.single u 1)

private theorem zMon_mul {t : ℕ} (a b : Fin t → ℤ) : zMon a * zMon b = zMon (a + b) := by
  simp [zMon]

private theorem sum_card_Ioi (t : ℕ) : ∑ s : Fin t, (Ioi s).card = t.choose 2 := by
  rw [sum_congr rfl fun s _ ↦ Fin.card_Ioi s, Fin.sum_univ_eq_sum_range (fun i ↦ t - 1 - i) t]
  rcases t with _ | t'
  · simp
  · simpa [Nat.choose_two_right, sum_range_id] using sum_range_reflect (fun i : ℕ ↦ i) (t' + 1)

private theorem pentagonalSeries_eq_qPochhammerInfSeries (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R = PowerSeries.qPochhammerInfSeries (X : R⟦X⟧) 1 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have h2 : HasProd (fun k : ℕ ↦ 1 - (X : R⟦X⟧) ^ (k + 1))
      (PowerSeries.qPochhammerInfSeries (X : R⟦X⟧) 1) := by
    simpa [pow_one, ← pow_succ'] using
      PowerSeries.hasProd_qPochhammerInfSeries (R := R) (X : R⟦X⟧) 1 (by decide)
  ext n; exact tendsto_nhds_unique
    ((PowerSeries.WithPiTopology.continuous_coeff R n).continuousAt.tendsto.comp h1)
    ((PowerSeries.WithPiTopology.continuous_coeff R n).continuousAt.tendsto.comp h2)

private theorem X_pow_dvd_pentagonalSeries_sub_prod {R : Type*} [CommRing R] (n : ℕ) :
    (X : R⟦X⟧) ^ (n + 1) ∣
      PowerSeries.pentagonalSeries R - ∏ k ∈ Icc 1 (n + 1), (1 - (X : R⟦X⟧) ^ k) := by
  have hbij : ∏ k ∈ Icc 1 (n + 1), (1 - (X : R⟦X⟧) ^ k) =
      QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 1) (n + 1) := by
    rw [QAnalogue.qPochhammer_def]; symm
    exact prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, mem_range.mpr (by have := mem_Icc.mp hk; omega),
        by have := mem_Icc.mp hk; omega⟩) (fun i _ ↦ by rw [pow_one, ← pow_succ'])
  rw [pentagonalSeries_eq_qPochhammerInfSeries, hbij]
  exact PowerSeries.X_pow_dvd_qPochhammerInfSeries_sub _ 1 (by decide) (Nat.lt_succ_self n)

private noncomputable def binomSer (c : ℂ) (m : ℤ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j ↦ Ring.choose (m : ℂ) j * c ^ j

private theorem binomSer_add (c : ℂ) (m k : ℤ) :
    binomSer c (m + k) = binomSer c m * binomSer c k := by
  ext j; rw [binomSer, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Int.cast_add,
    Ring.add_choose_eq j (Commute.all _ _), sum_mul]
  refine sum_congr rfl fun pq hpq ↦ ?_
  have hsum : pq.1 + pq.2 = j := HasAntidiagonal.mem_antidiagonal.mp hpq
  simp only [binomSer, PowerSeries.coeff_mk, ← hsum, pow_add]; ring

private theorem binomSer_zero (c : ℂ) : binomSer c 0 = 1 := by
  ext j; rw [binomSer, PowerSeries.coeff_mk, Int.cast_zero, Ring.choose_zero_ite,
    PowerSeries.coeff_one]; split_ifs with h <;> simp [h]

private theorem binomSer_one (c : ℂ) : binomSer c 1 = 1 + C c * X := by
  ext j; rw [binomSer, PowerSeries.coeff_mk, Int.cast_one, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases j with _ | _ | j
  · simp
  · simp
  · have h0 : Ring.choose (1 : ℂ) (j + 2) = 0 := by
      simpa [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)] using
        Ring.choose_natCast (R := ℂ) 1 (j + 2)
    simp [h0]

private noncomputable def shiftHom (t : ℕ) : LaurentRing t →ₐ[ℂ] ℂ⟦X⟧ :=
  AddMonoidAlgebra.lift ℂ ℂ⟦X⟧ (Fin t → ℤ)
    { toFun := fun a ↦ ∏ s : Fin t, binomSer (s.val : ℂ) (Multiplicative.toAdd a s)
      map_one' := by simp [binomSer_zero]
      map_mul' := fun a b ↦ by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun s _ ↦ by rw [toAdd_mul, Pi.add_apply, binomSer_add] }

private theorem shiftHom_zMon {t : ℕ} (a : Fin t → ℤ) :
    shiftHom t (zMon a) = ∏ s : Fin t, binomSer (s.val : ℂ) (a s) := by
  rw [zMon, shiftHom, AddMonoidAlgebra.lift_single, one_smul]; rfl

private theorem shiftHom_zVar {t : ℕ} (s : Fin t) :
    shiftHom t (zVar s) = 1 + C (s.val : ℂ) * X := by
  rw [zVar, shiftHom_zMon, prod_eq_single s]
  · simp [binomSer_one]
  · intro u _ hus; simp [hus, binomSer_zero]
  · intro h; exact (h (mem_univ _)).elim

private theorem constantCoeff_shiftHom_zMon {t : ℕ} (a : Fin t → ℤ) :
    PowerSeries.constantCoeff (shiftHom t (zMon a)) = 1 := by
  rw [shiftHom_zMon, map_prod]; refine prod_eq_one fun s _ ↦ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, binomSer, PowerSeries.coeff_mk,
    Ring.choose_zero_right, pow_zero, mul_one]

private theorem shiftHom_vandL (t : ℕ) :
    shiftHom t (∏ s : Fin t, ∏ u ∈ Ioi s, (zVar u - zVar s)) =
      C (∏ s : Fin t, ∏ u ∈ Ioi s, ((u.val : ℂ) - (s.val : ℂ))) * X ^ (t.choose 2) := by
  rw [map_prod]
  have hinner : ∀ s : Fin t, shiftHom t (∏ u ∈ Ioi s, (zVar u - zVar s)) =
      C (∏ u ∈ Ioi s, ((u.val : ℂ) - (s.val : ℂ))) * X ^ (Ioi s).card := fun s ↦ by
    rw [map_prod, map_prod, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun u _ ↦ by rw [map_sub, shiftHom_zVar, shiftHom_zVar, map_sub]; ring
  simp_rw [hinner]; rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, sum_card_Ioi]

private theorem coeff_shiftHom_macdonaldProduct {t : ℕ} (n : ℕ) :
    coeff (t.choose 2) (shiftHom t (coeff n (macdonaldProduct t))) =
      (∏ s : Fin t, ∏ u ∈ Ioi s, ((u.val : ℂ) - (s.val : ℂ))) *
        coeff n (PowerSeries.pentagonalSeries ℂ ^ (t ^ 2 - 1)) := by
  rw [coeff_macdonaldProduct_eq t (Nat.le_succ n), PowerSeries.coeff_C_mul, map_mul]
  change coeff (t.choose 2)
      (shiftHom t (∏ s : Fin t, ∏ u ∈ Ioi s, (zVar u - zVar s)) *
        shiftHom t (coeff n (∏ k ∈ Icc 1 (n + 1),
          ((1 - (X : (LaurentRing t)⟦X⟧) ^ k) ^ (t - 1) *
            ∏ s : Fin t, ∏ u ∈ univ.erase s,
              (1 - C (zRatio s u) * (X : (LaurentRing t)⟦X⟧) ^ k))))) = _
  rw [shiftHom_vandL, mul_assoc, PowerSeries.coeff_C_mul]; congr 1
  have hsh := PowerSeries.coeff_X_pow_mul
    (shiftHom t (coeff n (∏ k ∈ Icc 1 (n + 1),
      ((1 - (X : (LaurentRing t)⟦X⟧) ^ k) ^ (t - 1) *
        ∏ s : Fin t, ∏ u ∈ univ.erase s,
          (1 - C (zRatio s u) * (X : (LaurentRing t)⟦X⟧) ^ k)))))
    (t.choose 2) 0
  rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hsh; rw [hsh]
  let cc : LaurentRing t →+* ℂ := PowerSeries.constantCoeff.comp (shiftHom t).toRingHom
  have hcc_eq : ∀ x : LaurentRing t, PowerSeries.constantCoeff (shiftHom t x) = cc x := fun _ ↦ rfl
  rw [hcc_eq, ← PowerSeries.coeff_map, map_prod]
  have hfac : ∀ k ∈ Icc 1 (n + 1), PowerSeries.map cc
      ((1 - (X : (LaurentRing t)⟦X⟧) ^ k) ^ (t - 1) *
        ∏ s : Fin t, ∏ u ∈ univ.erase s,
          (1 - C (zRatio s u) * (X : (LaurentRing t)⟦X⟧) ^ k)) =
      (1 - (X : ℂ⟦X⟧) ^ k) ^ (t ^ 2 - 1) := fun k _ ↦ by
    rw [map_mul, map_pow, map_sub, map_one, map_pow, PowerSeries.map_X, map_prod]
    have hinner : ∀ s : Fin t, PowerSeries.map cc
        (∏ u ∈ univ.erase s, (1 - C (zRatio s u) * X ^ k)) = (1 - (X : ℂ⟦X⟧) ^ k) ^ (t - 1) := by
      intro s; rw [map_prod, prod_congr rfl fun u _ ↦ by
        rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X,
          show cc (zRatio s u) = 1 by rw [← hcc_eq]; exact constantCoeff_shiftHom_zMon _,
          map_one, one_mul],
        prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [prod_congr rfl fun s _ ↦ hinner s, prod_const, card_univ, Fintype.card_fin, ← pow_mul,
      ← pow_add]
    rcases t with _ | t
    · simp
    · congr 1; simp only [Nat.add_sub_cancel]
      rw [show (t + 1) ^ 2 = t * t + 2 * t + 1 by ring, Nat.add_sub_cancel]; ring
  rw [prod_congr rfl hfac, prod_pow]
  have hdvd := dvd_trans (X_pow_dvd_pentagonalSeries_sub_prod (R := ℂ) n)
    (sub_dvd_pow_sub_pow _ _ (t ^ 2 - 1))
  have hz := (PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
  rw [map_sub] at hz; exact (sub_eq_zero.mp hz).symm

private theorem injective_sum_eq_choose_two {t : ℕ} {f : Fin t → ℕ}
    (hinj : Function.Injective f) (hsum : ∑ i : Fin t, f i = t.choose 2) :
    ∃ τ : Perm (Fin t), ∀ i : Fin t, f i = (τ i).val := by
  have hlt : ∀ i : Fin t, f i < t := by
    by_contra h; push Not at h; obtain ⟨i₀, hi₀⟩ := h; let S : Finset ℕ := univ.image f
    have hcardS : S.card = t := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hsumR : ∑ x ∈ range t, x = ∑ x ∈ S, x := by
      rw [sum_range_id, ← Nat.choose_two_right, ← hsum, sum_image (fun _ _ _ _ heq ↦ hinj heq)]
    have hmem0 : f i₀ ∈ S \ range t :=
      mem_sdiff.mpr ⟨mem_image_of_mem f (mem_univ _), by simp [hi₀]⟩
    have hcard_diff : (range t \ S).card = (S \ range t).card := by
      have h1 := card_sdiff_add_card_inter (range t) S
      have h2 := card_sdiff_add_card_inter S (range t)
      rw [card_range, inter_comm] at h1; rw [hcardS] at h2; omega
    have hne : (range t \ S).Nonempty :=
      card_pos.mp (by rw [hcard_diff]; exact card_pos.mpr ⟨f i₀, hmem0⟩)
    have hlt_sum : ∑ x ∈ range t \ S, x < (S \ range t).card * t := by
      rw [← hcard_diff]; simpa using sum_lt_sum_of_nonempty hne
        (fun x hx ↦ mem_range.mp (mem_sdiff.mp hx).1)
    have hle_sum : (S \ range t).card * t ≤ ∑ x ∈ S \ range t, x := by
      simpa using sum_le_sum fun x hx ↦ not_lt.mp (mt mem_range.mpr (mem_sdiff.mp hx).2)
    have hsplitR : ∑ x ∈ range t \ S, x + ∑ x ∈ range t ∩ S, x = ∑ x ∈ range t, x := by
      rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    have hsplitS : ∑ x ∈ S \ range t, x + ∑ x ∈ S ∩ range t, x = ∑ x ∈ S, x := by
      rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    rw [inter_comm] at hsplitR; omega
  exact ⟨Equiv.ofBijective (fun i ↦ ⟨f i, hlt i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ hinj (congrArg Fin.val h)), fun _ ↦ rfl⟩

private theorem det_choose_matrix (t : ℕ) (m : Fin t → ℤ) :
    Matrix.det (Matrix.of fun j s : Fin t ↦ Ring.choose (m s : ℂ) j.val) =
      (∏ j : Fin t, ((j.val.factorial : ℂ)⁻¹)) *
        Matrix.det (Matrix.vandermonde fun s : Fin t ↦ (m s : ℂ)) := by
  let P : Matrix (Fin t) (Fin t) ℂ :=
    Matrix.of fun j s : Fin t ↦ (descPochhammer ℂ j.val).eval (m s : ℂ)
  have hrow : Matrix.of (fun j s : Fin t ↦ Ring.choose (m s : ℂ) j.val) =
      Matrix.of fun j s : Fin t ↦ ((j.val.factorial : ℂ)⁻¹) * P j s := by
    ext j s; simp only [Matrix.of_apply, P, Ring.choose_eq_smul, smul_eq_mul]; congr 1
    rw [← Polynomial.aeval_eq_smeval (R := ℤ) (S := ℂ)]
    have hmap : Polynomial.map (algebraMap ℤ ℂ) (descPochhammer ℤ j.val) =
        descPochhammer ℂ j.val := by
      induction j.val with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.map_mul, ih,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast]
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
  rw [hrow, Matrix.det_mul_column]; congr 1
  have hmonic : ∀ k : ℕ, (descPochhammer ℂ k).Monic := fun k ↦ by
    induction k with
    | zero => simp [Polynomial.monic_one]
    | succ k ih => rw [descPochhammer_succ_right]; exact ih.mul (Polynomial.monic_X_sub_C _)
  rw [← Matrix.det_transpose P]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun s : Fin t ↦ (m s : ℂ))
    (fun j : Fin t ↦ descPochhammer ℂ j.val) (fun j ↦ descPochhammer_natDegree ℂ j.val)
    (fun j ↦ hmonic j.val)).symm

private theorem det_vandermonde_fin_nat (t : ℕ) :
    Matrix.det (Matrix.vandermonde fun r : Fin t ↦ (r.val : ℂ)) =
      ∏ i : Fin t, (i.val.factorial : ℂ) := by
  rcases t with _ | n
  · simp
  · rw [Matrix.det_vandermonde_id_eq_superFactorial n]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih, Nat.superFactorial_succ]; push_cast; ring

private theorem coeff_shiftHom_theta_term {t : ℕ} (d : Fin t → ℤ) :
    coeff (t.choose 2) (shiftHom t (∑ σ : Perm (Fin t),
        (Perm.sign σ : ℂ) • zMon (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u)))) =
      (∏ s : Fin t, ∏ u ∈ Ioi s, ((u.val : ℂ) - (s.val : ℂ))) * dysonVandermonde (K := ℂ) t d := by
  let m : Fin t → ℤ := fun s ↦ (s.val : ℤ) + (t : ℤ) * d s; rw [map_sum, map_sum]
  have hterm : ∀ σ : Perm (Fin t), coeff (t.choose 2)
      (shiftHom t ((Perm.sign σ : ℂ) • zMon (fun u ↦ m (σ.symm u)))) =
      ∑ l ∈ finsuppAntidiag (univ : Finset (Fin t)) (t.choose 2), (∏ r : Fin t, (r.val : ℂ) ^
          (l r)) *
        ((Perm.sign σ : ℂ) * ∏ r : Fin t, Ring.choose (m (σ.symm r) : ℂ) (l r)) := by
    intro σ; rw [map_smul, map_smul, shiftHom_zMon, PowerSeries.coeff_prod, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    have hprod : ∏ r : Fin t, coeff (l r) (binomSer (r.val : ℂ) (m (σ.symm r))) =
        (∏ r : Fin t, (r.val : ℂ) ^ (l r)) * ∏ r : Fin t, Ring.choose (m (σ.symm r) : ℂ) (l r) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun r _ ↦ by rw [binomSer, PowerSeries.coeff_mk, mul_comm]
    rw [hprod]; ring
  rw [sum_congr rfl fun σ _ ↦ hterm σ, sum_comm]
  have hinner : ∀ l ∈ finsuppAntidiag (univ : Finset (Fin t)) (t.choose 2),
      ∑ σ : Perm (Fin t), (∏ r : Fin t, (r.val : ℂ) ^ (l r)) *
        ((Perm.sign σ : ℂ) * ∏ r : Fin t, Ring.choose (m (σ.symm r) : ℂ) (l r)) =
      (∏ r : Fin t, (r.val : ℂ) ^ (l r)) *
        Matrix.det (Matrix.of fun r s : Fin t ↦ Ring.choose (m s : ℂ) (l r)) := fun l _ ↦ by
    rw [← mul_sum]; congr 1; rw [Matrix.det_apply']; refine sum_congr rfl fun σ _ ↦ ?_
    congr 1; rw [← Equiv.prod_comp σ]; exact prod_congr rfl fun i _ ↦ by simp
  rw [sum_congr rfl hinner]
  let φ : Perm (Fin t) → (Fin t →₀ ℕ) := fun τ ↦ Finsupp.equivFunOnFinite.symm fun r ↦ (τ r).val
  have hφ_mem : ∀ τ : Perm (Fin t),
      φ τ ∈ finsuppAntidiag (univ : Finset (Fin t)) (t.choose 2) := fun τ ↦ by
    rw [mem_finsuppAntidiag]; refine ⟨?_, subset_univ _⟩; change ∑ r : Fin t, (τ r).val = t.choose 2
    rw [Equiv.sum_comp τ (fun r : Fin t ↦ r.val), Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) t,
      sum_range_id, Nat.choose_two_right]
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Equiv.ext fun r ↦ Fin.ext
    (by simpa [φ] using congrArg (fun f : Fin t →₀ ℕ ↦ f r) h)
  have hsum_perm : ∑ l ∈ finsuppAntidiag (univ : Finset (Fin t)) (t.choose 2),
      (∏ r : Fin t, (r.val : ℂ) ^ (l r)) *
        Matrix.det (Matrix.of fun r s : Fin t ↦ Ring.choose (m s : ℂ) (l r)) =
      ∑ τ : Perm (Fin t), (∏ r : Fin t, (r.val : ℂ) ^ (τ r).val) *
        Matrix.det (Matrix.of fun r s : Fin t ↦ Ring.choose (m s : ℂ) (τ r).val) := by
    rw [← sum_subset (image_subset_iff.mpr fun τ _ ↦ hφ_mem τ)]
    · rw [sum_image (fun _ _ _ _ h ↦ hφ_inj h)]; exact sum_congr rfl fun τ _ ↦ by simp [φ]
    · intro l hl hnotmem
      have hnotinj : ¬ Function.Injective (fun r : Fin t ↦ l r) := fun hinj ↦ by
        obtain ⟨τ, hτ⟩ := injective_sum_eq_choose_two hinj (mem_finsuppAntidiag.mp hl).1
        exact hnotmem (mem_image.mpr ⟨τ, mem_univ _, Finsupp.ext fun r ↦ (hτ r).symm⟩)
      unfold Function.Injective at hnotinj; push Not at hnotinj
      obtain ⟨r₁, r₂, heq, hne⟩ := hnotinj
      rw [Matrix.det_zero_of_row_eq hne (funext fun s ↦ by simp [heq]), mul_zero]
  rw [hsum_perm]
  let Cmat : Matrix (Fin t) (Fin t) ℂ := Matrix.of fun j s : Fin t ↦ Ring.choose (m s : ℂ) j.val
  have hperm_det : ∀ τ : Perm (Fin t),
      Matrix.det (Matrix.of fun r s : Fin t ↦ Ring.choose (m s : ℂ) (τ r).val) =
        (Perm.sign τ : ℂ) * Cmat.det := fun τ ↦ Matrix.det_permute τ Cmat
  rw [sum_congr rfl fun τ _ ↦ by rw [hperm_det τ]]
  have hpull : ∑ τ : Perm (Fin t),
      (∏ r : Fin t, (r.val : ℂ) ^ (τ r).val) * ((Perm.sign τ : ℂ) * Cmat.det) =
      Matrix.det (Matrix.vandermonde fun r : Fin t ↦ (r.val : ℂ)) * Cmat.det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde fun r : Fin t ↦ (r.val : ℂ))]
    conv_rhs => arg 1; rw [Matrix.det_apply']
    rw [sum_mul]; refine sum_congr rfl fun τ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]; ring
  rw [hpull]
  change Matrix.det (Matrix.vandermonde fun r : Fin t ↦ (r.val : ℂ)) *
    Matrix.det (Matrix.of fun j s : Fin t ↦ Ring.choose (m s : ℂ) j.val) = _
  rw [det_choose_matrix, det_vandermonde_fin_nat, ← mul_assoc, ← prod_mul_distrib,
    prod_eq_one fun i _ ↦ mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    one_mul, Matrix.det_vandermonde, dysonVandermonde_def]
  have hIoi_eq : ∀ s : Fin t, Ioi s = univ.filter (s < ·) := fun s ↦ by ext u; simp
  simp_rw [← hIoi_eq]; conv_rhs => rw [← prod_mul_distrib]
  refine prod_congr rfl fun s _ ↦ ?_; conv_rhs => rw [← prod_mul_distrib]
  refine prod_congr rfl fun u hu ↦ ?_
  have hne : (u.val : ℂ) - (s.val : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.lt_def.mp (mem_Ioi.mp hu)).ne')
  change ((m u : ℂ) - (m s : ℂ)) =
    ((u.val : ℂ) - (s.val : ℂ)) * (((m u : ℂ) - (m s : ℂ)) / ((u.val : ℂ) - (s.val : ℂ)))
  rw [mul_div_cancel₀ _ hne]

private theorem dyson_coeff_eq_complex {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    coeff n (PowerSeries.pentagonalSeries ℂ ^ (t ^ 2 - 1)) =
      ∑ d ∈ dysonFiber t n, dysonVandermonde (K := ℂ) t d := by
  have h := congrArg (fun f : (LaurentRing t)⟦X⟧ ↦ coeff (t.choose 2) (shiftHom t (coeff n f)))
    (macdonald_aHat_eq ht)
  rw [coeff_shiftHom_macdonaldProduct, coeff_macdonaldTheta, map_sum, map_sum] at h
  change _ =
      ∑ d ∈ dysonFiber t n,
        coeff (t.choose 2) (shiftHom t (∑ σ : Perm (Fin t),
          (Perm.sign σ : ℂ) • zMon (fun u ↦ ((σ.symm u).val : ℤ) + (t : ℤ) * d (σ.symm u)))) at h
  rw [sum_congr rfl fun d _ ↦ coeff_shiftHom_theta_term d, ← mul_sum] at h
  have hne : ∏ s : Fin t, ∏ u ∈ Ioi s, ((u.val : ℂ) - (s.val : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun s _ ↦ prod_ne_zero_iff.mpr fun u hu ↦
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (mem_Ioi.mp hu).ne'))
  exact mul_left_cancel₀ hne h

private theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (PowerSeries.pentagonalSeries R) = PowerSeries.pentagonalSeries S := by
  rw [pentagonalSeries_eq_qPochhammerInfSeries, pentagonalSeries_eq_qPochhammerInfSeries,
    PowerSeries.map_qPochhammerInfSeries, PowerSeries.map_X]

private theorem dyson_coeff_eq_rat {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    coeff n (PowerSeries.pentagonalSeries ℚ ^ (t ^ 2 - 1)) =
      ∑ d ∈ dysonFiber t n, dysonVandermonde (K := ℚ) t d := by
  apply Rat.cast_injective (α := ℂ)
  have hmap : ((coeff n (PowerSeries.pentagonalSeries ℚ ^ (t ^ 2 - 1)) : ℚ) : ℂ) =
      coeff n (PowerSeries.pentagonalSeries ℂ ^ (t ^ 2 - 1)) := by
    change (Rat.castHom ℂ) (coeff n (PowerSeries.pentagonalSeries ℚ ^ (t ^ 2 - 1))) = _
    rw [← PowerSeries.coeff_map, map_pow, map_pentagonalSeries]
  rw [hmap, dyson_coeff_eq_complex ht n, Rat.cast_sum]
  exact sum_congr rfl fun d _ ↦ (map_dysonVandermonde (Rat.castHom ℂ) t d).symm
end DysonSpecialization

/-- **Dyson's identity (coefficient form)**: for every integer $t \ge 1$, every $n \in \mathbb{N}$,
and any field `K` of characteristic zero, the $n$-th coefficient of $(X; X)_\infty^{t^2 - 1}$ equals
the sum of `YoungDiagram.dysonVandermonde` over the zero-sum fiber `YoungDiagram.dysonFiber t n`. -/
theorem dyson_coeff_eq {K : Type*} [Field K] [CharZero K] {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.pentagonalSeries K ^ (t ^ 2 - 1)) =
      ∑ d ∈ dysonFiber t n, dysonVandermonde (K := K) t d := by
  have h := congrArg (Rat.castHom K) (dyson_coeff_eq_rat ht n)
  rw [← PowerSeries.coeff_map, map_pow, map_pentagonalSeries, map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun d _ ↦ map_dysonVandermonde (Rat.castHom K) t d)

/-- **Dyson's identity (power-series form)**: for every $t \ge 1$ and any characteristic-zero field
`K`, the $(t^2 - 1)$-st power of Euler's pentagonal series expands over zero-sum integer $t$-tuples
weighted by `YoungDiagram.dysonVandermonde`. -/
theorem dyson_powerSeries_eq {K : Type*} [Field K] [CharZero K] {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries.pentagonalSeries K ^ (t ^ 2 - 1) =
      PowerSeries.mk fun n ↦ ∑ d ∈ dysonFiber t n, dysonVandermonde (K := K) t d := by
  ext n; rw [PowerSeries.coeff_mk, dyson_coeff_eq ht n]

/-- **Dyson's identity in $q$-Pochhammer form**: for every $t \ge 1$ and any characteristic-zero
field `K`, `(X; X)_\infty^{t^2 - 1}` equals the Dyson Vandermonde power series. -/
theorem dyson_qPochhammer_eq {K : Type*} [Field K] [CharZero K] {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries.qPochhammerInfSeries (PowerSeries.X : K⟦X⟧) 1 ^ (t ^ 2 - 1) =
      PowerSeries.mk fun n ↦ ∑ d ∈ dysonFiber t n, dysonVandermonde (K := K) t d := by
  rw [← pentagonalSeries_eq_qPochhammerInfSeries, dyson_powerSeries_eq ht]

/-- **Dyson–Han $t$-core hook-product identity**: for every $t \ge 1$ and any characteristic-zero
field `K`, the coefficient of $X^n$ in $(X; X)_\infty^{t^2 - 1}$ equals the sum over all partitions
$p$ of $n$ of $\prod_{c \in \mu(p)} (1 - t^2 / h(c)^2)$ (where non-$t$-cores contribute `0`). -/
theorem dyson_core_coeff_eq {K : Type*} [Field K] [CharZero K] {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.pentagonalSeries K ^ (t ^ 2 - 1)) =
      ∑ p : n.Partition,
        ∏ c ∈ (YoungDiagram.ofPartition p).cells,
          (1 - (t : K) ^ 2 / ((YoungDiagram.ofPartition p).hookLength c : K) ^ 2) := by
  rw [dyson_coeff_eq ht n, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : n.Partition ↦ (YoungDiagram.ofPartition p).IsCore t)]
  rw [Finset.sum_eq_zero fun p hp ↦
    prod_one_sub_sq_div_hookLength_sq_of_not_isCore ht (Finset.mem_filter.mp hp).2, add_zero,
    Finset.sum_congr rfl fun p hp ↦
      prod_one_sub_sq_div_hookLength_sq_eq_dysonVandermonde ht (Finset.mem_filter.mp hp).2]
  let e2 : {π : n.Partition // π.IsCore t} ≃
      {p : n.Partition // p ∈ Finset.univ.filter fun p : n.Partition ↦
        (YoungDiagram.ofPartition p).IsCore t} :=
    Equiv.subtypeEquivRight fun p ↦ by simp [Nat.Partition.isCore_iff]
  let e := ((dysonFiberEquivCore ht n).trans (coreCardEquivPartition t n)).trans e2
  rw [← Finset.sum_coe_sort (dysonFiber t n),
    ← Finset.sum_coe_sort (Finset.univ.filter fun p : n.Partition ↦
      (YoungDiagram.ofPartition p).IsCore t)]
  symm; refine Fintype.sum_equiv e.symm _ _ fun p ↦ ?_
  dsimp only [e, e2, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply]
  rw [coe_dysonFiberEquivCore_symm_apply, coreCardEquivPartition_symm_apply_val]

/-- **Dyson–Han $t$-core power-series identity**: power-series form of
`YoungDiagram.dyson_core_coeff_eq`. -/
theorem dyson_core_powerSeries_eq {K : Type*} [Field K] [CharZero K] {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries.pentagonalSeries K ^ (t ^ 2 - 1) =
      PowerSeries.mk fun n ↦ ∑ p : n.Partition,
        ∏ c ∈ (YoungDiagram.ofPartition p).cells,
          (1 - (t : K) ^ 2 / ((YoungDiagram.ofPartition p).hookLength c : K) ^ 2) := by
  ext n; rw [PowerSeries.coeff_mk, dyson_core_coeff_eq ht n]

/-- Concrete witness at $t = 1$: `dyson_powerSeries_eq` specializes to the constant series `1`. -/
theorem dyson_powerSeries_one {K : Type*} [Field K] [CharZero K] :
    (PowerSeries.mk fun n ↦ ∑ d ∈ dysonFiber 1 n, dysonVandermonde (K := K) 1 d) = 1 := by
  rw [← dyson_powerSeries_eq (K := K) (t := 1) le_rfl]; norm_num

private theorem two_mul_ediv_two_mul_sub_one_local (x : ℤ) :
    2 * (x * (x - 1) / 2) = x * (x - 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
    rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  · obtain ⟨k, hk⟩ : 2 ∣ x - 1 := Int.dvd_of_emod_eq_zero (by omega)
    rw [show x = 2 * k + 1 by omega, show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k)
      by ring, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- Concrete witness at $t = 2, n = 3$: the $X^3$ coefficient of $(X; X)_\infty^3$ equals `5`
(coming from the unique zero-sum charge `![-1, 1]` of Dyson weight `3`). -/
theorem dyson_coeff_two_three {K : Type*} [Field K] [CharZero K] :
    PowerSeries.coeff 3 (PowerSeries.pentagonalSeries K ^ 3) = 5 := by
  have h1 := dyson_coeff_eq (K := K) (t := 2) (by decide) 3
  norm_num at h1; rw [h1]
  let d₀ : Fin 2 → ℤ := ![-1, 1]
  have hfib : dysonFiber 2 3 = {d₀} := by
    ext d; rw [mem_dysonFiber, Finset.mem_singleton]
    refine ⟨fun ⟨hsum, hw⟩ ↦ ?_,
      fun h ↦ h ▸ ⟨by decide, by rw [dysonWeight_def, Fin.sum_univ_two]; simp [d₀]⟩⟩
    rw [Fin.sum_univ_two] at hsum; rw [dysonWeight_def, Fin.sum_univ_two] at hw; norm_num at hw
    have hd1 : d 1 = -d 0 := by omega
    rw [two_mul_ediv_two_mul_sub_one_local (d 0), two_mul_ediv_two_mul_sub_one_local (d 1),
      hd1] at hw
    have hfac : (d 0 + 1) * (2 * d 0 - 3) = 0 := by linear_combination hw
    have hd0 : d 0 = -1 := by rcases mul_eq_zero.mp hfac with h | h <;> omega
    ext i; fin_cases i <;> simp [d₀] <;> omega
  rw [hfib, Finset.sum_singleton, dysonVandermonde_def, Fin.prod_univ_two,
    show (Finset.univ.filter (0 < ·) : Finset (Fin 2)) = {1} by decide,
    show (Finset.univ.filter (1 < ·) : Finset (Fin 2)) = ∅ by decide,
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp [d₀]; norm_num

end YoungDiagram

end
