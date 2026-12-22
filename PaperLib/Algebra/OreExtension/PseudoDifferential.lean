/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Derivation.Lie
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import PaperLib.Algebra.OreExtension.Basic

import Mathlib.RingTheory.Binomial
import TauCeti.RingTheory.Derivation.Basic

/-!
# Pseudo-Differential Operators over a Commutative Derivation Ring

This module constructs the noncommutative associative ring `PseudoDifferential.PseudoDiffOp D` of
formal pseudo-differential operators
`P = ∑_{n ≤ N} a_n D^n`
over an arbitrary commutative `R`-algebra `A` equipped with an `R`-derivation
`D : Derivation R A A`, backed canonically by `LaurentSeries A` (`HahnSeries ℤ A`) in `D⁻¹` and
extending the differential operator Ore extension
`TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation`.

1. **Carrier, coefficients, and generalized Leibniz multiplication**:
   `PseudoDiffOp D` wraps `toLaurent : LaurentSeries A` with `P.coeff n := P.toLaurent.coeff (-n)`
   (so finite Laurent order in `D⁻¹` gives finite differential order `P.upperBound` in `D`).
   Multiplication uses `Ring.choose m j • (P.coeff m * D^[j] (Q.coeff n))` (`BinomialRing ℤ`),
   avoiding any `[Algebra ℚ A]` hypothesis for ring axioms, together with the top-degree
   anti-commutator uniqueness criterion `eq_zero_of_mul_add_mul_eq_zero`.
2. **Canonical Ore-extension embedding and spectral splitting**:
   `toPseudoDiffOp : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation →ₐ[R]
     PseudoDiffOp D`
   is an injective `R`-algebra homomorphism; `posPart`, `posPartOp`, and `negPartOp` split any
   pseudo-differential operator cleanly into its differential part (`n ≥ 0`) and negative-order
   tail (`n < 0`).

## Main declarations

* `PseudoDifferential.PseudoDiffOp`, `PseudoDifferential.PseudoDiffOp.toLaurent_ofLaurent`,
  `PseudoDifferential.PseudoDiffOp.coeff`, `PseudoDifferential.PseudoDiffOp.upperBound`,
  `PseudoDifferential.instRing`, `PseudoDifferential.instAlgebra`, `PseudoDifferential.C`,
  `PseudoDifferential.CAlgHom`, `PseudoDifferential.dPow`, `PseudoDifferential.d`,
  `PseudoDifferential.d_mul_C`, `PseudoDifferential.coeff_mul_eq_sum`,
  `PseudoDifferential.eq_zero_of_mul_add_mul_eq_zero`.
* `PseudoDifferential.toPseudoDiffOp`, `PseudoDifferential.toPseudoDiffOp_injective`,
  `PseudoDifferential.posPart`, `PseudoDifferential.posPartOp`, `PseudoDifferential.negPartOp`,
  `PseudoDifferential.posPartOp_add_negPartOp`.

## References

* Matteo Casati, Danda Zhang, *Multidimensional Integrable Deformations of Integrable PDEs*,
  arXiv:2305.08449 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PseudoDifferential

open HahnSeries

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A}

/-- Formal pseudo-differential operators `P = ∑_{n ≤ N} a_n D^n` over a commutative
`R`-algebra `A` equipped with an `R`-derivation `D : Derivation R A A`, backed by
`LaurentSeries A` in the formal inverse `D⁻¹`. -/
structure PseudoDiffOp (D : Derivation R A A) where ofLaurent ::
  /-- Underlying Laurent series in `D⁻¹`. -/
  toLaurent : LaurentSeries A

namespace PseudoDiffOp

/-- Explicit projection formula for `PseudoDiffOp.toLaurent`. -/
theorem toLaurent_ofLaurent (f : LaurentSeries A) :
    (ofLaurent (D := D) f).toLaurent = f :=
  rfl

/-- `PseudoDiffOp.toLaurent` is injective. -/
theorem toLaurent_injective : Function.Injective (toLaurent (D := D)) := by
  rintro ⟨f⟩ ⟨g⟩ h
  cases h
  rfl

/-- Coefficient of `D^n` in a pseudo-differential operator `P` for `n : ℤ`. -/
@[expose] def coeff (P : PseudoDiffOp D) (n : ℤ) : A :=
  P.toLaurent.coeff (-n)

/-- Explicit definition of `PseudoDiffOp.coeff`. -/
theorem coeff_def (P : PseudoDiffOp D) (n : ℤ) :
    P.coeff n = P.toLaurent.coeff (-n) :=
  rfl

/-- Upper bound on the differential order of `P`: all coefficients above `P.upperBound` vanish. -/
@[expose] noncomputable def upperBound (P : PseudoDiffOp D) : ℤ :=
  -P.toLaurent.order

/-- Explicit definition of `PseudoDiffOp.upperBound`. -/
theorem upperBound_def (P : PseudoDiffOp D) :
    P.upperBound = -P.toLaurent.order :=
  rfl

/-- Every coefficient strictly above `P.upperBound` vanishes. -/
theorem coeff_eq_zero_of_upperBound_lt {P : PseudoDiffOp D} {n : ℤ}
    (hn : P.upperBound < n) : P.coeff n = 0 := by
  rw [coeff_def]
  exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [upperBound_def] at hn; omega)

/-- Extensionality for pseudo-differential operators via their `ℤ`-indexed coefficients. -/
@[ext]
theorem ext {P Q : PseudoDiffOp D} (h : ∀ n : ℤ, P.coeff n = Q.coeff n) : P = Q := by
  apply toLaurent_injective
  ext w
  simpa [coeff_def] using h (-w)

end PseudoDiffOp

open PseudoDiffOp

instance instZero : Zero (PseudoDiffOp D) :=
  ⟨⟨0⟩⟩

instance instInhabited : Inhabited (PseudoDiffOp D) :=
  ⟨0⟩

instance instAdd : Add (PseudoDiffOp D) :=
  ⟨fun P Q ↦ ⟨P.toLaurent + Q.toLaurent⟩⟩

instance instNeg : Neg (PseudoDiffOp D) :=
  ⟨fun P ↦ ⟨-P.toLaurent⟩⟩

instance instSub : Sub (PseudoDiffOp D) :=
  ⟨fun P Q ↦ ⟨P.toLaurent - Q.toLaurent⟩⟩

instance instSMulZeroClass {S : Type*} [SMulZeroClass S A] :
    SMulZeroClass S (PseudoDiffOp D) where
  smul s P := ⟨s • P.toLaurent⟩
  smul_zero s := toLaurent_injective (smul_zero s)

@[simp]
theorem toLaurent_zero : (0 : PseudoDiffOp D).toLaurent = 0 :=
  rfl

@[simp]
theorem toLaurent_add (P Q : PseudoDiffOp D) :
    (P + Q).toLaurent = P.toLaurent + Q.toLaurent :=
  rfl

@[simp]
theorem toLaurent_neg (P : PseudoDiffOp D) : (-P).toLaurent = -P.toLaurent :=
  rfl

@[simp]
theorem toLaurent_sub (P Q : PseudoDiffOp D) :
    (P - Q).toLaurent = P.toLaurent - Q.toLaurent :=
  rfl

@[simp]
theorem toLaurent_smul {S : Type*} [SMulZeroClass S A] (s : S) (P : PseudoDiffOp D) :
    (s • P).toLaurent = s • P.toLaurent :=
  rfl

@[simp]
theorem coeff_zero (n : ℤ) : (0 : PseudoDiffOp D).coeff n = 0 :=
  rfl

@[simp]
theorem coeff_add (P Q : PseudoDiffOp D) (n : ℤ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n :=
  HahnSeries.coeff_add

@[simp]
theorem coeff_neg (P : PseudoDiffOp D) (n : ℤ) : (-P).coeff n = -P.coeff n :=
  HahnSeries.coeff_neg

@[simp]
theorem coeff_sub (P Q : PseudoDiffOp D) (n : ℤ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n :=
  HahnSeries.coeff_sub

@[simp]
theorem coeff_smul {S : Type*} [SMulZeroClass S A] (s : S) (P : PseudoDiffOp D) (n : ℤ) :
    (s • P).coeff n = s • P.coeff n :=
  HahnSeries.coeff_smul

instance instAddCommGroup : AddCommGroup (PseudoDiffOp D) :=
  toLaurent_injective.addCommGroup toLaurent toLaurent_zero toLaurent_add
    toLaurent_neg toLaurent_sub (fun P n ↦ toLaurent_smul n P)
    (fun P z ↦ toLaurent_smul z P)

instance instModule {S : Type*} [Semiring S] [Module S A] :
    Module S (PseudoDiffOp D) :=
  Function.Injective.module S
    { toFun := toLaurent
      map_zero' := toLaurent_zero
      map_add' := toLaurent_add }
    toLaurent_injective toLaurent_smul

instance instSMulCommClass {S₁ S₂ : Type*} [SMulZeroClass S₁ A] [SMulZeroClass S₂ A]
    [SMulCommClass S₁ S₂ A] : SMulCommClass S₁ S₂ (PseudoDiffOp D) where
  smul_comm s₁ s₂ P := by ext n; simp [smul_comm]

instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMulZeroClass S₁ A]
    [SMulZeroClass S₂ A] [IsScalarTower S₁ S₂ A] :
    IsScalarTower S₁ S₂ (PseudoDiffOp D) where
  smul_assoc s₁ s₂ P := by ext n; simp [smul_assoc]

@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → PseudoDiffOp D) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- If `P ≠ 0`, its leading coefficient at `P.upperBound` is nonzero. -/
theorem coeff_upperBound_ne_zero {P : PseudoDiffOp D} (hP : P ≠ 0) :
    P.coeff P.upperBound ≠ 0 := by
  rw [coeff_def, upperBound_def, neg_neg]
  intro h0
  apply hP
  apply toLaurent_injective
  exact HahnSeries.coeff_order_eq_zero.mp h0

/-- If `∀ n > m, P.coeff n = 0` and `P.coeff m ≠ 0`, then `P.upperBound = m`. -/
theorem upperBound_eq_of_coeff_ne_zero {P : PseudoDiffOp D} {m : ℤ}
    (hm : P.coeff m ≠ 0) (htop : ∀ n, m < n → P.coeff n = 0) :
    P.upperBound = m := by
  have hP0 : P.toLaurent ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (by simpa [coeff_def] using hm)
  have hle : P.toLaurent.order ≤ -m :=
    HahnSeries.order_le_of_coeff_ne_zero (by simpa [coeff_def] using hm)
  have hge : -m ≤ P.toLaurent.order := by
    refine (HahnSeries.le_order_iff_forall hP0).mpr fun j hj ↦ ?_
    have hgt : m < -j := by omega
    simpa [coeff_def] using htop (-j) hgt
  rw [upperBound_def]
  omega

end

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A}

noncomputable instance instOne : One (PseudoDiffOp D) :=
  ⟨⟨1⟩⟩

noncomputable instance instMul : Mul (PseudoDiffOp D) where
  mul P Q :=
    ⟨HahnSeries.ofSuppBddBelow
      (fun w ↦
        ∑ u ∈ Finset.Icc P.toLaurent.order (w - Q.toLaurent.order),
          ∑ v ∈ Finset.Icc Q.toLaurent.order (w - u),
            Ring.choose (-u) (w - u - v).toNat •
              (P.toLaurent.coeff u *
                (D : A → A)^[(w - u - v).toNat] (Q.toLaurent.coeff v)))
      ⟨P.toLaurent.order + Q.toLaurent.order, fun w hw ↦ by
        by_contra hlt
        push Not at hlt
        have hle : w - Q.toLaurent.order < P.toLaurent.order := by omega
        exact hw (by simp [Finset.Icc_eq_empty_of_lt hle])⟩⟩

@[simp]
theorem toLaurent_one : (1 : PseudoDiffOp D).toLaurent = 1 :=
  rfl

theorem coeff_one (n : ℤ) : (1 : PseudoDiffOp D).coeff n = if n = 0 then 1 else 0 := by
  rw [PseudoDiffOp.coeff_def, toLaurent_one, HahnSeries.coeff_one]
  simp [neg_eq_zero]

private theorem iterate_deriv_zero (D : Derivation R A A) (k : ℕ) :
    (D : A → A)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

private theorem iterate_deriv_add (D : Derivation R A A) (k : ℕ) (a b : A) :
    (D : A → A)^[k] (a + b) = (D : A → A)^[k] a + (D : A → A)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_add]

private theorem iterate_deriv_neg (D : Derivation R A A) (k : ℕ) (a : A) :
    (D : A → A)^[k] (-a) = -(D : A → A)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_neg]

private theorem iterate_deriv_zsmul (D : Derivation R A A) (k : ℕ) (z : ℤ) (a : A) :
    (D : A → A)^[k] (z • a) = z • (D : A → A)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_zsmul,
      ← Function.iterate_succ_apply' (D : A → A) k a]

private theorem iterate_deriv_smul (D : Derivation R A A) (k : ℕ) (s : R) (a : A) :
    (D : A → A)^[k] (s • a) = s • (D : A → A)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

private theorem iterate_deriv_algebraMap (D : Derivation R A A) {k : ℕ} (hk : 0 < k) (r : R) :
    (D : A → A)^[k] (algebraMap R A r) = 0 := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    rw [Function.iterate_succ_apply, D.map_algebraMap, iterate_deriv_zero]

private theorem iterate_deriv_one (D : Derivation R A A) {k : ℕ} (hk : 0 < k) :
    (D : A → A)^[k] (1 : A) = 0 := by
  simpa using iterate_deriv_algebraMap D hk 1

private theorem coeff_mul_raw (P Q : PseudoDiffOp D) (r : ℤ) :
    (P * Q).coeff r =
      ∑ u ∈ Finset.Icc P.toLaurent.order (-r - Q.toLaurent.order),
        ∑ v ∈ Finset.Icc Q.toLaurent.order (-r - u),
          Ring.choose (-u) (-r - u - v).toNat •
            (P.toLaurent.coeff u *
              (D : A → A)^[(-r - u - v).toNat] (Q.toLaurent.coeff v)) := by
  rw [PseudoDiffOp.coeff_def]
  dsimp only [HMul.hMul, Mul.mul]
  exact congrFun HahnSeries.coeff_ofSuppBddBelow (-r)

private noncomputable def mulBoxTerm (D : Derivation R A A) (P Q : PseudoDiffOp D)
    (r : ℤ) (mn : ℤ × ℤ) : A :=
  Ring.choose mn.1 (mn.1 + mn.2 - r).toNat •
    (P.coeff mn.1 * (D : A → A)^[(mn.1 + mn.2 - r).toNat] (Q.coeff mn.2))

private theorem mulBoxTerm_eq_zero_of_coeff_left {P Q : PseudoDiffOp D} {r : ℤ} {mn : ℤ × ℤ}
    (h : P.coeff mn.1 = 0) : mulBoxTerm D P Q r mn = 0 := by
  simp [mulBoxTerm, h]

private theorem mulBoxTerm_eq_zero_of_coeff_right {P Q : PseudoDiffOp D} {r : ℤ} {mn : ℤ × ℤ}
    (h : Q.coeff mn.2 = 0) : mulBoxTerm D P Q r mn = 0 := by
  simp [mulBoxTerm, h]

private theorem coeff_mul_eq_filter_upperBound (P Q : PseudoDiffOp D) (r : ℤ) :
    (P * Q).coeff r =
      ∑ mn ∈ (Finset.Icc (r - Q.upperBound) P.upperBound ×ˢ
        Finset.Icc (r - P.upperBound) Q.upperBound).filter (fun mn ↦ r ≤ mn.1 + mn.2),
        mulBoxTerm D P Q r mn := by
  classical
  rw [coeff_mul_raw]
  have hprod :
      (∑ u ∈ Finset.Icc P.toLaurent.order (-r - Q.toLaurent.order),
        ∑ v ∈ Finset.Icc Q.toLaurent.order (-r - u),
          Ring.choose (-u) (-r - u - v).toNat •
            (P.toLaurent.coeff u *
              (D : A → A)^[(-r - u - v).toNat] (Q.toLaurent.coeff v))) =
        ∑ uv ∈ (Finset.Icc P.toLaurent.order (-r - Q.toLaurent.order) ×ˢ
          Finset.Icc Q.toLaurent.order (-r - P.toLaurent.order)).filter
            (fun uv ↦ uv.1 + uv.2 ≤ -r),
          mulBoxTerm D P Q r (-uv.1, -uv.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_ite]
    have hz :
        (∑ x ∈ (Finset.Icc Q.toLaurent.order (-r - P.toLaurent.order)).filter
          (fun v ↦ ¬ u + v ≤ -r), (0 : A)) = 0 :=
      Finset.sum_const_zero
    rw [hz, add_zero]
    have hflt :
        (Finset.Icc Q.toLaurent.order (-r - P.toLaurent.order)).filter (fun v ↦ u + v ≤ -r) =
          Finset.Icc Q.toLaurent.order (-r - u) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc]
      simp only [Finset.mem_Icc] at hu
      omega
    rw [hflt]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [mulBoxTerm, PseudoDiffOp.coeff_def, neg_neg]
    have hidx : -r - u - v = -u + -v - r := by omega
    rw [hidx]
  rw [hprod]
  refine Finset.sum_bij (fun uv _ ↦ (-uv.1, -uv.2)) ?_ ?_ ?_ ?_
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, PseudoDiffOp.upperBound_def]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  · intro a₁ _ a₂ _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro mn hmn
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      PseudoDiffOp.upperBound_def] at hmn
    refine ⟨(-mn.1, -mn.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  · intro uv _
    rfl

private theorem sum_filter_mulBoxTerm_eq_of_le {P Q : PseudoDiffOp D} {M₀ N₀ M₁ N₁ : ℤ}
    (hM : M₀ ≤ M₁) (hN : N₀ ≤ N₁)
    (hP : ∀ m, M₀ < m → P.coeff m = 0) (hQ : ∀ n, N₀ < n → Q.coeff n = 0) (r : ℤ) :
    ∑ mn ∈ (Finset.Icc (r - N₀) M₀ ×ˢ Finset.Icc (r - M₀) N₀).filter
        (fun mn ↦ r ≤ mn.1 + mn.2), mulBoxTerm D P Q r mn =
      ∑ mn ∈ (Finset.Icc (r - N₁) M₁ ×ˢ Finset.Icc (r - M₁) N₁).filter
        (fun mn ↦ r ≤ mn.1 + mn.2), mulBoxTerm D P Q r mn := by
  refine Finset.sum_subset ?_ ?_
  · intro mn hmn
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmn ⊢
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hmn.2⟩
  · intro mn hmn hnot
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_and, not_le] at hmn hnot
    by_cases hmgt : M₀ < mn.1
    · exact mulBoxTerm_eq_zero_of_coeff_left (hP mn.1 hmgt)
    · have hngt : N₀ < mn.2 := by
        by_contra hleN
        have hlt : mn.1 + mn.2 < r :=
          hnot ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        omega
      exact mulBoxTerm_eq_zero_of_coeff_right (hQ mn.2 hngt)

/-- Coefficient formula for `P * Q` with respect to any differential-order upper bounds `M, N`. -/
theorem coeff_mul_eq_sum {P Q : PseudoDiffOp D} {M N : ℤ}
    (hP : ∀ m, M < m → P.coeff m = 0) (hQ : ∀ n, N < n → Q.coeff n = 0) (r : ℤ) :
    (P * Q).coeff r =
      ∑ m ∈ Finset.Icc (r - N) M, ∑ n ∈ Finset.Icc (r - m) N,
        Ring.choose m (m + n - r).toNat •
          (P.coeff m * (D : A → A)^[(m + n - r).toNat] (Q.coeff n)) := by
  classical
  have hL := sum_filter_mulBoxTerm_eq_of_le (P := P) (Q := Q)
    (le_max_right M P.upperBound) (le_max_right N Q.upperBound)
    (fun m hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm)
    (fun n hn ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hn) r
  have hR := sum_filter_mulBoxTerm_eq_of_le (P := P) (Q := Q)
    (le_max_left M P.upperBound) (le_max_left N Q.upperBound) hP hQ r
  rw [coeff_mul_eq_filter_upperBound, hL, ← hR]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.sum_ite]
  have hzero :
      (∑ x ∈ (Finset.Icc (r - M) N).filter (fun n ↦ ¬ r ≤ m + n), (0 : A)) = 0 :=
    Finset.sum_const_zero
  rw [hzero, add_zero]
  have hfilter :
      (Finset.Icc (r - M) N).filter (fun n ↦ r ≤ m + n) = Finset.Icc (r - m) N := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    simp only [Finset.mem_Icc] at hm
    omega
  rw [hfilter]
  rfl

/-- If `P` has differential order `≤ M` and `Q` has differential order `≤ N`, then `(P * Q).coeff r`
vanishes for all `r > M + N`. -/
theorem coeff_mul_eq_zero_of_lt {P Q : PseudoDiffOp D} {M N r : ℤ}
    (hP : ∀ m, M < m → P.coeff m = 0) (hQ : ∀ n, N < n → Q.coeff n = 0) (hr : M + N < r) :
    (P * Q).coeff r = 0 := by
  rw [coeff_mul_eq_sum hP hQ]
  have hlt : M < r - N := by omega
  simp [Finset.Icc_eq_empty_of_lt hlt]

/-- Top-degree coefficient formula `(P * Q).coeff (M + N) = P.coeff M * Q.coeff N` for differential
order upper bounds `M, N`. -/
theorem coeff_mul_add_top {P Q : PseudoDiffOp D} {M N : ℤ}
    (hP : ∀ m, M < m → P.coeff m = 0) (hQ : ∀ n, N < n → Q.coeff n = 0) :
    (P * Q).coeff (M + N) = P.coeff M * Q.coeff N := by
  rw [coeff_mul_eq_sum hP hQ]
  have hm_eq : M + N - N = M := by omega
  have hn_eq : M + N - M = N := by omega
  simp [hm_eq, hn_eq]

/-- Rectangular-box variant of `coeff_mul_eq_sum`: for any bounds enclosing `[r - N, M]` and
`[r - M, N]`, `(P * Q).coeff r` is a non-dependent double sum with guard `r ≤ m + n`. -/
theorem coeff_mul_eq_sum_box {P Q : PseudoDiffOp D} {M₀ M₁ N₀ N₁ : ℤ}
    (hP : ∀ m, M₁ < m → P.coeff m = 0) (hQ : ∀ n, N₁ < n → Q.coeff n = 0)
    (r : ℤ) (hM₀ : M₀ ≤ r - N₁) (hM₁ : M₁ ≤ M₁) (hN₀ : N₀ ≤ r - M₁) :
    (P * Q).coeff r =
      ∑ m ∈ Finset.Icc M₀ M₁, ∑ n ∈ Finset.Icc N₀ N₁,
        if r ≤ m + n then
          Ring.choose m (m + n - r).toNat •
            (P.coeff m * (D : A → A)^[(m + n - r).toNat] (Q.coeff n))
        else 0 := by
  classical
  have _ := hM₁
  rw [coeff_mul_eq_sum hP hQ r]
  have outer : ∀ m ∈ Finset.Icc M₀ M₁,
      (if m ∈ Finset.Icc (r - N₁) M₁ then
        ∑ n ∈ Finset.Icc (r - m) N₁,
          Ring.choose m (m + n - r).toNat •
            (P.coeff m * (D : A → A)^[(m + n - r).toNat] (Q.coeff n))
      else 0) =
      ∑ n ∈ Finset.Icc N₀ N₁,
        if r ≤ m + n then
          Ring.choose m (m + n - r).toNat •
            (P.coeff m * (D : A → A)^[(m + n - r).toNat] (Q.coeff n))
        else 0 := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    split_ifs with hm_in
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · symm
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp only [Finset.mem_Icc] at hm_in hn
      simp [show ¬ r ≤ m + n by omega]
  rw [← Finset.sum_congr rfl outer]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private theorem coeff_mul_eq_sum_box_general {P Q : PseudoDiffOp D} {M M₀ M₁ N N₀ N₁ : ℤ}
    (hP : ∀ m, M < m → P.coeff m = 0) (hQ : ∀ n, N < n → Q.coeff n = 0) (r : ℤ)
    (hM₀ : M₀ ≤ r - N₁) (hM₁ : M ≤ M₁) (hN₀ : N₀ ≤ r - M₁) (hN₁ : N ≤ N₁) :
    (P * Q).coeff r =
      ∑ m ∈ Finset.Icc M₀ M₁, ∑ n ∈ Finset.Icc N₀ N₁,
        if r ≤ m + n then
          Ring.choose m (m + n - r).toNat •
            (P.coeff m * (D : A → A)^[(m + n - r).toNat] (Q.coeff n))
        else 0 := by
  have hP' : ∀ m, M₁ < m → P.coeff m = 0 := fun m hm ↦ hP m (by omega)
  have hQ' : ∀ n, N₁ < n → Q.coeff n = 0 := fun n hn ↦ hQ n (by omega)
  exact coeff_mul_eq_sum_box hP' hQ' r hM₀ (le_refl _) hN₀

private theorem iterate_deriv_sum {ι : Type*}
    (D : Derivation R A A) (k : ℕ) (s : Finset ι) (f : ι → A) :
    (D : A → A)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (D : A → A)^[k] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, iterate_deriv_add, Finset.sum_insert hi, ih]

private theorem iterate_deriv_ite
    (D : Derivation R A A) (k : ℕ) (P : Prop) [Decidable P] (a : A) :
    (D : A → A)^[k] (if P then a else 0) = if P then (D : A → A)^[k] a else 0 := by
  split_ifs
  · rfl
  · exact iterate_deriv_zero D k

private theorem choose_add_mul_choose_add (m n : ℤ) (a c : ℕ) :
    ∑ b ∈ Finset.range (c + 1),
      ((a + b).choose a : ℤ) * Ring.choose m (a + b) * Ring.choose n (c - b) =
      Ring.choose m a * Ring.choose (m - (a : ℤ) + n) c := by
  have hterm : ∀ b ∈ Finset.range (c + 1),
      ((a + b).choose a : ℤ) * Ring.choose m (a + b) * Ring.choose n (c - b) =
        Ring.choose m a * (Ring.choose (m - (a : ℤ)) b * Ring.choose n (c - b)) := by
    intro b _
    have h1 := Ring.choose_smul_choose m (n := a + b) (k := a) (Nat.le_add_right a b)
    rw [nsmul_eq_mul, Nat.add_sub_cancel_left] at h1
    rw [h1, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [Ring.add_choose_eq c (Commute.all (m - (a : ℤ)) n),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ Ring.choose (m - (a : ℤ)) x * Ring.choose n y)]

private theorem sum_antidiagonal_eq_sum_range_le {M : Type*} [AddCommMonoid M]
    {i B : ℕ} (hi : i ≤ B) (f : ℕ → ℕ → M) :
    ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal i, f ab.1 ab.2 =
      ∑ a ∈ Finset.range (B + 1), if a ≤ i then f a (i - a) else 0 := by
  have _ := hi
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ f x y), ← Finset.sum_filter]
  have hflt : (Finset.range (B + 1)).filter (fun a ↦ a ≤ i) = Finset.range (i + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt]

/-- Coefficient-level associativity `((P * Q) * R).coeff r = (P * (Q * R)).coeff r`. -/
theorem coeff_mul_assoc (P Q R : PseudoDiffOp D) (r : ℤ) :
    ((P * Q) * R).coeff r = (P * (Q * R)).coeff r := by
  classical
  let M := P.upperBound
  let N := Q.upperBound
  let K := R.upperBound
  have hP : ∀ m, M < m → P.coeff m = 0 := fun m hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm
  have hQ : ∀ n, N < n → Q.coeff n = 0 := fun n hn ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hn
  have hR : ∀ p, K < p → R.coeff p = 0 := fun p hp ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hp
  have hPQ : ∀ s, M + N < s → (P * Q).coeff s = 0 := fun s hs ↦ coeff_mul_eq_zero_of_lt hP hQ hs
  have hQR : ∀ t, N + K < t → (Q * R).coeff t = 0 := fun t ht ↦ coeff_mul_eq_zero_of_lt hQ hR ht
  let IM := Finset.Icc (r - N - K) M
  let IN := Finset.Icc (r - M - K) N
  let IK := Finset.Icc (r - M - N) K
  let IS := Finset.Icc (r - K) (M + N)
  let IT := Finset.Icc (r - M) (N + K)
  let B := (M + N + K - r).toNat
  let target : A :=
    ∑ m ∈ IM, ∑ n ∈ IN, ∑ p ∈ IK,
      if r ≤ m + n + p then
        ∑ a ∈ Finset.range (B + 1),
          if a ≤ (m + n + p - r).toNat then
            (Ring.choose m a * Ring.choose (m - (a : ℤ) + n) ((m + n + p - r).toNat - a)) •
              (P.coeff m * (D : A → A)^[a] (Q.coeff n) *
                (D : A → A)^[(m + n + p - r).toNat - a] (R.coeff p))
          else 0
      else 0
  have hLHS : ((P * Q) * R).coeff r = target := by
    rw [coeff_mul_eq_sum_box_general hPQ hR r (M₀ := r - K) (M₁ := M + N)
      (N₀ := r - M - N) (N₁ := K) (by omega) (le_refl _) (by omega) (le_refl _)]
    have hL1 : ∀ s ∈ IS,
        (∑ p ∈ IK, if r ≤ s + p then
          Ring.choose s (s + p - r).toNat •
            ((P * Q).coeff s * (D : A → A)^[(s + p - r).toNat] (R.coeff p))
        else 0) =
        ∑ m ∈ IM, ∑ n ∈ IN, ∑ p ∈ IK,
          if r ≤ s + p ∧ s ≤ m + n then
            (Ring.choose m (m + n - s).toNat * Ring.choose s (s + p - r).toNat) •
              (P.coeff m * (D : A → A)^[(m + n - s).toNat] (Q.coeff n) *
                (D : A → A)^[(s + p - r).toNat] (R.coeff p))
          else 0 := by
      intro s hs
      simp only [IS, Finset.mem_Icc] at hs
      have step1 :
          (∑ p ∈ IK, if r ≤ s + p then
            Ring.choose s (s + p - r).toNat •
              ((P * Q).coeff s * (D : A → A)^[(s + p - r).toNat] (R.coeff p))
          else 0) =
          ∑ p ∈ IK, ∑ m ∈ IM, ∑ n ∈ IN,
            if r ≤ s + p ∧ s ≤ m + n then
              (Ring.choose m (m + n - s).toNat * Ring.choose s (s + p - r).toNat) •
                (P.coeff m * (D : A → A)^[(m + n - s).toNat] (Q.coeff n) *
                  (D : A → A)^[(s + p - r).toNat] (R.coeff p))
            else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [coeff_mul_eq_sum_box_general hP hQ s (M₀ := r - N - K) (M₁ := M)
          (N₀ := r - M - K) (N₁ := N) (by omega) (le_refl _) (by omega) (le_refl _)]
        by_cases hrs : r ≤ s + p
        · simp only [hrs, ↓reduceIte, true_and, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hsmn : s ≤ m + n
          · simp only [hsmn, ↓reduceIte]
            rw [smul_mul_assoc, smul_smul, mul_comm (Ring.choose s _)]
          · simp [hsmn]
        · simp [hrs]
      rw [step1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hL1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [IM, IN, IK, Finset.mem_Icc] at hm hn hp
    by_cases hle : r ≤ m + n + p
    · simp only [hle, ↓reduceIte]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ ↦ (m + n - s).toNat) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, IS, Finset.mem_Icc, Finset.mem_range, B] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_filter, IS, Finset.mem_Icc] at hs₁ hs₂; omega
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        refine ⟨m + n - (a : ℤ), ?_, by omega⟩
        simp only [Finset.mem_filter, IS, Finset.mem_Icc]; omega
      · intro s hs
        simp only [Finset.mem_filter, IS, Finset.mem_Icc] at hs
        have ha : (m + n + p - r).toNat - (m + n - s).toNat = (s + p - r).toNat := by omega
        have hs_eq : m - ((m + n - s).toNat : ℤ) + n = s := by omega
        rw [ha, hs_eq]
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [show ¬ (r ≤ s + p ∧ s ≤ m + n) by omega]
  have hRHS : (P * (Q * R)).coeff r = target := by
    rw [coeff_mul_eq_sum_box_general hP hQR r (M₀ := r - N - K) (M₁ := M)
      (N₀ := r - M) (N₁ := N + K) (by omega) (le_refl _) (by omega) (le_refl _)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [IM, Finset.mem_Icc] at hm
    have step1 :
        (∑ t ∈ IT, if r ≤ m + t then
          Ring.choose m (m + t - r).toNat •
            (P.coeff m * (D : A → A)^[(m + t - r).toNat] ((Q * R).coeff t))
        else 0) =
        ∑ t ∈ IT, ∑ n ∈ IN, ∑ p ∈ IK,
          if r ≤ m + t ∧ t ≤ n + p then
            ∑ a ∈ Finset.range (B + 1),
              if a ≤ (m + t - r).toNat then
                (((m + t - r).toNat.choose a : ℤ) *
                  Ring.choose m (m + t - r).toNat *
                  Ring.choose n (n + p - t).toNat) •
                  (P.coeff m * (D : A → A)^[a] (Q.coeff n) *
                    (D : A → A)^[(m + t - r).toNat - a + (n + p - t).toNat] (R.coeff p))
              else 0
          else 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [IT, Finset.mem_Icc] at ht
      rw [coeff_mul_eq_sum_box_general hQ hR t (M₀ := r - M - K) (M₁ := N)
        (N₀ := r - M - N) (N₁ := K) (by omega) (le_refl _) (by omega) (le_refl _)]
      by_cases hrmt : r ≤ m + t
      · simp only [hrmt, ↓reduceIte, true_and]
        rw [iterate_deriv_sum, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [iterate_deriv_sum, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [iterate_deriv_ite]
        by_cases htnp : t ≤ n + p
        · simp only [htnp, ↓reduceIte]
          rw [iterate_deriv_zsmul, mul_smul_comm, smul_smul,
            Derivation.iterate_apply_mul D (m + t - r).toNat (Q.coeff n)
              ((D : A → A)^[(n + p - t).toNat] (R.coeff p)),
            sum_antidiagonal_eq_sum_range_le (B := B) (by dsimp only [B]; omega)
              (fun a b ↦ (m + t - r).toNat.choose a •
                ((D : A → A)^[a] (Q.coeff n) *
                  (D : A → A)^[b] ((D : A → A)^[(n + p - t).toNat] (R.coeff p)))),
            Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs with ha
          · rw [← Function.iterate_add_apply, mul_smul_comm, ← natCast_zsmul, smul_smul,
              mul_comm (Ring.choose m _ * Ring.choose n _), ← mul_assoc, ← mul_assoc]
          · simp
        · simp [htnp]
      · simp [hrmt]
    rw [step1, Finset.sum_comm]
    conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [IN, IK, Finset.mem_Icc] at hn hp
    by_cases hle : r ≤ m + n + p
    · simp only [hle, ↓reduceIte]
      have hif : ∀ t ∈ IT,
          (if r ≤ m + t ∧ t ≤ n + p then
            ∑ a ∈ Finset.range (B + 1),
              if a ≤ (m + t - r).toNat then
                (((m + t - r).toNat.choose a : ℤ) *
                  Ring.choose m (m + t - r).toNat *
                  Ring.choose n (n + p - t).toNat) •
                  (P.coeff m * (D : A → A)^[a] (Q.coeff n) *
                    (D : A → A)^[(m + t - r).toNat - a + (n + p - t).toNat] (R.coeff p))
              else 0
          else 0) =
          ∑ a ∈ Finset.range (B + 1),
            if r ≤ m + t ∧ t ≤ n + p ∧ a ≤ (m + t - r).toNat then
              (((m + t - r).toNat.choose a : ℤ) *
                Ring.choose m (m + t - r).toNat *
                Ring.choose n (n + p - t).toNat) •
                (P.coeff m * (D : A → A)^[a] (Q.coeff n) *
                  (D : A → A)^[(m + t - r).toNat - a + (n + p - t).toNat] (R.coeff p))
            else 0 := by
        intro t _
        by_cases h1 : r ≤ m + t ∧ t ≤ n + p
        · rcases h1 with ⟨h1a, h1b⟩
          simp only [h1a, h1b, ↓reduceIte, true_and]
        · simp only [h1, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [show ¬ (r ≤ m + t ∧ t ≤ n + p ∧ a ≤ (m + t - r).toNat) by tauto]
      rw [Finset.sum_congr rfl hif, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Finset.mem_range] at ha
      by_cases ha_le : a ≤ (m + n + p - r).toNat
      · simp only [ha_le, ↓reduceIte]
        rw [← Finset.sum_filter]
        let c := (m + n + p - r).toNat - a
        have hbij :
            (∑ t ∈ IT.filter (fun t ↦ r ≤ m + t ∧ t ≤ n + p ∧ a ≤ (m + t - r).toNat),
              (((m + t - r).toNat.choose a : ℤ) *
                Ring.choose m (m + t - r).toNat *
                Ring.choose n (n + p - t).toNat) •
                (P.coeff m * (D : A → A)^[a] (Q.coeff n) *
                  (D : A → A)^[(m + t - r).toNat - a + (n + p - t).toNat] (R.coeff p))) =
            ∑ b ∈ Finset.range (c + 1),
              (((a + b).choose a : ℤ) * Ring.choose m (a + b) * Ring.choose n (c - b)) •
                (P.coeff m * (D : A → A)^[a] (Q.coeff n) *
                  (D : A → A)^[c] (R.coeff p)) := by
          refine Finset.sum_bij (fun t _ ↦ (m + t - r).toNat - a) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, IT, Finset.mem_Icc] at ht
            simp only [Finset.mem_range, c]; omega
          · intro t₁ ht₁ t₂ ht₂ h
            simp only [Finset.mem_filter, IT, Finset.mem_Icc] at ht₁ ht₂; omega
          · intro b hb
            simp only [Finset.mem_range, c] at hb
            refine ⟨n + p - ((c - b : ℕ) : ℤ), ?_, by simp only [c]; omega⟩
            simp only [Finset.mem_filter, IT, Finset.mem_Icc, c]; omega
          · intro t ht
            simp only [Finset.mem_filter, IT, Finset.mem_Icc] at ht
            have h1 : (m + t - r).toNat = a + ((m + t - r).toNat - a) := by omega
            have h2 : (n + p - t).toNat = c - ((m + t - r).toNat - a) := by simp only [c]; omega
            have h3 : (m + t - r).toNat - a + (n + p - t).toNat = c := by simp only [c]; omega
            conv_lhs => rw [h3, h1, h2]
        rw [hbij, ← Finset.sum_smul, choose_add_mul_choose_add]
      · simp only [ha_le, ↓reduceIte]
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        simp only [IT, Finset.mem_Icc] at ht
        simp [show ¬ (r ≤ m + t ∧ t ≤ n + p ∧ a ≤ (m + t - r).toNat) by omega]
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [show ¬ (r ≤ m + t ∧ t ≤ n + p) by omega]
  rw [hLHS, hRHS]

noncomputable instance instRing : Ring (PseudoDiffOp D) where
  add := (· + ·)
  add_assoc := add_assoc
  zero := 0
  zero_add := zero_add
  add_zero := add_zero
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg := sub_eq_add_neg
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  nsmul := (· • ·)
  nsmul_zero := zero_nsmul
  nsmul_succ n x := by simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' := zero_zsmul
  zsmul_succ' n x := by simp [Nat.cast_add, add_smul]
  zsmul_neg' n x := by simp [Int.negSucc_eq, neg_smul, add_smul]
  mul := (· * ·)
  mul_assoc P Q R := PseudoDiffOp.ext (coeff_mul_assoc P Q R)
  one := 1
  one_mul P := PseudoDiffOp.ext fun r ↦ by
    rw [coeff_mul_eq_sum (M := 0) (N := max r P.upperBound)
      (fun m hm ↦ by simp only [coeff_one]; split_ifs <;> [omega; rfl])
      (fun n hn ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega))]
    rw [Finset.sum_eq_single 0]
    · simp only [coeff_one, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single r]
      · simp
      · intro n hn hne
        simp only [Finset.mem_Icc] at hn
        rw [Ring.choose_zero_pos ℤ (by omega), zero_smul]
      · intro hnot; simp only [Finset.mem_Icc] at hnot; omega
    · intro m hm hm0; simp [coeff_one, hm0]
    · intro hnot; simp only [Finset.mem_Icc] at hnot; omega
  mul_one P := PseudoDiffOp.ext fun r ↦ by
    rw [coeff_mul_eq_sum (M := max r P.upperBound) (N := 0)
      (fun m hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega))
      (fun n hn ↦ by simp only [coeff_one]; split_ifs <;> [omega; rfl])]
    rw [Finset.sum_eq_single r]
    · have hIcc : Finset.Icc (r - r) 0 = {0} := by simp
      rw [hIcc]
      simp [coeff_one]
    · intro m hm hmr
      simp only [Finset.mem_Icc, sub_zero] at hm
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp only [Finset.mem_Icc] at hn
      by_cases hn0 : n = 0
      · subst hn0
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m - r).toNat ≠ 0)
        simp only [coeff_one, ↓reduceIte, add_zero]
        rw [hj, Function.iterate_succ_apply, Derivation.map_one_eq_zero D,
          Function.iterate_fixed (map_zero D), mul_zero, smul_zero]
      · simp [coeff_one, hn0]
    · intro hnot; simp only [Finset.mem_Icc] at hnot; omega
  zero_mul Q := PseudoDiffOp.ext fun r ↦ by
    rw [coeff_mul_eq_sum (fun _ _ ↦ rfl)
      (fun n hn ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hn) (M := 0) (N := Q.upperBound)]
    simp
  mul_zero P := PseudoDiffOp.ext fun r ↦ by
    rw [coeff_mul_eq_sum (fun m hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm)
      (fun _ _ ↦ rfl) (M := P.upperBound) (N := 0)]
    simp [Function.iterate_fixed (map_zero D)]
  left_distrib P Q R := PseudoDiffOp.ext fun r ↦ by
    let M := P.upperBound
    let N := max Q.upperBound R.upperBound
    have hP : ∀ m, M < m → P.coeff m = 0 := fun m hm ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm
    have hQ : ∀ n, N < n → Q.coeff n = 0 := fun n hn ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
    have hR : ∀ n, N < n → R.coeff n = 0 := fun n hn ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
    have hQR : ∀ n, N < n → (Q + R).coeff n = 0 := fun n hn ↦ by
      rw [coeff_add, hQ n hn, hR n hn, add_zero]
    have hiter_add : ∀ (k : ℕ) (a b : A),
        (D : A → A)^[k] (a + b) = (D : A → A)^[k] a + (D : A → A)^[k] b := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro a b
        rw [Function.iterate_succ_apply', ih, map_add,
          ← Function.iterate_succ_apply' (D : A → A) k a,
          ← Function.iterate_succ_apply' (D : A → A) k b]
    rw [coeff_add, coeff_mul_eq_sum hP hQR, coeff_mul_eq_sum hP hQ, coeff_mul_eq_sum hP hR,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [coeff_add, hiter_add, mul_add, smul_add]
  right_distrib P Q R := PseudoDiffOp.ext fun r ↦ by
    let M := max P.upperBound Q.upperBound
    let N := R.upperBound
    have hP : ∀ m, M < m → P.coeff m = 0 := fun m hm ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
    have hQ : ∀ m, M < m → Q.coeff m = 0 := fun m hm ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
    have hPQ : ∀ m, M < m → (P + Q).coeff m = 0 := fun m hm ↦ by
      rw [coeff_add, hP m hm, hQ m hm, add_zero]
    have hR : ∀ n, N < n → R.coeff n = 0 := fun n hn ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hn
    rw [coeff_add, coeff_mul_eq_sum hPQ hR, coeff_mul_eq_sum hP hR, coeff_mul_eq_sum hQ hR,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [coeff_add, add_mul, smul_add]
  natCast n := ⟨(n : LaurentSeries A)⟩
  natCast_zero := PseudoDiffOp.toLaurent_injective (by simp)
  natCast_succ n := PseudoDiffOp.toLaurent_injective (by simp)
  intCast z := ⟨(z : LaurentSeries A)⟩
  intCast_ofNat n := PseudoDiffOp.toLaurent_injective (by simp; rfl)
  intCast_negSucc n := PseudoDiffOp.toLaurent_injective (by
    change ((Int.negSucc n : ℤ) : LaurentSeries A) = -((n + 1 : ℕ) : LaurentSeries A)
    simp [Int.negSucc_eq])

/-- Embedding `A →+* PseudoDiffOp D` sending `a : A` to the order-zero operator `a D^0`. -/
@[expose] noncomputable def C : A →+* PseudoDiffOp D where
  toFun a := ⟨HahnSeries.single 0 a⟩
  map_one' := by ext n; simp [PseudoDiffOp.coeff_def]
  map_mul' a b := by
    ext r
    have hca : ∀ m, (0 : ℤ) < m → (⟨HahnSeries.single 0 a⟩ : PseudoDiffOp D).coeff m = 0 :=
      fun m hm ↦ by
        simp only [PseudoDiffOp.coeff_def, HahnSeries.coeff_single]
        split_ifs <;> [omega; rfl]
    have hcb : ∀ n, (0 : ℤ) < n → (⟨HahnSeries.single 0 b⟩ : PseudoDiffOp D).coeff n = 0 :=
      fun n hn ↦ by
        simp only [PseudoDiffOp.coeff_def, HahnSeries.coeff_single]
        split_ifs <;> [omega; rfl]
    rw [coeff_mul_eq_sum hca hcb]
    by_cases hr0 : r = 0
    · subst hr0; simp [PseudoDiffOp.coeff_def, HahnSeries.coeff_single]
    · have hzero :
          (∑ m ∈ Finset.Icc (r - 0) 0, ∑ n ∈ Finset.Icc (r - m) 0,
            Ring.choose m (m + n - r).toNat •
              ((⟨HahnSeries.single 0 a⟩ : PseudoDiffOp D).coeff m *
                (D : A → A)^[(m + n - r).toNat]
                  ((⟨HahnSeries.single 0 b⟩ : PseudoDiffOp D).coeff n))) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ ?_
        simp only [Finset.mem_Icc] at hm hn
        by_cases hm0 : m = 0
        · subst hm0
          by_cases hn0 : n = 0
          · subst hn0
            have hpos : 0 < (0 + 0 - r).toNat := by omega
            rw [Ring.choose_zero_pos ℤ hpos, zero_smul]
          · have hb0 : (⟨HahnSeries.single 0 b⟩ : PseudoDiffOp D).coeff n = 0 := by
              rw [PseudoDiffOp.coeff_def, HahnSeries.coeff_single]
              split_ifs <;> [omega; rfl]
            rw [hb0, Function.iterate_fixed (map_zero D), mul_zero, smul_zero]
        · have ha0 : (⟨HahnSeries.single 0 a⟩ : PseudoDiffOp D).coeff m = 0 := by
            rw [PseudoDiffOp.coeff_def, HahnSeries.coeff_single]
            split_ifs <;> [omega; rfl]
          rw [ha0, zero_mul, smul_zero]
      rw [hzero, PseudoDiffOp.coeff_def, HahnSeries.coeff_single]
      split_ifs <;> [omega; rfl]
  map_zero' := by ext n; simp [PseudoDiffOp.coeff_def]
  map_add' a b := by ext n; simp [PseudoDiffOp.coeff_def, HahnSeries.coeff_single]

/-- Explicit `toLaurent` formula for `C a`. -/
theorem C_def (a : A) : (C a : PseudoDiffOp D).toLaurent = HahnSeries.single 0 a :=
  rfl

/-- Coefficients of `C a`: `a` at `n = 0` and `0` elsewhere. -/
@[simp]
theorem coeff_C (a : A) (n : ℤ) : (C a : PseudoDiffOp D).coeff n = if n = 0 then a else 0 := by
  simp only [PseudoDiffOp.coeff_def, C_def, HahnSeries.coeff_single]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h2 (by omega)
  · exfalso; exact h1 (by omega)
  · rfl

/-- `C : A →+* PseudoDiffOp D` is injective. -/
theorem C_injective : Function.Injective (C (D := D)) := by
  intro a b h
  simpa using congrArg (fun P : PseudoDiffOp D ↦ P.coeff 0) h

/-- Left multiplication by `C a` scales every coefficient by `a`. -/
@[simp]
theorem coeff_C_mul (a : A) (P : PseudoDiffOp D) (n : ℤ) :
    (C a * P).coeff n = a * P.coeff n := by
  rw [coeff_mul_eq_sum (M := 0) (N := max n P.upperBound)
    (fun m hm ↦ by simp only [coeff_C]; split_ifs <;> [omega; rfl])
    (fun k hk ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega))]
  rw [Finset.sum_eq_single 0]
  · simp only [coeff_C, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hne
      simp only [Finset.mem_Icc] at hk
      rw [Ring.choose_zero_pos ℤ (by omega), zero_smul]
    · intro hnot; simp only [Finset.mem_Icc] at hnot; omega
  · intro m hm hm0; simp [hm0]
  · intro hnot; simp only [Finset.mem_Icc] at hnot; omega

noncomputable instance instAlgebra : Algebra R (PseudoDiffOp D) where
  algebraMap := C.comp (algebraMap R A)
  commutes' r P := by
    ext n
    rw [RingHom.comp_apply, coeff_C_mul]
    rw [coeff_mul_eq_sum (M := max n P.upperBound) (N := 0)
      (fun m hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega))
      (fun k hk ↦ by simp only [coeff_C]; split_ifs <;> [omega; rfl])]
    rw [Finset.sum_eq_single n]
    · simp [mul_comm]
    · intro m hm hmn
      simp only [Finset.mem_Icc, sub_zero] at hm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      by_cases hk0 : k = 0
      · subst hk0
        have hpos : 0 < (m - n).toNat := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m - n).toNat ≠ 0)
        simp only [coeff_C, ↓reduceIte, add_zero, hj, Function.iterate_succ_apply,
          D.map_algebraMap, Function.iterate_fixed (map_zero D), mul_zero, smul_zero]
      · simp [hk0]
    · intro hnot; simp only [Finset.mem_Icc, sub_zero] at hnot; omega
  smul_def' r P := by
    ext n; simp [RingHom.comp_apply, Algebra.smul_def]

@[simp]
theorem coeff_algebraMap (r : R) (n : ℤ) :
    (algebraMap R (PseudoDiffOp D) r).coeff n = if n = 0 then algebraMap R A r else 0 := by
  change (C (algebraMap R A r) : PseudoDiffOp D).coeff n = _; rw [coeff_C]

/-- Basis power `D^k` for `k : ℤ` in `PseudoDiffOp D`. -/
@[expose] noncomputable def dPow (k : ℤ) : PseudoDiffOp D :=
  ⟨HahnSeries.single (-k) 1⟩

/-- First-order formal derivative operator `D = D^1` in `PseudoDiffOp D`. -/
noncomputable abbrev d : PseudoDiffOp D :=
  dPow 1

/-- Explicit `toLaurent` representation of `dPow k`. -/
theorem dPow_def (k : ℤ) : (dPow k : PseudoDiffOp D).toLaurent = HahnSeries.single (-k) 1 :=
  rfl

/-- Coefficients of `dPow k`: `1` at `n = k` and `0` elsewhere. -/
@[simp]
theorem coeff_dPow (k n : ℤ) : (dPow k : PseudoDiffOp D).coeff n = if n = k then 1 else 0 := by
  simp only [PseudoDiffOp.coeff_def, dPow_def, HahnSeries.coeff_single]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h2 (by omega)
  · exfalso; exact h1 (by omega)
  · rfl

/-- Coefficients of `d`: `1` at `n = 1` and `0` elsewhere. -/
theorem coeff_d (n : ℤ) : (d : PseudoDiffOp D).coeff n = if n = 1 then 1 else 0 :=
  coeff_dPow 1 n

/-- `dPow 0 = 1`. -/
@[simp]
theorem dPow_zero : (dPow 0 : PseudoDiffOp D) = 1 := by
  ext n; simp [coeff_one]

/-- Integer power law `dPow m * dPow n = dPow (m + n)` in `PseudoDiffOp D`. -/
theorem dPow_add (m n : ℤ) : (dPow m : PseudoDiffOp D) * dPow n = dPow (m + n) := by
  ext r
  rw [coeff_mul_eq_sum (M := m) (N := n)
    (fun a ha ↦ by simp only [coeff_dPow]; split_ifs <;> [omega; rfl])
    (fun b hb ↦ by simp only [coeff_dPow]; split_ifs <;> [omega; rfl])]
  by_cases hr : r = m + n
  · subst hr; simp
  · simp only [coeff_dPow, hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    simp only [Finset.mem_Icc] at ha hb
    by_cases ham : a = m
    · subst ham
      by_cases hbn : b = n
      · subst hbn
        have hpos : 0 < (a + b - r).toNat := by omega
        simp [iterate_deriv_one D hpos]
      · simp [hbn]
    · simp [ham]

/-- For `k : ℕ`, `d ^ k = dPow (k : ℤ)`. -/
@[simp]
theorem d_pow_natCast (k : ℕ) : (d : PseudoDiffOp D) ^ k = dPow k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, dPow_add]; simp only [Nat.cast_add, Nat.cast_one]

/-- Generalized Leibniz expansion `(dPow m * C a).coeff r` for any `m, r : ℤ` and `a : A`. -/
theorem coeff_dPow_mul_C (m : ℤ) (a : A) (r : ℤ) :
    ((dPow m : PseudoDiffOp D) * C a).coeff r =
      if r ≤ m then Ring.choose m (m - r).toNat • (D : A → A)^[(m - r).toNat] a else 0 := by
  rw [coeff_mul_eq_sum (M := m) (N := 0)
    (fun x hx ↦ by simp only [coeff_dPow]; split_ifs <;> [omega; rfl])
    (fun y hy ↦ by simp only [coeff_C]; split_ifs <;> [omega; rfl])]
  split_ifs with hr
  · rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro y hy hy0; simp [hy0]
      · intro hnot; simp only [Finset.mem_Icc] at hnot; omega
    · intro x hx hxm; simp [hxm]
    · intro hnot; simp only [Finset.mem_Icc, sub_zero] at hnot; omega
  · have hlt : m < r - 0 := by omega
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]

/-- Fundamental Weyl/Leibniz commutation relation `d * C a = C a * d + C (D a)`. -/
theorem d_mul_C (a : A) : (d : PseudoDiffOp D) * C a = C a * d + C (D a) := by
  ext r
  rw [coeff_dPow_mul_C, coeff_add]
  by_cases hr1 : r = 1
  · subst hr1; simp
  · by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [coeff_C_mul, coeff_d, coeff_C]
      simp only [hr1, hr0, ↓reduceIte, mul_zero, zero_add]
      split_ifs with hrle
      · have hge : (1 - r).toNat ≥ 2 := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
        have hch : Ring.choose (1 : ℤ) (1 - r).toNat = 0 := by
          rw [hk, ← Nat.cast_one (R := ℤ), Ring.choose_natCast]
          exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
        rw [hch, zero_smul]
      · rfl

/-- Left and right commutator `⁅d, C a⁆ = C (D a)`. -/
theorem lie_d_C (a : A) : ⁅(d : PseudoDiffOp D), C a⁆ = C (D := D) (D a) := by
  rw [Ring.lie_def, d_mul_C]; abel

/-- For upper bounds `M, N`, the Lie bracket `⁅P, Q⁆` has vanishing coefficients
for `r ≥ M + N`. -/
theorem coeff_lie_ge_top_eq_zero {P Q : PseudoDiffOp D} {M N r : ℤ}
    (hP : ∀ m, M < m → P.coeff m = 0) (hQ : ∀ n, N < n → Q.coeff n = 0)
    (hr : M + N ≤ r) : ⁅P, Q⁆.coeff r = 0 := by
  rw [Ring.lie_def, coeff_sub]
  rcases lt_or_eq_of_le hr with hlt | rfl
  · rw [coeff_mul_eq_zero_of_lt hP hQ hlt, coeff_mul_eq_zero_of_lt hQ hP (by omega), sub_zero]
  · rw [coeff_mul_add_top hP hQ, add_comm M N, coeff_mul_add_top hQ hP, mul_comm, sub_self]

/-- For a nonzero operator `Y` and `P` with `P.coeff 1 = 1` and `∀ m > 1, P.coeff m = 0`,
the top coefficient of `Y * P + P * Y` at `Y.upperBound + 1` is `2 • Y.coeff Y.upperBound`. -/
theorem coeff_mul_add_mul_top {Y P : PseudoDiffOp D}
    (hP1 : P.coeff 1 = 1) (hPtop : ∀ m, 1 < m → P.coeff m = 0) :
    (Y * P + P * Y).coeff (Y.upperBound + 1) = (2 : ℤ) • Y.coeff Y.upperBound := by
  rw [coeff_add, coeff_mul_add_top (fun m hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm)
    hPtop, add_comm Y.upperBound 1,
    coeff_mul_add_top hPtop (fun m hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm),
    hP1, mul_one, one_mul, two_zsmul]

/-- Uniqueness criterion for the Sato–Lax anti-commutator equation `Y * P + P * Y = 0`:
over any `ℚ`-algebra `A`, if `P` has leading term `1 * D^1`, then `Y * P + P * Y = 0`
forces `Y = 0`. -/
theorem eq_zero_of_mul_add_mul_eq_zero [Algebra ℚ A] {Y P : PseudoDiffOp D}
    (hP1 : P.coeff 1 = 1) (hPtop : ∀ m, 1 < m → P.coeff m = 0)
    (hYP : Y * P + P * Y = 0) : Y = 0 := by
  by_contra hY
  have htop := coeff_mul_add_mul_top (Y := Y) hP1 hPtop
  rw [hYP, coeff_zero, two_zsmul, ← two_smul ℚ] at htop
  have h0 : Y.coeff Y.upperBound = 0 := by
    have := congrArg (fun x : A ↦ (1 / 2 : ℚ) • x) htop.symm
    simpa [smul_smul] using this
  exact coeff_upperBound_ne_zero hY h0

end

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A}

/-- The canonical `R`-algebra embedding `A →ₐ[R] PseudoDiffOp D`. -/
@[expose] noncomputable def CAlgHom : A →ₐ[R] PseudoDiffOp D where
  __ := C (D := D)
  commutes' _ := rfl

@[simp]
theorem CAlgHom_apply (a : A) : (CAlgHom (D := D) a : PseudoDiffOp D) = C a :=
  rfl

/-- Canonical `R`-algebra homomorphism embedding the polynomial differential operator Ore extension
`TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation` into `PseudoDiffOp D`. -/
@[expose] noncomputable def toPseudoDiffOp :
    TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation →ₐ[R] PseudoDiffOp D :=
  TauCeti.OreExtension.liftAlgHom CAlgHom (d (D := D)) fun a ↦ by
    have hD : D.toSigmaDerivation a = D a :=
      LinearMap.congr_fun (Derivation.toSigmaDerivation_def D) a
    simpa only [AlgHom.id_apply, CAlgHom_apply, hD] using d_mul_C (D := D) a

@[simp]
theorem toPseudoDiffOp_C (a : A) :
    toPseudoDiffOp (D := D) (TauCeti.OreExtension.C a) = C a :=
  TauCeti.OreExtension.liftAlgHom_C _ _ _ a

@[simp]
theorem toPseudoDiffOp_X :
    toPseudoDiffOp (D := D) TauCeti.OreExtension.X = d :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

/-- Action of `toPseudoDiffOp` on a differential operator monomial `a X^n`. -/
@[simp]
theorem toPseudoDiffOp_monomial (n : ℕ) (a : A) :
    toPseudoDiffOp (D := D) (TauCeti.OreExtension.monomial n a) = C a * dPow (n : ℤ) := by
  rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    toPseudoDiffOp_C, toPseudoDiffOp_X, d_pow_natCast]

/-- Coefficients of `C a * dPow k`: `a` at `r = k` and `0` elsewhere. -/
theorem coeff_C_mul_dPow (a : A) (k r : ℤ) :
    (C a * dPow k : PseudoDiffOp D).coeff r = if r = k then a else 0 := by
  rw [coeff_C_mul, coeff_dPow]
  split_ifs <;> simp

/-- Nonnegative coefficients of `toPseudoDiffOp p` agree with `p.coeff n`. -/
@[simp]
theorem coeff_toPseudoDiffOp_natCast
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) (n : ℕ) :
    (toPseudoDiffOp (D := D) p).coeff (n : ℤ) = p.coeff n := by
  classical
  conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq p]
  simp only [map_sum, coeff_sum, toPseudoDiffOp_monomial, coeff_C_mul_dPow]
  by_cases hn : n ∈ p.toFinsupp.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      have hne : (n : ℤ) ≠ k := fun h ↦ hkn (Int.ofNat.inj h).symm
      simp [hne]
    · intro hnot; exact (hnot hn).elim
  · rw [Finset.sum_eq_zero]
    · rw [TauCeti.OreExtension.coeff_def]
      exact (Finsupp.notMem_support_iff.mp hn).symm
    · intro k hk
      have hne : (n : ℤ) ≠ k := fun h ↦ hn ((Int.ofNat.inj h) ▸ hk)
      simp [hne]

/-- Negative-order coefficients of `toPseudoDiffOp p` vanish identically. -/
theorem coeff_toPseudoDiffOp_of_neg
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) {r : ℤ} (hr : r < 0) :
    (toPseudoDiffOp (D := D) p).coeff r = 0 := by
  classical
  conv_lhs => rw [← TauCeti.OreExtension.sum_monomial_eq p]
  simp only [map_sum, coeff_sum, toPseudoDiffOp_monomial, coeff_C_mul_dPow]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : r ≠ (k : ℤ) := by omega
  simp [hne]

/-- Complete coefficient formula for `toPseudoDiffOp p` at any `r : ℤ`. -/
theorem coeff_toPseudoDiffOp
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) (r : ℤ) :
    (toPseudoDiffOp (D := D) p).coeff r = if 0 ≤ r then p.coeff r.toNat else 0 := by
  split_ifs with hr
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    simp
  · exact coeff_toPseudoDiffOp_of_neg p (by omega)

/-- `toPseudoDiffOp` is an injective `R`-algebra homomorphism. -/
theorem toPseudoDiffOp_injective : Function.Injective (toPseudoDiffOp (D := D)) := by
  intro p q hpq
  ext n
  have h := congrArg (fun X : PseudoDiffOp D ↦ X.coeff n) hpq
  simpa using h

/-- Differential part projection `posPart : PseudoDiffOp D →ₗ[R] OreExtension` extracting all
nonnegative-order terms `∑_{n ≥ 0} P.coeff n * X^n`. -/
@[expose] noncomputable def posPart :
    PseudoDiffOp D →ₗ[R] TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation where
  toFun P :=
    ∑ n ∈ Finset.range (P.upperBound.toNat + 1),
      TauCeti.OreExtension.monomial (k := R) n (P.coeff n)
  map_add' P Q := by
    let N := max P.upperBound.toNat Q.upperBound.toNat
    have hsub (X : PseudoDiffOp D) (hX : X.upperBound.toNat ≤ N) :
        (∑ n ∈ Finset.range (X.upperBound.toNat + 1),
            TauCeti.OreExtension.monomial (k := R) n (X.coeff n) :
            TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) =
          ∑ n ∈ Finset.range (N + 1),
            TauCeti.OreExtension.monomial (k := R) n (X.coeff n) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_
      rw [Finset.mem_range] at hn
      rw [PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega), map_zero]
    have hPQ_le : (P + Q).upperBound.toNat ≤ N := by
      by_cases h0 : P + Q = 0
      · rw [h0]; simp [PseudoDiffOp.upperBound_def]
      · have hne := coeff_upperBound_ne_zero h0
        by_contra hgt
        have hlt1 : P.upperBound < (P + Q).upperBound := by omega
        have hlt2 : Q.upperBound < (P + Q).upperBound := by omega
        apply hne
        rw [coeff_add, PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hlt1,
          PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hlt2, add_zero]
    rw [hsub (P + Q) hPQ_le, hsub P (le_max_left _ _), hsub Q (le_max_right _ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_add, map_add]
  map_smul' r P := by
    let N := max P.upperBound.toNat (r • P).upperBound.toNat
    have hsub (X : PseudoDiffOp D) (hX : X.upperBound.toNat ≤ N) :
        (∑ n ∈ Finset.range (X.upperBound.toNat + 1),
            TauCeti.OreExtension.monomial (k := R) n (X.coeff n) :
            TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) =
          ∑ n ∈ Finset.range (N + 1),
            TauCeti.OreExtension.monomial (k := R) n (X.coeff n) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_
      rw [Finset.mem_range] at hn
      rw [PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega), map_zero]
    rw [hsub (r • P) (le_max_right _ _), hsub P (le_max_left _ _), RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coeff_smul, map_smul]

theorem posPart_def (P : PseudoDiffOp D) :
    posPart P =
      ∑ n ∈ Finset.range (P.upperBound.toNat + 1),
        TauCeti.OreExtension.monomial (k := R) n (P.coeff n) :=
  rfl

/-- Coefficient of `posPart P` at `n : ℕ` equals `P.coeff n`. -/
@[simp]
theorem coeff_posPart (P : PseudoDiffOp D) (n : ℕ) :
    (posPart P).coeff n = P.coeff (n : ℤ) := by
  rw [posPart_def, TauCeti.OreExtension.finsetSum_coeff]
  by_cases hn : n ∈ Finset.range (P.upperBound.toNat + 1)
  · rw [Finset.sum_eq_single n]
    · simp [TauCeti.OreExtension.coeff_monomial]
    · intro k _ hkn
      simp [TauCeti.OreExtension.coeff_monomial, hkn]
    · intro hnot; exact (hnot hn).elim
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_range] at hn
      exact (PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)).symm
    · intro k hk
      rw [Finset.mem_range] at hk hn
      simp [TauCeti.OreExtension.coeff_monomial, show k ≠ n by omega]

/-- `posPart` is a left inverse to `toPseudoDiffOp`. -/
@[simp]
theorem posPart_toPseudoDiffOp
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    posPart (toPseudoDiffOp (D := D) p) = p := by
  ext n
  simp

/-- Differential operator part `P_+` inside `PseudoDiffOp D`. -/
@[expose] noncomputable def posPartOp : PseudoDiffOp D →ₗ[R] PseudoDiffOp D :=
  toPseudoDiffOp.toLinearMap.comp posPart

/-- Negative-order tail `P_- = P - P_+` inside `PseudoDiffOp D`. -/
@[expose] noncomputable def negPartOp : PseudoDiffOp D →ₗ[R] PseudoDiffOp D :=
  LinearMap.id - posPartOp

theorem posPartOp_def (P : PseudoDiffOp D) :
    posPartOp P = toPseudoDiffOp (posPart P) :=
  rfl

theorem negPartOp_def (P : PseudoDiffOp D) :
    negPartOp P = P - posPartOp P :=
  rfl

/-- Spectral decomposition `P_+ + P_- = P` in `PseudoDiffOp D`. -/
@[simp]
theorem posPartOp_add_negPartOp (P : PseudoDiffOp D) :
    posPartOp P + negPartOp P = P := by
  rw [negPartOp_def, add_sub_cancel]

/-- Coefficient formula for `posPartOp P`: `P.coeff r` for `0 ≤ r`, else `0`. -/
@[simp]
theorem coeff_posPartOp (P : PseudoDiffOp D) (r : ℤ) :
    (posPartOp P).coeff r = if 0 ≤ r then P.coeff r else 0 := by
  rw [posPartOp_def, coeff_toPseudoDiffOp]
  split_ifs with hr
  · rw [coeff_posPart, Int.toNat_of_nonneg hr]
  · rfl

/-- Coefficient formula for `negPartOp P`: `P.coeff r` for `r < 0`, else `0`. -/
@[simp]
theorem coeff_negPartOp (P : PseudoDiffOp D) (r : ℤ) :
    (negPartOp P).coeff r = if r < 0 then P.coeff r else 0 := by
  rw [negPartOp_def, coeff_sub, coeff_posPartOp]
  split_ifs with h1 h2
  · omega
  · rw [sub_self]
  · rw [sub_zero]
  · omega

theorem coeff_negPartOp_of_nonneg (P : PseudoDiffOp D) {r : ℤ} (hr : 0 ≤ r) :
    (negPartOp P).coeff r = 0 := by
  simp [not_lt_of_ge hr]

/-- Every negative-order tail `negPartOp P` has differential order upper bound `-1`. -/
theorem coeff_negPartOp_upperBound (P : PseudoDiffOp D) {r : ℤ} (hr : -1 < r) :
    (negPartOp P).coeff r = 0 :=
  coeff_negPartOp_of_nonneg P (by omega)

@[simp]
theorem posPartOp_toPseudoDiffOp
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    posPartOp (toPseudoDiffOp (D := D) p) = toPseudoDiffOp p := by
  rw [posPartOp_def, posPart_toPseudoDiffOp]

@[simp]
theorem negPartOp_toPseudoDiffOp
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    negPartOp (toPseudoDiffOp (D := D) p) = 0 := by
  rw [negPartOp_def, posPartOp_toPseudoDiffOp, sub_self]

/-- Base-case sharpness: `dPow (-1)` does not lie in the image of `toPseudoDiffOp` over any
nontrivial algebra `A`. -/
theorem dPow_neg_one_not_mem_range_toPseudoDiffOp [Nontrivial A] :
    (dPow (-1) : PseudoDiffOp D) ∉ Set.range (toPseudoDiffOp (D := D)) := by
  rintro ⟨p, hp⟩
  have h := congrArg (fun P : PseudoDiffOp D ↦ P.coeff (-1)) hp
  rw [coeff_toPseudoDiffOp_of_neg p (by omega), coeff_dPow] at h
  simp at h

/-- Sharpness of `eq_zero_of_mul_add_mul_eq_zero`: in characteristic `2` (`2 = 0` in `A`), a
nonzero operator `Y = 1` satisfies `Y * d + d * Y = 0` even though `d` has leading term
`1 * D^1`. -/
theorem exists_ne_zero_mul_add_mul_eq_zero_of_two_eq_zero [Nontrivial A]
    (h2 : (2 : A) = 0) :
    ∃ Y : PseudoDiffOp D, Y ≠ 0 ∧ Y * d + d * Y = 0 := by
  refine ⟨1, ?_, ?_⟩
  · intro h10
    have h := congrArg (fun P : PseudoDiffOp D ↦ P.coeff 0) h10
    simp [coeff_one] at h
  · rw [one_mul, mul_one, ← one_mul (d (D := D)), ← add_mul, ← C.map_one, ← map_add,
      show (1 + 1 : A) = 2 by ring, h2, map_zero, zero_mul]

end

end PseudoDifferential

