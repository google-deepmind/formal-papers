/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.PieriRule
public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.CoinversionFormula
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Stable Hall–Littlewood Functions, Deformed Hall Inner Product, and Green Polynomials

Develops stable Hall–Littlewood symmetric functions $P_\mu(t), Q_\mu(t), H_\mu(t)$ in
`TauCeti.SymmetricFunction`, normalization constants $b_\mu(t), a_\mu(q), z_\rho(t)$, the
$t$-deformed Hall inner product $\langle \cdot, \cdot \rangle_t$, Green polynomials
$X^\lambda_\rho(t)$, and Littlewood's infinite principal specialization of Schur functions.

## Main declarations
- **Normalizations**: `TauCeti.hlB`, `TauCeti.hlB_eq_prod_Icc`, `TauCeti.hlB_pos`,
  `TauCeti.hlCentralizerA`, `TauCeti.hlCentralizerA_pos`, `TauCeti.zPartDeformedFactor`,
  `TauCeti.zPartDeformed`, `TauCeti.zPartDeformed_ne_zero`, `TauCeti.zPartDeformed_single_row`.
- **Stable HL & deformed inner product**: `TauCeti.stableHallLittlewoodP`,
  `TauCeti.stableHallLittlewoodPBasis`, `TauCeti.of_stableEsymm_mul_of_stableHallLittlewoodP`,
  `TauCeti.stableHallLittlewoodQ`, `TauCeti.stableTransformedHL`, `TauCeti.plethysticScale`,
  `TauCeti.stableHallInnerDeformed`, `TauCeti.stableHallInnerDeformed_plethysticScale_left`,
  `TauCeti.stableHallInnerDeformed_plethysticTransformedHL_stableHallLittlewoodP`.
- **Green polynomials**: `TauCeti.greenPoly`, `TauCeti.eval_zero_greenPoly`,
  `TauCeti.stablePsumPart_eq_sum_greenPoly_smul_stableHallLittlewoodP`,
  `TauCeti.stableTransformedHL_eq_sum_greenPoly_smul_stablePsumPart`,
  `TauCeti.plethysticTransformedHL_eq_sum_greenPoly_smul_stablePsumPart`,
  `TauCeti.stableHallInnerDeformed_plethysticTransformedHL_stablePsumPart`.
- **Principal specialization**: `TauCeti.sum_hookLength_eq`, `TauCeti.principalPsumSpec`,
  `TauCeti.principalPsumSpec_of_stableSchur`, `TauCeti.principalPsumSpec_of_stableSchur_pos`.
-/

public section

namespace TauCeti

open Finset MvPolynomial DirectSum
open scoped Polynomial
open YoungDiagram (ofPartition card_ofPartition)

/-! ### Normalization constants $b_\lambda(t)$, $a_\lambda(q)$, and $z_\lambda(t)$ -/

section Normalizations

private theorem sum_colLen_sub_succ (μ : YoungDiagram) :
    ∑ i ∈ Finset.Icc 1 (μ.rowLen 0), (μ.colLen (i - 1) - μ.colLen i) = μ.colLen 0 := by
  have htel (r : ℕ) : ∑ i ∈ Finset.Icc 1 r, (μ.colLen (i - 1) - μ.colLen i) =
      μ.colLen 0 - μ.colLen r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), ih, Nat.add_sub_cancel]
      have := μ.colLen_anti r (r + 1) (Nat.le_succ r)
      have := μ.colLen_anti 0 r (Nat.zero_le r); omega
  rw [htel, colLen_eq_zero_of_rowLen_le (le_rfl : μ.rowLen 0 ≤ μ.rowLen 0), Nat.sub_zero]

/-- Macdonald's factor $b_\mu(t) = (1 - t)^{\ell(\mu)} \prod_{i=1}^{\mu_0} [m_i(\mu)]_t!$. -/
def hlB {R : Type*} [CommRing R] (μ : YoungDiagram) (t : R) : R :=
  (1 - t) ^ μ.colLen 0 *
    ∏ i ∈ Finset.Icc 1 (μ.rowLen 0), QAnalogue.qFactorial t (μ.colLen (i - 1) - μ.colLen i)

theorem hlB_def {R : Type*} [CommRing R] (μ : YoungDiagram) (t : R) :
    hlB μ t = (1 - t) ^ μ.colLen 0 * ∏ i ∈ Finset.Icc 1 (μ.rowLen 0),
      QAnalogue.qFactorial t (μ.colLen (i - 1) - μ.colLen i) := (rfl)

@[simp] theorem map_hlB {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (μ : YoungDiagram) (t : R) : f (hlB μ t) = hlB μ (f t) := by
  simp only [hlB_def, map_mul, map_pow, map_sub, map_one, map_prod, QAnalogue.map_qFactorial]

@[simp, grind =] theorem hlB_bot {R : Type*} [CommRing R] (t : R) :
    hlB (⊥ : YoungDiagram) t = 1 := by simp [hlB_def]

@[simp, grind =] theorem hlB_eval_zero {R : Type*} [CommRing R] (μ : YoungDiagram) :
    hlB μ (0 : R) = 1 := by
  rw [hlB_def, sub_zero, one_pow, one_mul]; refine Finset.prod_eq_one fun i _ ↦ ?_
  induction μ.colLen (i - 1) - μ.colLen i with
  | zero => simp
  | succ m ih =>
    rw [QAnalogue.qFactorial_succ, ih, one_mul, QAnalogue.qInt_succ', zero_mul, add_zero]

/-- $q$-Pochhammer product form $b_\mu(t) = \prod_{i=1}^{\mu_0} (t; t)_{m_i(\mu)}$. -/
theorem hlB_eq_prod_qPochhammer {R : Type*} [CommRing R] (μ : YoungDiagram) (t : R) :
    hlB μ t = ∏ i ∈ Finset.Icc 1 (μ.rowLen 0),
        QAnalogue.qPochhammer t t (μ.colLen (i - 1) - μ.colLen i) := by
  rw [hlB_def, ← sum_colLen_sub_succ μ, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦
    (QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial t _).symm

/-- Double-product form $b_\mu(t) = \prod_{i=1}^{\mu_0} \prod_{k=1}^{m_i(\mu)} (1 - t^k)$. -/
theorem hlB_eq_prod_Icc {R : Type*} [CommRing R] (μ : YoungDiagram) (t : R) :
    hlB μ t = ∏ i ∈ Finset.Icc 1 (μ.rowLen 0),
        ∏ k ∈ Finset.Icc 1 (μ.colLen (i - 1) - μ.colLen i), (1 - t ^ k) := by
  rw [hlB_eq_prod_qPochhammer]
  exact Finset.prod_congr rfl fun _ _ ↦ QAnalogue.qPochhammer_self_eq_prod_Icc t _

/-- Positivity of $b_\mu(t)$ for real $0 \le t < 1$. -/
theorem hlB_pos (μ : YoungDiagram) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < hlB μ t := by
  rw [hlB_eq_prod_Icc]; refine Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  linarith [pow_lt_one₀ ht0 ht1 (by omega : k ≠ 0)]

/-- Unipotent centralizer order $a_\mu(q) = q^{|\mu| + 2 n(\mu)} b_\mu(q^{-1})$ over a field. -/
def hlCentralizerA {F : Type*} [Field F] (μ : YoungDiagram) (q : F) : F :=
  q ^ (μ.card + 2 * μ.rowWeight) * hlB μ q⁻¹

theorem hlCentralizerA_def {F : Type*} [Field F] (μ : YoungDiagram) (q : F) :
    hlCentralizerA μ q = q ^ (μ.card + 2 * μ.rowWeight) * hlB μ q⁻¹ := (rfl)

@[simp, grind =] theorem hlCentralizerA_bot {F : Type*} [Field F] (q : F) :
    hlCentralizerA (⊥ : YoungDiagram) q = 1 := by simp [hlCentralizerA_def, YoungDiagram.card]

/-- Positivity of $a_\mu(q)$ for real $q > 1$. -/
theorem hlCentralizerA_pos (μ : YoungDiagram) {q : ℝ} (hq : 1 < q) : 0 < hlCentralizerA μ q :=
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  mul_pos (pow_pos hq0 _) (hlB_pos μ (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq))

/-- The $t$-deformation factor $\prod_{k \in \rho} (1 - t^k)$ for $\rho \vdash n$. -/
def zPartDeformedFactor {R : Type*} [CommRing R] {n : ℕ} (ρ : n.Partition) (t : R) : R :=
  (ρ.parts.map fun k ↦ 1 - t ^ k).prod

theorem zPartDeformedFactor_def {R : Type*} [CommRing R] {n : ℕ} (ρ : n.Partition) (t : R) :
    zPartDeformedFactor ρ t = (ρ.parts.map fun k ↦ 1 - t ^ k).prod := (rfl)

@[simp] theorem map_zPartDeformedFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (ρ : n.Partition) (t : R) :
    f (zPartDeformedFactor ρ t) = zPartDeformedFactor ρ (f t) := by
  simp [zPartDeformedFactor_def, map_multiset_prod, Multiset.map_map]

@[simp, grind =] theorem zPartDeformedFactor_eval_zero {R : Type*} [CommRing R] {n : ℕ}
    (ρ : n.Partition) : zPartDeformedFactor ρ (0 : R) = 1 :=
  Multiset.prod_eq_one fun _ hx ↦ by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx; rw [zero_pow (ρ.parts_pos hk).ne', sub_zero]

@[simp, grind =] theorem zPartDeformedFactor_zero {R : Type*} [CommRing R]
    (ρ : (0 : ℕ).Partition) (t : R) : zPartDeformedFactor ρ t = 1 := by
  rw [Subsingleton.elim ρ (_root_.Nat.Partition.indiscrete 0), zPartDeformedFactor_def]; simp

@[simp, grind =] theorem zPartDeformedFactor_indiscrete {R : Type*} [CommRing R] {n : ℕ}
    (hn : n ≠ 0) (t : R) :
    zPartDeformedFactor (_root_.Nat.Partition.indiscrete n) t = 1 - t ^ n := by
  simp [zPartDeformedFactor_def, hn]

theorem zPartDeformedFactor_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (ρ : n.Partition) {t : R} (ht : ∀ k ∈ ρ.parts, 1 - t ^ k ≠ 0) :
    zPartDeformedFactor ρ t ≠ 0 :=
  Multiset.prod_ne_zero fun h0 ↦ by
    obtain ⟨k, hk, hk0⟩ := Multiset.mem_map.mp h0; exact ht k hk hk0

/-- The $t$-deformed centralizer weight $z_\rho(t) = z_\rho / \prod_{k \in \rho} (1 - t^k)$. -/
def zPartDeformed {F : Type*} [Field F] {n : ℕ} (ρ : n.Partition) (t : F) : F :=
  (zPart ρ : F) / zPartDeformedFactor ρ t

theorem zPartDeformed_def {F : Type*} [Field F] {n : ℕ} (ρ : n.Partition) (t : F) :
    zPartDeformed ρ t = (zPart ρ : F) / zPartDeformedFactor ρ t := (rfl)

@[simp, grind =] theorem zPartDeformed_zero {F : Type*} [Field F] {n : ℕ} (ρ : n.Partition) :
    zPartDeformed ρ (0 : F) = (zPart ρ : F) := by
  rw [zPartDeformed_def, zPartDeformedFactor_eval_zero, div_one]

/-- Nonvanishing of $z_\rho(t)$ in characteristic zero when $1 - t^k \ne 0$ for $k \in \rho$. -/
theorem zPartDeformed_ne_zero {F : Type*} [Field F] [CharZero F] {n : ℕ} (ρ : n.Partition)
    {t : F} (ht : ∀ k ∈ ρ.parts, 1 - t ^ k ≠ 0) : zPartDeformed ρ t ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr (zPart_pos ρ).ne') (zPartDeformedFactor_ne_zero ρ ht)

@[simp, grind =] theorem zPartDeformed_single_row {F : Type*} [Field F] {n : ℕ} (hn : n ≠ 0)
    (t : F) : zPartDeformed (_root_.Nat.Partition.indiscrete n) t = (n : F) / (1 - t ^ n) := by
  rw [zPartDeformed_def, zPart_indiscrete hn, zPartDeformedFactor_indiscrete hn]

private theorem mem_Icc_of_mem_parts {n k : ℕ} {ρ : n.Partition} (hk : k ∈ ρ.parts) :
    k ∈ Finset.Icc 1 n :=
  Finset.mem_Icc.mpr ⟨ρ.parts_pos hk, ρ.parts_sum ▸ Multiset.le_sum_of_mem hk⟩
end Normalizations

/-! ### Stable Hall–Littlewood symmetric functions and the deformed Hall inner product -/
section StableHallLittlewood
variable (R : Type*) [CommRing R]

/-- The **stable Hall–Littlewood symmetric function** $P_\mu(t) \in \Lambda_R^n$. -/
noncomputable def stableHallLittlewoodP {n : ℕ} (μ : n.Partition) (t : R) :
    stableSymmetricSubmodule R n :=
  ⟨fun d ↦ ⟨hallLittlewoodP R d (ofPartition μ) t,
      hallLittlewoodP_mem_symmetricHomogeneousSubmodule μ t⟩,
    mem_stableSymmetricSubmodule.mpr fun d ↦
      aeval_snoc_zero_hallLittlewoodP R d (ofPartition μ) t⟩

theorem stableHallLittlewoodP_def {n : ℕ} (μ : n.Partition) (t : R) :
    stableHallLittlewoodP R μ t = ⟨fun d ↦ ⟨hallLittlewoodP R d (ofPartition μ) t,
      hallLittlewoodP_mem_symmetricHomogeneousSubmodule μ t⟩,
      mem_stableSymmetricSubmodule.mpr fun d ↦
        aeval_snoc_zero_hallLittlewoodP R d (ofPartition μ) t⟩ := (rfl)
variable {R}
@[simp, grind =] theorem coe_stableSymmetricProj_stableHallLittlewoodP {n d : ℕ}
    (μ : n.Partition) (t : R) :
    (stableSymmetricProj R n d (stableHallLittlewoodP R μ t) : MvPolynomial (Fin d) R) =
      hallLittlewoodP R d (ofPartition μ) t := by
  rw [stableHallLittlewoodP_def, stableSymmetricProj_mk]

@[simp, grind =] theorem stableHallLittlewoodP_eval_zero {n : ℕ} (μ : n.Partition) :
    stableHallLittlewoodP R μ 0 = stableSchur R μ :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [hallLittlewoodP_eval_zero_ofPartition]

@[simp, grind =] theorem stableHallLittlewoodP_eval_one {n : ℕ} (μ : n.Partition) :
    stableHallLittlewoodP R μ 1 = stableMsymm R μ :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by simp [hallLittlewoodP_eval_one]

private theorem ofPartition_ones_eq_singleCol (n : ℕ) :
    ofPartition (TauCeti.Nat.Partition.ones n) = singleCol n := by
  ext ⟨i, j⟩
  change (i, j) ∈ ofPartition (TauCeti.Nat.Partition.ones n) ↔ (i, j) ∈ singleCol n
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_singleCol]
  have hcol : (ofPartition (TauCeti.Nat.Partition.ones n)).colLen 0 = n := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  by_cases hi : i < n
  · have hpos : 0 < (ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [hcol]; exact hi))
    have := YoungDiagram.rowLen_ofPartition_ones_le_one n i; rw [ite_eq_left hi]; omega
  · have hle : (ofPartition (TauCeti.Nat.Partition.ones n)).colLen 0 ≤ i := by rw [hcol]; omega
    rw [ite_eq_right hi, YoungDiagram.rowLen_eq_zero_iff.mpr hle]

@[simp, grind =] theorem stableHallLittlewoodP_ones (n : ℕ) (t : R) :
    stableHallLittlewoodP R (TauCeti.Nat.Partition.ones n) t = stableEsymm R n :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableHallLittlewoodP, coe_stableSymmetricProj_stableEsymm,
      ofPartition_ones_eq_singleCol, hallLittlewoodP_singleCol]

/-- Kostka–Foulkes expansion $s_\lambda = \sum_{\mu \vdash n} K_{\lambda,\mu}(t) P_\mu(t)$. -/
theorem stableSchur_eq_sum_kostkaFoulkes_smul_stableHallLittlewoodP {n : ℕ}
    (lam : n.Partition) (t : R) :
    stableSchur R lam = ∑ μ : n.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) •
        stableHallLittlewoodP R μ t :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableSchur, map_sum, Submodule.coe_sum,
      schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP R d lam t]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

variable (R) in
/-- **Stable Hall–Littlewood $P$-basis**: $(P_\mu(t))_{\mu \vdash n}$ is an $R$-basis of
$\Lambda_R^n$. -/
noncomputable def stableHallLittlewoodPBasis (n : ℕ) (t : R) :
    Module.Basis n.Partition R (stableSymmetricSubmodule R n) :=
  ((hallLittlewoodPBasis n R n t).reindex
      (partitionEquivSchurIndex (Fin n) n (by simp)).symm).map
    (stableSymmetricProjSemiringEquiv R (le_rfl : n ≤ n)).symm

@[simp, grind =] theorem stableHallLittlewoodPBasis_apply {n : ℕ} (μ : n.Partition) (t : R) :
    stableHallLittlewoodPBasis R n t μ = stableHallLittlewoodP R μ t :=
  (stableSymmetricProjSemiringEquiv R (le_rfl : n ≤ n)).injective <| Subtype.ext <| by
    simp [stableHallLittlewoodPBasis]

@[simp, grind =] theorem stableHallLittlewoodPBasis_repr_stableHallLittlewoodP {n : ℕ}
    (μ : n.Partition) (t : R) :
    (stableHallLittlewoodPBasis R n t).repr (stableHallLittlewoodP R μ t) =
      Finsupp.single μ 1 := by
  rw [← stableHallLittlewoodPBasis_apply, Module.Basis.repr_self]

@[simp, grind =] theorem stableHallLittlewoodPBasis_repr_stableSchur {n : ℕ}
    (lam μ : n.Partition) (t : R) :
    (stableHallLittlewoodPBasis R n t).repr (stableSchur R lam) μ =
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) := by
  rw [stableSchur_eq_sum_kostkaFoulkes_smul_stableHallLittlewoodP lam t, map_sum,
    _root_.sum_apply]
  simp only [map_smul, stableHallLittlewoodPBasis_repr_stableHallLittlewoodP, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem esymm_mul_hallLittlewoodP_ofPartition {n d : ℕ} (ν : n.Partition) (r : ℕ)
    (t : R) [DecidablePred fun μ : (n + r).Partition ↦
      (ofPartition μ).IsVerticalStrip (ofPartition ν)] :
    esymm (Fin d) R r * hallLittlewoodP R d (ofPartition ν) t =
      ∑ μ : (n + r).Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        hlPieriCoeff (ofPartition μ) (ofPartition ν) t •
          hallLittlewoodP R d (ofPartition μ) t := by
  classical
  suffices ∀ (D : YoungDiagram) (hD : D.card = n) (ξ : n.Partition), ofPartition ξ = D →
      esymm (Fin d) R r * hallLittlewoodP R d D t =
        ∑ μ : (n + r).Partition with (ofPartition μ).IsVerticalStrip D,
          hlPieriCoeff (ofPartition μ) D t • hallLittlewoodP R d (ofPartition μ) t by
    convert this (ofPartition ν) (card_ofPartition ν) ν rfl
  rintro D rfl _ _; exact esymm_mul_hallLittlewoodP R d D r t

variable (R) in
/-- **Stable Macdonald $e_r$-Pieri rule**:
$e_r \cdot P_\nu(t) = \sum_{\mu \vdash |\nu|+r,\; \mu/\nu \text{ vert}}
\psi'_{\mu/\nu}(t) P_\mu(t)$ in $\Lambda_R$. -/
theorem of_stableEsymm_mul_of_stableHallLittlewoodP {n : ℕ} (ν : n.Partition) (r : ℕ) (t : R)
    [DecidablePred fun μ : (n + r).Partition ↦
      (ofPartition μ).IsVerticalStrip (ofPartition ν)] :
    (DirectSum.of _ r (stableEsymm R r) : SymmetricFunction R) *
        DirectSum.of _ n (stableHallLittlewoodP R ν t) =
      DirectSum.of _ (n + r)
        (∑ μ : (n + r).Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
          hlPieriCoeff (ofPartition μ) (ofPartition ν) t • stableHallLittlewoodP R μ t) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [map_mul, SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
      SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableEsymm,
      coe_stableSymmetricProj_stableHallLittlewoodP, map_sum, Submodule.coe_sum,
      esymm_mul_hallLittlewoodP_ofPartition]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableHallLittlewoodP]

variable (R) in
/-- Dual Hall–Littlewood symmetric function $Q_\mu(t) = b_\mu(t) P_\mu(t) \in \Lambda_R^n$. -/
noncomputable def stableHallLittlewoodQ {n : ℕ} (μ : n.Partition) (t : R) :
    stableSymmetricSubmodule R n := hlB (ofPartition μ) t • stableHallLittlewoodP R μ t

theorem stableHallLittlewoodQ_def {n : ℕ} (μ : n.Partition) (t : R) :
    stableHallLittlewoodQ R μ t = hlB (ofPartition μ) t • stableHallLittlewoodP R μ t := (rfl)

@[simp, grind =] theorem stableHallLittlewoodQ_eval_zero {n : ℕ} (μ : n.Partition) :
    stableHallLittlewoodQ R μ 0 = stableSchur R μ := by
  rw [stableHallLittlewoodQ_def, hlB_eval_zero, one_smul, stableHallLittlewoodP_eval_zero]

variable (R) in
/-- Stable transformed Hall–Littlewood symmetric function
$H_\mu(t) = \sum_{\lambda \vdash n} K_{\lambda,\mu}(t) s_\lambda \in \Lambda_R^n$. -/
noncomputable def stableTransformedHL {n : ℕ} (μ : n.Partition) (t : R) :
    stableSymmetricSubmodule R n :=
  ∑ lam : n.Partition,
    Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) • stableSchur R lam

theorem stableTransformedHL_def {n : ℕ} (μ : n.Partition) (t : R) :
    stableTransformedHL R μ t = ∑ lam : n.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) • stableSchur R lam := (rfl)

@[simp, grind =] theorem coe_stableSymmetricProj_stableTransformedHL {n : ℕ} (d : ℕ)
    (μ : n.Partition) (t : R) :
    (stableSymmetricProj R n d (stableTransformedHL R μ t) : MvPolynomial (Fin d) R) =
      transformedHL R d (ofPartition μ) t := by
  have htr : transformedHL R d (ofPartition μ) t = ∑ lam : n.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) •
        schurPoly (Fin d) R lam := by
    suffices ∀ (D : YoungDiagram) (_ : D.card = n) (ξ : n.Partition), ofPartition ξ = D →
        transformedHL R d D t = ∑ lam : n.Partition,
          Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam ξ) •
            schurPoly (Fin d) R lam from this (ofPartition μ) (card_ofPartition μ) μ rfl
    rintro D rfl ξ hξ
    rw [transformedHL_def,
      YoungDiagram.ofPartition_injective ((ofPartition_shapePartition D).trans hξ.symm)]
  rw [stableTransformedHL_def, map_sum, Submodule.coe_sum, htr]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableSchur]

@[simp, grind =] theorem stableTransformedHL_eval_zero {n : ℕ} (μ : n.Partition) :
    stableTransformedHL R μ 0 = stableSchur R μ :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableTransformedHL, transformedHL_eval_zero_eq_schur,
      coe_stableSymmetricProj_stableSchur, schurPoly_eq_rename, rename_diagramSchurPoly]

@[simp, grind =] theorem stableSchurBasis_repr_stableTransformedHL {n : ℕ}
    (μ lam : n.Partition) (t : R) :
    (stableSchurBasis R n).repr (stableTransformedHL R μ t) lam =
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) := by
  rw [stableTransformedHL_def, map_sum, _root_.sum_apply]
  simp only [map_smul, ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Pairing $H_\mu(t)$ on the left under `stableHallInner` extracts the $\mu$-coordinate in the
Hall–Littlewood $P$-basis. -/
theorem stableHallInner_stableTransformedHL_left {n : ℕ} (μ : n.Partition) (t : R)
    (f : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableTransformedHL R μ t) f =
      (stableHallLittlewoodPBasis R n t).repr f μ := by
  have heq : stableHallInner R n (stableTransformedHL R μ t) =
      (FunLike.evalLinearMap R _ μ).comp (stableHallLittlewoodPBasis R n t).repr.toLinearMap :=
    (stableSchurBasis R n).ext fun _ ↦ by simp [stableHallInner_stableSchur_right]
  exact LinearMap.congr_fun heq f

/-- **Undeformed Hall duality**: $\langle H_\mu(t), P_\lambda(t) \rangle_0 = \delta_{\mu,\lambda}$
over any commutative ring $R$. -/
theorem stableHallInner_stableTransformedHL_stableHallLittlewoodP {n : ℕ}
    (μ lam : n.Partition) (t : R) :
    stableHallInner R n (stableTransformedHL R μ t) (stableHallLittlewoodP R lam t) =
      if μ = lam then 1 else 0 := by
  rw [stableHallInner_stableTransformedHL_left,
    stableHallLittlewoodPBasis_repr_stableHallLittlewoodP, Finsupp.single_apply]

end StableHallLittlewood

section DeformedInnerProduct

variable (F : Type*) [Field F] [CharZero F]

/-- The **plethystic scaling operator** $\varphi_t : \Lambda_F^n \to \Lambda_F^n$ sending
$p_\rho \mapsto \bigl(\prod_{k \in \rho} (1 - t^k)\bigr) p_\rho$. -/
noncomputable def plethysticScale (n : ℕ) (t : F) :
    stableSymmetricSubmodule F n →ₗ[F] stableSymmetricSubmodule F n :=
  (stablePsumBasis F n).constr F fun ρ ↦ zPartDeformedFactor ρ t • stablePsumPart F ρ

theorem plethysticScale_def (n : ℕ) (t : F) :
    plethysticScale F n t = (stablePsumBasis F n).constr F fun ρ ↦
      zPartDeformedFactor ρ t • stablePsumPart F ρ := (rfl)

@[simp, grind =] theorem plethysticScale_stablePsumPart {n : ℕ} (ρ : n.Partition) (t : F) :
    plethysticScale F n t (stablePsumPart F ρ) =
      zPartDeformedFactor ρ t • stablePsumPart F ρ := by
  rw [plethysticScale_def]
  simpa only [stablePsumBasis_apply] using Module.Basis.constr_basis (stablePsumBasis F n) F
    (fun ξ ↦ zPartDeformedFactor ξ t • stablePsumPart F ξ) ρ

@[simp] theorem plethysticScale_zero (n : ℕ) : plethysticScale F n (0 : F) = LinearMap.id :=
  (stablePsumBasis F n).ext fun ρ ↦ by simp

/-- The **$t$-deformed Hall inner product** $\langle \cdot, \cdot \rangle_t$ on $\Lambda_F^n$,
with $\langle p_\rho, p_{\rho'} \rangle_t = \delta_{\rho,\rho'} z_\rho(t)$. -/
noncomputable def stableHallInnerDeformed (n : ℕ) (t : F) :
    LinearMap.BilinForm F (stableSymmetricSubmodule F n) :=
  (stablePsumBasis F n).constr F fun ρ ↦
    (stablePsumBasis F n).constr F fun ρ' ↦ if ρ = ρ' then zPartDeformed ρ t else 0

theorem stableHallInnerDeformed_def (n : ℕ) (t : F) :
    stableHallInnerDeformed F n t = (stablePsumBasis F n).constr F fun ρ ↦
      (stablePsumBasis F n).constr F fun ρ' ↦ if ρ = ρ' then zPartDeformed ρ t else 0 := (rfl)

@[simp, grind =] theorem stableHallInnerDeformed_stablePsumPart {n : ℕ} (ρ ρ' : n.Partition)
    (t : F) :
    stableHallInnerDeformed F n t (stablePsumPart F ρ) (stablePsumPart F ρ') =
      if ρ = ρ' then zPartDeformed ρ t else 0 := by
  rw [stableHallInnerDeformed_def, ← stablePsumBasis_apply, ← stablePsumBasis_apply,
    Module.Basis.constr_basis, Module.Basis.constr_basis]

variable {F}

theorem stableHallInnerDeformed_comm {n : ℕ} (t : F) (f g : stableSymmetricSubmodule F n) :
    stableHallInnerDeformed F n t f g = stableHallInnerDeformed F n t g f :=
  have heq : stableHallInnerDeformed F n t = (stableHallInnerDeformed F n t).flip :=
    LinearMap.BilinForm.ext_basis (stablePsumBasis F n) fun ρ ρ' ↦ by
      simp only [LinearMap.BilinForm.flip_apply, stablePsumBasis_apply,
        stableHallInnerDeformed_stablePsumPart]
      by_cases h : ρ = ρ' <;> simp [h, Ne.symm]
  congrFun (congrArg DFunLike.coe (LinearMap.congr_fun heq f)) g

variable (F) in
theorem stableHallInnerDeformed_symm (n : ℕ) (t : F) : (stableHallInnerDeformed F n t).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (stableHallInnerDeformed_comm t)

variable (F) in
theorem stableHallInnerDeformed_zero_eq_stableHallInner (n : ℕ) :
    stableHallInnerDeformed F n 0 = stableHallInner F n :=
  LinearMap.BilinForm.ext_basis (stablePsumBasis F n) fun _ _ ↦ by simp

/-- **Plethystic adjointness**: when $1 - t^k \ne 0$ for all $1 \le k \le n$,
$\langle \varphi_t(f), g \rangle_t = \langle f, g \rangle_0$. -/
theorem stableHallInnerDeformed_plethysticScale_left {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (f g : stableSymmetricSubmodule F n) :
    stableHallInnerDeformed F n t (plethysticScale F n t f) g = stableHallInner F n f g :=
  have heq : (stableHallInnerDeformed F n t).compLeft (plethysticScale F n t) =
      stableHallInner F n :=
    LinearMap.BilinForm.ext_basis (stablePsumBasis F n) fun ρ ρ' ↦ by
      simp only [LinearMap.BilinForm.compLeft_apply, stablePsumBasis_apply,
        plethysticScale_stablePsumPart, map_smul, LinearMap.smul_apply,
        stableHallInnerDeformed_stablePsumPart, stableHallInner_stablePsumPart, smul_eq_mul]
      by_cases h : ρ = ρ'
      · subst h
        have hne := zPartDeformedFactor_ne_zero ρ fun k hk ↦ ht k (mem_Icc_of_mem_parts hk)
        simp [zPartDeformed_def, mul_div_cancel₀ _ hne]
      · simp [h]
  congrFun (congrArg DFunLike.coe (LinearMap.congr_fun heq f)) g

/-- **Deformed Hall duality**: when $1 - t^k \ne 0$ for all $1 \le k \le n$,
$\langle \varphi_t(H_\mu(t)), P_\lambda(t) \rangle_t = \delta_{\mu,\lambda}$. -/
theorem stableHallInnerDeformed_plethysticTransformedHL_stableHallLittlewoodP {n : ℕ}
    (μ lam : n.Partition) {t : F} (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) :
    stableHallInnerDeformed F n t (plethysticScale F n t (stableTransformedHL F μ t))
        (stableHallLittlewoodP F lam t) = if μ = lam then 1 else 0 := by
  rw [stableHallInnerDeformed_plethysticScale_left ht,
    stableHallInner_stableTransformedHL_stableHallLittlewoodP]

end DeformedInnerProduct

/-! ### Green polynomials $X^\lambda_\rho(t)$ -/

section GreenPolynomials

/-- **Green polynomial** $X^\lambda_\rho(t) = \sum_{\mu \vdash n} \chi^\mu(\rho) K_{\mu,\lambda}(t)
\in \mathbb{Z}[t]$ (Macdonald III.7). -/
noncomputable def greenPoly {n : ℕ} (lam ρ : n.Partition) : ℤ[X] :=
  ∑ μ : n.Partition, spechtCharValue μ ρ • kostkaFoulkes μ lam

theorem greenPoly_def {n : ℕ} (lam ρ : n.Partition) :
    greenPoly lam ρ = ∑ μ : n.Partition, spechtCharValue μ ρ • kostkaFoulkes μ lam := (rfl)

/-- **Specialization at $t = 0$**: $X^\lambda_\rho(0) = \chi^\lambda(\rho)$. -/
@[simp] theorem eval_zero_greenPoly {n : ℕ} (lam ρ : n.Partition) :
    (greenPoly lam ρ).eval 0 = spechtCharValue lam ρ := by
  rw [greenPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, eval_zero_kostkaFoulkes,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem eval₂_zsmul_int {R : Type*} [CommRing R] (t : R) (k : ℤ) (p : ℤ[X]) :
    Polynomial.eval₂ (Int.castRingHom R) t (k • p) =
      (k : R) * Polynomial.eval₂ (Int.castRingHom R) t p := by
  rw [← Polynomial.coe_eval₂RingHom, map_zsmul, zsmul_eq_mul]

/-- **Power-sum expansion in Hall–Littlewood polynomials**:
$p_\rho = \sum_{\lambda \vdash n} X^\lambda_\rho(t) P_\lambda(t)$ over any commutative ring $R$. -/
theorem stablePsumPart_eq_sum_greenPoly_smul_stableHallLittlewoodP {R : Type*} [CommRing R]
    {n : ℕ} (ρ : n.Partition) (t : R) :
    stablePsumPart R ρ = ∑ lam : n.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (greenPoly lam ρ) •
        stableHallLittlewoodP R lam t := by
  rw [stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur]
  simp_rw [stableSchur_eq_sum_kostkaFoulkes_smul_stableHallLittlewoodP _ t, Finset.smul_sum,
    ← smul_assoc]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [greenPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.coe_eval₂RingHom, eval₂_zsmul_int, ← Int.cast_smul_eq_zsmul R, smul_eq_mul]

/-- Inverse Frobenius formula $s_\mu = \sum_{\rho \vdash n} (\chi^\mu(\rho) / z_\rho) p_\rho$. -/
theorem stableSchur_eq_sum_spechtCharValue_div_zPart_smul_stablePsumPart {F : Type*} [Field F]
    [CharZero F] {n : ℕ} (μ : n.Partition) :
    stableSchur F μ = ∑ ρ : n.Partition,
      ((spechtCharValue μ ρ : F) / (zPart ρ : F)) • stablePsumPart F ρ := by
  refine sub_eq_zero.mp ((nondegenerate_stableHallInner (R := F) (n := n)).1 _ fun g ↦ ?_)
  have h0 (τ : n.Partition) : stableHallInner F n (stableSchur F μ - ∑ ρ : n.Partition,
        ((spechtCharValue μ ρ : F) / (zPart ρ : F)) • stablePsumPart F ρ)
        (stablePsumPart F τ) = 0 := by
    rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
      stableHallInner_comm (stableSchur F μ), stableHallInner_stablePsumPart_stableSchur]
    simp only [map_smul, LinearMap.smul_apply, stableHallInner_stablePsumPart, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (zPart_pos τ).ne'), sub_self]
  rw [← (stablePsumBasis F n).sum_repr g, map_sum]
  exact Finset.sum_eq_zero fun τ _ ↦ by rw [map_smul, stablePsumBasis_apply, h0 τ, smul_zero]

/-- Pairing $H_\lambda(t)$ with $p_\rho$ under `stableHallInner` gives $X^\lambda_\rho(t)$. -/
theorem stableHallInner_stableTransformedHL_stablePsumPart {R : Type*} [CommRing R] {n : ℕ}
    (lam ρ : n.Partition) (t : R) :
    stableHallInner R n (stableTransformedHL R lam t) (stablePsumPart R ρ) =
      Polynomial.eval₂ (Int.castRingHom R) t (greenPoly lam ρ) := by
  rw [stableTransformedHL_def, map_sum, LinearMap.sum_apply, greenPoly_def,
    ← Polynomial.coe_eval₂RingHom, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.coe_eval₂RingHom, map_smul, LinearMap.smul_apply, stableHallInner_comm,
      stableHallInner_stablePsumPart_stableSchur, eval₂_zsmul_int, smul_eq_mul, mul_comm]

/-- **Power-sum expansion of $H_\lambda(t)$**:
$H_\lambda(t) = \sum_{\rho \vdash n} \frac{X^\lambda_\rho(t)}{z_\rho} p_\rho$. -/
theorem stableTransformedHL_eq_sum_greenPoly_smul_stablePsumPart {F : Type*} [Field F]
    [CharZero F] {n : ℕ} (lam : n.Partition) (t : F) :
    stableTransformedHL F lam t = ∑ ρ : n.Partition,
      (Polynomial.eval₂ (Int.castRingHom F) t (greenPoly lam ρ) / (zPart ρ : F)) •
        stablePsumPart F ρ := by
  rw [stableTransformedHL_def]
  simp_rw [stableSchur_eq_sum_spechtCharValue_div_zPart_smul_stablePsumPart, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← Finset.sum_smul, greenPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum,
    Finset.sum_div]
  exact congrArg (· • _) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.coe_eval₂RingHom, eval₂_zsmul_int]; ring)

/-- **Power-sum expansion of $\varphi_t(H_\lambda(t))$**:
$\varphi_t(H_\lambda(t)) = \sum_{\rho \vdash n} \frac{X^\lambda_\rho(t)}{z_\rho(t)} p_\rho$. -/
theorem plethysticTransformedHL_eq_sum_greenPoly_smul_stablePsumPart {F : Type*} [Field F]
    [CharZero F] {n : ℕ} (lam : n.Partition) {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) :
    plethysticScale F n t (stableTransformedHL F lam t) = ∑ ρ : n.Partition,
      (Polynomial.eval₂ (Int.castRingHom F) t (greenPoly lam ρ) / zPartDeformed ρ t) •
        stablePsumPart F ρ := by
  rw [stableTransformedHL_eq_sum_greenPoly_smul_stablePsumPart, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, plethysticScale_stablePsumPart, smul_smul, zPartDeformed_def]
  have hne := zPartDeformedFactor_ne_zero ρ fun k hk ↦ ht k (mem_Icc_of_mem_parts hk)
  have hz : (zPart ρ : F) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos ρ).ne'
  congr 1; field_simp [hne, hz]

/-- **Deformed Hall pairing with power sums**:
$\langle \varphi_t(H_\lambda(t)), p_\rho \rangle_t = X^\lambda_\rho(t)$. -/
theorem stableHallInnerDeformed_plethysticTransformedHL_stablePsumPart {F : Type*} [Field F]
    [CharZero F] {n : ℕ} (lam ρ : n.Partition) {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) :
    stableHallInnerDeformed F n t (plethysticScale F n t (stableTransformedHL F lam t))
        (stablePsumPart F ρ) = Polynomial.eval₂ (Int.castRingHom F) t (greenPoly lam ρ) := by
  rw [stableHallInnerDeformed_plethysticScale_left ht,
    stableHallInner_stableTransformedHL_stablePsumPart]
end GreenPolynomials

/-! ### Littlewood's infinite principal specialization of Schur functions -/
section PrincipalSpecialization

/-- **Sum of hook lengths**: $\sum_{c \in \mu} h_\mu(c) = |\mu| + b(\mu) + b(\mu')$. -/
theorem sum_hookLength_eq (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.hookLength c = μ.card + μ.rowWeight + μ.transpose.rowWeight := by
  have hrows (f : ℕ × ℕ → ℕ) : ∑ c ∈ μ.cells, f c =
      ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.range (μ.rowLen i), f (i, j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ hc ↦ Finset.mem_range.mpr
      (YoungDiagram.lt_colLen_zero_of_mem (by simpa using hc))) f]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← YoungDiagram.row, YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
  have hcols (f : ℕ × ℕ → ℕ) : ∑ c ∈ μ.cells, f c =
      ∑ j ∈ Finset.range (μ.rowLen 0), ∑ i ∈ Finset.range (μ.colLen j), f (i, j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun ⟨a, _⟩ hc ↦
      Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp (by simpa using hc)).trans_le
        (μ.rowLen_anti 0 a a.zero_le))) f]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← YoungDiagram.col, YoungDiagram.col_eq_prod, Finset.sum_product]; simp
  have harm : ∑ c ∈ μ.cells, μ.armLength c = μ.transpose.rowWeight := by
    rw [← YoungDiagram.sum_cells_snd_eq_rowWeight_transpose, hrows, hrows]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_range_reflect (fun j ↦ j) (μ.rowLen i)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [YoungDiagram.armLength_def]; dsimp only; omega
  have hleg : ∑ c ∈ μ.cells, μ.legLength c = μ.rowWeight := by
    rw [YoungDiagram.rowWeight_def, hcols, hcols]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_range_reflect (fun i ↦ i) (μ.colLen j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [YoungDiagram.legLength_def]; dsimp only; omega
  simp_rw [YoungDiagram.hookLength_def, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, harm, hleg]; rw [← YoungDiagram.card]; omega

private noncomputable def principalPsumSpecDeg (F : Type*) [Field F] [CharZero F] (q : F)
    (n : ℕ) : stableSymmetricSubmodule F n →ₗ[F] F :=
  (stablePsumBasis F n).constr F fun ρ ↦ (ρ.parts.map fun m ↦ (q ^ m - 1)⁻¹).prod

private theorem principalPsumSpecDeg_stablePsumPart (F : Type*) [Field F] [CharZero F] (q : F)
    {n : ℕ} (ρ : n.Partition) : principalPsumSpecDeg F q n (stablePsumPart F ρ) =
      (ρ.parts.map fun m ↦ (q ^ m - 1)⁻¹).prod := by
  rw [principalPsumSpecDeg, ← stablePsumBasis_apply, Module.Basis.constr_basis]

private theorem stableSymmetricMul_stablePsumPart (F : Type*) [CommSemiring F] {i j : ℕ}
    (ρ₁ : i.Partition) (ρ₂ : j.Partition) :
    stableSymmetricMul F i j (stablePsumPart F ρ₁) (stablePsumPart F ρ₂) =
      stablePsumPart F ⟨ρ₁.parts + ρ₂.parts,
        fun {k} hk ↦ (Multiset.mem_add.mp hk).elim ρ₁.parts_pos ρ₂.parts_pos,
        by simp [ρ₁.parts_sum, ρ₂.parts_sum]⟩ :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext <| by
    simp [coe_stableSymmetricProj_stableSymmetricMul, psumPart, Multiset.map_add,
      Multiset.prod_add]

/-- The **infinite principal specialization homomorphism** $\Lambda_F \to F$ sending each power-sum
generator $p_m$ ($m \ge 1$) to $(q^m - 1)^{-1}$ (corresponding to $x_k = q^{-(k+1)}$). -/
noncomputable def principalPsumSpec (F : Type*) [Field F] [CharZero F] (q : F) :
    SymmetricFunction F →ₐ[F] F :=
  DirectSum.toAlgebra F _ (principalPsumSpecDeg F q)
    (by
      change principalPsumSpecDeg F q 0 (stableSymmetricOne F) = 1
      rw [← stablePsumPart_zero F (_root_.Nat.Partition.indiscrete 0),
        principalPsumSpecDeg_stablePsumPart]; simp)
    (fun {i j} f g ↦ by
      rw [gMul_mul_stableSymmetricSubmodule, ← (stablePsumBasis F i).sum_repr f,
        ← (stablePsumBasis F j).sum_repr g]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [stablePsumBasis_apply, stablePsumBasis_apply, stableSymmetricMul_stablePsumPart,
        principalPsumSpecDeg_stablePsumPart, principalPsumSpecDeg_stablePsumPart,
        principalPsumSpecDeg_stablePsumPart, Multiset.map_add, Multiset.prod_add]; ring)

@[simp] theorem principalPsumSpec_of_stablePsumPart (F : Type*) [Field F] [CharZero F] (q : F)
    {n : ℕ} (ρ : n.Partition) :
    principalPsumSpec F q (DirectSum.of _ n (stablePsumPart F ρ)) =
      (ρ.parts.map fun m ↦ (q ^ m - 1)⁻¹).prod := by
  rw [principalPsumSpec, DirectSum.toAlgebra_apply]
  exact (DirectSum.toSemiring_of (fun i ↦ (principalPsumSpecDeg F q i).toAddMonoidHom) _ _ n
    (stablePsumPart F ρ)).trans (principalPsumSpecDeg_stablePsumPart F q ρ)

@[simp] theorem principalPsumSpec_of_stablePsum (F : Type*) [Field F] [CharZero F] (q : F)
    {m : ℕ} (hm : m ≠ 0) :
    principalPsumSpec F q (DirectSum.of _ m (stablePsum F hm)) = (q ^ m - 1)⁻¹ := by
  rw [← stablePsumPart_indiscrete F hm, principalPsumSpec_of_stablePsumPart]; simp [hm]

private theorem eval_mul_of_isHomogeneous {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    {n : ℕ} (hp : p.IsHomogeneous n) (c : R) (f : σ → R) :
    MvPolynomial.eval (fun i ↦ c * f i) p = c ^ n * MvPolynomial.eval f p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
      hp (MvPolynomial.mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]; ring

private theorem sum_mul_prod_erase_eq {K : Type*} [Field K] {n : ℕ} (c : n.Partition → K)
    {q : K} (hq : ∀ m ∈ Finset.Icc 1 n, q ^ m ≠ 1) :
    (∑ ρ : n.Partition, c ρ * (ρ.parts.map fun m ↦ (q ^ m - 1)⁻¹).prod) *
        (∏ τ : n.Partition, (τ.parts.map fun m ↦ q ^ m - 1).prod) =
      ∑ ρ : n.Partition,
        c ρ * ∏ τ ∈ Finset.univ.erase ρ, (τ.parts.map fun m ↦ q ^ m - 1).prod := by
  classical
  have hinv_ms (s : Multiset ℕ) (hs : ∀ m ∈ s, q ^ m - 1 ≠ 0) :
      (s.map fun m ↦ (q ^ m - 1)⁻¹).prod * (s.map fun m ↦ q ^ m - 1).prod = 1 := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [mul_mul_mul_comm, inv_mul_cancel₀ (hs a (Multiset.mem_cons_self a s)), one_mul,
        ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ)]
  have hinv := hinv_ms ρ.parts fun m hm ↦ sub_ne_zero.mpr (hq m (mem_Icc_of_mem_parts hm))
  linear_combination
    (c ρ * ∏ τ ∈ Finset.univ.erase ρ, (τ.parts.map fun m ↦ q ^ m - 1).prod) * hinv

private theorem eval_psum_geom_inv {q : ℚ} (hq1 : 1 < q) (N : ℕ) {m : ℕ} (hm : 0 < m) :
    MvPolynomial.eval (fun i : Fin N ↦ q⁻¹ ^ ((i : ℕ) + 1)) (psum (Fin N) ℚ m) =
      (q ^ m - 1)⁻¹ * (1 - (q⁻¹ ^ N) ^ m) := by
  have hq0 : q ≠ 0 := (lt_trans zero_lt_one hq1).ne'
  have hqm : q ^ m - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq1 hm.ne').ne'
  rw [psum, map_sum]
  have hterm :
      ∑ i : Fin N, MvPolynomial.eval (fun j : Fin N ↦ q⁻¹ ^ ((j : ℕ) + 1)) (X i ^ m) =
        q⁻¹ ^ m * QAnalogue.qInt (q⁻¹ ^ m) N := by
    simp only [map_pow, MvPolynomial.eval_X, QAnalogue.qInt_def, Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (q⁻¹ ^ (i + 1)) ^ m) N]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [pow_succ', mul_pow, ← pow_mul, ← pow_mul, mul_comm i m]
  have h1 : (q ^ m - 1) * q⁻¹ ^ m = 1 - q⁻¹ ^ m := by
    rw [sub_mul, one_mul, ← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  rw [hterm, eq_inv_mul_iff_mul_eq₀ hqm, ← mul_assoc, h1, QAnalogue.one_sub_mul_qInt,
    ← pow_mul, ← pow_mul, mul_comm m N]

private theorem littlewood_rat_of_one_lt {n : ℕ} (μ : n.Partition) {q : ℚ} (hq1 : 1 < q) :
    (∑ ρ : n.Partition, ((spechtCharValue μ ρ : ℚ) / (zPart ρ : ℚ)) *
          (ρ.parts.map fun m ↦ (q ^ m - 1)⁻¹).prod) *
      (∏ c ∈ (ofPartition μ).cells, (q ^ (ofPartition μ).hookLength c - 1)) =
      q ^ (ofPartition μ).transpose.rowWeight := by
  set D := ofPartition μ; have hq0 : q ≠ 0 := (lt_trans zero_lt_one hq1).ne'
  let L : ℚ[X] := (∑ ρ : n.Partition,
        Polynomial.C ((spechtCharValue μ ρ : ℚ) / (zPart ρ : ℚ)) *
          (ρ.parts.map fun m ↦
            Polynomial.C (q ^ m - 1)⁻¹ * (1 - Polynomial.X ^ m)).prod) *
    Polynomial.C (∏ c ∈ D.cells, (q ^ D.hookLength c - 1))
  let R : ℚ[X] := Polynomial.C (q ^ D.transpose.rowWeight) *
    ∏ c ∈ D.cells, (1 - Polynomial.C (q ^ c.1 * q⁻¹ ^ c.2) * Polynomial.X)
  have heval_N (N : ℕ) (hN : μ.parts.card ≤ N) :
      L.eval (q⁻¹ ^ N) = R.eval (q⁻¹ ^ N) := by
    have hL : L.eval (q⁻¹ ^ N) = MvPolynomial.eval (fun i : Fin N ↦ q⁻¹ ^ ((i : ℕ) + 1))
        (schurPoly (Fin N) ℚ μ) * ∏ c ∈ D.cells, (q ^ D.hookLength c - 1) := by
      have hschur : schurPoly (Fin N) ℚ μ = ∑ ρ : n.Partition,
            ((spechtCharValue μ ρ : ℚ) / (zPart ρ : ℚ)) • psumPart (Fin N) ℚ ρ := by
        simpa [map_sum] using congrArg
          (fun f ↦ (stableSymmetricProj ℚ n N f : MvPolynomial (Fin N) ℚ))
          (stableSchur_eq_sum_spechtCharValue_div_zPart_smul_stablePsumPart (F := ℚ) μ)
      simp only [L, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← Polynomial.coe_evalRingHom, map_sum, hschur, map_sum]; congr 1
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Algebra.smul_def,
        map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, psumPart, map_multiset_prod,
        Multiset.map_map, Polynomial.eval_multiset_prod, Multiset.map_map]; congr 1
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun m hm ↦ by
        simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
        exact (eval_psum_geom_inv hq1 N (ρ.parts_pos hm)).symm)
    have hhom : MvPolynomial.eval (fun i : Fin N ↦ q⁻¹ ^ ((i : ℕ) + 1))
          (schurPoly (Fin N) ℚ μ) = q⁻¹ ^ n *
          MvPolynomial.eval (fun i : Fin N ↦ q⁻¹ ^ (i : ℕ)) (schurPoly (Fin N) ℚ μ) := by
      simpa only [pow_succ'] using eval_mul_of_isHomogeneous
        (isHomogeneous_schurPoly (σ := Fin N) (R := ℚ) μ) q⁻¹
        (fun i : Fin N ↦ q⁻¹ ^ (i : ℕ))
    have hhook_fac : ∏ c ∈ D.cells, (q ^ D.hookLength c - 1) =
        q ^ (n + D.rowWeight + D.transpose.rowWeight) *
          ∏ c ∈ D.cells, (1 - q⁻¹ ^ D.hookLength c) := by
      rw [← card_ofPartition μ, ← sum_hookLength_eq D, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have hpow_cancel : q⁻¹ ^ n * q ^ (n + D.rowWeight + D.transpose.rowWeight) *
        q⁻¹ ^ D.rowWeight = q ^ D.transpose.rowWeight := by
      have h1 : q⁻¹ ^ n * q ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0, one_pow]
      have h2 : q ^ D.rowWeight * q⁻¹ ^ D.rowWeight = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
      rw [pow_add, pow_add]; linear_combination
        q ^ D.rowWeight * q⁻¹ ^ D.rowWeight * q ^ D.transpose.rowWeight * h1 +
          q ^ D.transpose.rowWeight * h2
    have hR : q ^ D.transpose.rowWeight * ∏ c ∈ D.cells, (1 - q⁻¹ ^ (N + c.2 - c.1)) =
        R.eval (q⁻¹ ^ N) := by
      simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      refine congrArg (q ^ D.transpose.rowWeight * ·) (Finset.prod_congr rfl fun c hc ↦ ?_)
      have hc1 : c.1 < N := lt_of_lt_of_le (YoungDiagram.lt_colLen_zero_of_mem hc)
        ((YoungDiagram.colLen_zero_ofPartition μ).trans_le hN)
      have hinv : q⁻¹ ^ (N + c.2 - c.1) * q⁻¹ ^ c.1 = q⁻¹ ^ N * q⁻¹ ^ c.2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), pow_add]
      have hc1_inv : q⁻¹ ^ c.1 * q ^ c.1 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hq0, one_pow]
      congr 1; linear_combination q ^ c.1 * hinv - q⁻¹ ^ (N + c.2 - c.1) * hc1_inv
    rw [hL, hhom, hhook_fac, ← hR]
    linear_combination q⁻¹ ^ n * q ^ (n + D.rowWeight + D.transpose.rowWeight) *
        eval_pow_schurPoly_mul_prod_one_sub_pow_hookLength (R := ℚ) μ hN q⁻¹ +
      (∏ c ∈ D.cells, (1 - q⁻¹ ^ (N + c.2 - c.1))) * hpow_cancel
  have hinf : Set.Infinite { x : ℚ | L.eval x = R.eval x } := by
    have hqinv_pos : 0 < q⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hq1)
    have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ q⁻¹ ^ (μ.parts.card + k))
      fun a b hab ↦ ?_).mono fun _ hx ↦ by
      obtain ⟨k, rfl⟩ := hx; exact heval_N (μ.parts.card + k) (Nat.le_add_right _ _)
    rcases lt_trichotomy a b with _ | rfl | _
    · exact absurd hab (pow_lt_pow_right_of_lt_one₀ hqinv_pos hqinv_lt (by omega)).ne'
    · rfl
    · exact absurd hab (pow_lt_pow_right_of_lt_one₀ hqinv_pos hqinv_lt (by omega)).ne
  have h0 := congrArg (Polynomial.eval 0) (Polynomial.eq_of_infinite_eval_eq L R hinf)
  simp only [L, R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, mul_zero, sub_zero,
    Finset.prod_const_one, mul_one] at h0
  rw [← h0, ← Polynomial.coe_evalRingHom, map_sum]; congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Multiset.map_map]; congr 1
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun m hm ↦ by simp [zero_pow (ρ.parts_pos hm).ne'])

/-- **Littlewood's infinite principal specialization of Schur functions**:
for any characteristic-zero field `F`, partition $\mu \vdash n$, and $q \in F$ with
$q^m \ne 1$ for all $1 \le m \le n$,
$$s_\mu(q^{-1}, q^{-2}, \dots) = q^{b(\mu')} \prod_{c \in \mu} (q^{h_\mu(c)} - 1)^{-1}.$$ -/
theorem principalPsumSpec_of_stableSchur {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (μ : n.Partition) {q : F} (hq : ∀ m ∈ Finset.Icc 1 n, q ^ m ≠ 1) :
    principalPsumSpec F q (DirectSum.of _ n (stableSchur F μ)) =
      q ^ (ofPartition μ).transpose.rowWeight *
        (∏ c ∈ (ofPartition μ).cells, (q ^ (ofPartition μ).hookLength c - 1))⁻¹ := by
  classical
  set D := ofPartition μ
  let fac (ρ : n.Partition) : ℚ[X] := (ρ.parts.map fun m ↦ Polynomial.X ^ m - 1).prod
  let P₁ : ℚ[X] := (∑ ρ : n.Partition,
      Polynomial.C ((spechtCharValue μ ρ : ℚ) / (zPart ρ : ℚ)) *
        ∏ τ ∈ Finset.univ.erase ρ, fac τ) *
    ∏ c ∈ D.cells, (Polynomial.X ^ D.hookLength c - 1)
  let P₂ : ℚ[X] := Polynomial.X ^ D.transpose.rowWeight * ∏ τ : n.Partition, fac τ
  have hPeq : P₁ = P₂ := Polynomial.eq_of_infinite_eval_eq P₁ P₂ <|
    (Set.infinite_range_of_injective (f := fun k : ℕ ↦ ((k + 2 : ℕ) : ℚ)) fun a b hab ↦ by
      have : a + 2 = b + 2 := Nat.cast_injective hab; omega).mono fun _ hx ↦ by
    obtain ⟨k, rfl⟩ := hx; set r : ℚ := ((k + 2 : ℕ) : ℚ)
    have hr1 : 1 < r := by dsimp only [r]; exact_mod_cast (by omega : 1 < k + 2)
    have hrne : ∀ m ∈ Finset.Icc 1 n, r ^ m ≠ 1 := fun m hm ↦
      (one_lt_pow₀ hr1 (by have := (Finset.mem_Icc.mp hm).1; omega)).ne'
    have hfac_ev (ρ : n.Partition) :
        (fac ρ).eval r = (ρ.parts.map fun m ↦ r ^ m - 1).prod := by
      simp [fac, Polynomial.eval_multiset_prod, Multiset.map_map]
    change P₁.eval r = P₂.eval r
    simp only [P₁, P₂, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hfac_ev]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, hfac_ev]
    rw [← sum_mul_prod_erase_eq (fun ρ ↦ (spechtCharValue μ ρ : ℚ) / (zPart ρ : ℚ))
      hrne, mul_right_comm, littlewood_rat_of_one_lt μ hr1]
  have haev := congrArg (Polynomial.aeval q : ℚ[X] →ₐ[ℚ] F) hPeq
  have hfac_q (ρ : n.Partition) :
      Polynomial.aeval q (fac ρ) = (ρ.parts.map fun m ↦ q ^ m - 1).prod := by
    simp [fac, map_multiset_prod, Multiset.map_map]
  have hprod_fac_ne : (∏ τ : n.Partition, (τ.parts.map fun m ↦ q ^ m - 1).prod) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Multiset.prod_ne_zero fun h0 ↦ by
      obtain ⟨m, hm, hm0⟩ := Multiset.mem_map.mp h0
      exact sub_ne_zero.mpr (hq m (mem_Icc_of_mem_parts hm)) hm0
  have hhook_ne : (∏ c ∈ D.cells, (q ^ D.hookLength c - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc ↦
      sub_ne_zero.mpr (hq (D.hookLength c) (Finset.mem_Icc.mpr
        ⟨D.hookLength_pos c, (D.hookLength_le_card hc).trans_eq (card_ofPartition μ)⟩))
  have hlhs : principalPsumSpec F q (DirectSum.of _ n (stableSchur F μ)) =
      ∑ ρ : n.Partition, ((spechtCharValue μ ρ : F) / (zPart ρ : F)) *
        (ρ.parts.map fun m ↦ (q ^ m - 1)⁻¹).prod := by
    rw [stableSchur_eq_sum_spechtCharValue_div_zPart_smul_stablePsumPart, map_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [DirectSum.of_smul, map_smul, principalPsumSpec_of_stablePsumPart, smul_eq_mul]
  rw [hlhs, eq_mul_inv_iff_mul_eq₀ hhook_ne]; refine mul_right_cancel₀ hprod_fac_ne ?_
  simp only [P₁, P₂, map_mul, map_sum, map_prod, map_pow, map_sub, map_one,
    Polynomial.aeval_C, Polynomial.aeval_X, hfac_q, eq_ratCast, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_natCast] at haev
  rw [← haev, mul_right_comm,
    sum_mul_prod_erase_eq (fun ρ ↦ (spechtCharValue μ ρ : F) / (zPart ρ : F)) hq]

/-- **Strict positivity of infinite principal specialization**: for every real $q > 1$ and every
partition $\mu \vdash n$, $s_\mu(q^{-1}, q^{-2}, \dots) > 0$. -/
theorem principalPsumSpec_of_stableSchur_pos {n : ℕ} (μ : n.Partition) {q : ℝ} (hq : 1 < q) :
    0 < principalPsumSpec ℝ q (DirectSum.of _ n (stableSchur ℝ μ)) := by
  rw [principalPsumSpec_of_stableSchur μ fun m hm ↦
    (one_lt_pow₀ hq (by have := (Finset.mem_Icc.mp hm).1; omega)).ne']
  exact mul_pos (pow_pos (lt_trans zero_lt_one hq) _) (inv_pos.mpr (Finset.prod_pos fun c _ ↦
    sub_pos.mpr (one_lt_pow₀ hq ((ofPartition μ).hookLength_pos c).ne')))

end PrincipalSpecialization

/-! ### Non-vacuity and non-tautology witnesses at $n = 2$ -/

section Witnesses

private theorem partition_two_eq_indiscrete_or_ones (μ : (2 : ℕ).Partition) :
    μ = _root_.Nat.Partition.indiscrete 2 ∨ μ = TauCeti.Nat.Partition.ones 2 := by
  have hsum := μ.parts_sum
  cases h : μ.parts.toList with
  | nil => simp [show μ.parts = 0 from by rw [← Multiset.coe_toList μ.parts, h]; rfl] at hsum
  | cons a l =>
    have ha : 0 < a := μ.parts_pos (Multiset.mem_toList.mp (by rw [h]; simp))
    cases l with
    | nil =>
      have hp : μ.parts = {a} := by rw [← Multiset.coe_toList μ.parts, h]; rfl
      rw [hp, Multiset.sum_singleton] at hsum
      exact Or.inl (Nat.Partition.ext (by simp [hp, hsum]))
    | cons b l' =>
      have hb : 0 < b := μ.parts_pos (Multiset.mem_toList.mp (by rw [h]; simp))
      cases l' with
      | nil =>
        have hp : μ.parts = {a, b} := by rw [← Multiset.coe_toList μ.parts, h]; rfl
        rw [hp, Multiset.sum_pair] at hsum; refine Or.inr (Nat.Partition.ext ?_)
        rw [hp, show a = 1 by omega, show b = 1 by omega, TauCeti.Nat.Partition.ones_parts]
        decide
      | cons _ l'' =>
        have := μ.card_parts_le
        have : μ.parts.card = l''.length + 3 := by rw [← Multiset.length_toList, h]; simp
        omega

private theorem indiscrete_two_ne_ones_two :
    _root_.Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := fun h ↦ by
  have hc := congrArg (fun μ : (2 : ℕ).Partition ↦ μ.parts.card) h
  simp [TauCeti.Nat.Partition.ones_parts] at hc

/-- Concrete evaluation $b_{(1,1)}(t) = (1 - t)(1 - t^2)$ over any commutative ring `R`. -/
theorem hlB_ofPartition_ones_two {R : Type*} [CommRing R] (t : R) :
    hlB (ofPartition (TauCeti.Nat.Partition.ones 2)) t = (1 - t) * (1 - t ^ 2) := by
  have hrow : (ofPartition (TauCeti.Nat.Partition.ones 2)).rowLen 0 = 1 := by
    rw [ofPartition_ones_eq_singleCol, rowLen_singleCol]; simp
  have hcol0 : (ofPartition (TauCeti.Nat.Partition.ones 2)).colLen 0 = 2 := by
    rw [ofPartition_ones_eq_singleCol, colLen_zero_singleCol]
  have hcol1 : (ofPartition (TauCeti.Nat.Partition.ones 2)).colLen 1 = 0 :=
    colLen_eq_zero_of_rowLen_le (by omega)
  rw [hlB_eq_prod_Icc, hrow, Finset.Icc_self, Finset.prod_singleton, Nat.sub_self, hcol0, hcol1,
    Nat.sub_zero, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), pow_one]

/-- Concrete evaluation $K_{(2),(1,1)}(t) = t$ in $\mathbb{Z}[t]$. -/
theorem kostkaFoulkes_indiscrete_ones_two :
    kostkaFoulkes (_root_.Nat.Partition.indiscrete 2) (TauCeti.Nat.Partition.ones 2) =
      Polynomial.X := by
  set p := kostkaFoulkes (_root_.Nat.Partition.indiscrete 2) (TauCeti.Nat.Partition.ones 2)
  have hdeg : p.natDegree ≤ 1 := by
    simpa [YoungDiagram.rowWeight_ofPartition_ones] using
      natDegree_kostkaFoulkes_le_rowWeight (_root_.Nat.Partition.indiscrete 2)
        (TauCeti.Nat.Partition.ones 2)
  have h1 : p.eval 1 = 1 := by
    have hhp : stableHsymmPart ℤ (TauCeti.Nat.Partition.ones 2) =
        stablePsumPart ℤ (TauCeti.Nat.Partition.ones 2) :=
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp [hsymmPart, psumPart])
    have hk := congrArg
      (fun f ↦ (stableSchurBasis ℤ 2).repr f (_root_.Nat.Partition.indiscrete 2)) hhp
    rw [stableSchurBasis_repr_stableHsymmPart, stableSchurBasis_repr_stablePsumPart,
      spechtCharValue_indiscrete] at hk
    simpa [p, eval_one_kostkaFoulkes] using hk
  have hlin : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    simpa [Finset.sum_range_succ] using
      Polynomial.as_sum_range_C_mul_X_pow' (p := p) (n := 2) (Nat.lt_succ_of_le hdeg)
  have hc0 : p.coeff 0 = 0 := by
    simp [p, Polynomial.coeff_zero_eq_eval_zero, eval_zero_kostkaFoulkes,
      indiscrete_two_ne_ones_two]
  have hc1 : p.coeff 1 = 1 := by
    have he1 := congrArg (Polynomial.eval 1) hlin
    simp only [h1, hc0, map_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one] at he1; exact he1.symm
  rw [hlin, hc0, hc1]; simp

/-- Concrete non-constant Green polynomial witness:
$X^{(1,1)}_{(2)}(t) = t - 1 \in \mathbb{Z}[t]$ (with $X^{(1,1)}_{(2)}(0) = -1$). -/
theorem greenPoly_ones_indiscrete_two :
    greenPoly (TauCeti.Nat.Partition.ones 2) (_root_.Nat.Partition.indiscrete 2) =
      Polynomial.X - 1 := by
  rw [greenPoly_def, show (Finset.univ : Finset (2 : ℕ).Partition) =
      {_root_.Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} from by
      ext μ; simp [partition_two_eq_indiscrete_or_ones],
    Finset.sum_pair indiscrete_two_ne_ones_two, spechtCharValue_indiscrete,
    spechtCharValue_ones, kostkaFoulkes_indiscrete_ones_two, kostkaFoulkes_self]
  norm_num [sub_eq_add_neg]

/-- Concrete evaluation of Littlewood's infinite principal specialization at $n = 2$, $q = 2$:
$s_{(2)}(2^{-1}, 2^{-2}, \dots) = \frac{2}{3}$. -/
theorem principalPsumSpec_of_stableSchur_indiscrete_two :
    principalPsumSpec ℚ 2
        (DirectSum.of _ 2 (stableSchur ℚ (_root_.Nat.Partition.indiscrete 2))) = 2 / 3 := by
  rw [principalPsumSpec_of_stableSchur (_root_.Nat.Partition.indiscrete 2) fun m hm ↦
    (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by have := (Finset.mem_Icc.mp hm).1; omega)).ne']
  set D := ofPartition (_root_.Nat.Partition.indiscrete 2)
  have hcol1 : D.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one 2
  have hrow0 : D.rowLen 0 = 2 := by
    rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol1, card_ofPartition]
  have hcells : D.cells = {(0, 0), (0, 1)} := by
    rw [YoungDiagram.cells_eq_of_colLen_le_one hcol1, hrow0]; decide
  have htr : D.transpose.rowWeight = 1 := by
    rw [← YoungDiagram.sum_cells_snd_eq_rowWeight_transpose, hcells]; decide
  rw [htr, hcells, Finset.prod_pair (by decide : ((0, 0) : ℕ × ℕ) ≠ (0, 1)),
    YoungDiagram.hookLength_eq_rowLen_sub_of_colLen_le_one hcol1 (by omega),
    YoungDiagram.hookLength_eq_rowLen_sub_of_colLen_le_one hcol1 (by omega), hrow0]; norm_num

end Witnesses

end TauCeti
