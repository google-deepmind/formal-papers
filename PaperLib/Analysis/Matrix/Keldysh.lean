module

public import PaperLib.Analysis.Matrix.JordanBlock
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Analysis.Analytic.TaylorHadamard
import PaperLib.Analysis.Meromorphic.GermValuation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic

/-!
# Keldysh's Theorem for Holomorphic Matrix-Valued Functions

This module proves Keldysh's theorem unconditionally under standard Lean axioms for holomorphic
matrix-valued functions $T : \Omega \to M_n(\mathbb{C})$ on an open domain $\Omega \subseteq
\mathbb{C}$, building directly on `PaperLib.Analysis.Matrix.JordanBlock`, Smith normal form over
discrete valuation rings (`Matrix.exists_smith_normal_form_of_preValuationRing`), and the
discrete valuation ring and Laurent/Taylor calculus of meromorphic germs
(`PaperLib.Analysis.Meromorphic.GermValuation`, `PaperLib.Analysis.Analytic.TaylorHadamard`).

In addition to the meromorphic resolvent decomposition
$T(\xi)^{-1} = U (\xi I_m - J)^{-1} W^* + H(\xi)$ and the algebraic multiplicity sum
$\sum_{\mu_b = \lambda} s_b = \mathrm{ord}_\lambda(\det T)$, the local and global theorems establish
the geometric multiplicity identity $\#\{b : \mu_b = \lambda\} = \dim_{\mathbb{C}} \ker T(\lambda)$,
the span of $\ker T(\lambda)$ by leading block columns of $U$, nonvanishing of leading right and
left chain vectors, and the canonical right and left generalized-eigenvector chain equations in
terms of `Matrix.entrywiseIteratedDeriv`.

## Main declarations

- **Entrywise higher derivatives**:
  `Matrix.entrywiseIteratedDeriv`, `Matrix.entrywiseIteratedDeriv_zero`,
  `Matrix.entrywiseIteratedDeriv_one`.
- **Local Smith normal form, geometric multiplicity, canonical chains, and principal part**:
  `Matrix.exists_local_keldysh_principalPart`.
- **Global Keldysh decomposition and simple-eigenvalue residue normalization**:
  `Matrix.finite_det_eq_zero_of_differentiableOn`, `Matrix.keldysh_decomposition`,
  `Matrix.keldysh_decomposition_closure`, `Matrix.keldysh_simple_eigenvalues`,
  `Matrix.keldysh_simple_eigenvalues_closure`.
- **Explicit `2 × 2` witnesses**:
  `Matrix.keldysh_witness_diag_fin_two`, `Matrix.keldysh_witness_jordanBlock_fin_two`.

## References

* Junsheng Fang, Bingzhe Hou, Chunlan Jiang, *A new version of the Gelfand-Hille theorem*,
  arXiv:2304.12663 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Metric Topology
open scoped ComplexOrder

namespace Matrix

/-! ### Entrywise higher complex derivatives of matrix-valued functions -/

/-- Entrywise $k$-th complex derivative $T^{(k)}(z) \in M_n(\mathbb{C})$ of a matrix-valued
function $T : \mathbb{C} \to M_n(\mathbb{C})$ at $z \in \mathbb{C}$. -/
def entrywiseIteratedDeriv {n : ℕ} (k : ℕ) (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ iteratedDeriv k (fun w ↦ T w i j) z

/-- Definitional unfolding of `entrywiseIteratedDeriv`. -/
theorem entrywiseIteratedDeriv_def {n : ℕ} (k : ℕ) (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    entrywiseIteratedDeriv k T z = Matrix.of fun i j ↦ iteratedDeriv k (fun w ↦ T w i j) z := rfl

@[simp, grind =] theorem entrywiseIteratedDeriv_apply {n : ℕ} (k : ℕ)
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (i j : Fin n) :
    entrywiseIteratedDeriv k T z i j = iteratedDeriv k (fun w ↦ T w i j) z := rfl

@[simp] theorem entrywiseIteratedDeriv_zero {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    entrywiseIteratedDeriv 0 T z = T z := by ext i j; simp

@[simp] theorem entrywiseIteratedDeriv_one {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    entrywiseIteratedDeriv 1 T z = Matrix.of fun i j ↦ deriv (fun w ↦ T w i j) z := by ext i j; simp

/-! ### Local Smith normal form and local Keldysh principal part -/

section LocalKeldysh

open TauCeti.meromorphicGerms

private theorem analyticAt_det {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) : AnalyticAt ℂ (fun z ↦ (T z).det) lam := by
  simp_rw [Matrix.det_apply]; refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  simpa only [Units.smul_def, zsmul_eq_mul] using
    (analyticAt_const (v := ((Equiv.Perm.sign σ : ℤ) : ℂ))).fun_mul
      (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hT (σ i) i)

private theorem analyticAt_adjugate {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) (a b : Fin n) :
    AnalyticAt ℂ (fun z ↦ (T z).adjugate a b) lam := by
  simp_rw [Matrix.adjugate_apply]
  refine analyticAt_det (T := fun z ↦ Matrix.updateRow (T z) b (Pi.single a 1)) fun i j ↦ ?_
  by_cases hi : i = b
  · subst hi; simpa only [Matrix.updateRow_self] using analyticAt_const
  · simpa only [Matrix.updateRow_ne hi] using hT i j

private theorem meromorphicAt_inv_apply {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) (a b : Fin n) :
    MeromorphicAt (fun z ↦ (T z)⁻¹ a b) lam := by
  rw [show (fun z ↦ (T z)⁻¹ a b) = fun z ↦ (T z).det⁻¹ * (T z).adjugate a b from funext fun z ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']]
  exact (analyticAt_det hT).meromorphicAt.inv.mul (analyticAt_adjugate hT a b).meromorphicAt

private theorem coe_finset_sum_meromorphicGerms {ι : Type*} (lam : ℂ) (S : Finset ι)
    (f : ι → TauCeti.meromorphicGerms ℂ lam) (g : ι → ℂ → ℂ)
    (hfg : ∀ x ∈ S, (f x : Germ (𝓝[≠] lam) ℂ) = (g x : ℂ → ℂ)) :
    ((∑ x ∈ S, f x : TauCeti.meromorphicGerms ℂ lam) : Germ (𝓝[≠] lam) ℂ) =
      (fun z ↦ ∑ x ∈ S, g x z : ℂ → ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [ZeroMemClass.coe_zero]; exact Germ.coe_zero.symm
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, AddMemClass.coe_add, hfg x (Finset.mem_insert_self x S),
      ih fun y hy ↦ hfg y (Finset.mem_insert_of_mem hy), ← Germ.coe_add]
    exact Germ.coe_eq.mpr (.of_forall fun z ↦ by simp [Finset.sum_insert hx])

private theorem coe_finset_prod_meromorphicGerms {ι : Type*} (lam : ℂ) (S : Finset ι)
    (f : ι → TauCeti.meromorphicGerms ℂ lam) (g : ι → ℂ → ℂ)
    (hfg : ∀ x ∈ S, (f x : Germ (𝓝[≠] lam) ℂ) = (g x : ℂ → ℂ)) :
    ((∏ x ∈ S, f x : TauCeti.meromorphicGerms ℂ lam) : Germ (𝓝[≠] lam) ℂ) =
      (fun z ↦ ∏ x ∈ S, g x z : ℂ → ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [OneMemClass.coe_one]; exact Germ.coe_one.symm
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, MulMemClass.coe_mul, hfg x (Finset.mem_insert_self x S),
      ih fun y hy ↦ hfg y (Finset.mem_insert_of_mem hy), ← Germ.coe_mul]
    exact Germ.coe_eq.mpr (.of_forall fun z ↦ by simp [Finset.prod_insert hx])

private theorem taylor_truncation_sub_mem_orderGE (lam : ℂ)
    (φ : (valuation (𝕜 := ℂ) lam).valuationSubring) (k : ℕ) :
    φ.val - ∑ p : Fin k, algebraMap ℂ (TauCeti.meromorphicGerms ℂ lam)
      ((laurentSeries lam φ.val).coeff (p.val : ℤ)) * (coordinate lam) ^ p.val ∈ orderGE lam k := by
  rw [mem_orderGE, ← orderTop_laurentSeries, HahnSeries.le_orderTop_iff_forall]
  intro m hm; have hm_lt : m < (k : ℤ) := WithTop.coe_lt_coe.mp hm
  rw [map_sub, map_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hterm (p : Fin k) : (laurentSeries lam (algebraMap ℂ (TauCeti.meromorphicGerms ℂ lam)
      ((laurentSeries lam φ.val).coeff (p.val : ℤ)) * (coordinate lam) ^ p.val)).coeff m =
      if m = (p.val : ℤ) then (laurentSeries lam φ.val).coeff (p.val : ℤ) else 0 := by
    rw [map_mul, AlgHom.commutes, map_pow, laurentSeries_coordinate,
      LaurentSeries.algebraMap_apply, HahnSeries.single_pow, one_pow, nsmul_one,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hm0 : m < 0
  · have hφ0 : (0 : WithTop ℤ) ≤ (laurentSeries lam φ.val).orderTop := by
      rw [orderTop_laurentSeries]
      exact (mem_orderGE _ _).mp (mem_valuationSubring_iff_mem_orderGE.mp φ.property)
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hm0).trans_le hφ0),
      Finset.sum_eq_zero (fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega), sub_zero]
  · let p₀ : Fin k := ⟨m.toNat, by omega⟩
    have hp₀ : (p₀.val : ℤ) = m := by simp [p₀]; omega
    rw [Finset.sum_eq_single p₀ (fun p _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      (hne (Fin.ext (by omega))).elim) (fun hp ↦ (hp (Finset.mem_univ p₀)).elim)]; simp [hp₀]

private theorem single_block_keldysh_regular (lam : ℂ) (k : ℕ)
    (q l : (valuation (𝕜 := ℂ) lam).valuationSubring) :
    q.val * (coordinate lam ^ k)⁻¹ * l.val - ∑ p : Fin k, ∑ r : Fin k, (if p.val ≤ r.val then
      algebraMap ℂ (TauCeti.meromorphicGerms ℂ lam)
        ((laurentSeries lam q.val).coeff (p.val : ℤ) *
          (laurentSeries lam l.val).coeff ((k - 1 - r.val : ℕ) : ℤ)) *
        (coordinate lam ^ (r.val - p.val + 1))⁻¹ else 0) ∈
      (valuation (𝕜 := ℂ) lam).valuationSubring := by
  let K := TauCeti.meromorphicGerms ℂ lam
  let cQ (p : Fin k) : ℂ := (laurentSeries lam q.val).coeff (p.val : ℤ)
  let cL (p : Fin k) : ℂ := (laurentSeries lam l.val).coeff (p.val : ℤ)
  let P : K := ∑ p : Fin k, algebraMap ℂ K (cQ p) * coordinate lam ^ p.val
  let M : K := ∑ q' : Fin k, algebraMap ℂ K (cL q') * coordinate lam ^ q'.val
  have hmem_pow (d : ℕ) := pow_mem (coordinate_mem_valuationSubring lam) d
  have hmem_const (a : ℂ) : algebraMap ℂ K a ∈ (valuation (𝕜 := ℂ) lam).valuationSubring := by
    rw [mem_valuationSubring_iff_mem_orderGE, ← mem_regularSubalgebra_iff]
    exact (regularSubalgebra lam).algebraMap_mem a
  have hmul_ord {x y : K} (hx : x ∈ orderGE lam k)
      (hy : y ∈ (valuation (𝕜 := ℂ) lam).valuationSubring) : x * y ∈ orderGE lam k := by
    rw [mem_orderGE, order_mul]
    exact (by simp : ((k : ℤ) : WithTop ℤ) = (k : ℤ) + (0 : ℤ)).trans_le <| add_le_add
      ((mem_orderGE _ _).mp hx) ((mem_orderGE _ _).mp (mem_valuationSubring_iff_mem_orderGE.mp hy))
  have hdiff_ord : q.val * l.val - P * M ∈ orderGE lam k := by
    rw [show q.val * l.val - P * M = (q.val - P) * l.val + (l.val - M) * P by ring]
    exact (orderGE lam k).add_mem (hmul_ord (taylor_truncation_sub_mem_orderGE lam q k) l.property)
      (hmul_ord (taylor_truncation_sub_mem_orderGE lam l k)
        (Subring.sum_mem _ fun _ _ ↦ Subring.mul_mem _ (hmem_const _) (hmem_pow _)))
  have hrem_mem : (q.val * l.val - P * M) * (coordinate lam ^ k)⁻¹ ∈
      (valuation (𝕜 := ℂ) lam).valuationSubring := by
    rw [mem_valuationSubring_iff_mem_orderGE, mem_orderGE, order_mul,
      show (coordinate lam ^ k)⁻¹ = coordinate lam ^ (-(k : ℤ)) by
        rw [_root_.zpow_neg, zpow_natCast], order_coordinate_zpow, add_comm (order _)]
    exact (show ((0 : ℤ) : WithTop ℤ) = (-(k : ℤ) : ℤ) + ((k : ℤ) : WithTop ℤ) by
      rw [← WithTop.coe_add, neg_add_cancel]).trans_le
      (add_le_add_right ((mem_orderGE _ _).mp hdiff_ord) _)
  have hPM_expand : P * M * (coordinate lam ^ k)⁻¹ =
      ∑ p : Fin k, ∑ r : Fin k, algebraMap ℂ K (cQ p * cL (Fin.rev r)) *
        (coordinate lam ^ (p.val + (Fin.rev r).val) * (coordinate lam ^ k)⁻¹) := by
    dsimp only [P, M]; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [Fin.revPerm_apply, map_mul, pow_add]; ring
  rw [show q.val * (coordinate lam ^ k)⁻¹ * l.val -
      ∑ p : Fin k, ∑ r : Fin k, (if p.val ≤ r.val then
          algebraMap ℂ K (cQ p * (laurentSeries lam l.val).coeff ((k - 1 - r.val : ℕ) : ℤ)) *
            (coordinate lam ^ (r.val - p.val + 1))⁻¹ else 0) =
      (q.val * l.val - P * M) * (coordinate lam ^ k)⁻¹ +
        ∑ p : Fin k, ∑ r : Fin k, (if p.val ≤ r.val then 0 else
          algebraMap ℂ K (cQ p * cL (Fin.rev r)) *
            (coordinate lam ^ (p.val + (Fin.rev r).val) * (coordinate lam ^ k)⁻¹)) by
    rw [show q.val * (coordinate lam ^ k)⁻¹ * l.val =
        (q.val * l.val - P * M) * (coordinate lam ^ k)⁻¹ + P * M * (coordinate lam ^ k)⁻¹ by ring,
      hPM_expand, add_sub_assoc]
    congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrev : (Fin.rev r).val = k - 1 - r.val := by rw [Fin.val_rev]; omega
    split_ifs with hpr
    · rw [show coordinate lam ^ (p.val + (Fin.rev r).val) * (coordinate lam ^ k)⁻¹ =
          (coordinate lam ^ (r.val - p.val + 1))⁻¹ by
        rw [show coordinate lam ^ k = coordinate lam ^ (p.val + (Fin.rev r).val) *
            coordinate lam ^ (r.val - p.val + 1) by rw [← pow_add]; congr 1; omega,
          mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (coordinate_ne_zero lam)), one_mul],
        show cL (Fin.rev r) = (laurentSeries lam l.val).coeff ((k - 1 - r.val : ℕ) : ℤ) by
          dsimp only [cL]; rw [hrev], sub_self]
    · rw [sub_zero]]
  refine Subring.add_mem _ hrem_mem (Subring.sum_mem _ fun p _ ↦ Subring.sum_mem _ fun r _ ↦ ?_)
  split_ifs with hpr
  · exact Subring.zero_mem _
  · have hrev : (Fin.rev r).val = k - 1 - r.val := by rw [Fin.val_rev]; omega
    rw [show coordinate lam ^ (p.val + (Fin.rev r).val) * (coordinate lam ^ k)⁻¹ =
        coordinate lam ^ (p.val + (Fin.rev r).val - k) by
      rw [show coordinate lam ^ (p.val + (Fin.rev r).val) =
          coordinate lam ^ (p.val + (Fin.rev r).val - k) * coordinate lam ^ k by
            rw [← pow_add]; congr 1; omega,
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (coordinate_ne_zero lam)), mul_one]]
    exact Subring.mul_mem _ (hmem_const _) (hmem_pow _)

private theorem order_unit_valuationSubring {lam : ℂ}
    (v : ((valuation (𝕜 := ℂ) lam).valuationSubring)ˣ) :
    order (v.val.val : TauCeti.meromorphicGerms ℂ lam) = (0 : ℤ) := by
  have hv1 := (mem_orderGE _ _).mp (mem_valuationSubring_iff_mem_orderGE.mp v.val.property)
  have hv2 := (mem_orderGE _ _).mp (mem_valuationSubring_iff_mem_orderGE.mp (v⁻¹ : _ˣ).val.property)
  have hmul : order v.val.val + order (v⁻¹ : _ˣ).val.val = (0 : ℤ) := by
    rw [← order_mul, ← Subring.coe_mul, congrArg Subtype.val v.mul_inv, OneMemClass.coe_one]
    simpa only [zpow_zero] using order_coordinate_zpow (𝕜 := ℂ) lam 0
  cases h1 : order v.val.val with
  | top => rw [h1, WithTop.top_add] at hmul; exact (WithTop.top_ne_coe hmul).elim
  | coe a => cases h2 : order (v⁻¹ : _ˣ).val.val with
    | top => rw [h2, WithTop.add_top] at hmul; exact (WithTop.top_ne_coe hmul).elim
    | coe b =>
      rw [h1, WithTop.coe_le_coe] at hv1; rw [h2, WithTop.coe_le_coe] at hv2
      rw [h1, h2, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
      exact congrArg WithTop.some (by omega)

private theorem det_and_inv_lift_meromorphicGerms {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {lam : ℂ} (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam)
    (hdet_ev : ∀ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0) :
    let T_K : Matrix (Fin n) (Fin n) (TauCeti.meromorphicGerms ℂ lam) :=
      Matrix.of fun i j ↦ mk (fun z ↦ T z i j) (hT i j).meromorphicAt
    T_K.det = mk (fun z ↦ (T z).det) (analyticAt_det hT).meromorphicAt ∧
      ∀ a b, mk (fun z ↦ (T z)⁻¹ a b) (meromorphicAt_inv_apply hT a b) = T_K⁻¹ a b := by
  classical
  let K := TauCeti.meromorphicGerms ℂ lam
  let T_K : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j ↦ mk (fun z ↦ T z i j) (hT i j).meromorphicAt
  refine ⟨Subtype.ext ?_, fun a b ↦ ?_⟩
  · rw [Matrix.det_apply, coe_mk]
    refine (coe_finset_sum_meromorphicGerms lam Finset.univ
      (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign σ • ∏ i : Fin n, T_K (σ i) i)
      (fun σ z ↦ Equiv.Perm.sign σ • ∏ i : Fin n, T z (σ i) i) fun σ _ ↦ by
        rw [Units.smul_def, zsmul_eq_mul, MulMemClass.coe_mul,
          show (((Equiv.Perm.sign σ : ℤ) : K) : Germ (𝓝[≠] lam) ℂ) =
            (fun _ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) : ℂ → ℂ) by
              rw [← map_intCast (algebraMap ℂ K), coe_algebraMap]; rfl,
          coe_finset_prod_meromorphicGerms lam Finset.univ
            (fun i : Fin n ↦ T_K (σ i) i) (fun i z ↦ T z (σ i) i) fun i _ ↦ coe_mk _ _,
          ← Germ.coe_mul]
        exact Germ.coe_eq.mpr (.of_forall fun z ↦ by simp [Units.smul_def, zsmul_eq_mul])).trans
      (Germ.coe_eq.mpr (.of_forall fun z ↦ (Matrix.det_apply _).symm))
  · let M_K : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun r s ↦ mk (fun z ↦ (T z)⁻¹ r s) (meromorphicAt_inv_apply hT r s)
    have hTM : T_K * M_K = 1 := by
      ext r s; rw [Matrix.mul_apply, coe_finset_sum_meromorphicGerms lam Finset.univ
        (fun k : Fin n ↦ T_K r k * M_K k s) (fun k z ↦ T z r k * (T z)⁻¹ k s) fun k _ ↦ by
          rw [MulMemClass.coe_mul]; dsimp only [T_K, M_K, Matrix.of_apply]
          rw [coe_mk, coe_mk, ← Germ.coe_mul]; rfl,
        show ((1 : Matrix (Fin n) (Fin n) K) r s : Germ (𝓝[≠] lam) ℂ) =
          (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) r s : ℂ → ℂ) by
          by_cases hrs : r = s
          · subst hrs; simp only [Matrix.one_apply_eq]; rw [OneMemClass.coe_one]
            exact Germ.coe_one.symm
          · simp only [Matrix.one_apply_ne hrs]; rw [ZeroMemClass.coe_zero]
            exact Germ.coe_zero.symm, Germ.coe_eq]
      filter_upwards [hdet_ev] with z hz
      simpa only [Matrix.mul_apply] using
        congrFun (congrFun (Matrix.mul_nonsing_inv (T z) (isUnit_iff_ne_zero.mpr hz)) r) s
    exact congrFun (congrFun (Matrix.inv_eq_right_inv hTM).symm a) b

private theorem order_prod_unit_mul_coord_pow {n : ℕ} (lam : ℂ)
    (u : Fin n → ((valuation (𝕜 := ℂ) lam).valuationSubring)ˣ) (κ : Fin n → ℕ) :
    order (∏ i : Fin n, ((u i).val.val : TauCeti.meromorphicGerms ℂ lam) * coordinate lam ^ (κ i)) =
      ((∑ i : Fin n, κ i : ℕ) : ℤ) := by
  classical
  suffices ∀ S : Finset (Fin n),
      order (∏ i ∈ S, ((u i).val.val : TauCeti.meromorphicGerms ℂ lam) * coordinate lam ^ (κ i)) =
        ((∑ i ∈ S, κ i : ℕ) : ℤ) from this Finset.univ
  intro S; induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zpow_zero] using
      order_coordinate_zpow (𝕜 := ℂ) lam 0
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, order_mul, ih, order_mul, order_unit_valuationSubring (u i),
      ← zpow_natCast, order_coordinate_zpow, Finset.sum_insert hi, Nat.cast_add,
      ← WithTop.coe_add, ← WithTop.coe_add, zero_add]

private def valuationSubringMatrix {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) :
    Matrix (Fin n) (Fin n) (valuation (𝕜 := ℂ) lam).valuationSubring :=
  Matrix.of fun i j ↦ ⟨mk (fun z ↦ T z i j) (hT i j).meromorphicAt, by
    rw [mem_valuationSubring_iff_mem_orderGE, mem_orderGE, order_mk]
    exact (hT i j).meromorphicOrderAt_nonneg⟩

private theorem local_smith_normalized_inv {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) (hdet : ∃ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0) :
    ∃ (L' Q : Matrix (Fin n) (Fin n) (valuation (𝕜 := ℂ) lam).valuationSubring) (κ : Fin n → ℕ),
      IsUnit L'.det ∧ IsUnit Q.det ∧
      L' * valuationSubringMatrix hT * Q =
        Matrix.diagonal (fun i ↦
          (⟨coordinate lam, coordinate_mem_valuationSubring lam⟩ :
            (valuation (𝕜 := ℂ) lam).valuationSubring) ^ (κ i)) ∧
      ∑ i : Fin n, κ i = (analyticOrderAt (fun z ↦ (T z).det) lam).toNat ∧
      ∀ a b, mk (fun z ↦ (T z)⁻¹ a b) (meromorphicAt_inv_apply hT a b) =
        ∑ i : Fin n, (Q a i).val * (coordinate lam ^ (κ i))⁻¹ * (L' i b).val := by
  classical
  have hdet_an := analyticAt_det hT
  have hdet_ev : ∀ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0 :=
    hdet_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦
      hdet ((hzero.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ not_not.mpr h)
  let K := TauCeti.meromorphicGerms ℂ lam; let R := (valuation (𝕜 := ℂ) lam).valuationSubring
  let ϖ : R := ⟨coordinate lam, coordinate_mem_valuationSubring lam⟩
  let T_R : Matrix (Fin n) (Fin n) R := valuationSubringMatrix hT
  let T_K : Matrix (Fin n) (Fin n) K := T_R.map R.subtype
  have hT_K_eq : T_K = Matrix.of fun i j ↦ mk (fun z ↦ T z i j) (hT i j).meromorphicAt := rfl
  have hlift := det_and_inv_lift_meromorphicGerms hT hdet_ev
  have hT_R_det_ne : T_R.det ≠ 0 := fun h0 ↦ by
    have hK0 : T_K.det = 0 := by
      change (R.subtype.mapMatrix T_R).det = 0; rw [← RingHom.map_det R.subtype T_R, h0, map_zero]
    obtain ⟨z, hz1, hz2⟩ := (hdet_ev.and ((mk_eq_mk_iff (hg := .const 0 lam)).mp
      ((hlift.1.symm.trans hK0).trans mk_zero.symm))).exists
    exact hz1 hz2
  obtain ⟨L, Q, diagS, hL_unit, hQ_unit, _, hSNF⟩ :=
    Matrix.exists_smith_normal_form_of_preValuationRing T_R
  have hdet_R : L.det * T_R.det * Q.det = ∏ j : Fin n, diagS j := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hSNF, Matrix.det_diagonal]
  choose κ u hdiag_eq using fun i : Fin n ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (fun h0 ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at hdet_R
      exact mul_ne_zero (mul_ne_zero hL_unit.ne_zero hT_R_det_ne) hQ_unit.ne_zero hdet_R)
    (irreducible_coordinate_valuationSubring lam)
  have hsum_κ : ∑ i : Fin n, κ i = (analyticOrderAt (fun z ↦ (T z).det) lam).toNat := by
    have hdet_K : (L.det.val : K) * T_K.det * (Q.det.val : K) =
        ∏ i : Fin n, ((u i).val.val : K) * coordinate lam ^ (κ i) := by
      have hmap := congrArg R.subtype hdet_R
      simp only [map_mul, map_prod, hdiag_eq, map_pow] at hmap
      rwa [RingHom.map_det R.subtype T_R] at hmap
    have hord_eq : order T_K.det = ((∑ i : Fin n, κ i : ℕ) : ℤ) := by
      rw [← show order ((L.det.val : K) * T_K.det * (Q.det.val : K)) = order T_K.det by
        rw [order_mul, order_mul, ← hL_unit.unit_spec, ← hQ_unit.unit_spec,
          order_unit_valuationSubring hL_unit.unit, order_unit_valuationSubring hQ_unit.unit]; simp,
        hdet_K, order_prod_unit_mul_coord_pow lam u κ]
    rw [hT_K_eq, hlift.1, order_mk, hdet_an.meromorphicOrderAt_eq] at hord_eq
    cases hord : analyticOrderAt (fun z ↦ (T z).det) lam with
    | top => rw [hord, ENat.map_top] at hord_eq; exact (WithTop.top_ne_coe hord_eq).elim
    | coe d =>
      rw [hord, ENat.map_natCast, WithTop.coe_eq_coe, Nat.cast_inj] at hord_eq
      rw [ENat.toNat_natCast, hord_eq]
  let L' : Matrix (Fin n) (Fin n) R := Matrix.diagonal (fun i ↦ ((u i)⁻¹ : Rˣ).val) * L
  have hL'_unit : IsUnit L'.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      fun i _ ↦ ((u i)⁻¹ : Rˣ).isUnit).mul hL_unit
  have hL'_SNF : L' * T_R * Q = Matrix.diagonal (fun i ↦ ϖ ^ (κ i)) := by
    rw [show L' * T_R * Q = Matrix.diagonal (fun i ↦ ((u i)⁻¹ : Rˣ).val) * (L * T_R * Q) by
        simp only [L', Matrix.mul_assoc], hSNF, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; rw [hdiag_eq i, ← mul_assoc, Units.inv_mul, one_mul]
  let L'_K := L'.map R.subtype; let Q_K := Q.map R.subtype
  let D_K : Matrix (Fin n) (Fin n) K := Matrix.diagonal (fun i ↦ coordinate lam ^ (κ i))
  let D_K_inv : Matrix (Fin n) (Fin n) K := Matrix.diagonal (fun i ↦ (coordinate lam ^ (κ i))⁻¹)
  have hL'TQ_K : L'_K * T_K * Q_K = D_K := by
    have hmap := congrArg (Matrix.map · R.subtype) hL'_SNF
    rw [Matrix.map_mul, Matrix.map_mul] at hmap; rw [hmap]
    ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply, D_K]; split_ifs <;> simp [ϖ]
  have hD_inv : D_K_inv * D_K = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one (α := K) (n := Fin n)]
    congr 1; funext i; exact inv_mul_cancel₀ (pow_ne_zero _ (coordinate_ne_zero lam))
  have hQ_K_det : IsUnit Q_K.det := by
    change IsUnit (R.subtype.mapMatrix Q).det
    rw [← RingHom.map_det R.subtype Q]; exact hQ_unit.map R.subtype
  have hT_K_inv : T_K⁻¹ = Q_K * D_K_inv * L'_K := Matrix.inv_eq_left_inv <| by
    rw [show Q_K * D_K_inv * L'_K * T_K = Q_K * (D_K_inv * (L'_K * T_K * Q_K)) * Q_K⁻¹ by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q_K hQ_K_det, Matrix.mul_one],
      hL'TQ_K, hD_inv, Matrix.mul_one, Matrix.mul_nonsing_inv _ hQ_K_det]
  refine ⟨L', Q, κ, hL'_unit, hQ_unit, hL'_SNF, hsum_κ, fun a b ↦ ?_⟩
  rw [hlift.2 a b, ← hT_K_eq, hT_K_inv, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_diagonal]; simp [Q_K, L'_K]

private theorem coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv {f : ℂ → ℂ} {lam : ℂ}
    (hf : AnalyticAt ℂ f lam) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries f lam) =
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k f lam := by
  induction k generalizing f with
  | zero => simp [TauCeti.coeff_taylorSeries]
  | succ k ih =>
    have hstep := hf.nsmul_coeff_succ_taylorSeries_eq_coeff_deriv k
    rw [ih hf.deriv, ← congrFun iteratedDeriv_succ' lam, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at hstep
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_assoc]
    exact (eq_inv_mul_iff_mul_eq₀ (Nat.cast_add_one_ne_zero k)).mpr hstep

private def valuationSubringToPowerSeries (lam : ℂ) :
    (valuation (𝕜 := ℂ) lam).valuationSubring →+* PowerSeries ℂ :=
  (TauCeti.analyticGerms.taylorSeriesAlgHom lam).toRingHom.comp
    (TauCeti.analyticGerms.analyticGermsRingEquivValuationSubring lam).symm.toRingHom

private theorem coeff_valuationSubringToPowerSeries (lam : ℂ)
    (φ : (valuation (𝕜 := ℂ) lam).valuationSubring) (k : ℕ) :
    PowerSeries.coeff k (valuationSubringToPowerSeries lam φ) =
      (laurentSeries lam φ.val).coeff (k : ℤ) := by
  obtain ⟨g, hg, hg_eq⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt
    ((TauCeti.analyticGerms.analyticGermsRingEquivValuationSubring lam).symm φ)
  have hφ : φ.val = mk g hg.meromorphicAt := by
    rw [← TauCeti.analyticGerms.toMeromorphicGerms_analyticGermsRingEquivValuationSubring_symm φ,
      ← hg_eq, TauCeti.analyticGerms.toMeromorphicGerms_ofAnalyticAt]
  simp [valuationSubringToPowerSeries, ← hg_eq, hφ, laurentSeries_mk_of_analyticAt hg]

private theorem valuationSubringToPowerSeries_uniformizer (lam : ℂ) :
    valuationSubringToPowerSeries lam ⟨coordinate lam, coordinate_mem_valuationSubring lam⟩ =
      PowerSeries.X := by
  ext k; rw [coeff_valuationSubringToPowerSeries, laurentSeries_coordinate, PowerSeries.coeff_X,
    HahnSeries.coeff_single]; by_cases hk : k = 1 <;> simp [hk]

private theorem coeff_valuationSubringMatrix {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) (a b : Fin n) (k : ℕ) :
    PowerSeries.coeff k (valuationSubringToPowerSeries lam (valuationSubringMatrix hT a b)) =
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun w ↦ T w a b) lam := by
  rw [coeff_valuationSubringToPowerSeries, valuationSubringMatrix, Matrix.of_apply,
    laurentSeries_mk_of_analyticAt (hT a b), HahnSeries.ofPowerSeries_apply_coeff,
    coeff_taylorSeries_eq_inv_factorial_mul_iteratedDeriv (hT a b)]

private theorem powerSeries_coeff_sum_mul_eq {ι : Type*} (S : Finset ι)
    (A B : ι → PowerSeries ℂ) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (∑ c ∈ S, A c * B c) =
      ∑ k : Fin (ℓ + 1), ∑ c ∈ S,
        PowerSeries.coeff k.val (A c) * PowerSeries.coeff (ℓ - k.val) (B c) := by
  rw [map_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]

private theorem local_smith_ker_and_chains {n r m : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {lam : ℂ} (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam)
    {L' Q : Matrix (Fin n) (Fin n) (valuation (𝕜 := ℂ) lam).valuationSubring}
    {κ : Fin n → ℕ} (hL'_unit : IsUnit L'.det) (hQ_unit : IsUnit Q.det)
    (hL'_SNF : L' * valuationSubringMatrix hT * Q =
      Matrix.diagonal (fun i ↦
        (⟨coordinate lam, coordinate_mem_valuationSubring lam⟩ :
          (valuation (𝕜 := ℂ) lam).valuationSubring) ^ (κ i)))
    (ePos : Fin r ≃ {i : Fin n // i ∈ Finset.univ.filter fun i ↦ 1 ≤ κ i})
    {s : Fin r → ℕ} (hs : ∀ b, s b = κ (ePos b).val) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    let cQ (a : Fin n) (blk : Fin r) (p : ℕ) :=
      (laurentSeries lam (Q a (ePos blk).val).val).coeff (p : ℤ)
    let cL (blk : Fin r) (b : Fin n) (p : ℕ) :=
      (laurentSeries lam (L' (ePos blk).val b).val).coeff (p : ℤ)
    let U : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a j ↦ cQ a (e.symm j).1 (e.symm j).2.val
    let W : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a j ↦
      star (cL (e.symm j).1 a (s (e.symm j).1 - 1 - (e.symm j).2.val))
    (r = Module.finrank ℂ (LinearMap.ker (T lam).mulVecLin)) ∧
    (LinearMap.ker (T lam).mulVecLin = Submodule.span ℂ
      {v | ∃ (b : Fin r) (p : Fin (s b)), p.val = 0 ∧ v = fun a ↦ U a (e ⟨b, p⟩)}) ∧
    (∀ (b : Fin r) (p : Fin (s b)),
      (p.val = 0 → (fun a ↦ U a (e ⟨b, p⟩)) ≠ 0) ∧
      (p.val = s b - 1 → (fun a ↦ W a (e ⟨b, p⟩)) ≠ 0)) ∧
    ∀ (b : Fin r) (ℓ : Fin (s b)),
      (∑ k : Fin (ℓ.val + 1), ((k.val.factorial : ℂ)⁻¹ • (entrywiseIteratedDeriv k.val T lam *ᵥ
        fun a ↦ U a (e ⟨b, ⟨ℓ.val - k.val, (Nat.sub_le _ _).trans_lt ℓ.isLt⟩⟩)))) = 0 ∧
      (∑ k : Fin (ℓ.val + 1), ((k.val.factorial : ℂ)⁻¹ • ((entrywiseIteratedDeriv k.val T lam)ᴴ *ᵥ
        fun a ↦ W a (e ⟨b, ⟨s b - 1 - (ℓ.val - k.val), (Nat.sub_le _ _).trans_lt
          (Nat.sub_lt (Nat.zero_lt_of_lt ℓ.isLt) Nat.one_pos)⟩⟩)))) = 0 := by
  classical
  intro cQ cL U W
  let R := (valuation (𝕜 := ℂ) lam).valuationSubring
  let ϖ : R := ⟨coordinate lam, coordinate_mem_valuationSubring lam⟩
  let T_R := valuationSubringMatrix hT; let ps := valuationSubringToPowerSeries lam
  let ev0 : R →+* ℂ := (PowerSeries.constantCoeff (R := ℂ)).comp ps
  have hev0_coeff (φ : R) : ev0 φ = (laurentSeries lam φ.val).coeff 0 := by
    simpa [ev0, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      coeff_valuationSubringToPowerSeries lam φ 0
  have hev0_ϖ : ev0 ϖ = 0 := by rw [hev0_coeff, laurentSeries_coordinate]; simp
  let L0 := ev0.mapMatrix L'; let Q0 := ev0.mapMatrix Q
  have hL0_unit : IsUnit L0.det := by
    change IsUnit (ev0.mapMatrix L').det; rw [← RingHom.map_det ev0 L']; exact hL'_unit.map ev0
  have hQ0_unit : IsUnit Q0.det := by
    change IsUnit (ev0.mapMatrix Q).det; rw [← RingHom.map_det ev0 Q]; exact hQ_unit.map ev0
  have hT0 : ev0.mapMatrix T_R = T lam := by
    ext i j; simpa [ev0, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      coeff_valuationSubringMatrix hT i j 0
  let D0 : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ if κ i = 0 then 1 else 0
  have hSNF0 : L0 * T lam * Q0 = D0 := by
    have hmap := congrArg ev0.mapMatrix hL'_SNF
    rw [map_mul, map_mul, hT0] at hmap; refine hmap.trans ?_
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, D0, map_pow]
      by_cases hκ : κ i = 0 <;> simp [hκ, show ev0 ⟨coordinate lam, _⟩ = 0 from hev0_ϖ]
    · simp [D0, Matrix.diagonal_apply_ne _ hij]
  have hs_pos (b : Fin r) : 1 ≤ s b := by
      rw [hs b]; exact (Finset.mem_filter.mp (ePos b).property).2
  have hU_col (b : Fin r) (p : Fin (s b)) (a : Fin n) : U a (e ⟨b, p⟩) = cQ a b p.val := by
    have hval := congrArg (fun y : Σ b' : Fin r, Fin (s b') ↦ y.2.val) (e.symm_apply_apply ⟨b, p⟩)
    simp [U, hval, e.symm_apply_apply]
  have hW_col (b : Fin r) (p : Fin (s b)) (a : Fin n) :
      W a (e ⟨b, p⟩) = star (cL b a (s b - 1 - p.val)) := by
    have hval := congrArg (fun y : Σ b' : Fin r, Fin (s b') ↦ y.2.val) (e.symm_apply_apply ⟨b, p⟩)
    simp [W, hval, e.symm_apply_apply]
  let u0 (b : Fin r) : Fin n → ℂ := fun a ↦ Q0 a (ePos b).val
  have hu0_mulVec (b : Fin r) : u0 b = Q0 *ᵥ Pi.single (ePos b).val 1 := by
    ext a; simp [u0, Matrix.mulVec_single]
  have hu0_eq_U (b : Fin r) {p : Fin (s b)} (hp : p.val = 0) :
      (fun a ↦ U a (e ⟨b, p⟩)) = u0 b := by
    ext a; rw [hU_col, hp]; exact (hev0_coeff (Q a (ePos b).val)).symm
  have hu0_li : LinearIndependent ℂ u0 := by
    rw [Fintype.linearIndependent_iff]; intro c hc b₀
    have hsum : Q0 *ᵥ (∑ b : Fin r, c b • (Pi.single (ePos b).val (1 : ℂ) : Fin n → ℂ)) = 0 := by
      rw [Matrix.mulVec_sum]; simpa only [Matrix.mulVec_smul, ← hu0_mulVec] using hc
    have hsum0 : (∑ b : Fin r, c b • (Pi.single (ePos b).val (1 : ℂ) : Fin n → ℂ)) = 0 := by
      have := congrArg (Q0⁻¹ *ᵥ ·) hsum
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q0 hQ0_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    have hev := congrFun hsum0 (ePos b₀).val
    rw [Finset.sum_apply, Finset.sum_eq_single b₀
      (fun b _ hne ↦ by
        simp [Pi.single_eq_of_ne (fun h ↦ hne (ePos.injective (Subtype.ext h.symm)))])
      (fun h ↦ (h (Finset.mem_univ b₀)).elim)] at hev
    simpa using hev
  have hker_eq : LinearMap.ker (T lam).mulVecLin = Submodule.span ℂ (Set.range u0) := by
    apply le_antisymm
    · intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      let y : Fin n → ℂ := Q0⁻¹ *ᵥ v
      have hv_eq : v = Q0 *ᵥ y := by
        simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ0_unit]
      have hDy : D0 *ᵥ y = 0 := by
        rw [← hSNF0, ← Matrix.mulVec_mulVec, ← hv_eq, ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero]
      have hy_zero {i : Fin n} (hi : i ∉ Finset.univ.filter fun j ↦ 1 ≤ κ j) : y i = 0 := by
        have hκ0 : κ i = 0 := by
          have : ¬ 1 ≤ κ i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩); omega
        simpa [D0, Matrix.mulVec_diagonal, hκ0] using congrFun hDy i
      have hy_expand : y = ∑ b : Fin r, y (ePos b).val • Pi.single (ePos b).val 1 := by
        ext i; rw [Finset.sum_apply]
        by_cases hi : i ∈ Finset.univ.filter fun j ↦ 1 ≤ κ j
        · let b₀ : Fin r := ePos.symm ⟨i, hi⟩
          have hb₀ : (ePos b₀).val = i := congrArg Subtype.val (ePos.apply_symm_apply ⟨i, hi⟩)
          rw [Finset.sum_eq_single b₀
            (fun b _ hne ↦ by simp [Pi.single_eq_of_ne (fun h : i = (ePos b).val ↦
              hne (ePos.injective (Subtype.ext (h.symm.trans hb₀.symm))))])
            (fun h ↦ (h (Finset.mem_univ b₀)).elim)]; simp [hb₀]
        · rw [hy_zero hi, Finset.sum_eq_zero fun b _ ↦ by
            simp [Pi.single_eq_of_ne (fun h : i = (ePos b).val ↦ hi (h ▸ (ePos b).property))]]
      rw [hv_eq, hy_expand, Matrix.mulVec_sum]; refine Submodule.sum_mem _ fun b _ ↦ ?_
      rw [Matrix.mulVec_smul, ← hu0_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨b, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hu0_mulVec]
      have hLTu : L0 *ᵥ (T lam *ᵥ (Q0 *ᵥ Pi.single (ePos b).val 1)) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simpa only [Matrix.mul_assoc] using
          show (L0 * T lam * Q0) *ᵥ Pi.single (ePos b).val (1 : ℂ) = 0 by
            rw [hSNF0]; ext i; simp only [D0, Matrix.mulVec_diagonal, Pi.zero_apply]
            by_cases hi : i = (ePos b).val
            · subst hi; have : κ (ePos b).val ≠ 0 := by have := hs_pos b; rw [hs b] at this; omega
              simp [this]
            · simp [Pi.single_eq_of_ne hi]
      have := congrArg (L0⁻¹ *ᵥ ·) hLTu
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L0 hL0_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
  have hset_eq : {v | ∃ (b : Fin r) (p : Fin (s b)), p.val = 0 ∧ v = fun a ↦ U a (e ⟨b, p⟩)} =
      Set.range u0 := by
    ext v; exact ⟨fun ⟨b, p, hp, hv⟩ ↦ ⟨b, hv.trans (hu0_eq_U b hp) ▸ rfl⟩,
      fun ⟨b, hv⟩ ↦ ⟨b, ⟨0, hs_pos b⟩, rfl, hv.symm.trans (hu0_eq_U b rfl).symm⟩⟩
  have hlead_ne : ∀ (b : Fin r) (p : Fin (s b)),
      (p.val = 0 → (fun a ↦ U a (e ⟨b, p⟩)) ≠ 0) ∧
      (p.val = s b - 1 → (fun a ↦ W a (e ⟨b, p⟩)) ≠ 0) := fun b p ↦
    ⟨fun hp ↦ hu0_eq_U b hp ▸ hu0_li.ne_zero b, fun hp hzero ↦ by
      have hrow0 (a : Fin n) : L0 (ePos b).val a = 0 := by
        have hw0 := congrFun hzero a
        rw [hW_col, hp, Nat.sub_self, Pi.zero_apply, star_eq_zero] at hw0
        exact (hev0_coeff (L' (ePos b).val a)).trans hw0
      have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv L0 hL0_unit) (ePos b).val) (ePos b).val
      simp [Matrix.mul_apply, hrow0] at h1⟩
  have hTQ : T_R * Q = L'⁻¹ * Matrix.diagonal (fun i ↦ ϖ ^ (κ i)) := by
    rw [← Matrix.one_mul (T_R * Q), ← Matrix.nonsing_inv_mul L' hL'_unit, Matrix.mul_assoc,
      ← Matrix.mul_assoc L', hL'_SNF]
  have hLT : L' * T_R = Matrix.diagonal (fun i ↦ ϖ ^ (κ i)) * Q⁻¹ := by
    rw [← Matrix.mul_one (L' * T_R), ← Matrix.mul_nonsing_inv Q hQ_unit, ← Matrix.mul_assoc,
      hL'_SNF]
  have hcoeff_pow_zero (φ : R) {d ℓ : ℕ} (hℓ : ℓ < d) :
      PowerSeries.coeff ℓ (ps (φ * ϖ ^ d)) = 0 := by
    rw [map_mul, map_pow, valuationSubringToPowerSeries_uniformizer, mul_comm,
      PowerSeries.coeff_X_pow_mul']; simp [not_le.mpr hℓ]
  refine ⟨by rw [hker_eq, finrank_span_eq_card hu0_li, Fintype.card_fin],
    hker_eq.trans (congrArg (Submodule.span ℂ) hset_eq.symm), hlead_ne, fun b ℓ ↦ ?_⟩
  have hℓκ : ℓ.val < κ (ePos b).val := hs b ▸ ℓ.isLt
  refine ⟨?_, ?_⟩
  · ext a; rw [Finset.sum_apply, Pi.zero_apply]
    have hent := congrArg (fun x ↦ PowerSeries.coeff ℓ.val (ps x))
      (congrFun (congrFun hTQ a) (ePos b).val)
    rw [Matrix.mul_diagonal, hcoeff_pow_zero _ hℓκ, Matrix.mul_apply, map_sum] at hent
    simp_rw [map_mul] at hent; rw [powerSeries_coeff_sum_mul_eq] at hent
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hent
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [coeff_valuationSubringMatrix hT a c k.val, coeff_valuationSubringToPowerSeries,
      entrywiseIteratedDeriv_apply, hU_col b ⟨ℓ.val - k.val, by omega⟩ c]; dsimp only [cQ]; ring
  · ext a; rw [Finset.sum_apply, Pi.zero_apply]
    have hent := congrArg (fun x ↦ PowerSeries.coeff ℓ.val (ps x))
      (congrFun (congrFun hLT (ePos b).val) a)
    rw [Matrix.diagonal_mul, mul_comm (ϖ ^ _), hcoeff_pow_zero _ hℓκ, Matrix.mul_apply,
      map_sum] at hent
    simp_rw [map_mul, mul_comm (ps (L' _ _))] at hent; rw [powerSeries_coeff_sum_mul_eq] at hent
    have hstar := congrArg star hent; rw [star_zero, star_sum] at hstar
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hstar
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [coeff_valuationSubringMatrix hT c a k.val, coeff_valuationSubringToPowerSeries,
      star_mul', star_mul', star_inv₀, star_natCast, Matrix.conjTranspose_apply,
      entrywiseIteratedDeriv_apply, hW_col b ⟨s b - 1 - (ℓ.val - k.val), by omega⟩ c,
      show s b - 1 - (s b - 1 - (ℓ.val - k.val)) = ℓ.val - k.val by omega]; dsimp only [cL]; ring

/-- **Local Keldysh principal-part and canonical-chain theorem.** If $T : \mathbb{C} \to
M_n(\mathbb{C})$ is entrywise analytic at $\lambda \in \mathbb{C}$ and $\det T(z)$ does not vanish
identically near $\lambda$, then writing $m = \mathrm{ord}_\lambda(\det T) \in \mathbb{N}$, there
exist $r = \dim_{\mathbb{C}} \ker T(\lambda)$ Jordan blocks of sizes $s(0), \dots, s(r-1) \ge 1$
summing to $m$, canonical right and left generalized-eigenvector matrices
$U, W \in M_{n \times m}(\mathbb{C})$ whose leading block vectors are nonzero, span
$\ker T(\lambda)$, and satisfy the right and left derivative chain equations, and a matrix-valued
function $H$ entrywise analytic at $\lambda$ such that on a punctured neighborhood of $\lambda$,
$T(z)^{-1} = U (z I_m - J)^{-1} W^* + H(z)$. -/
theorem exists_local_keldysh_principalPart {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) (hdet : ∃ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0) :
    let m := (analyticOrderAt (fun z ↦ (T z).det) lam).toNat
    ∃ (r : ℕ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
      (U W : Matrix (Fin n) (Fin m) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      (∀ b, 1 ≤ s b) ∧ (∑ b : Fin r, s b = m) ∧
      (r = Module.finrank ℂ (LinearMap.ker (T lam).mulVecLin)) ∧
      (LinearMap.ker (T lam).mulVecLin = Submodule.span ℂ
        {v | ∃ (b : Fin r) (p : Fin (s b)), p.val = 0 ∧ v = fun a ↦ U a (e ⟨b, p⟩)}) ∧
      (∀ (b : Fin r) (p : Fin (s b)),
        (p.val = 0 → (fun a ↦ U a (e ⟨b, p⟩)) ≠ 0) ∧
        (p.val = s b - 1 → (fun a ↦ W a (e ⟨b, p⟩)) ≠ 0)) ∧
      (∀ (b : Fin r) (ℓ : Fin (s b)),
        (∑ k : Fin (ℓ.val + 1), ((k.val.factorial : ℂ)⁻¹ • (entrywiseIteratedDeriv k.val T lam *ᵥ
          fun a ↦ U a (e ⟨b, ⟨ℓ.val - k.val, (Nat.sub_le _ _).trans_lt ℓ.isLt⟩⟩)))) = 0 ∧
        (∑ k : Fin (ℓ.val + 1), ((k.val.factorial : ℂ)⁻¹ • ((entrywiseIteratedDeriv k.val T lam)ᴴ *ᵥ
          fun a ↦ W a (e ⟨b, ⟨s b - 1 - (ℓ.val - k.val), (Nat.sub_le _ _).trans_lt
            (Nat.sub_lt (Nat.zero_lt_of_lt ℓ.isLt) Nat.one_pos)⟩⟩)))) = 0) ∧
      (∀ i j, AnalyticAt ℂ (fun z ↦ H z i j) lam) ∧
      ∀ᶠ z in 𝓝[≠] lam,
        (T z)⁻¹ = U * (z • (1 : Matrix (Fin m) (Fin m) ℂ) -
          jordanMatrix (fun _ ↦ lam) s e)⁻¹ * Wᴴ + H z := by
  classical
  obtain ⟨L', Q, κ, hL'_unit, hQ_unit, hL'_SNF, hsum_κ, hT_inv⟩ :=
    local_smith_normalized_inv hT hdet
  let K := TauCeti.meromorphicGerms ℂ lam; let R := (valuation (𝕜 := ℂ) lam).valuationSubring
  let posIdx : Finset (Fin n) := Finset.univ.filter fun i ↦ 1 ≤ κ i; let r := posIdx.card
  let ePos : Fin r ≃ posIdx := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let sb (b : Fin r) : ℕ := κ (ePos b).val
  have hsb_pos (b : Fin r) : 1 ≤ sb b := (Finset.mem_filter.mp (ePos b).property).2
  have hsb_sum : ∑ b : Fin r, sb b = (analyticOrderAt (fun z ↦ (T z).det) lam).toNat := by
    rw [← hsum_κ, ePos.sum_comp (fun x : posIdx ↦ κ x.val), Finset.sum_coe_sort posIdx κ]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
      have : ¬ 1 ≤ κ i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩); omega
  let m := (analyticOrderAt (fun z ↦ (T z).det) lam).toNat
  let e : (Σ b : Fin r, Fin (sb b)) ≃ Fin m := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsb_sum)
  let cQ (a : Fin n) (b : Fin r) (p : ℕ) := (laurentSeries lam (Q a (ePos b).val).val).coeff (p : ℤ)
  let cL (b : Fin r) (a : Fin n) (p : ℕ) :=
      (laurentSeries lam (L' (ePos b).val a).val).coeff (p : ℤ)
  let U : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a j ↦ cQ a (e.symm j).1 (e.symm j).2.val
  let W : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a j ↦
    star (cL (e.symm j).1 a (sb (e.symm j).1 - 1 - (e.symm j).2.val))
  obtain ⟨hfinrank, hker_eq, hlead_ne, hchains⟩ :=
    local_smith_ker_and_chains hT hL'_unit hQ_unit hL'_SNF ePos (fun _ ↦ rfl) e
  let P (z : ℂ) := U * jordanMatrixResolvent (fun _ ↦ lam) sb e z * Wᴴ
  have hP_mer (a b : Fin n) : MeromorphicAt (fun z ↦ P z a b) lam := by
    simp_rw [P, mul_jordanMatrixResolvent_mul_conjTranspose_apply, jordanBlockResolvent_apply]
    refine MeromorphicAt.fun_sum fun _ _ ↦ MeromorphicAt.fun_sum fun _ _ ↦
      MeromorphicAt.fun_sum fun _ _ ↦ ((MeromorphicAt.const _ lam).mul ?_).mul (.const _ lam)
    split_ifs
    · exact (((MeromorphicAt.id lam).sub (.const lam lam)).pow _).inv
    · exact .const 0 lam
  have hP_mk (a b : Fin n) : mk (fun z ↦ P z a b) (hP_mer a b) =
      ∑ blk : Fin r, ∑ p : Fin (sb blk), ∑ q' : Fin (sb blk),
        if p.val ≤ q'.val then algebraMap ℂ K (cQ a blk p.val * cL blk b (sb blk - 1 - q'.val)) *
          (coordinate lam ^ (q'.val - p.val + 1))⁻¹ else 0 := by
    apply Subtype.ext; rw [coe_mk,
      coe_finset_sum_meromorphicGerms lam Finset.univ _ _ fun blk _ ↦
        coe_finset_sum_meromorphicGerms lam Finset.univ _ _ fun p _ ↦
          coe_finset_sum_meromorphicGerms lam Finset.univ _ _ fun q' _ ↦ by
            change ((if p.val ≤ q'.val then
                algebraMap ℂ K (cQ a blk p.val * cL blk b (sb blk - 1 - q'.val)) *
                  (coordinate lam ^ (q'.val - p.val + 1))⁻¹ else 0 : K) : Germ (𝓝[≠] lam) ℂ) =
              (fun z ↦ if p.val ≤ q'.val then (cQ a blk p.val * cL blk b (sb blk - 1 - q'.val)) *
                ((z - lam) ^ (q'.val - p.val + 1))⁻¹ else 0 : ℂ → ℂ)
            split_ifs
            · rw [MulMemClass.coe_mul, coe_algebraMap, coe_inv, SubmonoidClass.coe_pow,
                coe_coordinate, ← Germ.coe_pow, ← Germ.coe_inv]; exact (Germ.coe_mul _ _).symm
            · rw [ZeroMemClass.coe_zero]; exact Germ.coe_zero.symm]
    refine Germ.coe_eq.mpr (.of_forall fun z ↦ ?_)
    change (U * jordanMatrixResolvent (fun _ ↦ lam) sb e z * Wᴴ) a b = _
    rw [mul_jordanMatrixResolvent_mul_conjTranspose_apply]
    refine Finset.sum_congr rfl fun blk _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q' _ ↦ ?_
    have hval (x : Fin (sb blk)) : (e.symm (e ⟨blk, x⟩)).2.val = x.val :=
      congrArg (fun y : Σ b : Fin r, Fin (sb b) ↦ y.2.val) (e.symm_apply_apply _)
    simp only [U, W, Matrix.of_apply, jordanBlockResolvent_apply, hval, e.symm_apply_apply,
      star_star]; split_ifs <;> ring
  have hreg (a b : Fin n) : mk (fun z ↦ (T z)⁻¹ a b - P z a b)
      ((meromorphicAt_inv_apply hT a b).sub (hP_mer a b)) ∈ R := by
    have hsub : mk (fun z ↦ (T z)⁻¹ a b - P z a b)
        ((meromorphicAt_inv_apply hT a b).sub (hP_mer a b)) =
        mk (fun z ↦ (T z)⁻¹ a b) (meromorphicAt_inv_apply hT a b) -
          mk (fun z ↦ P z a b) (hP_mer a b) := Subtype.ext <| by
      rw [AddSubgroupClass.coe_sub, coe_mk, coe_mk, coe_mk, ← Germ.coe_sub]; rfl
    rw [hsub, hT_inv a b, hP_mk a b, ← Finset.sum_sdiff (Finset.subset_univ posIdx),
      ← Finset.sum_coe_sort posIdx, ← ePos.sum_comp fun x : posIdx ↦
        (Q a x.val).val * (coordinate lam ^ (κ x.val))⁻¹ * (L' x.val b).val, add_sub_assoc]
    refine Subring.add_mem _ (Subring.sum_mem _ fun i hi ↦ ?_) ?_
    · have hκ0 : κ i = 0 := by
        have : ¬ 1 ≤ κ i := fun h ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩); omega
      rw [hκ0, pow_zero, inv_one, mul_one]; exact Subring.mul_mem _ (Q a i).property
          (L' i b).property
    · rw [← Finset.sum_sub_distrib]
      exact Subring.sum_mem _ fun blk _ ↦
        single_block_keldysh_regular lam (sb blk) (Q a (ePos blk).val) (L' (ePos blk).val b)
  have hex_H (a b : Fin n) : ∃ h : ℂ → ℂ, AnalyticAt ℂ h lam ∧
      (fun z ↦ (T z)⁻¹ a b - P z a b) =ᶠ[𝓝[≠] lam] h := by
    obtain ⟨ψ, hψ⟩ : mk (fun z ↦ (T z)⁻¹ a b - P z a b)
        ((meromorphicAt_inv_apply hT a b).sub (hP_mer a b)) ∈
        (TauCeti.analyticGerms.toMeromorphicGerms (𝕜 := ℂ) lam).range := by
      rw [TauCeti.analyticGerms.range_toMeromorphicGerms_eq_regularSubalgebra,
        mem_regularSubalgebra_iff, ← mem_valuationSubring_iff_mem_orderGE]; exact hreg a b
    obtain ⟨h, hh, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt ψ
    change TauCeti.analyticGerms.toMeromorphicGerms lam
      (TauCeti.analyticGerms.ofAnalyticAt h hh) = _ at hψ
    rw [TauCeti.analyticGerms.toMeromorphicGerms_ofAnalyticAt, mk_eq_mk_iff] at hψ
    exact ⟨h, hh, hψ.symm⟩
  let H : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ Matrix.of fun a b ↦ (hex_H a b).choose z
  refine ⟨r, sb, e, U, W, H, hsb_pos, hsb_sum, hfinrank, hker_eq, hlead_ne, hchains,
    fun a b ↦ (hex_H a b).choose_spec.1, ?_⟩
  have hall : ∀ᶠ z in 𝓝[≠] lam, ∀ a b : Fin n, (T z)⁻¹ a b - P z a b = H z a b := by
    simp_rw [Filter.eventually_all]; exact fun a b ↦ (hex_H a b).choose_spec.2
  filter_upwards [hall, self_mem_nhdsWithin] with z hz (hzl : z ≠ lam)
  rw [inv_sub_jordanMatrix (fun _ ↦ lam) sb e (by rintro ⟨_, rfl⟩; exact hzl rfl)]
  ext a b; rw [Matrix.add_apply, ← hz a b, add_sub_cancel]

end LocalKeldysh

/-! ### Global Keldysh decomposition and simple-eigenvalue residue normalization -/

section GlobalKeldysh

private theorem differentiableAt_mul_jordanMatrixResolvent_mul_conjTranspose {n r m : ℕ}
    (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
    (U W : Matrix (Fin n) (Fin m) ℂ) {ξ : ℂ} (hξ : ξ ∉ Set.range μ) (a c : Fin n) :
    DifferentiableAt ℂ (fun z ↦ (U * jordanMatrixResolvent μ s e z * Wᴴ) a c) ξ := by
  simp_rw [mul_jordanMatrixResolvent_mul_conjTranspose_apply, jordanBlockResolvent_apply]
  refine DifferentiableAt.fun_sum fun blk _ ↦ DifferentiableAt.fun_sum fun p _ ↦
    DifferentiableAt.fun_sum fun q _ ↦ ((differentiableAt_const _).mul ?_).mul
      (differentiableAt_const _)
  split_ifs
  · exact DifferentiableAt.inv
      (DifferentiableAt.fun_pow (differentiableAt_id.fun_sub (differentiableAt_const _)) _)
      (pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hξ ⟨blk, h.symm⟩))
  · exact differentiableAt_const 0

private theorem analyticAt_inv_apply {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {ξ : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) ξ) (hdet : (T ξ).det ≠ 0) (a c : Fin n) :
    DifferentiableAt ℂ (fun z ↦ (T z)⁻¹ a c) ξ := by
  rw [show (fun z ↦ (T z)⁻¹ a c) = fun z ↦ (T z).det⁻¹ * (T z).adjugate a c from funext fun z ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']]
  exact ((analyticAt_det hT).differentiableAt.inv hdet).mul
    (analyticAt_adjugate hT a c).differentiableAt

private theorem analyticOnNhd_det {n : ℕ} {Ω : Set ℂ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω) :
    AnalyticOnNhd ℂ (fun z ↦ (T z).det) Ω := fun _ hz ↦
  analyticAt_det fun i j ↦ (hT i j).analyticAt (hΩ.mem_nhds hz)

private theorem eventually_det_ne_zero_of_mem_closure {n : ℕ} {Ω D : Set ℂ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} (hΩ : IsOpen Ω) (hD_conn : IsPreconnected D)
    (hD_sub : closure D ⊆ Ω) (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω)
    (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ closure D) :
    ∀ᶠ z in 𝓝[≠] z₀, (T z).det ≠ 0 := by
  by_contra hnot; rw [Filter.not_eventually] at hnot; obtain ⟨ξ₀, hξ₀D, hξ₀_ne⟩ := hreg
  have hA := (analyticOnNhd_det hΩ hT).mono hD_sub
  exact hξ₀_ne (hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hD_conn.closure hz₀
    (hnot.mono fun _ hz ↦ not_not.mp hz) (subset_closure hξ₀D))

private theorem eventually_notMem_of_finite {Λ : Set ℂ} (hΛ : Λ.Finite) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, z ∉ Λ := by
  have hopen : IsOpen (Λ \ {z₀})ᶜ := (hΛ.subset Set.sdiff_subset).isClosed.isOpen_compl
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds fun h ↦ h.2 rfl), self_mem_nhdsWithin]
    with z hz (hne : z ≠ z₀) hΛz; exact hz ⟨hΛz, hne⟩

private theorem closure_keldysh_open_nhd {n : ℕ} {Ω D : Set ℂ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_open : IsOpen D) (hD_sub : closure D ⊆ Ω)
    (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω) (hfr : ∀ ξ ∈ frontier D, (T ξ).det ≠ 0) :
    IsOpen (D ∪ {z ∈ Ω | (T z).det ≠ 0}) ∧ closure D ⊆ D ∪ {z ∈ Ω | (T z).det ≠ 0} :=
  ⟨hD_open.union ((analyticOnNhd_det hΩ hT).continuousOn.isOpen_inter_preimage hΩ isOpen_ne),
    fun z hz ↦ (Classical.em (z ∈ D)).elim Or.inl fun hzD ↦
      Or.inr ⟨hD_sub hz, hfr z ⟨hz, by rwa [hD_open.interior_eq]⟩⟩⟩

/-- The singular set $\{z \in D \mid \det T(z) = 0\}$ of a holomorphic matrix function $T$ on an
open neighborhood $\Omega$ of a compact closure $\overline{D}$ of a preconnected set $D$ is finite
whenever $\det T$ does not vanish identically on $D$. -/
theorem finite_det_eq_zero_of_differentiableOn {n : ℕ} {Ω D : Set ℂ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} (hΩ : IsOpen Ω) (hD_conn : IsPreconnected D)
    (hD_comp : IsCompact (closure D)) (hD_sub : closure D ⊆ Ω)
    (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω) (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0) :
    {z ∈ D | (T z).det = 0}.Finite := by
  let Z : Set ℂ := {z ∈ closure D | (T z).det = 0}
  have hZ_comp : IsCompact Z := hD_comp.of_isClosed_subset
    (((analyticOnNhd_det hΩ hT).mono hD_sub).continuousOn.preimage_isClosed_of_isClosed
      hD_comp.isClosed isClosed_singleton) (fun _ hz ↦ hz.1)
  have hex_open (z₀ : ℂ) : ∃ U : Set ℂ, IsOpen U ∧ (z₀ ∈ Z → z₀ ∈ U ∧ U ∩ Z ⊆ {z₀}) := by
    by_cases hz₀ : z₀ ∈ Z
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        (eventually_det_ne_zero_of_mem_closure hΩ hD_conn hD_sub hT hreg hz₀.1))
      exact ⟨ball z₀ ε, isOpen_ball, fun _ ↦
        ⟨mem_ball_self hε, fun z ⟨hzU, hzZ⟩ ↦ by by_contra hne; exact hball hzU hne hzZ.2⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun h ↦ (hz₀ h).elim⟩
  choose U hU_open hU_prop using hex_open
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hZ_comp.elim_finite_subcover_image
    (fun z _ ↦ hU_open z) (fun z hz ↦ Set.mem_biUnion hz (hU_prop z hz).1)
  have hZ_fin : Z.Finite := ht_fin.subset fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
    exact ((hU_prop w (ht_sub hw)).2 ⟨hzw, hz⟩ : z = w) ▸ hw
  exact hZ_fin.subset fun z ⟨hzD, hdet⟩ ↦ ⟨subset_closure hzD, hdet⟩

private theorem keldysh_decomposition_core {n : ℕ} {Ω D : Set ℂ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_conn : IsPreconnected D) (hD_sub : closure D ⊆ Ω)
    (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω)
    (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0) (hΛ : {z ∈ D | (T z).det = 0}.Finite) :
    ∃ (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ)
      (e : (Σ b : Fin r, Fin (s b)) ≃
        Fin (∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat))
      (U W : Matrix (Fin n)
        (Fin (∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat)) ℂ)
      (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      (∀ b, μ b ∈ {z ∈ D | (T z).det = 0} ∧ 1 ≤ s b) ∧
      (∀ lam ∈ {z ∈ D | (T z).det = 0},
        ∑ b ∈ Finset.univ.filter (fun b ↦ μ b = lam), s b =
          (analyticOrderAt (fun z ↦ (T z).det) lam).toNat ∧
        (Finset.univ.filter (fun b ↦ μ b = lam)).card =
          Module.finrank ℂ (LinearMap.ker (T lam).mulVecLin) ∧
        LinearMap.ker (T lam).mulVecLin = Submodule.span ℂ
          {v | ∃ (b : Fin r) (p : Fin (s b)), μ b = lam ∧ p.val = 0 ∧
            v = fun a ↦ U a (e ⟨b, p⟩)}) ∧
      (∀ (b : Fin r) (p : Fin (s b)),
        (p.val = 0 → (fun a ↦ U a (e ⟨b, p⟩)) ≠ 0) ∧
        (p.val = s b - 1 → (fun a ↦ W a (e ⟨b, p⟩)) ≠ 0)) ∧
      (∀ (b : Fin r) (ℓ : Fin (s b)),
        (∑ k : Fin (ℓ.val + 1), ((k.val.factorial : ℂ)⁻¹ • (entrywiseIteratedDeriv k.val T (μ b) *ᵥ
          fun a ↦ U a (e ⟨b, ⟨ℓ.val - k.val, (Nat.sub_le _ _).trans_lt ℓ.isLt⟩⟩)))) = 0 ∧
        (∑ k : Fin (ℓ.val +
            1), ((k.val.factorial : ℂ)⁻¹ • ((entrywiseIteratedDeriv k.val T (μ b))ᴴ *ᵥ
          fun a ↦ W a (e ⟨b, ⟨s b - 1 - (ℓ.val - k.val), (Nat.sub_le _ _).trans_lt
            (Nat.sub_lt (Nat.zero_lt_of_lt ℓ.isLt) Nat.one_pos)⟩⟩)))) = 0) ∧
      (∀ i j, ∀ z₀ ∈ D ∪ {z ∈ Ω | (T z).det ≠ 0}, DifferentiableAt ℂ (fun z ↦ H z i j) z₀) ∧
      ∀ ξ ∉ {z ∈ D | (T z).det = 0},
        (T ξ)⁻¹ = U * (ξ • 1 - jordanMatrix μ s e)⁻¹ * Wᴴ + H ξ := by
  classical
  let Λ : Set ℂ := {z ∈ D | (T z).det = 0}; let Λf : Finset ℂ := hΛ.toFinset
  let mLoc (lam : ℂ) : ℕ := (analyticOrderAt (fun z ↦ (T z).det) lam).toNat
  choose rLoc sLoc eLoc ULoc WLoc HLoc hsLoc_pos hsLoc_sum hrLoc_dim hkerLoc hleadLoc hchainLoc
    hHLoc_ana hLoc_eq using fun lam : Λf ↦ exists_local_keldysh_principalPart
      (fun a c ↦ (hT a c).analyticAt
        (hΩ.mem_nhds (hD_sub (subset_closure (hΛ.mem_toFinset.mp lam.property).1))))
      (eventually_det_ne_zero_of_mem_closure hΩ hD_conn hD_sub hT hreg
        (subset_closure (hΛ.mem_toFinset.mp lam.property).1)).frequently
  let r : ℕ := ∑ lam : Λf, rLoc lam
  let eBlk : (Σ lam : Λf, Fin (rLoc lam)) ≃ Fin r := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; rfl)
  let μ : Fin r → ℂ := fun b ↦ (eBlk.symm b).1.val
  let s : Fin r → ℕ := fun b ↦ sLoc (eBlk.symm b).1 (eBlk.symm b).2
  have hs_eBlk (x : Σ lam : Λf, Fin (rLoc lam)) : s (eBlk x) = sLoc x.1 x.2 := by
    change sLoc (eBlk.symm (eBlk x)).1 (eBlk.symm (eBlk x)).2 = sLoc x.1 x.2
    rw [eBlk.symm_apply_apply x]
  have hsum_s : ∑ b : Fin r, s b = ∑ lam ∈ Λf, mLoc lam := by
    rw [← eBlk.sum_comp, Fintype.sum_sigma]; simp_rw [hs_eBlk, hsLoc_sum]
    exact Finset.sum_coe_sort Λf mLoc
  let e : (Σ b : Fin r, Fin (s b)) ≃ Fin (∑ lam ∈ Λf, mLoc lam) := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum_s)
  let mkMat (F : ∀ lam : Λf, Matrix (Fin n) (Fin (mLoc lam.val)) ℂ) :
      Matrix (Fin n) (Fin (∑ lam ∈ Λf, mLoc lam)) ℂ := Matrix.of fun a j ↦
    F (eBlk.symm (e.symm j).1).1 a
      (eLoc (eBlk.symm (e.symm j).1).1 ⟨(eBlk.symm (e.symm j).1).2, (e.symm j).2⟩)
  have hgen : ∀ (F : ∀ lam : Λf, Matrix (Fin n) (Fin (mLoc lam.val)) ℂ) (lam : Λf)
      (j : Fin (rLoc lam)) (row : Fin n) (y : Σ lam : Λf, Fin (rLoc lam)) (t : Fin (sLoc y.1 y.2))
      (_ : y = ⟨lam, j⟩) (hsy : sLoc y.1 y.2 = sLoc lam j),
      F y.1 row (eLoc y.1 ⟨y.2, t⟩) = F lam row (eLoc lam ⟨j, Fin.cast hsy t⟩) := by
    rintro F lam j row _ t rfl _; rfl
  have heval (F : ∀ lam : Λf, Matrix (Fin n) (Fin (mLoc lam.val)) ℂ) (lam : Λf)
      (j : Fin (rLoc lam)) (row : Fin n) (p : Fin (s (eBlk ⟨lam, j⟩))) :
      mkMat F row (e ⟨eBlk ⟨lam, j⟩, p⟩) =
        F lam row (eLoc lam ⟨j, Fin.cast (hs_eBlk ⟨lam, j⟩) p⟩) := by
    simp only [mkMat, Matrix.of_apply]
    generalize hx : e.symm (e ⟨eBlk ⟨lam, j⟩, p⟩) = x
    have hx_eq : x = ⟨eBlk ⟨lam, j⟩, p⟩ := hx.symm.trans (e.symm_apply_apply _); subst hx_eq
    exact hgen F lam j row (eBlk.symm (eBlk ⟨lam, j⟩)) p (eBlk.symm_apply_apply _)
      (hs_eBlk ⟨lam, j⟩)
  have heval_symm (F : ∀ lam : Λf, Matrix (Fin n) (Fin (mLoc lam.val)) ℂ) (b : Fin r)
      (row : Fin n) (p : Fin (s b)) :
      mkMat F row (e ⟨b, p⟩) =
        F (eBlk.symm b).1 row (eLoc (eBlk.symm b).1 ⟨(eBlk.symm b).2, p⟩) := by
    simp only [mkMat, Matrix.of_apply]; generalize hx : e.symm (e ⟨b, p⟩) = x
    have hx_eq : x = ⟨b, p⟩ := hx.symm.trans (e.symm_apply_apply _); subst hx_eq; rfl
  let U := mkMat ULoc; let W := mkMat WLoc
  have hμs : ∀ b, μ b ∈ Λ ∧ 1 ≤ s b := fun b ↦
    ⟨hΛ.mem_toFinset.mp (eBlk.symm b).1.property, hsLoc_pos _ _⟩
  let P (z : ℂ) := U * jordanMatrixResolvent μ s e z * Wᴴ
  let PLoc (lam : Λf) (z : ℂ) :=
    ULoc lam * jordanMatrixResolvent (fun _ ↦ lam.val) (sLoc lam) (eLoc lam) z * (WLoc lam)ᴴ
  have hP_split (z : ℂ) : P z = ∑ lam : Λf, PLoc lam z := by
    ext a c; dsimp only [P]
    rw [Matrix.sum_apply, mul_jordanMatrixResolvent_mul_conjTranspose_apply]
    simp_rw [PLoc, mul_jordanMatrixResolvent_mul_conjTranspose_apply]
    rw [← eBlk.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hμ_eq : μ (eBlk ⟨lam, j⟩) = lam.val := by simp [μ]
    have hs_eq : s (eBlk ⟨lam, j⟩) = sLoc lam j := hs_eBlk ⟨lam, j⟩
    refine Finset.sum_equiv (finCongr hs_eq) (by simp) fun p _ ↦
      Finset.sum_equiv (finCongr hs_eq) (by simp) fun q _ ↦ ?_
    rw [show U a (e ⟨eBlk ⟨lam, j⟩, p⟩) = _ from heval ULoc lam j a p,
      show W c (e ⟨eBlk ⟨lam, j⟩, q⟩) = _ from heval WLoc lam j c q]; congr 2
    simp only [jordanBlockResolvent_apply, hμ_eq, finCongr_apply, Fin.val_cast]
  let H : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦
    if h : z ∈ Λ then let lam : Λf := ⟨z, hΛ.mem_toFinset.mpr h⟩
      HLoc lam z - ∑ lam' ∈ Finset.univ.erase lam, PLoc lam' z
    else (T z)⁻¹ - P z
  refine ⟨r, μ, s, e, U, W, H, hμs, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam; let lam' : Λf := ⟨lam, hΛ.mem_toFinset.mpr hlam⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_filter, ← eBlk.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single lam'
        (fun x _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [show μ (eBlk ⟨x, j⟩) = x.val by simp [μ]]
          exact ite_eq_right_iff.mpr fun h ↦ (hne (Subtype.ext h)).elim)
        (fun h ↦ (h (Finset.mem_univ lam')).elim), ← hsLoc_sum lam']
      exact Finset.sum_congr rfl fun j _ ↦ by simp [μ, lam', hs_eBlk]
    · rw [Finset.card_filter, ← eBlk.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single lam'
        (fun x _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [show μ (eBlk ⟨x, j⟩) = x.val by simp [μ]]
          exact ite_eq_right_iff.mpr fun h ↦ (hne (Subtype.ext h)).elim)
        (fun h ↦ (h (Finset.mem_univ lam')).elim), ← hrLoc_dim lam']
      simp [μ, lam']
    · rw [hkerLoc lam']; congr 1; ext v; refine ⟨?_, ?_⟩
      · rintro ⟨j, p, hp0, rfl⟩
        refine ⟨eBlk ⟨lam', j⟩, Fin.cast (hs_eBlk ⟨lam', j⟩).symm p, by simp [μ, lam'],
          by simpa using hp0, ?_⟩
        ext a; symm; simpa using heval ULoc lam' j a (Fin.cast (hs_eBlk ⟨lam', j⟩).symm p)
      · rintro ⟨b, p, hμb, hp0, rfl⟩
        have hlam_eq : (eBlk.symm b).1 = lam' := Subtype.ext hμb
        cases hx : eBlk.symm b with
        | mk x j =>
          have hx' : x = lam' := by simpa [hx] using hlam_eq
          subst hx'
          have hb_eq : b = eBlk ⟨lam', j⟩ := (eBlk.apply_symm_apply b).symm.trans (congrArg eBlk hx)
          subst hb_eq
          refine ⟨j, Fin.cast (hs_eBlk ⟨lam', j⟩) p, by simpa using hp0, ?_⟩
          ext a; exact heval ULoc lam' j a p
  · intro b p; simp_rw [U, W, heval_symm]; exact hleadLoc (eBlk.symm b).1 (eBlk.symm b).2 p
  · intro b ℓ; simp_rw [U, W, heval_symm]; exact hchainLoc (eBlk.symm b).1 (eBlk.symm b).2 ℓ
  · intro a c z₀ hz₀
    by_cases hz₀Λ : z₀ ∈ Λ
    · let lam : Λf := ⟨z₀, hΛ.mem_toFinset.mpr hz₀Λ⟩
      have hH_eq : (fun z ↦ H z a c) =ᶠ[𝓝 z₀]
          fun z ↦ HLoc lam z a c - (∑ lam' ∈ Finset.univ.erase lam, PLoc lam' z) a c := by
        have hev_ne : ∀ᶠ z in 𝓝[≠] z₀,
            H z a c = HLoc lam z a c - (∑ lam' ∈ Finset.univ.erase lam, PLoc lam' z) a c := by
          filter_upwards [eventually_notMem_of_finite hΛ z₀, hLoc_eq lam, self_mem_nhdsWithin]
            with z (hzΛ' : z ∉ Λ) hTz (hne : z ≠ z₀)
          rw [inv_sub_jordanMatrix (fun _ ↦ lam.val) (sLoc lam) (eLoc lam)
            (by rintro ⟨_, rfl⟩; exact hne rfl)] at hTz
          have hsplit : P z = PLoc lam z + ∑ lam' ∈ Finset.univ.erase lam, PLoc lam' z := by
            simpa only [P, PLoc] using
              (hP_split z).trans (Finset.add_sum_erase _ _ (Finset.mem_univ lam)).symm
          simp only [H, dite_eq_right_iff.mpr (fun h ↦ (hzΛ' h).elim), hTz, hsplit,
            Matrix.sub_apply, Matrix.add_apply]; ring
        filter_upwards [eventually_nhdsWithin_iff.mp hev_ne] with z hz
        exact if hzz : z = z₀ then by subst hzz; simp [H, hz₀Λ, lam] else hz hzz
      refine DifferentiableAt.congr_of_eventuallyEq
        ((hHLoc_ana lam a c).differentiableAt.sub ?_) hH_eq
      simp_rw [Matrix.sum_apply]
      exact DifferentiableAt.fun_sum fun lam' hlam' ↦
        differentiableAt_mul_jordanMatrixResolvent_mul_conjTranspose
          (fun _ ↦ lam'.val) (sLoc lam') (eLoc lam') (ULoc lam') (WLoc lam')
          (fun ⟨_, heq⟩ ↦ (Finset.ne_of_mem_erase hlam') (Subtype.ext heq)) a c
    · have hz₀Ω : z₀ ∈ Ω := hz₀.elim (fun h ↦ hD_sub (subset_closure h)) (fun h ↦ h.1)
      have hdet_ne : (T z₀).det ≠ 0 := hz₀.elim (fun hD h0 ↦ hz₀Λ ⟨hD, h0⟩) (fun h ↦ h.2)
      have hH_eq : (fun z ↦ H z a c) =ᶠ[𝓝 z₀] fun z ↦ (T z)⁻¹ a c - P z a c := by
        filter_upwards [hΛ.isClosed.isOpen_compl.mem_nhds hz₀Λ] with z (hz : z ∉ Λ); simp [H, hz]
      exact DifferentiableAt.congr_of_eventuallyEq
        ((analyticAt_inv_apply (fun i j ↦ (hT i j).analyticAt (hΩ.mem_nhds hz₀Ω)) hdet_ne a c).sub
          (differentiableAt_mul_jordanMatrixResolvent_mul_conjTranspose μ s e U W
            (fun ⟨b, hb⟩ ↦ hz₀Λ (hb ▸ (hμs b).1)) a c)) hH_eq
  · intro ξ (hξΛ : ξ ∉ Λ)
    rw [inv_sub_jordanMatrix μ s e (fun ⟨b, hb⟩ ↦ hξΛ (hb ▸ (hμs b).1))]; simp [H, hξΛ, P]

/-- **Keldysh's theorem (open domain form)**: Let $T : \Omega \to M_n(\mathbb{C})$ be holomorphic on
an open neighborhood $\Omega$ of the compact closure $\overline{D}$ of a preconnected set $D$,
with $\det T(\xi_0) \neq 0$ for some $\xi_0 \in D$. Then $\Lambda = \{z \in D \mid \det T(z) = 0\}$
is finite, and on $D \setminus \Lambda$, $T(\xi)^{-1} = U (\xi I_m - J)^{-1} W^* + H(\xi)$ where
$J$ is a block-diagonal Jordan matrix whose block sizes and block counts at each
$\lambda \in \Lambda$ equal $\mathrm{ord}_\lambda(\det T)$ and $\dim_{\mathbb{C}} \ker T(\lambda)$,
$U$ and $W$ form canonical right and left generalized-eigenvector chains of $T$ with leading right
vectors spanning $\ker T(\lambda)$, and $H$ is holomorphic on $D$. -/
theorem keldysh_decomposition {n : ℕ} {Ω D : Set ℂ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_conn : IsPreconnected D) (hD_comp : IsCompact (closure D))
    (hD_sub : closure D ⊆ Ω) (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω)
    (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0) :
    let Λ := {z ∈ D | (T z).det = 0}
    let hΛ : Λ.Finite :=
      finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT hreg
    let m := ∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat
    ∃ (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
      (U W : Matrix (Fin n) (Fin m) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      (∀ b, μ b ∈ Λ ∧ 1 ≤ s b) ∧
      (∀ lam ∈ Λ,
        ∑ b ∈ Finset.univ.filter (fun b ↦ μ b = lam), s b =
          (analyticOrderAt (fun z ↦ (T z).det) lam).toNat ∧
        (Finset.univ.filter (fun b ↦ μ b = lam)).card =
          Module.finrank ℂ (LinearMap.ker (T lam).mulVecLin) ∧
        LinearMap.ker (T lam).mulVecLin = Submodule.span ℂ
          {v | ∃ (b : Fin r) (p : Fin (s b)), μ b = lam ∧ p.val = 0 ∧
            v = fun a ↦ U a (e ⟨b, p⟩)}) ∧
      (∀ (b : Fin r) (p : Fin (s b)),
        (p.val = 0 → (fun a ↦ U a (e ⟨b, p⟩)) ≠ 0) ∧
        (p.val = s b - 1 → (fun a ↦ W a (e ⟨b, p⟩)) ≠ 0)) ∧
      (∀ (b : Fin r) (ℓ : Fin (s b)),
        (∑ k : Fin (ℓ.val + 1), ((k.val.factorial : ℂ)⁻¹ • (entrywiseIteratedDeriv k.val T (μ b) *ᵥ
          fun a ↦ U a (e ⟨b, ⟨ℓ.val - k.val, (Nat.sub_le _ _).trans_lt ℓ.isLt⟩⟩)))) = 0 ∧
        (∑ k : Fin (ℓ.val +
            1), ((k.val.factorial : ℂ)⁻¹ • ((entrywiseIteratedDeriv k.val T (μ b))ᴴ *ᵥ
          fun a ↦ W a (e ⟨b, ⟨s b - 1 - (ℓ.val - k.val), (Nat.sub_le _ _).trans_lt
            (Nat.sub_lt (Nat.zero_lt_of_lt ℓ.isLt) Nat.one_pos)⟩⟩)))) = 0) ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) D) ∧
      ∀ ξ ∈ D \ Λ,
        (T ξ)⁻¹ = U * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹ * Wᴴ + H ξ := by
  obtain ⟨r, μ, s, e, U, W, H, hμs, hmult, hlead, hchain, hH, hdecomp⟩ :=
    keldysh_decomposition_core hΩ hD_conn hD_sub hT hreg
      (finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT hreg)
  exact ⟨r, μ, s, e, U, W, H, hμs, hmult, hlead, hchain,
    fun i j z hz ↦ (hH i j z (Or.inl hz)).differentiableWithinAt, fun ξ hξ ↦ hdecomp ξ hξ.2⟩

/-- **Keldysh's theorem (closure form)**: Under the hypotheses of `keldysh_decomposition` for open
$D$, if moreover $\det T(\xi) \neq 0$ for every $\xi \in \partial D$, then $H$ extends
holomorphically to an open neighborhood $\Omega' \supseteq \overline{D}$ and the Keldysh identity,
multiplicities, kernel span, and canonical right/left Jordan chains hold throughout
$\overline{D} \setminus \Lambda$. -/
theorem keldysh_decomposition_closure {n : ℕ} {Ω D : Set ℂ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hD_comp : IsCompact (closure D)) (hD_sub : closure D ⊆ Ω)
    (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω)
    (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0) (hfr : ∀ ξ ∈ frontier D, (T ξ).det ≠ 0) :
    let Λ := {z ∈ D | (T z).det = 0}
    let hΛ : Λ.Finite :=
      finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT hreg
    let m := ∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat
    ∃ (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m)
      (U W : Matrix (Fin n) (Fin m) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      (∀ b, μ b ∈ Λ ∧ 1 ≤ s b) ∧
      (∀ lam ∈ Λ,
        ∑ b ∈ Finset.univ.filter (fun b ↦ μ b = lam), s b =
          (analyticOrderAt (fun z ↦ (T z).det) lam).toNat ∧
        (Finset.univ.filter (fun b ↦ μ b = lam)).card =
          Module.finrank ℂ (LinearMap.ker (T lam).mulVecLin) ∧
        LinearMap.ker (T lam).mulVecLin = Submodule.span ℂ
          {v | ∃ (b : Fin r) (p : Fin (s b)), μ b = lam ∧ p.val = 0 ∧
            v = fun a ↦ U a (e ⟨b, p⟩)}) ∧
      (∀ (b : Fin r) (p : Fin (s b)),
        (p.val = 0 → (fun a ↦ U a (e ⟨b, p⟩)) ≠ 0) ∧
        (p.val = s b - 1 → (fun a ↦ W a (e ⟨b, p⟩)) ≠ 0)) ∧
      (∀ (b : Fin r) (ℓ : Fin (s b)),
        (∑ k : Fin (ℓ.val + 1), ((k.val.factorial : ℂ)⁻¹ • (entrywiseIteratedDeriv k.val T (μ b) *ᵥ
          fun a ↦ U a (e ⟨b, ⟨ℓ.val - k.val, (Nat.sub_le _ _).trans_lt ℓ.isLt⟩⟩)))) = 0 ∧
        (∑ k : Fin (ℓ.val +
            1), ((k.val.factorial : ℂ)⁻¹ • ((entrywiseIteratedDeriv k.val T (μ b))ᴴ *ᵥ
          fun a ↦ W a (e ⟨b, ⟨s b - 1 - (ℓ.val - k.val), (Nat.sub_le _ _).trans_lt
            (Nat.sub_lt (Nat.zero_lt_of_lt ℓ.isLt) Nat.one_pos)⟩⟩)))) = 0) ∧
      (∃ Ω', IsOpen Ω' ∧ closure D ⊆ Ω' ∧ ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) Ω') ∧
      ∀ ξ ∈ closure D \ Λ,
        (T ξ)⁻¹ = U * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - jordanMatrix μ s e)⁻¹ * Wᴴ + H ξ := by
  obtain ⟨r, μ, s, e, U, W, H, hμs, hmult, hlead, hchain, hH, hdecomp⟩ :=
    keldysh_decomposition_core hΩ hD_conn hD_sub hT hreg
      (finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT hreg)
  obtain ⟨hΩ'_open, hcl_sub⟩ := closure_keldysh_open_nhd hΩ hD_open hD_sub hT hfr
  exact ⟨r, μ, s, e, U, W, H, hμs, hmult, hlead, hchain,
    ⟨_, hΩ'_open, hcl_sub, fun i j z hz ↦ (hH i j z hz).differentiableWithinAt⟩,
    fun ξ hξ ↦ hdecomp ξ hξ.2⟩

private theorem simple_pole_rank_one_residue_spec {n : ℕ}
    {T H : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} {u w : Fin n → ℂ}
    (hT : ∀ a b, DifferentiableAt ℂ (fun z ↦ T z a b) lam) (hdet0 : (T lam).det = 0)
    (hdet_ev : ∀ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0)
    (hH_cont : ∀ a b, ContinuousAt (fun z ↦ H z a b) lam)
    (hdecomp : ∀ᶠ z in 𝓝[≠] lam,
      (T z)⁻¹ = (z - lam)⁻¹ • Matrix.vecMulVec u (star w) + H z) :
    u ≠ 0 ∧ w ≠ 0 ∧ T lam *ᵥ u = 0 ∧ (T lam)ᴴ *ᵥ w = 0 ∧
      dotProduct (star w) ((Matrix.of fun a b ↦ deriv (fun z ↦ T z a b) lam) *ᵥ u) = 1 := by
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec u (star w)
  have hT_cont := fun a b ↦ (hT a b).continuousAt
  have hR_cont : ∀ a b, ContinuousAt (fun _ : ℂ ↦ R a b) lam := fun _ _ ↦ continuousAt_const
  have hcont_mul : ∀ {A B : ℂ → Matrix (Fin n) (Fin n) ℂ},
      (∀ a b, ContinuousAt (fun z ↦ A z a b) lam) → (∀ a b, ContinuousAt (fun z ↦ B z a b) lam) →
      ∀ a b, ContinuousAt (fun z ↦ (A z * B z) a b) lam := fun hA hB a b ↦ by
    simp_rw [Matrix.mul_apply]; exact tendsto_finsetSum Finset.univ fun c _ ↦ (hA a c).mul (hB c b)
  have hsub0 : Tendsto (fun z : ℂ ↦ z - lam) (𝓝[≠] lam) (𝓝 0) := by
    simpa [Pi.sub_def, sub_self] using ((continuousAt_id (x := lam)).sub
      (continuousAt_const (y := lam))).tendsto.mono_left (nhdsWithin_le_nhds (s := {lam}ᶜ))
  have hR_ne : R ≠ 0 := fun hR0 ↦ by
    have hmul : ∀ᶠ z in 𝓝[≠] lam, T z * H z = 1 := by
      filter_upwards [hdet_ev, hdecomp] with z hdet hdec
      change (T z)⁻¹ = (z - lam)⁻¹ • R + H z at hdec; rw [hR0, smul_zero, zero_add] at hdec
      rw [← hdec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    have hlim : T lam * H lam = 1 := by
      ext a b; exact tendsto_nhds_unique
        ((hcont_mul hT_cont hH_cont a b).tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hmul.mono fun z hz ↦ by dsimp only; rw [hz]))
    have hdet1 := congrArg Matrix.det hlim
    rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at hdet1; exact zero_ne_one hdet1
  have hu_ne : u ≠ 0 := fun hu0 ↦ hR_ne (by ext a b; simp [R, hu0])
  have hw_ne : w ≠ 0 := fun hw0 ↦ hR_ne (by ext a b; simp [R, hw0])
  have hlim_zero : ∀ {A B : ℂ → Matrix (Fin n) (Fin n) ℂ},
      (∀ a b, ContinuousAt (fun z ↦ A z a b) lam) → (∀ a b, ContinuousAt (fun z ↦ B z a b) lam) →
      (∀ᶠ z in 𝓝[≠] lam, (z - lam) • (1 : Matrix (Fin n) (Fin n) ℂ) = A z + (z - lam) • B z) →
      A lam = 0 := fun {A B} hA hB hev ↦ by
    ext a b
    have h1 : Tendsto (fun z ↦ (A z + (z - lam) • B z) a b) (𝓝[≠] lam) (𝓝 (A lam a b)) := by
      simpa [Matrix.add_apply, Matrix.smul_apply] using
        ((hA a b).tendsto.mono_left nhdsWithin_le_nhds).add
          (hsub0.mul ((hB a b).tendsto.mono_left nhdsWithin_le_nhds))
    have h2 : Tendsto (fun z ↦ ((z - lam) • (1 : Matrix (Fin n) (Fin n) ℂ)) a b)
        (𝓝[≠] lam) (𝓝 0) := by
      simpa [Matrix.smul_apply] using
        hsub0.mul (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℂ) a b))
    simpa using tendsto_nhds_unique h1 (h2.congr' (hev.mono fun z hz ↦ by dsimp only; rw [hz]))
  have hTR : T lam * R = 0 :=
    hlim_zero (hcont_mul hT_cont hR_cont) (hcont_mul hT_cont hH_cont) <| by
      filter_upwards [hdet_ev, hdecomp, self_mem_nhdsWithin] with z hdet hdec (hne : z ≠ lam)
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = (z - lam)⁻¹ • (T z * R) + T z * H z by
          rw [← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), hdec, Matrix.mul_add,
            Matrix.mul_smul], smul_add, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  have hRT : R * T lam = 0 :=
    hlim_zero (hcont_mul hR_cont hT_cont) (hcont_mul hH_cont hT_cont) <| by
      filter_upwards [hdet_ev, hdecomp, self_mem_nhdsWithin] with z hdet hdec (hne : z ≠ lam)
      rw [show (1 : Matrix (Fin n) (Fin n) ℂ) = (z - lam)⁻¹ • (R * T z) + H z * T z by
          rw [← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), hdec, Matrix.add_mul,
            Matrix.smul_mul], smul_add, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hw_ne; obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hu_ne
  have hTu : T lam *ᵥ u = 0 := by
    ext a; have h0 := congrFun (congrFun hTR a) b₀
    simp only [Matrix.mul_apply, R, Matrix.vecMulVec_apply, Matrix.zero_apply, Pi.star_apply,
      ← mul_assoc, ← Finset.sum_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hb₀)
  have hstar_wT (b : Fin n) : ∑ c, star (w c) * T lam c b = 0 := by
    have h0 := congrFun (congrFun hRT a₀) b
    simp only [Matrix.mul_apply, R, Matrix.vecMulVec_apply, Matrix.zero_apply, Pi.star_apply,
      mul_assoc, ← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha₀
  let T' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ deriv (fun z ↦ T z a b) lam
  have hT'_id : T' * R + T lam * H lam = 1 := by
    have hev : ∀ᶠ z in 𝓝[≠] lam,
        (1 : Matrix (Fin n) (Fin n) ℂ) = ((z - lam)⁻¹ • (T z - T lam)) * R + T z * H z := by
      filter_upwards [hdet_ev, hdecomp] with z hdet hdec
      rw [← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), hdec, Matrix.mul_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, hTR, sub_zero]
    ext a b
    have h1 : Tendsto (fun z ↦ (((z - lam)⁻¹ • (T z - T lam)) * R + T z * H z) a b)
        (𝓝[≠] lam) (𝓝 ((T' * R + T lam * H lam) a b)) := by
      simp_rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      refine (tendsto_finsetSum _ fun c _ ↦ ?_).add (tendsto_finsetSum _ fun c _ ↦
        ((hT_cont a c).mul (hH_cont c b)).tendsto.mono_left nhdsWithin_le_nhds)
      simpa [slope_def_field, div_eq_inv_mul, T'] using
        (hT a c).hasDerivAt.tendsto_slope.mul tendsto_const_nhds
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr' (hev.mono fun z hz ↦ by dsimp only; rw [← hz]))
  have hTw : (T lam)ᴴ *ᵥ w = 0 := by
    ext b; simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm] using
      congrArg star (hstar_wT b)
  refine ⟨hu_ne, hw_ne, hTu, hTw, ?_⟩
  have h0 : ∑ a, star (w a) * (T' * R + T lam * H lam) a b₀ = star (w b₀) := by
    rw [hT'_id]; simp [Matrix.one_apply]
  have hLHS1 : ∑ a, star (w a) * (T' * R) a b₀ = dotProduct (star w) (T' *ᵥ u) * star (w b₀) := by
    simp only [Matrix.mul_apply, R, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hLHS2 : ∑ a, star (w a) * (T lam * H lam) a b₀ = 0 := by
    simp only [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c _ ↦ by
      simp_rw [← mul_assoc, ← Finset.sum_mul, hstar_wT c, zero_mul]
  simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib] at h0
  rw [hLHS1, hLHS2, add_zero] at h0
  exact mul_right_cancel₀ (star_ne_zero.mpr hb₀) (by simpa using h0)

private theorem keldysh_simple_eigenvalues_core {n : ℕ} {Ω D : Set ℂ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_conn : IsPreconnected D) (hD_sub : closure D ⊆ Ω)
    (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω)
    (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0) (hΛ : {z ∈ D | (T z).det = 0}.Finite)
    (hsimple : ∀ lam ∈ {z ∈ D | (T z).det = 0}, analyticOrderAt (fun z ↦ (T z).det) lam = 1) :
    let m := hΛ.toFinset.card
    (∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat = m) ∧
    ∃ (eig : Fin m → ℂ) (U W : Matrix (Fin n) (Fin m) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      Function.Injective eig ∧ Set.range eig = {z ∈ D | (T z).det = 0} ∧
      (∀ i j, ∀ z₀ ∈ D ∪ {z ∈ Ω | (T z).det ≠ 0}, DifferentiableAt ℂ (fun z ↦ H z i j) z₀) ∧
      (∀ ξ ∉ {z ∈ D | (T z).det = 0},
        (T ξ)⁻¹ = U * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.diagonal eig)⁻¹ * Wᴴ + H ξ) ∧
      ∀ i : Fin m, (fun r ↦ U r i) ≠ 0 ∧ (fun r ↦ W r i) ≠ 0 ∧
        T (eig i) *ᵥ (fun r ↦ U r i) = 0 ∧ (T (eig i))ᴴ *ᵥ (fun r ↦ W r i) = 0 ∧
        dotProduct (star fun r ↦ W r i)
          ((Matrix.of fun r s ↦ deriv (fun z ↦ T z r s) (eig i)) *ᵥ (fun r ↦ U r i)) = 1 := by
  let Λ : Set ℂ := {z ∈ D | (T z).det = 0}; let m := hΛ.toFinset.card
  have hm_eq : ∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat = m := by
    rw [Finset.sum_congr rfl fun lam hlam ↦ by rw [hsimple lam (hΛ.mem_toFinset.mp hlam)]]; simp [m]
  obtain ⟨r, μ, s, e, U, W, H, hμs, hmult_all, _, _, hH, hdecomp⟩ :=
    keldysh_decomposition_core hΩ hD_conn hD_sub hT hreg hΛ
  have hmult := fun lam hlam ↦ (hmult_all lam hlam).1
  have hs1 (b : Fin r) : s b = 1 := by
    have hle := Finset.single_le_sum (s := Finset.univ.filter fun b' ↦ μ b' = μ b) (f := s)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩)
    rw [hmult (μ b) (hμs b).1, hsimple (μ b) (hμs b).1] at hle; exact le_antisymm hle (hμs b).2
  have hμ_inj : Function.Injective μ := fun b₁ b₂ hμeq ↦ by
    by_contra hne
    have h2 : s b₁ + s b₂ ≤ ∑ b' ∈ Finset.univ.filter (fun b' ↦ μ b' = μ b₁), s b' := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        (Finset.mem_insert.mp hx).elim (· ▸ rfl) fun hx' ↦
          (Finset.mem_singleton.mp hx') ▸ hμeq.symm⟩
    rw [hs1 b₁, hs1 b₂, hmult (μ b₁) (hμs b₁).1, hsimple (μ b₁) (hμs b₁).1] at h2
    exact absurd h2 (by decide)
  let e' : (Σ b : Fin r, Fin (s b)) ≃ Fin m := e.trans (finCongr hm_eq)
  let U' : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a j ↦ U a ((finCongr hm_eq).symm j)
  let W' : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun a j ↦ W a ((finCongr hm_eq).symm j)
  let eig : Fin m → ℂ := fun i ↦ μ (e'.symm i).1
  have hfin_zero (b : Fin r) (p : Fin (s b)) : p.val = 0 := by have := p.isLt; have := hs1 b; omega
  have hf_inj : Function.Injective (fun i : Fin m ↦ (e'.symm i).1) := fun i j hij ↦ by
    apply e'.symm.injective
    cases hi : e'.symm i with | mk b₁ p₁ =>
    cases hj : e'.symm j with | mk b₂ p₂ =>
    dsimp only at hij; rw [hi, hj] at hij; subst hij
    congr 1; exact Fin.ext ((hfin_zero b₁ p₁).trans (hfin_zero b₁ p₂).symm)
  have heig_inj : Function.Injective eig := hμ_inj.comp hf_inj
  have heig_range : Set.range eig = Λ := by
    ext lam; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (hμs _).1, fun hlam ↦ ?_⟩
    have hsum1 : ∑ b ∈ Finset.univ.filter (fun b ↦ μ b = lam), s b = 1 := by
      rw [hmult lam hlam, hsimple lam hlam]; rfl
    obtain ⟨b, hb⟩ : (Finset.univ.filter (fun b ↦ μ b = lam)).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum1
      exact zero_ne_one hsum1
    exact ⟨e' ⟨b, ⟨0, by rw [hs1 b]; omega⟩⟩, by simp [eig, (Finset.mem_filter.mp hb).2]⟩
  have hjordan_eq : jordanMatrix μ s e' = Matrix.diagonal eig := by
    ext i j; rw [jordanMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [dite_true, ite_true, Fin.cast_refl, id_eq, jordanBlock_apply_diag, eig]
    · simp [hij, show (e'.symm i).1 ≠ (e'.symm j).1 from fun h ↦ hij (hf_inj h)]
  have hdecomp' : ∀ ξ ∉ Λ,
      (T ξ)⁻¹ = U' * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.diagonal eig)⁻¹ * W'ᴴ + H ξ :=
    fun ξ hξ ↦ by
      have hnot_μ : ξ ∉ Set.range μ := fun ⟨b, hb⟩ ↦ hξ (hb ▸ (hμs b).1)
      rw [hdecomp ξ hξ, inv_sub_jordanMatrix μ s e hnot_μ, ← hjordan_eq,
        inv_sub_jordanMatrix μ s e' hnot_μ]
      congr 1; ext a c; simp_rw [mul_jordanMatrixResolvent_mul_conjTranspose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp [U', W', e']
  refine ⟨hm_eq, eig, U', W', H, heig_inj, heig_range, hH, hdecomp', fun i ↦ ?_⟩
  let lam := eig i; have hlamΛ : lam ∈ Λ := heig_range ▸ Set.mem_range_self i
  let H_loc (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := H z + ∑ j ∈ Finset.univ.erase i,
    (z - eig j)⁻¹ • Matrix.vecMulVec (fun r ↦ U' r j) (star (fun r ↦ W' r j))
  have hinv_diag (z : ℂ) (hz : z ∉ Λ) :
      (z • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.diagonal eig)⁻¹ =
        Matrix.diagonal (fun j ↦ (z - eig j)⁻¹) := Matrix.inv_eq_right_inv <| by
    ext j k; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    split_ifs with hjk
    · subst hjk
      rw [mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr fun h ↦ hz (heig_range ▸ ⟨j, h.symm⟩))]
    · simp
  have hH_cont (a b : Fin n) : ContinuousAt (fun z ↦ H_loc z a b) lam := by
    simp_rw [H_loc, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hH a b lam (Or.inl hlamΛ.1)).continuousAt.add <| tendsto_finsetSum _ fun j hj ↦
      ((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr fun heq ↦ Finset.ne_of_mem_erase hj (heig_inj heq.symm))).mul
        continuousAt_const
  have hdec_ev : ∀ᶠ z in 𝓝[≠] lam,
      (T z)⁻¹ = (z - lam)⁻¹ • Matrix.vecMulVec (fun r ↦ U' r i) (star (fun r ↦ W' r i)) +
        H_loc z := by
    filter_upwards [eventually_notMem_of_finite hΛ lam] with z hz
    rw [hdecomp' z hz, hinv_diag z hz]; ext a c
    have hprod : (U' * Matrix.diagonal (fun j ↦ (z - eig j)⁻¹) * W'ᴴ) a c =
        ∑ j : Fin m, (z - eig j)⁻¹ * (U' a j * star (W' c j)) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply]; simp only [Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.conjTranspose_apply]; ring
    simp only [H_loc, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, lam, hprod]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  exact simple_pole_rank_one_residue_spec
    (fun a b ↦ (hT a b).differentiableAt (hΩ.mem_nhds (hD_sub (subset_closure hlamΛ.1))))
    hlamΛ.2 (eventually_det_ne_zero_of_mem_closure hΩ hD_conn hD_sub hT hreg
      (subset_closure hlamΛ.1)) hH_cont hdec_ev

/-- **Simple-eigenvalue Keldysh theorem with residue normalization (open domain form)**:
When every $\lambda \in \Lambda = \{z \in D \mid \det T(z) = 0\}$ is simple
($\mathrm{ord}_\lambda(\det T) = 1$), the total algebraic multiplicity equals $|\Lambda|$, the
Jordan matrix reduces to $\mathrm{diag}(\lambda_1, \dots, \lambda_m)$, and the columns $u_i, w_i$
of $U, W$ are nonzero right/left eigenvectors of $T(\lambda_i)$ with
$\langle w_i, T'(\lambda_i) u_i \rangle = 1$. -/
theorem keldysh_simple_eigenvalues {n : ℕ} {Ω D : Set ℂ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_conn : IsPreconnected D) (hD_comp : IsCompact (closure D))
    (hD_sub : closure D ⊆ Ω) (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω)
    (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0)
    (hsimple : ∀ lam ∈ {z ∈ D | (T z).det = 0}, analyticOrderAt (fun z ↦ (T z).det) lam = 1) :
    let Λ := {z ∈ D | (T z).det = 0}
    let hΛ : Λ.Finite := finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT hreg
    let m := hΛ.toFinset.card
    (∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat = m) ∧
    ∃ (eig : Fin m → ℂ) (U W : Matrix (Fin n) (Fin m) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      Function.Injective eig ∧ Set.range eig = Λ ∧
      (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) D) ∧
      (∀ ξ ∈ D \ Λ,
        (T ξ)⁻¹ = U * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.diagonal eig)⁻¹ * Wᴴ + H ξ) ∧
      ∀ i : Fin m, let u : Fin n → ℂ := fun r ↦ U r i; let w : Fin n → ℂ := fun r ↦ W r i
        u ≠ 0 ∧ w ≠ 0 ∧ T (eig i) *ᵥ u = 0 ∧ (T (eig i))ᴴ *ᵥ w = 0 ∧
          dotProduct (star w) ((Matrix.of fun r s ↦ deriv (fun z ↦ T z r s) (eig i)) *ᵥ u) = 1 := by
  obtain ⟨hm, eig, U, W, H, hinj, hrng, hH, hdec, hspec⟩ := keldysh_simple_eigenvalues_core hΩ
    hD_conn hD_sub hT hreg (finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT
      hreg) hsimple
  exact ⟨hm, eig, U, W, H, hinj, hrng,
    fun i j z hz ↦ (hH i j z (Or.inl hz)).differentiableWithinAt, fun ξ hξ ↦ hdec ξ hξ.2, hspec⟩

/-- **Simple-eigenvalue Keldysh theorem with residue normalization (closure form)**:
Under the hypotheses of `keldysh_simple_eigenvalues` for open $D$, if moreover
$\det T(\xi) \neq 0$ for every $\xi \in \partial D$, then $H$ extends holomorphically to an open
neighborhood $\Omega' \supseteq \overline{D}$ and the diagonal Keldysh identity holds throughout
$\overline{D} \setminus \Lambda$. -/
theorem keldysh_simple_eigenvalues_closure {n : ℕ} {Ω D : Set ℂ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΩ : IsOpen Ω) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hD_comp : IsCompact (closure D)) (hD_sub : closure D ⊆ Ω)
    (hT : ∀ i j, DifferentiableOn ℂ (fun z ↦ T z i j) Ω)
    (hreg : ∃ ξ₀ ∈ D, (T ξ₀).det ≠ 0) (hfr : ∀ ξ ∈ frontier D, (T ξ).det ≠ 0)
    (hsimple : ∀ lam ∈ {z ∈ D | (T z).det = 0}, analyticOrderAt (fun z ↦ (T z).det) lam = 1) :
    let Λ := {z ∈ D | (T z).det = 0}
    let hΛ : Λ.Finite := finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT hreg
    let m := hΛ.toFinset.card
    (∑ lam ∈ hΛ.toFinset, (analyticOrderAt (fun z ↦ (T z).det) lam).toNat = m) ∧
    ∃ (eig : Fin m → ℂ) (U W : Matrix (Fin n) (Fin m) ℂ) (H : ℂ → Matrix (Fin n) (Fin n) ℂ),
      Function.Injective eig ∧ Set.range eig = Λ ∧
      (∃ Ω', IsOpen Ω' ∧ closure D ⊆ Ω' ∧ ∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) Ω') ∧
      (∀ ξ ∈ closure D \ Λ,
        (T ξ)⁻¹ = U * (ξ • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.diagonal eig)⁻¹ * Wᴴ + H ξ) ∧
      ∀ i : Fin m, let u : Fin n → ℂ := fun r ↦ U r i; let w : Fin n → ℂ := fun r ↦ W r i
        u ≠ 0 ∧ w ≠ 0 ∧ T (eig i) *ᵥ u = 0 ∧ (T (eig i))ᴴ *ᵥ w = 0 ∧
          dotProduct (star w) ((Matrix.of fun r s ↦ deriv (fun z ↦ T z r s) (eig i)) *ᵥ u) = 1 := by
  obtain ⟨hm, eig, U, W, H, hinj, hrng, hH, hdec, hspec⟩ := keldysh_simple_eigenvalues_core hΩ
    hD_conn hD_sub hT hreg (finite_det_eq_zero_of_differentiableOn hΩ hD_conn hD_comp hD_sub hT
      hreg) hsimple
  obtain ⟨hΩ'_open, hcl_sub⟩ := closure_keldysh_open_nhd hΩ hD_open hD_sub hT hfr
  exact ⟨hm, eig, U, W, H, hinj, hrng,
    ⟨_, hΩ'_open, hcl_sub, fun i j z hz ↦ (hH i j z hz).differentiableWithinAt⟩,
    fun ξ hξ ↦ hdec ξ hξ.2, hspec⟩

end GlobalKeldysh

/-! ### Explicit `2 × 2` nontrivial witnesses -/

section Witnesses

/-- Nontrivial $2 \times 2$ simple-eigenvalue witness for Keldysh's theorem: for
$T(\xi) = \xi I_2 - \mathrm{diag}(0, 2)$ on $B(0, 1)$, $\lambda = 0$ is simple and
$T(\xi)^{-1} = e_0 \xi^{-1} e_0^* + \mathrm{diag}(0, (\xi - 2)^{-1})$ with holomorphic remainder
and residue normalization $\langle e_0, T'(0) e_0 \rangle = 1$. -/
theorem keldysh_witness_diag_fin_two :
    let d : Fin 2 → ℂ := fun i ↦ if i.val = 0 then 0 else 2
    let T : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ξ ↦ ξ • 1 - Matrix.diagonal d
    let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0
    let H : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ξ ↦
      Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 1 then (ξ - 2)⁻¹ else 0
    ({z ∈ ball (0 : ℂ) 1 | (T z).det = 0} = {(0 : ℂ)}) ∧
    (analyticOrderAt (fun z ↦ (T z).det) 0 = 1) ∧
    (∀ i j, DifferentiableOn ℂ (fun z ↦ H z i j) (ball (0 : ℂ) 1)) ∧
    (∀ ξ ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, (T ξ)⁻¹ = U * (ξ • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      Matrix.diagonal (fun _ ↦ (0 : ℂ)))⁻¹ * Uᴴ + H ξ) ∧
    let u : Fin 2 → ℂ := fun r ↦ U r 0
    u ≠ 0 ∧ T 0 *ᵥ u = 0 ∧ (T 0)ᴴ *ᵥ u = 0 ∧
      dotProduct (star u) ((Matrix.of fun r s ↦ deriv (fun z ↦ T z r s) 0) *ᵥ u) = 1 := by
  intro d T U H
  have hdet (z : ℂ) : (T z).det = z * (z - 2) := by rw [Matrix.det_fin_two]; simp [T, d]
  have hne2 : ∀ z ∈ ball (0 : ℂ) 1, z - (2 : ℂ) ≠ 0 := fun z hz heq ↦ by
    rw [sub_eq_zero.mp heq, mem_ball, dist_zero_right] at hz; norm_num at hz
  have hderiv : (Matrix.of fun r s : Fin 2 ↦ deriv (fun z ↦ T z r s) 0) = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [T, d, deriv_id'', deriv_const']
  refine ⟨by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hdet, mul_eq_zero, sub_eq_zero,
        mem_ball, dist_zero_right]
      exact ⟨fun ⟨hz, h⟩ ↦ h.resolve_right fun h2 ↦ by rw [h2] at hz; norm_num at hz,
        fun h ↦ ⟨h ▸ by norm_num, Or.inl h⟩⟩,
    by rw [show (fun z : ℂ ↦ (T z).det) = (id : ℂ → ℂ) * (id - fun _ ↦ (2 : ℂ)) from funext hdet,
        analyticOrderAt_mul analyticAt_id (analyticAt_id.sub analyticAt_const), analyticOrderAt_id,
        (analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero.mpr (by norm_num), add_zero],
    fun i j ↦ by
      simp only [H, Matrix.of_apply]; split_ifs
      · exact fun z hz ↦ (((differentiableAt_id (x := z)).sub
          (differentiableAt_const (2 : ℂ))).inv (hne2 z hz)).differentiableWithinAt
      · exact differentiableOn_const 0,
    fun ξ ⟨hξB, hξ0⟩ ↦ by
      rw [show (ξ • (1 : Matrix (Fin 1) (Fin 1) ℂ) - Matrix.diagonal (fun _ ↦ (0 : ℂ)))⁻¹ =
          Matrix.of fun _ _ ↦ ξ⁻¹ from Matrix.inv_eq_right_inv <| by
            ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hξ0]]
      apply Matrix.inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, d, U, H, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hξ0,
          mul_inv_cancel₀ (hne2 ξ hξB)],
    fun h0 ↦ by simpa [U] using congrFun h0 0,
    by ext i; fin_cases i <;> simp [T, d, U, Matrix.mulVec, dotProduct],
    by ext i; fin_cases i <;> simp [T, d, U, Matrix.mulVec, dotProduct],
    by rw [hderiv]; simp [U, Matrix.mulVec, dotProduct]⟩

/-- Nontrivial $2 \times 2$ higher-multiplicity witness for Keldysh's theorem: for
$T(\xi) = \xi I_2 - J_2(0)$ on $B(0, 1)$, $\lambda = 0$ has algebraic multiplicity $2$ and strictly
smaller geometric multiplicity $\dim_{\mathbb{C}} \ker T(0) = 1$, canonical right chain
$(e_0, e_1)$ and left chain $(e_1, e_0)$, and $T(\xi)^{-1} = I_2 (\xi I_2 - J_2(0))^{-1} I_2^* + 0$
with $(0, 1)$-entry $\xi^{-2}$. -/
theorem keldysh_witness_jordanBlock_fin_two :
    let T : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun ξ ↦ ξ • 1 - jordanBlock (0 : ℂ) 2
    ({z ∈ ball (0 : ℂ) 1 | (T z).det = 0} = {(0 : ℂ)}) ∧
    (analyticOrderAt (fun z ↦ (T z).det) 0 = 2) ∧
    (Module.finrank ℂ (LinearMap.ker (T 0).mulVecLin) = 1) ∧
    (T 0 *ᵥ ![1, 0] = 0 ∧ T 0 *ᵥ ![0, 1] + entrywiseIteratedDeriv 1 T 0 *ᵥ ![1, 0] = 0) ∧
    ((T 0)ᴴ *ᵥ ![0, 1] = 0 ∧ (T 0)ᴴ *ᵥ ![1, 0] + (entrywiseIteratedDeriv 1 T 0)ᴴ *ᵥ ![0, 1] = 0) ∧
    (∀ ξ ∈ frontier (ball (0 : ℂ) 1), (T ξ).det ≠ 0) ∧
    ∀ ξ ∈ closure (ball (0 : ℂ) 1) \ {(0 : ℂ)},
      (T ξ)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℂ) * (ξ • 1 - jordanBlock (0 : ℂ) 2)⁻¹ *
        (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ + 0 ∧ (T ξ)⁻¹ 0 1 = (ξ ^ 2)⁻¹ := by
  intro T
  have hdet (z : ℂ) : (T z).det = z ^ 2 := by rw [Matrix.det_fin_two]; simp [T, sq]
  have hderiv : entrywiseIteratedDeriv 1 T 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, deriv_id'', deriv_const']
  have hker : LinearMap.ker (T 0).mulVecLin = Submodule.span ℂ {(![1, 0] : Fin 2 → ℂ)} := by
    refine le_antisymm (fun v hv ↦ ?_) ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hv1 : v 1 = 0 := by simpa [T, Matrix.mulVec, dotProduct] using congrFun hv 0
      rw [show v = v 0 • (![1, 0] : Fin 2 → ℂ) by ext i; fin_cases i <;> simp [hv1]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hdet, sq_eq_zero_iff,
      mem_ball, dist_zero_right]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ by norm_num, h⟩⟩,
    by rw [show (fun z : ℂ ↦ (T z).det) = (id : ℂ → ℂ) ^ 2 from funext hdet,
      analyticOrderAt_pow analyticAt_id, analyticOrderAt_id]; simp,
    by rw [hker, finrank_span_singleton (fun h ↦ by simpa using congrFun h 0)],
    ⟨by ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      by rw [hderiv]; ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
    ⟨by ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      by rw [hderiv]; ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
    fun ξ hξ ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere, dist_zero_right] at hξ
      rw [hdet ξ]; exact pow_ne_zero 2 (fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ),
    fun ξ ⟨_, hξ0⟩ ↦ ⟨by simp [T], by
      change (ξ • 1 - jordanBlock (0 : ℂ) 2)⁻¹ 0 1 = (ξ ^ 2)⁻¹
      rw [inv_sub_jordanBlock hξ0]; simp [jordanBlockResolvent_apply]⟩⟩

end Witnesses

end Matrix
