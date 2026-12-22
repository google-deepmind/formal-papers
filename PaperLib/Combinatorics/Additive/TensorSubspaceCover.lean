module

public import PaperLib.Combinatorics.Additive.TensorAnalyticRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Large-Field Analytic-to-Partition Rank Bound via Affine Subspace Covering

Over a sufficiently large finite field `E`, every order-`d` tensor `T` of small Gowers–Wolf
analytic rank has polynomial partition rank. This module proves the Cohen–Moshkovitz /
Moshkovitz–Zhu large-field bound completely under standard Lean axioms, combining:

1. A second-moment (Chebyshev) affine covering density bound
   `TensorRank.exists_affine_cover_density` for subsets of finite vector spaces over `E`.
2. A polynomial matrix minor, Schwartz–Zippel vanishing, Laplace expansion, and multilinear
   coefficient extraction argument yielding
   `TensorRank.partitionRank_le_of_largeField_analyticRank`.

## Main declarations

* `TensorRank.exists_affine_cover_density`
* `TensorRank.partitionRank_le_of_largeField_analyticRank`

## References

* W. T. Gowers, Thomas Karam, *Equidistribution of high-rank polynomials with variables
  restricted to subsets of $\mathbb{F}_p$*, arXiv:2209.04932 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix

universe u v

namespace TensorRank

/-! ### Second-moment affine covering density bound -/

private def affinePairEquiv {E : Type u} [Field E] {V : Type v} [AddCommGroup V] [Module E V]
    {c₁ c₂ : E} (hc : c₁ ≠ c₂) (C₁ C₂ : V) : (V × V) ≃ (V × V) where
  toFun p := (p.1 + c₁ • p.2 + C₁, p.1 + c₂ • p.2 + C₂)
  invFun q :=
    let v := (c₁ - c₂)⁻¹ • ((q.1 - C₁) - (q.2 - C₂))
    ((q.1 - C₁) - c₁ • v, v)
  left_inv p := by
    have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
    have hv : (c₁ - c₂)⁻¹ • ((p.1 + c₁ • p.2 + C₁ - C₁) - (p.1 + c₂ • p.2 + C₂ - C₂)) = p.2 := by
      rw [add_sub_cancel_right, add_sub_cancel_right,
        show (p.1 + c₁ • p.2) - (p.1 + c₂ • p.2) = (c₁ - c₂) • p.2 by rw [sub_smul]; abel,
        inv_smul_smul₀ hsub]
    refine Prod.ext ?_ hv
    dsimp only
    rw [hv, add_sub_cancel_right, add_sub_cancel_right]
  right_inv q := by
    have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
    set v := (c₁ - c₂)⁻¹ • ((q.1 - C₁) - (q.2 - C₂))
    have hdiff : (c₁ - c₂) • v = (q.1 - C₁) - (q.2 - C₂) := smul_inv_smul₀ hsub _
    refine Prod.ext (by change (q.1 - C₁) - c₁ • v + c₁ • v + C₁ = q.1; abel) ?_
    change (q.1 - C₁) - c₁ • v + c₂ • v + C₂ = q.2
    have h2 : c₁ • v - c₂ • v = (q.1 - C₁) - (q.2 - C₂) := by rw [← sub_smul]; exact hdiff
    have h3 : (q.1 - C₁) - c₁ • v + c₂ • v = q.2 - C₂ := by
      have := congrArg (fun x ↦ (q.1 - C₁) - x) h2
      rw [show (q.1 - C₁) - (c₁ • v - c₂ • v) = (q.1 - C₁) - c₁ • v + c₂ • v by abel,
        show (q.1 - C₁) - ((q.1 - C₁) - (q.2 - C₂)) = q.2 - C₂ by abel] at this
      exact this
    rw [h3, sub_add_cancel]

private lemma sum_indicator_pair_eq_of_ne {E : Type u} [Field E]
    {V : Type v} [AddCommGroup V] [Module E V] [Fintype V] [DecidableEq V]
    (Z : Finset V) {t : ℕ} {y y' : Fin t → E} (hne : y ≠ y') :
    (Fintype.card V : ℝ) *
      ∑ p : V × (Fin t → V),
        (if p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z ∧ p.1 + ∑ j : Fin t, y' j • p.2 j ∈ Z
          then (1 : ℝ) else 0) =
      (Fintype.card (Fin t → V) : ℝ) * (Z.card : ℝ) ^ 2 := by
  have hex : ∃ j₀ : Fin t, y j₀ ≠ y' j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let eSplit := Equiv.piSplitAt j₀ (fun _ : Fin t ↦ V)
  let eAll : (V × (Fin t → V)) ≃ ((V × V) × ((j : {j : Fin t // j ≠ j₀}) → V)) :=
    { toFun := fun p ↦ ((p.1, (eSplit p.2).1), (eSplit p.2).2)
      invFun := fun q ↦ (q.1.1, eSplit.symm (q.1.2, q.2))
      left_inv := fun p ↦ Prod.ext rfl (eSplit.symm_apply_apply p.2)
      right_inv := fun ⟨⟨_, v⟩, wRest⟩ ↦ by simp only [eSplit.apply_symm_apply (v, wRest)] }
  have hsum_eq :
      ∑ p : V × (Fin t → V),
        (if p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z ∧ p.1 + ∑ j : Fin t, y' j • p.2 j ∈ Z
          then (1 : ℝ) else 0) =
      ∑ wRest : (j : {j : Fin t // j ≠ j₀}) → V, ∑ av : V × V,
        (if (av.1 + y j₀ • av.2 +
              ∑ j ∈ Finset.univ.erase j₀, y j • eSplit.symm (av.2, wRest) j) ∈ Z ∧
            (av.1 + y' j₀ • av.2 +
              ∑ j ∈ Finset.univ.erase j₀, y' j • eSplit.symm (av.2, wRest) j) ∈ Z
          then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun wRest _ ↦ Finset.sum_congr rfl fun av _ ↦ ?_
    have h1 (z : Fin t → E) :
        av.1 + ∑ j : Fin t, z j • eSplit.symm (av.2, wRest) j =
          av.1 + z j₀ • av.2 + ∑ j ∈ Finset.univ.erase j₀, z j • eSplit.symm (av.2, wRest) j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        show eSplit.symm (av.2, wRest) j₀ = av.2 by simp [eSplit], add_assoc]
    simp only [eAll, Equiv.coe_fn_symm_mk, h1]
  have hinner (wRest : (j : {j : Fin t // j ≠ j₀}) → V) :
      ∑ av : V × V,
        (if (av.1 + y j₀ • av.2 +
              ∑ j ∈ Finset.univ.erase j₀, y j • eSplit.symm (av.2, wRest) j) ∈ Z ∧
            (av.1 + y' j₀ • av.2 +
              ∑ j ∈ Finset.univ.erase j₀, y' j • eSplit.symm (av.2, wRest) j) ∈ Z
          then (1 : ℝ) else 0) = (Z.card : ℝ) ^ 2 := by
    let C₁ : V := ∑ j ∈ Finset.univ.erase j₀, y j • eSplit.symm (0, wRest) j
    let C₂ : V := ∑ j ∈ Finset.univ.erase j₀, y' j • eSplit.symm (0, wRest) j
    have hC (z : Fin t → E) (v : V) :
        ∑ j ∈ Finset.univ.erase j₀, z j • eSplit.symm (v, wRest) j =
          ∑ j ∈ Finset.univ.erase j₀, z j • eSplit.symm (0, wRest) j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne' : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [eSplit, hne']
    simp_rw [hC y, hC y']
    let ePair := affinePairEquiv hj₀ C₁ C₂
    have hre := Equiv.sum_comp ePair (fun q : V × V ↦ if q.1 ∈ Z ∧ q.2 ∈ Z then (1 : ℝ) else 0)
    change ∑ av : V × V, (if (ePair av).1 ∈ Z ∧ (ePair av).2 ∈ Z then (1 : ℝ) else 0) = _
    rw [hre, Fintype.sum_prod_type]
    have hprod :
        ∑ u₁ : V, ∑ u₂ : V, (if u₁ ∈ Z ∧ u₂ ∈ Z then (1 : ℝ) else 0) =
          (∑ u₁ : V, if u₁ ∈ Z then (1 : ℝ) else 0) *
            (∑ u₂ : V, if u₂ ∈ Z then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      by_cases h1 : u₁ ∈ Z <;> by_cases h2 : u₂ ∈ Z <;> simp [h1, h2]
    rw [hprod, show ∑ u : V, (if u ∈ Z then (1 : ℝ) else 0) = (Z.card : ℝ) by simp, sq]
  rw [hsum_eq]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardR : (Fintype.card V : ℝ) *
      (Fintype.card ((j : {j : Fin t // j ≠ j₀}) → V) : ℝ) =
      (Fintype.card (Fin t → V) : ℝ) := by
    exact_mod_cast (by rw [← Fintype.card_prod]; exact Fintype.card_congr eSplit.symm :
      Fintype.card V * Fintype.card ((j : {j : Fin t // j ≠ j₀}) → V) =
        Fintype.card (Fin t → V))
  rw [← mul_assoc, hcardR]

/-- **Second-moment affine covering density bound**: for any nonempty subset `Z` of a finite
`E`-vector space `V` and any `t : ℕ`, there exist `w : Fin t → V` whose affine translates
`a + span(w)` hit `Z` for at least a `1 - |V| / (|E|^t * |Z|)` fraction of `a ∈ V`. -/
theorem exists_affine_cover_density {E : Type u} [Field E] [Fintype E]
    {V : Type v} [AddCommGroup V] [Module E V] [Fintype V] [DecidableEq V]
    (Z : Finset V) (hZ : Z.Nonempty) (t : ℕ) :
    ∃ w : Fin t → V,
      1 - (Fintype.card V : ℝ) / ((Fintype.card E : ℝ) ^ t * (Z.card : ℝ)) ≤
        ((Finset.univ.filter fun a : V ↦
            ∃ y : Fin t → E, a + ∑ j : Fin t, y j • w j ∈ Z).card : ℝ) /
          (Fintype.card V : ℝ) := by
  classical
  let N : V → (Fin t → V) → ℕ :=
    fun a w ↦ (Finset.univ.filter fun y : Fin t → E ↦ a + ∑ j : Fin t, y j • w j ∈ Z).card
  set n : ℝ := (Fintype.card V : ℝ)
  set z : ℝ := (Z.card : ℝ)
  set q : ℝ := (Fintype.card E : ℝ) ^ t
  set Q : ℝ := (Fintype.card (Fin t → V) : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hz_pos : 0 < z := Nat.cast_pos.mpr hZ.card_pos
  have hq_pos : 0 < q := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) t
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have hcardE : (Fintype.card (Fin t → E) : ℝ) = q := by simp [q]
  have hN_sum (a : V) (w : Fin t → V) :
      (N a w : ℝ) = ∑ y : Fin t → E, if a + ∑ j : Fin t, y j • w j ∈ Z then (1 : ℝ) else 0 := by
    simp [N]
  have hsingle (y : Fin t → E) :
      ∑ p : V × (Fin t → V),
        (if p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z then (1 : ℝ) else 0) = Q * z := by
    rw [Fintype.sum_prod_type_right]
    have hinner (w : Fin t → V) :
        ∑ a : V, (if a + ∑ j : Fin t, y j • w j ∈ Z then (1 : ℝ) else 0) = z := by
      let eAdd : V ≃ V := Equiv.addRight (∑ j : Fin t, y j • w j)
      have hre := Equiv.sum_comp eAdd (fun a : V ↦ if a ∈ Z then (1 : ℝ) else 0)
      change ∑ a : V, (if eAdd a ∈ Z then (1 : ℝ) else 0) = z
      rw [hre]; simp [z]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfirst : ∑ p : V × (Fin t → V), (N p.1 p.2 : ℝ) = q * Q * z := by
    simp_rw [hN_sum]; rw [Finset.sum_comm]; simp_rw [hsingle]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE, mul_assoc]
  have hsecond :
      ∑ p : V × (Fin t → V), (N p.1 p.2 : ℝ) ^ 2 =
        q * Q * z + q * (q - 1) * (Q * z ^ 2 / n) := by
    have hsq (p : V × (Fin t → V)) :
        (N p.1 p.2 : ℝ) ^ 2 =
          ∑ y : Fin t → E, ∑ y' : Fin t → E,
            (if p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z ∧
                p.1 + ∑ j : Fin t, y' j • p.2 j ∈ Z then (1 : ℝ) else 0) := by
      rw [hN_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      by_cases h1 : p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z <;>
        by_cases h2 : p.1 + ∑ j : Fin t, y' j • p.2 j ∈ Z <;> simp [h1, h2]
    simp_rw [hsq]; rw [Finset.sum_comm]
    have hinner (y : Fin t → E) :
        ∑ p : V × (Fin t → V), ∑ y' : Fin t → E,
          (if p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z ∧
              p.1 + ∑ j : Fin t, y' j • p.2 j ∈ Z then (1 : ℝ) else 0) =
        Q * z + (q - 1) * (Q * z ^ 2 / n) := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have hdiag :
          ∑ p : V × (Fin t → V),
            (if p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z ∧
                p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z then (1 : ℝ) else 0) = Q * z := by
        simpa only [and_self] using hsingle y
      have hterm (y' : Fin t → E) (hy' : y' ∈ Finset.univ.erase y) :
          ∑ p : V × (Fin t → V),
            (if p.1 + ∑ j : Fin t, y j • p.2 j ∈ Z ∧
                p.1 + ∑ j : Fin t, y' j • p.2 j ∈ Z then (1 : ℝ) else 0) =
          Q * z ^ 2 / n := by
        have hmul := sum_indicator_pair_eq_of_ne Z (Finset.ne_of_mem_erase hy').symm
        exact eq_div_of_mul_eq hn_pos.ne' (by simpa [n, Q, z, mul_comm] using hmul)
      rw [hdiag, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_one, hcardE]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE]
    ring
  set μ : ℝ := q * z / n
  have hvar : ∑ p : V × (Fin t → V), ((N p.1 p.2 : ℝ) - μ) ^ 2 ≤ q * Q * z := by
    have hexpand :
        ∑ p : V × (Fin t → V), ((N p.1 p.2 : ℝ) - μ) ^ 2 =
          (∑ p : V × (Fin t → V), (N p.1 p.2 : ℝ) ^ 2) -
            2 * μ * (∑ p : V × (Fin t → V), (N p.1 p.2 : ℝ)) + (n * Q) * μ ^ 2 := by
      have hsub (p : V × (Fin t → V)) :
          ((N p.1 p.2 : ℝ) - μ) ^ 2 = (N p.1 p.2 : ℝ) ^ 2 - 2 * μ * (N p.1 p.2 : ℝ) + μ ^ 2 := by
        ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      rfl
    rw [hexpand, hfirst, hsecond]
    have hcalc :
        q * Q * z + q * (q - 1) * (Q * z ^ 2 / n) - 2 * μ * (q * Q * z) + n * Q * μ ^ 2 =
          q * Q * z - q * Q * z ^ 2 / n := by
      simp only [μ]; field_simp [hn_pos.ne']; ring
    rw [hcalc]
    have hnonneg : 0 ≤ q * Q * z ^ 2 / n := by positivity
    linarith
  have hzero_sum :
      ∑ w : Fin t → V,
        μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) ≤ q * Q * z := by
    have hle :
        ∑ p : V × (Fin t → V), (if N p.1 p.2 = 0 then μ ^ 2 else (0 : ℝ)) ≤
          ∑ p : V × (Fin t → V), ((N p.1 p.2 : ℝ) - μ) ^ 2 :=
      Finset.sum_le_sum fun p _ ↦ by
        split_ifs with h0
        · rw [h0, Nat.cast_zero, zero_sub, neg_sq]
        · exact sq_nonneg _
    refine le_trans ?_ (hle.trans hvar)
    rw [Fintype.sum_prod_type_right]
    refine le_of_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨w, _, hw_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin t → V))
      (fun w ↦ μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ))
      ⟨0, Finset.mem_univ _⟩
  have hw_mul :
      Q * (μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ)) ≤ q * Q * z :=
    calc Q * (μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ))
        = ∑ _w' : Fin t → V,
            μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ w' : Fin t → V,
            μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w' = 0).card : ℝ) :=
          Finset.sum_le_sum fun w' _ ↦ hw_min w' (Finset.mem_univ w')
      _ ≤ q * Q * z := hzero_sum
  have hw_bound : μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) ≤ q * z :=
    le_of_mul_le_mul_left (by linarith) hQ_pos
  refine ⟨w, ?_⟩
  have hcomp :
      (Finset.univ.filter fun a : V ↦ ∃ y : Fin t → E, a + ∑ j : Fin t, y j • w j ∈ Z).card +
        (Finset.univ.filter fun a : V ↦ N a w = 0).card = Fintype.card V := by
    have hfeq :
        (Finset.univ.filter fun a : V ↦ ∃ y : Fin t → E, a + ∑ j : Fin t, y j • w j ∈ Z) =
          Finset.univ.filter fun a : V ↦ ¬ (N a w = 0) :=
      Finset.filter_congr fun a _ ↦ by
        simp only [N, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          true_implies, not_forall, not_not]
    rw [hfeq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hcompR :
      ((Finset.univ.filter fun a : V ↦
          ∃ y : Fin t → E, a + ∑ j : Fin t, y j • w j ∈ Z).card : ℝ) =
        n - ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hcomp
    push_cast at h
    linarith
  have hzero_div :
      ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) / n ≤ n / (q * z) := by
    have hqz : 0 < q * z := mul_pos hq_pos hz_pos
    rw [div_le_div_iff₀ hn_pos hqz]
    rw [show μ ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) =
        (q * z) ^ 2 / n ^ 2 * ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) by
      simp only [μ, div_pow]] at hw_bound
    have hmul := mul_le_mul_of_nonneg_left hw_bound (show 0 ≤ n ^ 2 by positivity)
    rw [show n ^ 2 * ((q * z) ^ 2 / n ^ 2 *
          ((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ)) =
        (q * z) * (((Finset.univ.filter fun a : V ↦ N a w = 0).card : ℝ) * (q * z)) by
      field_simp [hn_pos.ne'], show n ^ 2 * (q * z) = (q * z) * (n * n) by ring] at hmul
    exact le_of_mul_le_mul_left hmul hqz
  rw [hcompR, sub_div, div_self hn_pos.ne']
  linarith

/-! ### Private polynomial, Schwartz–Zippel, and multilinear-coefficient helpers -/

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_finset_prod_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_zsmul_le {σ R : Type*} [CommRing R] (z : ℤ) (p : MvPolynomial σ R) :
    (z • p).totalDegree ≤ p.totalDegree := by
  rw [zsmul_eq_mul, show (z : MvPolynomial σ R) = MvPolynomial.C (z : R) from
    (map_intCast (MvPolynomial.C (σ := σ) (R := R)) z).symm]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

private lemma mvPolynomial_eq_zero_of_vanishes_on_large_set
    {E : Type u} [Field E] [Fintype E] {σ : Type v} [Fintype σ] [DecidableEq σ]
    {p : MvPolynomial σ E} {G : Finset (σ → E)}
    (hvan : ∀ x ∈ G, MvPolynomial.eval x p = 0)
    (hdeg : (p.totalDegree : ℝ) / (Fintype.card E : ℝ) <
      (G.card : ℝ) / (Fintype.card (σ → E) : ℝ)) :
    p = 0 := by
  classical
  by_contra hp
  set n : ℕ := Fintype.card σ
  let eσ : σ ≃ Fin n := Fintype.equivFin σ
  let q : MvPolynomial (Fin n) E := MvPolynomial.rename eσ p
  have hq : q ≠ 0 := fun h0 ↦ hp <| by
    simpa [q, MvPolynomial.rename_rename] using congrArg (MvPolynomial.rename eσ.symm) h0
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hq (Finset.univ : Finset E)
  have hdeg_q : q.totalDegree ≤ p.totalDegree := MvPolynomial.totalDegree_rename_le eσ p
  let Zq : Finset (Fin n → E) :=
    (Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset E)).filter fun f ↦
      MvPolynomial.eval f q = 0
  have hcard_le : G.card ≤ Zq.card := by
    refine Finset.card_le_card_of_injOn (fun x : σ → E ↦ fun i : Fin n ↦ x (eσ.symm i))
      (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, ?_⟩))
      (fun x₁ _ x₂ _ h ↦ funext fun s ↦ by simpa using congrFun h (eσ s))
    change MvPolynomial.eval (fun i ↦ x (eσ.symm i)) (MvPolynomial.rename eσ p) = 0
    rw [MvPolynomial.eval_rename, show (fun i ↦ x (eσ.symm i)) ∘ eσ = x from
      funext fun s ↦ by simp]
    exact hvan x hx
  have hqR :
      (Zq.card : ℝ) / ((Fintype.card E : ℝ) ^ n) ≤ (q.totalDegree : ℝ) / (Fintype.card E : ℝ) := by
    have hSZR : (((Zq.card : ℚ≥0) / ((Finset.univ : Finset E).card ^ n : ℚ≥0) : ℚ≥0) : ℝ) ≤
        (((q.totalDegree : ℚ≥0) / ((Finset.univ : Finset E).card : ℚ≥0) : ℚ≥0) : ℝ) := by
      exact_mod_cast hSZ
    simpa [Finset.card_univ] using hSZR
  have hE_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (G.card : ℝ) / (Fintype.card (σ → E) : ℝ) ≤
      (Zq.card : ℝ) / ((Fintype.card E : ℝ) ^ n) := by
    rw [show (Fintype.card (σ → E) : ℝ) = (Fintype.card E : ℝ) ^ n by simp [n]]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have h2 : (q.totalDegree : ℝ) / (Fintype.card E : ℝ) ≤
      (p.totalDegree : ℝ) / (Fintype.card E : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdeg_q) hE_pos.le
  linarith

private noncomputable def indVec {d' : ℕ} (S : Finset (Fin d')) : Fin d' →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma indVec_apply {d' : ℕ} (S : Finset (Fin d')) (i : Fin d') :
    indVec S i = if i ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [indVec]
  | insert a s ha ih =>
    rw [indVec, Finset.sum_insert ha, add_apply, Finsupp.single_apply, ← indVec, ih]
    by_cases h : a = i
    · subst h; simp [ha]
    · by_cases hs : i ∈ s <;> simp [hs, Ne.symm h]

private lemma indVec_empty {d' : ℕ} : indVec (∅ : Finset (Fin d')) = 0 := by simp [indVec]

private lemma indVec_injective {d' : ℕ} : Function.Injective (indVec (d' := d')) := by
  intro S₁ S₂ h
  ext i
  have hi := congrArg (fun f : Fin d' →₀ ℕ ↦ f i) h
  simp only [indVec_apply] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [h1, h2] at hi ⊢

private lemma indVec_compl_add {d' : ℕ} (I : Finset (Fin d')) :
    indVec Iᶜ + indVec I = indVec (Finset.univ : Finset (Fin d')) := by
  ext i
  simp only [add_apply, indVec_apply, Finset.mem_compl, Finset.mem_univ, ite_true]
  by_cases hi : i ∈ I <;> simp [hi]

private lemma coeff_indVec_univ_mul {d' : ℕ} {E : Type u} [CommSemiring E]
    (f g : MvPolynomial (Fin d') E) :
    (f * g).coeff (indVec Finset.univ) =
      ∑ I : Finset (Fin d'), f.coeff (indVec Iᶜ) * g.coeff (indVec I) := by
  classical
  rw [MvPolynomial.coeff_mul]
  symm
  refine Finset.sum_bij (fun I _ ↦ (indVec Iᶜ, indVec I))
    (fun I _ ↦ Finset.mem_antidiagonal.mpr (indVec_compl_add I))
    (fun _ _ _ _ h ↦ indVec_injective (congrArg Prod.snd h)) ?_ (fun _ _ ↦ rfl)
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  refine ⟨Finset.univ.filter fun i ↦ p.2 i = 1, Finset.mem_univ _,
    Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_)⟩
  · have hsum : p.1 i + p.2 i = 1 := by
      simpa [add_apply, indVec_apply] using congrArg (fun f : Fin d' →₀ ℕ ↦ f i) hp
    simp only [indVec_apply, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h2 : p.2 i = 1 <;> simp [h2] <;> omega
  · have hsum : p.1 i + p.2 i = 1 := by
      simpa [add_apply, indVec_apply] using congrArg (fun f : Fin d' →₀ ℕ ↦ f i) hp
    simp only [indVec_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h2 : p.2 i = 1
    · simp [h2]
    · simp [h2]; omega

private lemma coeff_indVec_restrict {d' : ℕ} {E : Type u} [CommSemiring E]
    (S : Finset (Fin d')) (q : MvPolynomial (Fin d') E) :
    (MvPolynomial.aeval (fun i : Fin d' ↦
        if i ∈ S then (MvPolynomial.X i : MvPolynomial (Fin d') E) else 0) q).coeff (indVec S) =
      q.coeff (indVec S) := by
  classical
  let ρ : MvPolynomial (Fin d') E →ₐ[E] MvPolynomial (Fin d') E :=
    MvPolynomial.aeval (fun i : Fin d' ↦ if i ∈ S then MvPolynomial.X i else 0)
  change (ρ q).coeff (indVec S) = q.coeff (indVec S)
  rw [MvPolynomial.as_sum q, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  change (MvPolynomial.C (q.coeff m) *
      m.prod fun i k ↦
        (if i ∈ S then (MvPolynomial.X i : MvPolynomial (Fin d') E) else 0) ^ k).coeff
      (indVec S) = (MvPolynomial.monomial m (q.coeff m)).coeff (indVec S)
  by_cases hsub : ∀ i ∈ m.support, i ∈ S
  · have hprod :
        (m.prod fun i k ↦
          (if i ∈ S then (MvPolynomial.X i : MvPolynomial (Fin d') E) else 0) ^ k) =
        m.prod fun i k ↦ (MvPolynomial.X i : MvPolynomial (Fin d') E) ^ k :=
      Finset.prod_congr rfl fun i hi ↦ by
        dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hsub i hi) h]
    rw [hprod, ← MvPolynomial.monomial_eq]
  · push Not at hsub
    obtain ⟨i₀, hi₀_supp, hi₀_not⟩ := hsub
    have hm_pos : m i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_supp
    have hprod_zero :
        (m.prod fun i k ↦
          (if i ∈ S then (MvPolynomial.X i : MvPolynomial (Fin d') E) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero hi₀_supp (by
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi₀_not, zero_pow hm_pos])
    have hne : m ≠ indVec S := fun heq ↦ hm_pos <| by
      have := congrArg (fun f : Fin d' →₀ ℕ ↦ f i₀) heq
      rwa [indVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀_not] at this
    rw [hprod_zero, mul_zero, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    rfl

private lemma coeff_indVec_univ_prod_affine {d' : ℕ} {E : Type u} [CommSemiring E]
    (c a : Fin d' → E) :
    (∏ i : Fin d', (MvPolynomial.C (c i) + MvPolynomial.C (a i) * MvPolynomial.X i)).coeff
        (indVec Finset.univ) =
      ∏ i : Fin d', a i := by
  classical
  rw [Fintype.prod_add, MvPolynomial.coeff_sum]
  have hterm (S : Finset (Fin d')) :
      (∏ i ∈ S, MvPolynomial.C (c i)) *
        (∏ i ∈ Sᶜ, (MvPolynomial.C (a i) * (MvPolynomial.X i : MvPolynomial (Fin d') E))) =
      MvPolynomial.monomial (indVec Sᶜ) ((∏ i ∈ S, c i) * (∏ i ∈ Sᶜ, a i)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]
    have hX : ∏ i ∈ Sᶜ, (MvPolynomial.X i : MvPolynomial (Fin d') E) =
        MvPolynomial.monomial (indVec Sᶜ) 1 := by
      simp only [indVec, MvPolynomial.monomial_sum_one]; rfl
    rw [hX, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hterm, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (∅ : Finset (Fin d'))]
  · simp
  · intro S _ hSne
    refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hSne
    have hcompl : Sᶜ = Finset.univ := indVec_injective heq.symm
    rw [← compl_compl S, hcompl, Finset.compl_univ]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Private linear-algebra and tensor-polynomial helpers -/

private lemma exists_nonsingular_submatrix_of_linearIndependent
    {E : Type u} [Field E] {α : Type v} [Finite α]
    {k : ℕ} (v : Fin k → α → E) (hli : LinearIndependent E v) :
    ∃ row : Fin k → α, (Matrix.of fun l m ↦ v m (row l)).det ≠ 0 := by
  obtain ⟨e, hdet⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero (A := Matrix.of v).mp hli
  refine ⟨e, ?_⟩
  rw [show (Matrix.of fun l m ↦ v m (e l)) = ((Matrix.of v).submatrix id e)ᵀ from rfl,
    Matrix.det_transpose]
  exact hdet

private abbrev vIdx (d' t : ℕ) :=
  { α : Fin d' → Option (Fin t) // ∃ i : Fin d', (α i).isSome }

private lemma card_vIdx (d' t : ℕ) : Fintype.card (vIdx d' t) = (t + 1) ^ d' - 1 := by
  classical
  let α₀ : Fin d' → Option (Fin t) := fun _ ↦ none
  have hiff (α : Fin d' → Option (Fin t)) : (∃ i, (α i).isSome) ↔ α ≠ α₀ := by
    refine ⟨fun ⟨i, hi⟩ heq ↦ by rw [heq] at hi; simp [α₀] at hi, fun hne' ↦ ?_⟩
    by_contra hall; push Not at hall; apply hne'; funext i
    cases hα : α i with
    | none => rfl
    | some c => have := hall i; rw [hα] at this; simp at this
  rw [Fintype.card_subtype,
    show (Finset.univ.filter fun α : Fin d' → Option (Fin t) ↦ ∃ i, (α i).isSome) =
      Finset.univ.erase α₀ by ext α; simp [hiff],
    Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_univ, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

private def ptEquiv {d' : ℕ} {E : Type u} {X : Fin (d' + 1) → Type v} :
    (∀ i : Fin d', X i.succ → E) ≃ ((Σ i : Fin d', X i.succ) → E) where
  toFun x p := x p.1 p.2
  invFun f i b := f ⟨i, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def tensorMPoly {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E) (a₀ : X 0) :
    MvPolynomial (Σ i : Fin d', X i.succ) E :=
  ∑ b : (∀ i : Fin d', X i.succ),
    MvPolynomial.C (T (Fin.cons a₀ b)) * ∏ i : Fin d', MvPolynomial.X ⟨i, b i⟩

private noncomputable def tensorVPoly {d' t : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (α : vIdx d' t) (a₀ : X 0) :
    MvPolynomial (Σ i : Fin d', X i.succ) E :=
  ∑ b : (∀ i : Fin d', X i.succ),
    MvPolynomial.C (T (Fin.cons a₀ b)) *
      ∏ i : Fin d',
        match α.val i with
        | some c => MvPolynomial.C (w c i (b i))
        | none => MvPolynomial.X ⟨i, b i⟩

private lemma eval_tensorMPoly {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (x : ∀ i : Fin d', X i.succ → E) (a₀ : X 0) :
    MvPolynomial.eval (ptEquiv x) (tensorMPoly T a₀) =
      toMultilinearMap T (Fin.cons (α := fun i ↦ X i → E) (Pi.single a₀ 1) x) := by
  rw [toMultilinearMap_apply]
  simp only [tensorMPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    ptEquiv, Equiv.coe_fn_mk]
  let eCons : (X 0 × ∀ i : Fin d', X i.succ) ≃ (∀ i : Fin (d' + 1), X i) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type, Finset.sum_eq_single a₀]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    change T (Fin.cons a₀ b) * ∏ i : Fin d', x i (b i) =
      T (Fin.cons a₀ b) * ∏ i : Fin (d' + 1),
        Fin.cons (α := fun i ↦ X i → E) (Pi.single a₀ 1) x i (Fin.cons a₀ b i)
    rw [Fin.prod_univ_succ]; simp
  · intro a₁ _ hne1
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    change T (Fin.cons a₁ b) * ∏ i : Fin (d' + 1),
        Fin.cons (α := fun i ↦ X i → E) (Pi.single a₀ 1) x i (Fin.cons a₁ b i) = 0
    rw [Fin.prod_univ_succ]; simp [hne1]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma forall_eval_tensorMPoly_eq_zero_iff {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E) (x : ∀ i : Fin d', X i.succ → E) :
    (∀ u : X 0 → E, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → E) u x) = 0) ↔
      ∀ a₀ : X 0, MvPolynomial.eval (ptEquiv x) (tensorMPoly T a₀) = 0 := by
  classical
  simp_rw [eval_tensorMPoly]
  refine ⟨fun h a₀ ↦ h (Pi.single a₀ 1), fun h u ↦ ?_⟩
  have hu : u = ∑ a₀ : X 0, u a₀ • Pi.single a₀ (1 : E) := funext fun a ↦ by simp [Pi.single_apply]
  have hc (v : X 0 → E) :
      Fin.cons (α := fun i ↦ X i → E) v x =
        Function.update (Fin.cons (α := fun i ↦ X i → E) 0 x) 0 v :=
    funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
  let ℓ : (X 0 → E) →ₗ[E] E :=
    { toFun := fun v ↦ toMultilinearMap T (Fin.cons (α := fun i ↦ X i → E) v x)
      map_add' := fun v₁ v₂ ↦ by rw [hc v₁, hc v₂, hc (v₁ + v₂), MultilinearMap.map_update_add]
      map_smul' := fun c v ↦ by
        rw [hc v, hc (c • v), MultilinearMap.map_update_smul, RingHom.id_apply] }
  change ℓ u = 0
  rw [hu, map_sum]
  refine Finset.sum_eq_zero fun a₀ _ ↦ ?_
  rw [map_smul]
  change u a₀ • toMultilinearMap T (Fin.cons (α := fun i ↦ X i → E) (Pi.single a₀ 1) x) = 0
  rw [h a₀, smul_zero]

private lemma totalDegree_tensorMPoly_le {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E) (a₀ : X 0) :
    (tensorMPoly T a₀).totalDegree ≤ d' := by
  refine totalDegree_finset_sum_le _ _ _ fun b _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans (le_of_eq ?_)
  calc ∑ i : Fin d', (MvPolynomial.X ⟨i, b i⟩ : MvPolynomial (Σ i : Fin d', X i.succ) E).totalDegree
      = ∑ _i : Fin d', 1 := Finset.sum_congr rfl fun _ _ ↦ MvPolynomial.totalDegree_X _
    _ = d' := by simp

private lemma totalDegree_tensorVPoly_le {d' t : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E) (α : vIdx d' t) (a₀ : X 0) :
    (tensorVPoly T w α a₀).totalDegree ≤ d' - 1 := by
  obtain ⟨i₀, hi₀⟩ := α.property
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hi₀
  refine totalDegree_finset_sum_le _ _ _ fun b _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans ?_
  let g : Fin d' → ℕ := fun i ↦
    (match α.val i with
      | some c => MvPolynomial.C (w c i (b i))
      | none => (MvPolynomial.X ⟨i, b i⟩ : MvPolynomial (Σ i : Fin d', X i.succ) E)).totalDegree
  change ∑ i : Fin d', g i ≤ d' - 1
  have hzero : g i₀ = 0 := by simp only [g, hc₀, MvPolynomial.totalDegree_C]
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀), hzero, zero_add]
  calc ∑ i ∈ Finset.univ.erase i₀, g i
      ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum fun i _ ↦ by
        simp only [g]
        cases α.val i with
        | some c => simp
        | none => exact le_of_eq (MvPolynomial.totalDegree_X _)
    _ = d' - 1 := by simp [Finset.card_erase_of_mem]

private lemma tensorMPoly_eval_mem_span_tensorVPoly {d' t : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (x : ∀ i : Fin d', X i.succ → E) (y : Fin t → E)
    (hy : ∀ a₀ : X 0,
      MvPolynomial.eval (ptEquiv (x + ∑ c : Fin t, y c • w c)) (tensorMPoly T a₀) = 0) :
    (fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv x) (tensorMPoly T a₀)) ∈
      Submodule.span E (Set.range fun α : vIdx d' t ↦
        fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv x) (tensorVPoly T w α a₀)) := by
  classical
  set x' := x + ∑ c : Fin t, y c • w c
  let coeffY (α : Fin d' → Option (Fin t)) : E :=
    ∏ i : Fin d', match α i with | none => 1 | some c => y c
  have hexp (a₀ : X 0) :
      MvPolynomial.eval (ptEquiv x') (tensorMPoly T a₀) =
        MvPolynomial.eval (ptEquiv x) (tensorMPoly T a₀) +
          ∑ α : vIdx d' t,
            coeffY α.val * MvPolynomial.eval (ptEquiv x) (tensorVPoly T w α a₀) := by
    have hcoord (i : Fin d') (b : X i.succ) :
        x' i b = ∑ o : Option (Fin t),
          match o with | none => x i b | some c => y c * w c i b := by
      rw [Fintype.sum_option]
      simp only [x', Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hprod (b : ∀ i : Fin d', X i.succ) :
        ∏ i : Fin d', x' i (b i) =
          ∑ α : Fin d' → Option (Fin t),
            coeffY α * ∏ i : Fin d',
              match α i with | none => x i (b i) | some c => w c i (b i) := by
      simp_rw [hcoord, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by cases α i <;> simp
    have hM_x' :
        MvPolynomial.eval (ptEquiv x') (tensorMPoly T a₀) =
          ∑ α : Fin d' → Option (Fin t),
            coeffY α * ∑ b : (∀ i : Fin d', X i.succ),
              T (Fin.cons a₀ b) * ∏ i : Fin d',
                match α i with | none => x i (b i) | some c => w c i (b i) := by
      simp only [tensorMPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
        MvPolynomial.eval_X, ptEquiv, Equiv.coe_fn_mk, hprod, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hM_x']
    let α₀ : Fin d' → Option (Fin t) := fun _ ↦ none
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]
    congr 1
    · simp [coeffY, α₀, tensorMPoly, ptEquiv]
    · symm
      refine Finset.sum_bij (fun α _ ↦ α.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
      · intro α _
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
        obtain ⟨i, hi⟩ := α.property; rw [heq] at hi; simp [α₀] at hi
      · intro α hα
        have hsome : ∃ i, (α i).isSome := by
          by_contra hall; push Not at hall; apply Finset.ne_of_mem_erase hα; funext i
          cases h : α i with
          | none => rfl
          | some c => have := hall i; rw [h] at this; simp at this
        exact ⟨⟨α, hsome⟩, Finset.mem_univ _, rfl⟩
      · intro α _
        congr 1
        simp only [tensorVPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, ptEquiv]
        refine Finset.sum_congr rfl fun b _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
        cases α.val i <;> simp
  have hM_comb :
      (fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv x) (tensorMPoly T a₀)) =
        ∑ α : vIdx d' t, (-coeffY α.val) •
          (fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv x) (tensorVPoly T w α a₀)) := by
    funext a₀
    have h0 := hy a₀
    rw [hexp a₀] at h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h0
  rw [hM_comb]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

private noncomputable def augTopMatrix {d' t k : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (α_sel : Fin k → vIdx d' t) (row_sel : Fin k → X 0) :
    Matrix (Fin k) (Fin (k + 1)) (MvPolynomial (Σ i : Fin d', X i.succ) E) :=
  Matrix.of fun l j ↦
    Fin.lastCases (tensorMPoly T (row_sel l))
      (fun m ↦ tensorVPoly T w (α_sel m) (row_sel l)) j

private noncomputable def augPolyMatrix {d' t k : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (α_sel : Fin k → vIdx d' t) (row_sel : Fin k → X 0) (a₀ : X 0) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Σ i : Fin d', X i.succ) E) :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (tensorMPoly T a₀) (fun m ↦ tensorVPoly T w (α_sel m) a₀) j)
      (fun l ↦ augTopMatrix T w α_sel row_sel l j) i

private lemma det_augPolyMatrix_eval_eq_zero {d' t k : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (α_sel : Fin k → vIdx d' t) (row_sel : Fin k → X 0) (a₀ : X 0)
    (x : ∀ i : Fin d', X i.succ → E)
    (hMx : (fun a ↦ MvPolynomial.eval (ptEquiv x) (tensorMPoly T a)) ∈
      Submodule.span E (Set.range fun α : vIdx d' t ↦
        fun a ↦ MvPolynomial.eval (ptEquiv x) (tensorVPoly T w α a)))
    (hdim : Module.finrank E
      (Submodule.span E (Set.range fun α : vIdx d' t ↦
        fun a ↦ MvPolynomial.eval (ptEquiv x) (tensorVPoly T w α a))) ≤ k) :
    MvPolynomial.eval (ptEquiv x) (augPolyMatrix T w α_sel row_sel a₀).det = 0 := by
  classical
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  let Ux := Submodule.span E (Set.range fun α : vIdx d' t ↦
    fun a ↦ MvPolynomial.eval (ptEquiv x) (tensorVPoly T w α a))
  let cols : Fin (k + 1) → Ux :=
    Fin.lastCases ⟨fun a ↦ MvPolynomial.eval (ptEquiv x) (tensorMPoly T a), hMx⟩
      (fun m ↦ ⟨fun a ↦ MvPolynomial.eval (ptEquiv x) (tensorVPoly T w (α_sel m) a),
        Submodule.subset_span ⟨α_sel m, rfl⟩⟩)
  have hnot_li : ¬ LinearIndependent E cols := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    change Module.finrank E Ux ≤ k at hdim
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, j₀, hj₀⟩ := hnot_li
  have hc_eval (a : X 0) : ∑ j : Fin (k + 1), c j * (cols j).val a = 0 := by
    simpa [Submodule.coe_sum, Finset.sum_apply] using congrArg (fun u : Ux ↦ u.val a) hc_sum
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h0 ↦ hj₀ (congrFun h0 j₀), funext fun i ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Fin.lastCases ?_ (fun l ↦ ?_) i
  · rw [← hc_eval a₀]
    refine Finset.sum_congr rfl fun j _ ↦ Fin.lastCases ?_ (fun m ↦ ?_) j
    · simp only [augPolyMatrix, Matrix.map_apply, Matrix.of_apply, Fin.lastCases_last, cols,
        mul_comm]
    · simp only [augPolyMatrix, Matrix.map_apply, Matrix.of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc, cols, mul_comm]
  · rw [← hc_eval (row_sel l)]
    refine Finset.sum_congr rfl fun j _ ↦ Fin.lastCases ?_ (fun m ↦ ?_) j
    · simp only [augPolyMatrix, augTopMatrix, Matrix.map_apply, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, cols, mul_comm]
    · simp only [augPolyMatrix, augTopMatrix, Matrix.map_apply, Matrix.of_apply,
        Fin.lastCases_castSucc, cols, mul_comm]

private lemma totalDegree_det_augPolyMatrix_le {d' t k : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (α_sel : Fin k → vIdx d' t) (row_sel : Fin k → X 0) (a₀ : X 0)
    (hk_succ : k + 1 ≤ (t + 1) ^ d') :
    (augPolyMatrix T w α_sel row_sel a₀).det.totalDegree ≤ (t + 1) ^ d' * d' := by
  rw [Matrix.det_apply]
  refine totalDegree_finset_sum_le _ _ _ fun perm _ ↦
    (totalDegree_zsmul_le _ _).trans ((totalDegree_finset_prod_le _ _).trans ?_)
  rw [Fin.sum_univ_castSucc]
  have hcol_m (m : Fin k) :
      (augPolyMatrix T w α_sel row_sel a₀ (perm m.castSucc) m.castSucc).totalDegree ≤ d' - 1 :=
    Fin.lastCases
      (by simpa only [augPolyMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        using totalDegree_tensorVPoly_le T w (α_sel m) a₀)
      (fun l ↦ by simpa only [augPolyMatrix, augTopMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
        using totalDegree_tensorVPoly_le T w (α_sel m) (row_sel l))
      (perm m.castSucc)
  have hcol_last :
      (augPolyMatrix T w α_sel row_sel a₀ (perm (Fin.last k)) (Fin.last k)).totalDegree ≤ d' :=
    Fin.lastCases
      (by simpa only [augPolyMatrix, Matrix.of_apply, Fin.lastCases_last]
        using totalDegree_tensorMPoly_le T a₀)
      (fun l ↦ by simpa only [augPolyMatrix, augTopMatrix, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last] using totalDegree_tensorMPoly_le T (row_sel l))
      (perm (Fin.last k))
  have h1 :
      ∑ m : Fin k, (augPolyMatrix T w α_sel row_sel a₀ (perm m.castSucc) m.castSucc).totalDegree ≤
        ∑ _m : Fin k, d' :=
    Finset.sum_le_sum fun m _ ↦ (hcol_m m).trans (Nat.sub_le d' 1)
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
  exact (show _ ≤ (k + 1) * d' by linarith).trans (Nat.mul_le_mul_right d' hk_succ)

private lemma laplace_identity_of_det_zero {d' t k : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (α_sel : Fin k → vIdx d' t) (row_sel : Fin k → X 0) (a₀ : X 0)
    (hdet0 : (augPolyMatrix T w α_sel row_sel a₀).det = 0) :
    ((augTopMatrix T w α_sel row_sel).submatrix id (Fin.last k).succAbove).det *
        tensorMPoly T a₀ +
      ∑ m : Fin k,
        ((-1 : MvPolynomial (Σ i : Fin d', X i.succ) E) ^ (k + (m : ℕ)) *
          ((augTopMatrix T w α_sel row_sel).submatrix id m.castSucc.succAbove).det) *
          tensorVPoly T w (α_sel m) a₀ = 0 := by
  rw [Matrix.det_succ_row (augPolyMatrix T w α_sel row_sel a₀) (Fin.last k),
    Fin.sum_univ_castSucc] at hdet0
  have hsub_eq (j : Fin (k + 1)) :
      (augPolyMatrix T w α_sel row_sel a₀).submatrix (Fin.last k).succAbove j.succAbove =
        (augTopMatrix T w α_sel row_sel).submatrix id j.succAbove := by
    ext l m
    simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove_last, augPolyMatrix, Matrix.of_apply,
      Fin.lastCases_castSucc]
  have hlast_term :
      (-1 : MvPolynomial (Σ i : Fin d', X i.succ) E) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) *
          augPolyMatrix T w α_sel row_sel a₀ (Fin.last k) (Fin.last k) *
          ((augPolyMatrix T w α_sel row_sel a₀).submatrix
            (Fin.last k).succAbove (Fin.last k).succAbove).det =
        ((augTopMatrix T w α_sel row_sel).submatrix id (Fin.last k).succAbove).det *
          tensorMPoly T a₀ := by
    rw [hsub_eq, show (-1 : MvPolynomial (Σ i : Fin d', X i.succ) E) ^
        ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 by
      rw [Fin.val_last, ← two_mul]; exact Even.neg_one_pow (even_two_mul k), one_mul]
    simp only [augPolyMatrix, Matrix.of_apply, Fin.lastCases_last, mul_comm]
  have hcast_term (m : Fin k) :
      (-1 : MvPolynomial (Σ i : Fin d', X i.succ) E) ^ ((Fin.last k : ℕ) + (m.castSucc : ℕ)) *
          augPolyMatrix T w α_sel row_sel a₀ (Fin.last k) m.castSucc *
          ((augPolyMatrix T w α_sel row_sel a₀).submatrix
            (Fin.last k).succAbove m.castSucc.succAbove).det =
        ((-1 : MvPolynomial (Σ i : Fin d', X i.succ) E) ^ (k + (m : ℕ)) *
          ((augTopMatrix T w α_sel row_sel).submatrix id m.castSucc.succAbove).det) *
          tensorVPoly T w (α_sel m) a₀ := by
    rw [hsub_eq]
    simp only [augPolyMatrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.val_last, Fin.val_castSucc]
    ring
  rw [hlast_term] at hdet0
  simp_rw [hcast_term] at hdet0
  rwa [add_comm] at hdet0

private noncomputable def shiftEvalHom {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v}
    (xStar : ∀ i : Fin d', X i.succ → E) (a' : ∀ i : Fin d', X i.succ) :
    MvPolynomial (Σ i : Fin d', X i.succ) E →ₐ[E] MvPolynomial (Fin d') E := by
  classical
  exact MvPolynomial.aeval fun p : (Σ i : Fin d', X i.succ) ↦
    MvPolynomial.C (xStar p.1 p.2) + if p.2 = a' p.1 then MvPolynomial.X p.1 else 0

private lemma shiftEvalHom_X {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i : Fin d', DecidableEq (X i.succ)]
    (xStar : ∀ i : Fin d', X i.succ → E) (a' : ∀ i : Fin d', X i.succ)
    (i : Fin d') (b : X i.succ) :
    shiftEvalHom xStar a' (MvPolynomial.X ⟨i, b⟩) =
      MvPolynomial.C (xStar i b) + if b = a' i then MvPolynomial.X i else 0 := by
  unfold shiftEvalHom
  simp only [MvPolynomial.aeval_X]

private lemma shiftEvalHom_C {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v}
    (xStar : ∀ i : Fin d', X i.succ → E) (a' : ∀ i : Fin d', X i.succ) (c : E) :
    shiftEvalHom xStar a' (MvPolynomial.C c) = MvPolynomial.C c := by
  unfold shiftEvalHom
  simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

private lemma coeff_indVec_shiftEvalHom_local {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v}
    (xStar : ∀ i : Fin d', X i.succ → E) (S : Finset (Fin d'))
    (f : MvPolynomial (Σ i : Fin d', X i.succ) E)
    (a'₁ a'₂ : ∀ i : Fin d', X i.succ) (heq : ∀ i ∈ S, a'₁ i = a'₂ i) :
    (shiftEvalHom xStar a'₁ f).coeff (indVec S) =
      (shiftEvalHom xStar a'₂ f).coeff (indVec S) := by
  classical
  let ρ : MvPolynomial (Fin d') E →ₐ[E] MvPolynomial (Fin d') E :=
    MvPolynomial.aeval fun i : Fin d' ↦ if i ∈ S then MvPolynomial.X i else 0
  have hcomp : ρ.comp (shiftEvalHom xStar a'₁) = ρ.comp (shiftEvalHom xStar a'₂) := by
    apply MvPolynomial.algHom_ext
    intro ⟨i, b⟩
    simp only [AlgHom.comp_apply, shiftEvalHom_X, map_add, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, ρ]
    by_cases hi : i ∈ S
    · rw [heq i hi]
    · split_ifs <;> simp [hi]
  rw [← coeff_indVec_restrict S (shiftEvalHom xStar a'₁ f),
    ← coeff_indVec_restrict S (shiftEvalHom xStar a'₂ f)]
  exact congrArg (fun p : MvPolynomial (Fin d') E ↦ p.coeff (indVec S)) (AlgHom.congr_fun hcomp f)

private lemma coeff_indVec_empty_shiftEvalHom {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v}
    (xStar : ∀ i : Fin d', X i.succ → E) (a' : ∀ i : Fin d', X i.succ)
    (f : MvPolynomial (Σ i : Fin d', X i.succ) E) :
    (shiftEvalHom xStar a' f).coeff (indVec (∅ : Finset (Fin d'))) =
      MvPolynomial.eval (ptEquiv xStar) f := by
  classical
  rw [indVec_empty, ← MvPolynomial.constantCoeff_eq,
    show MvPolynomial.constantCoeff (shiftEvalHom xStar a' f) =
      MvPolynomial.eval (0 : Fin d' → E) (shiftEvalHom xStar a' f) by
      rw [← MvPolynomial.eval_zero]]
  have hcomp : (MvPolynomial.aeval (0 : Fin d' → E)).comp (shiftEvalHom xStar a') =
      MvPolynomial.aeval (ptEquiv xStar) := by
    apply MvPolynomial.algHom_ext
    intro ⟨i, b⟩
    simp only [AlgHom.comp_apply, shiftEvalHom_X, map_add, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, ptEquiv, Equiv.coe_fn_mk, MvPolynomial.aeval_X]
    split_ifs <;> simp
  exact AlgHom.congr_fun hcomp f

private lemma coeff_indVec_univ_shiftEvalHom_tensorMPoly {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (xStar : ∀ i : Fin d', X i.succ → E) (a₀ : X 0) (a' : ∀ i : Fin d', X i.succ) :
    (shiftEvalHom xStar a' (tensorMPoly T a₀)).coeff (indVec Finset.univ) = T (Fin.cons a₀ a') := by
  classical
  simp only [tensorMPoly, map_sum, map_mul, shiftEvalHom_C, map_prod, shiftEvalHom_X,
    MvPolynomial.coeff_sum]
  have hterm (b : ∀ i : Fin d', X i.succ) :
      (MvPolynomial.C (T (Fin.cons a₀ b)) *
        ∏ i : Fin d',
          (MvPolynomial.C (xStar i (b i)) +
            if b i = a' i then MvPolynomial.X i else 0)).coeff (indVec Finset.univ) =
      T (Fin.cons a₀ b) * (if b = a' then 1 else 0) := by
    rw [MvPolynomial.coeff_C_mul]
    congr 1
    rw [show (∏ i : Fin d',
          (MvPolynomial.C (xStar i (b i)) + if b i = a' i then MvPolynomial.X i else 0)) =
        ∏ i : Fin d', (MvPolynomial.C (xStar i (b i)) +
          MvPolynomial.C (if b i = a' i then (1 : E) else 0) * MvPolynomial.X i) from
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp, coeff_indVec_univ_prod_affine]
    by_cases hba : b = a'
    · subst hba; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba]
      have hex : ∃ i, b i ≠ a' i := by by_contra hall; push Not at hall; exact hba (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
  simp_rw [hterm]
  rw [Finset.sum_eq_single a']
  · simp
  · intro b _ hne'; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coeff_indVec_univ_shiftEvalHom_tensorVPoly {d' t : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d' + 1), X i) → E)
    (w : Fin t → ∀ i : Fin d', X i.succ → E)
    (xStar : ∀ i : Fin d', X i.succ → E)
    (α : vIdx d' t) (a₀ : X 0) (a' : ∀ i : Fin d', X i.succ) :
    (shiftEvalHom xStar a' (tensorVPoly T w α a₀)).coeff (indVec Finset.univ) = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := α.property
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hi₀
  simp only [tensorVPoly, map_sum, map_mul, shiftEvalHom_C, map_prod, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [MvPolynomial.coeff_C_mul]
  have hrewrite :
      (∏ i : Fin d',
        shiftEvalHom xStar a'
          (match α.val i with
            | some c => MvPolynomial.C (w c i (b i))
            | none => MvPolynomial.X ⟨i, b i⟩)) =
      ∏ i : Fin d',
        (MvPolynomial.C
            (match α.val i with | some c => w c i (b i) | none => xStar i (b i)) +
          MvPolynomial.C
            (match α.val i with | some _ => (0 : E) | none => if b i = a' i then 1 else 0) *
            MvPolynomial.X i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      cases α.val i with
      | some c => rw [shiftEvalHom_C]; simp
      | none => rw [shiftEvalHom_X]; split_ifs <;> simp
  rw [hrewrite, coeff_indVec_univ_prod_affine,
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hc₀]), mul_zero]

private lemma isPartitionRankOne_coeff_term {d' : ℕ} {E : Type u} [Field E]
    {X : Fin (d' + 1) → Type v}
    (x₀ : ∀ i : Fin (d' + 1), X i) (xStar : ∀ i : Fin d', X i.succ → E)
    (c : E) (I : Finset (Fin d')) (hI_ne : I ≠ Finset.univ)
    (Q : MvPolynomial (Σ i : Fin d', X i.succ) E)
    (W : X 0 → MvPolynomial (Σ i : Fin d', X i.succ) E) :
    Function.IsPartitionRankOne (fun x : ∀ i : Fin (d' + 1), X i ↦
      (c * (shiftEvalHom xStar (fun i ↦ x i.succ) Q).coeff (indVec Iᶜ)) *
        (shiftEvalHom xStar (fun i ↦ x i.succ) (W (x 0))).coeff (indVec I)) := by
  classical
  let J : Finset (Fin (d' + 1)) := insert 0 (I.map (Fin.succEmb d'))
  have hJ_ne_univ : J ≠ Finset.univ := by
    have hex : ∃ i₀ : Fin d', i₀ ∉ I := by
      by_contra hall; push Not at hall; exact hI_ne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨i₀, hi₀⟩ := hex
    intro huniv
    have hmem : i₀.succ ∈ J := by rw [huniv]; exact Finset.mem_univ _
    rw [Finset.mem_insert, Finset.mem_map] at hmem
    rcases hmem with h0 | ⟨i, hi, heq⟩
    · exact Fin.succ_ne_zero i₀ h0
    · exact hi₀ (Fin.succ_injective _ heq ▸ hi)
  rw [isPartitionRankOne_fin_iff]
  refine ⟨J, ⟨0, Finset.mem_insert_self 0 _⟩, hJ_ne_univ, ?_⟩
  let extJ (y : ∀ j : J, X j.val) (i : Fin d') : X i.succ :=
    if hi : i.succ ∈ J then y ⟨i.succ, hi⟩ else x₀ i.succ
  let extJc (z : ∀ j : ↥Jᶜ, X j.val) (i : Fin d') : X i.succ :=
    if hi : i.succ ∈ Jᶜ then z ⟨i.succ, hi⟩ else x₀ i.succ
  refine ⟨fun y ↦ (shiftEvalHom xStar (extJ y) (W (y ⟨0, Finset.mem_insert_self 0 _⟩))).coeff
      (indVec I),
    fun z ↦ c * (shiftEvalHom xStar (extJc z) Q).coeff (indVec Iᶜ), fun x ↦ ?_⟩
  rw [mul_comm]
  congr 1
  · refine coeff_indVec_shiftEvalHom_local xStar I (W (x 0)) (fun i ↦ x i.succ)
      (extJ (fun j ↦ x j.val)) fun i hi ↦ ?_
    have hmem : i.succ ∈ J := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    simp [extJ, hmem]
  · congr 1
    refine coeff_indVec_shiftEvalHom_local xStar Iᶜ Q (fun i ↦ x i.succ)
      (extJc (fun j ↦ x j.val)) fun i hi ↦ ?_
    have hnot : i.succ ∉ J := by
      rw [Finset.mem_insert, Finset.mem_map]
      rintro (h0 | ⟨j, hj, heq⟩)
      · exact Fin.succ_ne_zero i h0
      · exact (Finset.mem_compl.mp hi) (Fin.succ_injective _ heq ▸ hj)
    simp [extJc, hnot]

/-! ### Large-field polynomial analytic-to-partition rank bound -/

/-- **Large-field analytic-to-partition rank bound** (Cohen–Moshkovitz 2021 /
Moshkovitz–Zhu 2022): for every order-`d` tensor `T` (`d ≥ 2`) over a finite field `E`, if
`t > piAnalyticRank T + 1` and `|E| > (t + 1)^(d - 1) * (d - 1) + 1`, then
`Function.partitionRank T ≤ (2 * (t + 1))^(d - 1)`. -/
theorem partitionRank_le_of_largeField_analyticRank {d : ℕ} (hd : 2 ≤ d)
    {E : Type u} [Field E] [Fintype E]
    {X : Fin d → Type v} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin d, X i) → E)
    (t : ℕ) (ht_gt : piAnalyticRank T + 1 < (t : ℝ))
    (hE : (t + 1) ^ (d - 1) * (d - 1) + 1 < Fintype.card E) :
    Function.partitionRank T ≤ (2 * (t + 1)) ^ (d - 1) := by
  classical
  by_cases hne : ∀ i : Fin d, Nonempty (X i)
  swap
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    rw [show T = 0 from funext fun x ↦ hi₀.elim (x i₀), Function.partitionRank_zero]
    exact Nat.zero_le _
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  have hd' : 1 ≤ d' := by omega
  simp only [Nat.add_sub_cancel] at hE ⊢
  let x₀ : ∀ i : Fin (d' + 1), X i := fun i ↦ Classical.arbitrary (X i)
  let V := ∀ i : Fin d', X i.succ → E
  let Z : Finset V := Finset.univ.filter fun x ↦
    ∀ u : X 0 → E, toMultilinearMap T (Fin.cons (α := fun i ↦ X i → E) u x) = 0
  have hZ : Z.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦
    (toMultilinearMap T).map_coord_zero (Fin.succ ⟨0, hd'⟩)
      (Fin.cons_succ (α := fun i ↦ X i → E) u 0 ⟨0, hd'⟩)⟩⟩
  have hbias_eq : piTensorBias T = (Z.card : ℝ) / (Fintype.card V : ℝ) := by
    rw [piTensorBias_succ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hq_gt1 : (1 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card E : ℝ) := zero_lt_one.trans hq_gt1
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  have hdensity_lt :
      (Fintype.card V : ℝ) / ((Fintype.card E : ℝ) ^ t * (Z.card : ℝ)) <
        1 / (Fintype.card E : ℝ) := by
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hq_gt1 (show (1 : ℝ) < t -
      piAnalyticRank T by linarith)
    rw [Real.rpow_one, Real.rpow_sub hq_pos, Real.rpow_natCast, div_eq_mul_inv,
      ← Real.rpow_neg hq_pos.le, ← piTensorBias_eq_rpow_neg_piAnalyticRank hd T, hbias_eq] at hpow
    rw [div_lt_div_iff₀ (mul_pos (pow_pos hq_pos t) hZ_pos) hq_pos, one_mul]
    have hmul := mul_lt_mul_of_pos_right hpow hV_pos
    rw [show (Fintype.card E : ℝ) ^ t * ((Z.card : ℝ) / (Fintype.card V : ℝ)) *
        (Fintype.card V : ℝ) = (Fintype.card E : ℝ) ^ t * (Z.card : ℝ) by
      field_simp [hV_pos.ne']] at hmul
    linarith
  obtain ⟨w, hw⟩ := exists_affine_cover_density (E := E) Z hZ t
  let G : Finset V := Finset.univ.filter fun a : V ↦
    ∃ y : Fin t → E, a + ∑ j : Fin t, y j • w j ∈ Z
  have hG_gt : 1 - 1 / (Fintype.card E : ℝ) < (G.card : ℝ) / (Fintype.card V : ℝ) :=
    lt_of_lt_of_le (by linarith) hw
  let U (x : V) : Submodule E (X 0 → E) :=
    Submodule.span E (Set.range fun α : vIdx d' t ↦
      fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv x) (tensorVPoly T w α a₀))
  have hM_mem_U (x : V) (hx : x ∈ G) :
      (fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv x) (tensorMPoly T a₀)) ∈ U x := by
    obtain ⟨y, hyZ⟩ := (Finset.mem_filter.mp hx).2
    exact tensorMPoly_eval_mem_span_tensorVPoly T w x y
      ((forall_eval_tensorMPoly_eq_zero_iff T _).mp (Finset.mem_filter.mp hyZ).2)
  obtain ⟨xStar, _, hxStar_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun x ↦ Module.finrank E (U x))
      ⟨0, Finset.mem_univ _⟩
  set k : ℕ := Module.finrank E (U xStar)
  obtain ⟨s_cols, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent E (Set.range fun α : vIdx d' t ↦
      fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv xStar) (tensorVPoly T w α a₀))
  let _ : Fintype s_cols := ((Set.finite_range _).subset hs_sub).fintype
  have hs_card : Fintype.card s_cols = k := by
    have hfr := Module.finrank_eq_card_basis (Module.Basis.span hs_li)
    rw [Subtype.range_coe, hs_span] at hfr
    exact hfr.symm
  let e_cols : Fin k ≃ s_cols := (Fintype.equivFinOfCardEq hs_card).symm
  choose α_sel hα_sel using fun m : Fin k ↦ hs_sub (e_cols m).property
  have hα_li :
      LinearIndependent E (fun m : Fin k ↦
        fun a₀ : X 0 ↦ MvPolynomial.eval (ptEquiv xStar) (tensorVPoly T w (α_sel m) a₀)) := by
    rw [show (fun m : Fin k ↦ fun a₀ : X 0 ↦
        MvPolynomial.eval (ptEquiv xStar) (tensorVPoly T w (α_sel m) a₀)) =
      ((↑) : s_cols → X 0 → E) ∘ e_cols from funext hα_sel]
    exact hs_li.comp e_cols e_cols.injective
  have hk_succ : k + 1 ≤ (t + 1) ^ d' := by
    have hinj : Function.Injective α_sel := fun m₁ m₂ h ↦ hα_li.injective (by simp [h])
    have hk_le : k ≤ Fintype.card (vIdx d' t) := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective α_sel hinj
    have hpos : 1 ≤ (t + 1) ^ d' := Nat.one_le_pow d' (t + 1) (Nat.succ_pos t)
    rw [card_vIdx] at hk_le
    omega
  obtain ⟨row_sel, hB_star_det⟩ := exists_nonsingular_submatrix_of_linearIndependent _ hα_li
  have hdet_zero (a₀ : X 0) : (augPolyMatrix T w α_sel row_sel a₀).det = 0 := by
    let Gσ : Finset ((Σ i : Fin d', X i.succ) → E) := G.map ptEquiv.toEmbedding
    refine mvPolynomial_eq_zero_of_vanishes_on_large_set (G := Gσ) (fun f hf ↦ ?_) ?_
    · obtain ⟨x, hxG, rfl⟩ := Finset.mem_map.mp hf
      exact det_augPolyMatrix_eval_eq_zero T w α_sel row_sel a₀ x (hM_mem_U x hxG)
        (hxStar_max x (Finset.mem_univ x))
    · rw [Finset.card_map, Fintype.card_congr ptEquiv.symm]
      have hE_real : ((t + 1) ^ d' * d' : ℝ) + 1 < (Fintype.card E : ℝ) := by exact_mod_cast hE
      have hdegR :
          ((augPolyMatrix T w α_sel row_sel a₀).det.totalDegree : ℝ) ≤ ((t + 1) ^ d' * d' : ℝ) := by
        exact_mod_cast totalDegree_det_augPolyMatrix_le T w α_sel row_sel a₀ hk_succ
      have hle1 :
          ((augPolyMatrix T w α_sel row_sel a₀).det.totalDegree : ℝ) / (Fintype.card E : ℝ) ≤
            1 - 1 / (Fintype.card E : ℝ) := by
        rw [show (1 : ℝ) - 1 / (Fintype.card E : ℝ) =
            ((Fintype.card E : ℝ) - 1) / (Fintype.card E : ℝ) by field_simp [hq_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
      exact lt_of_le_of_lt hle1 hG_gt
  let P := ((augTopMatrix T w α_sel row_sel).submatrix id (Fin.last k).succAbove).det
  let C_cof (m : Fin k) :=
    (-1 : MvPolynomial (Σ i : Fin d', X i.succ) E) ^ (k + (m : ℕ)) *
      ((augTopMatrix T w α_sel row_sel).submatrix id m.castSucc.succAbove).det
  set pStar : E := MvPolynomial.eval (ptEquiv xStar) P
  have hpStar_ne : pStar ≠ 0 := by
    have hmat :
        ((augTopMatrix T w α_sel row_sel).submatrix id (Fin.last k).succAbove).map
          (MvPolynomial.eval (ptEquiv xStar)) =
        Matrix.of fun l m ↦ MvPolynomial.eval (ptEquiv xStar)
          (tensorVPoly T w (α_sel m) (row_sel l)) := by
      ext l m
      simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Fin.succAbove_last,
        augTopMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
    rw [show pStar = (((augTopMatrix T w α_sel row_sel).submatrix id (Fin.last k).succAbove).map
      (MvPolynomial.eval (ptEquiv xStar))).det from RingHom.map_det _ _, hmat]
    exact hB_star_det
  let S_proper : Finset (Finset (Fin d')) := Finset.univ.erase Finset.univ
  let mkTerm (Q : MvPolynomial (Σ i : Fin d', X i.succ) E)
      (W : X 0 → MvPolynomial (Σ i : Fin d', X i.succ) E)
      (I : Finset (Fin d')) (x : ∀ i : Fin (d' + 1), X i) : E :=
    ((-pStar)⁻¹ * (shiftEvalHom xStar (fun i ↦ x i.succ) Q).coeff (indVec Iᶜ)) *
      (shiftEvalHom xStar (fun i ↦ x i.succ) (W (x 0))).coeff (indVec I)
  have hT_eq :
      T = (∑ I ∈ S_proper, mkTerm P (tensorMPoly T) I) +
        ∑ m : Fin k, ∑ I ∈ S_proper, mkTerm (C_cof m) (tensorVPoly T w (α_sel m)) I := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply, mkTerm]
    let a₀ := x 0
    let a' : ∀ i : Fin d', X i.succ := fun i ↦ x i.succ
    have hx_eq : Fin.cons a₀ a' = x := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have h0 :
        (shiftEvalHom xStar a'
            (P * tensorMPoly T a₀ + ∑ m : Fin k, C_cof m * tensorVPoly T w (α_sel m) a₀)).coeff
            (indVec Finset.univ) =
          (shiftEvalHom xStar a' 0).coeff (indVec Finset.univ) :=
      congrArg (fun f ↦ (shiftEvalHom xStar a' f).coeff (indVec Finset.univ))
        (laplace_identity_of_det_zero T w α_sel row_sel a₀ (hdet_zero a₀))
    simp only [map_add, map_sum, map_mul, map_zero, AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_sum, coeff_indVec_univ_mul] at h0
    rw [show (0 : MvPolynomial (Fin d') E).coeff (indVec Finset.univ) = 0 from rfl,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin d'))),
      Finset.compl_univ, coeff_indVec_empty_shiftEvalHom,
      coeff_indVec_univ_shiftEvalHom_tensorMPoly, hx_eq] at h0
    have hsum_v (m : Fin k) :
        ∑ I : Finset (Fin d'),
          (shiftEvalHom xStar a' (C_cof m)).coeff (indVec Iᶜ) *
            (shiftEvalHom xStar a' (tensorVPoly T w (α_sel m) a₀)).coeff (indVec I) =
        ∑ I ∈ S_proper,
          (shiftEvalHom xStar a' (C_cof m)).coeff (indVec Iᶜ) *
            (shiftEvalHom xStar a' (tensorVPoly T w (α_sel m) a₀)).coeff (indVec I) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin d'))),
        coeff_indVec_univ_shiftEvalHom_tensorVPoly, mul_zero, zero_add]
    simp_rw [hsum_v] at h0
    have h1 :
        pStar * T x +
          ((∑ I ∈ S_proper,
              (shiftEvalHom xStar a' P).coeff (indVec Iᶜ) *
                (shiftEvalHom xStar a' (tensorMPoly T a₀)).coeff (indVec I)) +
            ∑ m : Fin k, ∑ I ∈ S_proper,
              (shiftEvalHom xStar a' (C_cof m)).coeff (indVec Iᶜ) *
                (shiftEvalHom xStar a' (tensorVPoly T w (α_sel m) a₀)).coeff (indVec I)) = 0 := by
      rw [add_assoc] at h0
      exact h0
    have hneg :
        (-pStar) * T x =
          (∑ I ∈ S_proper,
            (shiftEvalHom xStar a' P).coeff (indVec Iᶜ) *
              (shiftEvalHom xStar a' (tensorMPoly T a₀)).coeff (indVec I)) +
          ∑ m : Fin k, ∑ I ∈ S_proper,
            (shiftEvalHom xStar a' (C_cof m)).coeff (indVec Iᶜ) *
              (shiftEvalHom xStar a' (tensorVPoly T w (α_sel m) a₀)).coeff (indVec I) := by
      rw [show (-pStar) * T x = -(pStar * T x) by ring, eq_neg_of_add_eq_zero_left h1, neg_neg]
    have hinv := congrArg ((-pStar)⁻¹ * ·) hneg
    rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hpStar_ne), one_mul] at hinv
    rw [hinv, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun I _ ↦ by ring
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ ↦ by ring
  have hpr_sum (Q : MvPolynomial (Σ i : Fin d', X i.succ) E)
      (W : X 0 → MvPolynomial (Σ i : Fin d', X i.succ) E) :
      Function.partitionRank (∑ I ∈ S_proper, mkTerm Q W I) ≤ S_proper.card := by
    refine (Function.partitionRank_sum_le S_proper _).trans ?_
    calc ∑ I ∈ S_proper, Function.partitionRank (mkTerm Q W I)
        ≤ ∑ _I ∈ S_proper, 1 := Finset.sum_le_sum fun I hI ↦
          (isPartitionRankOne_coeff_term x₀ xStar (-pStar)⁻¹ I (Finset.ne_of_mem_erase hI)
            Q W).hasPartitionRankLe_one.partitionRank_le
      _ = S_proper.card := by simp
  have hpr2 :
      Function.partitionRank
        (∑ m : Fin k, ∑ I ∈ S_proper, mkTerm (C_cof m) (tensorVPoly T w (α_sel m)) I) ≤
      k * S_proper.card := by
    refine (Function.partitionRank_sum_le Finset.univ _).trans ?_
    calc ∑ m : Fin k,
          Function.partitionRank (∑ I ∈ S_proper, mkTerm (C_cof m) (tensorVPoly T w (α_sel m)) I)
        ≤ ∑ _m : Fin k, S_proper.card := Finset.sum_le_sum fun m _ ↦ hpr_sum _ _
      _ = k * S_proper.card := by simp
  have hS_card : S_proper.card ≤ 2 ^ d' := by
    calc S_proper.card ≤ (Finset.univ : Finset (Finset (Fin d'))).card :=
          Finset.card_le_card (Finset.erase_subset _ _)
      _ = 2 ^ d' := by simp [Fintype.card_finset, Fintype.card_fin]
  rw [hT_eq]
  calc Function.partitionRank _
      ≤ S_proper.card + k * S_proper.card :=
        (Function.partitionRank_add_le _ _).trans (Nat.add_le_add (hpr_sum _ _) hpr2)
    _ = (k + 1) * S_proper.card := by ring
    _ ≤ (t + 1) ^ d' * 2 ^ d' := Nat.mul_le_mul hk_succ hS_card
    _ = (2 * (t + 1)) ^ d' := by rw [mul_pow, mul_comm]

end TensorRank
