module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fenchel–Eggleston–Carathéodory Support Lemma

Convexity-based cardinality reduction for finite mixtures of probability distributions on a
finite alphabet (Csiszár–Körner, *Information Theory: Coding Theorems for Discrete Memoryless
Systems*, Lemma 15.4). All results in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.InformationTheory.fenchelEggleston_connected_compact`: every point in the convex hull
  of a connected subset `S ⊆ (Fin d → ℝ)` (`1 ≤ d`) is a convex combination of at most `d` points
  of `S`.
- `PaperLib.InformationTheory.exists_pmf_support_representation`: given a finite mixture
  `μ : PMF U` of distributions `Q : U → PMF Z` on a nonempty finite alphabet `Z` and `k`
  continuous real-valued functionals `g` on `Z → ℝ` with `1 ≤ (Fintype.card Z - 1) + k`, there
  exist `μ' : PMF (Fin ((Fintype.card Z - 1) + k))` and
  `Q' : Fin ((Fintype.card Z - 1) + k) → PMF Z` preserving the `Z`-marginal and all `k` expected
  functional values.
- `PaperLib.InformationTheory.exists_joint_pmf_support_representation`: joint-distribution version
  of the Support Lemma preserving the `Z`-marginal and the conditional expectations
  `𝔼[g j (P_{Z | U}(· | U))]`.

## References

* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9, Lemma 15.4.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* H. G. Eggleston, *Convexity*, Cambridge University Press, 1958, §2.4 (W. Fenchel, 1929;
  L. N. H. Bunt, 1934).
* Daisuke Takeuchi, Shun Watanabe, *Tight Exponential Strong Converse for Source Coding Problem
  With Encoded Side Information*, arXiv:2209.10275 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Module Set
open scoped Topology

namespace PaperLib.InformationTheory

section FenchelEggleston

private noncomputable def affineSimplexBasis {d : ℕ}
    (s : Fin (d + 1) → (Fin d → ℝ)) (hs : AffineIndependent ℝ s) :
    Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
  let v : Fin d → (Fin d → ℝ) := fun i ↦ s i.succ - s 0
  have hv_lin : LinearIndependent ℝ v := by
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ s 0).mp hs
    let e : Fin d ≃ { x : Fin (d + 1) // x ≠ 0 } :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun x ↦ x.val.pred x.property
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.succ_pred x hx) }
    exact h1.comp e e.injective
  basisOfLinearIndependentOfCardEqFinrank' v hv_lin (by simp)

private lemma affineSimplexBasis_apply {d : ℕ} (s : Fin (d + 1) → (Fin d → ℝ))
    (hs : AffineIndependent ℝ s) (i : Fin d) :
    affineSimplexBasis s hs i = s i.succ - s 0 := by
  dsimp only [affineSimplexBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i

private noncomputable def barycentricCoord {d : ℕ} (s : Fin (d + 1) → (Fin d → ℝ))
    (hs : AffineIndependent ℝ s) (x : Fin d → ℝ) (j : Fin (d + 1)) : ℝ :=
  Fin.cases (1 - ∑ i : Fin d, (affineSimplexBasis s hs).repr (x - s 0) i)
    (fun i ↦ (affineSimplexBasis s hs).repr (x - s 0) i) j

private lemma continuous_barycentricCoord {d : ℕ} (s : Fin (d + 1) → (Fin d → ℝ))
    (hs : AffineIndependent ℝ s) (j : Fin (d + 1)) :
    Continuous (fun x : Fin d → ℝ ↦ barycentricCoord s hs x j) := by
  have hcoord : ∀ i : Fin d,
      Continuous (fun x : Fin d → ℝ ↦ (affineSimplexBasis s hs).repr (x - s 0) i) := fun i ↦ by
    have hlin : Continuous ((affineSimplexBasis s hs).coord i : (Fin d → ℝ) →ₗ[ℝ] ℝ) :=
      LinearMap.continuous_of_finiteDimensional _
    exact hlin.comp (continuous_id.sub continuous_const)
  refine Fin.cases ?_ (fun i ↦ hcoord i) j
  refine continuous_const.sub ?_
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    have hstep : Continuous (fun x : Fin d → ℝ ↦
        (affineSimplexBasis s hs).repr (x - s 0) a +
          ∑ i ∈ t, (affineSimplexBasis s hs).repr (x - s 0) i) :=
      (hcoord a).add ih
    simpa only [Finset.sum_insert ha] using hstep

private lemma sum_barycentricCoord {d : ℕ} (s : Fin (d + 1) → (Fin d → ℝ))
    (hs : AffineIndependent ℝ s) (x : Fin d → ℝ) :
    ∑ j : Fin (d + 1), barycentricCoord s hs x j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [barycentricCoord]

private lemma sum_barycentricCoord_smul_eq {d : ℕ} (s : Fin (d + 1) → (Fin d → ℝ))
    (hs : AffineIndependent ℝ s) (x : Fin d → ℝ) :
    ∑ j : Fin (d + 1), barycentricCoord s hs x j • s j = x := by
  ext k
  rw [Fin.sum_univ_succ]
  simp only [barycentricCoord, Fin.cases_zero, Fin.cases_succ, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  have hrepr : ∑ i : Fin d, ((affineSimplexBasis s hs).repr (x - s 0) i) • (s i.succ - s 0) =
      x - s 0 := by
    conv_rhs => rw [← (affineSimplexBasis s hs).sum_repr (x - s 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [affineSimplexBasis_apply]
  have hrepr_k := congrFun hrepr k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hrepr_k
  have hmul : ∑ i : Fin d,
      (affineSimplexBasis s hs).repr (x - s 0) i * (s i.succ k - s 0 k) =
      (∑ i : Fin d, (affineSimplexBasis s hs).repr (x - s 0) i * s i.succ k) -
      (∑ i : Fin d, (affineSimplexBasis s hs).repr (x - s 0) i) * s 0 k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

private lemma barycentricCoord_self {d : ℕ} (s : Fin (d + 1) → (Fin d → ℝ))
    (hs : AffineIndependent ℝ s) (j l : Fin (d + 1)) :
    barycentricCoord s hs (s j) l = if l = j then 1 else 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [barycentricCoord, sub_self, map_zero, FunLike.coe_zero, Pi.zero_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) l <;> simp
  · have hvec : s i.succ - s 0 = affineSimplexBasis s hs i :=
      (affineSimplexBasis_apply s hs i).symm
    simp only [barycentricCoord, hvec, Module.Basis.repr_self, Finsupp.single_apply]
    refine Fin.cases ?_ (fun m ↦ ?_) l
    · simp [(Fin.succ_ne_zero i).symm]
    · simp [Fin.succ_inj, eq_comm]

private lemma convex_comb_fin_of_card_le {d : ℕ} {ι : Type*} [Fintype ι] (i₀ : ι)
    (hle : Fintype.card ι ≤ d) {S : Set (Fin d → ℝ)} (z : ι → (Fin d → ℝ))
    (hzS : ∀ i, z i ∈ S) (w₀ : ι → ℝ) (hw₀_pos : ∀ i, 0 < w₀ i) (hw₀_sum : ∑ i, w₀ i = 1) :
    ∃ (w : Fin d → ℝ) (x : Fin d → (Fin d → ℝ)),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ∈ S) ∧
        ∑ i, w i • x i = ∑ i, w₀ i • z i := by
  classical
  have hle_d : Fintype.card ι ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    exact hle
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle_d
  refine ⟨Function.extend g w₀ 0, Function.extend g z (fun _ ↦ z i₀), ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ a, g a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [g.injective.extend_apply]
      exact (hw₀_pos a).le
    · rw [Function.extend_apply' _ _ _ hi]
      exact le_rfl
  · rw [← hw₀_sum]
    exact (Fintype.sum_of_injective g g.injective w₀ (Function.extend g w₀ 0)
      (fun i hi ↦ Function.extend_apply' w₀ (0 : Fin d → ℝ) i hi)
      fun a ↦ (g.injective.extend_apply w₀ 0 a).symm).symm
  · intro i
    by_cases hi : ∃ a, g a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [g.injective.extend_apply]
      exact hzS a
    · rw [Function.extend_apply' _ _ _ hi]
      exact hzS i₀
  · exact (Fintype.sum_of_injective g g.injective (fun a ↦ w₀ a • z a)
      (fun i ↦ Function.extend g w₀ 0 i • Function.extend g z (fun _ ↦ z i₀) i)
      (fun i hi ↦ by
        simp only [Function.extend_apply' w₀ (0 : Fin d → ℝ) i hi, Pi.zero_apply, zero_smul])
      fun a ↦ by simp only [g.injective.extend_apply]).symm

private lemma fenchelEggleston_reduce_succ {d : ℕ} (hd : 1 ≤ d) {S : Set (Fin d → ℝ)}
    (hS_conn : IsConnected S) (s : Fin (d + 1) → (Fin d → ℝ)) (hs_aff : AffineIndependent ℝ s)
    (hs_mem : ∀ j, s j ∈ S) (w : Fin (d + 1) → ℝ) (hw_pos : ∀ j, 0 < w j)
    (hw_sum : ∑ j, w j = 1) :
    ∃ (w_new : Fin d → ℝ) (x_new : Fin d → (Fin d → ℝ)),
      (∀ i, 0 ≤ w_new i) ∧ ∑ i, w_new i = 1 ∧ (∀ i, x_new i ∈ S) ∧
        ∑ i, w_new i • x_new i = ∑ j, w j • s j := by
  -- Step 1: Apply IVT along `S` to equate the max positive ratio `b_i / w_i` with `b_0 / w_0`.
  let j₁ : Fin d := ⟨0, hd⟩
  have : Nonempty (Fin d) := ⟨j₁⟩
  let g : (Fin d → ℝ) → ℝ := fun x ↦
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
      barycentricCoord s hs_aff x i.succ / w i.succ) -
    barycentricCoord s hs_aff x 0 / w 0
  have hg_cont : Continuous g := by
    have hsup_cont : Continuous (fun x : Fin d → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
          barycentricCoord s hs_aff x i.succ / w i.succ) := by
      convert Continuous.finset_sup' Finset.univ_nonempty
        (f := fun (i : Fin d) (x : Fin d → ℝ) ↦ barycentricCoord s hs_aff x i.succ / w i.succ)
        fun i _ ↦ (continuous_barycentricCoord s hs_aff i.succ).div_const _ using 1
      ext x
      simp only [Finset.sup'_apply]
    exact hsup_cont.sub ((continuous_barycentricCoord s hs_aff 0).div_const _)
  have hg_s0 : g (s 0) < 0 := by
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
        barycentricCoord s hs_aff (s 0) i.succ / w i.succ) = 0 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rw [barycentricCoord_self]
        simp
      · exact le_trans (by rw [barycentricCoord_self]; simp)
          (Finset.le_sup' (fun i : Fin d ↦ barycentricCoord s hs_aff (s 0) i.succ / w i.succ)
            (Finset.mem_univ j₁))
    dsimp only [g]
    rw [hsup, barycentricCoord_self]
    simp only [↓reduceIte, zero_sub, Left.neg_neg_iff]
    exact div_pos zero_lt_one (hw_pos 0)
  have hg_s1 : 0 < g (s j₁.succ) := by
    have h0 : barycentricCoord s hs_aff (s j₁.succ) 0 = 0 := by
      rw [barycentricCoord_self]
      simp [(Fin.succ_ne_zero j₁).symm]
    have h1 : (1 : ℝ) / w j₁.succ ≤
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
          barycentricCoord s hs_aff (s j₁.succ) i.succ / w i.succ := by
      have hmem := Finset.le_sup'
        (fun i : Fin d ↦ barycentricCoord s hs_aff (s j₁.succ) i.succ / w i.succ)
        (Finset.mem_univ j₁)
      rw [barycentricCoord_self] at hmem
      simp only [↓reduceIte] at hmem
      exact hmem
    rw [show g (s j₁.succ) = (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
        barycentricCoord s hs_aff (s j₁.succ) i.succ / w i.succ) -
        barycentricCoord s hs_aff (s j₁.succ) 0 / w 0 from rfl, h0, zero_div, sub_zero]
    exact lt_of_lt_of_le (div_pos zero_lt_one (hw_pos j₁.succ)) h1
  obtain ⟨s_star, hs_star_mem, hs_star_zero⟩ :=
    (hS_conn.isPreconnected.intermediate_value (hs_mem 0) (hs_mem j₁.succ) hg_cont.continuousOn)
      ⟨hg_s0.le, hg_s1.le⟩
  -- Step 2: Verify `t > 0` and pick an index `i_star` attaining the supremum ratio `t`.
  set t : ℝ := barycentricCoord s hs_aff s_star 0 / w 0
  have ht_eq_sup :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin d ↦
        barycentricCoord s hs_aff s_star i.succ / w i.succ) = t := by
    linarith [show g s_star = 0 from hs_star_zero]
  have ht_pos : 0 < t := by
    by_contra ht_le
    push Not at ht_le
    have hc0 : barycentricCoord s hs_aff s_star 0 ≤ 0 :=
      ((div_le_iff₀ (hw_pos 0)).mp (by change t ≤ 0; exact ht_le)).trans_eq (zero_mul _)
    have hci : ∀ i : Fin d, barycentricCoord s hs_aff s_star i.succ ≤ 0 := fun i ↦ by
      have hle : barycentricCoord s hs_aff s_star i.succ / w i.succ ≤ t :=
        ht_eq_sup ▸ Finset.le_sup'
          (fun i : Fin d ↦ barycentricCoord s hs_aff s_star i.succ / w i.succ)
          (Finset.mem_univ i)
      exact ((div_le_iff₀ (hw_pos i.succ)).mp (hle.trans ht_le)).trans_eq (zero_mul _)
    have hsum_le : ∑ j : Fin (d + 1), barycentricCoord s hs_aff s_star j ≤ 0 := by
      rw [Fin.sum_univ_succ]
      exact add_nonpos hc0 (Finset.sum_nonpos fun i _ ↦ hci i)
    linarith [sum_barycentricCoord s hs_aff s_star]
  obtain ⟨i_star, _, hi_star⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin d ↦ barycentricCoord s hs_aff s_star i.succ / w i.succ)
  have hc0 : barycentricCoord s hs_aff s_star 0 = t * w 0 :=
    (div_eq_iff (hw_pos 0).ne').mp rfl
  have hi_star_eq : barycentricCoord s hs_aff s_star i_star.succ = t * w i_star.succ :=
    (div_eq_iff (hw_pos i_star.succ).ne').mp (hi_star.symm.trans ht_eq_sup)
  -- Step 3: Replace `s 0` and `s i_star.succ` with `s_star` to drop one vertex.
  let w_new : Fin d → ℝ := fun i ↦
    if i = i_star then 1 / t else w i.succ - barycentricCoord s hs_aff s_star i.succ / t
  let x_new : Fin d → (Fin d → ℝ) := fun i ↦
    if i = i_star then s_star else s i.succ
  refine ⟨w_new, x_new, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [w_new]
    split_ifs with hi
    · exact div_nonneg zero_le_one ht_pos.le
    · have hle : barycentricCoord s hs_aff s_star i.succ / w i.succ ≤ t :=
        ht_eq_sup ▸ Finset.le_sup'
          (fun i : Fin d ↦ barycentricCoord s hs_aff s_star i.succ / w i.succ)
          (Finset.mem_univ i)
      have hmul : barycentricCoord s hs_aff s_star i.succ ≤ t * w i.succ :=
        (div_le_iff₀ (hw_pos i.succ)).mp hle
      have hdiv : barycentricCoord s hs_aff s_star i.succ / t ≤ w i.succ :=
        (div_le_iff₀ ht_pos).mpr (by linarith)
      linarith
  · have hsum_split : ∑ i : Fin d, w_new i =
        (1 / t) + ∑ i ∈ Finset.univ.erase i_star,
          (w i.succ - barycentricCoord s hs_aff s_star i.succ / t) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)]
      simp only [w_new, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
    have hfull_w : ∑ i ∈ Finset.univ.erase i_star, w i.succ = 1 - w 0 - w i_star.succ := by
      have h1 : ∑ i : Fin d, w i.succ = 1 - w 0 := by
        have := hw_sum
        rw [Fin.sum_univ_succ] at this
        linarith
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)] at h1
      linarith
    have hfull_c : ∑ i ∈ Finset.univ.erase i_star, barycentricCoord s hs_aff s_star i.succ =
        1 - t * w 0 - t * w i_star.succ := by
      have h1 : ∑ i : Fin d, barycentricCoord s hs_aff s_star i.succ = 1 - t * w 0 := by
        have := sum_barycentricCoord s hs_aff s_star
        rw [Fin.sum_univ_succ] at this
        linarith
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)] at h1
      linarith
    rw [hsum_split, Finset.sum_sub_distrib, ← Finset.sum_div, hfull_w, hfull_c]
    field_simp [ht_pos.ne']
    ring
  · intro i
    dsimp only [x_new]
    split_ifs
    · exact hs_star_mem
    · exact hs_mem i.succ
  · have hs_star_expand := sum_barycentricCoord_smul_eq s hs_aff s_star
    rw [Fin.sum_univ_succ] at hs_star_expand
    have hsum_new : ∑ i : Fin d, w_new i • x_new i =
        (1 / t) • s_star + ∑ i ∈ Finset.univ.erase i_star,
          (w i.succ - barycentricCoord s hs_aff s_star i.succ / t) • s i.succ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)]
      simp only [w_new, x_new, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
    rw [hsum_new]
    conv_lhs => lhs; rw [← hs_star_expand]
    rw [Fin.sum_univ_succ]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sub_mul]
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ w i.succ * s i.succ k)
      (Finset.mem_univ i_star),
      ← Finset.add_sum_erase Finset.univ
      (fun i : Fin d ↦ barycentricCoord s hs_aff s_star i.succ * s i.succ k)
      (Finset.mem_univ i_star),
      Finset.sum_sub_distrib]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hc0, hi_star_eq]
    field_simp [ht_pos.ne']
    ring

/-- **Fenchel–Eggleston–Carathéodory Theorem** for connected sets: every point `y` in the convex
hull of a connected subset `S ⊆ (Fin d → ℝ)` (`1 ≤ d`) is a convex combination of at most `d`
points of `S`. -/
theorem fenchelEggleston_connected_compact {d : ℕ} (hd : 1 ≤ d) {S : Set (Fin d → ℝ)}
    (hS_conn : IsConnected S) {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ S) :
    ∃ (w : Fin d → ℝ) (x : Fin d → (Fin d → ℝ)),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ∈ S) ∧ ∑ i, w i • x i = y := by
  classical
  -- Step 1: Apply Carathéodory's theorem to obtain an affinely independent convex combination.
  obtain ⟨ι, _, z, w₀, hzS, hz_aff, hw₀_pos, hw₀_sum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hw₀_sum
  have hcard_le : Fintype.card ι ≤ d + 1 := by
    refine hz_aff.card_le_finrank_succ.trans ?_
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1
  -- Step 2: Embed directly if `< d + 1` points suffice, or drop one vertex via connectivity.
  rcases Nat.lt_or_eq_of_le hcard_le with hlt | heq
  · exact convex_comb_fin_of_card_le i₀ (Nat.lt_succ_iff.mp hlt) z
      (fun i ↦ hzS (Set.mem_range_self i)) w₀ hw₀_pos hw₀_sum
  · have hcard_eq : Fintype.card ι = Fintype.card (Fin (d + 1)) := by
      rw [Fintype.card_fin]
      exact heq
    let e : Fin (d + 1) ≃ ι := (Fintype.equivOfCardEq hcard_eq).symm
    let s : Fin (d + 1) → (Fin d → ℝ) := z ∘ e
    let w : Fin (d + 1) → ℝ := w₀ ∘ e
    have hs_aff : AffineIndependent ℝ s := hz_aff.comp_embedding e.toEmbedding
    have hs_mem : ∀ j : Fin (d + 1), s j ∈ S := fun j ↦ hzS (Set.mem_range_self (e j))
    have hw_pos : ∀ j : Fin (d + 1), 0 < w j := fun j ↦ hw₀_pos (e j)
    have hw_sum : ∑ j : Fin (d + 1), w j = 1 := (e.sum_comp w₀).trans hw₀_sum
    have hy_eq : ∑ i : ι, w₀ i • z i = ∑ j : Fin (d + 1), w j • s j :=
      (e.sum_comp fun i ↦ w₀ i • z i).symm
    rw [hy_eq]
    exact fenchelEggleston_reduce_succ hd hS_conn s hs_aff hs_mem w hw_pos hw_sum

end FenchelEggleston

section SupportLemma

private def simplexSet (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p : Z → ℝ | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

private lemma convex_simplexSet (Z : Type*) [Fintype Z] : Convex ℝ (simplexSet Z) := by
  rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ a b ha hb hab
  refine ⟨fun z ↦ add_nonneg (mul_nonneg ha (hp0 z)) (mul_nonneg hb (hq0 z)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp1, hq1, mul_one]
  exact hab

private lemma isConnected_simplexSet (Z : Type*) [Fintype Z] [Nonempty Z] :
    IsConnected (simplexSet Z) := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  classical
  have hne : (simplexSet Z).Nonempty :=
    ⟨fun z ↦ if z = z₀ then 1 else 0,
      ⟨fun z ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩⟩
  exact (convex_simplexSet Z).isConnected hne

private noncomputable def pmfOfSimplex {Z : Type*} [Fintype Z] (p : Z → ℝ)
    (hp : p ∈ simplexSet Z) : PMF Z :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (p z)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hp.1 z, hp.2, ENNReal.ofReal_one]

private lemma toReal_pmfOfSimplex {Z : Type*} [Fintype Z] (p : Z → ℝ)
    (hp : p ∈ simplexSet Z) (z : Z) :
    (pmfOfSimplex p hp z).toReal = p z := by
  rw [pmfOfSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 z)]

private noncomputable def embedSimplex {Z : Type*} [Fintype Z] (k : ℕ)
    (e : Fin ((Fintype.card Z - 1) + 1) ≃ Z) (g : Fin k → (Z → ℝ) → ℝ) (p : Z → ℝ) :
    Fin ((Fintype.card Z - 1) + k) → ℝ :=
  Fin.append
    (fun i : Fin (Fintype.card Z - 1) ↦ p (e i.succ))
    (fun j : Fin k ↦ g j p)

private lemma continuous_embedSimplex {Z : Type*} [Fintype Z] (k : ℕ)
    (e : Fin ((Fintype.card Z - 1) + 1) ≃ Z) (g : Fin k → (Z → ℝ) → ℝ)
    (hg : ∀ j, Continuous (g j)) :
    Continuous (embedSimplex k e g) := by
  rw [continuous_pi_iff]
  intro idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp only [embedSimplex, Fin.append_left]
    exact continuous_apply _
  · simp only [embedSimplex, Fin.append_right]
    exact hg j

private lemma sum_mul_eval_zero {ι Z : Type*} [Fintype ι] [Fintype Z]
    (e : Fin ((Fintype.card Z - 1) + 1) ≃ Z) (α : ι → ℝ) (P : ι → Z → ℝ)
    (hP : ∀ i, ∑ z, P i z = 1) :
    ∑ i : ι, α i * P i (e 0) =
      (∑ i : ι, α i) - ∑ m : Fin (Fintype.card Z - 1), ∑ i : ι, α i * P i (e m.succ) := by
  have h1 : ∀ i : ι, P i (e 0) = 1 - ∑ m : Fin (Fintype.card Z - 1), P i (e m.succ) :=
    fun i ↦ by
      have h := (e.sum_comp (P i)).trans (hP i)
      rw [Fin.sum_univ_succ] at h
      linarith
  simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Support Lemma** (Csiszár–Körner, Lemma 15.4): given a finite mixture `μ : PMF U` of
distributions `Q : U → PMF Z` on a nonempty finite alphabet `Z` and `k` continuous real-valued
functionals `g : Fin k → (Z → ℝ) → ℝ` on the probability simplex with `1 ≤ Fintype.card Z - 1 + k`,
there exist a mixture `μ' : PMF (Fin (Fintype.card Z - 1 + k))` and distributions
`Q' : Fin (Fintype.card Z - 1 + k) → PMF Z` preserving the `Z`-marginal and all `k` expected
functional values. -/
theorem exists_pmf_support_representation {U Z : Type*} [Fintype U] [Fintype Z] [Nonempty Z]
    (μ : PMF U) (Q : U → PMF Z) (k : ℕ) (hd : 1 ≤ (Fintype.card Z - 1) + k)
    (g : Fin k → (Z → ℝ) → ℝ) (hg : ∀ j, Continuous (g j)) :
    ∃ (μ' : PMF (Fin ((Fintype.card Z - 1) + k)))
      (Q' : Fin ((Fintype.card Z - 1) + k) → PMF Z),
      (∀ z : Z, ∑ i, (μ' i).toReal * (Q' i z).toReal = ∑ u, (μ u).toReal * (Q u z).toReal) ∧
      (∀ j : Fin k,
        ∑ i, (μ' i).toReal * g j (fun z ↦ (Q' i z).toReal) =
          ∑ u, (μ u).toReal * g j (fun z ↦ (Q u z).toReal)) := by
  classical
  -- Step 1: Embed the probability simplex continuously into `ℝ^(|Z| - 1 + k)`.
  have hcard_eq : Fintype.card Z = Fintype.card (Fin ((Fintype.card Z - 1) + 1)) := by
    rw [Fintype.card_fin]
    have := Fintype.card_pos (α := Z)
    omega
  let e : Fin ((Fintype.card Z - 1) + 1) ≃ Z := (Fintype.equivOfCardEq hcard_eq).symm
  let Φ : (Z → ℝ) → (Fin ((Fintype.card Z - 1) + k) → ℝ) := embedSimplex k e g
  have hΦ_cont : Continuous Φ := continuous_embedSimplex k e g hg
  let S : Set (Fin ((Fintype.card Z - 1) + k) → ℝ) := Φ '' simplexSet Z
  have hS_conn : IsConnected S :=
    (isConnected_simplexSet Z).image Φ hΦ_cont.continuousOn
  let q : U → (Z → ℝ) := fun u z ↦ (Q u z).toReal
  have hq_mem : ∀ u : U, q u ∈ simplexSet Z := fun u ↦
    ⟨fun _ ↦ ENNReal.toReal_nonneg, (Q u).sum_toReal_eq_one⟩
  -- Step 2: Apply Fenchel–Eggleston–Carathéodory to the mixture image in `convexHull ℝ S`.
  let y : Fin ((Fintype.card Z - 1) + k) → ℝ := ∑ u : U, (μ u).toReal • Φ (q u)
  have hy_mem : y ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun _ _ ↦ ENNReal.toReal_nonneg) μ.sum_toReal_eq_one
      fun u _ ↦ subset_convexHull ℝ S ⟨q u, hq_mem u, rfl⟩
  obtain ⟨w, x, hw_nn, hw_sum, hx_mem, hx_comb⟩ :=
    fenchelEggleston_connected_compact hd hS_conn hy_mem
  have hchoose : ∀ i : Fin ((Fintype.card Z - 1) + k), ∃ p ∈ simplexSet Z, Φ p = x i :=
    fun i ↦ hx_mem i
  choose p hp_mem hp_eq using hchoose
  -- Step 3: Reconstruct `μ'` and `Q'` and verify the marginal and functional constraints.
  let μ' : PMF (Fin ((Fintype.card Z - 1) + k)) :=
    PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum, ENNReal.ofReal_one]
  let Q' : Fin ((Fintype.card Z - 1) + k) → PMF Z := fun i ↦ pmfOfSimplex (p i) (hp_mem i)
  have hμ'_toReal : ∀ i : Fin ((Fintype.card Z - 1) + k), (μ' i).toReal = w i := fun i ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn i)]
  have hQ'_toReal : ∀ (i : Fin ((Fintype.card Z - 1) + k)) (z : Z), (Q' i z).toReal = p i z :=
    fun i z ↦ toReal_pmfOfSimplex (p i) (hp_mem i) z
  have hcoord_eq : ∀ idx : Fin ((Fintype.card Z - 1) + k),
      ∑ i : Fin ((Fintype.card Z - 1) + k), w i * Φ (p i) idx =
        ∑ u : U, (μ u).toReal * Φ (q u) idx := fun idx ↦ by
    have h1 := congrFun hx_comb idx
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simpa only [hp_eq] using h1
  have hmarg_succ : ∀ m : Fin (Fintype.card Z - 1),
      ∑ i : Fin ((Fintype.card Z - 1) + k), (μ' i).toReal * (Q' i (e m.succ)).toReal =
        ∑ u : U, (μ u).toReal * (Q u (e m.succ)).toReal :=
    fun m ↦ by
      simp only [hμ'_toReal, hQ'_toReal]
      have h := hcoord_eq (Fin.castAdd k m)
      simp only [Φ, embedSimplex, Fin.append_left, q] at h
      exact h
  refine ⟨μ', Q', fun z ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨idx, rfl⟩ := e.surjective z
    refine Fin.cases ?_ (fun m ↦ hmarg_succ m) idx
    rw [sum_mul_eval_zero e (fun i ↦ (μ' i).toReal) (fun i z ↦ (Q' i z).toReal)
        (fun i ↦ (Q' i).sum_toReal_eq_one),
      sum_mul_eval_zero e (fun u ↦ (μ u).toReal) (fun u z ↦ (Q u z).toReal)
        (fun u ↦ (Q u).sum_toReal_eq_one),
      μ'.sum_toReal_eq_one, μ.sum_toReal_eq_one]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ hmarg_succ m
  · simp only [hμ'_toReal, hQ'_toReal]
    have h := hcoord_eq (Fin.natAdd (Fintype.card Z - 1) j)
    simp only [Φ, embedSimplex, Fin.append_right, q] at h
    exact h

private lemma toReal_map_fst_prod {U Z : Type*} [Finite U] [Fintype Z]
    (P : PMF (U × Z)) (u : U) :
    (P.map Prod.fst u).toReal = ∑ z : Z, (P (u, z)).toReal := by
  classical
  have : Fintype U := Fintype.ofFinite U
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (s := Finset.univ) fun b _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top P b; exact ENNReal.zero_ne_top],
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'
    simp [Ne.symm hu']
  · intro h
    exact absurd (Finset.mem_univ u) h

private lemma toReal_map_snd_prod {U Z : Type*} [Fintype U] [Finite Z]
    (P : PMF (U × Z)) (z : Z) :
    (P.map Prod.snd z).toReal = ∑ u : U, (P (u, z)).toReal := by
  classical
  have : Fintype Z := Fintype.ofFinite Z
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (s := Finset.univ) fun b _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top P b; exact ENNReal.zero_ne_top],
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'
    simp [hz'.symm]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- **Joint PMF Support Lemma** (Csiszár–Körner, Lemma 15.4): given a joint distribution
`P : PMF (U × Z)` on finite alphabets with `Nonempty Z` and `k` continuous real-valued
functionals `g : Fin k → (Z → ℝ) → ℝ` on the probability simplex with `1 ≤ Fintype.card Z - 1 + k`,
there exists a joint distribution `P' : PMF (Fin (Fintype.card Z - 1 + k) × Z)` having the same
`Z`-marginal and preserving the conditional expectations `𝔼[g j (P_{Z | U}(· | U))]`. -/
theorem exists_joint_pmf_support_representation {U Z : Type*} [Fintype U] [Fintype Z] [Nonempty Z]
    (P : PMF (U × Z)) (k : ℕ) (hd : 1 ≤ (Fintype.card Z - 1) + k)
    (g : Fin k → (Z → ℝ) → ℝ) (hg : ∀ j, Continuous (g j)) :
    ∃ (P' : PMF (Fin ((Fintype.card Z - 1) + k) × Z)),
      P'.map Prod.snd = P.map Prod.snd ∧
      ∀ j : Fin k,
        ∑ i, (P'.map Prod.fst i).toReal *
            g j (fun z ↦ if (P'.map Prod.fst i).toReal = 0 then 0 else
              (P' (i, z)).toReal / (P'.map Prod.fst i).toReal) =
          ∑ u, (P.map Prod.fst u).toReal *
            g j (fun z ↦ if (P.map Prod.fst u).toReal = 0 then 0 else
              (P (u, z)).toReal / (P.map Prod.fst u).toReal) := by
  classical
  -- Step 1: Disintegrate `P` into `μ = P.map Prod.fst` and conditional distributions `Q`.
  let μ : PMF U := P.map Prod.fst
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hQ_sum : ∀ u : U,
      ∑ z : Z, ENNReal.ofReal (if (μ u).toReal = 0 then if z = z₀ then 1 else 0 else
        (P (u, z)).toReal / (μ u).toReal) = 1 := fun u ↦ by
    by_cases hu : (μ u).toReal = 0
    · simp only [hu, ↓reduceIte]
      rw [Finset.sum_eq_single z₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · simp only [hu, ↓reduceIte]
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ div_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg, ← Finset.sum_div, ← toReal_map_fst_prod P u, div_self hu,
        ENNReal.ofReal_one]
  let Q : U → PMF Z := fun u ↦ PMF.ofFintype
    (fun z ↦ ENNReal.ofReal (if (μ u).toReal = 0 then if z = z₀ then 1 else 0 else
      (P (u, z)).toReal / (μ u).toReal))
    (hQ_sum u)
  have hQ_toReal : ∀ (u : U) (z : Z),
      (Q u z).toReal = if (μ u).toReal = 0 then if z = z₀ then 1 else 0 else
        (P (u, z)).toReal / (μ u).toReal := fun u z ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
    split_ifs <;> positivity
  -- Step 2: Apply the mixture Support Lemma and assemble the reduced joint PMF `P'`.
  obtain ⟨μ', Q', hmarg_eq, hg_eq⟩ := exists_pmf_support_representation μ Q k hd g hg
  let P' : PMF (Fin ((Fintype.card Z - 1) + k) × Z) :=
    μ'.bind fun i ↦ (Q' i).map fun z ↦ (i, z)
  have hP'_apply : ∀ (i : Fin ((Fintype.card Z - 1) + k)) (z : Z),
      P' (i, z) = μ' i * Q' i z := fun i z ↦ by
    rw [PMF.bind_apply, tsum_eq_single i]
    · simp [PMF.map_apply]
    · intro i' hi'
      simp [PMF.map_apply, hi'.symm]
  have hP'_fst : P'.map Prod.fst = μ' := by
    ext i
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      simp_rw [hP'_apply, ← Finset.mul_sum]
      rw [← tsum_fintype (L := SummationFilter.unconditional Z), (Q' i).tsum_coe, mul_one]
    · intro i' _ hi'; simp [hi'.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Step 3: Verify `Z`-marginal equality and conditional expectation preservation.
  have hP'_snd : P'.map Prod.snd = P.map Prod.snd := by
    ext z
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    have h_lhs : ((P'.map Prod.snd) z).toReal =
        ∑ i : Fin ((Fintype.card Z - 1) + k), (μ' i).toReal * (Q' i z).toReal := by
      rw [toReal_map_snd_prod]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hP'_apply, ENNReal.toReal_mul]
    have h_rhs : ((P.map Prod.snd) z).toReal =
        ∑ u : U, (μ u).toReal * (Q u z).toReal := by
      rw [toReal_map_snd_prod]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hQ_toReal]
      by_cases hu : (μ u).toReal = 0
      · have hp0 : (P (u, z)).toReal = 0 := by
          have hle : (P (u, z)).toReal ≤ (μ u).toReal := by
            rw [toReal_map_fst_prod]
            exact Finset.single_le_sum (f := fun z ↦ (P (u, z)).toReal)
              (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ z)
          linarith [ENNReal.toReal_nonneg (a := P (u, z))]
        simp [hu, hp0]
      · simp [hu, mul_div_cancel₀ _ hu]
    rw [h_lhs, h_rhs, hmarg_eq z]
  refine ⟨P', hP'_snd, fun j ↦ ?_⟩
  have h_lhs :
      ∑ i : Fin ((Fintype.card Z - 1) + k), (P'.map Prod.fst i).toReal *
          g j (fun z ↦ if (P'.map Prod.fst i).toReal = 0 then 0 else
            (P' (i, z)).toReal / (P'.map Prod.fst i).toReal) =
        ∑ i : Fin ((Fintype.card Z - 1) + k), (μ' i).toReal * g j (fun z ↦ (Q' i z).toReal) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP'_fst]
    by_cases hi : (μ' i).toReal = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, hP'_apply, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hi]
  have h_rhs :
      ∑ u : U, (P.map Prod.fst u).toReal *
          g j (fun z ↦ if (P.map Prod.fst u).toReal = 0 then 0 else
            (P (u, z)).toReal / (P.map Prod.fst u).toReal) =
        ∑ u : U, (μ u).toReal * g j (fun z ↦ (Q u z).toReal) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : (P.map Prod.fst u).toReal = 0
    · simp only [hu, zero_mul]
      change 0 = (P.map Prod.fst u).toReal * _
      rw [hu, zero_mul]
    · simp only [hu, ↓reduceIte]
      congr 2
      ext z
      rw [hQ_toReal]
      exact (ite_eq_right hu).symm
  rw [h_lhs, h_rhs, hg_eq j]

end SupportLemma

end PaperLib.InformationTheory
