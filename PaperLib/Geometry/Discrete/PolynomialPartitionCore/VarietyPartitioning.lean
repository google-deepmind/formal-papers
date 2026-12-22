/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import PaperLib.Geometry.RealAlgebraic.MilnorThom
import PaperLib.Geometry.RealAlgebraic.VarietyComponents
import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.Topology.BorsukUlam.ProductSphere
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Sequences
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.ConnectedComponents

/-!
# Guth's Polynomial Partitioning Theorem for Real Algebraic Varieties

This module formalizes Guth's polynomial partitioning theorem for bounded-degree real algebraic
varieties of dimension at most `k` in `ℝ^d`
(`PaperLib.MvPolynomial.guth_variety_polynomial_partitioning`, Theorem 0.3 of Guth 2015), together
with its component-quotient and Milnor–Thom corollaries and base-case and hypothesis-sharpness
theorems under standard Lean axioms.

## Main declarations

- `PaperLib.MvPolynomial.guth_variety_polynomial_partitioning`: Guth's polynomial partitioning
  theorem (Guth 2015, Theorem 0.3) bounding per-component variety incidences by
  `C₁ * Γ.card / D ^ (d - k)`.
- `PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_connectedComponents`:
  component-quotient form.
- `PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound`: combined
  with the Milnor–Thom component bound `2 * 3 ^ d * D ^ d`.
- `PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_eq_dim`,
  `PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_fin_zero`: base cases `k = d` and
  `d = 0`.
- `PaperLib.MvPolynomial.not_guth_variety_partitioning_deg_zero`,
  `PaperLib.MvPolynomial.not_guth_variety_partitioning_higher_dim`,
  `PaperLib.MvPolynomial.eval_ne_zero_eq_empty_of_eq_zero`: sharpness of `1 ≤ D`, `dim V ≤ k`,
  and `P ≠ 0`.

## References

- L. Guth (2015), *Polynomial partitioning for a set of varieties*, Mathematical Proceedings of
  the Cambridge Philosophical Society 159, 459–469, `doi:10.1017/s0305004115000468`.
- L. Guth (2016), *Polynomial Methods in Combinatorics*, American Mathematical Society,
  `doi:10.1090/ulect/064`.
- J. Matoušek (2002), *Lectures on Discrete Geometry*, Springer,
  `doi:10.1007/978-1-4613-0039-7`.
- L. Guth and N. H. Katz (2015), *On the Erdős distinct distances problem in the plane*, Annals
  of Mathematics 181, 155–190, `doi:10.4007/annals.2015.181.1.2`.
- H. Kaplan, J. Matoušek, and M. Sharir (2012), *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete & Computational Geometry
  48, 499–517, `doi:10.1007/s00454-012-9443-3`.
* Conrad Crowley, Marco Vitturi, *A conditional bound on sphere tangencies in all dimensions*,
  arXiv:2301.06414 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### 1. Multi-Sphere Walsh Balance and Guth's Variety Partitioning Theorem -/

section GuthPartitioningHelpers

private instance instFirstCountableAntipodalSphere (n : ℕ) :
    FirstCountableTopology (AntipodalSphere n) :=
  inferInstanceAs (FirstCountableTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma totalDegree_finset_sum_le {α R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial α R) (B : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self _ _))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_finset_prod_le {α R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial α R) (δ : ι → ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ δ i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
        (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private noncomputable def r2 (d : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))

private lemma one_lt_r2 {d : ℕ} (hd : 1 ≤ d) : 1 < r2 d := by
  have _hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  exact Real.one_lt_rpow (by norm_num) (by positivity)

private lemma r2_le_two {d : ℕ} (hd : 1 ≤ d) : r2 d ≤ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
  calc r2 d ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = 2 := Real.rpow_one 2

private lemma r2_pow_d {d : ℕ} (hd : 1 ≤ d) : (r2 d) ^ d = 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  dsimp [r2]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_ne,
    Real.rpow_one]

private lemma r2_pow_mul_d {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((r2 d) ^ n) ^ d = (2 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, r2_pow_d hd]

private noncomputable def scaleConst (d : ℕ) : ℝ :=
  if d = 0 then 1 else 4 * (d : ℝ) / (r2 d - 1)

private lemma four_le_scaleConst {d : ℕ} (hd : 1 ≤ d) : 4 ≤ scaleConst d := by
  have hd_ne : d ≠ 0 := by omega
  have hr_gt := one_lt_r2 hd
  have hr_le := r2_le_two hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [scaleConst, hd_ne, ↓reduceIte]
  rw [le_div_iff₀ (sub_pos.mpr hr_gt)]
  linarith

private noncomputable def guthConst (d e : ℕ) : ℝ :=
  max 1 (4 * (varietyPosComponentConst d e : ℝ) * (2 * scaleConst d) ^ d)

private lemma one_le_guthConst (d e : ℕ) : 1 ≤ guthConst d e := le_max_left _ _

private lemma exists_dyadic_scale {d D : ℕ} (hd : 1 ≤ d)
    (hD_big : 2 * scaleConst d ≤ (D : ℝ)) :
    ∃ S : ℕ, 1 ≤ S ∧ scaleConst d * (r2 d) ^ S ≤ (D : ℝ) ∧
      (D : ℝ) ^ d ≤ 2 * (scaleConst d) ^ d * (2 : ℝ) ^ S := by
  classical
  have hr_gt := one_lt_r2 hd
  have hr_le := r2_le_two hd
  have hA_pos : 0 < scaleConst d := lt_of_lt_of_le (by norm_num) (four_le_scaleConst hd)
  have hex : ∃ n : ℕ, (D : ℝ) < scaleConst d * (r2 d) ^ (n + 1) := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt hr_gt).eventually
      (Filter.eventually_gt_atTop ((D : ℝ) / scaleConst d))
    obtain ⟨n₀, hn₀⟩ := ht.exists
    refine ⟨n₀, ?_⟩
    have h1 : (D : ℝ) < scaleConst d * (r2 d) ^ n₀ := by
      rw [mul_comm]; exact (div_lt_iff₀ hA_pos).mp hn₀
    have h2 : (r2 d) ^ n₀ ≤ (r2 d) ^ (n₀ + 1) :=
      pow_le_pow_right₀ hr_gt.le (Nat.le_succ n₀)
    exact h1.trans_le (mul_le_mul_of_nonneg_left h2 hA_pos.le)
  let S : ℕ := Nat.find hex
  have hS_spec : (D : ℝ) < scaleConst d * (r2 d) ^ (S + 1) := Nat.find_spec hex
  have hS_pos : 1 ≤ S := by
    by_contra h0; rw [show S = 0 by omega, zero_add, pow_one] at hS_spec; nlinarith
  have hS_low : scaleConst d * (r2 d) ^ S ≤ (D : ℝ) := by
    have hmin := Nat.find_min hex (show S - 1 < S by omega)
    rw [show S - 1 + 1 = S by omega] at hmin; exact not_lt.mp hmin
  have hD_pow : (D : ℝ) ^ d ≤ 2 * (scaleConst d) ^ d * (2 : ℝ) ^ S := by
    have hdiv : (D : ℝ) / scaleConst d ≤ r2 d * (r2 d) ^ S := by
      rw [div_le_iff₀ hA_pos]
      have heq : scaleConst d * (r2 d) ^ (S + 1) = scaleConst d * (r2 d * (r2 d) ^ S) := by
        rw [pow_succ']
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hdiv d
    rw [div_pow, mul_pow, r2_pow_d hd, r2_pow_mul_d hd S, div_le_iff₀ (pow_pos hA_pos d)] at hpow
    linarith
  exact ⟨S, hS_pos, hS_low, hD_pow⟩

private noncomputable def coordDeg (d j : ℕ) : ℕ := Nat.ceil ((r2 d) ^ (j + 1))

private lemma card_box_ge_sphere {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    2 ^ j + 1 ≤ (coordDeg d j + 1) ^ d := by
  have hr_pos : 0 ≤ (r2 d) ^ (j + 1) := pow_nonneg (zero_le_one.trans (one_lt_r2 hd).le) (j + 1)
  have hceil : (r2 d) ^ (j + 1) ≤ (coordDeg d j : ℝ) := Nat.le_ceil _
  have hpow_r : (2 : ℝ) ^ (j + 1) ≤ (coordDeg d j : ℝ) ^ d := by
    rw [← r2_pow_mul_d hd (j + 1)]
    exact pow_le_pow_left₀ hr_pos hceil d
  have hpow_n : 2 ^ (j + 1) ≤ (coordDeg d j) ^ d := by exact_mod_cast hpow_r
  have h2j : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  exact h2j.trans (hpow_n.trans (Nat.pow_le_pow_left (Nat.le_succ _) d))

private lemma exists_expEmb {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    ∃ emb : Fin (2 ^ j + 1) ↪ (Fin d →₀ ℕ),
      ∀ c : Fin (2 ^ j + 1), (emb c).sum (fun _ a ↦ a) ≤ d * coordDeg d j := by
  let eBox : Fin ((coordDeg d j + 1) ^ d) ≃ (Fin d → Fin (coordDeg d j + 1)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let emb : Fin (2 ^ j + 1) ↪ (Fin d →₀ ℕ) :=
    { toFun := fun c ↦
        Finsupp.equivFunOnFinite.symm
          (fun i : Fin d ↦ (eBox (Fin.castLE (card_box_ge_sphere hd j) c) i).val)
      inj' := fun c₁ c₂ hEq ↦ by
        have heBox_eq :
            eBox (Fin.castLE (card_box_ge_sphere hd j) c₁) =
              eBox (Fin.castLE (card_box_ge_sphere hd j) c₂) :=
          _root_.funext fun i ↦ Fin.ext (by simpa using DFunLike.congr_fun hEq i)
        exact Fin.castLE_injective _ (eBox.injective heBox_eq) }
  refine ⟨emb, fun c ↦ ?_⟩
  have hsum : (emb c).sum (fun _ a ↦ a) =
      ∑ i : Fin d, (eBox (Fin.castLE (card_box_ge_sphere hd j) c) i).val := by
    rw [Finsupp.sum_fintype (emb c) (fun _ a ↦ a) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Finsupp.equivFunOnFinite.symm
      (fun k : Fin d ↦ (eBox (Fin.castLE (card_box_ge_sphere hd j) c) k).val)) i = _
    simp
  rw [hsum]
  calc ∑ i : Fin d, (eBox (Fin.castLE (card_box_ge_sphere hd j) c) i).val
      ≤ ∑ _ : Fin d, coordDeg d j :=
        Finset.sum_le_sum fun i _ ↦
          Nat.lt_succ_iff.mp (eBox (Fin.castLE (card_box_ge_sphere hd j) c) i).isLt
    _ = d * coordDeg d j := by simp

private noncomputable def expEmb {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Fin (2 ^ j + 1) ↪ (Fin d →₀ ℕ) :=
  (exists_expEmb hd j).choose

private lemma expEmb_sum_le {d : ℕ} (hd : 1 ≤ d) (j : ℕ) (c : Fin (2 ^ j + 1)) :
    (expEmb hd j c).sum (fun _ a ↦ a) ≤ d * coordDeg d j :=
  (exists_expEmb hd j).choose_spec c

private noncomputable def polyOf {d : ℕ} (hd : 1 ≤ d) (j : ℕ)
    (u : AntipodalSphere (2 ^ j + 1)) : MvPolynomial (Fin d) ℝ :=
  ∑ c : Fin (2 ^ j + 1), monomial (expEmb hd j c) (u.val c)

private lemma coeff_polyOf_expEmb {d : ℕ} (hd : 1 ≤ d) (j : ℕ)
    (u : AntipodalSphere (2 ^ j + 1)) (c : Fin (2 ^ j + 1)) :
    (polyOf hd j u).coeff (expEmb hd j c) = u.val c := by
  rw [polyOf, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [hc'.symm]
  · intro hc
    exact (hc (Finset.mem_univ c)).elim

private lemma polyOf_ne_zero {d : ℕ} (hd : 1 ≤ d) (j : ℕ)
    (u : AntipodalSphere (2 ^ j + 1)) : polyOf hd j u ≠ 0 := by
  intro h0
  have hu0 : ∀ c : Fin (2 ^ j + 1), u.val c = 0 := fun c ↦ by
    have hc := congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ p.coeff (expEmb hd j c)) h0
    simpa [coeff_polyOf_expEmb hd j u c] using hc
  have hsum := AntipodalSphere.sum_sq_val u
  simp only [hu0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsum
  norm_num at hsum

private lemma totalDegree_polyOf_le {d : ℕ} (hd : 1 ≤ d) (j : ℕ)
    (u : AntipodalSphere (2 ^ j + 1)) :
    (polyOf hd j u).totalDegree ≤ d * coordDeg d j := by
  refine totalDegree_finset_sum_le Finset.univ _ _ fun c _ ↦ ?_
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (expEmb_sum_le hd j c)

private lemma eval_polyOf_smul {d : ℕ} (hd : 1 ≤ d) (j : ℕ) (b : Bool)
    (u : AntipodalSphere (2 ^ j + 1)) (y : Fin d → ℝ) :
    eval y (polyOf hd j (AntipodalSphere.boolToZMod2 b • u)) =
      (if b then (-1 : ℝ) else 1) * eval y (polyOf hd j u) := by
  simp only [polyOf, map_sum, eval_monomial, AntipodalSphere.val_smul_apply,
    AntipodalSphere.zmod2Sign_boolToZMod2, Finset.mul_sum, mul_assoc]

private lemma sum_factor_degrees_le {d S D : ℕ} (hd : 1 ≤ d)
    (hS_low : scaleConst d * (r2 d) ^ S ≤ (D : ℝ)) :
    (∑ j : Fin S, d * coordDeg d j.val) ≤ D := by
  have hd_ne : d ≠ 0 := by omega
  have hr_gt := one_lt_r2 hd
  have hr_le := r2_le_two hd
  have hsub_pos : 0 < r2 d - 1 := sub_pos.mpr hr_gt
  have hterm_le : ∀ j : ℕ, ((d * coordDeg d j : ℕ) : ℝ) ≤
      2 * (d : ℝ) * r2 d * (r2 d) ^ j := fun j ↦ by
    have hr_ge1 : 1 ≤ (r2 d) ^ (j + 1) := one_le_pow₀ hr_gt.le
    have hceil_lt : (coordDeg d j : ℝ) < (r2 d) ^ (j + 1) + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hr_ge1)
    have hceil_le : (coordDeg d j : ℝ) ≤ 2 * (r2 d) ^ (j + 1) := by linarith
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc ((d * coordDeg d j : ℕ) : ℝ) = (d : ℝ) * (coordDeg d j : ℝ) := by push_cast; ring
      _ ≤ (d : ℝ) * (2 * (r2 d) ^ (j + 1)) := mul_le_mul_of_nonneg_left hceil_le hd_nn
      _ = 2 * (d : ℝ) * r2 d * (r2 d) ^ j := by rw [pow_succ']; ring
  have hsum_r : ((∑ j : Fin S, d * coordDeg d j.val : ℕ) : ℝ) ≤ (D : ℝ) := by
    rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j ↦ ((d * coordDeg d j : ℕ) : ℝ))]
    calc ∑ j ∈ Finset.range S, ((d * coordDeg d j : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.range S, (2 * (d : ℝ) * r2 d * (r2 d) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = 2 * (d : ℝ) * r2 d * (∑ j ∈ Finset.range S, (r2 d) ^ j) := by
          rw [← Finset.mul_sum]
      _ = 2 * (d : ℝ) * r2 d * (((r2 d) ^ S - 1) / (r2 d - 1)) := by
          rw [geom_sum_eq (ne_of_gt hr_gt) S]
      _ ≤ 4 * (d : ℝ) * ((r2 d) ^ S / (r2 d - 1)) := by
          have h1 : 2 * (d : ℝ) * r2 d ≤ 4 * (d : ℝ) := by
            have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
          have h2 : ((r2 d) ^ S - 1) / (r2 d - 1) ≤ (r2 d) ^ S / (r2 d - 1) :=
            div_le_div_of_nonneg_right (by linarith) hsub_pos.le
          have h3 : 0 ≤ ((r2 d) ^ S - 1) / (r2 d - 1) :=
            div_nonneg (sub_nonneg.mpr (one_le_pow₀ hr_gt.le)) hsub_pos.le
          exact mul_le_mul h1 h2 h3 (by positivity)
      _ = scaleConst d * (r2 d) ^ S := by
          simp only [scaleConst, hd_ne, ↓reduceIte]; ring
      _ ≤ (D : ℝ) := hS_low
  exact_mod_cast hsum_r

private abbrev SphereProd (S : ℕ) : Type := ∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1)

private noncomputable def prodPoly {d S : ℕ} (hd : 1 ≤ d) (x : SphereProd S) :
    MvPolynomial (Fin d) ℝ :=
  ∏ j : Fin S, polyOf hd j.val (x j)

private lemma prodPoly_ne_zero {d S : ℕ} (hd : 1 ≤ d) (x : SphereProd S) :
    prodPoly hd x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ polyOf_ne_zero hd j.val (x j)

private lemma totalDegree_prodPoly_le {d S D : ℕ} (hd : 1 ≤ d)
    (hS_low : scaleConst d * (r2 d) ^ S ≤ (D : ℝ)) (x : SphereProd S) :
    (prodPoly hd x).totalDegree ≤ D :=
  (totalDegree_finset_prod_le Finset.univ _ (fun j : Fin S ↦ d * coordDeg d j.val)
    fun j _ ↦ totalDegree_polyOf_le hd j.val (x j)).trans (sum_factor_degrees_le hd hS_low)

private def signCell {d S : ℕ} (hd : 1 ≤ d) (x : SphereProd S) (σ : Fin S → Bool) :
    Set (Fin d → ℝ) :=
  {y | ∀ j : Fin S, 0 < (if σ j then (-1 : ℝ) else 1) * eval y (polyOf hd j.val (x j))}

private noncomputable def signVecOf {d S : ℕ} (hd : 1 ≤ d) (x : SphereProd S)
    (y : Fin d → ℝ) : Fin S → Bool :=
  fun j ↦ decide (eval y (polyOf hd j.val (x j)) < 0)

private lemma eval_prodPoly_ne_zero_and_signVecOf_eq {d S : ℕ} (hd : 1 ≤ d)
    (x : SphereProd S) {σ : Fin S → Bool} {y : Fin d → ℝ}
    (hy : y ∈ signCell hd x σ) :
    eval y (prodPoly hd x) ≠ 0 ∧ signVecOf hd x y = σ := by
  constructor
  · rw [prodPoly, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ hj0 ↦ ?_
    have hj := hy j
    rw [hj0, mul_zero] at hj
    exact lt_irrefl 0 hj
  · ext j
    have hj := hy j
    dsimp [signVecOf]
    cases hσ : σ j
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte, one_mul] at hj
      simp [not_lt.mpr hj.le]
    · simp only [hσ, ↓reduceIte, neg_one_mul, neg_pos] at hj
      simp [hj]

private lemma mem_signCell_signVecOf {d S : ℕ} (hd : 1 ≤ d) (x : SphereProd S)
    {y : Fin d → ℝ} (hy : eval y (prodPoly hd x) ≠ 0) :
    y ∈ signCell hd x (signVecOf hd x y) := by
  intro j
  rw [prodPoly, map_prod] at hy
  have hj_ne : eval y (polyOf hd j.val (x j)) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hy) j (Finset.mem_univ j)
  dsimp [signVecOf]
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · simp [hlt]
  · simp [not_lt.mpr hgt.le, hgt]

private lemma continuous_signVecOf_compl {d S : ℕ} (hd : 1 ≤ d) (x : SphereProd S) :
    Continuous (fun z : ↥{y : Fin d → ℝ | eval y (prodPoly hd x) ≠ 0} ↦
      signVecOf hd x z.val) := by
  refine continuous_pi fun j ↦ continuous_def.mpr fun U _ ↦ ?_
  have hj_ne : ∀ z : ↥{y : Fin d → ℝ | eval y (prodPoly hd x) ≠ 0},
      eval z.val (polyOf hd j.val (x j)) ≠ 0 := fun z ↦ by
    have hz : eval z.val (∏ i : Fin S, polyOf hd i.val (x i)) ≠ 0 := z.property
    rw [map_prod] at hz
    exact (Finset.prod_ne_zero_iff.mp hz) j (Finset.mem_univ j)
  have hcont_j : Continuous (fun z : ↥{y : Fin d → ℝ | eval y (prodPoly hd x) ≠ 0} ↦
      eval z.val (polyOf hd j.val (x j))) :=
    (MvPolynomial.continuous_eval (polyOf hd j.val (x j))).comp continuous_subtypeVal
  by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
  · convert isOpen_univ using 1
    ext z; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    cases signVecOf hd x z.val j <;> assumption
  · convert isOpen_lt hcont_j (continuous_const (y := (0 : ℝ))) using 1
    ext z; simp only [Set.mem_preimage, signVecOf, Set.mem_ofPred_eq]
    by_cases hlt : eval z.val (polyOf hd j.val (x j)) < 0 <;> simp [hlt, ht, hf]
  · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hcont_j using 1
    ext z
    simp only [Set.mem_preimage, signVecOf, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne (hj_ne z) with hlt | hgt
    · simp only [decide_eq_true hlt, ht, false_iff, not_lt]; exact hlt.le
    · simp only [decide_eq_false (not_lt.mpr hgt.le), hf, true_iff]; exact hgt
  · convert isOpen_empty using 1
    ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    cases signVecOf hd x z.val j <;> assumption

private lemma finite_connectedComponents_zeroLocus_inter_ne_zero {d r : ℕ}
    (f : Fin r → MvPolynomial (Fin d) ℝ) (P : MvPolynomial (Fin d) ℝ) :
    Finite (ConnectedComponents ↥(TauCeti.affineZeroLocus f ∩ {y | eval y P ≠ 0})) := by
  let S_ne := TauCeti.affineZeroLocus f ∩ {y : Fin d → ℝ | eval y P ≠ 0}
  let F_sq : MvPolynomial (Fin d) ℝ := ∑ i : Fin r, f i ^ 2
  have hV_eq : TauCeti.affineZeroLocus f = {y : Fin d → ℝ | eval y F_sq = 0} := by
    ext y; rw [TauCeti.mem_affineZeroLocus]
    simp only [F_sq, map_sum, map_pow, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp
  have hSne_sa : TauCeti.IsSemialgebraic S_ne := by
    change TauCeti.IsSemialgebraic (TauCeti.affineZeroLocus f ∩ {y : Fin d → ℝ | eval y P ≠ 0})
    rw [hV_eq]
    exact (TauCeti.isSemialgebraic_eval_eq_zero F_sq).inter
      (TauCeti.isSemialgebraic_eval_ne_zero P)
  let j_cc : ConnectedComponents ↥S_ne → Set (Fin d → ℝ) :=
    fun C ↦ connectedComponentIn S_ne (Quotient.out C).val
  have hj_inj : Function.Injective j_cc := fun C₁ C₂ hEq ↦ by
    have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out C₁).property (Quotient.out C₂).property).mpr hEq
    exact (Quotient.out_eq' C₁).symm.trans (h.trans (Quotient.out_eq' C₂))
  exact (Set.finite_range_iff hj_inj).mp <| hSne_sa.finite_image_connectedComponentIn.subset <|
    by rintro _ ⟨C, rfl⟩; exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩

private lemma isConnected_subset_signCell {d S : ℕ} (hd : 1 ≤ d) (x : SphereProd S)
    {K : Set (Fin d → ℝ)} (hK_conn : IsConnected K)
    (hK_sub : K ⊆ {y : Fin d → ℝ | eval y (prodPoly hd x) ≠ 0}) :
    ∃ σ₀ : Fin S → Bool, K ⊆ signCell hd x σ₀ := by
  obtain ⟨y₀, hy₀⟩ := hK_conn.1
  let σ₀ := signVecOf hd x y₀
  refine ⟨σ₀, fun y hy ↦ ?_⟩
  let incl : K → ↥{z : Fin d → ℝ | eval z (prodPoly hd x) ≠ 0} :=
    fun z ↦ ⟨z.val, hK_sub z.property⟩
  have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtypeVal _
  have himg_pre : IsPreconnected ((fun z : K ↦ signVecOf hd x z.val) '' Set.univ) :=
    (isPreconnected_iff_preconnectedSpace.mp hK_conn.2).isPreconnected_univ.image _
      ((continuous_signVecOf_compl hd x).comp hincl_cont).continuousOn
  have hsub := himg_pre.subsingleton
  have hEq : signVecOf hd x y = σ₀ :=
    hsub ⟨⟨y, hy⟩, trivial, rfl⟩ ⟨⟨y₀, hy₀⟩, trivial, rfl⟩
  exact hEq ▸ mem_signCell_signVecOf hd x (hK_sub hy)

private lemma card_active_signCells_le {d r e k S D : ℕ} (hd : 1 ≤ d) (hk : k ≤ d)
    (f : Fin r → MvPolynomial (Fin d) ℝ) (hf_deg : ∀ i, (f i).totalDegree ≤ e)
    (hV_dim : TauCeti.semialgebraicDim (TauCeti.affineZeroLocus f) ≤ (k : WithBot ℕ∞))
    (hD : 1 ≤ D) (hS_low : scaleConst d * (r2 d) ^ S ≤ (D : ℝ)) (x : SphereProd S)
    (act : Finset (Fin S → Bool))
    (hact : ∀ σ ∈ act, (TauCeti.affineZeroLocus f ∩ signCell hd x σ).Nonempty) :
    act.card ≤ 2 * varietyPosComponentConst d e * D ^ k := by
  let S_ne := TauCeti.affineZeroLocus f ∩ {y : Fin d → ℝ | eval y (prodPoly hd x) ≠ 0}
  let e_fin : Fin act.card ≃ ↥act :=
    (@Fintype.equivFinOfCardEq ↥act (Finset.fintypeCoeSort act) act.card
      (Fintype.card_coe act)).symm
  choose y_of hyV hy_cell using fun i : Fin act.card ↦ hact (e_fin i).val (e_fin i).property
  have hy_ne : ∀ i : Fin act.card, eval (y_of i) (prodPoly hd x) ≠ 0 :=
    fun i ↦ (eval_prodPoly_ne_zero_and_signVecOf_eq hd x (hy_cell i)).1
  have hvec : ∀ i : Fin act.card, signVecOf hd x (y_of i) = (e_fin i).val :=
    fun i ↦ (eval_prodPoly_ne_zero_and_signVecOf_eq hd x (hy_cell i)).2
  let wit : Fin act.card → ConnectedComponents ↥S_ne :=
    fun i ↦ ConnectedComponents.mk ⟨y_of i, hyV i, hy_ne i⟩
  have hwit_inj : Function.Injective wit := fun i₁ i₂ hEq ↦ by
    have hcc := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (F := S_ne) (a := y_of i₁) (b := y_of i₂) ⟨hyV i₁, hy_ne i₁⟩ ⟨hyV i₂, hy_ne i₂⟩).mp hEq
    let C := connectedComponentIn S_ne (y_of i₁)
    have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr ⟨hyV i₁, hy_ne i₁⟩
    have hC_sub : C ⊆ {y : Fin d → ℝ | eval y (prodPoly hd x) ≠ 0} :=
      (connectedComponentIn_subset S_ne _).trans Set.inter_subset_right
    obtain ⟨σ₀, hC_cell⟩ := isConnected_subset_signCell hd x hC_conn hC_sub
    have h1 : signVecOf hd x (y_of i₁) = σ₀ :=
      (eval_prodPoly_ne_zero_and_signVecOf_eq hd x
        (hC_cell (mem_connectedComponentIn ⟨hyV i₁, hy_ne i₁⟩))).2
    have hy2_C : y_of i₂ ∈ C := by
      dsimp only [C]; rw [hcc]; exact mem_connectedComponentIn ⟨hyV i₂, hy_ne i₂⟩
    have h2 : signVecOf hd x (y_of i₂) = σ₀ :=
      (eval_prodPoly_ne_zero_and_signVecOf_eq hd x (hC_cell hy2_C)).2
    exact e_fin.injective (Subtype.ext ((hvec i₁).symm.trans (h1.trans (h2.symm.trans (hvec i₂)))))
  have hfin_Sne := finite_connectedComponents_zeroLocus_inter_ne_zero f (prodPoly hd x)
  have hcomp_bd := card_connectedComponents_affineZeroLocus_inter_ne_zero_le hk f hf_deg hV_dim
    hD (prodPoly hd x) (totalDegree_prodPoly_le hd hS_low x)
  calc act.card = Nat.card (Fin act.card) := (Nat.card_fin act.card).symm
    _ ≤ Nat.card (ConnectedComponents ↥S_ne) :=
        @Nat.card_le_card_of_injective _ _ hfin_Sne wit hwit_inj
    _ ≤ 2 * varietyPosComponentConst d e * D ^ k := hcomp_bd

private def cubeSet (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  {y | ∀ i : Fin d, |y i| ≤ R}

private lemma isCompact_cubeSet (d : ℕ) (R : ℝ) : IsCompact (cubeSet d R) := by
  have hEq : cubeSet d R = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R := by
    ext y
    simp only [cubeSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, abs_le]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private noncomputable def cellMargin {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (x : SphereProd S) (σ : Fin S → Bool) (y : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS))
    fun j : Fin S ↦ (if σ j then (-1 : ℝ) else 1) * eval y (polyOf hd j.val (x j))

private lemma cellMargin_pos_iff {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (x : SphereProd S) (σ : Fin S → Bool) (y : Fin d → ℝ) :
    0 < cellMargin hd hS x σ y ↔ y ∈ signCell hd x σ := by
  simp [cellMargin, signCell, Finset.lt_inf'_iff]

private lemma continuous_cellMargin_uncurry {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (σ : Fin S → Bool) :
    Continuous (fun p : SphereProd S × (Fin d → ℝ) ↦ cellMargin hd hS p.1 σ p.2) := by
  dsimp only [cellMargin]
  refine Continuous.finset_inf'_apply
    (f := fun (j : Fin S) (p : SphereProd S × (Fin d → ℝ)) ↦
      (if σ j then (-1 : ℝ) else 1) * eval p.2 (polyOf hd j.val (p.1 j)))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS)) fun j _ ↦ ?_
  refine continuous_const.mul ?_
  have hEq : (fun p : SphereProd S × (Fin d → ℝ) ↦ eval p.2 (polyOf hd j.val (p.1 j))) =
      fun p ↦ ∑ c : Fin (2 ^ j.val + 1),
        ((p.1 j).val c) * eval p.2 (monomial (expEmb hd j.val c) (1 : ℝ)) := by
    ext p
    simp only [polyOf, map_sum, eval_monomial, one_mul]
  rw [hEq]
  refine continuous_sum_finset Finset.univ _ fun c _ ↦ ?_
  have hp1 : Continuous (fun p : SphereProd S × (Fin d → ℝ) ↦ p.1) := continuous_fst
  have hp2 : Continuous (fun p : SphereProd S × (Fin d → ℝ) ↦ p.2) := continuous_snd
  have hpj : Continuous (fun p : SphereProd S × (Fin d → ℝ) ↦ p.1 j) :=
    (continuous_apply j).comp hp1
  have hpv : Continuous (fun p : SphereProd S × (Fin d → ℝ) ↦ (p.1 j).val) :=
    AntipodalSphere.continuous_val.comp hpj
  have hpc : Continuous (fun p : SphereProd S × (Fin d → ℝ) ↦ (p.1 j).val c) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (2 ^ j.val + 1) ↦ ℝ) c).comp hpv
  have hpm : Continuous (fun p : SphereProd S × (Fin d → ℝ) ↦
      eval p.2 (monomial (expEmb hd j.val c) (1 : ℝ))) :=
    (MvPolynomial.continuous_eval (monomial (expEmb hd j.val c) (1 : ℝ))).comp hp2
  exact hpc.mul hpm

private lemma continuous_cellMargin_right {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (x : SphereProd S) (σ : Fin S → Bool) :
    Continuous (fun y : Fin d → ℝ ↦ cellMargin hd hS x σ y) := by
  dsimp only [cellMargin]
  refine Continuous.finset_inf'_apply
    (f := fun (j : Fin S) (y : Fin d → ℝ) ↦
      (if σ j then (-1 : ℝ) else 1) * eval y (polyOf hd j.val (x j)))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS)) fun j _ ↦ ?_
  exact continuous_const.mul (MvPolynomial.continuous_eval (polyOf hd j.val (x j)))

private lemma continuous_cellMargin_left {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (σ : Fin S → Bool) (y : Fin d → ℝ) :
    Continuous (fun x : SphereProd S ↦ cellMargin hd hS x σ y) := by
  dsimp only [cellMargin]
  refine Continuous.finset_inf'_apply
    (f := fun (j : Fin S) (x : SphereProd S) ↦
      (if σ j then (-1 : ℝ) else 1) * eval y (polyOf hd j.val (x j)))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS)) fun j _ ↦ ?_
  refine continuous_const.mul ?_
  have hEq : (fun x : SphereProd S ↦ eval y (polyOf hd j.val (x j))) =
      fun x ↦ ∑ c : Fin (2 ^ j.val + 1),
        ((x j).val c) * eval y (monomial (expEmb hd j.val c) (1 : ℝ)) := by
    ext x
    simp only [polyOf, map_sum, eval_monomial, one_mul]
  rw [hEq]
  refine continuous_sum_finset Finset.univ _ fun c _ ↦ ?_
  have hxj : Continuous (fun x : SphereProd S ↦ x j) := continuous_apply j
  have hxv : Continuous (fun x : SphereProd S ↦ (x j).val) :=
    AntipodalSphere.continuous_val.comp hxj
  have hxc : Continuous (fun x : SphereProd S ↦ (x j).val c) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (2 ^ j.val + 1) ↦ ℝ) c).comp hxv
  exact hxc.mul continuous_const

private lemma cellMargin_smul {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (η σ : Fin S → Bool) (x : SphereProd S) (y : Fin d → ℝ) :
    cellMargin hd hS (fun j ↦ AntipodalSphere.boolToZMod2 (η j) • x j) σ y =
      cellMargin hd hS x (fun j ↦ bne (η j) (σ j)) y := by
  dsimp only [cellMargin]
  refine Finset.inf'_congr (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hS)) rfl
    fun j _ ↦ ?_
  rw [eval_polyOf_smul, ← mul_assoc]
  congr 1
  rcases Bool.dichotomy (η j) with h1 | h1 <;>
    rcases Bool.dichotomy (σ j) with h2 | h2 <;> simp [h1, h2]

private noncomputable def rampWeight {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (K : Set (Fin d → ℝ)) (δ : ℝ) (x : SphereProd S) (σ : Fin S → Bool) : ℝ := by
  classical
  exact if K.Nonempty then max 0 (min 1 (sSup (cellMargin hd hS x σ '' K) / δ)) else 0

private lemma continuous_rampWeight {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (δ : ℝ) (σ : Fin S → Bool) :
    Continuous (fun x : SphereProd S ↦ rampWeight hd hS K δ x σ) := by
  classical
  dsimp only [rampWeight]
  split_ifs with hne
  · have hsSup : Continuous (fun x : SphereProd S ↦ sSup (cellMargin hd hS x σ '' K)) :=
      hK.continuous_sSup (f := fun x y ↦ cellMargin hd hS x σ y)
        (continuous_cellMargin_uncurry hd hS σ)
    exact continuous_const.max (continuous_const.min (hsSup.div_const δ))
  · exact continuous_const

private lemma rampWeight_smul {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (K : Set (Fin d → ℝ)) (δ : ℝ) (η σ : Fin S → Bool) (x : SphereProd S) :
    rampWeight hd hS K δ (fun j ↦ AntipodalSphere.boolToZMod2 (η j) • x j) σ =
      rampWeight hd hS K δ x (fun j ↦ bne (η j) (σ j)) := by
  classical
  have hfun : cellMargin hd hS (fun j ↦ AntipodalSphere.boolToZMod2 (η j) • x j) σ =
      cellMargin hd hS x (fun j ↦ bne (η j) (σ j)) :=
    _root_.funext fun y ↦ cellMargin_smul hd hS η σ x y
  simp only [rampWeight, hfun]

private lemma rampWeight_bounds {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (K : Set (Fin d → ℝ)) (δ : ℝ) (x : SphereProd S) (σ : Fin S → Bool) :
    0 ≤ rampWeight hd hS K δ x σ ∧ rampWeight hd hS K δ x σ ≤ 1 := by
  classical
  dsimp only [rampWeight]
  split_ifs
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma nonempty_inter_signCell_of_rampWeight_pos {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    {K : Set (Fin d → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    {x : SphereProd S} {σ : Fin S → Bool}
    (hpos : 0 < rampWeight hd hS K δ x σ) :
    (K ∩ signCell hd x σ).Nonempty := by
  classical
  dsimp only [rampWeight] at hpos
  split_ifs at hpos with hne
  · have hmin_pos : 0 < min 1 (sSup (cellMargin hd hS x σ '' K) / δ) := by
      rcases le_or_gt (min 1 (sSup (cellMargin hd hS x σ '' K) / δ)) 0 with hle | hgt
      · rw [max_eq_left hle] at hpos; exact (lt_irrefl 0 hpos).elim
      · exact hgt
    have hdiv_pos : 0 < sSup (cellMargin hd hS x σ '' K) / δ :=
      lt_of_lt_of_le hmin_pos (min_le_right _ _)
    have hsSup_pos : 0 < sSup (cellMargin hd hS x σ '' K) :=
      (div_pos_iff_of_pos_right hδ).mp hdiv_pos
    obtain ⟨v_max, ⟨y, hyK, rfl⟩, hmax_lt⟩ :=
      exists_lt_of_lt_csSup (hne.image _) hsSup_pos
    exact ⟨y, hyK, (cellMargin_pos_iff hd hS x σ y).mp hmax_lt⟩
  · exact (lt_irrefl 0 hpos).elim

private lemma rampWeight_eq_one_of_margin_ge {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    {x : SphereProd S} {σ : Fin S → Bool} {y : Fin d → ℝ} (hyK : y ∈ K)
    (hge : δ ≤ cellMargin hd hS x σ y) :
    rampWeight hd hS K δ x σ = 1 := by
  classical
  have hne : K.Nonempty := ⟨y, hyK⟩
  have hcont_y : Continuous (cellMargin hd hS x σ) := continuous_cellMargin_right hd hS x σ
  have hbdd : BddAbove (cellMargin hd hS x σ '' K) := (hK.image hcont_y).bddAbove
  have hsSup_ge : δ ≤ sSup (cellMargin hd hS x σ '' K) :=
    hge.trans (le_csSup hbdd ⟨y, hyK, rfl⟩)
  have hdiv_ge : 1 ≤ sSup (cellMargin hd hS x σ '' K) / δ :=
    (one_le_div hδ).mpr hsSup_ge
  dsimp only [rampWeight]
  simp only [hne, ↓reduceIte, min_eq_left hdiv_ge, max_eq_right zero_le_one]

private lemma exists_cube_balanced_sphere_point {d m e k S D : ℕ}
    (hd : 1 ≤ d) (hk : k ≤ d) (hS : 1 ≤ S) (hD : 1 ≤ D)
    (hS_low : scaleConst d * (r2 d) ^ S ≤ (D : ℝ))
    (Γ : Finset (Set (Fin d → ℝ)))
    (hΓ : ∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞) ∧
      ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin d) ℝ),
        r ≤ m ∧ (∀ i, (f i).totalDegree ≤ e) ∧ V = TauCeti.affineZeroLocus f)
    (R : ℝ) :
    ∃ x_R : SphereProd S, ∀ (σ₀ : Fin S → Bool) (Γ_hit : Finset (Set (Fin d → ℝ))),
      Γ_hit ⊆ Γ →
      (∀ V ∈ Γ_hit, (V ∩ cubeSet d R ∩ signCell hd x_R σ₀).Nonempty) →
      (Γ_hit.card : ℝ) ≤
        (2 * (varietyPosComponentConst d e : ℝ) * (Γ.card : ℝ) * (D : ℝ) ^ k) / (2 : ℝ) ^ S := by
  classical
  have hV_closed : ∀ V ∈ Γ, IsClosed V := fun V hV ↦ by
    obtain ⟨_, _, f, _, _, rfl⟩ := hΓ V hV
    exact TauCeti.isClosed_affineZeroLocus f isClosed_singleton
  have hKV_compact : ∀ V ∈ Γ, IsCompact (V ∩ cubeSet d R) := fun V hV ↦
    (isCompact_cubeSet d R).inter_left (hV_closed V hV)
  have hex_seq : ∀ n : ℕ, ∃ x : SphereProd S, ∀ σ₀ : Fin S → Bool,
      ∑ V ∈ Γ, rampWeight hd hS (V ∩ cubeSet d R) (1 / ((n : ℝ) + 1)) x σ₀ ≤
        (2 * (varietyPosComponentConst d e : ℝ) * (Γ.card : ℝ) * (D : ℝ) ^ k) / (2 : ℝ) ^ S := by
    intro n
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    let W : SphereProd S → (Fin S → Bool) → ℝ :=
      fun x σ ↦ ∑ V ∈ Γ, rampWeight hd hS (V ∩ cubeSet d R) δ x σ
    have hW_cont : ∀ σ : Fin S → Bool, Continuous (fun x ↦ W x σ) := fun σ ↦
      continuous_sum_finset Γ _ fun V hV ↦ continuous_rampWeight hd hS (hKV_compact V hV) δ σ
    have hW_symm : ∀ (η σ : Fin S → Bool) (x : SphereProd S),
        W (fun j ↦ AntipodalSphere.boolToZMod2 (η j) • x j) σ =
          W x (fun j ↦ bne (η j) (σ j)) := fun η σ x ↦
      Finset.sum_congr rfl fun V _ ↦ rampWeight_smul hd hS _ δ η σ x
    obtain ⟨x, hx_bal⟩ := AntipodalSphere.exists_walsh_balanced_prod_sphere W hW_cont hW_symm
    refine ⟨x, fun σ₀ ↦ ?_⟩
    change W x σ₀ ≤ _
    rw [hx_bal σ₀]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [show ∑ σ : Fin S → Bool, W x σ =
        ∑ V ∈ Γ, ∑ σ : Fin S → Bool, rampWeight hd hS (V ∩ cubeSet d R) δ x σ from
      Finset.sum_comm]
    have hper_V : ∀ V ∈ Γ,
        ∑ σ : Fin S → Bool, rampWeight hd hS (V ∩ cubeSet d R) δ x σ ≤
          2 * (varietyPosComponentConst d e : ℝ) * (D : ℝ) ^ k := fun V hV ↦ by
      obtain ⟨hdim, r, f, _, hf_deg, rfl⟩ := hΓ V hV
      let act := Finset.univ.filter fun σ : Fin S → Bool ↦
        (TauCeti.affineZeroLocus f ∩ signCell hd x σ).Nonempty
      have hsub_sum : ∑ σ : Fin S → Bool,
          rampWeight hd hS (TauCeti.affineZeroLocus f ∩ cubeSet d R) δ x σ =
          ∑ σ ∈ act, rampWeight hd hS (TauCeti.affineZeroLocus f ∩ cubeSet d R) δ x σ := by
        refine (Finset.sum_subset (Finset.subset_univ act) fun σ _ hnot ↦ ?_).symm
        by_contra hne0
        have hpos : 0 < rampWeight hd hS (TauCeti.affineZeroLocus f ∩ cubeSet d R) δ x σ :=
          lt_of_le_of_ne (rampWeight_bounds hd hS _ δ x σ).1 (Ne.symm hne0)
        obtain ⟨y, ⟨hyV, _⟩, hyC⟩ :=
          nonempty_inter_signCell_of_rampWeight_pos hd hS hδ_pos hpos
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ⟨y, hyV, hyC⟩⟩)
      rw [hsub_sum]
      calc ∑ σ ∈ act, rampWeight hd hS (TauCeti.affineZeroLocus f ∩ cubeSet d R) δ x σ
          ≤ ∑ _ ∈ act, (1 : ℝ) := Finset.sum_le_sum fun σ _ ↦ (rampWeight_bounds hd hS _ δ x σ).2
        _ = (act.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((2 * varietyPosComponentConst d e * D ^ k : ℕ) : ℝ) := by
            exact_mod_cast card_active_signCells_le hd hk f hf_deg hdim hD hS_low x act
              fun σ hσ ↦ (Finset.mem_filter.mp hσ).2
        _ = 2 * (varietyPosComponentConst d e : ℝ) * (D : ℝ) ^ k := by push_cast; ring
    calc ∑ V ∈ Γ, ∑ σ : Fin S → Bool, rampWeight hd hS (V ∩ cubeSet d R) δ x σ
        ≤ ∑ _ ∈ Γ, (2 * (varietyPosComponentConst d e : ℝ) * (D : ℝ) ^ k) :=
          Finset.sum_le_sum hper_V
      _ = 2 * (varietyPosComponentConst d e : ℝ) * (Γ.card : ℝ) * (D : ℝ) ^ k := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  choose x_seq hx_seq using hex_seq
  obtain ⟨x_R, φ, hφ_mono, hφ_tend⟩ := CompactSpace.tendsto_subseq x_seq
  refine ⟨x_R, fun σ₀ Γ_hit hΓ_sub hΓ_hit ↦ ?_⟩
  have hev_all : ∀ V ∈ Γ_hit, ∀ᶠ m in atTop,
      rampWeight hd hS (V ∩ cubeSet d R) (1 / ((φ m : ℝ) + 1)) (x_seq (φ m)) σ₀ = 1 := by
    intro V hV
    have hV_Γ : V ∈ Γ := hΓ_sub hV
    obtain ⟨y_V, ⟨hy_V, hy_cube⟩, hy_cell⟩ := hΓ_hit V hV
    have hμ_pos : 0 < cellMargin hd hS x_R σ₀ y_V :=
      (cellMargin_pos_iff hd hS x_R σ₀ y_V).mpr hy_cell
    have hcont_m : Continuous (fun x : SphereProd S ↦ cellMargin hd hS x σ₀ y_V) :=
      continuous_cellMargin_left hd hS σ₀ y_V
    have ht_margin : Tendsto (fun m ↦ cellMargin hd hS (x_seq (φ m)) σ₀ y_V) atTop
        (𝓝 (cellMargin hd hS x_R σ₀ y_V)) :=
      (hcont_m.tendsto x_R).comp hφ_tend
    have ht_δ : Tendsto (fun m : ℕ ↦ 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hev_m := (ht_margin.eventually (lt_mem_nhds (half_lt_self hμ_pos))).and
      (ht_δ.eventually (gt_mem_nhds (half_pos hμ_pos)))
    refine hev_m.mono fun m ⟨hm_gt, hδ_lt⟩ ↦ ?_
    have hge : 1 / ((φ m : ℝ) + 1) ≤ cellMargin hd hS (x_seq (φ m)) σ₀ y_V :=
      le_of_lt ((hδ_lt : 1 / ((φ m : ℝ) + 1) < cellMargin hd hS x_R σ₀ y_V / 2).trans hm_gt)
    exact rampWeight_eq_one_of_margin_ge hd hS (hKV_compact V hV_Γ) (by positivity)
      ⟨hy_V, hy_cube⟩ hge
  have hev_fin : ∀ᶠ m in atTop, ∀ V ∈ Γ_hit,
      rampWeight hd hS (V ∩ cubeSet d R) (1 / ((φ m : ℝ) + 1)) (x_seq (φ m)) σ₀ = 1 :=
    (Filter.eventually_all_finset Γ_hit).mpr hev_all
  obtain ⟨m₀, hm₀⟩ := hev_fin.exists
  calc (Γ_hit.card : ℝ)
      = ∑ _ ∈ Γ_hit, (1 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ V ∈ Γ_hit,
          rampWeight hd hS (V ∩ cubeSet d R) (1 / ((φ m₀ : ℝ) + 1)) (x_seq (φ m₀)) σ₀ :=
        Finset.sum_congr rfl fun V hV ↦ (hm₀ V hV).symm
    _ ≤ ∑ V ∈ Γ,
          rampWeight hd hS (V ∩ cubeSet d R) (1 / ((φ m₀ : ℝ) + 1)) (x_seq (φ m₀)) σ₀ :=
        Finset.sum_le_sum_of_subset_of_nonneg hΓ_sub
          fun V _ _ ↦ (rampWeight_bounds hd hS _ _ _ _).1
    _ ≤ (2 * (varietyPosComponentConst d e : ℝ) * (Γ.card : ℝ) * (D : ℝ) ^ k) / (2 : ℝ) ^ S :=
        hx_seq (φ m₀) σ₀

private abbrev SubDeg (d D : ℕ) : Type :=
  {g : Fin d → Fin (D + 1) // (∑ i : Fin d, (g i).val) ≤ D}

private noncomputable def expOfGrid {d D : ℕ} (g : Fin d → Fin (D + 1)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (g i).val)

private lemma expOfGrid_injective {d D : ℕ} :
    Function.Injective (expOfGrid (d := d) (D := D)) := fun g₁ g₂ hEq ↦
  _root_.funext fun i ↦ Fin.ext (by simpa [expOfGrid] using DFunLike.congr_fun hEq i)

private noncomputable def polyFromVec {d D : ℕ}
    (v : EuclideanSpace ℝ (SubDeg d D)) : MvPolynomial (Fin d) ℝ :=
  ∑ g : SubDeg d D, monomial (expOfGrid g.val) (v g)

private lemma coeff_polyFromVec {d D : ℕ} (v : EuclideanSpace ℝ (SubDeg d D))
    (g : SubDeg d D) :
    (polyFromVec v).coeff (expOfGrid g.val) = v g := by
  rw [polyFromVec, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'
    have hne : expOfGrid g.val ≠ expOfGrid g'.val := fun hEq ↦
      hg' (Subtype.ext (expOfGrid_injective hEq.symm))
    simp [hne]
  · intro hg; exact (hg (Finset.mem_univ g)).elim

private lemma polyFromVec_ne_zero_of_mem_sphere {d D : ℕ}
    {v : EuclideanSpace ℝ (SubDeg d D)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (SubDeg d D)) 1) :
    polyFromVec v ≠ 0 := by
  intro h0
  have hv0 : ∀ g : SubDeg d D, v g = 0 := fun g ↦ by
    have hc := congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ p.coeff (expOfGrid g.val)) h0
    simpa [coeff_polyFromVec v g] using hc
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred_eq, one_pow] at hv
  simp only [hv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hv
  norm_num at hv

private lemma totalDegree_polyFromVec_le {d D : ℕ}
    (v : EuclideanSpace ℝ (SubDeg d D)) :
    (polyFromVec v).totalDegree ≤ D := by
  refine totalDegree_finset_sum_le Finset.univ _ D fun g _ ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum : (expOfGrid g.val).sum (fun _ a ↦ a) = ∑ i : Fin d, (g.val i).val := by
    simpa [expOfGrid] using (Finsupp.sum_fintype (expOfGrid g.val) (fun _ a ↦ a) (fun _ ↦ rfl))
  exact hsum.le.trans g.property

private lemma exists_unit_vec_representing {d D : ℕ}
    {Q : MvPolynomial (Fin d) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (SubDeg d D)) 1,
      ∀ y : Fin d → ℝ, eval y (polyFromVec v) ≠ 0 ↔ eval y Q ≠ 0 := by
  let v_raw : EuclideanSpace ℝ (SubDeg d D) :=
    WithLp.toLp 2 (fun g : SubDeg d D ↦ Q.coeff (expOfGrid g.val))
  have hex_supp : ∀ s ∈ Q.support, ∃ g : SubDeg d D, expOfGrid g.val = s := fun s hs ↦ by
    have hs_tot : (s.sum fun _ a ↦ a) ≤ D := (MvPolynomial.le_totalDegree hs).trans hQ_deg
    have hs_fintype : (∑ i : Fin d, s i) = s.sum fun _ a ↦ a :=
      (Finsupp.sum_fintype s (fun _ a ↦ a) (fun _ ↦ rfl)).symm
    have hs_le : ∀ i : Fin d, s i ≤ D := fun i ↦
      (Finset.single_le_sum (f := fun j : Fin d ↦ s j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans (hs_fintype.le.trans hs_tot)
    refine ⟨⟨fun i ↦ ⟨s i, Nat.lt_succ_of_le (hs_le i)⟩, hs_fintype.le.trans hs_tot⟩, ?_⟩
    ext i; simp [expOfGrid]
  have hQ_eq_raw : polyFromVec v_raw = Q := by
    ext s
    by_cases hs : s ∈ Q.support
    · obtain ⟨g, rfl⟩ := hex_supp s hs
      exact coeff_polyFromVec v_raw g
    · have hQ_s : Q.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hQ_s, polyFromVec, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hgs
      · subst hgs; exact hQ_s
      · rfl
  have hv_ne : v_raw ≠ 0 := fun h0 ↦ hQ_ne <| by
    rw [← hQ_eq_raw, h0, polyFromVec]
    simp
  have hnorm_pos : 0 < ‖v_raw‖ := norm_pos_iff.mpr hv_ne
  let v : EuclideanSpace ℝ (SubDeg d D) := (‖v_raw‖⁻¹) • v_raw
  have hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (SubDeg d D)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  have hpoly_smul : polyFromVec v = C (‖v_raw‖⁻¹) * Q := by
    rw [← hQ_eq_raw]
    simp only [polyFromVec, v, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, C_mul_monomial]
  refine ⟨v, hv_sph, fun y ↦ ?_⟩
  rw [hpoly_smul, map_mul, eval_C]
  exact mul_ne_zero_iff_left (inv_ne_zero hnorm_pos.ne')

private lemma exists_compact_connected_path_union {d : ℕ} {U : Set (Fin d → ℝ)}
    (hU_open : IsOpen U) {x : Fin d → ℝ} (hx : x ∈ U)
    (Γ_hit : Finset (Set (Fin d → ℝ)))
    (hΓ_hit : ∀ V ∈ Γ_hit, (V ∩ connectedComponentIn U x).Nonempty) :
    ∃ K : Set (Fin d → ℝ),
      IsCompact K ∧ IsConnected K ∧ K ⊆ connectedComponentIn U x ∧
      ∀ V ∈ Γ_hit, (V ∩ K).Nonempty := by
  classical
  let C_x := connectedComponentIn U x
  have hCx_open : IsOpen C_x := hU_open.connectedComponentIn
  have hCx_conn : IsConnected C_x := isConnected_connectedComponentIn_iff.mpr hx
  have hCx_path : IsPathConnected C_x := (hCx_open.isConnected_iff_isPathConnected).mp hCx_conn
  have hx_Cx : x ∈ C_x := mem_connectedComponentIn hx
  have hex_path : ∀ V : ↥Γ_hit, ∃ (y : Fin d → ℝ) (γ : Path x y),
      y ∈ V.val ∧ ∀ t : unitInterval, γ t ∈ C_x := fun V ↦ by
    obtain ⟨y, hyV, hyCx⟩ := hΓ_hit V.val V.property
    have hjoin : JoinedIn C_x x y := hCx_path.joinedIn x hx_Cx y hyCx
    exact ⟨y, hjoin.somePath, hyV, fun t ↦ hjoin.somePath_mem t⟩
  choose y_of γ_of hy_mem hγ_mem using hex_path
  let K : Set (Fin d → ℝ) := {x} ∪ ⋃ V : ↥Γ_hit, Set.range (γ_of V)
  have hK_props : ∀ S : Finset ↥Γ_hit,
      IsCompact ({x} ∪ ⋃ V ∈ S, Set.range (γ_of V)) ∧
      IsConnected ({x} ∪ ⋃ V ∈ S, Set.range (γ_of V)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
        exact ⟨isCompact_singleton, isConnected_singleton⟩
    | @insert a S ha ih =>
        have hEq : ({x} ∪ ⋃ V ∈ insert a S, Set.range (γ_of V)) =
            ({x} ∪ ⋃ V ∈ S, Set.range (γ_of V)) ∪ Set.range (γ_of a) := by
          ext z
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_insert]
          constructor
          · rintro (rfl | ⟨V, rfl | hVS, hz⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hz
            · exact Or.inl (Or.inr ⟨V, hVS, hz⟩)
          · rintro ((rfl | ⟨V, hVS, hz⟩) | hz)
            · exact Or.inl rfl
            · exact Or.inr ⟨V, Or.inr hVS, hz⟩
            · exact Or.inr ⟨a, Or.inl rfl, hz⟩
        rw [hEq]
        have hr_cpt : IsCompact (Set.range (γ_of a)) := isCompact_range (γ_of a).continuous
        have hr_conn : IsConnected (Set.range (γ_of a)) := isConnected_range (γ_of a).continuous
        have hmeet : (({x} ∪ ⋃ V ∈ S, Set.range (γ_of V)) ∩ Set.range (γ_of a)).Nonempty :=
          ⟨x, Or.inl rfl, ⟨0, (γ_of a).source⟩⟩
        exact ⟨ih.1.union hr_cpt, ih.2.union hmeet hr_conn⟩
  have hK_eq : K = {x} ∪ ⋃ V ∈ (Finset.univ : Finset ↥Γ_hit), Set.range (γ_of V) := by
    ext z; simp [K]
  obtain ⟨hK_cpt, hK_conn⟩ := hK_eq ▸ hK_props Finset.univ
  have hK_sub : K ⊆ C_x := by
    rintro z (rfl | hz)
    · exact hx_Cx
    · obtain ⟨V, ⟨t, rfl⟩⟩ := Set.mem_iUnion.mp hz
      exact hγ_mem V t
  refine ⟨K, hK_cpt, hK_conn, hK_sub, fun V hV ↦ ?_⟩
  let v_sub : ↥Γ_hit := ⟨V, hV⟩
  exact ⟨y_of v_sub, hy_mem v_sub,
    Or.inr (Set.mem_iUnion.mpr ⟨v_sub, ⟨1, (γ_of v_sub).target⟩⟩)⟩

end GuthPartitioningHelpers

/-- **Guth's polynomial partitioning theorem for varieties** (Guth 2015, *Polynomial partitioning
for a set of varieties*, Math. Proc. Camb. Philos. Soc. 159, 459–469, Theorem 0.3): for every
`d m e : ℕ`, there exists `C₁ ≥ 1` such that for any `k ≤ d`, any finite collection `Γ` of
real algebraic sets `V ⊆ Fin d → ℝ` of semialgebraic dimension at most `k` each defined by at most
`m` polynomials of total degree at most `e`, and any degree bound `D ≥ 1`, there exists a nonzero
polynomial `P : MvPolynomial (Fin d) ℝ` of total degree at most `D` such that every connected
component of `{y | eval y P ≠ 0}` intersects at most `C₁ * Γ.card / D ^ (d - k)` varieties in
`Γ`. -/
theorem guth_variety_polynomial_partitioning
    (d m e : ℕ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (k : ℕ), k ≤ d →
      ∀ (Γ : Finset (Set (Fin d → ℝ))),
        (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞) ∧
          ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin d) ℝ),
            r ≤ m ∧ (∀ i, (f i).totalDegree ≤ e) ∧ V = TauCeti.affineZeroLocus f) →
        ∀ D : ℕ, 1 ≤ D →
          ∃ P : MvPolynomial (Fin d) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ D ∧
            ∀ x : Fin d → ℝ, eval x P ≠ 0 →
              (({V ∈ (Γ : Set (Set (Fin d → ℝ))) |
                (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty}).ncard : ℝ) ≤
                C₁ * (Γ.card : ℝ) / (D : ℝ) ^ (d - k) := by
  classical
  refine ⟨guthConst d e, one_le_guthConst d e, fun k hk Γ hΓ D hD ↦ ?_⟩
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
  have hC₁_ge_one : 1 ≤ guthConst d e := one_le_guthConst d e
  -- Handle trivial and small-degree cases with constant polynomial `P = 1`.
  by_cases htriv : d = 0 ∨ k = d ∨ Γ = ∅ ∨ (D : ℝ) < 2 * scaleConst d
  · refine ⟨1, one_ne_zero, by simp, fun x _ ↦ ?_⟩
    have hncard_le : ({V ∈ (Γ : Set (Set (Fin d → ℝ))) |
        (V ∩ connectedComponentIn
          {y | eval y (1 : MvPolynomial (Fin d) ℝ) ≠ 0} x).Nonempty}).ncard ≤ Γ.card := by
      rw [← Set.ncard_coe_finset Γ]
      exact Set.ncard_le_ncard (Set.sep_subset _ _) (Finset.finite_toSet Γ)
    have hcast_le : (({V ∈ (Γ : Set (Set (Fin d → ℝ))) |
        (V ∩ connectedComponentIn
          {y | eval y (1 : MvPolynomial (Fin d) ℝ) ≠ 0} x).Nonempty}).ncard : ℝ) ≤ Γ.card := by
      exact_mod_cast hncard_le
    rcases htriv with rfl | rfl | rfl | hD_small
    · rw [Nat.zero_sub, pow_zero, div_one]
      exact hcast_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hC₁_ge_one)
    · rw [Nat.sub_self, pow_zero, div_one]
      exact hcast_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hC₁_ge_one)
    · simp only [Finset.coe_empty, Set.mem_empty_iff_false, false_and, Set.ofPred_false,
        Set.ncard_empty, CharP.cast_eq_zero, Finset.card_empty, mul_zero, zero_div, le_refl]
    · rcases eq_or_ne d 0 with rfl | hd_ne
      · rw [Nat.zero_sub, pow_zero, div_one]
        exact hcast_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hC₁_ge_one)
      · have hd : 1 ≤ d := by omega
        have hA_pos : 0 < scaleConst d := lt_of_lt_of_le (by norm_num) (four_le_scaleConst hd)
        have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
        have hpow_le_d : (D : ℝ) ^ (d - k) ≤ (D : ℝ) ^ d :=
          pow_le_pow_right₀ hD_ge1 (Nat.sub_le d k)
        have hpow_le_A : (D : ℝ) ^ d ≤ (2 * scaleConst d) ^ d :=
          pow_le_pow_left₀ hD_pos.le hD_small.le d
        have hvp_ge1 : (1 : ℝ) ≤ 4 * (varietyPosComponentConst d e : ℝ) := by
          have h1 : (1 : ℝ) ≤ varietyPosComponentConst d e := by
            exact_mod_cast one_le_varietyPosComponentConst d e
          linarith
        have hA_le_C : (2 * scaleConst d) ^ d ≤ guthConst d e :=
          (le_mul_of_one_le_left (by positivity) hvp_ge1).trans (le_max_right _ _)
        have hpow_le_C : (D : ℝ) ^ (d - k) ≤ guthConst d e :=
          hpow_le_d.trans (hpow_le_A.trans hA_le_C)
        refine hcast_le.trans ?_
        rw [le_div_iff₀ (pow_pos hD_pos (d - k)), mul_comm (guthConst d e)]
        exact mul_le_mul_of_nonneg_left hpow_le_C (Nat.cast_nonneg _)
  -- Main large-degree regime: `1 ≤ d`, `k < d`, `Γ.Nonempty`, and `2 * scaleConst d ≤ D`.
  push Not at htriv
  obtain ⟨_, _, _, hD_big⟩ := htriv
  have hd : 1 ≤ d := by omega
  obtain ⟨S, hS_pos, hS_low, hD_pow_S⟩ := exists_dyadic_scale hd hD_big
  have hcube_seq : ∀ M : ℕ, ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (SubDeg d D)) 1,
      ∀ K_conn : Set (Fin d → ℝ), IsConnected K_conn →
        K_conn ⊆ cubeSet d ((M : ℝ) + 1) →
        K_conn ⊆ {y : Fin d → ℝ | eval y (polyFromVec v) ≠ 0} →
        (((Γ.filter fun V ↦ (V ∩ K_conn).Nonempty).card : ℕ) : ℝ) ≤
          guthConst d e * (Γ.card : ℝ) / (D : ℝ) ^ (d - k) := by
    intro M
    let R_M : ℝ := (M : ℝ) + 1
    obtain ⟨x_M, hx_M⟩ := exists_cube_balanced_sphere_point hd hk hS_pos hD hS_low Γ hΓ R_M
    let Q_M := prodPoly hd x_M
    obtain ⟨v, hv_sph, hv_iff⟩ :=
      exists_unit_vec_representing (prodPoly_ne_zero hd x_M)
        (totalDegree_prodPoly_le hd hS_low x_M)
    refine ⟨v, hv_sph, fun K_conn hK_conn hK_cube hK_ne ↦ ?_⟩
    have hK_QM : K_conn ⊆ {y : Fin d → ℝ | eval y Q_M ≠ 0} := fun y hy ↦
      (hv_iff y).mp (hK_ne hy)
    obtain ⟨σ₀, hK_cell⟩ := isConnected_subset_signCell hd x_M hK_conn hK_QM
    have hhit_M := hx_M σ₀ (Γ.filter fun V ↦ (V ∩ K_conn).Nonempty) (Finset.filter_subset _ _)
      fun V hV ↦ by
        obtain ⟨_, ⟨y, hyV, hyK⟩⟩ := Finset.mem_filter.mp hV
        exact ⟨y, ⟨hyV, hK_cube hyK⟩, hK_cell hyK⟩
    refine hhit_M.trans ?_
    have hA_pos : 0 < scaleConst d := lt_of_lt_of_le (by norm_num) (four_le_scaleConst hd)
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hinv_2S : 1 / (2 : ℝ) ^ S ≤ 2 * (scaleConst d) ^ d / (D : ℝ) ^ d := by
      rw [div_le_div_iff₀ h2S_pos (pow_pos hD_pos d), one_mul]
      linarith [hD_pow_S]
    have hpow_split : (D : ℝ) ^ k / (D : ℝ) ^ d = 1 / (D : ℝ) ^ (d - k) := by
      have hd_eq : (D : ℝ) ^ d = (D : ℝ) ^ k * (D : ℝ) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hd_eq, div_mul_eq_div_div, div_self (pow_ne_zero k hD_pos.ne')]
    have hC_ge : 4 * (varietyPosComponentConst d e : ℝ) * (scaleConst d) ^ d ≤ guthConst d e := by
      have hle_2pow : (scaleConst d) ^ d ≤ (2 * scaleConst d) ^ d :=
        pow_le_pow_left₀ hA_pos.le (by linarith) d
      have hmul : 4 * (varietyPosComponentConst d e : ℝ) * (scaleConst d) ^ d ≤
          4 * (varietyPosComponentConst d e : ℝ) * (2 * scaleConst d) ^ d :=
        mul_le_mul_of_nonneg_left hle_2pow (by positivity)
      exact hmul.trans (le_max_right _ _)
    calc (2 * (varietyPosComponentConst d e : ℝ) * (Γ.card : ℝ) * (D : ℝ) ^ k) / (2 : ℝ) ^ S
        = 2 * (varietyPosComponentConst d e : ℝ) * (Γ.card : ℝ) * (D : ℝ) ^ k *
            (1 / (2 : ℝ) ^ S) := by ring
      _ ≤ 2 * (varietyPosComponentConst d e : ℝ) * (Γ.card : ℝ) * (D : ℝ) ^ k *
            (2 * (scaleConst d) ^ d / (D : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hinv_2S (by positivity)
      _ = 4 * (varietyPosComponentConst d e : ℝ) * (scaleConst d) ^ d * (Γ.card : ℝ) *
            ((D : ℝ) ^ k / (D : ℝ) ^ d) := by ring
      _ = 4 * (varietyPosComponentConst d e : ℝ) * (scaleConst d) ^ d * (Γ.card : ℝ) /
            (D : ℝ) ^ (d - k) := by rw [hpow_split]; ring
      _ ≤ guthConst d e * (Γ.card : ℝ) / (D : ℝ) ^ (d - k) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg _)) (by positivity)
  choose v_seq hv_sph hv_bound using hcube_seq
  obtain ⟨v_lim, hv_lim_sph, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (SubDeg d D)) 1).tendsto_subseq hv_sph
  let P := polyFromVec v_lim
  refine ⟨P, polyFromVec_ne_zero_of_mem_sphere hv_lim_sph, totalDegree_polyFromVec_le v_lim,
    fun x hx_ne ↦ ?_⟩
  let U_P := {y : Fin d → ℝ | eval y P ≠ 0}
  have hUP_open : IsOpen U_P := isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const
  let Γ_hit := Γ.filter fun V ↦ (V ∩ connectedComponentIn U_P x).Nonempty
  have hset_eq : {V ∈ (Γ : Set (Set (Fin d → ℝ))) |
      (V ∩ connectedComponentIn U_P x).Nonempty} = (Γ_hit : Set (Set (Fin d → ℝ))) := by
    ext V; simp [Γ_hit]
  rw [hset_eq, Set.ncard_coe_finset]
  obtain ⟨K_paths, hK_cpt, hK_conn, hK_sub_Cx, hK_hit⟩ :=
    exists_compact_connected_path_union hUP_open hx_ne Γ_hit
      fun V hV ↦ (Finset.mem_filter.mp hV).2
  have hK_UP : K_paths ⊆ U_P :=
    hK_sub_Cx.trans (connectedComponentIn_subset U_P x)
  -- Uniform positive lower bound `η_P > 0` for `|eval · P|` on compact `K_paths`.
  have hK_ne : K_paths.Nonempty := hK_conn.1
  obtain ⟨y_min, hy_min_K, hy_min_le⟩ :=
    hK_cpt.exists_isMinOn hK_ne
      (continuous_abs.comp (MvPolynomial.continuous_eval P)).continuousOn
  let η_P : ℝ := |eval y_min P|
  have hη_pos : 0 < η_P := abs_pos.mpr (hK_UP hy_min_K)
  -- Uniform bound on coordinates and monomials over compact `K_paths`.
  obtain ⟨R_K, hRK_le⟩ : ∃ R_K : ℝ, ∀ y ∈ K_paths, ∀ i : Fin d, |y i| ≤ R_K := by
    have hcont_sup : Continuous (fun y : Fin d → ℝ ↦ ∑ i : Fin d, |y i|) :=
      continuous_sum_finset Finset.univ _ fun i _ ↦ continuous_abs.comp (continuous_apply i)
    obtain ⟨y_m, _, hym⟩ := hK_cpt.exists_isMaxOn hK_ne hcont_sup.continuousOn
    refine ⟨∑ i : Fin d, |y_m i|, fun y hy i ↦ ?_⟩
    exact (Finset.single_le_sum (f := fun j : Fin d ↦ |y j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)).trans (hym hy)
  have hex_Mg : ∀ g : SubDeg d D, ∃ M_g : ℝ, 0 ≤ M_g ∧
      ∀ y ∈ K_paths, |eval y (monomial (expOfGrid g.val) (1 : ℝ))| ≤ M_g := fun g ↦ by
    obtain ⟨y_g, _, hyg⟩ := hK_cpt.exists_isMaxOn hK_ne
      (continuous_abs.comp
        (MvPolynomial.continuous_eval (monomial (expOfGrid g.val) (1 : ℝ)))).continuousOn
    exact ⟨|eval y_g (monomial (expOfGrid g.val) (1 : ℝ))|, abs_nonneg _, fun y hy ↦ hyg hy⟩
  choose M_g hMg_nn hMg_le using hex_Mg
  let B_mon : ℝ := 1 + ∑ g : SubDeg d D, M_g g
  have hB_pos : 0 < B_mon := by
    have : 0 ≤ ∑ g : SubDeg d D, M_g g := Finset.sum_nonneg fun g _ ↦ hMg_nn g
    linarith
  have ht_l1 : Tendsto (fun q : ℕ ↦ ∑ g : SubDeg d D, |v_seq (ψ q) g - v_lim g|)
      atTop (𝓝 0) :=
    tendsto_sum_finset_zero Finset.univ _ fun g _ ↦ by
      have hg_tend : Tendsto (fun q ↦ v_seq (ψ q) g) atTop (𝓝 (v_lim g)) :=
        ((PiLp.continuous_apply 2 _ g).tendsto v_lim).comp hψ_tend
      simpa [sub_self] using (hg_tend.sub_const (v_lim g)).abs
  have hev_close := ht_l1.eventually (gt_mem_nhds (div_pos (half_pos hη_pos) hB_pos))
  have hev_rad : ∀ᶠ q : ℕ in atTop, R_K ≤ (ψ q : ℝ) + 1 := by
    have ht_ψ : Tendsto (fun q : ℕ ↦ (ψ q : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact ht_ψ.eventually (Filter.eventually_ge_atTop R_K)
  obtain ⟨q₀, hq_close, hq_rad⟩ := (hev_close.and hev_rad).exists
  have hK_cube_q : K_paths ⊆ cubeSet d ((ψ q₀ : ℝ) + 1) := fun y hy i ↦
    (hRK_le y hy i).trans hq_rad
  have hK_ne_q : K_paths ⊆ {y : Fin d → ℝ | eval y (polyFromVec (v_seq (ψ q₀))) ≠ 0} := by
    intro y hy hzero
    have hmin_y : η_P ≤ |eval y P| := hy_min_le hy
    have hdiff_eq : eval y (polyFromVec (v_seq (ψ q₀))) - eval y P =
        ∑ g : SubDeg d D, (v_seq (ψ q₀) g - v_lim g) *
          eval y (monomial (expOfGrid g.val) (1 : ℝ)) := by
      simp only [P, polyFromVec, map_sum, eval_monomial, one_mul, ← Finset.sum_sub_distrib,
        sub_mul]
    have hMg_le_B : ∀ g : SubDeg d D, M_g g ≤ B_mon := fun g ↦ by
      have h1 : M_g g ≤ ∑ g' : SubDeg d D, M_g g' :=
        Finset.single_le_sum (fun g' _ ↦ hMg_nn g') (Finset.mem_univ g)
      dsimp [B_mon]; linarith
    have hdiff_lt : |eval y (polyFromVec (v_seq (ψ q₀))) - eval y P| < η_P / 2 := by
      calc |eval y (polyFromVec (v_seq (ψ q₀))) - eval y P|
          ≤ ∑ g : SubDeg d D, |(v_seq (ψ q₀) g - v_lim g) *
              eval y (monomial (expOfGrid g.val) (1 : ℝ))| := by
            rw [hdiff_eq]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g : SubDeg d D, |v_seq (ψ q₀) g - v_lim g| * B_mon :=
            Finset.sum_le_sum fun g _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left ((hMg_le g y hy).trans (hMg_le_B g)) (abs_nonneg _)
        _ = (∑ g : SubDeg d D, |v_seq (ψ q₀) g - v_lim g|) * B_mon := (Finset.sum_mul _ _ _).symm
        _ < η_P / 2 := (lt_div_iff₀ hB_pos).mp hq_close
    rw [hzero, zero_sub, abs_neg] at hdiff_lt
    linarith
  have hsub_Γ : Γ_hit ⊆ Γ.filter fun V ↦ (V ∩ K_paths).Nonempty := fun V hV ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hV).1, hK_hit V hV⟩
  have hcard_hit : (Γ_hit.card : ℝ) ≤
      ((Γ.filter fun V ↦ (V ∩ K_paths).Nonempty).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_Γ
  exact hcard_hit.trans (hv_bound (ψ q₀) K_paths hK_conn hK_cube_q hK_ne_q)

/-- Component-quotient formulation of Guth's variety polynomial partitioning theorem, quantifying
over `c : ConnectedComponents {y : Fin d → ℝ | eval y P ≠ 0}`. -/
theorem guth_variety_polynomial_partitioning_connectedComponents
    (d m e : ℕ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (k : ℕ), k ≤ d →
      ∀ (Γ : Finset (Set (Fin d → ℝ))),
        (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞) ∧
          ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin d) ℝ),
            r ≤ m ∧ (∀ i, (f i).totalDegree ≤ e) ∧ V = TauCeti.affineZeroLocus f) →
        ∀ D : ℕ, 1 ≤ D →
          ∃ P : MvPolynomial (Fin d) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ D ∧
            ∀ c : ConnectedComponents {y : Fin d → ℝ | eval y P ≠ 0},
              (({V ∈ (Γ : Set (Set (Fin d → ℝ))) | ∃ (y : Fin d → ℝ) (hy : eval y P ≠ 0),
                y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard : ℝ) ≤
                C₁ * (Γ.card : ℝ) / (D : ℝ) ^ (d - k) := by
  obtain ⟨C₁, hC₁, hpart⟩ := guth_variety_polynomial_partitioning d m e
  refine ⟨C₁, hC₁, fun k hk Γ hΓ D hD ↦ ?_⟩
  obtain ⟨P, hP_ne, hP_deg, hP_bound⟩ := hpart k hk Γ hΓ D hD
  refine ⟨P, hP_ne, hP_deg, fun c ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  have hset :
      ({V ∈ (Γ : Set (Set (Fin d → ℝ))) | ∃ (y : Fin d → ℝ) (hy : eval y P ≠ 0),
        y ∈ V ∧ ConnectedComponents.mk (⟨y, hy⟩ : {y | eval y P ≠ 0}) =
          ConnectedComponents.mk (⟨x, hx⟩ : {y | eval y P ≠ 0})} :
        Set (Set (Fin d → ℝ))) =
      {V ∈ (Γ : Set (Set (Fin d → ℝ))) |
        (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty} := by
    ext V
    simp only [Set.mem_sep_iff, Set.Nonempty, Set.mem_inter_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨y, hy, hyV, hmk⟩
      have hcc :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hy hx).mp hmk
      exact ⟨y, hyV, hcc ▸ mem_connectedComponentIn hy⟩
    · rintro ⟨y, hyV, hycc⟩
      have hy : eval y P ≠ 0 := connectedComponentIn_subset {y | eval y P ≠ 0} x hycc
      have hmk := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hy hx).mpr
        (connectedComponentIn_eq hycc).symm
      exact ⟨y, hy, hyV, hmk⟩
  rw [hset]
  exact hP_bound x hx

/-- Combined Guth variety polynomial partitioning and Milnor–Thom component count bound: every
partitioning polynomial `P` of degree at most `D ≥ 1` simultaneously bounds the variety incidence
per connected component by `C₁ * Γ.card / D ^ (d - k)` and has at most `2 * 3 ^ d * D ^ d`
connected components. -/
theorem guth_variety_polynomial_partitioning_with_component_bound
    (d m e : ℕ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (k : ℕ), k ≤ d →
      ∀ (Γ : Finset (Set (Fin d → ℝ))),
        (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞) ∧
          ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin d) ℝ),
            r ≤ m ∧ (∀ i, (f i).totalDegree ≤ e) ∧ V = TauCeti.affineZeroLocus f) →
        ∀ D : ℕ, 1 ≤ D →
          ∃ P : MvPolynomial (Fin d) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ D ∧
            Finite (ConnectedComponents {y : Fin d → ℝ | eval y P ≠ 0}) ∧
            Nat.card (ConnectedComponents {y : Fin d → ℝ | eval y P ≠ 0}) ≤
              2 * 3 ^ d * D ^ d ∧
            ∀ c : ConnectedComponents {y : Fin d → ℝ | eval y P ≠ 0},
              (({V ∈ (Γ : Set (Set (Fin d → ℝ))) | ∃ (y : Fin d → ℝ) (hy : eval y P ≠ 0),
                y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard : ℝ) ≤
                C₁ * (Γ.card : ℝ) / (D : ℝ) ^ (d - k) := by
  obtain ⟨C₁, hC₁, hpart⟩ := guth_variety_polynomial_partitioning_connectedComponents d m e
  refine ⟨C₁, hC₁, fun k hk Γ hΓ D hD ↦ ?_⟩
  obtain ⟨P, hP_ne, hP_deg, hP_bound⟩ := hpart k hk Γ hΓ D hD
  obtain ⟨hfin, hcard⟩ := card_connectedComponents_eval_ne_zero_le_three_pow hD P hP_deg
  exact ⟨P, hP_ne, hP_deg, hfin, hcard, hP_bound⟩

/-! ### 2. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Lean Axioms) -/

/-- Base case `k = d` (under standard Lean axioms): taking `C₁ = 1` and `P = 1` gives
`D ^ (d - d) = 1`, so every connected component of `{y | eval y P ≠ 0}` meets at most `Γ.card`
varieties in `Γ`. -/
theorem guth_variety_polynomial_partitioning_eq_dim (d m e : ℕ) :
    ∀ (Γ : Finset (Set (Fin d → ℝ))),
      (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (d : WithBot ℕ∞) ∧
        ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin d) ℝ),
          r ≤ m ∧ (∀ i, (f i).totalDegree ≤ e) ∧ V = TauCeti.affineZeroLocus f) →
      ∀ D : ℕ, 1 ≤ D →
        ∃ P : MvPolynomial (Fin d) ℝ,
          P ≠ 0 ∧ P.totalDegree ≤ D ∧
          ∀ x : Fin d → ℝ, eval x P ≠ 0 →
            (({V ∈ (Γ : Set (Set (Fin d → ℝ))) |
              (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty}).ncard : ℝ) ≤
              Γ.card := by
  refine fun Γ _ D _ ↦ ⟨1, one_ne_zero, by simp, fun x _ ↦ ?_⟩
  have hle : ({V ∈ (Γ : Set (Set (Fin d → ℝ))) |
      (V ∩ connectedComponentIn {y | eval y (1 : MvPolynomial (Fin d) ℝ) ≠ 0} x).Nonempty}).ncard ≤
      Γ.card := by
    rw [← Set.ncard_coe_finset Γ]
    exact Set.ncard_le_ncard (Set.sep_subset _ _) (Finset.finite_toSet Γ)
  exact_mod_cast hle

/-- Base case `d = 0, k = 0` (under standard Lean axioms): when `d = 0`, the full variety
partitioning bound holds with explicit constant `C₁ = 1`, proved directly via
`guth_variety_polynomial_partitioning_eq_dim 0 m e`. -/
theorem guth_variety_polynomial_partitioning_fin_zero (m e : ℕ) :
    ∀ (k : ℕ), k ≤ 0 →
    ∀ (Γ : Finset (Set (Fin 0 → ℝ))),
      (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞) ∧
        ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin 0) ℝ),
          r ≤ m ∧ (∀ i, (f i).totalDegree ≤ e) ∧ V = TauCeti.affineZeroLocus f) →
      ∀ D : ℕ, 1 ≤ D →
        ∃ P : MvPolynomial (Fin 0) ℝ,
          P ≠ 0 ∧ P.totalDegree ≤ D ∧
          ∀ x : Fin 0 → ℝ, eval x P ≠ 0 →
            (({V ∈ (Γ : Set (Set (Fin 0 → ℝ))) |
              (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty}).ncard : ℝ) ≤
              1 * (Γ.card : ℝ) / (D : ℝ) ^ (0 - k) := by
  intro k hk Γ hΓ D hD
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
  simpa only [Nat.sub_self, pow_zero, div_one, one_mul] using
    guth_variety_polynomial_partitioning_eq_dim 0 m e Γ hΓ D hD

/-- Sharpness of `1 ≤ D` (under standard Lean axioms): for `d = 1, k = 0, D = 0`, taking the
single-point collection `Γ = {{0}}` (cut out by `X 0`), any nonzero polynomial `P` of total degree
`0` is a nonzero constant, so `{y | eval y P ≠ 0} = Set.univ` and `{0}` meets its unique connected
component, violating the bound `C₁ * 1 / 0 ^ 1 = 0`. -/
theorem not_guth_variety_partitioning_deg_zero :
    ¬ (∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (Γ : Finset (Set (Fin 1 → ℝ))),
        (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (0 : WithBot ℕ∞) ∧
          ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin 1) ℝ),
            r ≤ 1 ∧ (∀ i, (f i).totalDegree ≤ 1) ∧ V = TauCeti.affineZeroLocus f) →
        ∃ P : MvPolynomial (Fin 1) ℝ,
          P ≠ 0 ∧ P.totalDegree ≤ 0 ∧
          ∀ x : Fin 1 → ℝ, eval x P ≠ 0 →
            (({V ∈ (Γ : Set (Set (Fin 1 → ℝ))) |
              (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty}).ncard : ℝ) ≤
              C₁ * (Γ.card : ℝ) / (0 : ℝ) ^ (1 - 0)) := by
  rintro ⟨C₁, -, h⟩
  let V₀ : Set (Fin 1 → ℝ) := {(0 : Fin 1 → ℝ)}
  have hV₀ : TauCeti.semialgebraicDim V₀ ≤ (0 : WithBot ℕ∞) ∧
      ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin 1) ℝ),
        r ≤ 1 ∧ (∀ i, (f i).totalDegree ≤ 1) ∧ V₀ = TauCeti.affineZeroLocus f := by
    refine ⟨(TauCeti.semialgebraicDim_singleton (0 : Fin 1 → ℝ)).le,
      1, fun _ ↦ X 0, le_rfl, fun _ ↦ by simp, ?_⟩
    ext x
    simp only [V₀, Set.mem_singleton_iff, TauCeti.mem_affineZeroLocus, eval_X]
    exact ⟨fun hx _ ↦ by simp [hx], fun hx ↦ _root_.funext fun i : Fin 1 ↦ by
      fin_cases i; exact hx 0⟩
  obtain ⟨P, hP_ne, hP_deg, hbound⟩ :=
    h {V₀} (fun V hV ↦ (Finset.mem_singleton.mp hV) ▸ hV₀)
  have hP_const : P = C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP_deg)
  have hc_ne : P.coeff 0 ≠ 0 := fun hc ↦ hP_ne (by simpa [hc] using hP_const)
  have heval_ne : ∀ y : Fin 1 → ℝ, eval y P ≠ 0 := fun y ↦ by
    conv_lhs => rw [hP_const]
    simpa using hc_ne
  have hS_univ : {y : Fin 1 → ℝ | eval y P ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall heval_ne
  have hcc_univ : connectedComponentIn {y : Fin 1 → ℝ | eval y P ≠ 0} 0 = Set.univ := by
    rw [hS_univ, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have hset_eq :
      {V ∈ (({V₀} : Finset (Set (Fin 1 → ℝ))) : Set (Set (Fin 1 → ℝ))) |
        (V ∩ connectedComponentIn {y | eval y P ≠ 0} 0).Nonempty} = {V₀} := by
    ext V
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    refine ⟨fun hV ↦ hV.1, fun hV ↦ ⟨hV, ?_⟩⟩
    rw [hV, hcc_univ, Set.inter_univ]
    exact ⟨0, rfl⟩
  have h0 := hbound 0 (heval_ne 0)
  rw [hset_eq, Set.ncard_singleton] at h0
  norm_num at h0

/-- Sharpness of `TauCeti.semialgebraicDim V ≤ k` (under standard Lean axioms): for
`d = 2, k = 0, m = 1, e = 1`, relaxing the dimension constraint from `≤ 0` to `≤ 1` invalidates the
partitioning bound. Indeed, for any `C₁ ≥ 1`, choosing `D = max 1 (Nat.ceil (2 * C₁) + 1)` and
`Γ` consisting of `D + 1` parallel horizontal lines `{x : Fin 2 → ℝ | x 1 = j}` (`j < D + 1`),
every nonzero polynomial `P` of degree at most `D` is nonvanishing at some point `(x₀, j)` on one
of those lines, forcing at least one variety to meet that point's component while
`C₁ * (D + 1) / D ^ 2 < 1`. -/
theorem not_guth_variety_partitioning_higher_dim :
    ¬ (∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (Γ : Finset (Set (Fin 2 → ℝ))),
        (∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (1 : WithBot ℕ∞) ∧
          ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin 2) ℝ),
            r ≤ 1 ∧ (∀ i, (f i).totalDegree ≤ 1) ∧ V = TauCeti.affineZeroLocus f) →
        ∀ D : ℕ, 1 ≤ D →
          ∃ P : MvPolynomial (Fin 2) ℝ,
            P ≠ 0 ∧ P.totalDegree ≤ D ∧
            ∀ x : Fin 2 → ℝ, eval x P ≠ 0 →
              (({V ∈ (Γ : Set (Set (Fin 2 → ℝ))) |
                (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty}).ncard : ℝ) ≤
                C₁ * (Γ.card : ℝ) / (D : ℝ) ^ (2 - 0)) := by
  rintro ⟨C₁, hC₁, h⟩
  let D : ℕ := max 1 (Nat.ceil (2 * C₁) + 1)
  have hD : 1 ≤ D := le_max_left _ _
  have hD_ceil : 2 * C₁ + 1 ≤ (D : ℝ) := by
    have h1 : (Nat.ceil (2 * C₁) : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith [Nat.le_ceil (2 * C₁)]
  let L : ℕ → Set (Fin 2 → ℝ) := fun j ↦ {x | x 1 = (j : ℝ)}
  have hL_inj : Function.Injective L := fun j₁ j₂ hEq ↦ by
    have hmem : (![0, (j₁ : ℝ)] : Fin 2 → ℝ) ∈ L j₂ := by
      rw [← hEq]; simp [L]
    simp only [L, Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at hmem
    exact Nat.cast_injective hmem
  let Γ : Finset (Set (Fin 2 → ℝ)) := (Finset.range (D + 1)).image L
  have hΓ_card : Γ.card = D + 1 := by
    rw [Finset.card_image_of_injective _ hL_inj, Finset.card_range]
  have hΓ_hyp : ∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ (1 : WithBot ℕ∞) ∧
      ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin 2) ℝ),
        r ≤ 1 ∧ (∀ i, (f i).totalDegree ≤ 1) ∧ V = TauCeti.affineZeroLocus f := by
    intro V hV
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hV
    refine ⟨?_, 1, fun _ ↦ X 1 - C (j : ℝ), le_rfl, fun _ ↦ ?_, ?_⟩
    · let e : (Fin 1 → ℝ) → Fin 2 → ℝ := fun t ↦ ![t 0, (j : ℝ)]
      have he : IsEmbedding e :=
        .of_comp (by fun_prop) (g := fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ x 0) (by fun_prop) <| by
          convert (Homeomorph.refl (Fin 1 → ℝ)).isEmbedding using 1
          ext t i; fin_cases i; simp [e]
      have himg : e '' Set.univ = L j := by
        ext x; constructor
        · rintro ⟨t, -, rfl⟩; simp [L, e]
        · intro hx
          refine ⟨fun _ ↦ x 0, Set.mem_univ _, ?_⟩
          ext i; fin_cases i
          · rfl
          · exact hx.symm
      rw [← himg, TauCeti.semialgebraicDim_image_of_isEmbedding he, TauCeti.semialgebraicDim_univ]
      exact le_rfl
    · rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      have hneg : (-C (j : ℝ) : MvPolynomial (Fin 2) ℝ) = C (-(j : ℝ)) := by simp
      rw [hneg, totalDegree_C, totalDegree_X]
      exact max_le le_rfl (Nat.zero_le 1)
    · ext x
      simp [L, TauCeti.mem_affineZeroLocus, sub_eq_zero]
  obtain ⟨P, hP_ne, hP_deg, hbound⟩ := h Γ hΓ_hyp D hD
  have hne_pt : ∃ x₀ : ℝ, ∃ j ∈ Finset.range (D + 1), eval ![x₀, (j : ℝ)] P ≠ 0 := by
    by_contra hzero
    push Not at hzero
    let q : Polynomial (MvPolynomial (Fin 1) ℝ) :=
      (finSuccEquiv ℝ 1) (rename (Equiv.swap (0 : Fin 2) 1) P)
    have hq_deg : q.natDegree ≤ D := by
      have h1 := MvPolynomial.natDegree_finSuccEquiv (rename (Equiv.swap (0 : Fin 2) 1) P)
      have h2 : (rename (Equiv.swap (0 : Fin 2) 1) P).degreeOf 0 ≤
          (rename (Equiv.swap (0 : Fin 2) 1) P).totalDegree :=
        MvPolynomial.degreeOf_le_totalDegree _ 0
      have h3 : (rename (Equiv.swap (0 : Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
        MvPolynomial.totalDegree_rename_le _ _
      exact h1.le.trans (h2.trans (h3.trans hP_deg))
    have hex_x0 : ∃ x₀ : ℝ, Polynomial.map (eval (fun _ : Fin 1 ↦ x₀)) q ≠ 0 := by
      by_contra hq_all
      push Not at hq_all
      have hq_zero : q = 0 := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
        rw [Polynomial.coeff_zero]
        apply MvPolynomial.funext
        intro x
        have h := congrArg (fun p : Polynomial ℝ ↦ p.coeff k) (hq_all (x 0))
        have hx_eq : (fun _ : Fin 1 ↦ x 0) = x :=
          _root_.funext fun i : Fin 1 ↦ by fin_cases i; rfl
        simpa [Polynomial.coeff_map, hx_eq] using h
      have hP_zero : P = 0 := by
        have hren : rename (Equiv.swap (0 : Fin 2) 1) P = 0 :=
          (finSuccEquiv ℝ 1).injective (by simpa [q] using hq_zero)
        exact (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective) (by simpa using hren)
      exact hP_ne hP_zero
    obtain ⟨x₀, hqx0⟩ := hex_x0
    let r : Polynomial ℝ := Polynomial.map (eval (fun _ : Fin 1 ↦ x₀)) q
    have hr_deg : r.natDegree ≤ D := (Polynomial.natDegree_map_le).trans hq_deg
    have hr_roots : r.roots.card ≤ D := (Polynomial.card_roots' r).trans hr_deg
    let js : Finset ℝ := (Finset.range (D + 1)).image (fun j : ℕ ↦ (j : ℝ))
    have hjs_card : js.card = D + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hnot_sub : ¬ (js ⊆ r.roots.toFinset) := fun hsub ↦ by
      have hle : js.card ≤ r.roots.toFinset.card := Finset.card_le_card hsub
      have hle2 : r.roots.toFinset.card ≤ r.roots.card := Multiset.toFinset_card_le _
      omega
    obtain ⟨y, hy_js, hy_nroot⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hy_js
    have hev_r : r.eval (j : ℝ) ≠ 0 := by
      intro hev
      exact hy_nroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqx0).mpr hev))
    have hev_eq : r.eval (j : ℝ) = eval ![x₀, (j : ℝ)] P := by
      have hev₁ : r.eval (j : ℝ) =
          eval (fun _ : Fin 1 ↦ x₀) (Polynomial.eval (C (j : ℝ)) q) := by
        rw [Polynomial.eval_map]
        change Polynomial.eval₂ (eval (fun _ : Fin 1 ↦ x₀)) (j : ℝ) q =
          eval (fun _ : Fin 1 ↦ x₀) (Polynomial.eval (C (j : ℝ)) q)
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hev₁, eval_polynomial_eval_finSuccEquiv, eval_rename]
      refine congrArg (fun v ↦ eval v P) (_root_.funext fun i : Fin 2 ↦ ?_)
      rw [Function.comp_apply, eval_C]
      match i with
      | 0 => simp [Equiv.swap_apply_left]; rfl
      | 1 => simp [Equiv.swap_apply_right]
    exact hev_r (hev_eq.trans (hzero x₀ j hj_mem))
  obtain ⟨x₀, j, hj_mem, hP_pt⟩ := hne_pt
  let x : Fin 2 → ℝ := ![x₀, (j : ℝ)]
  have hL_mem_Γ : L j ∈ (Γ : Set (Set (Fin 2 → ℝ))) := Finset.mem_image_of_mem L hj_mem
  have hx_mem_L : x ∈ L j := by simp [L, x]
  let S_int : Set (Set (Fin 2 → ℝ)) :=
    {V ∈ (Γ : Set (Set (Fin 2 → ℝ))) | (V ∩ connectedComponentIn {y | eval y P ≠ 0} x).Nonempty}
  have hS_fin : S_int.Finite := (Finset.finite_toSet Γ).subset (Set.sep_subset _ _)
  have hS_pos : 0 < S_int.ncard :=
    (Set.ncard_pos hS_fin).mpr
      ⟨L j, hL_mem_Γ, ⟨x, hx_mem_L, mem_connectedComponentIn hP_pt⟩⟩
  have h1 : (1 : ℝ) ≤ (S_int.ncard : ℝ) := by exact_mod_cast hS_pos
  have h2 := hbound x hP_pt
  rw [hΓ_card, Nat.sub_zero] at h2
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hD
  have hlt : C₁ * ((D + 1 : ℕ) : ℝ) / (D : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hD_pos 2)]
    push_cast
    nlinarith
  linarith

/-- Vanishing of `P` collapses `{x : Fin d → ℝ | eval x P ≠ 0}` to the empty set, explaining why
`P ≠ 0` is essential in Guth's partitioning theorem. -/
theorem eval_ne_zero_eq_empty_of_eq_zero {d : ℕ} {P : MvPolynomial (Fin d) ℝ} (hP : P = 0) :
    {x : Fin d → ℝ | eval x P ≠ 0} = ∅ := by
  simp [hP]

end PaperLib.MvPolynomial
