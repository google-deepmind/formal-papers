/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Koszul Complex and Vasilescu's Self-Adjoint Koszul Operator

Exterior-Hilbert Koszul cochain complex, creation/annihilation coordinate operators, and Vasilescu's
self-adjoint Koszul operator for finite tuples of bounded linear operators on complex inner
product and Hilbert spaces, proved under standard Lean axioms:

* `ContinuousLinearMap.KoszulSpace`, `ContinuousLinearMap.KoszulDegreeSpace`: the exterior-Hilbert
  carrier `ℓ²(Finset (Fin d), H)` and its homogeneous degree-`p` summands.
* `ContinuousLinearMap.koszulSign`, `ContinuousLinearMap.koszulTerm`,
  `ContinuousLinearMap.koszulCoTerm`, `ContinuousLinearMap.koszulDiff`,
  `ContinuousLinearMap.koszulCochain`: shuffle signs, creation/annihilation coordinate operators,
  the total exterior differential `δ_T`, its Hilbert adjoint formula, `δ_T ^ 2 = 0` for commuting
  tuples, and equivalence between total exactness and graded cochain exactness in all degrees.
* `ContinuousLinearMap.vasilescuOp`, `ContinuousLinearMap.isSelfAdjoint_vasilescuOp`,
  `ContinuousLinearMap.vasilescuOp_sq`, `ContinuousLinearMap.vasilescuOp_smul_one_sq`,
  `ContinuousLinearMap.koszulDiff_exact_of_isUnit_coord`,
  `ContinuousLinearMap.koszulDiff_exact_iff_isUnit_vasilescuOp`: Vasilescu's self-adjoint
  operator `α_T = δ_T + δ_T†`, its square `δ_T† δ_T + δ_T δ_T†`, scalar anticommutation
  identities, invertibility-under-coordinate-unit criteria, and Vasilescu's characterization of
  Koszul exactness.
* `ContinuousLinearMap.koszulDiff_exact_iff_of_intertwine`,
  `ContinuousLinearMap.koszulDiff_exact_directSum`: invariance of Koszul exactness under
  intertwining topological linear isomorphisms and orthogonal/complementary direct-sum splittings.

## References

* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Submodule Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

section KoszulComplex

/-- The exterior Hilbert carrier $\Lambda(\mathbb{C}^d) \otimes_2 H$, realized canonically as the
$\ell^2$-direct sum of copies of $H$ indexed by `Finset (Fin d)`. -/
abbrev KoszulSpace (d : ℕ) (H : Type*) : Type _ :=
  PiLp 2 (fun _ : Finset (Fin d) ↦ H)

/-- The homogeneous degree-$p$ summand $\Lambda^p(\mathbb{C}^d) \otimes_2 H$ of `KoszulSpace d H`,
indexed by subsets of `Fin d` of cardinality $p$. -/
abbrev KoszulDegreeSpace (d p : ℕ) (H : Type*) : Type _ :=
  PiLp 2 (fun _ : {S : Finset (Fin d) // S.card = p} ↦ H)

/-- The Koszul exterior creation/annihilation shuffle sign $(-1)^{\#\{i \in S : i < j\}}$. -/
def koszulSign {d : ℕ} (j : Fin d) (S : Finset (Fin d)) : ℝ :=
  (-1 : ℝ) ^ (S.filter (· < j)).card

/-- Definition unfolding for `koszulSign`. -/
theorem koszulSign_def {d : ℕ} (j : Fin d) (S : Finset (Fin d)) :
    koszulSign j S = (-1 : ℝ) ^ (S.filter (· < j)).card := by rfl

@[simp, grind =]
theorem koszulSign_empty {d : ℕ} (j : Fin d) : koszulSign j ∅ = 1 := by simp [koszulSign_def]

@[simp, grind =]
theorem koszulSign_erase_self {d : ℕ} (j : Fin d) (S : Finset (Fin d)) :
    koszulSign j (S.erase j) = koszulSign j S := by
  have h : (S.erase j).filter (· < j) = S.filter (· < j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨hlt.ne, hx⟩, hlt⟩⟩
  simp [koszulSign_def, h]

@[simp, grind =]
theorem koszulSign_insert_self {d : ℕ} (j : Fin d) (S : Finset (Fin d)) :
    koszulSign j (insert j S) = koszulSign j S := by
  have h : (insert j S).filter (· < j) = S.filter (· < j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left hlt.ne, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
  simp [koszulSign_def, h]

@[simp, grind =]
theorem koszulSign_mul_self {d : ℕ} (j : Fin d) (S : Finset (Fin d)) :
    koszulSign j S * koszulSign j S = 1 := by
  rw [koszulSign_def, ← mul_pow]; norm_num

@[simp, grind =]
private lemma koszulSign_complex_mul_self {d : ℕ} (j : Fin d) (S : Finset (Fin d)) :
    (koszulSign j S : ℂ) * (koszulSign j S : ℂ) = 1 := by
  exact_mod_cast koszulSign_mul_self j S

private lemma koszulSign_insert_of_lt {d : ℕ} {j k : Fin d} (hjk : j < k)
    {S : Finset (Fin d)} (hj : j ∉ S) :
    koszulSign k (insert j S) = -koszulSign k S := by
  have h : (insert j S).filter (· < k) = insert j (S.filter (· < k)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ ↦ hx.elim Or.inl fun hxS ↦ Or.inr ⟨hxS, hlt⟩,
      fun hx ↦ hx.elim (fun hxj ↦ ⟨Or.inl hxj, hxj ▸ hjk⟩) fun ⟨hxS, hlt⟩ ↦ ⟨Or.inr hxS, hlt⟩⟩
  rw [koszulSign_def, koszulSign_def, h, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
  ring

private lemma koszulSign_insert_of_gt {d : ℕ} {j k : Fin d} (hkj : k < j)
    (S : Finset (Fin d)) :
    koszulSign k (insert j S) = koszulSign k S := by
  have h : (insert j S).filter (· < k) = S.filter (· < k) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left ?_, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
    rintro rfl; exact lt_asymm hkj hlt
  simp [koszulSign_def, h]

private lemma koszulSign_mem_anticomm {d : ℕ} {j k : Fin d} (hjk : j ≠ k)
    {U : Finset (Fin d)} (hj : j ∈ U) (hk : k ∈ U) :
    koszulSign j U * koszulSign k (U.erase j) +
      koszulSign k U * koszulSign j (U.erase k) = 0 := by
  let S := (U.erase j).erase k
  have hjS : j ∉ S := by simp [S, Finset.mem_erase]
  have hkS : k ∉ S := by simp [S]
  have hUj : U.erase j = insert k S := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun ⟨hxj, hxU⟩ ↦ by by_cases hxk : x = k <;> simp [hxk, hxj, hxU],
      fun hx ↦ hx.elim (fun h ↦ h ▸ ⟨hjk.symm, hk⟩) fun ⟨_, hxj, hxU⟩ ↦ ⟨hxj, hxU⟩⟩
  have hUk : U.erase k = insert j S := by
    ext x; simp only [S, Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun ⟨hxk, hxU⟩ ↦ by by_cases hxj : x = j <;> simp [hxj, hxk, hxU],
      fun hx ↦ hx.elim (fun h ↦ h ▸ ⟨hjk, hj⟩) fun ⟨hxk, _, hxU⟩ ↦ ⟨hxk, hxU⟩⟩
  rw [← koszulSign_erase_self j U, ← koszulSign_erase_self k U, hUj, hUk,
    koszulSign_insert_self, koszulSign_insert_self]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [koszulSign_insert_of_gt hlt, koszulSign_insert_of_lt hlt hjS]; ring
  · rw [koszulSign_insert_of_lt hgt hkS, koszulSign_insert_of_gt hgt]; ring

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def piLpSingleCLM {ι : Type*} [DecidableEq ι] (i : ι) :
    H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) i

@[simp]
private lemma piLpSingleCLM_ofLp {ι : Type*} [DecidableEq ι] (i j : ι) (x : H) :
    (piLpSingleCLM i x).ofLp j = if j = i then x else 0 := by
  simp [piLpSingleCLM]

/-- The Koszul exterior creation coordinate operator $e_j \wedge A$ acting on `KoszulSpace d H`. -/
noncomputable def koszulTerm {d : ℕ} (j : Fin d) (A : H →L[ℂ] H) :
    KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  ∑ U : Finset (Fin d) with j ∈ U,
    (koszulSign j U : ℂ) •
      (piLpSingleCLM U ∘L A ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (U.erase j))

/-- Definition unfolding for `koszulTerm`. -/
theorem koszulTerm_def {d : ℕ} (j : Fin d) (A : H →L[ℂ] H) :
    koszulTerm j A =
      ∑ U : Finset (Fin d) with j ∈ U,
        (koszulSign j U : ℂ) •
          ((PiLp.continuousLinearEquiv 2 ℂ
              (fun _ : Finset (Fin d) ↦ H)).symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.single ℂ (fun _ : Finset (Fin d) ↦ H) U ∘L
            A ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (U.erase j)) := by rfl

/-- Coordinate evaluation of the Koszul creation operator `koszulTerm j A`. -/
@[simp, grind =]
theorem koszulTerm_apply {d : ℕ} (j : Fin d) (A : H →L[ℂ] H)
    (ψ : KoszulSpace d H) (V : Finset (Fin d)) :
    (koszulTerm j A ψ).ofLp V =
      if j ∈ V then (koszulSign j V : ℂ) • A (ψ.ofLp (V.erase j)) else 0 := by
  rw [koszulTerm, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [smul_apply, WithLp.ofLp_smul, Pi.smul_apply, coe_comp, Function.comp_apply,
    PiLp.proj_apply, piLpSingleCLM_ofLp]
  by_cases hj : j ∈ V
  · rw [Finset.sum_eq_single V]
    · simp [hj]
    · intro U _ hUV; simp [hUV.symm]
    · intro hV; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hj⟩) hV
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    have hUV : V ≠ U := fun h ↦ hj (h ▸ (Finset.mem_filter.mp hU).2)
    simp [hUV]

/-- The Koszul exterior annihilation coordinate operator $e_j^* \lrcorner B$ acting on
`KoszulSpace d H`. -/
noncomputable def koszulCoTerm {d : ℕ} (j : Fin d) (B : H →L[ℂ] H) :
    KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  ∑ S : Finset (Fin d) with j ∉ S,
    (koszulSign j S : ℂ) •
      (piLpSingleCLM S ∘L B ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (insert j S))

/-- Definition unfolding for `koszulCoTerm`. -/
theorem koszulCoTerm_def {d : ℕ} (j : Fin d) (B : H →L[ℂ] H) :
    koszulCoTerm j B =
      ∑ S : Finset (Fin d) with j ∉ S,
        (koszulSign j S : ℂ) •
          ((PiLp.continuousLinearEquiv 2 ℂ
              (fun _ : Finset (Fin d) ↦ H)).symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.single ℂ (fun _ : Finset (Fin d) ↦ H) S ∘L
            B ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (insert j S)) := by rfl

/-- Coordinate evaluation of the Koszul annihilation operator `koszulCoTerm j B`. -/
@[simp, grind =]
theorem koszulCoTerm_apply {d : ℕ} (j : Fin d) (B : H →L[ℂ] H)
    (ψ : KoszulSpace d H) (V : Finset (Fin d)) :
    (koszulCoTerm j B ψ).ofLp V =
      if j ∉ V then (koszulSign j V : ℂ) • B (ψ.ofLp (insert j V)) else 0 := by
  rw [koszulCoTerm, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [smul_apply, WithLp.ofLp_smul, Pi.smul_apply, coe_comp, Function.comp_apply,
    PiLp.proj_apply, piLpSingleCLM_ofLp]
  by_cases hj : j ∉ V
  · rw [Finset.sum_eq_single V]
    · simp [hj]
    · intro S _ hSV; simp [hSV.symm]
    · intro hV; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hj⟩) hV
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hVS : V ≠ S := fun h ↦ (Finset.mem_filter.mp hS).2 (h ▸ not_not.mp hj)
    simp [hVS]

private lemma koszulTerm_mul_koszulCoTerm_add_of_ne {d : ℕ} {j k : Fin d} (hjk : j ≠ k)
    (A B : H →L[ℂ] H) (hAB : Commute A B) :
    koszulTerm j A * koszulCoTerm k B + koszulCoTerm k B * koszulTerm j A = 0 := by
  ext ψ U
  simp only [add_apply, mul_apply_eq_comp, zero_apply, WithLp.ofLp_add, Pi.add_apply,
    PiLp.zero_apply]
  change (koszulTerm j A (koszulCoTerm k B ψ)).ofLp U +
      (koszulCoTerm k B (koszulTerm j A ψ)).ofLp U = 0
  rw [koszulTerm_apply j A (koszulCoTerm k B ψ) U,
    koszulCoTerm_apply k B (koszulTerm j A ψ) U]
  by_cases hj : j ∈ U
  · by_cases hk : k ∈ U
    · simp [hj, hk, koszulCoTerm_apply, hjk.symm]
    · have hk1 : k ∉ U.erase j := by simp [Finset.mem_erase, hk]
      have hj2 : j ∈ insert k U := Finset.mem_insert_of_mem hj
      have herase : (insert k U).erase j = insert k (U.erase j) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hxj, hxkU⟩ ↦ hxkU.elim Or.inl fun hxU ↦ Or.inr ⟨hxj, hxU⟩,
          fun hx ↦ hx.elim (fun hxk ↦ ⟨hxk ▸ hjk.symm, Or.inl hxk⟩)
            fun ⟨hxj, hxU⟩ ↦ ⟨hxj, Or.inr hxU⟩⟩
      simp only [hj, ↓reduceIte, hk, not_false_eq_true, koszulCoTerm_apply, hk1,
        koszulTerm_apply, hj2, herase, map_smul, smul_smul]
      rw [show B (A (ψ.ofLp (insert k (U.erase j)))) = A (B (ψ.ofLp (insert k (U.erase j)))) from
        DFunLike.congr_fun hAB.symm.eq _, ← add_smul]
      let S := U.erase j
      have hjS : j ∉ S := Finset.notMem_erase j U
      have hkS : k ∉ S := hk1
      have hU : U = insert j S := (Finset.insert_erase hj).symm
      have hsignR : koszulSign j U * koszulSign k (U.erase j) +
          koszulSign k U * koszulSign j (insert k U) = 0 := by
        change koszulSign j U * koszulSign k S + koszulSign k U * koszulSign j (insert k U) = 0
        rw [hU, Finset.insert_comm k j S, koszulSign_insert_self, koszulSign_insert_self]
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [koszulSign_insert_of_lt hlt hjS, koszulSign_insert_of_gt hlt]; ring
        · rw [koszulSign_insert_of_gt hgt, koszulSign_insert_of_lt hgt hkS]; ring
      have hsignC : (koszulSign j U : ℂ) * (koszulSign k (U.erase j) : ℂ) +
          (koszulSign k U : ℂ) * (koszulSign j (insert k U) : ℂ) = 0 := by exact_mod_cast hsignR
      rw [hsignC, zero_smul]
  · by_cases hk : k ∈ U
    · simp [hj, hk]
    · have hj2 : j ∉ insert k U := by simp [Finset.mem_insert, hjk, hj]
      simp [hj, hk, koszulTerm_apply, hj2]

/-- The bounded exterior creation differential $\delta_T$ of a $d$-tuple of operators
$T : \mathrm{Fin}\,d \to (H \toL[\mathbb{C}] H)$ on `KoszulSpace d H`. -/
noncomputable def koszulDiff {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  ∑ j : Fin d, koszulTerm j (T j)

/-- Definition unfolding for `koszulDiff`. -/
theorem koszulDiff_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    koszulDiff T = ∑ j : Fin d,
      ∑ U : Finset (Fin d) with j ∈ U,
        (koszulSign j U : ℂ) •
          ((PiLp.continuousLinearEquiv 2 ℂ
              (fun _ : Finset (Fin d) ↦ H)).symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.single ℂ (fun _ : Finset (Fin d) ↦ H) U ∘L
            T j ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) (U.erase j)) := by rfl

@[simp, grind =]
theorem koszulDiff_apply {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (ψ : KoszulSpace d H) (U : Finset (Fin d)) :
    koszulDiff T ψ U =
      ∑ j ∈ U, (koszulSign j (U.erase j) : ℂ) • T j (ψ (U.erase j)) := by
  rw [koszulDiff, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [koszulTerm_apply, koszulSign_erase_self]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

@[simp, grind =]
theorem koszulDiff_zero {d : ℕ} : koszulDiff (0 : Fin d → H →L[ℂ] H) = 0 := by ext ψ U; simp

theorem koszulDiff_add {d : ℕ} (S T : Fin d → H →L[ℂ] H) :
    koszulDiff (S + T) = koszulDiff S + koszulDiff T := by
  ext ψ U; simp [Finset.sum_add_distrib, smul_add]

theorem koszulDiff_sub {d : ℕ} (S T : Fin d → H →L[ℂ] H) :
    koszulDiff (S - T) = koszulDiff S - koszulDiff T := by
  ext ψ U; simp [Finset.sum_sub_distrib, smul_sub]

/-- The graded Koszul cochain operator $\delta^p_T$ mapping homogeneous degree-$p$ exterior vectors
to degree-$(p + 1)$ exterior vectors. -/
noncomputable def koszulCochain {d : ℕ} (T : Fin d → H →L[ℂ] H) (p : ℕ) :
    KoszulDegreeSpace d p H →L[ℂ] KoszulDegreeSpace d (p + 1) H :=
  (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : {S : Finset (Fin d) // S.card = p + 1} ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun U ↦
      ∑ j : Fin d,
        if hj : j ∈ U.val then
          (koszulSign j (U.val.erase j) : ℂ) •
            (T j ∘L PiLp.proj 2 (fun _ : {S : Finset (Fin d) // S.card = p} ↦ H)
              ⟨U.val.erase j, by rw [Finset.card_erase_of_mem hj, U.property, Nat.add_sub_cancel]⟩)
        else 0

/-- Definition unfolding for `koszulCochain`. -/
theorem koszulCochain_def {d : ℕ} (T : Fin d → H →L[ℂ] H) (p : ℕ) :
    koszulCochain T p =
      (PiLp.continuousLinearEquiv 2 ℂ
          (fun _ : {S : Finset (Fin d) // S.card = p + 1} ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun U ↦
          ∑ j : Fin d,
            if hj : j ∈ U.val then
              (koszulSign j (U.val.erase j) : ℂ) •
                (T j ∘L PiLp.proj 2 (fun _ : {S : Finset (Fin d) // S.card = p} ↦ H)
                  ⟨U.val.erase j, by rw [Finset.card_erase_of_mem hj, U.property,
                    Nat.add_sub_cancel]⟩)
            else 0 := by rfl

@[simp, grind =]
theorem koszulCochain_apply {d : ℕ} (T : Fin d → H →L[ℂ] H) (p : ℕ)
    (ψ : KoszulDegreeSpace d p H) (U : {S : Finset (Fin d) // S.card = p + 1}) :
    koszulCochain T p ψ U =
      ∑ j ∈ U.val.attach,
        (koszulSign j.val (U.val.erase j.val) : ℂ) •
          T j.val (ψ ⟨U.val.erase j.val,
            by rw [Finset.card_erase_of_mem j.property, U.property, Nat.add_sub_cancel]⟩) := by
  simp only [koszulCochain, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, pi_apply, sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U.val)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ U.val),
      (if hj : x ∈ U.val then
        (koszulSign x (U.val.erase x) : ℂ) •
          (T x ∘L PiLp.proj 2 (fun _ : {S : Finset (Fin d) // S.card = p} ↦ H)
            ⟨U.val.erase x, by rw [Finset.card_erase_of_mem hj, U.property, Nat.add_sub_cancel]⟩)
      else 0) ψ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  rw [hzero, add_zero, ← Finset.sum_attach]
  refine Finset.sum_nbij (fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun ⟨j, hj⟩ _ ↦ ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩,
      Finset.mem_attach _ _, rfl⟩)
    fun ⟨j, hj⟩ _ ↦ by simp [(Finset.mem_filter.mp hj).2]

/-- For a commuting tuple $T$, the exterior Koszul differential satisfies $\delta_T^2 = 0$. -/
theorem koszulDiff_sq_eq_zero {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    koszulDiff T * koszulDiff T = 0 := by
  ext ψ U
  simp only [mul_apply_eq_comp, zero_apply, PiLp.zero_apply, koszulDiff_apply,
    koszulSign_erase_self]
  change ∑ j ∈ U, (koszulSign j U : ℂ) • T j
    (∑ k ∈ U.erase j, (koszulSign k (U.erase j) : ℂ) • T k (ψ ((U.erase j).erase k))) = 0
  calc ∑ j ∈ U, (koszulSign j U : ℂ) • T j
          (∑ k ∈ U.erase j, (koszulSign k (U.erase j) : ℂ) • T k (ψ ((U.erase j).erase k)))
      = ∑ p ∈ (U ×ˢ U).filter (fun p ↦ p.2 ≠ p.1),
          ((koszulSign p.1 U * koszulSign p.2 (U.erase p.1) : ℝ) : ℂ) •
            T p.1 (T p.2 (ψ ((U.erase p.1).erase p.2))) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hUE : U.erase j = U.filter (· ≠ j) := by
          ext k; simp [Finset.mem_erase, and_comm]
        rw [map_sum, Finset.smul_sum]
        conv_lhs => rw [hUE, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hkj
        · rw [map_smul, smul_smul, Complex.ofReal_mul, hUE]
        · rfl
    _ = 0 := by
        refine Finset.sum_involution (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ fun _ _ ↦ rfl
        · rintro ⟨j, k⟩ hp
          dsimp only
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          have herase : (U.erase k).erase j = (U.erase j).erase k := by
            ext x; simp [Finset.mem_erase, and_left_comm]
          have hcomm : T k (T j (ψ ((U.erase j).erase k))) =
              T j (T k (ψ ((U.erase j).erase k))) :=
            DFunLike.congr_fun (hT k j).eq _
          rw [herase, hcomm, ← add_smul]
          have hsign : ((koszulSign j U * koszulSign k (U.erase j) : ℝ) : ℂ) +
              ((koszulSign k U * koszulSign j (U.erase k) : ℝ) : ℂ) = 0 := by
            exact_mod_cast koszulSign_mem_anticomm hp.2.symm hp.1.1 hp.1.2
          rw [hsign, zero_smul]
        · rintro ⟨j, k⟩ hp _ hswap
          exact absurd (Prod.mk.inj hswap).1 (Finset.mem_filter.mp hp).2
        · rintro ⟨j, k⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

private noncomputable def koszulDegreeIncl {d : ℕ} (p : ℕ) :
    KoszulDegreeSpace d p H →L[ℂ] KoszulSpace d H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun S ↦
      if h : S.card = p then
        PiLp.proj 2 (fun _ : {U : Finset (Fin d) // U.card = p} ↦ H) ⟨S, h⟩
      else 0

private noncomputable def koszulDegreeProj {d : ℕ} (p : ℕ) :
    KoszulSpace d H →L[ℂ] KoszulDegreeSpace d p H :=
  (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : {U : Finset (Fin d) // U.card = p} ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun U ↦ PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) U.val

@[simp]
private lemma koszulDegreeIncl_apply {d : ℕ} (p : ℕ) (ψ : KoszulDegreeSpace d p H)
    (S : Finset (Fin d)) :
    (koszulDegreeIncl p ψ).ofLp S = if h : S.card = p then ψ.ofLp ⟨S, h⟩ else 0 := by
  simp only [koszulDegreeIncl, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, pi_apply]
  split_ifs <;> rfl

@[simp]
private lemma koszulDegreeProj_apply {d : ℕ} (p : ℕ) (φ : KoszulSpace d H)
    (U : {S : Finset (Fin d) // S.card = p}) :
    (koszulDegreeProj p φ).ofLp U = φ.ofLp U.val := rfl

private lemma koszulDegreeProj_koszulDegreeIncl {d : ℕ} (p q : ℕ)
    (ψ : KoszulDegreeSpace d p H) :
    koszulDegreeProj q (koszulDegreeIncl p ψ) = if h : p = q then h ▸ ψ else 0 := by
  split_ifs with h
  · subst h; ext U; simp [U.property]
  · ext U; simp [show U.val.card ≠ p from fun hc ↦ h (hc.symm.trans U.property)]

private lemma koszulDegreeProj_zero_koszulDiff {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (φ : KoszulSpace d H) : koszulDegreeProj 0 (koszulDiff T φ) = 0 := by
  ext ⟨U, hU⟩
  simp only [koszulDegreeProj_apply, PiLp.zero_apply]
  rw [Finset.card_eq_zero.mp hU]
  exact koszulDiff_apply T φ ∅ |>.trans (by simp)

private lemma koszulDegreeProj_succ_koszulDiff {d : ℕ} (T : Fin d → H →L[ℂ] H) (p : ℕ)
    (φ : KoszulSpace d H) :
    koszulDegreeProj (p + 1) (koszulDiff T φ) = koszulCochain T p (koszulDegreeProj p φ) := by
  ext U
  change koszulDiff T φ U.val = koszulCochain T p (koszulDegreeProj p φ) U
  rw [koszulDiff_apply, koszulCochain_apply, ← Finset.sum_attach (s := U.val)]
  rfl

private lemma koszulDiff_eq_zero_iff_forall_proj {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (φ : KoszulSpace d H) :
    koszulDiff T φ = 0 ↔ ∀ p : ℕ, koszulCochain T p (koszulDegreeProj p φ) = 0 := by
  constructor
  · intro h p
    rw [← koszulDegreeProj_succ_koszulDiff, h, map_zero]
  · intro h
    ext U
    cases hcard : U.card with
    | zero =>
      rw [Finset.card_eq_zero.mp hcard]
      exact koszulDiff_apply T φ ∅ |>.trans (by simp)
    | succ p =>
      simpa using congr_fun (congr_arg WithLp.ofLp
        ((koszulDegreeProj_succ_koszulDiff T p φ).trans (h p))) ⟨U, hcard⟩

/-- Graded Koszul cochain maps satisfy $\delta^{p+1}_T \circ \delta^p_T = 0$ for commuting $T$. -/
theorem koszulCochain_comp_eq_zero {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) (p : ℕ) :
    (koszulCochain T (p + 1)).comp (koszulCochain T p) = 0 := by
  ext ψ U
  have h1 := koszulDegreeProj_succ_koszulDiff T (p + 1) (koszulDiff T (koszulDegreeIncl p ψ))
  have h2 := koszulDegreeProj_succ_koszulDiff T p (koszulDegreeIncl p ψ)
  simp only [koszulDegreeProj_koszulDegreeIncl, ↓reduceDIte] at h2
  have hsq : koszulDiff T (koszulDiff T (koszulDegreeIncl p ψ)) = 0 :=
    DFunLike.congr_fun (koszulDiff_sq_eq_zero hT) _
  rw [hsq, map_zero, h2] at h1
  simpa using congr_fun (congr_arg WithLp.ofLp h1.symm) U

/-- Exactness of the total Koszul differential $\delta_T$ on `KoszulSpace d H` is equivalent to
exactness of the graded Koszul cochain sequence in every degree. -/
theorem koszulDiff_exact_iff_forall_koszulCochain {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    Exact (koszulDiff T) (koszulDiff T) ↔
      LinearMap.ker (koszulCochain T 0).toLinearMap = ⊥ ∧
      ∀ p : ℕ, Exact (koszulCochain T p) (koszulCochain T (p + 1)) := by
  constructor
  · intro hex
    refine ⟨eq_bot_iff.mpr fun ψ₀ hψ₀ ↦ ?_, fun p ψ ↦ ⟨fun hψ ↦ ?_, ?_⟩⟩
    · have hker : koszulDiff T (koszulDegreeIncl 0 ψ₀) = 0 := by
        rw [koszulDiff_eq_zero_iff_forall_proj]
        intro q
        rw [koszulDegreeProj_koszulDegreeIncl]
        split_ifs with hq
        · subst hq; exact hψ₀
        · simp
      obtain ⟨η, hη⟩ := (hex _).mp hker
      have h0 := congr_arg (koszulDegreeProj 0) hη
      simpa [koszulDegreeProj_zero_koszulDiff, koszulDegreeProj_koszulDegreeIncl] using h0.symm
    · have hker : koszulDiff T (koszulDegreeIncl (p + 1) ψ) = 0 := by
        rw [koszulDiff_eq_zero_iff_forall_proj]
        intro q
        rw [koszulDegreeProj_koszulDegreeIncl]
        split_ifs with hq
        · subst hq; exact hψ
        · simp
      obtain ⟨η, hη⟩ := (hex _).mp hker
      refine ⟨koszulDegreeProj p η, ?_⟩
      have hp := congr_arg (koszulDegreeProj (p + 1)) hη
      simpa [koszulDegreeProj_succ_koszulDiff, koszulDegreeProj_koszulDegreeIncl] using hp
    · rintro ⟨ξ, rfl⟩
      have hcomp : koszulDiff T (koszulDiff T (koszulDegreeIncl p ξ)) = 0 :=
        (hex _).mpr ⟨koszulDegreeIncl p ξ, rfl⟩
      have hproj := congr_arg (koszulDegreeProj (p + 2)) hcomp
      simpa [koszulDegreeProj_succ_koszulDiff, koszulDegreeProj_koszulDegreeIncl] using hproj
  · rintro ⟨hker0, hexp⟩ φ
    constructor
    · intro hφ
      rw [koszulDiff_eq_zero_iff_forall_proj] at hφ
      have hφ0 : koszulDegreeProj 0 φ = 0 := by
        have hmem : koszulDegreeProj 0 φ ∈ LinearMap.ker (koszulCochain T 0).toLinearMap := hφ 0
        rwa [hker0, Submodule.mem_bot] at hmem
      choose η hη using fun p ↦ (hexp p (koszulDegreeProj (p + 1) φ)).mp (hφ (p + 1))
      refine ⟨∑ p ∈ Finset.range (d + 1), koszulDegreeIncl p (η p), ?_⟩
      ext U
      cases hcard : U.card with
      | zero =>
        have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
        subst hU0
        have hφempty : φ.ofLp ∅ = 0 := by
          simpa using congr_fun (congr_arg WithLp.ofLp hφ0) ⟨∅, Finset.card_empty⟩
        exact koszulDiff_apply T _ ∅ |>.trans (by simp [hφempty])
      | succ p =>
        have hle : p < d + 1 := by
          have := U.card_le_univ; simp only [Fintype.card_fin, hcard] at this; omega
        have hproj : koszulDegreeProj p
            (∑ q ∈ Finset.range (d + 1), koszulDegreeIncl q (η q)) = η p := by
          rw [map_sum, Finset.sum_eq_single p]
          · simp [koszulDegreeProj_koszulDegreeIncl]
          · intro q _ hqp; simp [koszulDegreeProj_koszulDegreeIncl, hqp]
          · intro hp'; exact absurd (Finset.mem_range.mpr hle) hp'
        have hval := congr_fun (congr_arg WithLp.ofLp
          (koszulDegreeProj_succ_koszulDiff T p
            (∑ q ∈ Finset.range (d + 1), koszulDegreeIncl q (η q)))) ⟨U, hcard⟩
        simpa [hproj, hη p] using hval
    · rintro ⟨η, rfl⟩
      rw [koszulDiff_eq_zero_iff_forall_proj]
      intro q
      cases q with
      | zero => simp [koszulDegreeProj_zero_koszulDiff]
      | succ p =>
        rw [koszulDegreeProj_succ_koszulDiff]
        exact (hexp p _).mpr ⟨koszulDegreeProj p η, rfl⟩

end Operators

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_koszulTerm {d : ℕ} (j : Fin d) (A : H →L[ℂ] H) :
    (koszulTerm j A).adjoint = koszulCoTerm j A.adjoint := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ψ φ
  simp only [PiLp.inner_apply, koszulTerm_apply, koszulCoTerm_apply]
  have hsplit₁ : ∑ U : Finset (Fin d),
      ⟪if j ∉ U then (koszulSign j U : ℂ) • A.adjoint (ψ.ofLp (insert j U)) else 0,
        φ.ofLp U⟫_ℂ =
      ∑ U : Finset (Fin d) with j ∈ U,
        ⟪(koszulSign j (U.erase j) : ℂ) • A.adjoint (ψ.ofLp U), φ.ofLp (U.erase j)⟫_ℂ := by
    have h1 : ∑ U : Finset (Fin d),
        ⟪if j ∉ U then (koszulSign j U : ℂ) • A.adjoint (ψ.ofLp (insert j U)) else 0,
          φ.ofLp U⟫_ℂ =
        ∑ S : Finset (Fin d) with j ∉ S,
          ⟪(koszulSign j S : ℂ) • A.adjoint (ψ.ofLp (insert j S)), φ.ofLp S⟫_ℂ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hj : j ∉ S <;> simp [hj]
    rw [h1]
    refine Finset.sum_bij (fun S _ ↦ insert j S) (fun _ _ ↦ by simp) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      simpa [Finset.erase_insert (Finset.mem_filter.mp hS₁).2,
        Finset.erase_insert (Finset.mem_filter.mp hS₂).2] using congr_arg (Finset.erase · j) heq
    · intro U hU
      exact ⟨U.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j U⟩,
        Finset.insert_erase (Finset.mem_filter.mp hU).2⟩
    · intro S hS; rw [Finset.erase_insert (Finset.mem_filter.mp hS).2]
  have hsplit₂ : ∑ U : Finset (Fin d),
      ⟪ψ.ofLp U, if j ∈ U then (koszulSign j U : ℂ) • A (φ.ofLp (U.erase j)) else 0⟫_ℂ =
      ∑ U : Finset (Fin d) with j ∈ U,
        ⟪ψ.ofLp U, (koszulSign j U : ℂ) • A (φ.ofLp (U.erase j))⟫_ℂ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun U _ ↦ by by_cases hj : j ∈ U <;> simp [hj]
  rw [hsplit₁, hsplit₂]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [koszulSign_erase_self, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_inner_left]

/-- Coordinate formula for the Hilbert adjoint of `koszulDiff T` on `KoszulSpace d H`. -/
@[simp, grind =]
theorem adjoint_koszulDiff_apply {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (ψ : KoszulSpace d H) (S : Finset (Fin d)) :
    (koszulDiff T).adjoint ψ S =
      ∑ j ∈ Sᶜ, (koszulSign j S : ℂ) • (T j).adjoint (ψ (insert j S)) := by
  have hadj : (koszulDiff T).adjoint = ∑ j : Fin d, koszulCoTerm j (T j).adjoint := by
    simp [koszulDiff, map_sum, adjoint_koszulTerm]
  change ((koszulDiff T).adjoint ψ).ofLp S = _
  rw [hadj, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [koszulCoTerm_apply]
  rw [show Sᶜ = Finset.univ.filter (· ∉ S) by ext j; simp, Finset.sum_filter]

private lemma koszulTerm_mul_koszulCoTerm_add_same {d : ℕ} (j : Fin d)
    (A B : H →L[ℂ] H) (hAB : Commute A B) :
    koszulTerm j A * koszulCoTerm j B + koszulCoTerm j B * koszulTerm j A =
      PiLp.diagStarAlgHom ℂ H (Finset (Fin d)) (A * B) := by
  ext ψ U
  simp only [add_apply, mul_apply_eq_comp, WithLp.ofLp_add, Pi.add_apply]
  rw [PiLp.diagStarAlgHom_apply (A * B) ψ U, koszulTerm_apply j A (koszulCoTerm j B ψ) U,
    koszulCoTerm_apply j B (koszulTerm j A ψ) U]
  by_cases hj : j ∈ U
  · simp only [hj, ↓reduceIte, not_true_eq_false, add_zero, koszulCoTerm_apply,
      Finset.notMem_erase, not_false_eq_true, Finset.insert_erase hj, map_smul, smul_smul,
      koszulSign_erase_self, koszulSign_complex_mul_self, one_smul]
    exact rfl
  · simp only [hj, ↓reduceIte, not_false_eq_true, zero_add, koszulTerm_apply,
      Finset.mem_insert_self, Finset.erase_insert hj, map_smul, smul_smul,
      koszulSign_insert_self, koszulSign_complex_mul_self, one_smul]
    exact DFunLike.congr_fun hAB.symm.eq (ψ.ofLp U)

/-- **Vasilescu's self-adjoint Koszul operator** $\alpha_T = \delta_T + \delta_T^*$ on
`KoszulSpace d H` (F.-H. Vasilescu, 1977). -/
noncomputable def vasilescuOp {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    KoszulSpace d H →L[ℂ] KoszulSpace d H :=
  koszulDiff T + (koszulDiff T).adjoint

/-- Definition unfolding for `vasilescuOp`. -/
theorem vasilescuOp_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    vasilescuOp T = koszulDiff T + (koszulDiff T).adjoint := by rfl

@[simp, grind =]
theorem vasilescuOp_apply {d : ℕ} (T : Fin d → H →L[ℂ] H)
    (ψ : KoszulSpace d H) (U : Finset (Fin d)) :
    vasilescuOp T ψ U = koszulDiff T ψ U + (koszulDiff T).adjoint ψ U := by rfl

@[simp, grind =]
theorem vasilescuOp_zero {d : ℕ} : vasilescuOp (0 : Fin d → H →L[ℂ] H) = 0 := by
  simp [vasilescuOp_def]

theorem vasilescuOp_add {d : ℕ} (S T : Fin d → H →L[ℂ] H) :
    vasilescuOp (S + T) = vasilescuOp S + vasilescuOp T := by
  rw [vasilescuOp_def, vasilescuOp_def, vasilescuOp_def, koszulDiff_add, map_add]; abel

theorem vasilescuOp_sub {d : ℕ} (S T : Fin d → H →L[ℂ] H) :
    vasilescuOp (S - T) = vasilescuOp S - vasilescuOp T := by
  rw [vasilescuOp_def, vasilescuOp_def, vasilescuOp_def, koszulDiff_sub, map_sub]; abel

/-- Vasilescu's Koszul operator $\alpha_T = \delta_T + \delta_T^*$ is self-adjoint for every
operator tuple $T$. -/
theorem isSelfAdjoint_vasilescuOp {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    IsSelfAdjoint (vasilescuOp T) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, vasilescuOp_def, map_add,
    ContinuousLinearMap.adjoint_adjoint, add_comm]

/-- When $T$ is a commuting tuple, $\alpha_T^2 = \delta_T^* \delta_T + \delta_T \delta_T^*$. -/
theorem vasilescuOp_sq {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    vasilescuOp T ^ 2 =
      (koszulDiff T).adjoint * koszulDiff T + koszulDiff T * (koszulDiff T).adjoint := by
  have hsq := koszulDiff_sq_eq_zero hT
  have hadjsq : (koszulDiff T).adjoint * (koszulDiff T).adjoint = 0 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← star_mul, hsq, star_zero]
  rw [sq, vasilescuOp_def]
  noncomm_ring [hsq, hadjsq]

/-- Canonical anticommutation identity for Vasilescu's operator on a scalar multiple of the
identity tuple: $\alpha_{z \cdot I}^2 = \bigl(\sum_{j} \|z_j\|^2\bigr) I$. -/
theorem vasilescuOp_smul_one_sq {d : ℕ} (z : Fin d → ℂ) :
    vasilescuOp (fun j ↦ z j • (1 : H →L[ℂ] H)) ^ 2 =
      (∑ j : Fin d, (‖z j‖ ^ 2 : ℂ)) • 1 := by
  have hcomm : ∀ j k : Fin d, Commute (z j • (1 : H →L[ℂ] H)) (z k • (1 : H →L[ℂ] H)) :=
    fun j k ↦ (Commute.one_right _).smul_left (z j) |>.smul_right (z k)
  rw [vasilescuOp_sq hcomm, show (koszulDiff fun j ↦ z j • (1 : H →L[ℂ] H)).adjoint =
      ∑ k : Fin d, koszulCoTerm k ((z k • (1 : H →L[ℂ] H)).adjoint) by
    simp [koszulDiff, map_sum, adjoint_koszulTerm]]
  change (∑ k, koszulCoTerm k _) * (∑ j, koszulTerm j _) +
      (∑ j, koszulTerm j _) * (∑ k, koszulCoTerm k _) = _
  have hexpand :
      (∑ k : Fin d, koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint) *
        (∑ j : Fin d, koszulTerm j (z j • 1)) +
      (∑ j : Fin d, koszulTerm j (z j • 1)) *
        (∑ k : Fin d, koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint) =
      ∑ j : Fin d, ∑ k : Fin d,
        (koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint * koszulTerm j (z j • 1) +
          koszulTerm j (z j • 1) * koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint) := by
    have h1 : (∑ k : Fin d, koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint) *
        (∑ j : Fin d, koszulTerm j (z j • 1)) =
        ∑ j : Fin d, ∑ k : Fin d,
          koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint * koszulTerm j (z j • 1) := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have h2 : (∑ j : Fin d, koszulTerm j (z j • 1)) *
        (∑ k : Fin d, koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint) =
        ∑ j : Fin d, ∑ k : Fin d,
          koszulTerm j (z j • 1) * koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib).symm
  rw [hexpand]
  have hadj_smul : ∀ k : Fin d,
      (z k • (1 : H →L[ℂ] H)).adjoint = star (z k) • (1 : H →L[ℂ] H) := fun k ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one]
  have hdiag : ∀ j : Fin d,
      ∑ k : Fin d,
        (koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint * koszulTerm j (z j • 1) +
          koszulTerm j (z j • 1) * koszulCoTerm k (z k • (1 : H →L[ℂ] H)).adjoint) =
      ((‖z j‖ ^ 2 : ℝ) : ℂ) • (1 : KoszulSpace d H →L[ℂ] KoszulSpace d H) := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · rw [add_comm, hadj_smul, koszulTerm_mul_koszulCoTerm_add_same j _ _
        ((Commute.one_right _).smul_left (z j) |>.smul_right (star (z j))),
        smul_mul_smul, mul_one, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        map_smul, map_one]
    · intro k _ hkj
      rw [add_comm, hadj_smul]
      exact koszulTerm_mul_koszulCoTerm_add_of_ne hkj.symm _ _
        ((Commute.one_right _).smul_left (z j) |>.smul_right (star (z k)))
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hdiag, ← Finset.sum_smul]; push_cast; rfl

/-- Operator norm bound $\|\alpha_{z \cdot I}\| \le \|z\|_2$ for Vasilescu's operator on a scalar
tuple. -/
theorem norm_vasilescuOp_smul_one_le {d : ℕ} (z : Fin d → ℂ) :
    ‖vasilescuOp (fun j ↦ z j • (1 : H →L[ℂ] H))‖ ≤ ‖WithLp.toLp 2 z‖ := by
  let A := vasilescuOp (fun j ↦ z j • (1 : H →L[ℂ] H))
  have hsa : star A = A := isSelfAdjoint_vasilescuOp _
  have hsq : A ^ 2 = ((∑ j : Fin d, ‖z j‖ ^ 2 : ℝ) : ℂ) • 1 := by
    simpa using vasilescuOp_smul_one_sq (H := H) z
  have hnorm_sq : ‖A‖ ^ 2 ≤ ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, show ‖A‖ ^ 2 = ‖A ^ 2‖ by
      rw [sq, ← CStarRing.norm_star_mul_self, hsa, ← sq], hsq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]
    exact mul_le_of_le_one_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) norm_id_le
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hnorm_sq)

/-- Norm-continuity of $\mu \mapsto \alpha_{T - \mu I}$ on $\mathbb{C}^d$. -/
theorem continuous_vasilescuOp_sub_smul {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    Continuous fun μ : Fin d → ℂ ↦ vasilescuOp (fun j ↦ T j - μ j • 1) := by
  have hfun : (fun μ : Fin d → ℂ ↦ vasilescuOp (fun j ↦ T j - μ j • (1 : H →L[ℂ] H))) =
      fun μ ↦ vasilescuOp T -
        ∑ j : Fin d, (μ j • koszulTerm j 1 + star (μ j) • koszulCoTerm j 1) := by
    ext μ ψ U
    have hterm : ∀ j : Fin d, koszulTerm j (μ j • (1 : H →L[ℂ] H)) = μ j • koszulTerm j 1 := by
      intro j; ext φ V
      simp only [smul_apply, WithLp.ofLp_smul, Pi.smul_apply, koszulTerm_apply]
      split_ifs <;> simp [smul_comm (μ j)]
    have h1 : koszulDiff (fun j ↦ μ j • (1 : H →L[ℂ] H)) =
        ∑ j : Fin d, μ j • koszulTerm j 1 :=
      Finset.sum_congr rfl fun j _ ↦ hterm j
    have h2 : (koszulDiff fun j ↦ μ j • (1 : H →L[ℂ] H)).adjoint =
        ∑ j : Fin d, star (μ j) • koszulCoTerm j 1 := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
        adjoint_koszulTerm, ContinuousLinearMap.adjoint_one]
    have hsub : (fun j : Fin d ↦ T j - μ j • (1 : H →L[ℂ] H)) =
        T - fun j ↦ μ j • (1 : H →L[ℂ] H) := rfl
    have hvas : vasilescuOp (fun j ↦ T j - μ j • (1 : H →L[ℂ] H)) =
        vasilescuOp T - ∑ j : Fin d, (μ j • koszulTerm j 1 + star (μ j) • koszulCoTerm j 1) := by
      rw [hsub, vasilescuOp_sub, vasilescuOp_def (fun j ↦ μ j • (1 : H →L[ℂ] H)), h2, h1,
        Finset.sum_add_distrib]
    exact congr_fun (congr_arg WithLp.ofLp (DFunLike.congr_fun hvas ψ)) U
  rw [hfun]
  have hcont_sum : ∀ s : Finset (Fin d),
      Continuous fun μ : Fin d → ℂ ↦
        ∑ j ∈ s, (μ j • koszulTerm (H := H) j 1 + star (μ j) • koszulCoTerm j 1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons j s hj ih =>
      simp_rw [Finset.sum_cons]
      exact (((continuous_apply j).smul continuous_const).add
        ((continuous_star.comp (continuous_apply j)).smul continuous_const)).add ih
  exact continuous_const.sub (hcont_sum Finset.univ)

/-- If one coordinate operator $T_{j_0}$ of a commuting tuple $T$ is invertible, the Koszul
differential $\delta_T$ is exact. -/
theorem koszulDiff_exact_of_isUnit_coord {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) {j₀ : Fin d} (hj₀ : IsUnit (T j₀)) :
    Exact (koszulDiff T) (koszulDiff T) := by
  obtain ⟨u, hu⟩ := hj₀
  let R : H →L[ℂ] H := ↑u⁻¹
  have hTR : T j₀ * R = 1 := by rw [← hu]; exact Units.mul_inv u
  have hcommR : ∀ j, Commute (T j) R := fun j ↦ (hu ▸ hT j j₀ : Commute (T j) ↑u).units_inv_right
  have hhom : koszulDiff T * koszulCoTerm j₀ R + koszulCoTerm j₀ R * koszulDiff T = 1 := by
    change (∑ j, koszulTerm j (T j)) * koszulCoTerm j₀ R +
        koszulCoTerm j₀ R * (∑ j, koszulTerm j (T j)) = 1
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single j₀]
    · rw [koszulTerm_mul_koszulCoTerm_add_same j₀ (T j₀) R (hcommR j₀), hTR, map_one]
    · exact fun j _ hjj₀ ↦ koszulTerm_mul_koszulCoTerm_add_of_ne hjj₀ (T j) R (hcommR j)
    · exact fun hmem ↦ absurd (Finset.mem_univ j₀) hmem
  exact fun ψ ↦ ⟨fun hψ ↦ ⟨koszulCoTerm j₀ R ψ,
    by simpa [add_apply, mul_apply_eq_comp, hψ] using DFunLike.congr_fun hhom ψ⟩,
    fun ⟨η, hη⟩ ↦ hη ▸ DFunLike.congr_fun (koszulDiff_sq_eq_zero hT) η⟩

private lemma ker_adjoint_eq_orthogonal_range {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (A : E →L[ℂ] F) :
    LinearMap.ker A.adjoint.toLinearMap = (LinearMap.range A.toLinearMap)ᗮ := by
  ext y
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
  refine ⟨fun hy u ⟨x, hx⟩ ↦ ?_, fun hy ↦ ext_inner_left ℂ fun x ↦ ?_⟩
  · subst hx
    change ⟪A x, y⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hy, inner_zero_right]
  · rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hy (A x) ⟨x, rfl⟩

/-- **Vasilescu's Invertibility Characterization** (F.-H. Vasilescu, 1977): for a commuting tuple
$T$ on a complex Hilbert space $H$, the Koszul complex is exact if and only if Vasilescu's
self-adjoint operator $\alpha_T = \delta_T + \delta_T^*$ is invertible. -/
theorem koszulDiff_exact_iff_isUnit_vasilescuOp {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    Exact (koszulDiff T) (koszulDiff T) ↔ IsUnit (vasilescuOp T) := by
  let δ := koszulDiff T
  let α := vasilescuOp T
  have hsq : δ * δ = 0 := koszulDiff_sq_eq_zero hT
  constructor
  · intro hex
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hKR : LinearMap.ker δ.toLinearMap = LinearMap.range δ.toLinearMap :=
      LinearMap.exact_iff.mp (hex : Exact δ.toLinearMap δ.toLinearMap)
    have hK_closed : IsClosed (LinearMap.ker δ.toLinearMap : Set (KoszulSpace d H)) :=
      isClosed_singleton.preimage δ.continuous
    have hran_adj : LinearMap.range δ.adjoint.toLinearMap = (LinearMap.ker δ.toLinearMap)ᗮ :=
      ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range δ (hKR ▸ hK_closed)
    have hker_adj : LinearMap.ker δ.adjoint.toLinearMap = (LinearMap.ker δ.toLinearMap)ᗮ := by
      rw [ker_adjoint_eq_orthogonal_range, ← hKR]
    have : (LinearMap.ker δ.toLinearMap).HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_iff_isClosed.mpr hK_closed
    refine ⟨injective_iff_map_eq_zero _ |>.mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have hx0 : δ x + δ.adjoint x = 0 := hx
      have hδx_mem : δ x ∈ LinearMap.ker δ.toLinearMap ⊓ (LinearMap.ker δ.toLinearMap)ᗮ :=
        ⟨hKR.symm ▸ ⟨x, rfl⟩,
          hran_adj ▸ ⟨-x, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact hx0⟩⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hδx_mem
      have hadjx0 : δ.adjoint x = 0 := by simpa [hδx_mem] using hx0
      have hx_mem : x ∈ LinearMap.ker δ.toLinearMap ⊓ (LinearMap.ker δ.toLinearMap)ᗮ :=
        ⟨hδx_mem, hker_adj ▸ hadjx0⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hx_mem
    · let K := LinearMap.ker δ.toLinearMap
      let y₁ := K.starProjection y
      let y₂ := y - y₁
      obtain ⟨u, hu⟩ : y₁ ∈ LinearMap.range δ.toLinearMap := hKR ▸ K.starProjection_apply_mem y
      obtain ⟨v, hv⟩ : y₂ ∈ LinearMap.range δ.adjoint.toLinearMap :=
        hran_adj.symm ▸ Submodule.sub_starProjection_mem_orthogonal y
      let u₂ := u - K.starProjection u
      let v₁ := K.starProjection v
      have hu₂_adj : δ.adjoint u₂ = 0 := by
        have : u₂ ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal u
        rwa [← hker_adj] at this
      have hv₂_adj : δ.adjoint (v - v₁) = 0 := by
        have : v - v₁ ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
        rwa [← hker_adj] at this
      refine ⟨u₂ + v₁, ?_⟩
      change δ (u₂ + v₁) + δ.adjoint (u₂ + v₁) = y
      have hδu₂ : δ u₂ = y₁ := by
        rw [show u₂ = u - K.starProjection u from rfl, map_sub,
          show δ (K.starProjection u) = 0 from K.starProjection_apply_mem u, sub_zero]
        exact hu
      have hadjv₁ : δ.adjoint v₁ = y₂ := by
        rw [show v₁ = v - (v - v₁) by abel, map_sub, hv₂_adj, sub_zero]; exact hv
      rw [map_add, map_add, hδu₂, show δ v₁ = 0 from K.starProjection_apply_mem v, add_zero,
        hu₂_adj, zero_add, hadjv₁]
      simp [y₂]
  · intro hα
    have hα2 : Function.Bijective (⇑(α ^ 2)) :=
      ContinuousLinearMap.isUnit_iff_bijective.mp (hα.pow 2)
    refine fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun hsq y⟩
    obtain ⟨z, hz⟩ := hα2.2 x
    have hz' : δ.adjoint (δ z) + δ (δ.adjoint z) = x := by
      simpa [α, δ, add_apply, mul_apply_eq_comp] using
        (DFunLike.congr_fun (vasilescuOp_sq hT) z).symm.trans hz
    have hδ0 : δ (δ.adjoint (δ z)) = 0 := by
      have happ := congr_arg δ hz'
      rw [map_add, show δ (δ (δ.adjoint z)) = 0 from DFunLike.congr_fun hsq _, add_zero, hx] at happ
      exact happ
    have hnorm0 : δ.adjoint (δ z) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_adjoint, hδ0, inner_zero_left]
    exact ⟨δ.adjoint z, by simpa [hnorm0] using hz'⟩

end Hilbert

section Functoriality

private noncomputable def koszulMapEquiv {d : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃L[ℂ] H₂) : KoszulSpace d H₁ ≃L[ℂ] KoszulSpace d H₂ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ H₁)).trans <|
    (ContinuousLinearEquiv.piCongrRight fun _ ↦ e).trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ H₂)).symm

@[simp]
private lemma koszulMapEquiv_apply {d : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃L[ℂ] H₂) (ψ : KoszulSpace d H₁) (U : Finset (Fin d)) :
    (koszulMapEquiv e ψ).ofLp U = e (ψ.ofLp U) := rfl

private lemma koszulDiff_intertwine_equiv {d : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃L[ℂ] H₂) {A : Fin d → H₁ →L[ℂ] H₁} {B : Fin d → H₂ →L[ℂ] H₂}
    (h : ∀ j, (e : H₁ →L[ℂ] H₂) ∘L A j = B j ∘L (e : H₁ →L[ℂ] H₂))
    (ψ : KoszulSpace d H₁) :
    koszulMapEquiv e (koszulDiff A ψ) = koszulDiff B (koszulMapEquiv e ψ) := by
  ext U
  simp only [koszulMapEquiv_apply, koszulDiff_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ ↦ congr_arg _ (DFunLike.congr_fun (h j) (ψ.ofLp (U.erase j)))

/-- Exactness of the Koszul differential is invariant under intertwining continuous linear
isomorphisms. -/
theorem koszulDiff_exact_iff_of_intertwine {d : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ≃L[ℂ] H₂) {A : Fin d → H₁ →L[ℂ] H₁} {B : Fin d → H₂ →L[ℂ] H₂}
    (h : ∀ j, (e : H₁ →L[ℂ] H₂) ∘L A j = B j ∘L (e : H₁ →L[ℂ] H₂)) :
    Exact (koszulDiff A) (koszulDiff A) ↔ Exact (koszulDiff B) (koszulDiff B) := by
  have h' : ∀ j, (e.symm : H₂ →L[ℂ] H₁) ∘L B j = A j ∘L (e.symm : H₂ →L[ℂ] H₁) := fun j ↦ by
    ext y
    have := DFunLike.congr_fun (h j) (e.symm y)
    simp only [coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply] at this ⊢
    exact (congr_arg e.symm this).symm.trans (e.symm_apply_apply _)
  constructor
  · intro hexA φ
    refine ⟨fun hφ ↦ ?_, fun ⟨ξ, hξ⟩ ↦ ?_⟩
    · have hA0 : koszulDiff A (koszulMapEquiv e.symm φ) = 0 := by
        rw [← koszulDiff_intertwine_equiv e.symm h' φ, hφ, map_zero]
      obtain ⟨η, hη⟩ := (hexA _).mp hA0
      refine ⟨koszulMapEquiv e η, ?_⟩
      have := koszulDiff_intertwine_equiv e h η
      rw [hη] at this
      exact this.symm.trans (by ext V; simp [koszulMapEquiv_apply])
    · subst hξ
      have hA0 := (hexA _).mpr ⟨koszulMapEquiv e.symm ξ, rfl⟩
      have h1 := koszulDiff_intertwine_equiv e.symm h' (koszulDiff B ξ)
      rw [koszulDiff_intertwine_equiv e.symm h' ξ, hA0] at h1
      exact (koszulMapEquiv e.symm).injective (h1.trans (map_zero _).symm)
  · intro hexB ψ
    refine ⟨fun hψ ↦ ?_, fun ⟨ξ, hξ⟩ ↦ ?_⟩
    · have hB0 : koszulDiff B (koszulMapEquiv e ψ) = 0 := by
        rw [← koszulDiff_intertwine_equiv e h ψ, hψ, map_zero]
      obtain ⟨η, hη⟩ := (hexB _).mp hB0
      refine ⟨koszulMapEquiv e.symm η, ?_⟩
      have := koszulDiff_intertwine_equiv e.symm h' η
      rw [hη] at this
      exact this.symm.trans (by ext V; simp [koszulMapEquiv_apply])
    · subst hξ
      have hB0 := (hexB _).mpr ⟨koszulMapEquiv e ξ, rfl⟩
      have h1 := koszulDiff_intertwine_equiv e h (koszulDiff A ξ)
      rw [koszulDiff_intertwine_equiv e h ξ, hB0] at h1
      exact (koszulMapEquiv e).injective (h1.trans (map_zero _).symm)

/-- Exactness of the Koszul differential decomposes across any bounded complementary splitting
into two jointly invariant subspaces $M_1, M_2 \subseteq H$. -/
theorem koszulDiff_exact_directSum {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M₁ M₂ : Submodule ℂ H}
    (p₁ : H →L[ℂ] M₁) (p₂ : H →L[ℂ] M₂)
    (hp₁₁ : ∀ x : M₁, p₁ x = x) (hp₁₂ : ∀ x : M₂, p₁ x = 0)
    (hp₂₁ : ∀ x : M₁, p₂ x = 0) (hp₂₂ : ∀ x : M₂, p₂ x = x)
    (hsum_id : ∀ x : H, (p₁ x : H) + (p₂ x : H) = x)
    {A : Fin d → H →L[ℂ] H}
    (hM₁ : ∀ j, M₁ ∈ Module.End.invtSubmodule (A j : Module.End ℂ H))
    (hM₂ : ∀ j, M₂ ∈ Module.End.invtSubmodule (A j : Module.End ℂ H)) :
    Exact (koszulDiff A) (koszulDiff A) ↔
      Exact (koszulDiff fun j ↦ (A j).restrict (hM₁ j))
        (koszulDiff fun j ↦ (A j).restrict (hM₁ j)) ∧
      Exact (koszulDiff fun j ↦ (A j).restrict (hM₂ j))
        (koszulDiff fun j ↦ (A j).restrict (hM₂ j)) := by
  let i₁ : KoszulSpace d M₁ →L[ℂ] KoszulSpace d H :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun U ↦
        M₁.subtypeL ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ M₁) U
  let i₂ : KoszulSpace d M₂ →L[ℂ] KoszulSpace d H :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun U ↦
        M₂.subtypeL ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ M₂) U
  let q₁ : KoszulSpace d H →L[ℂ] KoszulSpace d M₁ :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ M₁)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun U ↦ p₁ ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) U
  let q₂ : KoszulSpace d H →L[ℂ] KoszulSpace d M₂ :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ M₂)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun U ↦ p₂ ∘L PiLp.proj 2 (fun _ : Finset (Fin d) ↦ H) U
  let δ := koszulDiff A
  let δ₁ := koszulDiff fun j ↦ (A j).restrict (hM₁ j)
  let δ₂ := koszulDiff fun j ↦ (A j).restrict (hM₂ j)
  have hp₁A : ∀ j (x : H), p₁ (A j x) = ((A j).restrict (hM₁ j)) (p₁ x) := fun j x ↦ by
    conv_lhs => rw [← hsum_id x]
    rw [map_add, map_add,
      show A j (p₁ x : H) = (((A j).restrict (hM₁ j)) (p₁ x) : H) from rfl,
      show A j (p₂ x : H) = (((A j).restrict (hM₂ j)) (p₂ x) : H) from rfl,
      hp₁₁, hp₁₂, add_zero]
  have hp₂A : ∀ j (x : H), p₂ (A j x) = ((A j).restrict (hM₂ j)) (p₂ x) := fun j x ↦ by
    conv_lhs => rw [← hsum_id x]
    rw [map_add, map_add,
      show A j (p₁ x : H) = (((A j).restrict (hM₁ j)) (p₁ x) : H) from rfl,
      show A j (p₂ x : H) = (((A j).restrict (hM₂ j)) (p₂ x) : H) from rfl,
      hp₂₁, hp₂₂, zero_add]
  have hq₁i₁ : ∀ ψ, q₁ (i₁ ψ) = ψ := fun ψ ↦ by
    ext U; exact congr_arg Subtype.val (hp₁₁ (ψ.ofLp U))
  have hq₂i₂ : ∀ ψ, q₂ (i₂ ψ) = ψ := fun ψ ↦ by
    ext U; exact congr_arg Subtype.val (hp₂₂ (ψ.ofLp U))
  have hsum : ∀ φ : KoszulSpace d H, i₁ (q₁ φ) + i₂ (q₂ φ) = φ := fun φ ↦ by
    ext U; exact hsum_id (φ.ofLp U)
  have hi₁δ : ∀ ψ, i₁ (δ₁ ψ) = δ (i₁ ψ) := fun ψ ↦ by
    ext U; change M₁.subtype ((δ₁ ψ).ofLp U) = (δ (i₁ ψ)).ofLp U
    rw [show (δ₁ ψ).ofLp U = koszulDiff _ ψ U from rfl,
      show (δ (i₁ ψ)).ofLp U = koszulDiff A (i₁ ψ) U from rfl,
      koszulDiff_apply, koszulDiff_apply, map_sum]; rfl
  have hi₂δ : ∀ ψ, i₂ (δ₂ ψ) = δ (i₂ ψ) := fun ψ ↦ by
    ext U; change M₂.subtype ((δ₂ ψ).ofLp U) = (δ (i₂ ψ)).ofLp U
    rw [show (δ₂ ψ).ofLp U = koszulDiff _ ψ U from rfl,
      show (δ (i₂ ψ)).ofLp U = koszulDiff A (i₂ ψ) U from rfl,
      koszulDiff_apply, koszulDiff_apply, map_sum]; rfl
  have hq₁δ : ∀ φ, q₁ (δ φ) = δ₁ (q₁ φ) := fun φ ↦ by
    ext U; change (p₁ ((δ φ).ofLp U) : H) = ((δ₁ (q₁ φ)).ofLp U : H)
    rw [show (δ φ).ofLp U = koszulDiff A φ U from rfl,
      show (δ₁ (q₁ φ)).ofLp U = koszulDiff _ (q₁ φ) U from rfl,
      koszulDiff_apply, koszulDiff_apply, map_sum, Submodule.coe_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hp₁A]; rfl
  have hq₂δ : ∀ φ, q₂ (δ φ) = δ₂ (q₂ φ) := fun φ ↦ by
    ext U; change (p₂ ((δ φ).ofLp U) : H) = ((δ₂ (q₂ φ)).ofLp U : H)
    rw [show (δ φ).ofLp U = koszulDiff A φ U from rfl,
      show (δ₂ (q₂ φ)).ofLp U = koszulDiff _ (q₂ φ) U from rfl,
      koszulDiff_apply, koszulDiff_apply, map_sum, Submodule.coe_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hp₂A]; rfl
  refine ⟨fun hex ↦ ⟨fun ψ₁ ↦ ⟨fun h1 ↦ ?_, fun ⟨ξ₁, hξ₁⟩ ↦ ?_⟩,
      fun ψ₂ ↦ ⟨fun h2 ↦ ?_, fun ⟨ξ₂, hξ₂⟩ ↦ ?_⟩⟩,
    fun ⟨hex₁, hex₂⟩ φ ↦ ⟨fun hφ ↦ ?_, fun ⟨η, hη⟩ ↦ ?_⟩⟩
  · obtain ⟨η, hη⟩ := (hex (i₁ ψ₁)).mp (by rw [← hi₁δ, h1, map_zero])
    exact ⟨q₁ η, by rw [← hq₁δ, hη, hq₁i₁]⟩
  · subst hξ₁
    have h0 := congr_arg q₁ ((hex _).mpr ⟨i₁ ξ₁, rfl⟩)
    rwa [hq₁δ, hq₁δ, hq₁i₁, map_zero] at h0
  · obtain ⟨η, hη⟩ := (hex (i₂ ψ₂)).mp (by rw [← hi₂δ, h2, map_zero])
    exact ⟨q₂ η, by rw [← hq₂δ, hη, hq₂i₂]⟩
  · subst hξ₂
    have h0 := congr_arg q₂ ((hex _).mpr ⟨i₂ ξ₂, rfl⟩)
    rwa [hq₂δ, hq₂δ, hq₂i₂, map_zero] at h0
  · obtain ⟨η₁, hη₁⟩ := (hex₁ (q₁ φ)).mp (by rw [← hq₁δ, hφ, map_zero])
    obtain ⟨η₂, hη₂⟩ := (hex₂ (q₂ φ)).mp (by rw [← hq₂δ, hφ, map_zero])
    exact ⟨i₁ η₁ + i₂ η₂, by rw [map_add, ← hi₁δ, ← hi₂δ, hη₁, hη₂, hsum]⟩
  · subst hη
    rw [← hsum (δ (δ η)), hq₁δ, hq₁δ, (hex₁ _).mpr ⟨q₁ η, rfl⟩, map_zero,
      hq₂δ, hq₂δ, (hex₂ _).mpr ⟨q₂ η, rfl⟩, map_zero, add_zero]

end Functoriality

end KoszulComplex

end ContinuousLinearMap
