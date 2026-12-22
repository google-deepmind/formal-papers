/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity

/-!
# The `p`-Spectral Radius of Uniform Hypergraphs

This module develops the Keevash–Lenz–Mubayi / Nikiforov `p`-spectral radius theory on the
canonical uniform hypergraph carrier `TauCeti.UniformHypergraph r V`:

1. **Multilinear polynomial form and `ℓ_p` spheres**: `polyForm`, `lpSphere`, `lpSphereNonneg`,
   `uniformLpVec`, compactness of `lpSphere` and `lpSphereNonneg` for `0 < p`, and connection to
   the Cooper–Dutle adjacency tensor `Hypergraph.adjTensor`.
2. **The `p`-spectral radius `λ^{(p)}(H)`**: `pSpectralRadius`, attainment on `lpSphereNonneg p V`,
   nonnegativity, positivity for nonempty edge sets (`1 ≤ r`), monotonicity under edge inclusion,
   and isomorphism invariance.
3. **Variational optimality conditions and vertex equivalence**: `IsPEigenvector`, first-order
   Lagrange eigenequation on positive coordinates (`0 < p`, `1 ≤ r`), Frankl–Rödl minimum-support
   pair-covering lemma (`p = 1`), and Nikiforov's transposition-equivalence symmetry lemma
   (`1 < p`, `1 ≤ r`, `H.edges.Nonempty`).
4. **Power monotonicity**: Nikiforov's monotonicity of `(λ^{(p)}(H) / (r * #H.edges)) ^ p` in
   `p` (`0 < q ≤ p`), plus concrete witnesses on `Fin 3`.

## Main declarations

- `TauCeti.UniformHypergraph.polyForm`, `lpSphere`, `lpSphereNonneg`, `uniformLpVec`,
  `pSpectralRadius`, `IsPEigenvector`, `AreEquivalent`
- `TauCeti.UniformHypergraph.polyForm_eq_eval_adjTensor`, `isCompact_lpSphere`,
  `isCompact_lpSphereNonneg`, `exists_isMaxOn_polyForm_lpSphereNonneg`,
  `pSpectralRadius_eq_sSup_lpSphereNonneg`, `polyForm_le_pSpectralRadius_mul`,
  `pSpectralRadius_pos_of_edges_nonempty`, `pSpectralRadius_congr_iso`
- `TauCeti.UniformHypergraph.eigenequation_of_isPEigenvector_nonneg`,
  `exists_edge_mem_induce_of_minSupport_isPEigenvector`,
  `eq_of_areEquivalent_of_isPEigenvector_nonneg`
- `TauCeti.UniformHypergraph.pSpectralRadius_div_rpow_antitone`

## References

* Zhenyu Ni, Lele Liu, Liying Kang, *Spectral Tur\'an Type Problems on Cancellative
  Hypergraphs*, arXiv:2207.03271 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Topology

namespace TauCeti.UniformHypergraph

/-! ### 1. Polynomial Form and `ℓ_p` Unit Spheres -/

section PolyFormAndSpheres

variable {r : ℕ} {V : Type*}

/-- The multilinear polynomial form `P_H(x) = r * ∑ e ∈ H.edges, ∏ v ∈ e, x v` of an `r`-uniform
hypergraph `H`. -/
def polyForm (H : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v

/-- Definitional unfolding of `H.polyForm x`. -/
lemma polyForm_def (H : UniformHypergraph r V) (x : V → ℝ) :
    H.polyForm x = (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v := rfl

/-- The polynomial form of the empty hypergraph is identically `0`. -/
@[simp] lemma polyForm_empty (x : V → ℝ) : (empty r V).polyForm x = 0 := by
  simp [polyForm_def]

/-- Homogeneity of `H.polyForm`: `P_H(c • x) = c ^ r * P_H(x)`. -/
theorem polyForm_smul (H : UniformHypergraph r V) (c : ℝ) (x : V → ℝ) :
    H.polyForm (c • x) = c ^ r * H.polyForm x := by
  simp only [polyForm_def, Pi.smul_apply, smul_eq_mul]
  have hprod : ∀ e ∈ H.edges, (∏ v ∈ e, c * x v) = c ^ r * ∏ v ∈ e, x v := fun e he ↦ by
    rw [prod_mul_distrib, prod_const, H.edge_card e he]
  rw [sum_congr rfl hprod, ← mul_sum]; ring

/-- Nonnegativity of `H.polyForm x` when `0 ≤ x v` for all `v`. -/
lemma polyForm_nonneg (H : UniformHypergraph r V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ H.polyForm x := by
  rw [polyForm_def]
  exact mul_nonneg (Nat.cast_nonneg r) (sum_nonneg fun _ _ ↦ prod_nonneg fun v _ ↦ hx v)

/-- Triangle-inequality bound `|P_H(x)| ≤ P_H(|x|)`. -/
lemma abs_polyForm_le_polyForm_abs (H : UniformHypergraph r V) (x : V → ℝ) :
    |H.polyForm x| ≤ H.polyForm (fun v ↦ |x v|) := by
  rw [polyForm_def, polyForm_def, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  rw [abs_prod]

/-- Direct upper bound `P_H(x) ≤ P_H(|x|)`. -/
lemma polyForm_le_polyForm_abs (H : UniformHypergraph r V) (x : V → ℝ) :
    H.polyForm x ≤ H.polyForm (fun v ↦ |x v|) :=
  (le_abs_self _).trans (H.abs_polyForm_le_polyForm_abs x)

/-- Monotonicity of `H.polyForm` on nonnegative vectors. -/
lemma polyForm_le_polyForm_of_le (H : UniformHypergraph r V) {x y : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hxy : ∀ v, x v ≤ y v) :
    H.polyForm x ≤ H.polyForm y := by
  rw [polyForm_def, polyForm_def]
  have hprod : ∀ e : Finset V, ∏ v ∈ e, x v ≤ ∏ v ∈ e, y v := fun e ↦ by
    classical
    induction e using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha]
      exact mul_le_mul (hxy a) ih (prod_nonneg fun v _ ↦ hx v) (le_trans (hx a) (hxy a))
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ hprod e) (Nat.cast_nonneg r)

/-- Continuity of `x ↦ H.polyForm x` on `V → ℝ`. -/
@[fun_prop] theorem continuous_polyForm (H : UniformHypergraph r V) : Continuous H.polyForm := by
  unfold polyForm; fun_prop

/-- Bridge connecting `H.polyForm x` with the Cooper–Dutle adjacency tensor homogeneous form
`Hypermatrix.eval (H.toHypergraph.adjTensor r) x` (`1 ≤ r`, `[Fintype V]`). -/
theorem polyForm_eq_eval_adjTensor [Fintype V] (hr : 1 ≤ r) (H : UniformHypergraph r V)
    (x : V → ℝ) :
    H.polyForm x = Hypermatrix.eval (H.toHypergraph.adjTensor r) x := by
  classical
  have hU : H.toHypergraph.IsUniform r := fun s hs ↦ by
    rw [toHypergraph_edgeSet, Set.mem_ofPred_eq] at hs
    rcases hs with ⟨f, hf, rfl⟩
    exact ⟨f.finite_toSet, by simpa using H.edge_card f hf⟩
  rw [Hypergraph.eval_adjTensor hr hU x, polyForm_def]
  congr 1
  refine sum_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
    (fun _ _ ↦ rfl)
  · exact Hypergraph.mem_edgeFinset.mpr (coe_mem_toHypergraph_edgeSet.mpr he)
  · exact ⟨e, coe_mem_toHypergraph_edgeSet.mp (Hypergraph.mem_edgeFinset.mp he), rfl⟩

/-- `H.polyForm` pushforward identity along a bijection `φ : U ≃ V`. -/
lemma polyForm_mapEquiv {U : Type*} (φ : U ≃ V) (H : UniformHypergraph r U) (x : V → ℝ) :
    (H.mapEquiv φ).polyForm x = H.polyForm (x ∘ φ) := by
  rw [polyForm_def, polyForm_def, edges_mapEquiv, sum_map]
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  simp [prod_map]

/-- Single-coordinate linear expansion of `H.polyForm`:
`P_H(x + t • e_i) = P_H(x) + t * (r * ∑ e ∈ H.incEdges i, ∏ v ∈ e.erase i, x v)`. -/
lemma polyForm_add_smul_single [DecidableEq V] (H : UniformHypergraph r V) (x : V → ℝ) (i : V)
    (t : ℝ) :
    H.polyForm (x + t • Pi.single (M := fun _ ↦ ℝ) i 1) =
      H.polyForm x + t * ((r : ℝ) * ∑ e ∈ H.incEdges i, ∏ v ∈ e.erase i, x v) := by
  rw [polyForm_def, polyForm_def, incEdges_def, sum_filter]
  let e_i : V → ℝ := Pi.single (M := fun _ ↦ ℝ) i 1
  have hterm : ∀ e ∈ H.edges, (∏ v ∈ e, (x + t • e_i) v) =
      (∏ v ∈ e, x v) + t * (if i ∈ e then ∏ v ∈ e.erase i, x v else 0) := fun e _ ↦ by
    by_cases hie : i ∈ e
    · rw [ite_eq_left hie, ← mul_prod_erase e _ hie, ← mul_prod_erase e x hie]
      have hother : ∏ v ∈ e.erase i, (x + t • e_i) v = ∏ v ∈ e.erase i, x v :=
        prod_congr rfl fun v hv ↦ by simp [e_i, (mem_erase.mp hv).1]
      rw [hother]
      simp only [e_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      ring
    · rw [ite_eq_right hie, mul_zero, add_zero]
      exact prod_congr rfl fun v hv ↦ by
        have hvi : v ≠ i := fun h ↦ hie (h ▸ hv)
        simp [e_i, hvi]
  change (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, (x + t • e_i) v = _
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, mul_add]
  congr 1; ring

/-- The `ℓ_p` unit sphere `{x : V → ℝ | ∑ i : V, |x i| ^ p = 1}`. -/
def lpSphere (p : ℝ) (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x : V → ℝ | ∑ i : V, |x i| ^ p = 1}

lemma lpSphere_def (p : ℝ) (V : Type*) [Fintype V] :
    lpSphere p V = {x : V → ℝ | ∑ i : V, |x i| ^ p = 1} := rfl

@[simp, grind =] lemma mem_lpSphere_iff {p : ℝ} {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ lpSphere p V ↔ ∑ i : V, |x i| ^ p = 1 := Iff.rfl

/-- The nonnegative `ℓ_p` unit sphere `{x : V → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i : V, x i ^ p = 1}`. -/
def lpSphereNonneg (p : ℝ) (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x : V → ℝ | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i ^ p = 1}

lemma lpSphereNonneg_def (p : ℝ) (V : Type*) [Fintype V] :
    lpSphereNonneg p V = {x : V → ℝ | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i ^ p = 1} := rfl

@[simp, grind =] lemma mem_lpSphereNonneg_iff {p : ℝ} {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ lpSphereNonneg p V ↔ (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i ^ p = 1 := Iff.rfl

lemma lpSphereNonneg_subset_lpSphere (p : ℝ) (V : Type*) [Fintype V] :
    lpSphereNonneg p V ⊆ lpSphere p V := fun x hx ↦ by
  rw [mem_lpSphere_iff]
  simpa [show ∀ i : V, |x i| = x i from fun i ↦ abs_of_nonneg (hx.1 i)] using hx.2

lemma abs_mem_lpSphereNonneg_of_mem_lpSphere {p : ℝ} {V : Type*} [Fintype V] {x : V → ℝ}
    (hx : x ∈ lpSphere p V) : (fun i ↦ |x i|) ∈ lpSphereNonneg p V :=
  ⟨fun i ↦ abs_nonneg (x i), by simpa using hx⟩

/-- Every coordinate of `x ∈ lpSphere p V` (`0 < p`) satisfies `|x i| ≤ 1`. -/
lemma abs_le_one_of_mem_lpSphere {p : ℝ} (hp : 0 < p) {V : Type*} [Fintype V] {x : V → ℝ}
    (hx : x ∈ lpSphere p V) (i : V) : |x i| ≤ 1 := by
  have hle : |x i| ^ p ≤ 1 :=
    (single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p) (mem_univ i)).trans_eq hx
  by_contra hgt; push Not at hgt
  linarith [Real.one_lt_rpow hgt hp]

/-- For `0 < p`, the `ℓ_p` unit sphere `lpSphere p V` is compact in `V → ℝ`. -/
theorem isCompact_lpSphere {p : ℝ} (hp : 0 < p) (V : Type*) [Fintype V] :
    IsCompact (lpSphere p V) := by
  have hcont : Continuous (fun x : V → ℝ ↦ ∑ i : V, |x i| ^ p) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).abs.rpow_const fun _ ↦ Or.inr hp.le
  have hclosed : IsClosed (lpSphere p V) := isClosed_eq hcont continuous_const
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    hclosed fun x hx i _ ↦ abs_le.mp (abs_le_one_of_mem_lpSphere hp hx i)

/-- For `0 < p`, the nonnegative `ℓ_p` unit sphere `lpSphereNonneg p V` is compact in `V → ℝ`. -/
theorem isCompact_lpSphereNonneg {p : ℝ} (hp : 0 < p) (V : Type*) [Fintype V] :
    IsCompact (lpSphereNonneg p V) := by
  have hcont : Continuous (fun x : V → ℝ ↦ ∑ i : V, x i ^ p) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).rpow_const fun _ ↦ Or.inr hp.le
  have hclosed : IsClosed (lpSphereNonneg p V) := by
    have hset : lpSphereNonneg p V =
        (⋂ i : V, {x : V → ℝ | 0 ≤ x i}) ∩ {x : V → ℝ | ∑ i : V, x i ^ p = 1} := by
      ext x; simp
    rw [hset]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq hcont continuous_const)
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hclosed fun x hx i _ ↦ ⟨hx.1 i, (abs_of_nonneg (hx.1 i)) ▸
      abs_le_one_of_mem_lpSphere hp (lpSphereNonneg_subset_lpSphere p V hx) i⟩

/-- For `0 < p`, `lpSphereNonneg p V` is nonempty if and only if `V` is nonempty. -/
theorem nonempty_lpSphereNonneg_iff {p : ℝ} (hp : 0 < p) (V : Type*) [Fintype V] :
    (lpSphereNonneg p V).Nonempty ↔ Nonempty V := by
  refine ⟨fun ⟨x, _, hsum⟩ ↦ ?_, fun ⟨v₀⟩ ↦ ?_⟩
  · by_contra hE; have := not_nonempty_iff.mp hE; simp at hsum
  · classical
    refine ⟨fun v ↦ if v = v₀ then 1 else 0, fun v ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [hp.ne']

/-- The uniform `ℓ_p`-normalized vector `(|V|)^{-1/p} · 1` on `V`. -/
noncomputable def uniformLpVec (p : ℝ) (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ) ^ (-(1 : ℝ) / p)

lemma uniformLpVec_def (p : ℝ) (V : Type*) [Fintype V] :
    uniformLpVec p V = fun _ ↦ (Fintype.card V : ℝ) ^ (-(1 : ℝ) / p) := rfl

@[simp, grind =] lemma uniformLpVec_apply (p : ℝ) (V : Type*) [Fintype V] (i : V) :
    uniformLpVec p V i = (Fintype.card V : ℝ) ^ (-(1 : ℝ) / p) := rfl

/-- When `V` is nonempty and `p ≠ 0`, `uniformLpVec p V ∈ lpSphereNonneg p V`. -/
theorem uniformLpVec_mem_lpSphereNonneg {p : ℝ} (hp : p ≠ 0) (V : Type*) [Fintype V] [Nonempty V] :
    uniformLpVec p V ∈ lpSphereNonneg p V := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ Real.rpow_nonneg hcard.le _, ?_⟩
  simp only [uniformLpVec_apply, sum_const, card_univ, nsmul_eq_mul, ← Real.rpow_mul hcard.le]
  rw [div_mul_cancel₀ (-1) hp, Real.rpow_neg_one, mul_inv_cancel₀ hcard.ne']

end PolyFormAndSpheres

/-! ### 2. The `p`-Spectral Radius `λ^{(p)}(H)` -/

section PSpectralRadiusDef

variable {r : ℕ} {V : Type*} [Fintype V]

/-- The `p`-spectral radius `λ^{(p)}(H) = sup_{‖x‖_p = 1} P_H(x)` of an `r`-uniform hypergraph `H`.
-/
noncomputable def pSpectralRadius (p : ℝ) (H : UniformHypergraph r V) : ℝ :=
  sSup (H.polyForm '' lpSphere p V)

lemma pSpectralRadius_def (p : ℝ) (H : UniformHypergraph r V) :
    H.pSpectralRadius p = sSup (H.polyForm '' lpSphere p V) := rfl

/-- The `p`-spectral radius of the empty hypergraph is `0`. -/
@[simp] lemma pSpectralRadius_empty (p : ℝ) : (empty r V).pSpectralRadius p = 0 := by
  rw [pSpectralRadius_def]
  rcases (lpSphere p V).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · simp only [polyForm_empty]
    rw [hne.image_const, csSup_singleton]

/-- Boundedness above of `H.polyForm '' lpSphere p V` when `0 < p`. -/
theorem bddAbove_polyForm_lpSphere {p : ℝ} (hp : 0 < p) (H : UniformHypergraph r V) :
    BddAbove (H.polyForm '' lpSphere p V) :=
  ((isCompact_lpSphere hp V).image H.continuous_polyForm).bddAbove

/-- Boundedness above of `H.polyForm '' lpSphereNonneg p V` when `0 < p`. -/
theorem bddAbove_polyForm_lpSphereNonneg {p : ℝ} (hp : 0 < p) (H : UniformHypergraph r V) :
    BddAbove (H.polyForm '' lpSphereNonneg p V) :=
  ((isCompact_lpSphereNonneg hp V).image H.continuous_polyForm).bddAbove

/-- Any `x ∈ lpSphere p V` (`0 < p`) satisfies `H.polyForm x ≤ H.pSpectralRadius p`. -/
theorem polyForm_le_pSpectralRadius {p : ℝ} (hp : 0 < p) (H : UniformHypergraph r V)
    {x : V → ℝ} (hx : x ∈ lpSphere p V) :
    H.polyForm x ≤ H.pSpectralRadius p :=
  le_csSup (H.bddAbove_polyForm_lpSphere hp) ⟨x, hx, rfl⟩

/-- The `p`-spectral radius `λ^{(p)}(H)` equals the supremum of `H.polyForm` over the nonnegative
`ℓ_p` unit sphere `lpSphereNonneg p V` (`0 < p`). -/
theorem pSpectralRadius_eq_sSup_lpSphereNonneg {p : ℝ} (hp : 0 < p)
    (H : UniformHypergraph r V) :
    H.pSpectralRadius p = sSup (H.polyForm '' lpSphereNonneg p V) := by
  rw [pSpectralRadius_def]
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : lpSphere p V = ∅ := by ext x; simp [mem_lpSphere_iff]
    have h2 : lpSphereNonneg p V = ∅ := by ext x; simp [mem_lpSphereNonneg_iff]
    simp [h1, h2]
  · have hne : (lpSphereNonneg p V).Nonempty := (nonempty_lpSphereNonneg_iff hp V).mpr hV
    refine le_antisymm ?_ ?_
    · refine csSup_le ((hne.mono (lpSphereNonneg_subset_lpSphere p V)).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (H.polyForm_le_polyForm_abs x).trans
        (le_csSup (H.bddAbove_polyForm_lpSphereNonneg hp)
          ⟨fun v ↦ |x v|, abs_mem_lpSphereNonneg_of_mem_lpSphere hx, rfl⟩)
    · exact csSup_le_csSup (H.bddAbove_polyForm_lpSphere hp) (hne.image _)
        (Set.image_mono (lpSphereNonneg_subset_lpSphere p V))

/-- Attainment: when `V` is nonempty and `0 < p`, there exists `x ∈ lpSphereNonneg p V` achieving
`H.polyForm x = H.pSpectralRadius p`. -/
theorem exists_isMaxOn_polyForm_lpSphereNonneg [Nonempty V] {p : ℝ} (hp : 0 < p)
    (H : UniformHypergraph r V) :
    ∃ x ∈ lpSphereNonneg p V, H.polyForm x = H.pSpectralRadius p := by
  have hne : (lpSphereNonneg p V).Nonempty := (nonempty_lpSphereNonneg_iff hp V).mpr ‹_›
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_lpSphereNonneg hp V).exists_isMaxOn hne H.continuous_polyForm.continuousOn
  refine ⟨x, hx, ?_⟩
  rw [H.pSpectralRadius_eq_sSup_lpSphereNonneg hp]
  refine le_antisymm (le_csSup (H.bddAbove_polyForm_lpSphereNonneg hp) ⟨x, hx, rfl⟩)
    (csSup_le (hne.image _) ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-- Nonnegativity of `H.pSpectralRadius p` (`0 < p`). -/
theorem pSpectralRadius_nonneg {p : ℝ} (hp : 0 < p) (H : UniformHypergraph r V) :
    0 ≤ H.pSpectralRadius p := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hemp : lpSphere p V = ∅ := by ext x; simp [mem_lpSphere_iff]
    simp [pSpectralRadius_def, hemp]
  · obtain ⟨x, hx, hEq⟩ := H.exists_isMaxOn_polyForm_lpSphereNonneg hp
    exact hEq ▸ H.polyForm_nonneg hx.1

/-- Homogeneous upper bound: for `0 < p` and any `x : V → ℝ` with `∀ v, 0 ≤ x v`,
`H.polyForm x ≤ H.pSpectralRadius p * (∑ v, x v ^ p) ^ ((r : ℝ) / p)`. -/
theorem polyForm_le_pSpectralRadius_mul {p : ℝ} (hp : 0 < p) (H : UniformHypergraph r V)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polyForm x ≤ H.pSpectralRadius p * (∑ v : V, x v ^ p) ^ ((r : ℝ) / p) := by
  set S : ℝ := ∑ v : V, x v ^ p
  have hS_nn : 0 ≤ S := sum_nonneg fun v _ ↦ Real.rpow_nonneg (hx v) p
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hx0 : ∀ v : V, x v = 0 := fun v ↦ by
      have hv : x v ^ p = 0 :=
        (sum_eq_zero_iff_of_nonneg fun w _ ↦ Real.rpow_nonneg (hx w) p).mp hS0.symm v (mem_univ v)
      exact (Real.rpow_eq_zero (hx v) hp.ne').mp hv
    have hpoly0 : H.polyForm x = 0 := by
      rcases r.eq_zero_or_pos with rfl | hr
      · simp [polyForm_def]
      · rw [polyForm_def, mul_eq_zero]; right
        refine sum_eq_zero fun e he ↦ ?_
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [H.edge_card e he]; exact hr)
        exact prod_eq_zero hv (hx0 v)
    rw [hpoly0]
    exact mul_nonneg (H.pSpectralRadius_nonneg hp) (Real.rpow_nonneg hS_nn _)
  · set c : ℝ := S ^ (-(1 : ℝ) / p)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hS_pos _
    set y : V → ℝ := c • x
    have hy_mem : y ∈ lpSphereNonneg p V := by
      refine ⟨fun v ↦ mul_nonneg hc_pos.le (hx v), ?_⟩
      have hterm : ∀ v : V, (c * x v) ^ p = c ^ p * x v ^ p := fun v ↦
        Real.mul_rpow hc_pos.le (hx v)
      simp_rw [y, Pi.smul_apply, smul_eq_mul, hterm, ← mul_sum]
      rw [show c ^ p = S⁻¹ by
        rw [← Real.rpow_mul hS_pos.le, div_mul_cancel₀ (-1) hp.ne', Real.rpow_neg_one]]
      exact inv_mul_cancel₀ hS_pos.ne'
    have hyle : H.polyForm y ≤ H.pSpectralRadius p :=
      H.polyForm_le_pSpectralRadius hp (lpSphereNonneg_subset_lpSphere p V hy_mem)
    have hxy : x = (S ^ ((1 : ℝ) / p)) • y := by
      ext v
      simp only [y, Pi.smul_apply, smul_eq_mul, c, ← mul_assoc]
      have hsum_exp : (1 : ℝ) / p + -(1 : ℝ) / p = 0 := by ring
      rw [← Real.rpow_add hS_pos, hsum_exp, Real.rpow_zero, one_mul]
    rw [hxy, H.polyForm_smul]
    have hpow : (S ^ ((1 : ℝ) / p)) ^ r = S ^ ((r : ℝ) / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
      congr 1; ring
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hyle (Real.rpow_nonneg hS_nn _)

/-- Monotonicity of `pSpectralRadius p` under edge inclusion (`0 < p`). -/
theorem pSpectralRadius_mono {p : ℝ} (hp : 0 < p) {H₁ H₂ : UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.pSpectralRadius p ≤ H₂.pSpectralRadius p := by
  rw [H₁.pSpectralRadius_eq_sSup_lpSphereNonneg hp, H₂.pSpectralRadius_eq_sSup_lpSphereNonneg hp]
  rcases isEmpty_or_nonempty V with hV | hV
  · have hemp : lpSphereNonneg p V = ∅ := by ext x; simp [mem_lpSphereNonneg_iff]
    simp [hemp]
  · refine csSup_le (((nonempty_lpSphereNonneg_iff hp V).mpr hV).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : H₁.polyForm x ≤ H₂.polyForm x := by
      rw [polyForm_def, polyForm_def]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ prod_nonneg fun v _ ↦ hx.1 v)
        (Nat.cast_nonneg r)
    exact hle.trans (le_csSup (H₂.bddAbove_polyForm_lpSphereNonneg hp) ⟨x, hx, rfl⟩)

/-- Pushing forward along a bijection `φ : U ≃ V` preserves `pSpectralRadius p`. -/
theorem pSpectralRadius_mapEquiv {U : Type*} [Fintype U] (p : ℝ) (φ : U ≃ V)
    (H : UniformHypergraph r U) :
    (H.mapEquiv φ).pSpectralRadius p = H.pSpectralRadius p := by
  rw [pSpectralRadius_def, pSpectralRadius_def]
  have himg : (H.mapEquiv φ).polyForm '' lpSphere p V = H.polyForm '' lpSphere p U := by
    ext t; simp only [Set.mem_image, mem_lpSphere_iff]
    refine ⟨fun ⟨x, hx, htx⟩ ↦ ⟨x ∘ φ, ?_, ?_⟩, fun ⟨y, hy, hty⟩ ↦ ⟨y ∘ φ.symm, ?_, ?_⟩⟩
    · simpa [φ.sum_comp (fun v ↦ |x v| ^ p)] using hx
    · rw [← htx, polyForm_mapEquiv]
    · simpa [φ.symm.sum_comp (fun u ↦ |y u| ^ p)] using hy
    · rw [← hty, polyForm_mapEquiv]; congr 1; ext u; simp
  rw [himg]

/-- Isomorphic `r`-uniform hypergraphs have equal `p`-spectral radii. -/
theorem pSpectralRadius_congr_iso {U : Type*} [Fintype U] (p : ℝ)
    {H : UniformHypergraph r U} {K : UniformHypergraph r V} (hiso : H.IsIso K) :
    H.pSpectralRadius p = K.pSpectralRadius p := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rw [← φ.mapEquiv_eq, pSpectralRadius_mapEquiv]

/-- A nonempty `r`-uniform hypergraph with `1 ≤ r` has strictly positive `p`-spectral radius
(`0 < p`). -/
theorem pSpectralRadius_pos_of_edges_nonempty (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p)
    {H : UniformHypergraph r V} (hne : H.edges.Nonempty) :
    0 < H.pSpectralRadius p := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  have he_card : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := he_card.ne'
  let x : V → ℝ := fun v ↦ if v ∈ e₀ then (r : ℝ) ^ (-(1 : ℝ) / p) else 0
  have hx_mem : x ∈ lpSphereNonneg p V := by
    refine ⟨fun v ↦ by dsimp [x]; split_ifs; exacts [Real.rpow_nonneg he_card.le _, le_rfl], ?_⟩
    have hsum_ite : ∀ v : V, x v ^ p = if v ∈ e₀ then ((r : ℝ) ^ (-(1 : ℝ) / p)) ^ p else 0 :=
      fun v ↦ by
        dsimp [x]; split_ifs
        · rfl
        · exact Real.zero_rpow hp.ne'
    simp_rw [hsum_ite, sum_ite_mem, univ_inter, sum_const, H.edge_card e₀ he₀, nsmul_eq_mul,
      ← Real.rpow_mul he_card.le, div_mul_cancel₀ (-1) hp.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ hr_ne]
  have hpoly_pos : 0 < H.polyForm x := by
    rw [polyForm_def]
    refine mul_pos he_card (sum_pos' (fun e _ ↦ prod_nonneg fun v _ ↦ hx_mem.1 v)
      ⟨e₀, he₀, prod_pos fun v hv ↦ ?_⟩)
    simp [x, hv, Real.rpow_pos_of_pos he_card _]
  exact hpoly_pos.trans_le
    (H.polyForm_le_pSpectralRadius hp (lpSphereNonneg_subset_lpSphere p V hx_mem))

end PSpectralRadiusDef

/-! ### 3. Eigenvectors, Eigenequations, Frankl–Rödl Support, and Vertex Equivalence -/

section EquivalenceRelation

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Two vertices `u` and `v` are **equivalent** in `H` (`H.AreEquivalent u v`) if the
transposition `Equiv.swap u v` preserves `H.edges`. -/
def AreEquivalent (H : UniformHypergraph r V) (u v : V) : Prop :=
  ∀ ⦃e : Finset V⦄, e ∈ H.edges → e.map (Equiv.swap u v).toEmbedding ∈ H.edges

lemma areEquivalent_def (H : UniformHypergraph r V) (u v : V) :
    H.AreEquivalent u v =
      (∀ ⦃e : Finset V⦄, e ∈ H.edges → e.map (Equiv.swap u v).toEmbedding ∈ H.edges) := rfl

lemma areEquivalent_refl (H : UniformHypergraph r V) (u : V) : H.AreEquivalent u u := by
  intro e he; simpa using he

lemma AreEquivalent.symm {H : UniformHypergraph r V} {u v : V} (h : H.AreEquivalent u v) :
    H.AreEquivalent v u := by
  intro e he; simpa [Equiv.swap_comm] using h he

lemma AreEquivalent.map_mem_edges_iff {H : UniformHypergraph r V} {u v : V}
    (h : H.AreEquivalent u v) {e : Finset V} :
    e.map (Equiv.swap u v).toEmbedding ∈ H.edges ↔ e ∈ H.edges :=
  ⟨fun hmem ↦ by
    have hmem2 := h hmem
    have hid : (e.map (Equiv.swap u v).toEmbedding).map (Equiv.swap u v).toEmbedding = e := by
      ext w; simp
    rwa [hid] at hmem2, fun he ↦ h he⟩

end EquivalenceRelation

section EigenvectorsAndSymmetry

variable {r : ℕ} {V : Type*} [Fintype V]

/-- A vector `x : V → ℝ` is an **eigenvector** corresponding to `λ^{(p)}(H)` if `x ∈ lpSphere p V`
and `H.polyForm x = H.pSpectralRadius p`. -/
def IsPEigenvector (p : ℝ) (H : UniformHypergraph r V) (x : V → ℝ) : Prop :=
  x ∈ lpSphere p V ∧ H.polyForm x = H.pSpectralRadius p

lemma isPEigenvector_def (p : ℝ) (H : UniformHypergraph r V) (x : V → ℝ) :
    H.IsPEigenvector p x = (x ∈ lpSphere p V ∧ H.polyForm x = H.pSpectralRadius p) := rfl

@[simp, grind =] lemma isPEigenvector_iff {p : ℝ} {H : UniformHypergraph r V} {x : V → ℝ} :
    H.IsPEigenvector p x ↔ x ∈ lpSphere p V ∧ H.polyForm x = H.pSpectralRadius p := Iff.rfl

/-- **Lagrange eigenequation** for nonnegative eigenvectors of `λ^{(p)}(H)` (`0 < p`, `1 ≤ r`):
at every positive coordinate `0 < x i`,
`λ^{(p)}(H) * x i ^ (p - 1) = ∑ e ∈ H.incEdges i, ∏ v ∈ e.erase i, x v`. -/
theorem eigenequation_of_isPEigenvector_nonneg [DecidableEq V] (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p)
    {H : UniformHypergraph r V} {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v)
    (heig : H.IsPEigenvector p x) {i : V} (hxi : 0 < x i) :
    H.pSpectralRadius p * x i ^ (p - 1) = ∑ e ∈ H.incEdges i, ∏ v ∈ e.erase i, x v := by
  let e_i : V → ℝ := Pi.single (M := fun _ ↦ ℝ) i 1
  let S_i : ℝ := ∑ e ∈ H.incEdges i, ∏ v ∈ e.erase i, x v
  let R : ℝ := ∑ v ∈ univ.erase i, x v ^ p
  have hS_sum : R + x i ^ p = 1 := by
    have hsum1 : ∑ v : V, x v ^ p = 1 := by
      simpa [show ∀ v, |x v| = x v from fun v ↦ abs_of_nonneg (hx_nn v)] using heig.1
    rw [← add_sum_erase univ (fun v ↦ x v ^ p) (mem_univ i), add_comm] at hsum1
    exact hsum1
  let N : ℝ → ℝ := fun t ↦ H.polyForm x + t * ((r : ℝ) * S_i)
  let M : ℝ → ℝ := fun t ↦ R + (x i + t) ^ p
  let F : ℝ → ℝ := fun t ↦ N t / M t ^ ((r : ℝ) / p)
  have hF_le : ∀ᶠ t in 𝓝 (0 : ℝ), F t ≤ F 0 := by
    have hopen : Set.Ioi (-x i) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by linarith)
    filter_upwards [hopen] with t ht
    have hxt_nn : ∀ v : V, 0 ≤ (x + t • e_i) v := fun v ↦ by
      by_cases hvi : v = i
      · subst hvi
        simp only [e_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        exact le_of_lt (by linarith [Set.mem_Ioi.mp ht])
      · simp only [e_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hvi,
          mul_zero, add_zero]
        exact hx_nn v
    have hM_eq : ∑ v : V, (x + t • e_i) v ^ p = M t := by
      rw [← add_sum_erase univ (fun v ↦ (x + t • e_i) v ^ p) (mem_univ i), add_comm]
      have hfst : (x + t • e_i) i ^ p = (x i + t) ^ p := by simp [e_i]
      have hsnd : ∑ v ∈ univ.erase i, (x + t • e_i) v ^ p = R :=
        sum_congr rfl fun v hv ↦ by
          have hvi : v ≠ i := (mem_erase.mp hv).1
          simp [e_i, hvi]
      rw [hfst, hsnd]
    have hN_eq : H.polyForm (x + t • e_i) = N t := H.polyForm_add_smul_single x i t
    have hle := H.polyForm_le_pSpectralRadius_mul hp hxt_nn
    rw [hN_eq, hM_eq] at hle
    have hM_pos : 0 < M t := by
      have hR_nn : 0 ≤ R := sum_nonneg fun v _ ↦ Real.rpow_nonneg (hx_nn v) p
      have hpow_pos : 0 < (x i + t) ^ p := Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp ht]) p
      linarith
    have hD_pos : 0 < M t ^ ((r : ℝ) / p) := Real.rpow_pos_of_pos hM_pos _
    have hF0 : F 0 = H.pSpectralRadius p := by
      simp [F, N, M, hS_sum, heig.2]
    rw [hF0, div_le_iff₀ hD_pos]
    exact hle
  have hN_deriv : HasDerivAt N ((r : ℝ) * S_i) 0 := by
    simpa [N] using ((hasDerivAt_id (0 : ℝ)).mul_const ((r : ℝ) * S_i)).const_add (H.polyForm x)
  have hM_deriv : HasDerivAt M (p * x i ^ (p - 1)) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ x i + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have hpow := hinner.rpow_const (p := p) (Or.inl (by simpa using hxi.ne'))
    simpa [M] using hpow.const_add R
  have hM0 : M 0 = 1 := by simp [M, hS_sum]
  have hD_deriv : HasDerivAt (fun t ↦ M t ^ ((r : ℝ) / p)) ((r : ℝ) * x i ^ (p - 1)) 0 := by
    have hpow := hM_deriv.rpow_const (p := (r : ℝ) / p) (Or.inl (by rw [hM0]; exact one_ne_zero))
    refine hpow.congr_deriv ?_
    rw [hM0, Real.one_rpow, mul_one]; field_simp [hp.ne']
  have hD0_ne : M 0 ^ ((r : ℝ) / p) ≠ 0 := by rw [hM0, Real.one_rpow]; exact one_ne_zero
  have hF_deriv : HasDerivAt F
      (((r : ℝ) * S_i * 1 - H.polyForm x * ((r : ℝ) * x i ^ (p - 1))) / 1 ^ 2) 0 := by
    change HasDerivAt (fun t ↦ N t / M t ^ ((r : ℝ) / p)) _ 0
    convert hN_deriv.div hD_deriv hD0_ne using 2
    all_goals simp [N, M, hM0]
  have hzero : ((r : ℝ) * S_i * 1 - H.polyForm x * ((r : ℝ) * x i ^ (p - 1))) / 1 ^ 2 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero hF_le hF_deriv
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [one_pow, div_one, mul_one, sub_eq_zero, heig.2] at hzero
  nlinarith

/-- **Frankl–Rödl minimum-support pair-covering lemma (`p = 1`)**: if `x ∈ lpSphereNonneg 1 V` is
an eigenvector for `λ^{(1)}(H)` having minimum support cardinality among all nonnegative
eigenvectors of `λ^{(1)}(H)`, then every pair of distinct vertices `u ≠ v` in `supp(x)` lies in
some hyperedge of `H.induce (supp x)`. -/
theorem exists_edge_mem_induce_of_minSupport_isPEigenvector [DecidableEq V]
    {H : UniformHypergraph r V} {x : V → ℝ}
    (hx_mem : x ∈ lpSphereNonneg 1 V) (heig : H.IsPEigenvector 1 x)
    (hmin : ∀ y ∈ lpSphereNonneg 1 V, H.IsPEigenvector 1 y →
      #(univ.filter fun w ↦ x w ≠ 0) ≤ #(univ.filter fun w ↦ y w ≠ 0))
    {u v : V} (huv : u ≠ v)
    (hu : u ∈ univ.filter fun w ↦ x w ≠ 0) (hv : v ∈ univ.filter fun w ↦ x w ≠ 0) :
    ∃ e ∈ (H.induce (univ.filter fun w ↦ x w ≠ 0)).edges, u ∈ e ∧ v ∈ e := by
  set S := univ.filter fun w ↦ x w ≠ 0
  have hxu_pos : 0 < x u := lt_of_le_of_ne (hx_mem.1 u) ((mem_filter.mp hu).2.symm)
  have hxv_pos : 0 < x v := lt_of_le_of_ne (hx_mem.1 v) ((mem_filter.mp hv).2.symm)
  by_contra hnone
  let e_u : V → ℝ := Pi.single (M := fun _ ↦ ℝ) u 1
  let e_v : V → ℝ := Pi.single (M := fun _ ↦ ℝ) v 1
  let d : V → ℝ := e_u - e_v
  have hdu : d u = 1 := by simp [d, e_u, e_v, huv]
  have hdv : d v = -1 := by simp [d, e_u, e_v, huv.symm]
  have hdw : ∀ {w : V}, w ≠ u → w ≠ v → d w = 0 := fun hwu hwv ↦ by
    simp [d, e_u, e_v, hwu, hwv]
  have hlin_edge : ∀ e ∈ H.edges, ∀ t : ℝ,
      ∏ z ∈ e, (x z + t * d z) =
        (∏ z ∈ e, x z) +
          t * (if u ∈ e ∧ v ∉ e then ∏ z ∈ e.erase u, x z
            else if v ∈ e ∧ u ∉ e then -(∏ z ∈ e.erase v, x z) else 0) := fun e he t ↦ by
    by_cases huv_e : u ∈ e ∧ v ∈ e
    · have hnotS : ¬ (e ⊆ S) := fun heS ↦ hnone ⟨e, mem_induce_edges_iff.mpr ⟨he, heS⟩, huv_e⟩
      obtain ⟨w, hwe, hwS⟩ := Finset.not_subset.mp hnotS
      have hxw0 : x w = 0 := by
        by_contra hne; exact hwS (mem_filter.mpr ⟨mem_univ w, hne⟩)
      have hwu : w ≠ u := fun h ↦ hwS (h ▸ hu)
      have hwv : w ≠ v := fun h ↦ hwS (h ▸ hv)
      have hLHS : ∏ z ∈ e, (x z + t * d z) = 0 := prod_eq_zero hwe (by simp [hxw0, hdw hwu hwv])
      have hRHS : ∏ z ∈ e, x z = 0 := prod_eq_zero hwe hxw0
      simp [hLHS, hRHS, huv_e.1, huv_e.2]
    · by_cases hue : u ∈ e
      · have hve : v ∉ e := fun hv' ↦ huv_e ⟨hue, hv'⟩
        rw [ite_eq_left ⟨hue, hve⟩, ← mul_prod_erase e _ hue, ← mul_prod_erase e x hue]
        have hother : ∏ z ∈ e.erase u, (x z + t * d z) = ∏ z ∈ e.erase u, x z :=
          prod_congr rfl fun z hz ↦ by
            have hzu : z ≠ u := (mem_erase.mp hz).1
            have hzv : z ≠ v := fun h ↦ hve (h ▸ mem_of_mem_erase hz)
            simp [hdw hzu hzv]
        rw [hother, hdu]; ring
      · by_cases hve : v ∈ e
        · have hue' : u ∉ e := hue
          rw [ite_eq_right (by simp [hue']), ite_eq_left ⟨hve, hue'⟩,
            ← mul_prod_erase e _ hve, ← mul_prod_erase e x hve]
          have hother : ∏ z ∈ e.erase v, (x z + t * d z) = ∏ z ∈ e.erase v, x z :=
            prod_congr rfl fun z hz ↦ by
              have hzv : z ≠ v := (mem_erase.mp hz).1
              have hzu : z ≠ u := fun h ↦ hue' (h ▸ mem_of_mem_erase hz)
              simp [hdw hzu hzv]
          rw [hother, hdv]; ring
        · rw [ite_eq_right (by simp [hue]), ite_eq_right (by simp [hve]), mul_zero, add_zero]
          exact prod_congr rfl fun z hz ↦ by
            have hzu : z ≠ u := fun h ↦ hue (h ▸ hz)
            have hzv : z ≠ v := fun h ↦ hve (h ▸ hz)
            simp [hdw hzu hzv]
  let coeff : ℝ := (r : ℝ) * ∑ e ∈ H.edges,
    if u ∈ e ∧ v ∉ e then ∏ z ∈ e.erase u, x z
    else if v ∈ e ∧ u ∉ e then -(∏ z ∈ e.erase v, x z) else 0
  have hpoly_lin : ∀ t : ℝ, H.polyForm (x + t • d) = H.polyForm x + t * coeff := fun t ↦ by
    rw [polyForm_def, polyForm_def]
    have hsum : ∑ e ∈ H.edges, ∏ z ∈ e, (x + t • d) z =
        (∑ e ∈ H.edges, ∏ z ∈ e, x z) +
          t * ∑ e ∈ H.edges,
            if u ∈ e ∧ v ∉ e then ∏ z ∈ e.erase u, x z
            else if v ∈ e ∧ u ∉ e then -(∏ z ∈ e.erase v, x z) else 0 := by
      have hcongr : ∀ e ∈ H.edges, ∏ z ∈ e, (x + t • d) z =
          (∏ z ∈ e, x z) +
            t * (if u ∈ e ∧ v ∉ e then ∏ z ∈ e.erase u, x z
              else if v ∈ e ∧ u ∉ e then -(∏ z ∈ e.erase v, x z) else 0) := fun e he ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hlin_edge e he t
      rw [sum_congr rfl hcongr, sum_add_distrib, ← mul_sum]
    rw [hsum, mul_add, ← mul_assoc, mul_comm (r : ℝ) t, mul_assoc]
  have step : ∀ (t : ℝ) (drop : V), drop ∈ S → x drop + t * d drop = 0 →
      (∀ w : V, 0 ≤ (x + t • d) w) → 0 ≤ t * coeff → False := by
    intro t drop hdrop hzero hy_nn hpos
    let y : V → ℝ := x + t • d
    have hd_sum : ∑ w : V, d w = 0 := by
      have h1 : ∑ w : V, e_u w = 1 := by simp [e_u]
      have h2 : ∑ w : V, e_v w = 1 := by simp [e_v]
      simp [d, sum_sub_distrib, h1, h2]
    have hy_sum : ∑ w : V, y w = 1 := by
      have hx_sum : ∑ w : V, x w = 1 := by simpa using hx_mem.2
      have hy_expand : ∑ w : V, y w = (∑ w : V, x w) + t * ∑ w : V, d w := by
        simp [y, sum_add_distrib, ← mul_sum]
      rw [hy_expand, hx_sum, hd_sum, mul_zero, add_zero]
    have hy_mem : y ∈ lpSphereNonneg 1 V := ⟨hy_nn, by simpa using hy_sum⟩
    have hy_le : H.polyForm y ≤ H.pSpectralRadius 1 :=
      H.polyForm_le_pSpectralRadius zero_lt_one (lpSphereNonneg_subset_lpSphere 1 V hy_mem)
    have hy_ge : H.pSpectralRadius 1 ≤ H.polyForm y := by
      rw [← heig.2, hpoly_lin t]; linarith
    have hy_eig : H.IsPEigenvector 1 y :=
      ⟨lpSphereNonneg_subset_lpSphere 1 V hy_mem, le_antisymm hy_le hy_ge⟩
    have hsupp_sub : (univ.filter fun w ↦ y w ≠ 0) ⊆ S.erase drop := fun w hw ↦ by
      rcases mem_filter.mp hw with ⟨_, hyw⟩
      refine mem_erase.mpr ⟨fun hwd ↦ hyw (hwd ▸ hzero), mem_filter.mpr ⟨mem_univ w, fun hxw ↦ ?_⟩⟩
      by_cases hwu : w = u
      · subst hwu; exact hxu_pos.ne' hxw
      · by_cases hwv : w = v
        · subst hwv; exact hxv_pos.ne' hxw
        · exact hyw (by simp [y, hdw hwu hwv, hxw])
    have hcard_lt : #(univ.filter fun w ↦ y w ≠ 0) < #S :=
      (Finset.card_le_card hsupp_sub).trans_lt (card_erase_lt_of_mem hdrop)
    exact (Nat.not_le_of_gt hcard_lt) (hmin y hy_mem hy_eig)
  rcases le_total 0 coeff with hcoeff | hcoeff
  · refine step (x v) v hv (by rw [hdv]; ring) (fun w ↦ ?_) (mul_nonneg hxv_pos.le hcoeff)
    by_cases hwu : w = u
    · subst hwu; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdu, mul_one]; linarith
    · by_cases hwv : w = v
      · subst hwv; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdv]; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdw hwu hwv, mul_zero, add_zero]
        exact hx_mem.1 w
  · refine step (-x u) u hu (by rw [hdu]; ring) (fun w ↦ ?_)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) hcoeff)
    by_cases hwu : w = u
    · subst hwu; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdu]; linarith
    · by_cases hwv : w = v
      · subst hwv; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdv]; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdw hwu hwv, mul_zero, add_zero]
        exact hx_mem.1 w

/-- **Nikiforov's vertex-equivalence symmetry lemma**: if `1 ≤ r`, `1 < p`,
`H.edges.Nonempty`, `u` and `v` are equivalent in `H`, and `x ∈ lpSphereNonneg p V` is an
eigenvector for `λ^{(p)}(H)`, then `x u = x v`. -/
theorem eq_of_areEquivalent_of_isPEigenvector_nonneg [DecidableEq V] (hr : 1 ≤ r) {p : ℝ}
    (hp : 1 < p) {H : UniformHypergraph r V} (hne : H.edges.Nonempty) {u v : V}
    (huv : H.AreEquivalent u v) {x : V → ℝ} (hx_nn : ∀ w, 0 ≤ x w)
    (heig : H.IsPEigenvector p x) :
    x u = x v := by
  by_contra hne_val
  have huv_ne : u ≠ v := fun h ↦ hne_val (congrArg x h)
  let σ : Equiv.Perm V := Equiv.swap u v
  let x' : V → ℝ := x ∘ σ
  let z : V → ℝ := fun w ↦ (x w + x' w) / 2
  have hz_nn : ∀ w, 0 ≤ z w := fun w ↦ div_nonneg (add_nonneg (hx_nn w) (hx_nn (σ w))) (by norm_num)
  have hx1 : ∑ w : V, x w ^ p = 1 := by
    simpa [show ∀ w, |x w| = x w from fun w ↦ abs_of_nonneg (hx_nn w)] using heig.1
  have hsum_x' : ∑ w : V, x' w ^ p = 1 := by
    rw [show (∑ w : V, x' w ^ p) = ∑ w : V, x (σ w) ^ p from rfl,
      Equiv.sum_comp (σ : V ≃ V) (fun w ↦ x w ^ p), hx1]
  have hz_le_coord : ∀ w : V, z w ^ p ≤ (x w ^ p + x' w ^ p) / 2 := fun w ↦ by
    have hconv := (strictConvexOn_rpow hp).convexOn
    have h2 := hconv.2 (Set.mem_Ici.mpr (hx_nn w)) (Set.mem_Ici.mpr (hx_nn (σ w)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h1eq : (1 / 2 : ℝ) • x w + (1 / 2 : ℝ) • x' w = z w := by
      simp [z, x', smul_eq_mul]; ring
    have h2eq : (1 / 2 : ℝ) • (x w ^ p) + (1 / 2 : ℝ) • (x' w ^ p) = (x w ^ p + x' w ^ p) / 2 := by
      simp [smul_eq_mul]; ring
    rw [← h1eq, ← h2eq]; exact h2
  have hz_lt_u : z u ^ p < (x u ^ p + x' u ^ p) / 2 := by
    have hxu' : x' u = x v := by simp [x', σ]
    have hstrict := (strictConvexOn_rpow hp).2 (Set.mem_Ici.mpr (hx_nn u))
      (Set.mem_Ici.mpr (hx_nn v)) hne_val
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h1eq : (1 / 2 : ℝ) • x u + (1 / 2 : ℝ) • x v = z u := by
      simp [z, hxu', smul_eq_mul]; ring
    have h2eq : (1 / 2 : ℝ) • (x u ^ p) + (1 / 2 : ℝ) • (x v ^ p) = (x u ^ p + x' u ^ p) / 2 := by
      simp [hxu', smul_eq_mul]; ring
    rw [← h1eq, ← h2eq]; exact hstrict
  have hz_sum_lt : ∑ w : V, z w ^ p < 1 := by
    have hsum_lt : ∑ w : V, z w ^ p < ∑ w : V, (x w ^ p + x' w ^ p) / 2 :=
      sum_lt_sum (fun w _ ↦ hz_le_coord w) ⟨u, mem_univ u, hz_lt_u⟩
    have hrhs : ∑ w : V, (x w ^ p + x' w ^ p) / 2 = 1 := by
      rw [← Finset.sum_div, sum_add_distrib, hx1, hsum_x']; norm_num
    linarith
  have hS_pos : 0 < ∑ w : V, z w ^ p := by
    have hnn : 0 ≤ ∑ w : V, z w ^ p := sum_nonneg fun w _ ↦ Real.rpow_nonneg (hz_nn w) p
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hz0 : ∀ w : V, z w = 0 := fun w ↦ by
      have hw : z w ^ p = 0 :=
        (sum_eq_zero_iff_of_nonneg fun y _ ↦ Real.rpow_nonneg (hz_nn y) p).mp h0.symm w (mem_univ w)
      exact (Real.rpow_eq_zero (hz_nn w) (by linarith)).mp hw
    have hx0 : ∀ w : V, x w = 0 := fun w ↦ by
      have hw : (x w + x (σ w)) / 2 = 0 := hz0 w
      linarith [hx_nn w, hx_nn (σ w)]
    simp [hx0, show p ≠ 0 by linarith] at hx1
  have hpoly_ge : H.polyForm x ≤ H.polyForm z := by
    let φ : Finset V → Finset V := fun e ↦ e.map σ.toEmbedding
    have hφ_mem : ∀ e ∈ H.edges, φ e ∈ H.edges := fun e he ↦ huv he
    have hφ_inv : ∀ e : Finset V, φ (φ e) = e := fun e ↦ by ext w; simp [φ, σ]
    have hpoly_x' : H.polyForm x' = H.polyForm x := by
      rw [polyForm_def, polyForm_def]
      congr 1
      refine sum_bij (fun e _ ↦ φ e) hφ_mem
        (fun e₁ _ e₂ _ h ↦ by have := congrArg φ h; rwa [hφ_inv, hφ_inv] at this)
        (fun e he ↦ ⟨φ e, hφ_mem e he, hφ_inv e⟩) (fun e _ ↦ ?_)
      simp [φ, x', prod_map]
    rw [show H.polyForm x = (H.polyForm x + H.polyForm x') / 2 by linarith [hpoly_x']]
    rw [polyForm_def, polyForm_def, polyForm_def]
    have h2 : ((r : ℝ) * ∑ e ∈ H.edges, ∏ w ∈ e, x w +
        (r : ℝ) * ∑ e ∈ H.edges, ∏ w ∈ e, x' w) / 2 =
        (r : ℝ) * ∑ e ∈ H.edges, ((∏ w ∈ e, x w) + (∏ w ∈ e, x' w)) / 2 := by
      rw [← mul_add, ← sum_add_distrib, ← Finset.sum_div]; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ ?_) (Nat.cast_nonneg r)
    by_cases hue : u ∈ e <;> by_cases hve : v ∈ e
    · have hu_er : u ∈ e.erase v := mem_erase.mpr ⟨huv_ne, hue⟩
      have hP_eq : ∏ w ∈ (e.erase v).erase u, z w = ∏ w ∈ (e.erase v).erase u, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwu : w ≠ u := (mem_erase.mp hw).1
          have hwv : w ≠ v := (mem_erase.mp (mem_of_mem_erase hw)).1
          dsimp [z, x', σ]
          rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; ring
      have hPx_eq : ∏ w ∈ (e.erase v).erase u, x' w = ∏ w ∈ (e.erase v).erase u, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwu : w ≠ u := (mem_erase.mp hw).1
          have hwv : w ≠ v := (mem_erase.mp (mem_of_mem_erase hw)).1
          simp [x', σ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
      have hprod_z : ∏ w ∈ e, z w = z u * z v * ∏ w ∈ (e.erase v).erase u, z w := by
        rw [← mul_prod_erase e z hve, ← mul_prod_erase (e.erase v) z hu_er]; ring
      have hprod_x : ∏ w ∈ e, x w = x u * x v * ∏ w ∈ (e.erase v).erase u, x w := by
        rw [← mul_prod_erase e x hve, ← mul_prod_erase (e.erase v) x hu_er]; ring
      have hprod_x' : ∏ w ∈ e, x' w = x' u * x' v * ∏ w ∈ (e.erase v).erase u, x' w := by
        rw [← mul_prod_erase e x' hve, ← mul_prod_erase (e.erase v) x' hu_er]; ring
      rw [hprod_z, hprod_x, hprod_x', hP_eq, hPx_eq]
      have hP_nn : 0 ≤ ∏ w ∈ (e.erase v).erase u, x w := prod_nonneg fun w _ ↦ hx_nn w
      have hamgm : x u * x v ≤ z u * z v := by
        have hzu : z u = (x u + x v) / 2 := by simp [z, x', σ]
        have hzv : z v = (x v + x u) / 2 := by simp [z, x', σ]
        rw [hzu, hzv]; nlinarith [sq_nonneg (x u - x v)]
      have hxx' : x u * x v = x' u * x' v := by simp [x', σ]; ring
      rw [← hxx']; nlinarith
    · have hzu_eq : z u = (x u + x v) / 2 := by simp [z, x', σ]
      have hother_z : ∏ w ∈ e.erase u, z w = ∏ w ∈ e.erase u, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwu : w ≠ u := (mem_erase.mp hw).1
          have hwv : w ≠ v := fun h ↦ hve (h ▸ mem_of_mem_erase hw)
          dsimp [z, x', σ]
          rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; ring
      have hother_x' : ∏ w ∈ e.erase u, x' w = ∏ w ∈ e.erase u, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwu : w ≠ u := (mem_erase.mp hw).1
          have hwv : w ≠ v := fun h ↦ hve (h ▸ mem_of_mem_erase hw)
          simp [x', σ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
      rw [← mul_prod_erase e z hue, ← mul_prod_erase e x hue, ← mul_prod_erase e x' hue,
        hother_z, hother_x', hzu_eq]
      have hx'u : x' u = x v := by simp [x', σ]
      rw [hx'u]; ring_nf; exact le_rfl
    · have hzv_eq : z v = (x u + x v) / 2 := by simp [z, x', σ]; ring
      have hother_z : ∏ w ∈ e.erase v, z w = ∏ w ∈ e.erase v, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwv : w ≠ v := (mem_erase.mp hw).1
          have hwu : w ≠ u := fun h ↦ hue (h ▸ mem_of_mem_erase hw)
          dsimp [z, x', σ]
          rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; ring
      have hother_x' : ∏ w ∈ e.erase v, x' w = ∏ w ∈ e.erase v, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwv : w ≠ v := (mem_erase.mp hw).1
          have hwu : w ≠ u := fun h ↦ hue (h ▸ mem_of_mem_erase hw)
          simp [x', σ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
      rw [← mul_prod_erase e z hve, ← mul_prod_erase e x hve, ← mul_prod_erase e x' hve,
        hother_z, hother_x', hzv_eq]
      have hx'v : x' v = x u := by simp [x', σ]
      rw [hx'v]; ring_nf; exact le_rfl
    · have heq_z : ∏ w ∈ e, z w = ∏ w ∈ e, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwu : w ≠ u := fun h ↦ hue (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hve (h ▸ hw)
          dsimp [z, x', σ]
          rw [Equiv.swap_apply_of_ne_of_ne hwu hwv]; ring
      have heq_x' : ∏ w ∈ e, x' w = ∏ w ∈ e, x w :=
        prod_congr rfl fun w hw ↦ by
          have hwu : w ≠ u := fun h ↦ hue (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hve (h ▸ hw)
          simp [x', σ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
      rw [heq_z, heq_x']; exact le_of_eq (by ring)
  have hlam_pos : 0 < H.pSpectralRadius p :=
    H.pSpectralRadius_pos_of_edges_nonempty hr (by linarith) hne
  have hS_pow_lt : (∑ w : V, z w ^ p) ^ ((r : ℝ) / p) < 1 := by
    have hrp_pos : (0 : ℝ) < (r : ℝ) / p := div_pos (Nat.cast_pos.mpr hr) (by linarith)
    exact Real.rpow_lt_one hS_pos.le hz_sum_lt hrp_pos
  have hupper := H.polyForm_le_pSpectralRadius_mul (p := p) (by linarith) hz_nn
  have hchain : H.pSpectralRadius p < H.pSpectralRadius p := calc
    H.pSpectralRadius p = H.polyForm x := heig.2.symm
    _ ≤ H.polyForm z := hpoly_ge
    _ ≤ H.pSpectralRadius p * (∑ w : V, z w ^ p) ^ ((r : ℝ) / p) := hupper
    _ < H.pSpectralRadius p * 1 := mul_lt_mul_of_pos_left hS_pow_lt hlam_pos
    _ = H.pSpectralRadius p := mul_one _
  exact lt_irrefl _ hchain

end EigenvectorsAndSymmetry

/-! ### 4. Nikiforov's Power-Monotonicity Inequality -/

section PowerMonotonicity

variable {r : ℕ} {V : Type*} [Fintype V]

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (t : ℝ) :
    (∏ i ∈ s, f i) ^ t = ∏ i ∈ s, f i ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Real.mul_rpow (hf a (mem_insert_self a s))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi))]

/-- **Nikiforov's power-monotonicity lemma**: for any `r`-uniform hypergraph `H` with
`m = #H.edges` edges and `0 < q ≤ p`,
`(λ^{(p)}(H) / (r * m)) ^ p ≤ (λ^{(q)}(H) / (r * m)) ^ q`. -/
theorem pSpectralRadius_div_rpow_antitone {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (H : UniformHypergraph r V) :
    (H.pSpectralRadius p / ((r : ℝ) * (#H.edges : ℝ))) ^ p ≤
      (H.pSpectralRadius q / ((r : ℝ) * (#H.edges : ℝ))) ^ q := by
  have hp : 0 < p := hq.trans_le hqp
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
  rcases H.edges.eq_empty_or_nonempty with hemp | hne
  · simp [hemp, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
  have hm_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrm_pos : (0 : ℝ) < (r : ℝ) * (#H.edges : ℝ) := mul_pos hr_pos hm_pos
  have hV : Nonempty V := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨v, _⟩ := card_pos.mp (by rw [H.edge_card e he]; exact hr)
    exact ⟨v⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := H.exists_isMaxOn_polyForm_lpSphereNonneg hp
  let t : ℝ := p / q
  have ht1 : 1 ≤ t := (one_le_div hq).mpr hqp
  let y : V → ℝ := fun v ↦ x v ^ t
  have hy_mem : y ∈ lpSphereNonneg q V := by
    refine ⟨fun v ↦ Real.rpow_nonneg (hx_mem.1 v) t, ?_⟩
    have hpow : ∀ v : V, y v ^ q = x v ^ p := fun v ↦ by
      rw [← Real.rpow_mul (hx_mem.1 v)]
      congr 1; simp [t, div_mul_cancel₀ _ hq.ne']
    simp_rw [hpow]; exact hx_mem.2
  have hpoly_y : H.polyForm y ≤ H.pSpectralRadius q :=
    H.polyForm_le_pSpectralRadius hq (lpSphereNonneg_subset_lpSphere q V hy_mem)
  have hjensen :
      (∑ e ∈ H.edges, (#H.edges : ℝ)⁻¹ * ∏ v ∈ e, x v) ^ t ≤
        ∑ e ∈ H.edges, (#H.edges : ℝ)⁻¹ * (∏ v ∈ e, x v) ^ t := by
    refine (convexOn_rpow ht1).map_sum_le
      (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) ?_ (fun e _ ↦ prod_nonneg fun v _ ↦ hx_mem.1 v)
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  have hLHS_eq : ∑ e ∈ H.edges, (#H.edges : ℝ)⁻¹ * ∏ v ∈ e, x v =
      H.pSpectralRadius p / ((r : ℝ) * (#H.edges : ℝ)) := by
    rw [← mul_sum, ← hx_eq, polyForm_def]
    field_simp [hr_pos.ne', hm_pos.ne']
  have hRHS_eq : ∑ e ∈ H.edges, (#H.edges : ℝ)⁻¹ * (∏ v ∈ e, x v) ^ t =
      H.polyForm y / ((r : ℝ) * (#H.edges : ℝ)) := by
    have hprod_t : ∀ e ∈ H.edges, (∏ v ∈ e, x v) ^ t = ∏ v ∈ e, y v := fun e _ ↦
      finset_prod_rpow_nonneg e (fun v _ ↦ hx_mem.1 v) t
    rw [sum_congr rfl fun e he ↦ by rw [hprod_t e he], ← mul_sum, polyForm_def]
    field_simp [hr_pos.ne', hm_pos.ne']
  rw [hLHS_eq, hRHS_eq] at hjensen
  have hpow_le : (H.pSpectralRadius p / ((r : ℝ) * (#H.edges : ℝ))) ^ t ≤
      H.pSpectralRadius q / ((r : ℝ) * (#H.edges : ℝ)) :=
    hjensen.trans (div_le_div_of_nonneg_right hpoly_y hrm_pos.le)
  have hlam_p_nn : 0 ≤ H.pSpectralRadius p / ((r : ℝ) * (#H.edges : ℝ)) :=
    div_nonneg (H.pSpectralRadius_nonneg hp) hrm_pos.le
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hlam_p_nn t) hpow_le hq.le
  rwa [← Real.rpow_mul hlam_p_nn, show t * q = p from div_mul_cancel₀ p hq.ne'] at hfinal

end PowerMonotonicity

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Every pair of vertices in the complete 3-graph `K_3^{(3)}` is equivalent. -/
theorem areEquivalent_complete_three (u v : Fin 3) :
    (complete 3 (Fin 3)).AreEquivalent u v := fun e he ↦ by
  rw [mem_edges_complete] at he ⊢; simpa using he

/-- The `1`-spectral radius of `K_3^{(3)}` equals `1 / 9`. -/
theorem pSpectralRadius_one_complete_three :
    (complete 3 (Fin 3)).pSpectralRadius 1 = 1 / 9 := by
  have he_single : (complete 3 (Fin 3)).edges = {Finset.univ} := by
    ext e; rw [mem_edges_complete, Finset.mem_singleton]
    exact ⟨fun h ↦ eq_univ_of_card e (by simpa using h), fun h ↦ by subst h; simp⟩
  have hpoly : ∀ x : Fin 3 → ℝ, (complete 3 (Fin 3)).polyForm x = 3 * (x 0 * x 1 * x 2) :=
    fun x ↦ by simp [polyForm_def, he_single, Fin.prod_univ_three]
  refine le_antisymm ?_ ?_
  · rw [pSpectralRadius_eq_sSup_lpSphereNonneg zero_lt_one]
    refine csSup_le
      (((nonempty_lpSphereNonneg_iff zero_lt_one (Fin 3)).mpr inferInstance).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hpoly]
    have hxsum : x 0 + x 1 + x 2 = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using hx.2
    have hamgm : 27 * (x 0 * x 1 * x 2) ≤ (x 0 + x 1 + x 2) ^ 3 := by
      have hid : 2 * ((x 0 + x 1 + x 2) ^ 3 - 27 * (x 0 * x 1 * x 2)) =
          (x 0 + x 1 + x 2) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) +
            6 * (x 0 * (x 1 - x 2) ^ 2 + x 1 * (x 2 - x 0) ^ 2 + x 2 * (x 0 - x 1) ^ 2) := by
        ring
      have hnn : 0 ≤ 2 * ((x 0 + x 1 + x 2) ^ 3 - 27 * (x 0 * x 1 * x 2)) := by
        rw [hid]
        have h0 := hx.1 0; have h1 := hx.1 1; have h2 := hx.1 2
        positivity
      linarith
    rw [hxsum, one_pow] at hamgm
    linarith
  · have hmem := uniformLpVec_mem_lpSphereNonneg one_ne_zero (Fin 3)
    have hle := (complete 3 (Fin 3)).polyForm_le_pSpectralRadius zero_lt_one
      (lpSphereNonneg_subset_lpSphere 1 (Fin 3) hmem)
    rw [hpoly] at hle
    norm_num [uniformLpVec_apply] at hle
    exact hle

/-- Positive and negative witnesses for `AreEquivalent` on `Fin 3` and `Fin 4`. -/
theorem exists_areEquivalent_and_not_areEquivalent :
    (∃ u v : Fin 3, (complete 3 (Fin 3)).AreEquivalent u v) ∧
      (∃ H : UniformHypergraph 3 (Fin 4), ∃ u v : Fin 4, ¬ H.AreEquivalent u v) := by
  refine ⟨⟨0, 1, areEquivalent_complete_three 0 1⟩, ?_⟩
  let H : UniformHypergraph 3 (Fin 4) := ⟨{{0, 1, 2}}, fun e he ↦ by
    rw [Finset.mem_singleton.mp he]; decide⟩
  refine ⟨H, 0, 3, fun h ↦ ?_⟩
  have hmem :
      ({0, 1, 2} : Finset (Fin 4)).map (Equiv.swap (0 : Fin 4) 3).toEmbedding ∈ H.edges :=
    h (Finset.mem_singleton_self _)
  have heq :
      ({0, 1, 2} : Finset (Fin 4)).map (Equiv.swap (0 : Fin 4) 3).toEmbedding = {0, 1, 2} :=
    Finset.mem_singleton.mp hmem
  have h3mem : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by
    rw [← heq, Finset.mem_map]
    exact ⟨0, by simp, by simp⟩
  simp at h3mem

end Witnesses

end TauCeti.UniformHypergraph
