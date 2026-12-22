/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Orientation Cones, Normalized Shallow ReLU Forms, and Outer Breakline Calculus

Foundational theory of orientation cones `\mathcal{O}_+ \subset \mathbb{R}^d \setminus \{0\}`,
normalized (effective) shallow ReLU ridge-network parameterizations, breakline hyperplanes, active
half-spaces, and Fréchet differentiability off breakline hyperplanes on finite-dimensional Euclidean
spaces `EuclideanSpace ℝ (Fin d)`:

1. **Orientation cones (`Cone`, `lexCone`)**: convex cones `\mathcal{O}_+` excluding `0` whose
   antipodal partition `\mathcal{O}_+ \sqcup (-\mathcal{O}_+) = \mathbb{R}^d \setminus \{0\}`
   assigns a canonical sign `Cone.orient : EuclideanSpace ℝ (Fin d) → ℝ` (`±1` off `0`, `0` at `0`),
   positive unit sphere `\mathcal{O}_+^1` (`Cone.unitSphere`) in which distinct elements are
   linearly independent (`Cone.linearIndependent_pair_of_mem_unitSphere`), normalized positive unit
   normal `Cone.posNormal`, and normalized offset `Cone.offsetOf`, together with the canonical
   lexicographic orientation cone `lexCone d` witnessing `Inhabited (Cone d)`.
2. **Normalized shallow ReLU forms (`OrientedReLUForm`, `IsNonDegenerateRidgeNet`)**: normalized
   five-tuples `(\mathfrak{n}, o, \Delta, \sigma, b_2)` of positive unit normals
   `\mathfrak{n}_j \in \mathcal{O}_+^1`, offsets `o_j \in \mathbb{R}`, nonzero kinks
   `\Delta_j \in \mathbb{R} \setminus \{0\}`, orientations `\sigma_j \in \{\pm 1\}`, and output
   bias `b_2 \in \mathbb{R}`, together with extraction `orientedReLUFormOf` from any non-degenerate
   ReLU ridge network (`IsNonDegenerateRidgeNet c w`) and exact realization identity
   `reluRidgeNet_eq_orientedReLUFormResponse`.
3. **Breakline hyperplanes, active domains, and outer Fréchet derivative**: breakline pairs
   `Breakline d = EuclideanSpace ℝ (Fin d) × ℝ`, breakline hyperplanes `breaklineHyperplane`,
   open active half-spaces `activeDomain` (`isOpen_activeDomain`), indicator-sum representation
   `effectiveResponse_eq_indicator_sum`, Fréchet differentiability off breaklines
   `hasFDerivAt_effectiveResponse_off_breaklines`, and non-differentiability on breakline
   hyperplanes (`not_differentiableAt_relu_breakline`).

## Main declarations

* `OrientationCone.Cone`, `OrientationCone.Cone.negSet`, `OrientationCone.Cone.mem_negSet_iff`,
  `OrientationCone.Cone.disjoint_posSet_negSet`, `OrientationCone.Cone.union_posSet_negSet`,
  `OrientationCone.Cone.unitSphere`, `OrientationCone.Cone.mem_unitSphere_iff`,
  `OrientationCone.Cone.ne_zero_of_mem_posSet`,
  `OrientationCone.Cone.mem_posSet_of_mem_unitSphere`,
  `OrientationCone.Cone.norm_eq_one_of_mem_unitSphere`,
  `OrientationCone.Cone.ne_zero_of_mem_unitSphere`,
  `OrientationCone.Cone.linearIndependent_pair_of_mem_unitSphere`, `OrientationCone.Cone.orient`,
  `OrientationCone.Cone.orient_of_mem_posSet`, `OrientationCone.Cone.orient_of_neg_mem_posSet`,
  `OrientationCone.Cone.orient_zero`, `OrientationCone.Cone.orient_eq_one_or_neg_one`,
  `OrientationCone.Cone.abs_orient_of_ne_zero`, `OrientationCone.Cone.orient_sq_of_ne_zero`,
  `OrientationCone.Cone.orient_smul_pos`, `OrientationCone.Cone.orient_smul_sign`,
  `OrientationCone.Cone.posNormal`, `OrientationCone.Cone.posNormal_def`,
  `OrientationCone.Cone.posNormal_mem_unitSphere`, `OrientationCone.Cone.smul_posNormal_eq`,
  `OrientationCone.Cone.offsetOf`, `OrientationCone.Cone.offsetOf_def`,
  `OrientationCone.lexCone`, `OrientationCone.instInhabitedCone`.
* `OrientationCone.IsNonDegenerateRidgeNet`, `OrientationCone.isNonDegenerateRidgeNet_iff`,
  `OrientationCone.OrientedReLUForm`, `OrientationCone.Breakline`,
  `OrientationCone.OrientedReLUForm.breakline`,
  `OrientationCone.OrientedReLUForm.breakline_apply`,
  `OrientationCone.orientedReLUFormOf`, `OrientationCone.orientedReLUFormOf_normals`,
  `OrientationCone.orientedReLUFormOf_offsets`, `OrientationCone.orientedReLUFormOf_kinks`,
  `OrientationCone.orientedReLUFormOf_orientations`,
  `OrientationCone.orientedReLUFormOf_outBias`, `OrientationCone.effectiveResponse`,
  `OrientationCone.effectiveResponse_def`, `OrientationCone.effectiveResponse_apply`,
  `OrientationCone.orientedReLUFormResponse`, `OrientationCone.orientedReLUFormResponse_def`,
  `OrientationCone.orientedReLUFormResponse_apply`, `OrientationCone.stdResponse`,
  `OrientationCone.stdResponse_def`, `OrientationCone.stdResponse_apply`,
  `OrientationCone.reluRidgeNet_eq_orientedReLUFormResponse`.
* `OrientationCone.breaklineHyperplane`, `OrientationCone.mem_breaklineHyperplane_iff`,
  `OrientationCone.activeDomain`, `OrientationCone.mem_activeDomain_iff`,
  `OrientationCone.isOpen_activeDomain`, `OrientationCone.effectiveResponse_eq_indicator_sum`,
  `OrientationCone.hasFDerivAt_effectiveResponse_off_breaklines`,
  `OrientationCone.not_differentiableAt_relu_breakline`.

## References

* S. Dereich, S. Kassing, *On minimal representations of shallow ReLU networks*,
  arXiv:2108.05643 (2021) (source licensed under CC BY 4.0).
-/

public section

open Function Module Set Topology
open scoped InnerProductSpace Topology

namespace OrientationCone

/-! ### 1. Orientation cones on `\mathbb{R}^d \setminus \{0\}` -/

/-- An orientation cone `\mathcal{O}_+ \subset \mathbb{R}^d \setminus \{0\}`: a convex cone
excluding `0` such that `\mathbb{R}^d \setminus \{0\}` is partitioned into `\mathcal{O}_+` and
`\mathcal{O}_- := -\mathcal{O}_+`. -/
structure Cone (d : ℕ) where
  /-- The set `\mathcal{O}_+` of positively oriented nonzero vectors. -/
  posSet : Set (EuclideanSpace ℝ (Fin d))
  /-- `0 \notin \mathcal{O}_+`. -/
  zero_not_mem : (0 : EuclideanSpace ℝ (Fin d)) ∉ posSet
  /-- `\mathcal{O}_+` is convex. -/
  convex : Convex ℝ posSet
  /-- `\mathcal{O}_+` is closed under positive scalar multiplication. -/
  smul_mem :
    ∀ {c : ℝ} {x : EuclideanSpace ℝ (Fin d)}, 0 < c → x ∈ posSet → c • x ∈ posSet
  /-- `\mathcal{O}_+` and `-\mathcal{O}_+` are disjoint. -/
  neg_not_mem : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ posSet → -x ∉ posSet
  /-- Every nonzero vector lies in `\mathcal{O}_+` or `-\mathcal{O}_+`. -/
  mem_or_neg_mem :
    ∀ {x : EuclideanSpace ℝ (Fin d)}, x ≠ 0 → x ∈ posSet ∨ -x ∈ posSet

namespace Cone

variable {d : ℕ} (O : Cone d)

/-- The negatively oriented cone `\mathcal{O}_- = -\mathcal{O}_+`. -/
def negSet : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | -x ∈ O.posSet}

@[simp]
theorem mem_negSet_iff {x : EuclideanSpace ℝ (Fin d)} : x ∈ O.negSet ↔ -x ∈ O.posSet :=
  by rfl

/-- `\mathcal{O}_+` and `\mathcal{O}_-` are disjoint. -/
theorem disjoint_posSet_negSet : Disjoint O.posSet O.negSet :=
  Set.disjoint_left.mpr fun _ hx hnx ↦ O.neg_not_mem hx hnx

/-- `\mathcal{O}_+ \cup \mathcal{O}_- = \mathbb{R}^d \setminus \{0\}`. -/
theorem union_posSet_negSet : O.posSet ∪ O.negSet = {0}ᶜ := by
  ext x
  simp only [mem_union, mem_negSet_iff, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hx ↦ O.mem_or_neg_mem hx⟩
  rintro (hx | hnx) rfl
  · exact O.zero_not_mem hx
  · rw [neg_zero] at hnx; exact O.zero_not_mem hnx

/-- Positively oriented unit sphere `\mathcal{O}_+^1 = \{x \in \mathcal{O}_+ : \|x\| = 1\}`. -/
def unitSphere : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ O.posSet | ‖x‖ = 1}

@[simp]
theorem mem_unitSphere_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ O.unitSphere ↔ x ∈ O.posSet ∧ ‖x‖ = 1 :=
  by rfl

/-- Every positively oriented vector is nonzero. -/
theorem ne_zero_of_mem_posSet {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ O.posSet) : x ≠ 0 :=
  fun h ↦ O.zero_not_mem (h ▸ hx)

/-- Every vector in `\mathcal{O}_+^1` lies in `\mathcal{O}_+`. -/
theorem mem_posSet_of_mem_unitSphere {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ O.unitSphere) :
    x ∈ O.posSet :=
  hx.1

/-- Every vector in `\mathcal{O}_+^1` has norm `1`. -/
theorem norm_eq_one_of_mem_unitSphere {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ O.unitSphere) :
    ‖x‖ = 1 :=
  hx.2

/-- Every vector in `\mathcal{O}_+^1` is nonzero. -/
theorem ne_zero_of_mem_unitSphere {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ O.unitSphere) :
    x ≠ 0 :=
  O.ne_zero_of_mem_posSet hx.1

/-- Two distinct unit vectors in `\mathcal{O}_+^1` are linearly independent over `ℝ`. -/
theorem linearIndependent_pair_of_mem_unitSphere {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ O.unitSphere) (hv : v ∈ O.unitSphere) (huv : u ≠ v) :
    LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, zero_add, smul_eq_zero] at hab
    exact ⟨rfl, hab.resolve_right (O.ne_zero_of_mem_unitSphere hv)⟩
  · exfalso
    have hbu : b • v = (-a) • u := by
      calc b • v = a • u + b • v - a • u := (add_sub_cancel_left _ _).symm
        _ = 0 - a • u := by rw [hab]
        _ = (-a) • u := by rw [zero_sub, neg_smul]
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_smul] at hbu
      rcases smul_eq_zero.mp hbu.symm with hna | hu0
      · exact ha (neg_eq_zero.mp hna)
      · exact O.ne_zero_of_mem_unitSphere hu hu0
    have hv_eq : v = (-a / b) • u := by
      calc v = b⁻¹ • (b • v) := (inv_smul_smul₀ hb v).symm
        _ = b⁻¹ • ((-a) • u) := by rw [hbu]
        _ = (-a / b) • u := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    have hnorm : |-a / b| = 1 := by
      have h1 := congrArg norm hv_eq
      rw [hv.2, norm_smul, Real.norm_eq_abs, hu.2, mul_one] at h1
      exact h1.symm
    rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with hc | hc
    · rw [hc, one_smul] at hv_eq; exact huv hv_eq.symm
    · rw [hc, neg_one_smul] at hv_eq
      exact O.neg_not_mem hu.1 (hv_eq ▸ hv.1)

/-- The orientation map `\mathrm{orient} : \mathbb{R}^d \to \{-1, 0, 1\}`, taking `1` on
`\mathcal{O}_+`, `-1` on `\mathcal{O}_-`, and `0` at `0`. -/
noncomputable def orient (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if x ∈ O.posSet then 1 else if -x ∈ O.posSet then -1 else 0

/-- `\mathrm{orient}(x) = 1` for `x \in \mathcal{O}_+`. -/
theorem orient_of_mem_posSet {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ O.posSet) :
    O.orient x = 1 := by
  simp [orient, hx]

/-- `\mathrm{orient}(x) = -1` for `x \in \mathcal{O}_-`. -/
theorem orient_of_neg_mem_posSet {x : EuclideanSpace ℝ (Fin d)} (hx : -x ∈ O.posSet) :
    O.orient x = -1 := by
  have hnot : x ∉ O.posSet := fun h ↦ O.neg_not_mem h hx
  simp [orient, hnot, hx]

@[simp]
theorem orient_zero : O.orient 0 = 0 := by
  simp [orient, O.zero_not_mem]

/-- For every nonzero vector `x`, `\mathrm{orient}(x) \in \{1, -1\}`. -/
theorem orient_eq_one_or_neg_one {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    O.orient x = 1 ∨ O.orient x = -1 := by
  rcases O.mem_or_neg_mem hx with h | h
  · exact Or.inl (O.orient_of_mem_posSet h)
  · exact Or.inr (O.orient_of_neg_mem_posSet h)

/-- `|\mathrm{orient}(x)| = 1` for `x \neq 0`. -/
theorem abs_orient_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    |O.orient x| = 1 := by
  rcases O.orient_eq_one_or_neg_one hx with h | h <;> simp [h]

/-- `\mathrm{orient}(x)^2 = 1` for `x \neq 0`. -/
theorem orient_sq_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    O.orient x * O.orient x = 1 := by
  rcases O.orient_eq_one_or_neg_one hx with h | h <;> simp [h]

/-- Positive homogeneity of order `0` of `\mathrm{orient}`. -/
theorem orient_smul_pos {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hc : 0 < c) :
    O.orient (c • x) = O.orient x := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases O.mem_or_neg_mem hx with hp | hn
    · rw [O.orient_of_mem_posSet hp, O.orient_of_mem_posSet (O.smul_mem hc hp)]
    · have hcn : -(c • x) ∈ O.posSet := by rw [← smul_neg]; exact O.smul_mem hc hn
      rw [O.orient_of_neg_mem_posSet hn, O.orient_of_neg_mem_posSet hcn]

/-- Orientation of `(\sigma c) \mathfrak{n}` for `\sigma \in \{\pm 1\}`, `c > 0`, and
`\mathfrak{n} \in \mathcal{O}_+`. -/
theorem orient_smul_sign {σ c : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) (hn : n ∈ O.posSet) :
    O.orient ((σ * c) • n) = σ := by
  rcases hσ with rfl | rfl
  · rw [one_mul, O.orient_smul_pos hc, O.orient_of_mem_posSet hn]
  · have hneg : -((-1 * c) • n) ∈ O.posSet := by
      have hEq : -((-1 * c) • n) = c • n := by
        rw [neg_one_mul, neg_smul, neg_neg]
      rw [hEq]
      exact O.smul_mem hc hn
    exact O.orient_of_neg_mem_posSet hneg

/-- Positive unit normal `\frac{\mathrm{orient}(w)}{\|w\|} w \in \mathcal{O}_+^1` of a nonzero
vector `w`. -/
noncomputable def posNormal (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (O.orient w / ‖w‖) • w

theorem posNormal_def (w : EuclideanSpace ℝ (Fin d)) :
    O.posNormal w = (O.orient w / ‖w‖) • w :=
  by rfl

/-- For `w \neq 0`, `O.posNormal w` lies in `\mathcal{O}_+^1`. -/
theorem posNormal_mem_unitSphere {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    O.posNormal w ∈ O.unitSphere := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨?_, ?_⟩
  · rcases O.mem_or_neg_mem hw with hp | hn
    · rw [posNormal_def, O.orient_of_mem_posSet hp, one_div]
      exact O.smul_mem (inv_pos.mpr hnorm_pos) hp
    · rw [posNormal_def, O.orient_of_neg_mem_posSet hn]
      have hEq : (-1 / ‖w‖) • w = ‖w‖⁻¹ • (-w) := by
        rw [neg_div, one_div, neg_smul, smul_neg]
      rw [hEq]
      exact O.smul_mem (inv_pos.mpr hnorm_pos) hn
  · rw [posNormal_def, norm_smul, Real.norm_eq_abs, abs_div, O.abs_orient_of_ne_zero hw,
      abs_of_pos hnorm_pos, one_div_mul_cancel hnorm_pos.ne']

/-- Reconstructing `w` from its orientation, norm, and positive unit normal. -/
theorem smul_posNormal_eq {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    (O.orient w * ‖w‖) • O.posNormal w = w := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [posNormal_def, smul_smul]
  have hscalar : O.orient w * ‖w‖ * (O.orient w / ‖w‖) = 1 := by
    calc O.orient w * ‖w‖ * (O.orient w / ‖w‖)
        = (O.orient w * O.orient w) * (‖w‖ / ‖w‖) := by ring
      _ = 1 * 1 := by rw [O.orient_sq_of_ne_zero hw, div_self hnorm]
      _ = 1 := one_mul 1
  rw [hscalar, one_smul]

/-- Normalized offset `-\frac{\mathrm{orient}(w)}{\|w\|} b \in \mathbb{R}` associated with weight
`w` and bias `b`. -/
noncomputable def offsetOf (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  -(O.orient w / ‖w‖) * b

theorem offsetOf_def (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    O.offsetOf w b = -(O.orient w / ‖w‖) * b :=
  by rfl

end Cone

/-- Canonical lexicographic orientation cone on `\mathbb{R}^d`: a nonzero vector `x` is
positively oriented iff there is an index `i : Fin d` with `0 < x i` and `x k = 0` for all
`k < i`. This canonically witnesses `Inhabited (Cone d)` for every `d : ℕ`. -/
def lexCone (d : ℕ) : Cone d where
  posSet := {x | ∃ i : Fin d, 0 < x.ofLp i ∧ ∀ k : Fin d, k < i → x.ofLp k = 0}
  zero_not_mem := by
    rintro ⟨i, hi, -⟩
    exact lt_irrefl (0 : ℝ) hi
  convex := by
    intro x ⟨ix, hxp, hx0⟩ y ⟨iy, hyp, hy0⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_smul, one_smul, zero_add]; exact ⟨iy, hyp, hy0⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp only [one_smul, zero_smul, add_zero]; exact ⟨ix, hxp, hx0⟩
    refine ⟨min ix iy, ?_, fun k hk ↦ ?_⟩
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy ix iy with hlt | heq | hgt
      · rw [min_eq_left hlt.le, hy0 ix hlt, mul_zero, add_zero]
        exact mul_pos ha_pos hxp
      · rw [heq, min_self]
        have hxp' : 0 < x.ofLp iy := by rwa [← heq]
        exact add_pos (mul_pos ha_pos hxp') (mul_pos hb_pos hyp)
      · rw [min_eq_right hgt.le, hx0 iy hgt, mul_zero, zero_add]
        exact mul_pos hb_pos hyp
    · rw [lt_min_iff] at hk
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hx0 k hk.1, hy0 k hk.2, mul_zero, add_zero]
  smul_mem := by
    rintro c x hc ⟨i, hxp, hx0⟩
    refine ⟨i, ?_, fun k hk ↦ ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hc hxp
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hx0 k hk, mul_zero]
  neg_not_mem := by
    rintro x ⟨ix, hxp, hx0⟩ ⟨iy, hnyp, hny0⟩
    rcases lt_trichotomy ix iy with hlt | rfl | hgt
    · have h0 := hny0 ix hlt
      simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_eq_zero] at h0
      linarith
    · simp only [WithLp.ofLp_neg, Pi.neg_apply] at hnyp
      linarith
    · have h0 := hx0 iy hgt
      simp only [WithLp.ofLp_neg, Pi.neg_apply, h0, neg_zero] at hnyp
      exact lt_irrefl (0 : ℝ) hnyp
  mem_or_neg_mem := by
    classical
    intro x hx
    let S : Finset (Fin d) := Finset.univ.filter fun i ↦ x.ofLp i ≠ 0
    have hSne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply hx
      ext i
      by_contra hi
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hEmp] at hmem
      exact Finset.notMem_empty i hmem
    let m : Fin d := S.min' hSne
    have hm_ne : x.ofLp m ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hm_min : ∀ k : Fin d, k < m → x.ofLp k = 0 := by
      intro k hk
      by_contra hk_ne
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩
      exact not_le_of_gt hk (Finset.min'_le S k hkS)
    rcases lt_or_gt_of_ne hm_ne with hneg | hpos
    · right
      refine ⟨m, ?_, fun k hk ↦ ?_⟩
      · simp only [WithLp.ofLp_neg, Pi.neg_apply]; linarith
      · simp only [WithLp.ofLp_neg, Pi.neg_apply, hm_min k hk, neg_zero]
    · exact Or.inl ⟨m, hpos, hm_min⟩

/-- Canonical `Inhabited` instance for `OrientationCone.Cone d`, witnessed by `lexCone d`. -/
instance instInhabitedCone (d : ℕ) : Inhabited (Cone d) :=
  ⟨lexCone d⟩

/-! ### 2. Non-degenerate ReLU ridge networks and normalized ReLU forms -/

/-- A shallow ReLU ridge network with output weights `c : Fin N → ℝ` and incoming normals
`w : Fin N → EuclideanSpace ℝ (Fin d)` is non-degenerate if `c j • w j ≠ 0` for every neuron
`j : Fin N`. -/
def IsNonDegenerateRidgeNet {d N : ℕ}
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin N, c j • w j ≠ 0

theorem isNonDegenerateRidgeNet_iff {d N : ℕ}
    {c : Fin N → ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateRidgeNet c w ↔ ∀ j : Fin N, c j ≠ 0 ∧ w j ≠ 0 := by
  simp only [IsNonDegenerateRidgeNet, ne_eq, smul_eq_zero, not_or]

/-- Normalized (effective) representation `(\mathfrak{n}, o, \Delta, \sigma, b_2)` of a `N`-neuron
shallow ReLU ridge network relative to an orientation cone `O : Cone d`, consisting of positive
unit normals `\mathfrak{n}_j \in \mathcal{O}_+^1`, offsets `o_j \in \mathbb{R}`, nonzero kinks
`\Delta_j \in \mathbb{R} \setminus \{0\}`, orientations `\sigma_j \in \{\pm 1\}`, and scalar
output bias `b_2 \in \mathbb{R}`. -/
@[ext]
structure OrientedReLUForm {d : ℕ} (O : Cone d) (N : ℕ) where
  /-- Positive unit normals `\mathfrak{n}_1, \dots, \mathfrak{n}_N \in \mathcal{O}_+^1`. -/
  normals : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Membership `\mathfrak{n}_j \in \mathcal{O}_+^1`. -/
  normals_mem : ∀ j : Fin N, normals j ∈ O.unitSphere
  /-- Neuron offsets `o_1, \dots, o_N \in \mathbb{R}`. -/
  offsets : Fin N → ℝ
  /-- Neuron kinks `\Delta_1, \dots, \Delta_N \in \mathbb{R} \setminus \{0\}`. -/
  kinks : Fin N → ℝ
  /-- Non-vanishing of kinks `\Delta_j \neq 0`. -/
  kinks_ne_zero : ∀ j : Fin N, kinks j ≠ 0
  /-- Neuron orientations `\sigma_1, \dots, \sigma_N \in \{\pm 1\}`. -/
  orientations : Fin N → ℝ
  /-- Each `\sigma_j` lies in `\{1, -1\}`. -/
  orientations_mem : ∀ j : Fin N, orientations j = 1 ∨ orientations j = -1
  /-- Scalar output bias `b_2 \in \mathbb{R}`. -/
  outBias : ℝ

/-- Breakline pair `(\mathfrak{n}, o)` of a neuron, represented in
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
abbrev Breakline (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) × ℝ

/-- Breakline `(\mathfrak{n}_j, o_j)` of the `j`-th neuron of a normalized ReLU form `E`. -/
def OrientedReLUForm.breakline {d N : ℕ} {O : Cone d}
    (E : OrientedReLUForm O N) (j : Fin N) : Breakline d :=
  (E.normals j, E.offsets j)

@[simp]
theorem OrientedReLUForm.breakline_apply {d N : ℕ} {O : Cone d}
    (E : OrientedReLUForm O N) (j : Fin N) :
    E.breakline j = (E.normals j, E.offsets j) :=
  by rfl

/-- Normalized ReLU form `(\mathfrak{n}, o, \Delta, \sigma, b_2)` extracted from a non-degenerate
shallow ReLU ridge network with output weights `c`, incoming weights `w`, thresholds `b`, and
output bias `bias`. -/
noncomputable def orientedReLUFormOf {d N : ℕ} (O : Cone d)
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    (hnd : IsNonDegenerateRidgeNet c w) : OrientedReLUForm O N where
  normals j := O.posNormal (w j)
  normals_mem j := O.posNormal_mem_unitSphere (isNonDegenerateRidgeNet_iff.mp hnd j).2
  offsets j := O.offsetOf (w j) (b j)
  kinks j := ‖w j‖ * c j
  kinks_ne_zero j :=
    mul_ne_zero (norm_ne_zero_iff.mpr (isNonDegenerateRidgeNet_iff.mp hnd j).2)
      (isNonDegenerateRidgeNet_iff.mp hnd j).1
  orientations j := O.orient (w j)
  orientations_mem j := O.orient_eq_one_or_neg_one (isNonDegenerateRidgeNet_iff.mp hnd j).2
  outBias := bias

@[simp]
theorem orientedReLUFormOf_normals {d N : ℕ} (O : Cone d)
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    (hnd : IsNonDegenerateRidgeNet c w) (j : Fin N) :
    (orientedReLUFormOf O c w b bias hnd).normals j = O.posNormal (w j) :=
  by rfl

@[simp]
theorem orientedReLUFormOf_offsets {d N : ℕ} (O : Cone d)
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    (hnd : IsNonDegenerateRidgeNet c w) (j : Fin N) :
    (orientedReLUFormOf O c w b bias hnd).offsets j = O.offsetOf (w j) (b j) :=
  by rfl

@[simp]
theorem orientedReLUFormOf_kinks {d N : ℕ} (O : Cone d)
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    (hnd : IsNonDegenerateRidgeNet c w) (j : Fin N) :
    (orientedReLUFormOf O c w b bias hnd).kinks j = ‖w j‖ * c j :=
  by rfl

@[simp]
theorem orientedReLUFormOf_orientations {d N : ℕ} (O : Cone d)
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    (hnd : IsNonDegenerateRidgeNet c w) (j : Fin N) :
    (orientedReLUFormOf O c w b bias hnd).orientations j = O.orient (w j) :=
  by rfl

@[simp]
theorem orientedReLUFormOf_outBias {d N : ℕ} (O : Cone d)
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    (hnd : IsNonDegenerateRidgeNet c w) :
    (orientedReLUFormOf O c w b bias hnd).outBias = bias :=
  by rfl

/-- Normalized response function
`\mathfrak{N}^{\mathfrak{n}, o, \Delta, \sigma, b_2}(x) =
b_2 + \sum_{j=1}^{N} \Delta_j (\sigma_j (\mathfrak{n}_j \cdot x - o_j))_+`. -/
noncomputable def effectiveResponse {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ σ : Fin N → ℝ) (b₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  b₂ + ∑ j : Fin N, Δ j * Real.relu (σ j * (⟪nVec j, x⟫_ℝ - o j))

theorem effectiveResponse_def {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ σ : Fin N → ℝ) (b₂ : ℝ) :
    effectiveResponse nVec o Δ σ b₂ =
      fun x ↦ b₂ + ∑ j : Fin N, Δ j * Real.relu (σ j * (⟪nVec j, x⟫_ℝ - o j)) :=
  by rfl

@[simp]
theorem effectiveResponse_apply {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ σ : Fin N → ℝ) (b₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    effectiveResponse nVec o Δ σ b₂ x =
      b₂ + ∑ j : Fin N, Δ j * Real.relu (σ j * (⟪nVec j, x⟫_ℝ - o j)) :=
  by rfl

/-- Realization function of a normalized ReLU form `E : OrientedReLUForm O N`. -/
noncomputable def orientedReLUFormResponse {d N : ℕ} {O : Cone d}
    (E : OrientedReLUForm O N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  effectiveResponse E.normals E.offsets E.kinks E.orientations E.outBias x

theorem orientedReLUFormResponse_def {d N : ℕ} {O : Cone d} (E : OrientedReLUForm O N) :
    orientedReLUFormResponse E =
      effectiveResponse E.normals E.offsets E.kinks E.orientations E.outBias :=
  by rfl

@[simp]
theorem orientedReLUFormResponse_apply {d N : ℕ} {O : Cone d}
    (E : OrientedReLUForm O N) (x : EuclideanSpace ℝ (Fin d)) :
    orientedReLUFormResponse E x =
      effectiveResponse E.normals E.offsets E.kinks E.orientations E.outBias x :=
  by rfl

/-- Positively oriented zero-bias shorthand
`\mathfrak{N}^{\mathfrak{n}, o, \Delta}(x) =
\sum_{j=1}^{N} \Delta_j (\mathfrak{n}_j \cdot x - o_j)_+`. -/
noncomputable def stdResponse {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  effectiveResponse nVec o Δ (fun _ ↦ 1) 0 x

theorem stdResponse_def {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ : Fin N → ℝ) :
    stdResponse nVec o Δ = effectiveResponse nVec o Δ (fun _ ↦ 1) 0 :=
  by rfl

@[simp]
theorem stdResponse_apply {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stdResponse nVec o Δ x = ∑ j : Fin N, Δ j * Real.relu (⟪nVec j, x⟫_ℝ - o j) := by
  simp [stdResponse]

/-- Every non-degenerate shallow ReLU ridge network coincides pointwise with the response of its
extracted normalized ReLU form `orientedReLUFormOf O c w b bias hnd`. -/
theorem reluRidgeNet_eq_orientedReLUFormResponse {d N : ℕ} (O : Cone d)
    (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ)
    (hnd : IsNonDegenerateRidgeNet c w) (x : EuclideanSpace ℝ (Fin d)) :
    Real.reluRidgeNet c w b bias x =
      orientedReLUFormResponse (orientedReLUFormOf O c w b bias hnd) x := by
  rw [Real.reluRidgeNet_def, orientedReLUFormResponse_apply, effectiveResponse_apply]
  simp only [orientedReLUFormOf_outBias, orientedReLUFormOf_kinks,
    orientedReLUFormOf_orientations, orientedReLUFormOf_normals, orientedReLUFormOf_offsets]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : w j ≠ 0 := (isNonDegenerateRidgeNet_iff.mp hnd j).2
  have hnorm_pos : 0 < ‖w j‖ := norm_pos_iff.mpr hw
  have harg :
      ⟪w j, x⟫_ℝ + b j =
        ‖w j‖ * (O.orient (w j) * (⟪O.posNormal (w j), x⟫_ℝ - O.offsetOf (w j) (b j))) := by
    rw [Cone.posNormal_def, Cone.offsetOf_def, real_inner_smul_left]
    have hsq := O.orient_sq_of_ne_zero hw
    have hne : ‖w j‖ ≠ 0 := hnorm_pos.ne'
    calc ⟪w j, x⟫_ℝ + b j
        = 1 * ⟪w j, x⟫_ℝ + 1 * b j := by ring
      _ = (O.orient (w j) * O.orient (w j)) * ⟪w j, x⟫_ℝ +
            (O.orient (w j) * O.orient (w j)) * b j := by rw [hsq]
      _ = ‖w j‖ * (O.orient (w j) *
            (O.orient (w j) / ‖w j‖ * ⟪w j, x⟫_ℝ -
              -(O.orient (w j) / ‖w j‖) * b j)) := by
          field_simp [hne]; ring
  rw [harg, Real.relu_smul_of_nonneg hnorm_pos.le]
  ring

/-! ### 3. Breakline hyperplanes, active domains, and outer Fréchet derivative -/

/-- The breakline hyperplane `P_j = \{x \in \mathbb{R}^d : \mathfrak{n}_j \cdot x = o_j\}`
associated with a breakline pair `S = (\mathfrak{n}, o)`. -/
def breaklineHyperplane {d : ℕ} (S : Breakline d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪S.1, x⟫_ℝ = S.2}

@[simp]
theorem mem_breaklineHyperplane_iff {d : ℕ} {S : Breakline d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ breaklineHyperplane S ↔ ⟪S.1, x⟫_ℝ = S.2 :=
  by rfl

/-- Active domain `A_j = \{x \in \mathbb{R}^d : \sigma_j (\mathfrak{n}_j \cdot x - o_j) > 0\}` of
a neuron with normal `nVec`, offset `o`, and orientation `σ`. -/
def activeDomain {d : ℕ} (nVec : EuclideanSpace ℝ (Fin d)) (o σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < σ * (⟪nVec, x⟫_ℝ - o)}

@[simp]
theorem mem_activeDomain_iff {d : ℕ} {nVec : EuclideanSpace ℝ (Fin d)} {o σ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ activeDomain nVec o σ ↔ 0 < σ * (⟪nVec, x⟫_ℝ - o) :=
  by rfl

/-- Every neuron active domain `A_j` is open in `\mathbb{R}^d`. -/
theorem isOpen_activeDomain {d : ℕ} (nVec : EuclideanSpace ℝ (Fin d)) (o σ : ℝ) :
    IsOpen (activeDomain nVec o σ) :=
  isOpen_Ioi.preimage (continuous_const.mul (((innerSL ℝ nVec).continuous).sub continuous_const))

/-- Indicator-sum formula for `\mathfrak{N}^{\mathfrak{n}, o, \Delta, \sigma, b_2}`. -/
theorem effectiveResponse_eq_indicator_sum {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ σ : Fin N → ℝ) (b₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    effectiveResponse nVec o Δ σ b₂ x =
      b₂ + ∑ j : Fin N,
        (activeDomain (nVec j) (o j) (σ j)).indicator
          (fun y ↦ σ j * Δ j * (⟪nVec j, y⟫_ℝ - o j)) x := by
  rw [effectiveResponse_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ activeDomain (nVec j) (o j) (σ j)
  · rw [Set.indicator_of_mem hx]
    rw [mem_activeDomain_iff] at hx
    rw [Real.relu_of_nonneg hx.le]
    ring
  · rw [Set.indicator_of_notMem hx]
    rw [mem_activeDomain_iff, not_lt] at hx
    rw [Real.relu_of_nonpos hx, mul_zero]

/-- Outside the union of breaklines `\bigcup_j P_j`, the normalized ReLU response
`\mathfrak{N}^{\mathfrak{n}, o, \Delta, \sigma, b_2}` is Fréchet differentiable at `x` with
differential `\sum_j \mathbf{1}_{A_j}(x) \sigma_j \Delta_j \langle \mathfrak{n}_j,
  \cdot \rangle`. -/
theorem hasFDerivAt_effectiveResponse_off_breaklines {d N : ℕ}
    (nVec : Fin N → EuclideanSpace ℝ (Fin d)) (o Δ σ : Fin N → ℝ)
    (hσ : ∀ j : Fin N, σ j = 1 ∨ σ j = -1) (b₂ : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin N, x ∉ breaklineHyperplane (nVec j, o j)) :
    HasFDerivAt (effectiveResponse nVec o Δ σ b₂)
      (∑ j : Fin N,
        (activeDomain (nVec j) (o j) (σ j)).indicator
          (fun _ ↦ (σ j * Δ j) • innerSL ℝ (nVec j)) x) x := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ j : Fin N,
      if x ∈ activeDomain (nVec j) (o j) (σ j)
      then activeDomain (nVec j) (o j) (σ j)
      else activeDomain (nVec j) (o j) (-σ j)
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun j ↦ ?_
    split_ifs <;> exact isOpen_activeDomain _ _ _
  have hxU : x ∈ U := by
    simp only [U, mem_iInter]
    intro j
    split_ifs with hact
    · exact hact
    · rw [mem_activeDomain_iff] at hact ⊢
      have hne : ⟪nVec j, x⟫_ℝ - o j ≠ 0 := sub_ne_zero.mpr (hx j)
      have hσne : σ j ≠ 0 := by rcases hσ j with h | h <;> simp [h]
      have hmul_ne : σ j * (⟪nVec j, x⟫_ℝ - o j) ≠ 0 := mul_ne_zero hσne hne
      have hlt : σ j * (⟪nVec j, x⟫_ℝ - o j) < 0 := lt_of_le_of_ne (not_lt.mp hact) hmul_ne
      linarith
  let linFun : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    b₂ + ∑ j : Fin N,
      if x ∈ activeDomain (nVec j) (o j) (σ j)
      then Δ j * (σ j * (⟪nVec j, y⟫_ℝ - o j))
      else 0
  have hEqOn : Set.EqOn linFun (effectiveResponse nVec o Δ σ b₂) U := by
    intro y hy
    simp only [linFun, effectiveResponse_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hyj := mem_iInter.mp hy j
    split_ifs at hyj ⊢ with hact
    · rw [mem_activeDomain_iff] at hyj
      rw [Real.relu_of_nonneg hyj.le]
    · rw [mem_activeDomain_iff] at hyj
      have hnonpos : σ j * (⟪nVec j, y⟫_ℝ - o j) ≤ 0 := by linarith
      rw [Real.relu_of_nonpos hnonpos, mul_zero]
  have hlin_fderiv : HasFDerivAt linFun
      (∑ j : Fin N,
        (activeDomain (nVec j) (o j) (σ j)).indicator
          (fun _ ↦ (σ j * Δ j) • innerSL ℝ (nVec j)) x) x := by
    have hterm : ∀ j : Fin N,
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            if x ∈ activeDomain (nVec j) (o j) (σ j)
            then Δ j * (σ j * (⟪nVec j, y⟫_ℝ - o j)) else 0)
          ((activeDomain (nVec j) (o j) (σ j)).indicator
            (fun _ ↦ (σ j * Δ j) • innerSL ℝ (nVec j)) x) x := fun j ↦ by
      by_cases hact : x ∈ activeDomain (nVec j) (o j) (σ j)
      · simp only [hact, ↓reduceIte, Set.indicator_of_mem]
        have h1 : HasFDerivAt (fun y ↦ ⟪nVec j, y⟫_ℝ - o j) (innerSL ℝ (nVec j)) x :=
          (innerSL ℝ (nVec j)).hasFDerivAt.sub_const (o j)
        have h2 : HasFDerivAt (fun y ↦ Δ j * (σ j * (⟪nVec j, y⟫_ℝ - o j)))
            ((Δ j * σ j) • innerSL ℝ (nVec j)) x := by
          have hEq : (fun y ↦ Δ j * (σ j * (⟪nVec j, y⟫_ℝ - o j))) =
              fun y ↦ (Δ j * σ j) * (⟪nVec j, y⟫_ℝ - o j) := funext fun _ ↦ by ring
          rw [hEq]
          exact h1.const_mul (Δ j * σ j)
        rwa [mul_comm (Δ j) (σ j)] at h2
      · simp only [hact, ↓reduceIte, not_false_eq_true, Set.indicator_of_notMem]
        exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
    have hsum : HasFDerivAt
        (fun y ↦ ∑ j : Fin N,
          if x ∈ activeDomain (nVec j) (o j) (σ j)
          then Δ j * (σ j * (⟪nVec j, y⟫_ℝ - o j)) else 0)
        (∑ j : Fin N,
          (activeDomain (nVec j) (o j) (σ j)).indicator
            (fun _ ↦ (σ j * Δ j) • innerSL ℝ (nVec j)) x) x :=
      HasFDerivAt.fun_sum fun j _ ↦ hterm j
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ b₂)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := hasFDerivAt_const (𝕜 := ℝ) b₂ x
    have hadd := hconst.add hsum
    rw [zero_add] at hadd
    exact hadd
  exact hlin_fderiv.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨U, hU_open.mem_nhds hxU, fun y hy ↦ (hEqOn hy).symm⟩)

/-! ### 4. Sharpness of the off-breakline differentiability locus -/

/-- Sharpness of the off-breakline differentiability locus: a single-neuron standard ReLU
response `\Delta (\mathfrak{n} \cdot x - o)_+` with `\Delta \neq 0` and `\|\mathfrak{n}\| = 1`
is not Fréchet differentiable at any point `x` lying on its breakline hyperplane
`P = \{x : \mathfrak{n} \cdot x = o\}`. -/
theorem not_differentiableAt_relu_breakline {d : ℕ}
    {nVec : EuclideanSpace ℝ (Fin d)} (hn : ‖nVec‖ = 1) {o Δ : ℝ} (hΔ : Δ ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ breaklineHyperplane (nVec, o)) :
    ¬ DifferentiableAt ℝ
      (stdResponse (fun _ : Fin 1 ↦ nVec) (fun _ ↦ o) (fun _ ↦ Δ)) x := by
  intro hdiff
  rw [mem_breaklineHyperplane_iff] at hx
  have hinner_nn : ⟪nVec, nVec⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hpath : Differentiable ℝ (fun t : ℝ ↦ x + t • nVec) :=
    (differentiable_id.smul_const nVec).const_add x
  have hcomp : DifferentiableAt ℝ
      (fun t : ℝ ↦
        stdResponse (fun _ : Fin 1 ↦ nVec) (fun _ ↦ o) (fun _ ↦ Δ) (x + t • nVec)) 0 := by
    have hdiff0 : DifferentiableAt ℝ
        (stdResponse (fun _ : Fin 1 ↦ nVec) (fun _ ↦ o) (fun _ ↦ Δ)) (x + (0 : ℝ) • nVec) := by
      simpa using hdiff
    exact hdiff0.comp 0 (hpath 0)
  have hEq :
      (fun t : ℝ ↦
        stdResponse (fun _ : Fin 1 ↦ nVec) (fun _ ↦ o) (fun _ ↦ Δ) (x + t • nVec)) =
      fun t : ℝ ↦ Δ * Real.relu t := by
    ext t
    simp only [stdResponse_apply, Fin.sum_univ_one, inner_add_right, real_inner_smul_right,
      hinner_nn, mul_one, hx, add_sub_cancel_left]
  rw [hEq] at hcomp
  have hrelu : DifferentiableAt ℝ Real.relu (0 : ℝ) := by
    have hmul := hcomp.const_mul Δ⁻¹
    have hEq2 : (fun t : ℝ ↦ Δ⁻¹ * (Δ * Real.relu t)) = Real.relu := by
      ext t
      rw [← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
    rwa [hEq2] at hmul
  have hpos : HasDerivWithinAt Real.relu 1 (Set.Ici 0) 0 := by
    have hid : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Set.Ici 0) 0 :=
      (hasDerivAt_id 0).hasDerivWithinAt
    refine hid.congr_of_eventuallyEq ?_ (by simp)
    rw [eventuallyEq_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun t ht ↦ Real.relu_of_nonneg ht
  have hneg : HasDerivWithinAt Real.relu 0 (Set.Iic 0) 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const 0 0).hasDerivWithinAt
    refine h0.congr_of_eventuallyEq ?_ (by simp)
    rw [eventuallyEq_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun t ht ↦ Real.relu_of_nonpos ht
  have hderiv := hrelu.hasDerivAt
  have h1 : Filter.Tendsto (slope Real.relu 0) (𝓝[Set.Ioi 0] 0) (𝓝 (1 : ℝ)) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hpos
    simpa [Set.Ici_sdiff_left] using ht
  have h1' :
      Filter.Tendsto (slope Real.relu 0) (𝓝[Set.Ioi 0] 0) (𝓝 (deriv Real.relu 0)) := by
    have ht :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hderiv.hasDerivWithinAt (s := Set.Ici 0))
    simpa [Set.Ici_sdiff_left] using ht
  have h0 : Filter.Tendsto (slope Real.relu 0) (𝓝[Set.Iio 0] 0) (𝓝 (0 : ℝ)) := by
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp hneg
    simpa [Set.Iic_sdiff_right] using ht
  have h0' :
      Filter.Tendsto (slope Real.relu 0) (𝓝[Set.Iio 0] 0) (𝓝 (deriv Real.relu 0)) := by
    have ht :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hderiv.hasDerivWithinAt (s := Set.Iic 0))
    simpa [Set.Iic_sdiff_right] using ht
  have e1 : (1 : ℝ) = deriv Real.relu 0 := tendsto_nhds_unique h1 h1'
  have e0 : (0 : ℝ) = deriv Real.relu 0 := tendsto_nhds_unique h0 h0'
  linarith [e1.trans e0.symm]

end OrientationCone
