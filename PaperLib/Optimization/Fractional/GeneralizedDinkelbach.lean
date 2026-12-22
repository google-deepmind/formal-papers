/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Generalized Fractional Programming and Parametric Dinkelbach Methods

Generalized fractional programming and the parametric iterative method of Jagannathan (1966),
Dinkelbach (1967), and Crouzeix, Ferland, and Schaible (1983, 1985) for maximizing
`x ↦ min_{i ∈ I} f i x / g i x` over `s : Set α`, covering the fractional objective, residual,
and value envelope (`genFracObj`, `dinkelbachResidual`, `dinkelbachVal`), positive-denominator
threshold equivalences and Weierstrass compact attainment, two-sided difference-quotient bounds,
`StrictAnti` and `LipschitzWith` regularity, unique root and optimality certificates, iterative
`IsDinkelbachSeq` and stationary-freezing `dinkelbachIter` sequences, global `(1 - m / M)`
q-linear convergence, cluster-point optimality, `≤ S.card` finite-set termination, single-ratio
convexity, and multi-ratio box + unbounded non-attainment sharpness witnesses.

## Main declarations

- `Optimization.Fractional.genFracObj`, `Optimization.Fractional.dinkelbachResidual`,
  `Optimization.Fractional.dinkelbachVal`:
  generalized fractional objective, parametric residual, and master value function.
- `Optimization.Fractional.le_genFracObj_iff_nonneg_dinkelbachResidual`,
  `Optimization.Fractional.lt_genFracObj_iff_pos_dinkelbachResidual`,
  `Optimization.Fractional.le_genFracObj_iff_forall_mul_le`,
  `Optimization.Fractional.dinkelbachResidual_eq_zero_iff`: threshold and root characterizations.
- `ContinuousOn.genFracObj`, `ContinuousOn.dinkelbachResidual`,
  `Optimization.Fractional.exists_isMaxOn_genFracObj_of_isCompact`,
  `Optimization.Fractional.exists_isMaxOn_dinkelbachResidual_of_isCompact`: continuity and
  compact attainment.
- `Optimization.Fractional.dinkelbachVal_sub_bounds`,
  `Optimization.Fractional.strictAnti_dinkelbachVal`,
  `Optimization.Fractional.lipschitzWith_dinkelbachVal`,
  `Optimization.Fractional.dinkelbachVal_eq_zero_iff`,
  `Optimization.Fractional.isMaxOn_genFracObj_iff_dinkelbachVal_eq_zero`: envelope regularity and
  root theory.
- `Optimization.Fractional.IsDinkelbachSeq`, `Optimization.Fractional.dinkelbachIter`,
  `Optimization.Fractional.sub_genFracObj_le_one_sub_div_mul`,
  `Optimization.Fractional.sub_genFracObj_le_pow_mul_of_isDinkelbachSeq`,
  `Optimization.Fractional.tendsto_genFracObj_of_isDinkelbachSeq`,
  `Optimization.Fractional.isMaxOn_genFracObj_of_mapClusterPt_isDinkelbachSeq`,
  `Optimization.Fractional.exists_le_card_isMaxOn_of_isDinkelbachSeq_finset`,
  `Optimization.Fractional.convexOn_dinkelbachVal_singleton`: q-linear convergence, cluster-point
  optimality, finite termination, and single-ratio convexity.
- `Optimization.Fractional.isMaxOn_genFracObj_fin_two_box_witness`,
  `Optimization.Fractional.not_exists_isMaxOn_genFracObj_Ici_witness`: concrete box and sharpness
  witnesses.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Optimization.Fractional

section Definitions

variable {ι α : Type*}

/-- Generalized fractional objective `φ(x) = inf_{i ∈ I} (f_i(x) / g_i(x))`. -/
@[expose]
def genFracObj (I : Finset ι) (f g : ι → α → ℝ) (x : α) : ℝ :=
  sInf ((fun i ↦ f i x / g i x) '' (I : Set ι))

/-- Dinkelbach-Crouzeix-Ferland-Schaible residual `r(λ, x) = inf_{i ∈ I} (f_i(x) - λ g_i(x))`. -/
@[expose]
def dinkelbachResidual (I : Finset ι) (f g : ι → α → ℝ) (lam : ℝ) (x : α) : ℝ :=
  sInf ((fun i ↦ f i x - lam * g i x) '' (I : Set ι))

/-- Parametric master value function `F(λ) = sup_{x ∈ s} r(λ, x)` over `s : Set α`. -/
@[expose]
def dinkelbachVal (s : Set α) (I : Finset ι) (f g : ι → α → ℝ) (lam : ℝ) : ℝ :=
  sSup (dinkelbachResidual I f g lam '' s)

/-- Unfolding identity for `genFracObj`. -/
theorem genFracObj_def (I : Finset ι) (f g : ι → α → ℝ) (x : α) :
    genFracObj I f g x = sInf ((fun i ↦ f i x / g i x) '' (I : Set ι)) := rfl

/-- Unfolding identity for `dinkelbachResidual`. -/
theorem dinkelbachResidual_def (I : Finset ι) (f g : ι → α → ℝ) (lam : ℝ) (x : α) :
    dinkelbachResidual I f g lam x = sInf ((fun i ↦ f i x - lam * g i x) '' (I : Set ι)) := rfl

/-- Unfolding identity for `dinkelbachVal`. -/
theorem dinkelbachVal_def (s : Set α) (I : Finset ι) (f g : ι → α → ℝ) (lam : ℝ) :
    dinkelbachVal s I f g lam = sSup (dinkelbachResidual I f g lam '' s) := rfl

private lemma sInf_image_finset_eq_inf' (I : Finset ι) (hI : I.Nonempty) (h : ι → ℝ) :
    sInf (h '' (I : Set ι)) = I.inf' hI h := by
  classical
  rw [← Finset.coe_image, (hI.image h).csInf_eq_min', Finset.min', Finset.inf'_image]; rfl

/-- On a nonempty `Finset`, `genFracObj` agrees with `Finset.inf'`. -/
theorem genFracObj_eq_inf' {I : Finset ι} (hI : I.Nonempty) (f g : ι → α → ℝ) (x : α) :
    genFracObj I f g x = I.inf' hI (fun i ↦ f i x / g i x) :=
  sInf_image_finset_eq_inf' I hI (fun i ↦ f i x / g i x)

/-- On a nonempty `Finset`, `dinkelbachResidual` agrees with `Finset.inf'`. -/
theorem dinkelbachResidual_eq_inf' {I : Finset ι} (hI : I.Nonempty) (f g : ι → α → ℝ) (lam : ℝ)
    (x : α) : dinkelbachResidual I f g lam x = I.inf' hI (fun i ↦ f i x - lam * g i x) :=
  sInf_image_finset_eq_inf' I hI (fun i ↦ f i x - lam * g i x)

@[simp, grind =]
theorem genFracObj_singleton (i₀ : ι) (f g : ι → α → ℝ) (x : α) :
    genFracObj {i₀} f g x = f i₀ x / g i₀ x := by simp [genFracObj]

@[simp, grind =]
theorem dinkelbachResidual_singleton (i₀ : ι) (f g : ι → α → ℝ) (lam : ℝ) (x : α) :
    dinkelbachResidual {i₀} f g lam x = f i₀ x - lam * g i₀ x := by simp [dinkelbachResidual]

@[simp, grind =]
theorem dinkelbachVal_singleton (s : Set α) (i₀ : ι) (f g : ι → α → ℝ) (lam : ℝ) :
    dinkelbachVal s {i₀} f g lam = sSup ((fun x ↦ f i₀ x - lam * g i₀ x) '' s) := by
  simp [dinkelbachVal]

/-- At parameter zero on a singleton index set, `dinkelbachResidual` evaluates to `f i₀ x`. -/
@[grind =]
theorem dinkelbachResidual_zero_singleton (i₀ : ι) (f g : ι → α → ℝ) (x : α) :
    dinkelbachResidual {i₀} f g 0 x = f i₀ x := by simp

end Definitions

section ThresholdAndAttainment

variable {ι α : Type*} {I : Finset ι} {f g : ι → α → ℝ}

/-- Lower bound characterization of `genFracObj` over a nonempty finite index set. -/
theorem le_genFracObj_iff_forall_mem (hI : I.Nonempty) {x : α} {c : ℝ} :
    c ≤ genFracObj I f g x ↔ ∀ i ∈ I, c ≤ f i x / g i x := by
  rw [genFracObj_eq_inf' hI, Finset.le_inf'_iff]

/-- Elementwise upper bound `genFracObj I f g x ≤ f i x / g i x` for `i ∈ I`. -/
theorem genFracObj_le_of_mem {x : α} {i : ι} (hi : i ∈ I) :
    genFracObj I f g x ≤ f i x / g i x :=
  genFracObj_eq_inf' ⟨i, hi⟩ f g x ▸ Finset.inf'_le (fun j ↦ f j x / g j x) hi

/-- Upper bound characterization of `genFracObj` over a nonempty finite index set. -/
theorem genFracObj_le_iff_exists_mem (hI : I.Nonempty) {x : α} {c : ℝ} :
    genFracObj I f g x ≤ c ↔ ∃ i ∈ I, f i x / g i x ≤ c := by
  rw [genFracObj_eq_inf' hI, Finset.inf'_le_iff]

/-- Strict lower bound characterization of `genFracObj` over a nonempty finite index set. -/
theorem lt_genFracObj_iff_forall_mem (hI : I.Nonempty) {x : α} {c : ℝ} :
    c < genFracObj I f g x ↔ ∀ i ∈ I, c < f i x / g i x := by
  rw [genFracObj_eq_inf' hI, Finset.lt_inf'_iff]

/-- Existence of an attaining index in `I` for `genFracObj`. -/
theorem exists_mem_genFracObj_eq (hI : I.Nonempty) (f g : ι → α → ℝ) (x : α) :
    ∃ i ∈ I, f i x / g i x = genFracObj I f g x := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hI (fun i ↦ f i x / g i x)
  exact ⟨i, hi, ((genFracObj_eq_inf' hI f g x).trans heq).symm⟩

/-- Lower bound characterization of `dinkelbachResidual` over a nonempty finite index set. -/
theorem le_dinkelbachResidual_iff_forall_mem (hI : I.Nonempty) {lam : ℝ} {x : α} {c : ℝ} :
    c ≤ dinkelbachResidual I f g lam x ↔ ∀ i ∈ I, c ≤ f i x - lam * g i x := by
  rw [dinkelbachResidual_eq_inf' hI, Finset.le_inf'_iff]

/-- Elementwise upper bound `dinkelbachResidual I f g lam x ≤ f i x - lam * g i x` for `i ∈ I`. -/
theorem dinkelbachResidual_le_of_mem {lam : ℝ} {x : α} {i : ι} (hi : i ∈ I) :
    dinkelbachResidual I f g lam x ≤ f i x - lam * g i x :=
  dinkelbachResidual_eq_inf' ⟨i, hi⟩ f g lam x ▸ Finset.inf'_le (fun j ↦ f j x - lam * g j x) hi

/-- Upper bound characterization of `dinkelbachResidual` over a nonempty finite index set. -/
theorem dinkelbachResidual_le_iff_exists_mem (hI : I.Nonempty) {lam : ℝ} {x : α} {c : ℝ} :
    dinkelbachResidual I f g lam x ≤ c ↔ ∃ i ∈ I, f i x - lam * g i x ≤ c := by
  rw [dinkelbachResidual_eq_inf' hI, Finset.inf'_le_iff]

/-- Strict lower bound characterization of `dinkelbachResidual` over a nonempty finite index set. -/
theorem lt_dinkelbachResidual_iff_forall_mem (hI : I.Nonempty) {lam : ℝ} {x : α} {c : ℝ} :
    c < dinkelbachResidual I f g lam x ↔ ∀ i ∈ I, c < f i x - lam * g i x := by
  rw [dinkelbachResidual_eq_inf' hI, Finset.lt_inf'_iff]

/-- Existence of an attaining index in `I` for `dinkelbachResidual`. -/
theorem exists_mem_dinkelbachResidual_eq (hI : I.Nonempty) (f g : ι → α → ℝ) (lam : ℝ) (x : α) :
    ∃ i ∈ I, f i x - lam * g i x = dinkelbachResidual I f g lam x := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hI (fun i ↦ f i x - lam * g i x)
  exact ⟨i, hi, ((dinkelbachResidual_eq_inf' hI f g lam x).trans heq).symm⟩

/-- Linear-inequality reformulation of `lam ≤ φ(x)` under positive denominators at `x`. -/
theorem le_genFracObj_iff_forall_mul_le (hI : I.Nonempty) {x : α} (hg : ∀ i ∈ I, 0 < g i x)
    {lam : ℝ} : lam ≤ genFracObj I f g x ↔ ∀ i ∈ I, lam * g i x ≤ f i x :=
  (le_genFracObj_iff_forall_mem hI).trans (forall₂_congr fun i hi ↦ le_div_iff₀ (hg i hi))

/-- Strict linear-inequality reformulation of `lam < φ(x)` under positive denominators at `x`. -/
theorem lt_genFracObj_iff_forall_mul_lt (hI : I.Nonempty) {x : α} (hg : ∀ i ∈ I, 0 < g i x)
    {lam : ℝ} : lam < genFracObj I f g x ↔ ∀ i ∈ I, lam * g i x < f i x :=
  (lt_genFracObj_iff_forall_mem hI).trans (forall₂_congr fun i hi ↦ lt_div_iff₀ (hg i hi))

/-- Weak threshold equivalence: under `0 < g i x`, `lam ≤ φ(x) ↔ 0 ≤ r(lam, x)`. -/
theorem le_genFracObj_iff_nonneg_dinkelbachResidual (hI : I.Nonempty) {x : α}
    (hg : ∀ i ∈ I, 0 < g i x) {lam : ℝ} :
    lam ≤ genFracObj I f g x ↔ 0 ≤ dinkelbachResidual I f g lam x := by
  rw [le_genFracObj_iff_forall_mul_le hI hg, le_dinkelbachResidual_iff_forall_mem hI]
  exact forall₂_congr fun _ _ ↦ sub_nonneg.symm

/-- Strict threshold equivalence: under `0 < g i x`, `lam < φ(x) ↔ 0 < r(lam, x)`. -/
theorem lt_genFracObj_iff_pos_dinkelbachResidual (hI : I.Nonempty) {x : α}
    (hg : ∀ i ∈ I, 0 < g i x) {lam : ℝ} :
    lam < genFracObj I f g x ↔ 0 < dinkelbachResidual I f g lam x := by
  rw [lt_genFracObj_iff_forall_mul_lt hI hg, lt_dinkelbachResidual_iff_forall_mem hI]
  exact forall₂_congr fun _ _ ↦ sub_pos.symm

/-- Contrapositive strict threshold equivalence `φ(x) < lam ↔ r(lam, x) < 0`. -/
theorem genFracObj_lt_iff_dinkelbachResidual_neg (hI : I.Nonempty) {x : α}
    (hg : ∀ i ∈ I, 0 < g i x) {lam : ℝ} :
    genFracObj I f g x < lam ↔ dinkelbachResidual I f g lam x < 0 := by
  rw [← not_le, le_genFracObj_iff_nonneg_dinkelbachResidual hI hg, not_le]

/-- Contrapositive weak threshold equivalence `φ(x) ≤ lam ↔ r(lam, x) ≤ 0`. -/
theorem genFracObj_le_iff_dinkelbachResidual_nonpos (hI : I.Nonempty) {x : α}
    (hg : ∀ i ∈ I, 0 < g i x) {lam : ℝ} :
    genFracObj I f g x ≤ lam ↔ dinkelbachResidual I f g lam x ≤ 0 := by
  rw [← not_lt, lt_genFracObj_iff_pos_dinkelbachResidual hI hg, not_lt]

/-- Pointwise root characterization: under `0 < g i x`, `r(lam, x) = 0 ↔ lam = φ(x)`. -/
theorem dinkelbachResidual_eq_zero_iff (hI : I.Nonempty) {x : α} (hg : ∀ i ∈ I, 0 < g i x)
    {lam : ℝ} : dinkelbachResidual I f g lam x = 0 ↔ lam = genFracObj I f g x := by
  rw [le_antisymm_iff, (genFracObj_le_iff_dinkelbachResidual_nonpos hI hg).symm,
    ← le_genFracObj_iff_nonneg_dinkelbachResidual hI hg, eq_comm, le_antisymm_iff]

/-- Evaluated at `lam = φ(x)`, the residual at `x` vanishes identically under `0 < g i x`. -/
theorem dinkelbachResidual_genFracObj (hI : I.Nonempty) {x : α} (hg : ∀ i ∈ I, 0 < g i x) :
    dinkelbachResidual I f g (genFracObj I f g x) x = 0 :=
  (dinkelbachResidual_eq_zero_iff hI hg).mpr rfl

end ThresholdAndAttainment

end Optimization.Fractional

namespace ContinuousOn

variable {ι α : Type*} {I : Finset ι} {f g : ι → α → ℝ}

/-- Relative continuity of `dinkelbachResidual` on `s` when each `f i, g i` is continuous on `s`. -/
theorem dinkelbachResidual [TopologicalSpace α] {s : Set α} (hI : I.Nonempty)
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s) (lam : ℝ) :
    ContinuousOn (Optimization.Fractional.dinkelbachResidual I f g lam) s := by
  rw [funext (Optimization.Fractional.dinkelbachResidual_eq_inf' hI f g lam)]
  exact ContinuousOn.finset_inf'_apply hI fun i hi ↦
    (hf i hi).sub (continuousOn_const.mul (hg i hi))

/-- Relative continuity of `genFracObj` on `s` when `f i, g i` are continuous and `g i x ≠ 0`. -/
theorem genFracObj [TopologicalSpace α] {s : Set α} (hI : I.Nonempty)
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s)
    (hgz : ∀ x ∈ s, ∀ i ∈ I, g i x ≠ 0) :
    ContinuousOn (Optimization.Fractional.genFracObj I f g) s := by
  rw [funext (Optimization.Fractional.genFracObj_eq_inf' hI f g)]
  exact ContinuousOn.finset_inf'_apply hI fun i hi ↦
    (hf i hi).div (hg i hi) fun x hx ↦ hgz x hx i hi

end ContinuousOn

namespace Optimization.Fractional

section ThresholdAndAttainment

variable {ι α : Type*} {I : Finset ι} {f g : ι → α → ℝ}

private lemma sSup_image_eq_of_isMaxOn {h : α → ℝ} {s : Set α} {x : α} (hx : x ∈ s)
    (hmax : IsMaxOn h s x) : sSup (h '' s) = h x := by
  have hlub : IsLUB (h '' s) (h x) := by simpa only [Set.image] using hmax.isLUB hx
  exact hlub.sSup_eq

/-- Weierstrass attainment of `max_{x ∈ s} r(lam, x)` on nonempty compact `s`. -/
theorem exists_isMaxOn_dinkelbachResidual_of_isCompact [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) (hne : s.Nonempty) (hI : I.Nonempty)
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s) (lam : ℝ) :
    ∃ x ∈ s, IsMaxOn (dinkelbachResidual I f g lam) s x ∧
      dinkelbachVal s I f g lam = dinkelbachResidual I f g lam x := by
  obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne (ContinuousOn.dinkelbachResidual hI hf hg lam)
  exact ⟨x, hx, hmax, sSup_image_eq_of_isMaxOn hx hmax⟩

/-- Weierstrass attainment of `max_{x ∈ s} φ(x)` on nonempty compact `s` with `g i x ≠ 0`. -/
theorem exists_isMaxOn_genFracObj_of_isCompact [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) (hne : s.Nonempty) (hI : I.Nonempty)
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s)
    (hgz : ∀ x ∈ s, ∀ i ∈ I, g i x ≠ 0) :
    ∃ x ∈ s, IsMaxOn (genFracObj I f g) s x ∧
      sSup (genFracObj I f g '' s) = genFracObj I f g x := by
  obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne (ContinuousOn.genFracObj hI hf hg hgz)
  exact ⟨x, hx, hmax, sSup_image_eq_of_isMaxOn hx hmax⟩

end ThresholdAndAttainment

section ParametricValueFunction

variable {ι α : Type*} {s : Set α} {I : Finset ι} {f g : ι → α → ℝ} {m M : ℝ}

/-- Under `0 < m ≤ g i x ≤ M` on `s × I`, boundedness above of `genFracObj I f g '' s` implies
boundedness above of `dinkelbachResidual I f g lam '' s` for every `lam : ℝ`. -/
theorem bddAbove_dinkelbachResidual_of_bddAbove_genFracObj (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) (lam : ℝ) :
    BddAbove (dinkelbachResidual I f g lam '' s) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max ((B - lam) * m) ((B - lam) * M), ?_⟩; rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj, hjeq⟩ := exists_mem_genFracObj_eq hI f g x
  have hfj : f j x ≤ B * g j x :=
    (div_le_iff₀ (lt_of_lt_of_le hm (hgm x hx j hj))).mp (hjeq ▸ hB ⟨x, hx, rfl⟩)
  have hres : dinkelbachResidual I f g lam x ≤ (B - lam) * g j x :=
    (dinkelbachResidual_le_of_mem hj).trans (by linarith)
  rcases le_total 0 (B - lam) with hnn | hnp
  · exact hres.trans <| (mul_le_mul_of_nonneg_left (hgM x hx j hj) hnn).trans (le_max_right _ _)
  · exact hres.trans <| (mul_le_mul_of_nonpos_left (hgm x hx j hj) hnp).trans (le_max_left _ _)

/-- Under `0 < m ≤ g i x ≤ M` on `s × I`, boundedness above of `dinkelbachResidual I f g 0 '' s`
implies boundedness above of `genFracObj I f g '' s`. -/
theorem bddAbove_genFracObj_of_bddAbove_dinkelbachResidual_zero (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (dinkelbachResidual I f g 0 '' s)) :
    BddAbove (genFracObj I f g '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | _; · simp
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max (B / m) (B / M), ?_⟩; rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj, hjeq⟩ := exists_mem_dinkelbachResidual_eq hI f g 0 x
  have hfj : f j x ≤ B := by linarith [hB ⟨x, hx, rfl⟩]
  have hgx : 0 < g j x := lt_of_lt_of_le hm (hgm x hx j hj)
  have hphi : genFracObj I f g x ≤ B / g j x :=
    (genFracObj_le_of_mem hj).trans (div_le_div_of_nonneg_right hfj hgx.le)
  rcases le_total 0 B with hBpos | hBneg
  · exact hphi.trans <| (div_le_div_of_nonneg_left hBpos hm (hgm x hx j hj)).trans (le_max_left _ _)
  · have hneg := div_le_div_of_nonneg_left (neg_nonneg.mpr hBneg) hgx (hgM x hx j hj)
    have hBM : B / g j x ≤ B / M := by linarith [neg_div M B, neg_div (g j x) B]
    exact hphi.trans (hBM.trans (le_max_right _ _))

/-- Pointwise two-sided difference bounds on `dinkelbachResidual` for `lam₁ ≤ lam₂`. -/
theorem dinkelbachResidual_sub_bounds (hI : I.Nonempty) {x : α} (hgm : ∀ i ∈ I, m ≤ g i x)
    (hgM : ∀ i ∈ I, g i x ≤ M) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    m * (lam₂ - lam₁) ≤ dinkelbachResidual I f g lam₁ x - dinkelbachResidual I f g lam₂ x ∧
      dinkelbachResidual I f g lam₁ x - dinkelbachResidual I f g lam₂ x ≤ M * (lam₂ - lam₁) := by
  have hd : 0 ≤ lam₂ - lam₁ := sub_nonneg.mpr hlam
  constructor
  · suffices dinkelbachResidual I f g lam₂ x + m * (lam₂ - lam₁) ≤ dinkelbachResidual I f g lam₁ x
      by linarith
    rw [le_dinkelbachResidual_iff_forall_mem hI]; intro i hi
    linarith [dinkelbachResidual_le_of_mem (f := f) (g := g) (lam := lam₂) (x := x) hi,
      mul_le_mul_of_nonneg_right (hgm i hi) hd]
  · suffices dinkelbachResidual I f g lam₁ x - M * (lam₂ - lam₁) ≤ dinkelbachResidual I f g lam₂ x
      by linarith
    rw [le_dinkelbachResidual_iff_forall_mem hI]; intro i hi
    linarith [dinkelbachResidual_le_of_mem (f := f) (g := g) (lam := lam₁) (x := x) hi,
      mul_le_mul_of_nonneg_right (hgM i hi) hd]

/-- Two-sided difference-quotient bounds on `dinkelbachVal` for `lam₁ ≤ lam₂` under
`m ≤ g i x ≤ M` on `s × I`. -/
theorem dinkelbachVal_sub_bounds (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    m * (lam₂ - lam₁) ≤ dinkelbachVal s I f g lam₁ - dinkelbachVal s I f g lam₂ ∧
      dinkelbachVal s I f g lam₁ - dinkelbachVal s I f g lam₂ ≤ M * (lam₂ - lam₁) := by
  have hbdd₁ := bddAbove_dinkelbachResidual_of_bddAbove_genFracObj hI hm hgm hgM hbdd lam₁
  have hbdd₂ := bddAbove_dinkelbachResidual_of_bddAbove_genFracObj hI hm hgm hgM hbdd lam₂
  constructor
  · suffices dinkelbachVal s I f g lam₂ ≤ dinkelbachVal s I f g lam₁ - m * (lam₂ - lam₁) by linarith
    refine csSup_le (hs.image _) ?_; rintro _ ⟨x, hx, rfl⟩
    have hpt := (dinkelbachResidual_sub_bounds (f := f) hI (hgm x hx) (hgM x hx) hlam).1
    have hle₁ : dinkelbachResidual I f g lam₁ x ≤ dinkelbachVal s I f g lam₁ :=
      le_csSup hbdd₁ ⟨x, hx, rfl⟩
    linarith
  · suffices dinkelbachVal s I f g lam₁ ≤ dinkelbachVal s I f g lam₂ + M * (lam₂ - lam₁) by linarith
    refine csSup_le (hs.image _) ?_; rintro _ ⟨x, hx, rfl⟩
    have hpt := (dinkelbachResidual_sub_bounds (f := f) hI (hgm x hx) (hgM x hx) hlam).2
    have hle₂ : dinkelbachResidual I f g lam₂ x ≤ dinkelbachVal s I f g lam₂ :=
      le_csSup hbdd₂ ⟨x, hx, rfl⟩
    linarith

/-- Strict antitonicity of `dinkelbachVal` on `ℝ`. -/
theorem strictAnti_dinkelbachVal (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) : StrictAnti (dinkelbachVal s I f g) :=
  fun _ _ hlt ↦ by
    linarith [(dinkelbachVal_sub_bounds hs hI hm hgm hgM hbdd hlt.le).1,
      mul_pos hm (sub_pos.mpr hlt)]

/-- Global `M`-Lipschitz bound `|F(lam₁) - F(lam₂)| ≤ M * |lam₁ - lam₂|` for `dinkelbachVal`. -/
theorem abs_dinkelbachVal_sub_le (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) (lam₁ lam₂ : ℝ) :
    |dinkelbachVal s I f g lam₁ - dinkelbachVal s I f g lam₂| ≤ M * |lam₁ - lam₂| := by
  wlog hle : lam₁ ≤ lam₂ generalizing lam₁ lam₂
  · rw [abs_sub_comm, abs_sub_comm lam₁ lam₂]; exact this lam₂ lam₁ (le_of_not_ge hle)
  obtain ⟨hlow, hhigh⟩ := dinkelbachVal_sub_bounds hs hI hm hgm hgM hbdd hle
  have hnn : 0 ≤ dinkelbachVal s I f g lam₁ - dinkelbachVal s I f g lam₂ := by
    linarith [mul_nonneg hm.le (sub_nonneg.mpr hle)]
  rw [abs_of_nonneg hnn, abs_sub_comm lam₁ lam₂, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hhigh

/-- `LipschitzWith (Real.toNNReal M)` regularity of `dinkelbachVal`. -/
theorem lipschitzWith_dinkelbachVal (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) :
    LipschitzWith (Real.toNNReal M) (dinkelbachVal s I f g) := by
  have hM : 0 ≤ M := le_trans hm.le ((hgm hs.some hs.some_mem hI.choose hI.choose_spec).trans
    (hgM hs.some hs.some_mem hI.choose hI.choose_spec))
  refine lipschitzWith_iff_dist_le_mul.mpr fun lam₁ lam₂ ↦ ?_
  simpa only [Real.dist_eq, Real.coe_toNNReal M hM] using
    abs_dinkelbachVal_sub_le hs hI hm hgm hgM hbdd lam₁ lam₂

/-- Continuity of `dinkelbachVal` on `ℝ` under uniform denominator bounds. -/
theorem continuous_dinkelbachVal (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) : Continuous (dinkelbachVal s I f g) :=
  (lipschitzWith_dinkelbachVal hs hI hm hgm hgM hbdd).continuous

/-- At `lamstar = sSup (genFracObj I f g '' s)`, `dinkelbachVal` vanishes: `F(lamstar) = 0`. -/
theorem dinkelbachVal_sup_genFracObj_eq_zero (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) :
    dinkelbachVal s I f g (sSup (genFracObj I f g '' s)) = 0 := by
  set lamstar := sSup (genFracObj I f g '' s)
  apply le_antisymm
  · refine csSup_le (hs.image _) ?_; rintro _ ⟨x, hx, rfl⟩
    exact (genFracObj_le_iff_dinkelbachResidual_nonpos hI fun i hi ↦
      lt_of_lt_of_le hm (hgm x hx i hi)).mp (le_csSup hbdd ⟨x, hx, rfl⟩)
  · by_contra! hneg
    have hMpos : 0 < M := lt_of_lt_of_le hm
      ((hgm hs.some hs.some_mem hI.choose hI.choose_spec).trans
        (hgM hs.some hs.some_mem hI.choose hI.choose_spec))
    set eps := -dinkelbachVal s I f g lamstar / (2 * M)
    have heps : 0 < eps := div_pos (neg_pos.mpr hneg) (by positivity)
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_gt⟩ := (lt_csSup_iff hbdd (hs.image _)).mp
      (by linarith : lamstar - eps < sSup (genFracObj I f g '' s))
    have hres_pos : 0 < dinkelbachResidual I f g (lamstar - eps) x :=
      (lt_genFracObj_iff_pos_dinkelbachResidual hI fun i hi ↦
        lt_of_lt_of_le hm (hgm x hx i hi)).mp hx_gt
    have hF_pos : 0 < dinkelbachVal s I f g (lamstar - eps) := lt_of_lt_of_le hres_pos
      (le_csSup (bddAbove_dinkelbachResidual_of_bddAbove_genFracObj hI hm hgm hgM hbdd _)
        ⟨x, hx, rfl⟩)
    have hdiff :=
      (dinkelbachVal_sub_bounds hs hI hm hgm hgM hbdd (by linarith : lamstar - eps ≤ lamstar)).2
    have hMeps : M * (lamstar - (lamstar - eps)) = -dinkelbachVal s I f g lamstar / 2 := by
      simp only [eps]; field_simp [hMpos.ne']; ring
    linarith

/-- Linear sandwich bounds `m * (lamstar - lam) ≤ F(lam) ≤ M * (lamstar - lam)` for
`lam ≤ lamstar`. -/
theorem dinkelbachVal_bounds_of_le_sup (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {lam : ℝ}
    (hlam : lam ≤ sSup (genFracObj I f g '' s)) :
    m * (sSup (genFracObj I f g '' s) - lam) ≤ dinkelbachVal s I f g lam ∧
      dinkelbachVal s I f g lam ≤ M * (sSup (genFracObj I f g '' s) - lam) := by
  simpa only [dinkelbachVal_sup_genFracObj_eq_zero hs hI hm hgm hgM hbdd, sub_zero] using
    dinkelbachVal_sub_bounds hs hI hm hgm hgM hbdd hlam

/-- Linear sandwich bounds `M * (lamstar - lam) ≤ F(lam) ≤ m * (lamstar - lam)` for
`lamstar ≤ lam`. -/
theorem dinkelbachVal_bounds_of_sup_le (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {lam : ℝ}
    (hlam : sSup (genFracObj I f g '' s) ≤ lam) :
    M * (sSup (genFracObj I f g '' s) - lam) ≤ dinkelbachVal s I f g lam ∧
      dinkelbachVal s I f g lam ≤ m * (sSup (genFracObj I f g '' s) - lam) := by
  obtain ⟨h₁, h₂⟩ := dinkelbachVal_sub_bounds hs hI hm hgm hgM hbdd hlam
  rw [dinkelbachVal_sup_genFracObj_eq_zero hs hI hm hgm hgM hbdd, zero_sub] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

/-- Unique root characterization: `F(lam) = 0 ↔ lam = sSup (genFracObj I f g '' s)`. -/
theorem dinkelbachVal_eq_zero_iff (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {lam : ℝ} :
    dinkelbachVal s I f g lam = 0 ↔ lam = sSup (genFracObj I f g '' s) := by
  have hzero := dinkelbachVal_sup_genFracObj_eq_zero hs hI hm hgm hgM hbdd
  exact ⟨fun h ↦ (strictAnti_dinkelbachVal hs hI hm hgm hgM hbdd).injective (h.trans hzero.symm),
    fun h ↦ h ▸ hzero⟩

/-- Sign characterization `0 < F(lam) ↔ lam < lamstar`. -/
theorem dinkelbachVal_pos_iff (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {lam : ℝ} :
    0 < dinkelbachVal s I f g lam ↔ lam < sSup (genFracObj I f g '' s) := by
  rw [← dinkelbachVal_sup_genFracObj_eq_zero hs hI hm hgm hgM hbdd]
  exact (strictAnti_dinkelbachVal hs hI hm hgm hgM hbdd).lt_iff_gt

/-- Sign characterization `F(lam) < 0 ↔ lamstar < lam`. -/
theorem dinkelbachVal_neg_iff (hs : s.Nonempty) (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {lam : ℝ} :
    dinkelbachVal s I f g lam < 0 ↔ sSup (genFracObj I f g '' s) < lam := by
  rw [← dinkelbachVal_sup_genFracObj_eq_zero hs hI hm hgm hgM hbdd]
  exact (strictAnti_dinkelbachVal hs hI hm hgm hgM hbdd).lt_iff_gt

/-- Global optimality certificate: `x ∈ s` maximizes `genFracObj I f g` on `s` if and only if
`dinkelbachVal s I f g (genFracObj I f g x) = 0`. -/
theorem isMaxOn_genFracObj_iff_dinkelbachVal_eq_zero (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) (hgM : ∀ x ∈ s, ∀ i ∈ I, g i x ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {x : α} :
    (x ∈ s ∧ IsMaxOn (genFracObj I f g) s x) ↔
      (x ∈ s ∧ dinkelbachVal s I f g (genFracObj I f g x) = 0) := by
  refine and_congr_right fun hx ↦ ?_
  rw [dinkelbachVal_eq_zero_iff ⟨x, hx⟩ hI hm hgm hgM hbdd]
  exact ⟨fun hmax ↦ (sSup_image_eq_of_isMaxOn hx hmax).symm,
    fun heq ↦ isMaxOn_iff.mpr fun y hy ↦ heq ▸ le_csSup hbdd ⟨y, hy, rfl⟩⟩

/-- Any maximizer `x ∈ s` of `genFracObj I f g` on `s` also maximizes
`dinkelbachResidual I f g (genFracObj I f g x)` on `s` under positive denominators. -/
theorem isMaxOn_dinkelbachResidual_of_isMaxOn_genFracObj (hI : I.Nonempty)
    (hg : ∀ x ∈ s, ∀ i ∈ I, 0 < g i x) {x : α} (hx : x ∈ s)
    (hmax : IsMaxOn (genFracObj I f g) s x) :
    IsMaxOn (dinkelbachResidual I f g (genFracObj I f g x)) s x :=
  isMaxOn_iff.mpr fun y hy ↦ dinkelbachResidual_genFracObj hI (hg x hx) ▸
    (genFracObj_le_iff_dinkelbachResidual_nonpos hI (hg y hy)).mp (hmax hy)

/-- Conversely, if `xhat ∈ s` maximizes `dinkelbachResidual I f g lam` on `s` with residual `0`,
then `genFracObj I f g xhat = lam` and `xhat` maximizes `genFracObj I f g` on `s`. -/
theorem isMaxOn_genFracObj_of_isMaxOn_dinkelbachResidual_eq_zero (hI : I.Nonempty)
    (hg : ∀ x ∈ s, ∀ i ∈ I, 0 < g i x) {lam : ℝ} {xhat : α} (hxhat : xhat ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g lam) s xhat)
    (hzero : dinkelbachResidual I f g lam xhat = 0) :
    genFracObj I f g xhat = lam ∧ IsMaxOn (genFracObj I f g) s xhat := by
  have heq : lam = genFracObj I f g xhat :=
    (dinkelbachResidual_eq_zero_iff hI (hg xhat hxhat)).mp hzero
  refine ⟨heq.symm, isMaxOn_iff.mpr fun y hy ↦ ?_⟩
  rw [← heq, genFracObj_le_iff_dinkelbachResidual_nonpos hI (hg y hy)]
  exact hzero ▸ isMaxOn_iff.mp hmax y hy

end ParametricValueFunction

section DinkelbachMethod

variable {ι α : Type*} {s : Set α} {I : Finset ι} {f g : ι → α → ℝ} {m M : ℝ}

/-- Predicate asserting that `xSeq : ℕ → α` is a Crouzeix-Ferland-Schaible (generalized Dinkelbach)
sequence in `s`: `xSeq 0 ∈ s` and each `xSeq (k + 1) ∈ s` maximizes
`dinkelbachResidual I f g (genFracObj I f g (xSeq k))` over `s`. -/
@[expose]
def IsDinkelbachSeq (s : Set α) (I : Finset ι) (f g : ι → α → ℝ) (xSeq : ℕ → α) : Prop :=
  xSeq 0 ∈ s ∧ ∀ k, xSeq (k + 1) ∈ s ∧
    IsMaxOn (dinkelbachResidual I f g (genFracObj I f g (xSeq k))) s (xSeq (k + 1))

/-- Unfolding identity for `IsDinkelbachSeq`. -/
theorem isDinkelbachSeq_def (s : Set α) (I : Finset ι) (f g : ι → α → ℝ) (xSeq : ℕ → α) :
    IsDinkelbachSeq s I f g xSeq =
      (xSeq 0 ∈ s ∧ ∀ k, xSeq (k + 1) ∈ s ∧
        IsMaxOn (dinkelbachResidual I f g (genFracObj I f g (xSeq k))) s (xSeq (k + 1))) := rfl

/-- Characterization of `IsDinkelbachSeq` via feasibility and subproblem optimality. -/
theorem isDinkelbachSeq_iff {xSeq : ℕ → α} :
    IsDinkelbachSeq s I f g xSeq ↔
      (∀ k, xSeq k ∈ s) ∧
        ∀ k, IsMaxOn (dinkelbachResidual I f g (genFracObj I f g (xSeq k))) s (xSeq (k + 1)) :=
  ⟨fun ⟨h0, hs⟩ ↦ ⟨Nat.rec h0 fun k _ ↦ (hs k).1, fun k ↦ (hs k).2⟩,
    fun ⟨hm, hx⟩ ↦ ⟨hm 0, fun k ↦ ⟨hm (k + 1), hx k⟩⟩⟩

/-- Feasibility of every iterate of an `IsDinkelbachSeq`. -/
theorem IsDinkelbachSeq.mem {xSeq : ℕ → α} (hseq : IsDinkelbachSeq s I f g xSeq) (k : ℕ) :
    xSeq k ∈ s := (isDinkelbachSeq_iff.mp hseq).1 k

/-- Subproblem optimality at step `k` of an `IsDinkelbachSeq`. -/
theorem IsDinkelbachSeq.isMaxOn_succ {xSeq : ℕ → α} (hseq : IsDinkelbachSeq s I f g xSeq)
    (k : ℕ) : IsMaxOn (dinkelbachResidual I f g (genFracObj I f g (xSeq k))) s (xSeq (k + 1)) :=
  (hseq.2 k).2

/-- Attained residual equals `dinkelbachVal` at any subproblem maximizer `x' ∈ s`. -/
theorem dinkelbachResidual_eq_dinkelbachVal_of_isMaxOn {lam : ℝ} {x' : α} (hx' : x' ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g lam) s x') :
    dinkelbachResidual I f g lam x' = dinkelbachVal s I f g lam :=
  (sSup_image_eq_of_isMaxOn hx' hmax).symm

/-- One-step improvement lower bound: if `x, x' ∈ s` and `x'` maximizes `r(φ(x), ·)` on `s` under
`0 < g i y ≤ M`, then `0 ≤ F(φ(x))` and `F(φ(x)) / M ≤ φ(x') - φ(x)`. -/
theorem div_dinkelbachVal_le_genFracObj_sub (hI : I.Nonempty)
    (hgpos : ∀ y ∈ s, ∀ i ∈ I, 0 < g i y) (hgM : ∀ y ∈ s, ∀ i ∈ I, g i y ≤ M)
    {x x' : α} (hx : x ∈ s) (hx' : x' ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g (genFracObj I f g x)) s x') :
    0 ≤ dinkelbachVal s I f g (genFracObj I f g x) ∧
      dinkelbachVal s I f g (genFracObj I f g x) / M ≤
        genFracObj I f g x' - genFracObj I f g x := by
  set lam := genFracObj I f g x
  have hF_eq := dinkelbachResidual_eq_dinkelbachVal_of_isMaxOn hx' hmax
  have hres_nn : 0 ≤ dinkelbachResidual I f g lam x' :=
    dinkelbachResidual_genFracObj hI (hgpos x hx) ▸ isMaxOn_iff.mp hmax x hx
  have hphi_ge : lam ≤ genFracObj I f g x' :=
    (le_genFracObj_iff_nonneg_dinkelbachResidual hI (hgpos x' hx')).mpr hres_nn
  obtain ⟨j, hj, hjeq⟩ := exists_mem_genFracObj_eq hI f g x'
  have hgj_pos : 0 < g j x' := hgpos x' hx' j hj
  have hfj : f j x' = genFracObj I f g x' * g j x' := (div_eq_iff hgj_pos.ne').mp hjeq
  have hres_le_M : dinkelbachResidual I f g lam x' ≤ (genFracObj I f g x' - lam) * M := by
    have hall := dinkelbachResidual_le_of_mem (f := f) (g := g) (lam := lam) (x := x') hj
    linarith [mul_le_mul_of_nonneg_left (hgM x' hx' j hj) (sub_nonneg.mpr hphi_ge)]
  refine ⟨hF_eq ▸ hres_nn, ?_⟩
  rw [div_le_iff₀ (lt_of_lt_of_le hgj_pos (hgM x' hx' j hj))]; linarith

/-- Combined one-step improvement `(m / M) * (lamstar - φ(x)) ≤ φ(x') - φ(x)` under
`0 < m ≤ g i y ≤ M` on `s × I`. -/
theorem div_mul_sub_le_genFracObj_sub (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ y ∈ s, ∀ i ∈ I, m ≤ g i y) (hgM : ∀ y ∈ s, ∀ i ∈ I, g i y ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {x x' : α} (hx : x ∈ s) (hx' : x' ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g (genFracObj I f g x)) s x') :
    (m / M) * (sSup (genFracObj I f g '' s) - genFracObj I f g x) ≤
      genFracObj I f g x' - genFracObj I f g x := by
  have hgpos : ∀ y ∈ s, ∀ i ∈ I, 0 < g i y := fun y hy i hi ↦ lt_of_lt_of_le hm (hgm y hy i hi)
  have hM_pos : 0 < M := lt_of_lt_of_le hm
    ((hgm x hx hI.choose hI.choose_spec).trans (hgM x hx hI.choose hI.choose_spec))
  have hsand := (dinkelbachVal_bounds_of_le_sup ⟨x, hx⟩ hI hm hgm hgM hbdd
    (le_csSup hbdd ⟨x, hx, rfl⟩)).1
  calc
    (m / M) * (sSup (genFracObj I f g '' s) - genFracObj I f g x)
      = (m * (sSup (genFracObj I f g '' s) - genFracObj I f g x)) / M := by ring
    _ ≤ dinkelbachVal s I f g (genFracObj I f g x) / M := div_le_div_of_nonneg_right hsand hM_pos.le
    _ ≤ genFracObj I f g x' - genFracObj I f g x :=
        (div_dinkelbachVal_le_genFracObj_sub hI hgpos hgM hx hx' hmax).2

/-- Strict improvement `φ(x) < φ(x')` whenever `∃ y ∈ s, φ(x) < φ(y)` under `0 < g i y`. -/
theorem genFracObj_lt_of_exists_lt (hI : I.Nonempty) (hgpos : ∀ y ∈ s, ∀ i ∈ I, 0 < g i y)
    {x x' : α} (hx' : x' ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g (genFracObj I f g x)) s x')
    (hex : ∃ y ∈ s, genFracObj I f g x < genFracObj I f g y) :
    genFracObj I f g x < genFracObj I f g x' := by
  obtain ⟨y, hy, hlt⟩ := hex
  exact (lt_genFracObj_iff_pos_dinkelbachResidual hI (hgpos x' hx')).mpr <|
    lt_of_lt_of_le ((lt_genFracObj_iff_pos_dinkelbachResidual hI (hgpos y hy)).mp hlt) (hmax hy)

/-- Strict improvement `φ(x) < φ(x')` whenever `φ(x) < sSup (genFracObj I f g '' s)`. -/
theorem genFracObj_lt_of_lt_sup (hI : I.Nonempty) (hgpos : ∀ y ∈ s, ∀ i ∈ I, 0 < g i y)
    (hbdd : BddAbove (genFracObj I f g '' s)) {x x' : α} (hx' : x' ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g (genFracObj I f g x)) s x')
    (hlt : genFracObj I f g x < sSup (genFracObj I f g '' s)) :
    genFracObj I f g x < genFracObj I f g x' := by
  have hs_ne : s.Nonempty := ⟨x', hx'⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ := (lt_csSup_iff hbdd (hs_ne.image _)).mp hlt
  exact genFracObj_lt_of_exists_lt hI hgpos hx' hmax ⟨y, hy, hy_gt⟩

/-- Exact one-step termination: `r(φ(x), x') = 0 ↔ φ(x) = lamstar` and
`φ(x') = φ(x) ↔ φ(x) = lamstar`. -/
theorem dinkelbachResidual_step_eq_zero_iff (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ y ∈ s, ∀ i ∈ I, m ≤ g i y) (hgM : ∀ y ∈ s, ∀ i ∈ I, g i y ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {x x' : α} (hx : x ∈ s) (hx' : x' ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g (genFracObj I f g x)) s x') :
    (dinkelbachResidual I f g (genFracObj I f g x) x' = 0 ↔
        genFracObj I f g x = sSup (genFracObj I f g '' s)) ∧
      (genFracObj I f g x' = genFracObj I f g x ↔
        genFracObj I f g x = sSup (genFracObj I f g '' s)) := by
  have hF_eq := dinkelbachResidual_eq_dinkelbachVal_of_isMaxOn hx' hmax
  have hroot := dinkelbachVal_eq_zero_iff ⟨x, hx⟩ hI hm hgm hgM hbdd (lam := genFracObj I f g x)
  have hM_pos : 0 < M := lt_of_lt_of_le hm
    ((hgm x hx hI.choose hI.choose_spec).trans (hgM x hx hI.choose hI.choose_spec))
  refine ⟨hF_eq.symm ▸ hroot, ⟨fun heq ↦ ?_, fun hopt ↦ ?_⟩⟩
  · have hlow := div_mul_sub_le_genFracObj_sub hI hm hgm hgM hbdd hx hx' hmax
    have hnonpos : (m / M) * (sSup (genFracObj I f g '' s) - genFracObj I f g x) ≤ 0 := by
      linarith
    have hdiff_le := nonpos_of_mul_nonpos_right hnonpos (div_pos hm hM_pos)
    linarith [le_csSup hbdd ⟨x, hx, rfl⟩]
  · have hgpos : ∀ y ∈ s, ∀ i ∈ I, 0 < g i y := fun y hy i hi ↦ lt_of_lt_of_le hm (hgm y hy i hi)
    have hge := div_dinkelbachVal_le_genFracObj_sub hI hgpos hgM hx hx' hmax
    linarith [le_csSup hbdd ⟨x', hx', rfl⟩, div_nonneg hge.1 hM_pos.le, hge.2]

/-- One-step q-linear optimality-gap contraction:
`0 ≤ lamstar - φ(x') ≤ (1 - m / M) * (lamstar - φ(x))`. -/
theorem sub_genFracObj_le_one_sub_div_mul (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ y ∈ s, ∀ i ∈ I, m ≤ g i y) (hgM : ∀ y ∈ s, ∀ i ∈ I, g i y ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {x x' : α} (hx : x ∈ s) (hx' : x' ∈ s)
    (hmax : IsMaxOn (dinkelbachResidual I f g (genFracObj I f g x)) s x') :
    0 ≤ sSup (genFracObj I f g '' s) - genFracObj I f g x' ∧
      sSup (genFracObj I f g '' s) - genFracObj I f g x' ≤
        (1 - m / M) * (sSup (genFracObj I f g '' s) - genFracObj I f g x) :=
  ⟨sub_nonneg.mpr (le_csSup hbdd ⟨x', hx', rfl⟩),
    by linarith [div_mul_sub_le_genFracObj_sub hI hm hgm hgM hbdd hx hx' hmax]⟩

/-- Monotonicity of `k ↦ genFracObj I f g (xSeq k)` along any `IsDinkelbachSeq`. -/
theorem monotone_genFracObj_of_isDinkelbachSeq (hI : I.Nonempty)
    (hgpos : ∀ y ∈ s, ∀ i ∈ I, 0 < g i y) {xSeq : ℕ → α} (hseq : IsDinkelbachSeq s I f g xSeq) :
    Monotone (fun k ↦ genFracObj I f g (xSeq k)) :=
  monotone_nat_of_le_succ fun k ↦
    (le_genFracObj_iff_nonneg_dinkelbachResidual hI (hgpos _ (hseq.mem (k + 1)))).mpr <|
      dinkelbachResidual_genFracObj hI (hgpos _ (hseq.mem k)) ▸
        isMaxOn_iff.mp (hseq.isMaxOn_succ k) _ (hseq.mem k)

/-- Geometric optimality-gap bound `0 ≤ lamstar - φ(x_k) ≤ (1 - m / M)^k * (lamstar - φ(x_0))`
along any `IsDinkelbachSeq`. -/
theorem sub_genFracObj_le_pow_mul_of_isDinkelbachSeq (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ y ∈ s, ∀ i ∈ I, m ≤ g i y) (hgM : ∀ y ∈ s, ∀ i ∈ I, g i y ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {xSeq : ℕ → α}
    (hseq : IsDinkelbachSeq s I f g xSeq) (k : ℕ) :
    0 ≤ sSup (genFracObj I f g '' s) - genFracObj I f g (xSeq k) ∧
      sSup (genFracObj I f g '' s) - genFracObj I f g (xSeq k) ≤
        (1 - m / M) ^ k * (sSup (genFracObj I f g '' s) - genFracObj I f g (xSeq 0)) := by
  have hmM : m ≤ M := (hgm (xSeq 0) (hseq.mem 0) hI.choose hI.choose_spec).trans
    (hgM (xSeq 0) (hseq.mem 0) hI.choose hI.choose_spec)
  have hq_nn : 0 ≤ 1 - m / M := sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le hm hmM)).mpr hmM)
  induction k with
  | zero => exact ⟨sub_nonneg.mpr (le_csSup hbdd ⟨xSeq 0, hseq.mem 0, rfl⟩), by simp⟩
  | succ k ih =>
    have hstep := sub_genFracObj_le_one_sub_div_mul hI hm hgm hgM hbdd
      (hseq.mem k) (hseq.mem (k + 1)) (hseq.isMaxOn_succ k)
    exact ⟨hstep.1, (hstep.2.trans (mul_le_mul_of_nonneg_left ih.2 hq_nn)).trans_eq (by ring)⟩

/-- Global convergence `φ(x_k) → lamstar` as `k → ∞` along any `IsDinkelbachSeq`. -/
theorem tendsto_genFracObj_of_isDinkelbachSeq (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ y ∈ s, ∀ i ∈ I, m ≤ g i y) (hgM : ∀ y ∈ s, ∀ i ∈ I, g i y ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {xSeq : ℕ → α}
    (hseq : IsDinkelbachSeq s I f g xSeq) :
    Tendsto (fun k ↦ genFracObj I f g (xSeq k)) atTop (𝓝 (sSup (genFracObj I f g '' s))) := by
  set lamstar := sSup (genFracObj I f g '' s)
  have hmM : m ≤ M := (hgm (xSeq 0) (hseq.mem 0) hI.choose hI.choose_spec).trans
    (hgM (xSeq 0) (hseq.mem 0) hI.choose hI.choose_spec)
  have hM_pos : 0 < M := lt_of_lt_of_le hm hmM
  have hpow : Tendsto (fun k : ℕ ↦ (1 - m / M) ^ k * (lamstar - genFracObj I f g (xSeq 0)))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr ((div_le_one hM_pos).mpr hmM))
      (sub_lt_self 1 (div_pos hm hM_pos))).mul_const (lamstar - genFracObj I f g (xSeq 0))
  have hgap : Tendsto (fun k ↦ lamstar - genFracObj I f g (xSeq k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ (sub_genFracObj_le_pow_mul_of_isDinkelbachSeq hI hm hgm hgM hbdd hseq k).1)
      (fun k ↦ (sub_genFracObj_le_pow_mul_of_isDinkelbachSeq hI hm hgm hgM hbdd hseq k).2)
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := lamstar)).sub hgap

/-- Convergence `F(φ(x_k)) → 0` as `k → ∞` along any `IsDinkelbachSeq`. -/
theorem tendsto_dinkelbachVal_of_isDinkelbachSeq (hI : I.Nonempty) (hm : 0 < m)
    (hgm : ∀ y ∈ s, ∀ i ∈ I, m ≤ g i y) (hgM : ∀ y ∈ s, ∀ i ∈ I, g i y ≤ M)
    (hbdd : BddAbove (genFracObj I f g '' s)) {xSeq : ℕ → α}
    (hseq : IsDinkelbachSeq s I f g xSeq) :
    Tendsto (fun k ↦ dinkelbachVal s I f g (genFracObj I f g (xSeq k))) atTop (𝓝 0) := by
  have hs : s.Nonempty := ⟨xSeq 0, hseq.mem 0⟩
  have htend := ((continuous_dinkelbachVal hs hI hm hgm hgM hbdd).tendsto
    (sSup (genFracObj I f g '' s))).comp
    (tendsto_genFracObj_of_isDinkelbachSeq hI hm hgm hgM hbdd hseq)
  simpa only [Function.comp_def, dinkelbachVal_sup_genFracObj_eq_zero hs hI hm hgm hgM hbdd]
    using htend

/-- Automatic existence of uniform bounds `0 < m ≤ g i x ≤ M` for continuous positive denominators
on a nonempty compact set `s`. -/
theorem exists_pos_bounds_of_isCompact [TopologicalSpace α] (hs : IsCompact s) (hne : s.Nonempty)
    (hI : I.Nonempty) (hg : ∀ i ∈ I, ContinuousOn (g i) s)
    (hgpos : ∀ x ∈ s, ∀ i ∈ I, 0 < g i x) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      (∀ x ∈ s, ∀ i ∈ I, m ≤ g i x) ∧ (∀ x ∈ s, ∀ i ∈ I, g i x ≤ M) := by
  obtain ⟨xmin, hxmin, hmin_on⟩ := hs.exists_isMinOn hne (ContinuousOn.finset_inf'_apply hI hg)
  obtain ⟨xmax, hxmax, hmax_on⟩ := hs.exists_isMaxOn hne (ContinuousOn.finset_sup'_apply hI hg)
  exact ⟨I.inf' hI (fun i ↦ g i xmin), I.sup' hI (fun i ↦ g i xmax),
    (Finset.lt_inf'_iff hI).mpr (hgpos xmin hxmin),
    (hmin_on hxmax).trans ((Finset.inf'_le _ hI.choose_spec).trans
      (Finset.le_sup' (fun i ↦ g i xmax) hI.choose_spec)),
    fun x hx i hi ↦ (hmin_on hx).trans (Finset.inf'_le _ hi),
    fun x hx i hi ↦ (Finset.le_sup' (fun j ↦ g j x) hi).trans (hmax_on hx)⟩

/-- Constructive Crouzeix-Ferland-Schaible iterate sequence starting at `x₀ ∈ s` on a nonempty
compact set `s`, freezing `x_{k+1} = x_k` whenever `dinkelbachVal s I f g (φ(x_k)) = 0`. -/
@[expose]
def dinkelbachIter [TopologicalSpace α] (hs : IsCompact s) (hne : s.Nonempty) (hI : I.Nonempty)
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s) (x₀ : α) : ℕ → α
  | 0 => x₀
  | k + 1 => by
    classical
    let xk := dinkelbachIter hs hne hI hf hg x₀ k
    exact if dinkelbachVal s I f g (genFracObj I f g xk) = 0 then xk
      else (exists_isMaxOn_dinkelbachResidual_of_isCompact hs hne hI hf hg
        (genFracObj I f g xk)).choose

@[simp, grind =]
theorem dinkelbachIter_zero [TopologicalSpace α] (hs : IsCompact s) (hne : s.Nonempty)
    (hI : I.Nonempty) (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s)
    (x₀ : α) : dinkelbachIter hs hne hI hf hg x₀ 0 = x₀ := rfl

/-- Stationary freezing property of `dinkelbachIter`: once `F(φ(x_k)) = 0`, `x_{k+1} = x_k`. -/
theorem dinkelbachIter_succ_eq_self_of_eq_zero [TopologicalSpace α] (hs : IsCompact s)
    (hne : s.Nonempty) (hI : I.Nonempty) (hf : ∀ i ∈ I, ContinuousOn (f i) s)
    (hg : ∀ i ∈ I, ContinuousOn (g i) s) (x₀ : α) {k : ℕ}
    (hzero : dinkelbachVal s I f g (genFracObj I f g (dinkelbachIter hs hne hI hf hg x₀ k)) = 0) :
    dinkelbachIter hs hne hI hf hg x₀ (k + 1) = dinkelbachIter hs hne hI hf hg x₀ k := by
  simp [dinkelbachIter, hzero]

/-- On a nonempty compact set `s` with continuous `f i, g i` and `0 < g i x` on `s × I`,
`dinkelbachIter` starting from any `x₀ ∈ s` satisfies `IsDinkelbachSeq s I f g`. -/
theorem isDinkelbachSeq_dinkelbachIter [TopologicalSpace α] (hs : IsCompact s) (hne : s.Nonempty)
    (hI : I.Nonempty) (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s)
    (hgpos : ∀ x ∈ s, ∀ i ∈ I, 0 < g i x) {x₀ : α} (hx₀ : x₀ ∈ s) :
    IsDinkelbachSeq s I f g (dinkelbachIter hs hne hI hf hg x₀) := by
  classical
  obtain ⟨m, M, hm, _, hgm, hgM⟩ := exists_pos_bounds_of_isCompact hs hne hI hg hgpos
  obtain ⟨_, _, hmax_phi, _⟩ := exists_isMaxOn_genFracObj_of_isCompact hs hne hI hf hg
    (fun x hx i hi ↦ (hgpos x hx i hi).ne')
  have hmem : ∀ k, dinkelbachIter hs hne hI hf hg x₀ k ∈ s := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      simp only [dinkelbachIter]; split_ifs with hz
      · exact ih
      · exact (exists_isMaxOn_dinkelbachResidual_of_isCompact hs hne hI hf hg _).choose_spec.1
  refine isDinkelbachSeq_iff.mpr ⟨hmem, fun k ↦ ?_⟩
  simp only [dinkelbachIter]; split_ifs with hz
  · exact isMaxOn_dinkelbachResidual_of_isMaxOn_genFracObj hI hgpos (hmem k)
      (((isMaxOn_genFracObj_iff_dinkelbachVal_eq_zero hI hm hgm hgM hmax_phi.bddAbove).mpr
        ⟨hmem k, hz⟩).2)
  · exact (exists_isMaxOn_dinkelbachResidual_of_isCompact hs hne hI hf hg _).choose_spec.2.1

/-- On a compact set `s`, every cluster point `xhat ∈ s` of an `IsDinkelbachSeq` is a global
maximizer of `genFracObj I f g` on `s` and achieves `sSup (genFracObj I f g '' s)`. -/
theorem isMaxOn_genFracObj_of_mapClusterPt_isDinkelbachSeq [TopologicalSpace α] (hs : IsCompact s)
    (hI : I.Nonempty) (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s)
    (hgpos : ∀ x ∈ s, ∀ i ∈ I, 0 < g i x) {xSeq : ℕ → α} (hseq : IsDinkelbachSeq s I f g xSeq)
    {xhat : α} (hxhat_mem : xhat ∈ s) (hcluster : MapClusterPt xhat atTop xSeq) :
    IsMaxOn (genFracObj I f g) s xhat ∧
      genFracObj I f g xhat = sSup (genFracObj I f g '' s) := by
  have hne : s.Nonempty := ⟨xhat, hxhat_mem⟩
  obtain ⟨m, M, hm, _, hgm, hgM⟩ := exists_pos_bounds_of_isCompact hs hne hI hg hgpos
  have hgz : ∀ x ∈ s, ∀ i ∈ I, g i x ≠ 0 := fun x hx i hi ↦ (hgpos x hx i hi).ne'
  obtain ⟨_, _, hmax_phi, _⟩ := exists_isMaxOn_genFracObj_of_isCompact hs hne hI hf hg hgz
  have hbdd := hmax_phi.bddAbove
  have htend : Tendsto ((genFracObj I f g) ∘ xSeq) atTop (𝓝 (sSup (genFracObj I f g '' s))) :=
    tendsto_genFracObj_of_isDinkelbachSeq hI hm hgm hgM hbdd hseq
  have hmap_le_s : map xSeq atTop ≤ 𝓟 s := le_principal_iff.mpr (mem_map_iff_exists_image.mpr
    ⟨univ, univ_mem, fun _ ⟨k, _, hk⟩ ↦ hk ▸ hseq.mem k⟩)
  have h_nb : NeBot (𝓝 xhat ⊓ map xSeq atTop) := hcluster.clusterPt
  have ht1 := ((ContinuousOn.genFracObj hI hf hg hgz) xhat hxhat_mem).tendsto.mono_left
    (inf_le_inf_left (𝓝 xhat) hmap_le_s)
  have hval_eq := tendsto_nhds_unique ht1 ((tendsto_map' htend).mono_left inf_le_right)
  exact ⟨isMaxOn_iff.mpr fun y hy ↦ hval_eq ▸ le_csSup hbdd ⟨y, hy, rfl⟩, hval_eq⟩

/-- On a compact set `s`, any `IsDinkelbachSeq` admits at least one cluster point `xhat ∈ s`,
and that cluster point globally maximizes `genFracObj I f g` on `s`. -/
theorem exists_mapClusterPt_isMaxOn_of_isDinkelbachSeq [TopologicalSpace α] (hs : IsCompact s)
    (hI : I.Nonempty) (hf : ∀ i ∈ I, ContinuousOn (f i) s) (hg : ∀ i ∈ I, ContinuousOn (g i) s)
    (hgpos : ∀ x ∈ s, ∀ i ∈ I, 0 < g i x) {xSeq : ℕ → α} (hseq : IsDinkelbachSeq s I f g xSeq) :
    ∃ xhat ∈ s, MapClusterPt xhat atTop xSeq ∧ IsMaxOn (genFracObj I f g) s xhat ∧
      genFracObj I f g xhat = sSup (genFracObj I f g '' s) := by
  have hmap_le_s : map xSeq atTop ≤ 𝓟 s := le_principal_iff.mpr (mem_map_iff_exists_image.mpr
    ⟨univ, univ_mem, fun _ ⟨k, _, hk⟩ ↦ hk ▸ hseq.mem k⟩)
  obtain ⟨xhat, hxhat, hcl⟩ := hs.exists_clusterPt hmap_le_s
  obtain ⟨hmax, heq⟩ :=
    isMaxOn_genFracObj_of_mapClusterPt_isDinkelbachSeq hs hI hf hg hgpos hseq hxhat hcl
  exact ⟨xhat, hxhat, hcl, hmax, heq⟩

/-- Exact finite-step termination on a finite feasible set `S : Finset α`: every iterate index
`n ≥ S.card - 1` achieves the global maximum of `genFracObj I f g` on `S`. -/
theorem genFracObj_eq_sup_of_card_le_isDinkelbachSeq_finset {S : Finset α} (hI : I.Nonempty)
    (hgpos : ∀ x ∈ S, ∀ i ∈ I, 0 < g i x) {xSeq : ℕ → α}
    (hseq : IsDinkelbachSeq (S : Set α) I f g xSeq) {n : ℕ} (hn : S.card - 1 ≤ n) :
    IsMaxOn (genFracObj I f g) (S : Set α) (xSeq n) ∧
      genFracObj I f g (xSeq n) = sSup (genFracObj I f g '' (S : Set α)) := by
  classical
  have hgpos' : ∀ x ∈ (S : Set α), ∀ i ∈ I, 0 < g i x := fun x hx ↦ hgpos x (Finset.mem_coe.mp hx)
  have hbdd := (S.finite_toSet.image (genFracObj I f g)).bddAbove
  set lamstar := sSup (genFracObj I f g '' (S : Set α))
  have hmono := monotone_genFracObj_of_isDinkelbachSeq hI hgpos' hseq
  have h_le_sup : ∀ k, genFracObj I f g (xSeq k) ≤ lamstar := fun k ↦
    le_csSup hbdd ⟨xSeq k, hseq.mem k, rfl⟩
  have h_at_pred : genFracObj I f g (xSeq (S.card - 1)) = lamstar := by
    by_contra hne
    have hlt_pred := lt_of_le_of_ne (h_le_sup _) hne
    have hstrict_on : StrictMonoOn (fun k ↦ genFracObj I f g (xSeq k))
        (Finset.range (S.card + 1) : Set ℕ) := fun a ha b hb hab ↦ by
      have ha_lt : a < S.card := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
      have ha_step := genFracObj_lt_of_lt_sup hI hgpos' hbdd (hseq.mem (a + 1))
        (hseq.isMaxOn_succ a) (lt_of_le_of_lt (hmono (Nat.le_sub_one_of_lt ha_lt)) hlt_pred)
      exact lt_of_lt_of_le ha_step (hmono (Nat.succ_le_of_lt hab))
    have hinj : Set.InjOn xSeq (Finset.range (S.card + 1) : Set ℕ) := fun a ha b hb hab ↦
      hstrict_on.injOn ha hb (congrArg (genFracObj I f g) hab)
    have hsub : (Finset.range (S.card + 1)).image xSeq ⊆ S := fun y hy ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_coe.mp (hseq.mem k)
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_le; omega
  have hn_eq : genFracObj I f g (xSeq n) = lamstar :=
    le_antisymm (h_le_sup n) (h_at_pred ▸ hmono hn)
  exact ⟨isMaxOn_iff.mpr fun y hy ↦ hn_eq ▸ le_csSup hbdd ⟨y, hy, rfl⟩, hn_eq⟩

/-- Existence of an iterate index `k ≤ S.card` achieving exact global optimality on `S`. -/
theorem exists_le_card_isMaxOn_of_isDinkelbachSeq_finset {S : Finset α} (hI : I.Nonempty)
    (hgpos : ∀ x ∈ S, ∀ i ∈ I, 0 < g i x) {xSeq : ℕ → α}
    (hseq : IsDinkelbachSeq (S : Set α) I f g xSeq) :
    ∃ k ≤ S.card, IsMaxOn (genFracObj I f g) (S : Set α) (xSeq k) ∧
      genFracObj I f g (xSeq k) = sSup (genFracObj I f g '' (S : Set α)) :=
  ⟨S.card - 1, Nat.sub_le _ _,
    genFracObj_eq_sup_of_card_le_isDinkelbachSeq_finset hI hgpos hseq le_rfl⟩

/-- Single-ratio Dinkelbach convexity: when `I = {i₀}` is a singleton and `s` is nonempty with
`dinkelbachResidual {i₀} f g lam '' s` bounded above for all `lam`, `dinkelbachVal s {i₀} f g` is
convex on `Set.univ : Set ℝ`. -/
theorem convexOn_dinkelbachVal_singleton (hs : s.Nonempty) (i₀ : ι) (f g : ι → α → ℝ)
    (hbdd : ∀ lam : ℝ, BddAbove (dinkelbachResidual {i₀} f g lam '' s)) :
    ConvexOn ℝ Set.univ (dinkelbachVal s {i₀} f g) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ csSup_le (hs.image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : dinkelbachResidual {i₀} f g lam₁ x ≤ dinkelbachVal s {i₀} f g lam₁ :=
    le_csSup (hbdd lam₁) ⟨x, hx, rfl⟩
  have h2 : dinkelbachResidual {i₀} f g lam₂ x ≤ dinkelbachVal s {i₀} f g lam₂ :=
    le_csSup (hbdd lam₂) ⟨x, hx, rfl⟩
  simp only [dinkelbachResidual_singleton, smul_eq_mul] at h1 h2 ⊢
  have hlin : f i₀ x - (a * lam₁ + b * lam₂) * g i₀ x =
      a * (f i₀ x - lam₁ * g i₀ x) + b * (f i₀ x - lam₂ * g i₀ x) := by
    calc
      f i₀ x - (a * lam₁ + b * lam₂) * g i₀ x
        = (a + b) * f i₀ x - (a * lam₁ + b * lam₂) * g i₀ x := by rw [hab, one_mul]
      _ = a * (f i₀ x - lam₁ * g i₀ x) + b * (f i₀ x - lam₂ * g i₀ x) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

end DinkelbachMethod

section Witnesses

private def boxNumer : Fin 2 → ℝ × ℝ → ℝ
  | 0, p => 3 * p.1 + p.2
  | 1, p => p.1 + 3 * p.2

private def boxDenom : Fin 2 → ℝ × ℝ → ℝ
  | 0, p => p.1 + 1
  | 1, p => p.2 + 1

private def boxSet : Set (ℝ × ℝ) := Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2

private lemma boxObj_two_two :
    genFracObj (Finset.univ : Finset (Fin 2)) boxNumer boxDenom (2, 2) = 8 / 3 :=
  le_antisymm
    ((genFracObj_le_of_mem (Finset.mem_univ 0)).trans (by norm_num [boxNumer, boxDenom]))
    ((le_genFracObj_iff_forall_mem Finset.univ_nonempty).mpr fun i _ ↦ by
      fin_cases i <;> norm_num [boxNumer, boxDenom])

private lemma boxDenom_bounds :
    ∀ p ∈ boxSet, ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      2 ≤ boxDenom i p ∧ boxDenom i p ≤ 3 := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ i _
  fin_cases i <;> (dsimp [boxDenom]; constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2])

private lemma isMaxOn_boxObj_two_two :
    IsMaxOn (genFracObj (Finset.univ : Finset (Fin 2)) boxNumer boxDenom) boxSet (2, 2) := by
  rw [isMaxOn_iff]; rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩; rw [boxObj_two_two]
  rcases le_total x₂ x₁ with hle | hle
  · refine (genFracObj_le_of_mem (Finset.mem_univ 0)).trans ?_
    dsimp [boxNumer, boxDenom]; rw [div_le_iff₀ (by linarith [hx₁.1])]; linarith [hx₁.2]
  · refine (genFracObj_le_of_mem (Finset.mem_univ 1)).trans ?_
    dsimp [boxNumer, boxDenom]; rw [div_le_iff₀ (by linarith [hx₂.1])]; linarith [hx₂.2]

/-- Concrete nontrivial two-ratio generalized fractional program on `[1, 2] × [1, 2]`: `(2, 2)` is
the global maximizer with optimal value `8 / 3` and vanishing master value `F(8 / 3) = 0`. -/
theorem isMaxOn_genFracObj_fin_two_box_witness :
    ∃ (I : Finset (Fin 2)) (f g : Fin 2 → ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)),
      I = Finset.univ ∧ s = Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2 ∧
      (∀ p ∈ s, ∀ i ∈ I, 2 ≤ g i p ∧ g i p ≤ 3) ∧
      IsMaxOn (genFracObj I f g) s (2, 2) ∧
      genFracObj I f g (2, 2) = 8 / 3 ∧
      dinkelbachVal s I f g (8 / 3) = 0 := by
  have hcert := (isMaxOn_genFracObj_iff_dinkelbachVal_eq_zero Finset.univ_nonempty
    (by norm_num : (0 : ℝ) < 2) (fun p hp i hi ↦ (boxDenom_bounds p hp i hi).1)
    (fun p hp i hi ↦ (boxDenom_bounds p hp i hi).2) isMaxOn_boxObj_two_two.bddAbove
    (x := (2, 2))).mp ⟨⟨by norm_num, by norm_num⟩, isMaxOn_boxObj_two_two⟩
  exact ⟨Finset.univ, boxNumer, boxDenom, boxSet, rfl, rfl, boxDenom_bounds,
    isMaxOn_boxObj_two_two, boxObj_two_two, by simpa only [boxObj_two_two] using hcert.2⟩

/-- Single-step Crouzeix-Ferland-Schaible witness on `[1, 2] × [1, 2]`: starting from `x₀ = (1, 1)`
with `φ(1, 1) = 2` and `F(2) = 2 > 0`, `x_{k+1} = (2, 2)` reaches `8 / 3` in one step. -/
theorem dinkelbach_single_step_fin_two_box_witness :
    ∃ (I : Finset (Fin 2)) (f g : Fin 2 → ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) (xSeq : ℕ → ℝ × ℝ),
      I = Finset.univ ∧ s = Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2 ∧
      xSeq 0 = (1, 1) ∧ (∀ k, xSeq (k + 1) = (2, 2)) ∧
      IsDinkelbachSeq s I f g xSeq ∧
      genFracObj I f g (xSeq 0) = 2 ∧
      dinkelbachVal s I f g 2 = 2 ∧
      genFracObj I f g (xSeq 1) = 8 / 3 := by
  let xSeq : ℕ → ℝ × ℝ := fun k ↦ if k = 0 then (1, 1) else (2, 2)
  have hphi11 : genFracObj (Finset.univ : Finset (Fin 2)) boxNumer boxDenom (1, 1) = 2 :=
    le_antisymm
      ((genFracObj_le_of_mem (Finset.mem_univ 0)).trans (by norm_num [boxNumer, boxDenom]))
      ((le_genFracObj_iff_forall_mem Finset.univ_nonempty).mpr fun i _ ↦ by
        fin_cases i <;> norm_num [boxNumer, boxDenom])
  have hres2 : ∀ p : ℝ × ℝ,
      dinkelbachResidual (Finset.univ : Finset (Fin 2)) boxNumer boxDenom 2 p = p.1 + p.2 - 2 := by
    rintro ⟨x₁, x₂⟩; apply le_antisymm
    · exact (dinkelbachResidual_le_of_mem (Finset.mem_univ 0)).trans
        (by dsimp [boxNumer, boxDenom]; linarith)
    · rw [le_dinkelbachResidual_iff_forall_mem Finset.univ_nonempty]
      intro i _; fin_cases i <;> (dsimp [boxNumer, boxDenom]; linarith)
  have hmax_res2 : IsMaxOn
      (dinkelbachResidual (Finset.univ : Finset (Fin 2)) boxNumer boxDenom 2) boxSet (2, 2) := by
    rw [isMaxOn_iff]; rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩; rw [hres2, hres2]; dsimp; linarith [hx₁.2, hx₂.2]
  have hgpos : ∀ p ∈ boxSet, ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < boxDenom i p :=
    fun p hp i hi ↦ lt_of_lt_of_le (by norm_num) (boxDenom_bounds p hp i hi).1
  have h22_mem : ((2 : ℝ), (2 : ℝ)) ∈ boxSet := ⟨by norm_num, by norm_num⟩
  refine ⟨Finset.univ, boxNumer, boxDenom, boxSet, xSeq, rfl, rfl, rfl, fun _ ↦ rfl,
    isDinkelbachSeq_iff.mpr ⟨fun k ↦ by by_cases hk : k = 0 <;> simp [xSeq, hk, boxSet],
      fun k ↦ ?_⟩,
    hphi11, ?_, boxObj_two_two⟩
  · rcases k with _ | k
    · simpa only [xSeq, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hphi11]
        using hmax_res2
    · simpa only [xSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
        isMaxOn_dinkelbachResidual_of_isMaxOn_genFracObj Finset.univ_nonempty hgpos
          h22_mem isMaxOn_boxObj_two_two
  · rw [← dinkelbachResidual_eq_dinkelbachVal_of_isMaxOn h22_mem hmax_res2, hres2]; norm_num

/-- Sharpness witness for compactness in Weierstrass fractional attainment: on `[1, ∞)` with
`f(x) = 2 - 1 / x` and `g(x) = 1 + 1 / x`, `1 ≤ g(x) ≤ 2` holds everywhere,
`sSup (genFracObj {()} f g '' Ici 1) = 2`, and `F(2) = 0`, yet no `x ∈ Ici 1` maximizes `φ`. -/
theorem not_exists_isMaxOn_genFracObj_Ici_witness :
    let f : Unit → ℝ → ℝ := fun _ x ↦ 2 - 1 / x
    let g : Unit → ℝ → ℝ := fun _ x ↦ 1 + 1 / x
    (∀ x ∈ Ici (1 : ℝ), 1 ≤ g () x ∧ g () x ≤ 2) ∧
      BddAbove (genFracObj {()} f g '' Ici (1 : ℝ)) ∧
      sSup (genFracObj {()} f g '' Ici (1 : ℝ)) = 2 ∧
      dinkelbachVal (Ici (1 : ℝ)) {()} f g 2 = 0 ∧
      ¬ ∃ x ∈ Ici (1 : ℝ), IsMaxOn (genFracObj {()} f g) (Ici (1 : ℝ)) x := by
  dsimp only
  let f : Unit → ℝ → ℝ := fun _ x ↦ 2 - 1 / x
  let g : Unit → ℝ → ℝ := fun _ x ↦ 1 + 1 / x
  have hg_bounds : ∀ x ∈ Ici (1 : ℝ), 1 ≤ g () x ∧ g () x ≤ 2 := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact ⟨by dsimp [g]; linarith [one_div_pos.mpr hx_pos],
      by dsimp [g]; linarith [div_le_one_of_le₀ hx hx_pos.le]⟩
  have hphi_eq : ∀ x ∈ Ici (1 : ℝ), genFracObj {()} f g x = 2 - 3 / (x + 1) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx1_pos : 0 < x + 1 := by linarith
    rw [genFracObj_singleton]; dsimp [f, g]; field_simp [hx_pos.ne', hx1_pos.ne']; ring
  have hphi_lt : ∀ x ∈ Ici (1 : ℝ), genFracObj {()} f g x < 2 := fun x hx ↦ by
    have hx1_pos : 0 < x + 1 := by linarith [mem_Ici.mp hx]
    rw [hphi_eq x hx]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) hx1_pos]
  have hbdd : BddAbove (genFracObj {()} f g '' Ici (1 : ℝ)) :=
    ⟨2, by rintro _ ⟨x, hx, rfl⟩; exact (hphi_lt x hx).le⟩
  have hsup : sSup (genFracObj {()} f g '' Ici (1 : ℝ)) = 2 := by
    refine le_antisymm (csSup_le ((nonempty_Ici (a := (1 : ℝ))).image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact (hphi_lt x hx).le
    · by_contra! hlt
      set b := sSup (genFracObj {()} f g '' Ici (1 : ℝ))
      set x := max (1 : ℝ) (3 / (2 - b))
      have hx_mem : x ∈ Ici (1 : ℝ) := le_max_left 1 _
      have hx1_gt : 3 / (2 - b) < x + 1 := by linarith [le_max_right (1 : ℝ) (3 / (2 - b))]
      have h3_lt : 3 / (x + 1) < 2 - b := by
        rw [div_lt_iff₀ (by linarith [mem_Ici.mp hx_mem])]
        linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hx1_gt]
      have hphi_gt : b < genFracObj {()} f g x := by rw [hphi_eq x hx_mem]; linarith
      linarith [le_csSup hbdd ⟨x, hx_mem, rfl⟩]
  have hF2 : dinkelbachVal (Ici (1 : ℝ)) {()} f g 2 = 0 := by
    simpa only [hsup] using dinkelbachVal_sup_genFracObj_eq_zero (nonempty_Ici (a := (1 : ℝ)))
      (Finset.singleton_nonempty ()) zero_lt_one
      (fun x hx _ _ ↦ (hg_bounds x hx).1) (fun x hx _ _ ↦ (hg_bounds x hx).2) hbdd
  refine ⟨hg_bounds, hbdd, hsup, hF2, ?_⟩
  rintro ⟨x, hx, hmax⟩
  have h2x_mem : 2 * x ∈ Ici (1 : ℝ) := by dsimp [Ici] at hx ⊢; linarith
  have hdiv_lt : 3 / (2 * x + 1) < 3 / (x + 1) :=
    div_lt_div_of_pos_left (by norm_num) (by dsimp [Ici] at hx; linarith)
      (by dsimp [Ici] at hx; linarith)
  have hstrict : genFracObj {()} f g x < genFracObj {()} f g (2 * x) := by
    rw [hphi_eq x hx, hphi_eq (2 * x) h2x_mem]; linarith
  exact not_lt_of_ge (isMaxOn_iff.mp hmax (2 * x) h2x_mem) hstrict

/-- Sharpness witness for compactness in the parametric subproblem: on `[1, ∞)` with
`f(x) = 2 - 1 / x` and `g(x) = 1 + 1 / x`, `dinkelbachResidual {()} f g 2` is bounded above on
`Ici 1` yet attains no maximum on `Ici 1`. -/
theorem not_exists_isMaxOn_dinkelbachResidual_Ici_witness :
    let f : Unit → ℝ → ℝ := fun _ x ↦ 2 - 1 / x
    let g : Unit → ℝ → ℝ := fun _ x ↦ 1 + 1 / x
    BddAbove (dinkelbachResidual {()} f g 2 '' Ici (1 : ℝ)) ∧
      ¬ ∃ x ∈ Ici (1 : ℝ), IsMaxOn (dinkelbachResidual {()} f g 2) (Ici (1 : ℝ)) x := by
  dsimp only
  let f : Unit → ℝ → ℝ := fun _ x ↦ 2 - 1 / x
  let g : Unit → ℝ → ℝ := fun _ x ↦ 1 + 1 / x
  have hres : ∀ x : ℝ, dinkelbachResidual {()} f g 2 x = -(3 / x) := fun x ↦ by
    rw [dinkelbachResidual_singleton]; dsimp [f, g]; ring
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hres x]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) (lt_of_lt_of_le zero_lt_one hx)]
  · rintro ⟨x, hx, hmax⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h2x_mem : 2 * x ∈ Ici (1 : ℝ) := by dsimp [Ici] at hx ⊢; linarith
    have hle := isMaxOn_iff.mp hmax (2 * x) h2x_mem
    rw [hres (2 * x), hres x] at hle
    have hlt : 3 / (2 * x) < 3 / x := div_lt_div_of_pos_left (by norm_num) hx_pos (by linarith)
    linarith

end Witnesses

end Optimization.Fractional
